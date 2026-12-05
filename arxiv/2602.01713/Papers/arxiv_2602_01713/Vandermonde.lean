module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung Park, Sangjin Lee, Kyunghyun Baek,
   "Dual channel multi-product formulas", arXiv:2602.01713v1, https://arxiv.org/abs/2602.01713v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2602_01713.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Generalized Vandermonde Systems for MPF and DCMPF

This module formalizes the generalized Vandermonde linear systems determining the MPF and
DCMPF coefficients `{c_i}` for distinct positive folding numbers `{n_i}` from
Seung Park, Sangjin Lee, and Kyunghyun Baek, *"Dual channel multi-product formulas"*
(`arXiv:2602.01713`, Section 3 Eq. `eq:vander_dual` and Appendix A.1 Eqs. `eq:vander`,
`eq:evenvander`).

## Main definitions

* `genVandermonde`: generalized Vandermonde matrix with `(i, j)` entry `(n j : ℝ)⁻¹ ^ (exps i)`.
* `regularExps`, `symmetricExps`, `dualExps`: exponent schedules for regular MPF
  (`0, α, α + 1, …, α + K - 2`), symmetric MPF (`0, α, α + 2, …, α + 2K - 4`), and
  odd-order dual-channel MPF (`0, α + 1, α + 3, …, α + 2K - 3`).
* `SatisfiesRegularVandermonde`, `SatisfiesSymmetricVandermonde`, `SatisfiesDualVandermonde`:
  coefficient-system predicates for regular MPF, symmetric MPF, and DCMPF.

## Main results

* `dualExps_eq_symmetricExps_succ`: the DCMPF exponent schedule for order `α` coincides
  identically with the symmetric-MPF schedule for order `α + 1` (Section 3, lines 136 & 148).
* `det_genVandermonde_regular_ne_zero`, `det_genVandermonde_symmetric_ne_zero`,
  `det_genVandermonde_dual_ne_zero`: nonsingularity for any pairwise distinct positive folding
  numbers `n_1, …, n_K` via Rolle's theorem and polynomial root bounds.
* `existsUnique_regularVandermonde`, `existsUnique_symmetricVandermonde`,
  `existsUnique_dualVandermonde`: existence and uniqueness of the coefficient vector `c`.
* `conditionNumber_dual_eq_symmetric`: identical `ℓ₁` condition number `‖c‖₁` for odd-`α` DCMPF
  and `(α + 1)`-order symmetric MPF on the same folding numbers (Section 3, line 148).
-/

public section

open Matrix Finset

noncomputable section

namespace Papers.arxiv_2602_01713

/-- Generalized Vandermonde matrix with `(i, j)` entry `(n j : ℝ)⁻¹ ^ (exps i)`. -/
def genVandermonde {K : ℕ} (exps : Fin K → ℕ) (n : Fin K → ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ (n j : ℝ)⁻¹ ^ (exps i)

/-- Entry formula for `genVandermonde`. -/
theorem genVandermonde_apply {K : ℕ} (exps : Fin K → ℕ) (n : Fin K → ℕ) (i j : Fin K) :
    genVandermonde exps n i j = (n j : ℝ)⁻¹ ^ (exps i) := by
  rfl

/-- Exponent schedule `0, α, α + 1, …, α + K - 2` for a `K`-term regular MPF of order `α`
(Appendix A.1, repaired Eq. `eq:vander`). -/
def regularExps {K : ℕ} (α : ℕ) (i : Fin K) : ℕ :=
  if i.val = 0 then 0 else α + (i.val - 1)

/-- Exponent schedule `0, α, α + 2, …, α + 2K - 4` for a `K`-term symmetric MPF of even
order `α` (Appendix A.1, Eq. `eq:evenvander` generalized from `α = 2`). -/
def symmetricExps {K : ℕ} (α : ℕ) (i : Fin K) : ℕ :=
  if i.val = 0 then 0 else α + 2 * (i.val - 1)

/-- Exponent schedule `0, α + 1, α + 3, …, α + 2K - 3` for a `K`-term dual-channel MPF of
odd order `α` (Section 3, repaired Eq. `eq:vander_dual`). -/
def dualExps {K : ℕ} (α : ℕ) (i : Fin K) : ℕ :=
  if i.val = 0 then 0 else (α + 1) + 2 * (i.val - 1)

/-- Coefficient system for a `K`-term regular MPF of order `α`: `∑ c_i = 1` and
`∑ c_i n_i^(-p) = 0` for `p ∈ [α, α + K - 2]`. -/
structure SatisfiesRegularVandermonde {K : ℕ} (α : ℕ) (c : Fin K → ℝ) (n : Fin K → ℕ) :
    Prop where
  /-- Normalization `∑_{i=1}^K c_i = 1`. -/
  sum_eq_one : ∑ i : Fin K, c i = 1
  /-- Error cancellation `∑_{i=1}^K c_i n_i^(-p) = 0` for `α ≤ p < α + K - 1`. -/
  vanish : ∀ r : ℕ, r + 1 < K → ∑ i : Fin K, c i * (n i : ℝ)⁻¹ ^ (α + r) = 0

/-- Coefficient system for a `K`-term symmetric MPF of even order `α`: `∑ c_i = 1` and
`∑ c_i n_i^(-p) = 0` for `p = α, α + 2, …, α + 2K - 4` (Appendix A.1, Eq. `eq:evenvander`). -/
structure SatisfiesSymmetricVandermonde {K : ℕ} (α : ℕ) (c : Fin K → ℝ) (n : Fin K → ℕ) :
    Prop where
  /-- Normalization `∑_{i=1}^K c_i = 1`. -/
  sum_eq_one : ∑ i : Fin K, c i = 1
  /-- Even-power cancellation `∑_{i=1}^K c_i n_i^(-(α + 2r)) = 0` for `r + 1 < K`. -/
  vanish : ∀ r : ℕ, r + 1 < K → ∑ i : Fin K, c i * (n i : ℝ)⁻¹ ^ (α + 2 * r) = 0

/-- Coefficient system for a `K`-term dual-channel MPF of odd order `α`: `∑ c_i = 1` and
`∑ c_i n_i^(-p) = 0` for `p = α + 1, α + 3, …, α + 2K - 3`
(Section 3, Eq. `eq:vander_dual`). -/
structure SatisfiesDualVandermonde {K : ℕ} (α : ℕ) (c : Fin K → ℝ) (n : Fin K → ℕ) :
    Prop where
  /-- Normalization `∑_{i=1}^K c_i = 1`. -/
  sum_eq_one : ∑ i : Fin K, c i = 1
  /-- Even-power cancellation `∑_{i=1}^K c_i n_i^(-(α + 1 + 2r)) = 0` for `r + 1 < K`. -/
  vanish : ∀ r : ℕ, r + 1 < K → ∑ i : Fin K, c i * (n i : ℝ)⁻¹ ^ (α + 1 + 2 * r) = 0

/-- The DCMPF exponent schedule for order `α` is identical to the symmetric-MPF exponent
schedule for order `α + 1` (Section 3, lines 136 & 148). -/
theorem dualExps_eq_symmetricExps_succ {K : ℕ} (α : ℕ) :
    (dualExps (K := K) α) = symmetricExps (K := K) (α + 1) := by
  ext i
  simp [dualExps, symmetricExps]

/-- The DCMPF Vandermonde matrix for order `α` is identical to the symmetric-MPF Vandermonde
matrix for order `α + 1` (Section 3, line 136). -/
theorem genVandermonde_dual_eq_symmetric_succ {K : ℕ} (α : ℕ) (n : Fin K → ℕ) :
    genVandermonde (dualExps α) n = genVandermonde (symmetricExps (α + 1)) n := by
  rw [dualExps_eq_symmetricExps_succ]

/-- Equivalence between `SatisfiesDualVandermonde α c n` and
`SatisfiesSymmetricVandermonde (α + 1) c n`. -/
theorem satisfiesDualVandermonde_iff_symmetric_succ {K : ℕ} (α : ℕ)
    (c : Fin K → ℝ) (n : Fin K → ℕ) :
    SatisfiesDualVandermonde α c n ↔ SatisfiesSymmetricVandermonde (α + 1) c n :=
  ⟨fun h ↦ ⟨h.sum_eq_one, h.vanish⟩, fun h ↦ ⟨h.sum_eq_one, h.vanish⟩⟩

/-- Matrix-equation characterization of `SatisfiesRegularVandermonde` for `K ≥ 1`. -/
theorem satisfiesRegularVandermonde_iff_mulVec {K : ℕ} (hK : 0 < K) (α : ℕ)
    (c : Fin K → ℝ) (n : Fin K → ℕ) :
    SatisfiesRegularVandermonde α c n ↔
      genVandermonde (regularExps α) n *ᵥ c = Pi.single ⟨0, hK⟩ 1 := by
  constructor
  · intro h
    ext i
    simp only [mulVec, dotProduct, genVandermonde, Matrix.of_apply, Pi.single_apply]
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, hK⟩ := Fin.ext hi
      subst hi0
      simp only [regularExps, ↓reduceIte, pow_zero, one_mul, h.sum_eq_one]
    · have hi0 : i ≠ ⟨0, hK⟩ := fun heq ↦ hi (congrArg Fin.val heq)
      simp only [hi0, ↓reduceIte, regularExps, hi]
      have hr : i.val - 1 + 1 < K := by omega
      simpa only [mul_comm] using h.vanish (i.val - 1) hr
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := congrFun h ⟨0, hK⟩
      simpa [mulVec, dotProduct, genVandermonde, regularExps] using h0
    · intro r hr
      have hi := congrFun h ⟨r + 1, hr⟩
      have hne : (⟨r + 1, hr⟩ : Fin K) ≠ ⟨0, hK⟩ := by
        intro heq
        exact Nat.succ_ne_zero r (congrArg Fin.val heq)
      simp only [mulVec, dotProduct, genVandermonde, Matrix.of_apply, regularExps,
        Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Pi.single_apply, hne] at hi
      simpa only [mul_comm] using hi

/-- Matrix-equation characterization of `SatisfiesSymmetricVandermonde` for `K ≥ 1`. -/
theorem satisfiesSymmetricVandermonde_iff_mulVec {K : ℕ} (hK : 0 < K) (α : ℕ)
    (c : Fin K → ℝ) (n : Fin K → ℕ) :
    SatisfiesSymmetricVandermonde α c n ↔
      genVandermonde (symmetricExps α) n *ᵥ c = Pi.single ⟨0, hK⟩ 1 := by
  constructor
  · intro h
    ext i
    simp only [mulVec, dotProduct, genVandermonde, Matrix.of_apply, Pi.single_apply]
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, hK⟩ := Fin.ext hi
      subst hi0
      simp only [symmetricExps, ↓reduceIte, pow_zero, one_mul, h.sum_eq_one]
    · have hi0 : i ≠ ⟨0, hK⟩ := fun heq ↦ hi (congrArg Fin.val heq)
      simp only [hi0, ↓reduceIte, symmetricExps, hi]
      have hr : i.val - 1 + 1 < K := by omega
      simpa only [mul_comm] using h.vanish (i.val - 1) hr
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := congrFun h ⟨0, hK⟩
      simpa [mulVec, dotProduct, genVandermonde, symmetricExps] using h0
    · intro r hr
      have hi := congrFun h ⟨r + 1, hr⟩
      have hne : (⟨r + 1, hr⟩ : Fin K) ≠ ⟨0, hK⟩ := by
        intro heq
        exact Nat.succ_ne_zero r (congrArg Fin.val heq)
      simp only [mulVec, dotProduct, genVandermonde, Matrix.of_apply, symmetricExps,
        Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Pi.single_apply, hne] at hi
      simpa only [mul_comm] using hi

/-- Matrix-equation characterization of `SatisfiesDualVandermonde` for `K ≥ 1`. -/
theorem satisfiesDualVandermonde_iff_mulVec {K : ℕ} (hK : 0 < K) (α : ℕ)
    (c : Fin K → ℝ) (n : Fin K → ℕ) :
    SatisfiesDualVandermonde α c n ↔
      genVandermonde (dualExps α) n *ᵥ c = Pi.single ⟨0, hK⟩ 1 := by
  rw [satisfiesDualVandermonde_iff_symmetric_succ, genVandermonde_dual_eq_symmetric_succ]
  exact satisfiesSymmetricVandermonde_iff_mulVec hK (α + 1) c n

/-! ### Nonsingularity via Rolle's theorem -/

private theorem eq_zero_of_vanish_shifted_poly {K s : ℕ} (hs : 1 ≤ s)
    {x : Fin K → ℝ} (hx_pos : ∀ i, 0 < x i) (hx_inj : Function.Injective x)
    (v : Fin K → ℝ)
    (hvanish : ∀ j : Fin K,
      ∑ i : Fin K, v i * x j ^ (regularExps s i) = 0) :
    v = 0 := by
  rcases K with _ | K
  · ext i; exact Fin.elim0 i
  rcases K with _ | K
  · ext i
    fin_cases i
    have h0 := hvanish 0
    simpa [regularExps] using h0
  -- Now the dimension is `K + 2 ≥ 2`. Sort the `K + 2` distinct positive points.
  set S : Finset ℝ := Finset.univ.image x
  have hScard : S.card = K + 2 := by
    rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
  let y : Fin (K + 2) ↪o ℝ := S.orderEmbOfFin hScard
  have hy_pos : ∀ m : Fin (K + 2), 0 < y m := by
    intro m
    have hmem : y m ∈ S := Finset.orderEmbOfFin_mem S hScard m
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    rw [← hj]
    exact hx_pos j
  -- Define `f t = v 0 + ∑ r : Fin (K + 1), v r.succ * t ^ (s + r)`.
  let f : ℝ → ℝ := fun t ↦ v 0 + ∑ r : Fin (K + 1), v r.succ * t ^ (s + r.val)
  have hf_vanish : ∀ m : Fin (K + 2), f (y m) = 0 := by
    intro m
    have hmem : y m ∈ S := Finset.orderEmbOfFin_mem S hScard m
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    rw [← hj]
    have hjv := hvanish j
    rw [Fin.sum_univ_succ] at hjv
    simpa [f, regularExps] using hjv
  have hf_deriv : ∀ t : ℝ, HasDerivAt f
      (∑ r : Fin (K + 1), v r.succ * ((s + r.val : ℕ) : ℝ) * t ^ (s + r.val - 1)) t := by
    intro t
    have hconst : HasDerivAt (fun _ : ℝ ↦ v 0) 0 t := hasDerivAt_const t (v 0)
    have hsum : HasDerivAt
        (fun u : ℝ ↦ ∑ r : Fin (K + 1), v r.succ * u ^ (s + r.val))
        (∑ r : Fin (K + 1), v r.succ * (((s + r.val : ℕ) : ℝ) * t ^ (s + r.val - 1))) t := by
      refine HasDerivAt.fun_sum fun r _ ↦ ?_
      exact (hasDerivAt_pow (s + r.val) t).const_mul (v r.succ)
    simpa only [zero_add, mul_assoc] using hconst.fun_add hsum
  -- Apply Rolle's theorem on each consecutive interval `(y r, y r.succ)`.
  have hrolle : ∀ r : Fin (K + 1),
      ∃ z ∈ Set.Ioo (y r.castSucc) (y r.succ), deriv f z = 0 := by
    intro r
    have hlt : y r.castSucc < y r.succ := y.strictMono Fin.castSucc_lt_succ
    have hcont : ContinuousOn f (Set.Icc (y r.castSucc) (y r.succ)) :=
      (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
    exact exists_deriv_eq_zero hlt hcont (by rw [hf_vanish, hf_vanish])
  choose z hz_mem hz_deriv using hrolle
  have hz_strict : StrictMono z := by
    intro a b hab
    have ha : z a < y a.succ := (hz_mem a).2
    have hb : y b.castSucc < z b := (hz_mem b).1
    have hle : y a.succ ≤ y b.castSucc :=
      y.monotone (show a.succ ≤ b.castSucc from Nat.succ_le_of_lt hab)
    exact lt_of_lt_of_le ha hle |>.trans hb
  have hz_pos : ∀ r : Fin (K + 1), 0 < z r := fun r ↦
    (hy_pos r.castSucc).trans (hz_mem r).1
  -- Express `deriv f t = t ^ (s - 1) * Q.eval t` with `deg Q ≤ K`.
  let Q : Polynomial ℝ :=
    ∑ r : Fin (K + 1), Polynomial.C (v r.succ * ((s + r.val : ℕ) : ℝ)) * Polynomial.X ^ r.val
  have hQ_eval : ∀ r : Fin (K + 1), Q.eval (z r) = 0 := by
    intro r
    have hd : deriv f (z r) =
        ∑ j : Fin (K + 1), v j.succ * ((s + j.val : ℕ) : ℝ) * (z r) ^ (s + j.val - 1) :=
      (hf_deriv (z r)).deriv
    have hpow : ∀ j : Fin (K + 1),
        (z r) ^ (s + j.val - 1) = (z r) ^ (s - 1) * (z r) ^ j.val := by
      intro j
      rw [← pow_add]
      congr 1
      omega
    have hfactor : deriv f (z r) = (z r) ^ (s - 1) * Q.eval (z r) := by
      rw [hd]
      have hevalQ : Q.eval (z r) =
          ∑ j : Fin (K + 1), v j.succ * ((s + j.val : ℕ) : ℝ) * (z r) ^ j.val := by
        change Polynomial.evalRingHom (z r) Q = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
      rw [hevalQ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpow j]
      ring
    rw [hz_deriv r] at hfactor
    have hzpow_ne : (z r) ^ (s - 1) ≠ 0 := pow_ne_zero _ (hz_pos r).ne'
    exact (mul_eq_zero.mp hfactor.symm).resolve_left hzpow_ne
  -- A polynomial of degree `< K + 1` with `K + 1` distinct roots must be zero.
  have hQ_zero : Q = 0 := by
    by_contra hQ_ne
    have hdeg : Q.natDegree < K + 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.zero_lt_succ K, fun r _ ↦ ?_⟩
      calc (Polynomial.C (v r.succ * ((s + r.val : ℕ) : ℝ)) * Polynomial.X ^ r.val).natDegree
          ≤ (Polynomial.C (v r.succ * ((s + r.val : ℕ) : ℝ))).natDegree +
              (Polynomial.X ^ r.val : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_mul_le
        _ = r.val := by
            rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
        _ < K + 1 := r.isLt
    have hroots_sub : (Finset.univ.image z).val ⊆ Q.roots := by
      intro a ha
      rw [Finset.mem_val, Finset.mem_image] at ha
      rcases ha with ⟨r, _, rfl⟩
      exact (Polynomial.mem_roots hQ_ne).mpr (hQ_eval r)
    have hnodup : (Finset.univ.image z).val.Nodup := (Finset.univ.image z).nodup
    have hle : (Finset.univ.image z).card ≤ Q.roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset hnodup).mpr hroots_sub)
    have hcard_z : (Finset.univ.image z).card = K + 1 := by
      rw [Finset.card_image_of_injective _ hz_strict.injective, Finset.card_univ, Fintype.card_fin]
    have hcard_roots : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
    omega
  -- Read off `v r.succ = 0` from the coefficients of `Q = 0`, then `v 0 = 0`.
  have hv_succ : ∀ r : Fin (K + 1), v r.succ = 0 := by
    intro r
    have hcoeff : Q.coeff r.val = 0 := by rw [hQ_zero, Polynomial.coeff_zero]
    have hsum_coeff : Q.coeff r.val =
        ∑ j : Fin (K + 1),
          (Polynomial.C (v j.succ * ((s + j.val : ℕ) : ℝ)) * Polynomial.X ^ j.val).coeff r.val :=
      map_sum (Polynomial.lcoeff ℝ r.val) _ Finset.univ
    rw [hsum_coeff] at hcoeff
    rw [Finset.sum_eq_single r] at hcoeff
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one] at hcoeff
      have hpos : (0 : ℝ) < ((s + r.val : ℕ) : ℝ) := by positivity
      exact (mul_eq_zero.mp hcoeff).resolve_right hpos.ne'
    · intro j _ hne
      have hval_ne : r.val ≠ j.val := fun h ↦ hne (Fin.ext h.symm)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hval_ne), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ r) hmem
  have hv0 : v 0 = 0 := by
    have h0 := hf_vanish 0
    simp only [f, hv_succ, zero_mul, Finset.sum_const_zero, add_zero] at h0
    exact h0
  ext i
  refine Fin.cases hv0 hv_succ i

/-- The generalized Vandermonde matrix for a regular `K`-term MPF of order `α ≥ 1` is
nonsingular whenever the folding numbers `n_1, …, n_K` are positive and pairwise distinct. -/
theorem det_genVandermonde_regular_ne_zero {K α : ℕ} (hα : 1 ≤ α) {n : Fin K → ℕ}
    (hn_pos : ∀ i, 0 < n i) (hn_inj : Function.Injective n) :
    (genVandermonde (regularExps α) n).det ≠ 0 := by
  intro hdet
  rw [← Matrix.det_transpose] at hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hx_pos : ∀ j : Fin K, 0 < (n j : ℝ)⁻¹ := fun j ↦
    inv_pos.mpr (Nat.cast_pos.mpr (hn_pos j))
  have hx_inj : Function.Injective (fun j : Fin K ↦ (n j : ℝ)⁻¹) := fun a b hab ↦
    hn_inj (Nat.cast_injective (inv_injective hab))
  have hvanish : ∀ j : Fin K, ∑ i : Fin K, v i * (n j : ℝ)⁻¹ ^ (regularExps α i) = 0 := by
    intro j
    have hj := congrFun hv_mul j
    simpa [mulVec, dotProduct, genVandermonde, mul_comm] using hj
  exact hv_ne (eq_zero_of_vanish_shifted_poly hα hx_pos hx_inj v hvanish)

/-- The generalized Vandermonde matrix for a symmetric `K`-term MPF of even order `α ≥ 2` is
nonsingular whenever the folding numbers `n_1, …, n_K` are positive and pairwise distinct. -/
theorem det_genVandermonde_symmetric_ne_zero {K α : ℕ} (hα_pos : 1 ≤ α) (hα_even : Even α)
    {n : Fin K → ℕ} (hn_pos : ∀ i, 0 < n i) (hn_inj : Function.Injective n) :
    (genVandermonde (symmetricExps α) n).det ≠ 0 := by
  rcases hα_even with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  intro hdet
  rw [← Matrix.det_transpose] at hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x : Fin K → ℝ := fun j ↦ ((n j : ℝ)⁻¹) ^ 2
  have hx_pos : ∀ j : Fin K, 0 < x j := fun j ↦
    sq_pos_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (hn_pos j)))
  have hx_inj : Function.Injective x := by
    intro a b hab
    have hsq : ((n a : ℝ)⁻¹) ^ 2 = ((n b : ℝ)⁻¹) ^ 2 := hab
    have ha : 0 ≤ (n a : ℝ)⁻¹ := by positivity
    have hb : 0 ≤ (n b : ℝ)⁻¹ := by positivity
    have heq : (n a : ℝ)⁻¹ = (n b : ℝ)⁻¹ := by nlinarith
    exact hn_inj (Nat.cast_injective (inv_injective heq))
  have hvanish : ∀ j : Fin K, ∑ i : Fin K, v i * x j ^ (regularExps m i) = 0 := by
    intro j
    have hj := congrFun hv_mul j
    simp only [mulVec, dotProduct, Matrix.transpose_apply, genVandermonde, Matrix.of_apply,
      Pi.zero_apply] at hj
    convert hj using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
    congr 1
    simp only [x, ← pow_mul, regularExps, symmetricExps]
    split_ifs <;> ring_nf
  exact hv_ne (eq_zero_of_vanish_shifted_poly hm hx_pos hx_inj v hvanish)

/-- The generalized Vandermonde matrix for a dual-channel `K`-term MPF of odd order `α` is
nonsingular whenever the folding numbers `n_1, …, n_K` are positive and pairwise distinct
(Section 3, Eq. `eq:vander_dual`). -/
theorem det_genVandermonde_dual_ne_zero {K α : ℕ} (hα_odd : Odd α)
    {n : Fin K → ℕ} (hn_pos : ∀ i, 0 < n i) (hn_inj : Function.Injective n) :
    (genVandermonde (dualExps α) n).det ≠ 0 := by
  rw [genVandermonde_dual_eq_symmetric_succ]
  exact det_genVandermonde_symmetric_ne_zero (Nat.succ_pos α) (hα_odd.add_one) hn_pos hn_inj

private theorem existsUnique_mulVec_of_det_ne_zero {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hdet : M.det ≠ 0) (b : Fin K → ℝ) :
    ∃! c : Fin K → ℝ, M *ᵥ c = b := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨M⁻¹ *ᵥ b, ?_, ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu, Matrix.one_mulVec]
  · intro c hc
    calc c = (1 : Matrix (Fin K) (Fin K) ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
      _ = (M⁻¹ * M) *ᵥ c := by rw [Matrix.nonsing_inv_mul M hu]
      _ = M⁻¹ *ᵥ (M *ᵥ c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = M⁻¹ *ᵥ b := by rw [hc]

/-- Existence and uniqueness of coefficients solving the regular MPF Vandermonde system
for `K ≥ 1`, `α ≥ 1`, and distinct positive folding numbers. -/
theorem existsUnique_regularVandermonde {K α : ℕ} (hK : 0 < K) (hα : 1 ≤ α)
    {n : Fin K → ℕ} (hn_pos : ∀ i, 0 < n i) (hn_inj : Function.Injective n) :
    ∃! c : Fin K → ℝ, SatisfiesRegularVandermonde α c n := by
  simp_rw [satisfiesRegularVandermonde_iff_mulVec hK]
  exact existsUnique_mulVec_of_det_ne_zero
    (det_genVandermonde_regular_ne_zero hα hn_pos hn_inj) (Pi.single ⟨0, hK⟩ 1)

/-- Existence and uniqueness of coefficients solving the symmetric MPF Vandermonde system
for `K ≥ 1`, even `α ≥ 2`, and distinct positive folding numbers. -/
theorem existsUnique_symmetricVandermonde {K α : ℕ} (hK : 0 < K) (hα_pos : 1 ≤ α)
    (hα_even : Even α) {n : Fin K → ℕ} (hn_pos : ∀ i, 0 < n i) (hn_inj : Function.Injective n) :
    ∃! c : Fin K → ℝ, SatisfiesSymmetricVandermonde α c n := by
  simp_rw [satisfiesSymmetricVandermonde_iff_mulVec hK]
  exact existsUnique_mulVec_of_det_ne_zero
    (det_genVandermonde_symmetric_ne_zero hα_pos hα_even hn_pos hn_inj) (Pi.single ⟨0, hK⟩ 1)

/-- Existence and uniqueness of coefficients solving the dual-channel MPF Vandermonde system
for `K ≥ 1`, odd `α`, and distinct positive folding numbers (Section 3, Eq. `eq:vander_dual`). -/
theorem existsUnique_dualVandermonde {K α : ℕ} (hK : 0 < K) (hα_odd : Odd α)
    {n : Fin K → ℕ} (hn_pos : ∀ i, 0 < n i) (hn_inj : Function.Injective n) :
    ∃! c : Fin K → ℝ, SatisfiesDualVandermonde α c n := by
  simp_rw [satisfiesDualVandermonde_iff_mulVec hK]
  exact existsUnique_mulVec_of_det_ne_zero
    (det_genVandermonde_dual_ne_zero hα_odd hn_pos hn_inj) (Pi.single ⟨0, hK⟩ 1)

/-- For the same distinct positive folding numbers, the unique DCMPF coefficient vector for odd
order `α` coincides with the symmetric-MPF coefficient vector for order `α + 1`, so both
protocols share the exact same `ℓ₁` condition number `‖c‖₁` (Section 3, line 148). -/
theorem conditionNumber_dual_eq_symmetric {K α : ℕ} (hK : 0 < K) (hα_odd : Odd α)
    {n : Fin K → ℕ} (hn_pos : ∀ i, 0 < n i) (hn_inj : Function.Injective n)
    {cDual cSym : Fin K → ℝ}
    (hDual : SatisfiesDualVandermonde α cDual n)
    (hSym : SatisfiesSymmetricVandermonde (α + 1) cSym n) :
    cDual = cSym ∧ conditionNumber cDual = conditionNumber cSym := by
  have huniq := existsUnique_symmetricVandermonde hK (Nat.succ_pos α) hα_odd.add_one hn_pos hn_inj
  have hDual' : SatisfiesSymmetricVandermonde (α + 1) cDual n :=
    (satisfiesDualVandermonde_iff_symmetric_succ α cDual n).mp hDual
  have heq : cDual = cSym := huniq.unique hDual' hSym
  exact ⟨heq, congrArg conditionNumber heq⟩

end Papers.arxiv_2602_01713

end
