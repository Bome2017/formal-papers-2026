module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, Clélia de Mulatier, "A formal framework for higher-order spin
   models via hypergraphs, polymatroids, and the Tutte polynomial", arXiv:2608.14628,
   https://arxiv.org/abs/2608.14628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Polymatroid.Basic
public import Papers.arxiv_2608_14628.RankFunction

import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Related Polynomials and Specializations of the Rank Generating Function

This module formalizes Section 5.1 of Berrekkal, Ellis-Monaghan, Moody, and de Mulatier,
*A formal framework for higher-order spin models via hypergraphs, polymatroids, and the Tutte
polynomial* (`arXiv:2608.14628v1`), together with bridges relating hypergraphical model partition
functions and rank polynomials to polymatroid and matroid invariants.

## Main declarations

- `poincarePoly`, `poincarePoly_def`, `poincareCharPoly_def`: the Poincaré polynomial
  `τ(λ, η; r)` of a polymatroid and its characteristic polynomial specialization at `η = 0`.
- `isKPolymatroid_rk_le_mul_card`, `kPolymatroidTuttePoly`, `kPolymatroidTuttePoly_def`:
  cardinality rank bound and the `k`-polymatroid Tutte polynomial `T_k(P; x, y)`.
- `multivariateTutte`, `multivariateTutte_def`: the multivariate Tutte polynomial
  `Z̃_Tutte(q, v; M)` of a finite matroid.
- `rankGenFunc_eq_poincarePoly`, `rankGenFunc_eq_kPolymatroidTuttePoly`,
  `rankGenFunc_eq_kPolymatroidTuttePoly_real`, `rankGenFunc_eq_multivariateTutte`: specializations
  of the rank generating function `Z̃` to `τ`, `T_k`, and `Z̃_Tutte`.
- `evalRankPoly_eq_poincarePoly_of_polymatroid`,
  `evalRankPoly_eq_poincarePoly_of_polymatroid_nat`,
  `partitionFunction_eq_poincarePoly_of_polymatroid`, `partitionFunction_const_eq_poincarePoly`,
  `evalRankPoly_eq_multivariateTutte_of_matroid`,
  `partitionFunction_eq_multivariateTutte_of_matroid`: model-level bridges from hypergraphical
  models whose rank functions match a polymatroid or matroid.

## Source correspondence

In `mainaxv.tex` (`arXiv:2608.14628v1`):
- `\label{def:Helgason_poincare}`: `poincarePoly`, `poincarePoly_def`, `poincareCharPoly_def`.
- `\label{def:bem_Tk}`: `kPolymatroidTuttePoly`, `kPolymatroidTuttePoly_def`.
- `\label{def:multi_tutte}`: `multivariateTutte`, `multivariateTutte_def`.
- `\label{prop:rankpoly_specializations}`: `rankGenFunc_eq_poincarePoly`,
  `rankGenFunc_eq_kPolymatroidTuttePoly`, `rankGenFunc_eq_kPolymatroidTuttePoly_real`,
  `rankGenFunc_eq_multivariateTutte`.

## Formalization Notes

None in this module. For Part (2) of `\label{prop:rankpoly_specializations}`,
`rankGenFunc_eq_kPolymatroidTuttePoly` parameterizes `v = w ^ k` cleanly for nonzero `q, w : ℂ`
to avoid complex fractional-power branch cuts, while `rankGenFunc_eq_kPolymatroidTuttePoly_real`
records the positive-real specialization `v > 0` with `w = v ^ (1 / k)`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_14628

/-! ### 1. Poincaré, k-Polymatroid Tutte, and Multivariate Tutte Polynomials -/

section Definitions

/-- The Poincaré polynomial `τ(λ, η; r) = ∑_{A ⊆ E} (η - 1)^{|A|} λ^{r(E) - r(A)}` of a
polymatroid `P` (`def:Helgason_poincare`). -/
noncomputable def poincarePoly {E : Type*} (P : Polymatroid E) (lam eta : ℂ) : ℂ :=
  ∑ A ∈ P.finite_ground.toFinset.powerset, (eta - 1) ^ #A * lam ^ (P.r - P.rk (A : Set E))

/-- Definitional unfolding of `poincarePoly`. -/
lemma poincarePoly_def {E : Type*} (P : Polymatroid E) (lam eta : ℂ) :
    poincarePoly P lam eta =
      ∑ A ∈ P.finite_ground.toFinset.powerset,
        (eta - 1) ^ #A * lam ^ (P.r - P.rk (A : Set E)) := by
  rfl

/-- Characteristic polynomial specialization `τ(λ, 0; r)` (`def:Helgason_poincare`). -/
lemma poincareCharPoly_def {E : Type*} (P : Polymatroid E) (lam : ℂ) :
    poincarePoly P lam 0 =
      ∑ A ∈ P.finite_ground.toFinset.powerset,
        (-1 : ℂ) ^ #A * lam ^ (P.r - P.rk (A : Set E)) := by
  simp only [poincarePoly_def, zero_sub]

/-- In a `k`-polymatroid `P`, every finite set `A` satisfies `P.rk A ≤ k * #A`. -/
lemma isKPolymatroid_rk_le_mul_card {E : Type*} {P : Polymatroid E} {k : ℕ}
    (hP : P.IsKPolymatroid k) (A : Finset E) : P.rk (A : Set E) ≤ k * #A := by
  have hnc : ((A : Set E) ∩ P.E).ncard ≤ #A := by
    rw [← Set.ncard_coe_finset A]
    exact Set.ncard_le_ncard Set.inter_subset_left (Finset.finite_toSet A)
  exact (hP.rk_le_mul_ncard (A : Set E)).trans (Nat.mul_le_mul_left k hnc)

/-- The `k`-polymatroid Tutte polynomial
`T_k(P; x, y) = ∑_{A ⊆ E} (x - 1)^{r(E) - r(A)} (y - 1)^{k|A| - r(A)}` (`def:bem_Tk`). -/
noncomputable def kPolymatroidTuttePoly {E : Type*} (P : Polymatroid E) (k : ℕ)
    (x y : ℂ) : ℂ :=
  ∑ A ∈ P.finite_ground.toFinset.powerset,
    (x - 1) ^ (P.r - P.rk (A : Set E)) * (y - 1) ^ (k * #A - P.rk (A : Set E))

/-- Definitional unfolding of `kPolymatroidTuttePoly`. -/
lemma kPolymatroidTuttePoly_def {E : Type*} (P : Polymatroid E) (k : ℕ) (x y : ℂ) :
    kPolymatroidTuttePoly P k x y =
      ∑ A ∈ P.finite_ground.toFinset.powerset,
        (x - 1) ^ (P.r - P.rk (A : Set E)) * (y - 1) ^ (k * #A - P.rk (A : Set E)) := by
  rfl

/-- The multivariate Tutte polynomial
`Z̃_Tutte(q, v; M) = ∑_{A ⊆ E} q^{-r(A)} ∏_{e ∈ A} v_e` of a finite matroid `M`
(`def:multi_tutte`). -/
noncomputable def multivariateTutte {E : Type*} (M : Matroid E) [M.Finite]
    (q : ℂ) (v : E → ℂ) : ℂ :=
  ∑ A ∈ M.ground_finite.toFinset.powerset, q ^ (-(M.rk (A : Set E) : ℂ)) * ∏ e ∈ A, v e

/-- Definitional unfolding of `multivariateTutte`. -/
lemma multivariateTutte_def {E : Type*} (M : Matroid E) [M.Finite] (q : ℂ) (v : E → ℂ) :
    multivariateTutte M q v =
      ∑ A ∈ M.ground_finite.toFinset.powerset, q ^ (-(M.rk (A : Set E) : ℂ)) * ∏ e ∈ A, v e := by
  rfl

end Definitions

/-! ### 2. Rank Generating Function Specializations (`prop:rankpoly_specializations`) -/

section Specializations

/-- Specialization to the Poincaré polynomial (`prop:rankpoly_specializations`, part 1):
for a polymatroid `P` and `q ≠ 0`, `Z̃(q, (η - 1)_{e ∈ E}; P.rk) = q^{-P.r} τ(q, η; P.rk)`. -/
theorem rankGenFunc_eq_poincarePoly {E : Type*} (P : Polymatroid E) (q eta : ℂ) (hq : q ≠ 0) :
    rankGenFunc q (fun _ ↦ eta - 1) P.finite_ground.toFinset
        (fun A ↦ ((P.rk (A : Set E) : ℝ) : WithTop ℝ)) =
      q ^ (-(P.r : ℂ)) * poincarePoly P q eta := by
  rw [rankGenFunc_def, poincarePoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [rankPow_coe, Finset.prod_const]
  have ha : P.rk (A : Set E) ≤ P.r := P.rk_le_r (A : Set E)
  have hpow : q ^ (-(P.r : ℂ)) * q ^ (P.r - P.rk (A : Set E)) =
      q ^ (-(P.rk (A : Set E) : ℂ)) := by
    rw [← Complex.cpow_natCast q (P.r - P.rk (A : Set E)), ← Complex.cpow_add _ _ hq]
    congr 1
    rw [Nat.cast_sub ha]
    ring
  have hcast : (-((P.rk (A : Set E) : ℝ)) : ℂ) = -(P.rk (A : Set E) : ℂ) := by push_cast; rfl
  rw [hcast, ← hpow]
  ring

/-- Specialization to the `k`-polymatroid Tutte polynomial
(`prop:rankpoly_specializations`, part 2): for a `k`-polymatroid `P` and nonzero `q, w : ℂ`,
setting `v = w ^ k` yields `Z̃(q, w^k; P.rk) = (w / q)^{P.r} T_k(P; 1 + q / w, 1 + w)`. -/
theorem rankGenFunc_eq_kPolymatroidTuttePoly {E : Type*} (P : Polymatroid E) {k : ℕ}
    (hP : P.IsKPolymatroid k) (q w : ℂ) (hq : q ≠ 0) (hw : w ≠ 0) :
    rankGenFunc q (fun _ ↦ w ^ k) P.finite_ground.toFinset
        (fun A ↦ ((P.rk (A : Set E) : ℝ) : WithTop ℝ)) =
      (w / q) ^ P.r * kPolymatroidTuttePoly P k (1 + q / w) (1 + w) := by
  rw [rankGenFunc_def, kPolymatroidTuttePoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [rankPow_coe, Finset.prod_const, ← pow_mul]
  have hcast : (-((P.rk (A : Set E) : ℝ)) : ℂ) = -(P.rk (A : Set E) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.cpow_neg, Complex.cpow_natCast, add_sub_cancel_left, add_sub_cancel_left]
  have haR : P.rk (A : Set E) ≤ P.r := P.rk_le_r (A : Set E)
  have haK : P.rk (A : Set E) ≤ k * #A := isKPolymatroid_rk_le_mul_card hP A
  have hRsplit : (w / q) ^ P.r =
      (w / q) ^ (P.r - P.rk (A : Set E)) * (w / q) ^ P.rk (A : Set E) := by
    rw [← pow_add, Nat.sub_add_cancel haR]
  have hcancel : (w / q) ^ (P.r - P.rk (A : Set E)) * (q / w) ^ (P.r - P.rk (A : Set E)) = 1 := by
    have h1 : w / q * (q / w) = 1 := by field_simp [hq, hw]
    rw [← mul_pow, h1, one_pow]
  have hKsplit : w ^ P.rk (A : Set E) * w ^ (k * #A - P.rk (A : Set E)) = w ^ (k * #A) := by
    rw [← pow_add, Nat.add_sub_of_le haK]
  calc
    (q ^ P.rk (A : Set E))⁻¹ * w ^ (k * #A)
      = (q ^ P.rk (A : Set E))⁻¹ * (w ^ P.rk (A : Set E) * w ^ (k * #A - P.rk (A : Set E))) := by
        rw [hKsplit]
    _ = 1 * ((w / q) ^ P.rk (A : Set E) * w ^ (k * #A - P.rk (A : Set E))) := by
        rw [one_mul, div_pow, div_eq_mul_inv]; ring
    _ = ((w / q) ^ (P.r - P.rk (A : Set E)) * (q / w) ^ (P.r - P.rk (A : Set E))) *
          ((w / q) ^ P.rk (A : Set E) * w ^ (k * #A - P.rk (A : Set E))) := by
        rw [hcancel]
    _ = (w / q) ^ P.r *
          ((q / w) ^ (P.r - P.rk (A : Set E)) * w ^ (k * #A - P.rk (A : Set E))) := by
        rw [hRsplit]; ring

/-- Positive-real specialization of the `k`-polymatroid Tutte formula
(`prop:rankpoly_specializations`, part 2): for `0 < k`, `0 < v : ℝ`, and `q ≠ 0`, setting
`w = v ^ (1 / k)` gives
`Z̃(q, v; P.rk) = (v^{1/k} / q)^{P.r} T_k(P; 1 + q/v^{1/k}, 1 + v^{1/k})`. -/
theorem rankGenFunc_eq_kPolymatroidTuttePoly_real {E : Type*} (P : Polymatroid E) {k : ℕ}
    (hP : P.IsKPolymatroid k) (hk : 0 < k) (q : ℂ) (hq : q ≠ 0) {v : ℝ} (hv : 0 < v) :
    rankGenFunc q (fun _ ↦ (v : ℂ)) P.finite_ground.toFinset
        (fun A ↦ ((P.rk (A : Set E) : ℝ) : WithTop ℝ)) =
      (((v ^ (1 / (k : ℝ)) : ℝ) : ℂ) / q) ^ P.r *
        kPolymatroidTuttePoly P k
          (1 + q / ((v ^ (1 / (k : ℝ)) : ℝ) : ℂ))
          (1 + ((v ^ (1 / (k : ℝ)) : ℝ) : ℂ)) := by
  let w : ℂ := ((v ^ (1 / (k : ℝ)) : ℝ) : ℂ)
  have hw_pos : 0 < v ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hv _
  have hw_ne : w ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
  have hwk : w ^ k = (v : ℂ) := by
    have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hr : (v ^ (1 / (k : ℝ))) ^ k = v := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le, one_div_mul_cancel hkpos, Real.rpow_one]
    dsimp only [w]
    rw [← Complex.ofReal_pow, hr]
  have h := rankGenFunc_eq_kPolymatroidTuttePoly P hP q w hq hw_ne
  rwa [hwk] at h

/-- Specialization to the multivariate Tutte polynomial (`prop:rankpoly_specializations`, part 3):
for any finite matroid `M`, `Z̃(q, v; M.rk) = Z̃_Tutte(q, v; M)`. -/
theorem rankGenFunc_eq_multivariateTutte {E : Type*} (M : Matroid E) [M.Finite]
    (q : ℂ) (v : E → ℂ) :
    rankGenFunc q v M.ground_finite.toFinset (fun A ↦ ((M.rk (A : Set E) : ℝ) : WithTop ℝ)) =
      multivariateTutte M q v := by
  rw [rankGenFunc_def, multivariateTutte_def]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [rankPow_coe]
  push_cast
  rfl

end Specializations

/-! ### 3. Model Rank Bridges to Poincaré and Multivariate Tutte Polynomials -/

section ModelBridges

/-- If a hypergraphical model `M` with `1 < |S|` has rank function matching a polymatroid `P` on
`H.edges`, then `P.r ≤ #H.verts`. -/
lemma polymatroid_r_le_card_verts_of_rankFunc_eq {V E S : Type*} {H : MultisetHypergraph V E}
    (M : HypergraphicalModel H S) (hq : 1 < Nat.card S) (P : Polymatroid E)
    (hE : P.E = (H.edges : Set E))
    (hr : ∀ A ⊆ H.edges, M.rankFunc A = ((P.rk (A : Set E) : ℝ) : WithTop ℝ)) :
    P.r ≤ #H.verts := by
  have hEdges := hr H.edges le_rfl
  rw [← hE, P.rk_ground] at hEdges
  have hne : M.countingFunc H.edges ≠ 0 := by
    rw [ne_eq, ← M.rankFunc_eq_top_iff H.edges, hEdges]
    exact WithTop.coe_ne_top
  rw [M.rankFunc_def, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, WithTop.coe_eq_coe] at hEdges
  have hqR : (1 : ℝ) < (Nat.card S : ℝ) := by exact_mod_cast hq
  have hR1 : (1 : ℝ) ≤ (M.countingFunc H.edges : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)
  have hlog : 0 ≤ Real.logb (Nat.card S : ℝ) (M.countingFunc H.edges : ℝ) :=
    Real.logb_nonneg hqR hR1
  have hle : (P.r : ℝ) ≤ (#H.verts : ℝ) := by linarith
  exact_mod_cast hle

/-- Evaluation of `M.evalRankPoly` at constant `eta - 1` when `M.rankFunc` matches a polymatroid
`P` on `H.edges`, expressed as `|S|^{|V| - P.r} τ(|S|, eta; P)`. -/
theorem evalRankPoly_eq_poincarePoly_of_polymatroid {V E S : Type*} {H : MultisetHypergraph V E}
    (M : HypergraphicalModel H S) (hq : 1 < Nat.card S) (P : Polymatroid E)
    (hE : P.E = (H.edges : Set E))
    (hr : ∀ A ⊆ H.edges, M.rankFunc A = ((P.rk (A : Set E) : ℝ) : WithTop ℝ)) (eta : ℂ) :
    M.evalRankPoly (fun _ ↦ eta - 1) =
      (Nat.card S : ℂ) ^ ((#H.verts : ℤ) - (P.r : ℤ)) *
        poincarePoly P (Nat.card S : ℂ) eta := by
  have hq0 : (Nat.card S : ℂ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hq).ne'
  have hfin : P.finite_ground.toFinset = H.edges := by
    ext e
    simp [hE]
  rw [M.evalRankPoly_eq_rankGenFunc hq, rankGenFunc_congr (fun _ _ ↦ rfl) hr, ← hfin,
    rankGenFunc_eq_poincarePoly P (Nat.card S : ℂ) eta hq0, ← mul_assoc]
  congr 1
  have hneg : (Nat.card S : ℂ) ^ (-(P.r : ℂ)) = (Nat.card S : ℂ) ^ (-(P.r : ℤ)) := by
    rw [← Complex.cpow_intCast, Int.cast_neg, Int.cast_natCast]
  rw [← zpow_natCast, hneg, ← zpow_add₀ hq0, ← sub_eq_add_neg]

/-- Natural-exponent form of `evalRankPoly_eq_poincarePoly_of_polymatroid`, using
`P.r ≤ #H.verts`. -/
theorem evalRankPoly_eq_poincarePoly_of_polymatroid_nat {V E S : Type*}
    {H : MultisetHypergraph V E} (M : HypergraphicalModel H S) (hq : 1 < Nat.card S)
    (P : Polymatroid E) (hE : P.E = (H.edges : Set E))
    (hr : ∀ A ⊆ H.edges, M.rankFunc A = ((P.rk (A : Set E) : ℝ) : WithTop ℝ)) (eta : ℂ) :
    M.evalRankPoly (fun _ ↦ eta - 1) =
      (Nat.card S : ℂ) ^ (#H.verts - P.r) * poincarePoly P (Nat.card S : ℂ) eta := by
  have hle : P.r ≤ #H.verts := polymatroid_r_le_card_verts_of_rankFunc_eq M hq P hE hr
  rw [evalRankPoly_eq_poincarePoly_of_polymatroid M hq P hE hr eta, ← Int.ofNat_sub hle,
    zpow_natCast]

/-- Partition function of a boolean hypergraphical model `M` whose rank function matches a
polymatroid `P` on `H.edges`, when `exp (g e) = eta` on every edge `e ∈ H.edges`. -/
theorem partitionFunction_eq_poincarePoly_of_polymatroid {V E S : Type*} [Finite S]
    {H : MultisetHypergraph V E} (M : HypergraphicalModel H S) (hM : M.IsBoolean)
    (hq : 1 < Nat.card S) (P : Polymatroid E) (hE : P.E = (H.edges : Set E))
    (hr : ∀ A ⊆ H.edges, M.rankFunc A = ((P.rk (A : Set E) : ℝ) : WithTop ℝ))
    (eta : ℂ) (g : E → ℂ) (hg : ∀ e ∈ H.edges, Complex.exp (g e) = eta) :
    M.partitionFunction g =
      (Nat.card S : ℂ) ^ ((#H.verts : ℤ) - (P.r : ℤ)) *
        poincarePoly P (Nat.card S : ℂ) eta := by
  rw [M.partitionFunction_eq_evalRankPoly hM g,
    M.evalRankPoly_congr (v₂ := fun _ ↦ eta - 1) fun e he ↦ by rw [hg e he]]
  exact evalRankPoly_eq_poincarePoly_of_polymatroid M hq P hE hr eta

/-- Constant-coupling specialization of `partitionFunction_eq_poincarePoly_of_polymatroid` when
`exp g₀ = eta`. -/
theorem partitionFunction_const_eq_poincarePoly {V E S : Type*} [Finite S]
    {H : MultisetHypergraph V E} (M : HypergraphicalModel H S) (hM : M.IsBoolean)
    (hq : 1 < Nat.card S) (P : Polymatroid E) (hE : P.E = (H.edges : Set E))
    (hr : ∀ A ⊆ H.edges, M.rankFunc A = ((P.rk (A : Set E) : ℝ) : WithTop ℝ))
    (g₀ eta : ℂ) (hg₀ : Complex.exp g₀ = eta) :
    M.partitionFunction (fun _ ↦ g₀) =
      (Nat.card S : ℂ) ^ ((#H.verts : ℤ) - (P.r : ℤ)) *
        poincarePoly P (Nat.card S : ℂ) eta :=
  partitionFunction_eq_poincarePoly_of_polymatroid M hM hq P hE hr eta (fun _ ↦ g₀)
    fun _ _ ↦ hg₀

/-- Evaluation of `M.evalRankPoly v` when `M.rankFunc` matches a finite matroid `mat` on
`H.edges`, recovering `|S|^{|V|} Z̃_Tutte(|S|, v; mat)`. -/
theorem evalRankPoly_eq_multivariateTutte_of_matroid {V E S : Type*} {H : MultisetHypergraph V E}
    (M : HypergraphicalModel H S) (hq : 1 < Nat.card S)
    (mat : Matroid E) [mat.Finite] (hE : mat.E = (H.edges : Set E))
    (hr : ∀ A ⊆ H.edges, M.rankFunc A = ((mat.rk (A : Set E) : ℝ) : WithTop ℝ)) (v : E → ℂ) :
    M.evalRankPoly v =
      (Nat.card S : ℂ) ^ #H.verts * multivariateTutte mat (Nat.card S : ℂ) v := by
  have hfin : mat.ground_finite.toFinset = H.edges := by
    ext e
    simp [hE]
  rw [M.evalRankPoly_eq_rankGenFunc hq v, rankGenFunc_congr (fun _ _ ↦ rfl) hr, ← hfin,
    rankGenFunc_eq_multivariateTutte]

/-- Partition function of a boolean hypergraphical model `M` whose rank function matches a finite
matroid `mat` on `H.edges`, recovering `|S|^{|V|} Z̃_Tutte(|S|, (exp (g e) - 1)_{e ∈ E}; mat)`. -/
theorem partitionFunction_eq_multivariateTutte_of_matroid {V E S : Type*} [Finite S]
    {H : MultisetHypergraph V E} (M : HypergraphicalModel H S) (hM : M.IsBoolean)
    (hq : 1 < Nat.card S) (mat : Matroid E) [mat.Finite] (hE : mat.E = (H.edges : Set E))
    (hr : ∀ A ⊆ H.edges, M.rankFunc A = ((mat.rk (A : Set E) : ℝ) : WithTop ℝ)) (g : E → ℂ) :
    M.partitionFunction g =
      (Nat.card S : ℂ) ^ #H.verts *
        multivariateTutte mat (Nat.card S : ℂ) (fun e ↦ Complex.exp (g e) - 1) := by
  rw [M.partitionFunction_eq_evalRankPoly hM g]
  exact evalRankPoly_eq_multivariateTutte_of_matroid M hq mat hE hr _

end ModelBridges

end Papers.arxiv_2608_14628
