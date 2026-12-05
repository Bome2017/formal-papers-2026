module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Structural Analysis of
   Directional qLDPC Codes", arXiv:2602.19057 (v1), https://arxiv.org/abs/2602.19057. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2602_19057.QuasiCyclic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exact Dimension Collapse Criterion for `W = NE^2NE^2N` under Row Alternation

Formalizes the closed-form logical-dimension collapse law for directional qLDPC codes with word
`W = NE^2NE^2N` under row alternation, under standard Lean axioms, following Rowshan
(`arXiv:2602.19057v1`, Sections VII.D, X.E, and XI, Table III, and Appendices J–K and Q):

1. **Row-alternating commutation (`rowAlternating_commutes_wordNE2NE2N_involution`,
   `directionalCSSCodeWordNE2NE2N`)**: involution proof of CSS commutation on every even torus.
2. **Explicit QC check vectors and horizontal-sum annihilation (`qcCheckVecX_wordNE2NE2N`,
   `qcCheckVecZ_wordNE2NE2N`, `horizSumIdemp_eq_sum_range`, `horizSumIdemp_mul_torusGenU_pow`,
   `horizSumIdemp_mul_qcCheckVecX_fst`, `horizSumIdemp_mul_qcCheckVecX_snd`,
   `annihilatorPair_qcCheckVecZ_wordNE2NE2N`)**: Example 4 check polynomials, universal
   annihilation `S_u * h₀ = 0`, and unit-equivalence of `Ann(g_Z)` and `Ann(h_X)`.
3. **Cyclotomic GCD and `6 ∣ Ly` collapse (`natDegree_gcd_cyclotomicThree`,
   `finrank_ker_hxMatrix_wordNE2NE2N`, `finrank_ker_hzMatrix_wordNE2NE2N`,
   `logicalDim_wordNE2NE2N_rowAlternating_gcd`, `logicalDim_wordNE2NE2N_rowAlternating`,
   `thinRectCSSCode`, `card_dataSite_thinRect`, `logicalDim_wordNE2NE2N_thinRect`,
   `logicalDim_wordNE2NE2N_thinRect_table`)**: `k = 4` if `6 ∣ Ly` (or `6 ∣ d`), `0` otherwise.

## Source correspondence

* `_analys_dir_codes8.tex`.

## Formalization Notes

None in the `W = NE^2NE^2N` dimension-collapse analysis.
-/

public section

namespace Papers.arxiv_2602_19057

open Finset Matrix Polynomial InformationTheory

local instance instFactPrimeTwoDimCollapse : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Closed-form `k`-collapse criterion for `W = NE^2NE^2N` -/

private def revPairNE2NE2N
    (p : Fin wordNE2NE2N.length × Fin wordNE2NE2N.length) :
    Fin wordNE2NE2N.length × Fin wordNE2NE2N.length :=
  (⟨6 - p.2.1, by have := p.2.2; change _ < 7 at *; omega⟩,
    ⟨6 - p.1.1, by have := p.1.2; change _ < 7 at *; omega⟩)

private lemma revPairNE2NE2N_involutive
    (p : Fin wordNE2NE2N.length × Fin wordNE2NE2N.length) :
    revPairNE2NE2N (revPairNE2NE2N p) = p := by
  rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  change i < 7 at hi; change j < 7 at hj
  ext <;> dsimp only [revPairNE2NE2N] <;> omega

private lemma routeOffset_wordNE2NE2N_revPair :
    ∀ p : Fin wordNE2NE2N.length × Fin wordNE2NE2N.length,
      routeOffset wordNE2NE2N (revPairNE2NE2N p).1 -
        routeOffset wordNE2NE2N (revPairNE2NE2N p).2 =
      routeOffset wordNE2NE2N p.1 - routeOffset wordNE2NE2N p.2 := by decide

private lemma routeOffset_wordNE2NE2N_fixed_even :
    ∀ p : Fin wordNE2NE2N.length × Fin wordNE2NE2N.length, revPairNE2NE2N p = p →
      ((routeOffset wordNE2NE2N p.1).2 - (routeOffset wordNE2NE2N p.2).2) % 2 = 0 := by decide

/-- For `W = NE^2NE^2N`, the row-alternating layout is CSS-commuting on every even-dimension
checkerboard torus `ZMod Lx × ZMod Ly` (reversal involution proof). -/
theorem rowAlternating_commutes_wordNE2NE2N_involution (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    IsCommutingTorusLayout Lx Ly hLx hLy wordNE2NE2N (rowAlternatingLayout Lx Ly) := by
  rw [isCommutingTorusLayout_iff_dotProduct]
  intro a b
  rw [routeCheckRow_dotProduct, ← Finset.sum_product']
  have ha := Nat.even_iff.mp ((rowAlternatingLayout_eq_X_iff Lx Ly a.1).mp a.2)
  have hb := Nat.odd_iff.mp ((rowAlternatingLayout_eq_Z_iff Lx Ly b.1).mp b.2)
  have hsub := zmod_val_sub_mod_two hLy b.1.1.2 a.1.1.2
  refine Finset.sum_involution (fun p _ ↦ revPairNE2NE2N p) ?_ ?_
    (fun _ _ ↦ Finset.mem_univ _) (fun p _ ↦ revPairNE2NE2N_involutive p)
  · intro p _
    have hdiff := routeOffset_wordNE2NE2N_revPair p
    have hx := congrArg Prod.fst hdiff
    have hy := congrArg Prod.snd hdiff
    simp only [Prod.fst_sub, Prod.snd_sub] at hx hy
    rw [hx, hy]
    split_ifs <;> decide
  · intro p _ hne hfix
    have hev := routeOffset_wordNE2NE2N_fixed_even p hfix
    split_ifs at hne with hc
    · have hmod := zmod_val_intCast_mod_two hLy
        ((routeOffset wordNE2NE2N p.1).2 - (routeOffset wordNE2NE2N p.2).2)
      rw [hc.2] at hmod; omega
    · exact absurd rfl hne

/-- Directional CSS code for `W = NE^2NE^2N` with row alternation on any even torus
`ZMod Lx × ZMod Ly`. -/
def directionalCSSCodeWordNE2NE2N (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    CSSCode (ZMod 2)
      (AncillaXSite Lx Ly (rowAlternatingLayout Lx Ly))
      (AncillaZSite Lx Ly (rowAlternatingLayout Lx Ly))
      (DataSite Lx Ly) :=
  directionalCSSCode Lx Ly hLx hLy wordNE2NE2N (rowAlternatingLayout Lx Ly)
    (rowAlternating_commutes_wordNE2NE2N_involution Lx Ly hLx hLy)

theorem directionalCSSCodeWordNE2NE2N_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    directionalCSSCodeWordNE2NE2N Lx Ly hLx hLy =
      directionalCSSCode Lx Ly hLx hLy wordNE2NE2N (rowAlternatingLayout Lx Ly)
        (rowAlternating_commutes_wordNE2NE2N_involution Lx Ly hLx hLy) := by rfl

@[simp, grind =]
theorem directionalCSSCodeWordNE2NE2N_hX (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    (directionalCSSCodeWordNE2NE2N Lx Ly hLx hLy).hX =
      hxMatrix Lx Ly hLx hLy wordNE2NE2N (rowAlternatingLayout Lx Ly) := by
  rw [directionalCSSCodeWordNE2NE2N_def, directionalCSSCode_hX]

@[simp, grind =]
theorem directionalCSSCodeWordNE2NE2N_hZ (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    (directionalCSSCodeWordNE2NE2N Lx Ly hLx hLy).hZ =
      hzMatrix Lx Ly hLx hLy wordNE2NE2N (rowAlternatingLayout Lx Ly) := by
  rw [directionalCSSCodeWordNE2NE2N_def, directionalCSSCode_hZ]

private lemma sum_range_seven {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ j ∈ Finset.range 7, f j) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private lemma routeOffset_wordNE2NE2N_vals :
    routeOffset wordNE2NE2N 0 = (0, 1) ∧ routeOffset wordNE2NE2N 1 = (1, 2) ∧
    routeOffset wordNE2NE2N 2 = (3, 2) ∧ routeOffset wordNE2NE2N 3 = (4, 3) ∧
    routeOffset wordNE2NE2N 4 = (5, 4) ∧ routeOffset wordNE2NE2N 5 = (7, 4) ∧
    routeOffset wordNE2NE2N 6 = (8, 5) := by decide

/-- Explicit `X`-type QC check vector `(h₀, h₁)` for `W = NE^2NE^2N` under row alternation:
`h₀(u, v) = u v + u^2 v + u^3 v^2 + u^4 v^2` and `h₁(u, v) = 1 + u^2 v + u^4 v^2`. -/
theorem qcCheckVecX_wordNE2NE2N (mx my : ℕ) :
    qcCheckVecX mx my wordNE2NE2N =
      (torusGenU (ZMod 2) mx my * torusGenV (ZMod 2) mx my +
          torusGenU (ZMod 2) mx my ^ 2 * torusGenV (ZMod 2) mx my +
          torusGenU (ZMod 2) mx my ^ 3 * torusGenV (ZMod 2) mx my ^ 2 +
          torusGenU (ZMod 2) mx my ^ 4 * torusGenV (ZMod 2) mx my ^ 2,
        1 + torusGenU (ZMod 2) mx my ^ 2 * torusGenV (ZMod 2) mx my +
          torusGenU (ZMod 2) mx my ^ 4 * torusGenV (ZMod 2) mx my ^ 2) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := routeOffset_wordNE2NE2N_vals
  have hlen : wordNE2NE2N.length = 7 := rfl
  rw [qcCheckVecX_def]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [Fin.sum_univ_eq_sum_range (fun k ↦ if Odd (routeOffset wordNE2NE2N k).1 then
        AddMonoidAlgebra.single (qcDispX mx my (routeOffset wordNE2NE2N k)) 1 else 0),
      hlen, sum_range_seven, h0, h1, h2, h3, h4, h5, h6]
    simp only [qcDispX_def, Int.odd_iff]; norm_num
    simp only [torusGenU_def, torusGenV_def, pow_succ, pow_zero, one_mul,
      AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk]; norm_num
  · rw [Fin.sum_univ_eq_sum_range (fun k ↦ if Even (routeOffset wordNE2NE2N k).1 then
        AddMonoidAlgebra.single (qcDispX mx my (routeOffset wordNE2NE2N k)) 1 else 0),
      hlen, sum_range_seven, h0, h1, h2, h3, h4, h5, h6]
    simp only [qcDispX_def, Int.odd_iff, Int.even_iff]; norm_num
    simp only [torusGenU_def, torusGenV_def, AddMonoidAlgebra.one_def, pow_succ, pow_zero,
      one_mul, AddMonoidAlgebra.single_mul_single]; norm_num; rfl

/-- Explicit `Z`-type QC check vector `(g₀, g₁)` for `W = NE^2NE^2N` under row alternation:
`g₀(u, v) = v (1 + u^2 v + u^4 v^2)` and `g₁(u, v) = v (1 + u) (1 + u^2 v)`. -/
theorem qcCheckVecZ_wordNE2NE2N (mx my : ℕ) :
    qcCheckVecZ mx my wordNE2NE2N =
      (torusGenV (ZMod 2) mx my *
          (1 + torusGenU (ZMod 2) mx my ^ 2 * torusGenV (ZMod 2) mx my +
            torusGenU (ZMod 2) mx my ^ 4 * torusGenV (ZMod 2) mx my ^ 2),
        torusGenV (ZMod 2) mx my * (1 + torusGenU (ZMod 2) mx my) *
          (1 + torusGenU (ZMod 2) mx my ^ 2 * torusGenV (ZMod 2) mx my)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := routeOffset_wordNE2NE2N_vals
  have hlen : wordNE2NE2N.length = 7 := rfl
  rw [qcCheckVecZ_def]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [Fin.sum_univ_eq_sum_range (fun k ↦ if Even (routeOffset wordNE2NE2N k).1 then
        AddMonoidAlgebra.single (qcDispZ mx my (routeOffset wordNE2NE2N k)) 1 else 0),
      hlen, sum_range_seven, h0, h1, h2, h3, h4, h5, h6]
    ring_nf; simp only [qcDispZ_def, Int.even_iff]; norm_num
    simp only [torusGenU_def, torusGenV_def, sq, one_mul,
      AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk]; norm_num
  · rw [Fin.sum_univ_eq_sum_range (fun k ↦ if Odd (routeOffset wordNE2NE2N k).1 then
        AddMonoidAlgebra.single (qcDispZ mx my (routeOffset wordNE2NE2N k)) 1 else 0),
      hlen, sum_range_seven, h0, h1, h2, h3, h4, h5, h6]
    ring_nf; simp only [qcDispZ_def, Int.odd_iff, Int.even_iff]; norm_num
    simp only [torusGenU_def, torusGenV_def, sq, one_mul,
      AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk]; norm_num

private lemma qcRing_add_self {mx my : ℕ} (x : QCRing mx my) : x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = (1 + 1 : ZMod 2) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]

private lemma qcRing_sub_eq_add {mx my : ℕ} (x y : QCRing mx my) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (qcRing_add_self y)]

/-- Polynomial expansion `S_u = ∑_{t < mx} u^t` of `horizSumIdemp` in `QCRing mx my`. -/
theorem horizSumIdemp_eq_sum_range (mx my : ℕ) [NeZero mx] :
    horizSumIdemp (ZMod 2) mx my =
      ∑ t ∈ Finset.range mx, torusGenU (ZMod 2) mx my ^ t := by
  rw [horizSumIdemp_def]
  refine Finset.sum_bij (fun (t : ZMod mx) _ ↦ t.val)
    (fun t _ ↦ Finset.mem_range.mpr (ZMod.val_lt t))
    (fun _ _ _ _ h ↦ ZMod.val_injective mx h)
    (fun k hk ↦ ⟨(k : ZMod mx), Finset.mem_univ _,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
    (fun t _ ↦ ?_)
  rw [torusGenU_pow_nat, ZMod.natCast_zmod_val]

/-- Horizontal shift invariance `S_u * u^k = S_u` for all `k : ℕ`. -/
theorem horizSumIdemp_mul_torusGenU_pow (mx my : ℕ) [NeZero mx] (k : ℕ) :
    horizSumIdemp (ZMod 2) mx my * torusGenU (ZMod 2) mx my ^ k =
      horizSumIdemp (ZMod 2) mx my := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, mul_comm (horizSumIdemp (ZMod 2) mx my),
      torusGenU_mul_horizSumIdemp, ih]

/-- Universal annihilation of `h₀` by the horizontal sum `S_u` for `W = NE^2NE^2N`:
`S_u * h₀ = 0` on every coarse torus `ZMod mx × ZMod my`. -/
theorem horizSumIdemp_mul_qcCheckVecX_fst (mx my : ℕ) [NeZero mx] :
    horizSumIdemp (ZMod 2) mx my * (qcCheckVecX mx my wordNE2NE2N).1 = 0 := by
  rw [qcCheckVecX_wordNE2NE2N]; dsimp only
  let S := horizSumIdemp (ZMod 2) mx my
  have hu1 : S * torusGenU (ZMod 2) mx my = S := by
    simpa using horizSumIdemp_mul_torusGenU_pow mx my 1
  have hu2 := horizSumIdemp_mul_torusGenU_pow mx my 2
  have hu3 := horizSumIdemp_mul_torusGenU_pow mx my 3
  have hu4 := horizSumIdemp_mul_torusGenU_pow mx my 4
  calc S * (torusGenU (ZMod 2) mx my * torusGenV (ZMod 2) mx my +
          torusGenU (ZMod 2) mx my ^ 2 * torusGenV (ZMod 2) mx my +
          torusGenU (ZMod 2) mx my ^ 3 * torusGenV (ZMod 2) mx my ^ 2 +
          torusGenU (ZMod 2) mx my ^ 4 * torusGenV (ZMod 2) mx my ^ 2)
      = (S * torusGenU (ZMod 2) mx my) * torusGenV (ZMod 2) mx my +
          (S * torusGenU (ZMod 2) mx my ^ 2) * torusGenV (ZMod 2) mx my +
          (S * torusGenU (ZMod 2) mx my ^ 3) * torusGenV (ZMod 2) mx my ^ 2 +
          (S * torusGenU (ZMod 2) mx my ^ 4) * torusGenV (ZMod 2) mx my ^ 2 := by ring
    _ = (S * torusGenV (ZMod 2) mx my + S * torusGenV (ZMod 2) mx my) +
          (S * torusGenV (ZMod 2) mx my ^ 2 + S * torusGenV (ZMod 2) mx my ^ 2) := by
        rw [hu1, hu2, hu3, hu4]; abel
    _ = 0 := by rw [qcRing_add_self, qcRing_add_self, add_zero]

/-- Reduction of `S_u * h₁` to `S_u * (1 + v + v^2)` for `W = NE^2NE^2N`. -/
theorem horizSumIdemp_mul_qcCheckVecX_snd (mx my : ℕ) [NeZero mx] :
    horizSumIdemp (ZMod 2) mx my * (qcCheckVecX mx my wordNE2NE2N).2 =
      horizSumIdemp (ZMod 2) mx my *
        (1 + torusGenV (ZMod 2) mx my + torusGenV (ZMod 2) mx my ^ 2) := by
  rw [qcCheckVecX_wordNE2NE2N]; dsimp only
  let S := horizSumIdemp (ZMod 2) mx my
  have hu2 := horizSumIdemp_mul_torusGenU_pow mx my 2
  have hu4 := horizSumIdemp_mul_torusGenU_pow mx my 4
  calc S * (1 + torusGenU (ZMod 2) mx my ^ 2 * torusGenV (ZMod 2) mx my +
          torusGenU (ZMod 2) mx my ^ 4 * torusGenV (ZMod 2) mx my ^ 2)
      = S + (S * torusGenU (ZMod 2) mx my ^ 2) * torusGenV (ZMod 2) mx my +
          (S * torusGenU (ZMod 2) mx my ^ 4) * torusGenV (ZMod 2) mx my ^ 2 := by ring
    _ = S * (1 + torusGenV (ZMod 2) mx my + torusGenV (ZMod 2) mx my ^ 2) := by
        rw [hu2, hu4]; ring

private lemma one_sub_torusGenU_mem_span_qcCheckVecX_wordNE2NE2N (mx my : ℕ) :
    1 - torusGenU (ZMod 2) mx my ∈
      Ideal.span ({(qcCheckVecX mx my wordNE2NE2N).1, (qcCheckVecX mx my wordNE2NE2N).2} :
        Set (QCRing mx my)) := by
  rw [Ideal.mem_span_pair]
  let u := torusGenU (ZMod 2) mx my
  let v := torusGenV (ZMod 2) mx my
  let uU := torusUnitU (ZMod 2) mx my
  let uV := torusUnitV (ZMod 2) mx my
  have hiu : (↑uU⁻¹ : QCRing mx my) * u = 1 := Units.inv_mul uU
  have hiv : (↑uV⁻¹ : QCRing mx my) * v = 1 := Units.inv_mul uV
  refine ⟨u ^ 2 * v * (↑uU⁻¹ : QCRing mx my) * (↑uV⁻¹ : QCRing mx my), 1 + u, ?_⟩
  rw [qcCheckVecX_wordNE2NE2N, qcRing_sub_eq_add]; dsimp only
  calc (u ^ 2 * v * (↑uU⁻¹ : QCRing mx my) * (↑uV⁻¹ : QCRing mx my)) *
          (u * v + u ^ 2 * v + u ^ 3 * v ^ 2 + u ^ 4 * v ^ 2) +
          (1 + u) * (1 + u ^ 2 * v + u ^ 4 * v ^ 2)
      = ((↑uU⁻¹ : QCRing mx my) * u) * ((↑uV⁻¹ : QCRing mx my) * v) *
          ((1 + u) * (u ^ 2 * v + u ^ 4 * v ^ 2)) +
          (1 + u) * (1 + u ^ 2 * v + u ^ 4 * v ^ 2) := by ring
    _ = (1 + u) * (1 + (u ^ 2 * v + u ^ 2 * v) + (u ^ 4 * v ^ 2 + u ^ 4 * v ^ 2)) := by
        rw [hiu, hiv]; ring
    _ = 1 + u := by rw [qcRing_add_self, qcRing_add_self]; ring

/-- For `W = NE^2NE^2N`, the `Z`-type and `X`-type QC check vectors have identical annihilator
ideals in `QCRing mx my`. -/
theorem annihilatorPair_qcCheckVecZ_wordNE2NE2N (mx my : ℕ) :
    annihilatorPair (qcCheckVecZ mx my wordNE2NE2N) =
      annihilatorPair (qcCheckVecX mx my wordNE2NE2N) := by
  let uU := torusUnitU (ZMod 2) mx my
  let uV := torusUnitV (ZMod 2) mx my
  have hu := annihilatorPair_eq_of_units uV⁻¹ uU (qcCheckVecZ mx my wordNE2NE2N)
  have hfst : (↑uV⁻¹ : QCRing mx my) * (qcCheckVecZ mx my wordNE2NE2N).1 =
      (qcCheckVecX mx my wordNE2NE2N).2 := by
    rw [qcCheckVecZ_wordNE2NE2N, qcCheckVecX_wordNE2NE2N]; dsimp only
    have hiv : (↑uV⁻¹ : QCRing mx my) * torusGenV (ZMod 2) mx my = 1 := Units.inv_mul uV
    rw [← mul_assoc, hiv, one_mul]
  have hsnd : (↑uU : QCRing mx my) * (qcCheckVecZ mx my wordNE2NE2N).2 =
      (qcCheckVecX mx my wordNE2NE2N).1 := by
    rw [qcCheckVecZ_wordNE2NE2N, qcCheckVecX_wordNE2NE2N, coe_torusUnitU]; dsimp only; ring
  rw [← hu, hfst, hsnd]; ext f; simp [mem_annihilatorPair_iff, and_comm]

private lemma poly_zmod_two_add_self (p : (ZMod 2)[X]) : p + p = 0 := by
  calc p + p = (1 : ZMod 2) • p + (1 : ZMod 2) • p := by simp
    _ = (1 + 1 : ZMod 2) • p := (add_smul 1 1 p).symm
    _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]

private lemma poly_zmod_two_sub_eq_add (p q : (ZMod 2)[X]) : p - q = p + q := by
  rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (poly_zmod_two_add_self q)]

/-- Over `𝔽₂[X]`, `deg gcd(1 + X + X^2, X^M - 1)` equals `2` if `3 ∣ M` and `0` otherwise. -/
theorem natDegree_gcd_cyclotomicThree (M : ℕ) :
    (EuclideanDomain.gcd (1 + X + X ^ 2 : (ZMod 2)[X]) (X ^ M - 1)).natDegree =
      if 3 ∣ M then 2 else 0 := by
  set g : (ZMod 2)[X] := 1 + X + X ^ 2
  have hdeg : g.natDegree = 2 := by
    rw [show g = X ^ 2 + X + 1 by ring]; compute_degree!
  have hg_ne : g ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hdvd3 : g ∣ X ^ 3 - 1 := ⟨1 + X, by
    rw [poly_zmod_two_sub_eq_add]
    calc X ^ 3 + (1 : (ZMod 2)[X])
        = g * (1 + X) - (X + X) - (X ^ 2 + X ^ 2) := by ring
      _ = g * (1 + X) := by rw [poly_zmod_two_add_self, poly_zmod_two_add_self]; ring⟩
  have hsplit : X ^ M - (1 : (ZMod 2)[X]) =
      X ^ (M % 3) * ((X ^ 3) ^ (M / 3) - 1) + (X ^ (M % 3) - 1) := by
    conv_lhs => rw [(Nat.div_add_mod M 3).symm, pow_add, pow_mul]
    ring
  have hpow3 : X ^ 3 - (1 : (ZMod 2)[X]) ∣ (X ^ 3) ^ (M / 3) - 1 := by
    have h := sub_dvd_pow_sub_pow (X ^ 3 : (ZMod 2)[X]) 1 (M / 3)
    rwa [one_pow] at h
  have hdvd_pow : g ∣ X ^ (M % 3) * ((X ^ 3) ^ (M / 3) - 1) :=
    dvd_mul_of_dvd_right (hdvd3.trans hpow3) (X ^ (M % 3))
  set d := EuclideanDomain.gcd g (X ^ M - 1)
  have hdg : d ∣ g := EuclideanDomain.gcd_dvd_left _ _
  have hdM : d ∣ X ^ M - 1 := EuclideanDomain.gcd_dvd_right _ _
  have hdr : d ∣ X ^ (M % 3) - 1 := (dvd_add_right (hdg.trans hdvd_pow)).mp (hsplit ▸ hdM)
  by_cases h3 : 3 ∣ M
  · have hr0 : X ^ (M % 3) - (1 : (ZMod 2)[X]) = 0 := by
      rw [Nat.mod_eq_zero_of_dvd h3, pow_zero, sub_self]
    have hdvd : g ∣ X ^ M - 1 := by rw [hsplit, hr0, add_zero]; exact hdvd_pow
    obtain ⟨u, hu⟩ := associated_of_dvd_dvd hdg (EuclideanDomain.dvd_gcd dvd_rfl hdvd)
    have hgcd_ne : d ≠ 0 := fun h0 ↦ hg_ne (by simpa [h0] using hu.symm)
    have hdu := congrArg Polynomial.natDegree hu
    rw [Polynomial.natDegree_mul hgcd_ne u.ne_zero,
      Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero, hdeg] at hdu
    simp [h3, hdu]
  · have hunit : IsUnit d := by
      apply isUnit_of_dvd_one
      have hrem : M % 3 = 1 ∨ M % 3 = 2 := by omega
      rcases hrem with hr | hr <;> rw [hr] at hdr
      · have h1 : (1 : (ZMod 2)[X]) = g + X * (X ^ 1 - 1) := by
          simp only [g, pow_one, poly_zmod_two_sub_eq_add]
          calc (1 : (ZMod 2)[X])
              = (1 + X + X ^ 2) + X * (X + 1) - (X + X) - (X ^ 2 + X ^ 2) := by ring
            _ = 1 + X + X ^ 2 + X * (X + 1) := by
                rw [poly_zmod_two_add_self, poly_zmod_two_add_self]; ring
        rw [h1]; exact dvd_add hdg (dvd_mul_of_dvd_right hdr X)
      · have h1 : (1 : (ZMod 2)[X]) = X * g + (X + 1) * (X ^ 2 - 1) := by
          simp only [g, poly_zmod_two_sub_eq_add]
          calc (1 : (ZMod 2)[X])
              = X * (1 + X + X ^ 2) + (X + 1) * (X ^ 2 + 1) -
                  (X + X) - (X ^ 2 + X ^ 2) - (X ^ 3 + X ^ 3) := by ring
            _ = X * (1 + X + X ^ 2) + (X + 1) * (X ^ 2 + 1) := by
                rw [poly_zmod_two_add_self, poly_zmod_two_add_self, poly_zmod_two_add_self]; ring
        rw [h1]; exact dvd_add (dvd_mul_of_dvd_right hdg X) (dvd_mul_of_dvd_right hdr (X + 1))
    simp [h3, Polynomial.natDegree_eq_zero_of_isUnit hunit]

private lemma finrank_annihilatorPair_qcCheckVecX_wordNE2NE2N (mx my : ℕ)
    [NeZero mx] [NeZero my] :
    Module.finrank (ZMod 2) (annihilatorPair (qcCheckVecX mx my wordNE2NE2N)) =
      (EuclideanDomain.gcd (1 + X + X ^ 2 : (ZMod 2)[X]) (X ^ my - 1)).natDegree := by
  refine finrank_annihilatorPair_of_mul_horizSumIdemp
    (qcCheckVecX mx my wordNE2NE2N).1 (qcCheckVecX mx my wordNE2NE2N).2
    (1 + X + X ^ 2 : (ZMod 2)[X])
    (one_sub_torusGenU_mem_span_qcCheckVecX_wordNE2NE2N mx my)
    (horizSumIdemp_mul_qcCheckVecX_fst mx my) ?_
  rw [horizSumIdemp_mul_qcCheckVecX_snd, embedVAlgHom_mk, map_add, map_add, map_one, map_pow,
    Polynomial.aeval_X]

/-- For `W = NE^2NE^2N` and row alternation on any even torus `ZMod Lx × ZMod Ly`,
`dim ker(H_Xᵀ) = deg gcd(1 + X + X^2, X^(Ly / 2) - 1)`. -/
theorem finrank_ker_hxMatrix_wordNE2NE2N (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    Module.finrank (ZMod 2)
        (LinearMap.ker (hxMatrix Lx Ly hLx hLy wordNE2NE2N
          (rowAlternatingLayout Lx Ly))ᵀ.mulVecLin) =
      (EuclideanDomain.gcd (1 + X + X ^ 2 : (ZMod 2)[X]) (X ^ (Ly / 2) - 1)).natDegree := by
  obtain ⟨mx, rfl⟩ := even_iff_exists_two_mul.mp hLx
  obtain ⟨my, rfl⟩ := even_iff_exists_two_mul.mp hLy
  have : NeZero mx := ⟨fun h ↦ NeZero.ne (2 * mx) (by simp [h])⟩
  have : NeZero my := ⟨fun h ↦ NeZero.ne (2 * my) (by simp [h])⟩
  rw [Nat.mul_div_right my (by decide), finrank_ker_hxMatrix_transpose,
    finrank_annihilatorPair_qcCheckVecX_wordNE2NE2N]

/-- For `W = NE^2NE^2N` and row alternation on any even torus `ZMod Lx × ZMod Ly`,
`dim ker(H_Zᵀ) = deg gcd(1 + X + X^2, X^(Ly / 2) - 1)`. -/
theorem finrank_ker_hzMatrix_wordNE2NE2N (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    Module.finrank (ZMod 2)
        (LinearMap.ker (hzMatrix Lx Ly hLx hLy wordNE2NE2N
          (rowAlternatingLayout Lx Ly))ᵀ.mulVecLin) =
      (EuclideanDomain.gcd (1 + X + X ^ 2 : (ZMod 2)[X]) (X ^ (Ly / 2) - 1)).natDegree := by
  obtain ⟨mx, rfl⟩ := even_iff_exists_two_mul.mp hLx
  obtain ⟨my, rfl⟩ := even_iff_exists_two_mul.mp hLy
  have : NeZero mx := ⟨fun h ↦ NeZero.ne (2 * mx) (by simp [h])⟩
  have : NeZero my := ⟨fun h ↦ NeZero.ne (2 * my) (by simp [h])⟩
  rw [Nat.mul_div_right my (by decide), finrank_ker_hzMatrix_transpose,
    annihilatorPair_qcCheckVecZ_wordNE2NE2N, finrank_annihilatorPair_qcCheckVecX_wordNE2NE2N]

/-- Cyclotomic GCD formula for the logical dimension of `W = NE^2NE^2N` under row alternation:
`k = 2 * deg gcd(1 + X + X^2, X^(Ly / 2) - 1)`. -/
theorem logicalDim_wordNE2NE2N_rowAlternating_gcd (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    (directionalCSSCodeWordNE2NE2N Lx Ly hLx hLy).logicalDim =
      2 * (EuclideanDomain.gcd (1 + X + X ^ 2 : (ZMod 2)[X]) (X ^ (Ly / 2) - 1)).natDegree := by
  rw [directionalCSSCodeWordNE2NE2N_def, logicalDim_directionalCSSCode_eq_deps,
    finrank_ker_hxMatrix_wordNE2NE2N, finrank_ker_hzMatrix_wordNE2NE2N, two_mul]

/-- Exact `k`-collapse criterion for `W = NE^2NE^2N` under row alternation on any even torus
`ZMod Lx × ZMod Ly`: `k = 4` if `6 ∣ Ly`, and `k = 0` otherwise. -/
theorem logicalDim_wordNE2NE2N_rowAlternating (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    (directionalCSSCodeWordNE2NE2N Lx Ly hLx hLy).logicalDim = if 6 ∣ Ly then 4 else 0 := by
  rw [logicalDim_wordNE2NE2N_rowAlternating_gcd, natDegree_gcd_cyclotomicThree]
  obtain ⟨my, rfl⟩ := even_iff_exists_two_mul.mp hLy
  rw [Nat.mul_div_right my (by decide)]
  have hdvd : (3 ∣ my) ↔ (6 ∣ 2 * my) := by omega
  by_cases h6 : 6 ∣ 2 * my <;> simp [hdvd, h6]

/-- Thin-rectangle `(2d × d)` directional CSS code for `W = NE^2NE^2N` with `d` even and row
alternation. -/
def thinRectCSSCode (d : ℕ) [NeZero d] (hd : Even d) :
    CSSCode (ZMod 2)
      (AncillaXSite (2 * d) d (rowAlternatingLayout (2 * d) d))
      (AncillaZSite (2 * d) d (rowAlternatingLayout (2 * d) d))
      (DataSite (2 * d) d) :=
  directionalCSSCodeWordNE2NE2N (2 * d) d (even_two_mul d) hd

theorem thinRectCSSCode_def (d : ℕ) [NeZero d] (hd : Even d) :
    thinRectCSSCode d hd = directionalCSSCodeWordNE2NE2N (2 * d) d (even_two_mul d) hd := by rfl

/-- On a `(2d × d)` thin rectangle (`d` even), the number of data qubits is `n = d^2`. -/
theorem card_dataSite_thinRect (d : ℕ) [NeZero d] (hd : Even d) :
    Fintype.card (DataSite (2 * d) d) = d ^ 2 := by
  rw [card_dataSite (2 * d) d (even_two_mul d) hd, show 2 * d * d = 2 * d ^ 2 by ring,
    Nat.mul_div_right _ (by decide)]

/-- Exact `k`-collapse criterion on `(2d × d)` thin rectangles (`d` even):
`k = 4` when `6 ∣ d`, and `k = 0` when `¬ (6 ∣ d)`. -/
theorem logicalDim_wordNE2NE2N_thinRect (d : ℕ) [NeZero d] (hd : Even d) :
    (thinRectCSSCode d hd).logicalDim = if 6 ∣ d then 4 else 0 := by
  rw [thinRectCSSCode_def]
  exact logicalDim_wordNE2NE2N_rowAlternating (2 * d) d (even_two_mul d) hd

/-- Explicit dimension-collapse values `d ∈ {6, 8, 10, 12, 14, 18}` on `(2d × d)` thin
rectangles. -/
theorem logicalDim_wordNE2NE2N_thinRect_table :
    (thinRectCSSCode 6 (by decide)).logicalDim = 4 ∧
    (thinRectCSSCode 8 (by decide)).logicalDim = 0 ∧
    (thinRectCSSCode 10 (by decide)).logicalDim = 0 ∧
    (thinRectCSSCode 12 (by decide)).logicalDim = 4 ∧
    (thinRectCSSCode 14 (by decide)).logicalDim = 0 ∧
    (thinRectCSSCode 18 (by decide)).logicalDim = 4 := by
  simp only [logicalDim_wordNE2NE2N_thinRect]; decide

end Papers.arxiv_2602_19057
