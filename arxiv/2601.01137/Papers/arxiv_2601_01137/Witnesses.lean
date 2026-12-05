module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Single-Shot and Few-Shot
   Decoding via Stabilizer Redundancy in Bivariate Bicycle Codes", arXiv:2601.01137 (v1),
   https://arxiv.org/abs/2601.01137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01137.SingleShotDecoding

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.AdjoinRoot

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

This module constructs concrete, non-degenerate instances on canonical `QuantumCoding.CSSCode` and
`CoprimeBBCode` carriers proving that all headline theorems in `Papers/arxiv_2601_01137/` have
jointly satisfiable hypotheses on genuine codes:

* `Papers.arxiv_2601_01137.witnessCSS`, `Papers.arxiv_2601_01137.witness_css_syndromeCode`:
  a non-trivial `[[6, 2, 2]]` CSS code with three distinct weight-`4` checks per sector,
  `Commutes`, `0 < logicalDim`, `0 < redundancyX`, `0 < redundancyZ`, and explicit left-nullspace
  basis matrices `RX = RZ = ![![1, 1, 1]]`.
* `Papers.arxiv_2601_01137.witnessSelfRecipBB`,
  `Papers.arxiv_2601_01137.witness_coprimeBB_theorem1`:
  a self-reciprocal `N = 15 = 3 * 5` coprime BB code (`a(z) = 1 + z + z^2`, `b(z) = 1 + z^3`,
  `g(z) = 1 + z + z^2 = g*(z)`) witnessing Theorem 1 (`C_S^Z = C_S^X`, `k = 4`, `rX = rZ = 2`).
* `Papers.arxiv_2601_01137.witnessBB15`, `Papers.arxiv_2601_01137.witness_bch_bound`,
  `Papers.arxiv_2601_01137.witness_singleton_bound`,
  `Papers.arxiv_2601_01137.witness_oneRound_and_repeated`:
  a non-degenerate `[[30, 8, ≥ 3]]` coprime BB code (`N = 15 = 3 * 5`, `a(z) = 1 + z + z^4`,
  `b(z) = 1 + z^2 + z^8`, `g(z) = 1 + z + z^4`) witnessing Theorem 2 (BCH bound `δ = 3` via a
  primitive `15`-th root of unity in `𝔽₂[X] / (1 + X + X^4)`), Theorem 3 (Singleton bound),
  Theorem 4 (`exists_oneRound_decoders_correct` with `t_X ≥ 1`, `t_Z ≥ 1`, `t_S^X ≥ 1`,
  `t_S^Z ≥ 1`), and Theorem 5 (`repeated_comparison_condition` with `R = 3`).
-/

public section

namespace Papers.arxiv_2601_01137

open Polynomial QuantumCoding TauCeti
open scoped Matrix

/-! ### Private Algebraic Helpers -/

private lemma zmod2_poly_two : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  rcases h : x with ⟨_ | _ | k, hk⟩
  · exact absurd (h.trans (Fin.ext rfl)) hx
  · rfl
  · simp at hk

private lemma zmod2_poly_monic_of_ne_zero {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.Monic := by
  rw [Polynomial.Monic]
  exact zmod2_eq_one_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)

private lemma zmod2_gcd_eq_of_dvd {f h d : (ZMod 2)[X]} (hd0 : d ≠ 0)
    (hdf : d ∣ f) (hdh : d ∣ h) (hb : ∃ u v : (ZMod 2)[X], f * u + h * v = d) :
    EuclideanDomain.gcd f h = d := by
  have hdvd1 : d ∣ EuclideanDomain.gcd f h := EuclideanDomain.dvd_gcd hdf hdh
  obtain ⟨u, v, huv⟩ := hb
  have hdvd2 : EuclideanDomain.gcd f h ∣ d := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left f h) u)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right f h) v)
  have hg0 : EuclideanDomain.gcd f h ≠ 0 := fun h0 ↦ hd0 (zero_dvd_iff.mp (h0 ▸ hdvd2))
  exact Polynomial.eq_of_monic_of_associated
    (zmod2_poly_monic_of_ne_zero hg0) (zmod2_poly_monic_of_ne_zero hd0)
    (associated_of_dvd_dvd hdvd2 hdvd1)

private lemma polyCirculantMatrix_entry {N : ℕ} [NeZero N] (f : (ZMod 2)[X]) (i j : Fin N) :
    polyCirculantMatrix N f i j =
      polyCirculantVec N f ((ZMod.finEquiv N).toEquiv i - (ZMod.finEquiv N).toEquiv j) := by
  rw [polyCirculantMatrix_def]
  simp

private lemma val_finEquiv_eq {N : ℕ} [NeZero N] (i : Fin N) :
    ((ZMod.finEquiv N).toEquiv i : ZMod N).val = (i : ℕ) := by
  rcases N with _ | n
  · exact absurd rfl (NeZero.ne 0)
  · rfl

/-! ### Witness 1: Non-Trivial CSS Code with Stabilizer Redundancy (Section II-A) -/

/-- A `[[6, 2, 2]]` CSS code with three distinct weight-`4` checks per sector and one redundant
check per sector (`rX = rZ = 1`, `k = 2`). -/
def witnessCSS : CSSCode (Fin 6) (Fin 3) (Fin 3) where
  hX := ![![1, 1, 1, 1, 0, 0], ![0, 0, 1, 1, 1, 1], ![1, 1, 0, 0, 1, 1]]
  hZ := ![![1, 1, 1, 1, 0, 0], ![0, 0, 1, 1, 1, 1], ![1, 1, 0, 0, 1, 1]]

/-- Defining equation for `witnessCSS`. -/
theorem witnessCSS_def :
    witnessCSS =
      { hX := ![![1, 1, 1, 1, 0, 0], ![0, 0, 1, 1, 1, 1], ![1, 1, 0, 0, 1, 1]],
        hZ := ![![1, 1, 1, 1, 0, 0], ![0, 0, 1, 1, 1, 1], ![1, 1, 0, 0, 1, 1]] } := by rfl

/-- Unconditional joint-hypothesis witness for Section II-A (`SyndromeCode.lean`):
`witnessCSS` commutes, encodes `logicalDim = 2 > 0` logical qubits, has `redundancyX = 1 > 0`
and `redundancyZ = 1 > 0`, and admits explicit left-nullspace basis matrices `RX = RZ =
  ![![1, 1, 1]]`. -/
theorem witness_css_syndromeCode :
    ∃ (RX : Matrix (Fin 1) (Fin 3) (ZMod 2)) (RZ : Matrix (Fin 1) (Fin 3) (ZMod 2)),
      witnessCSS.Commutes ∧
        0 < witnessCSS.logicalDim ∧
        0 < redundancyX witnessCSS ∧
        0 < redundancyZ witnessCSS ∧
        IsLeftNullspaceBasis witnessCSS.hX RX ∧
        IsLeftNullspaceBasis witnessCSS.hZ RZ := by
  let R : Matrix (Fin 1) (Fin 3) (ZMod 2) := ![![1, 1, 1]]
  have hcomm : witnessCSS.Commutes := by
    rw [CSSCode.commutes_iff, witnessCSS_def]
    decide
  have hbasis : IsLeftNullspaceBasis witnessCSS.hX R := by
    refine ⟨?_, ?_, ?_⟩
    · rw [witnessCSS_def]; decide
    · rw [linearIndependent_unique_iff]; intro h0
      have h1 := congrFun h0 0
      simp only [R, Pi.zero_apply] at h1
      exact one_ne_zero h1
    · ext v
      simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.vecMulLinear_apply]
      constructor
      · rintro ⟨u, rfl⟩
        rw [Matrix.vecMul_vecMul, show R * witnessCSS.hX = 0 by rw [witnessCSS_def]; decide,
          Matrix.vecMul_zero]
      · intro hv
        have h0 := congrFun hv 0
        have h2 := congrFun hv 2
        rw [witnessCSS_def] at h0 h2
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h0 h2
        change v 0 * 1 + v 1 * 0 + v 2 * 1 = 0 at h0
        change v 0 * 1 + v 1 * 1 + v 2 * 0 = 0 at h2
        simp only [mul_one, mul_zero, add_zero] at h0 h2
        have hv2 : v 2 = v 0 := (CharTwo.add_eq_zero.mp h0).symm
        have hv1 : v 1 = v 0 := (CharTwo.add_eq_zero.mp h2).symm
        refine ⟨fun _ ↦ v 0, ?_⟩
        ext i
        fin_cases i <;> simp [R, Matrix.vecMul, dotProduct, hv1, hv2]
  have hbasisZ : IsLeftNullspaceBasis witnessCSS.hZ R := by
    simpa [witnessCSS_def] using hbasis
  have hrX : redundancyX witnessCSS = 1 := redundancyX_eq_rows hbasis
  have hrZ : redundancyZ witnessCSS = 1 := redundancyZ_eq_rows hbasisZ
  have hrkX : witnessCSS.hX.rank = 2 := by
    have hdef := redundancyX_def witnessCSS
    rw [Fintype.card_fin, hrX] at hdef
    have hle : witnessCSS.hX.rank ≤ 3 := by simpa using witnessCSS.hX.rank_le_card_height
    omega
  have hrkZ : witnessCSS.hZ.rank = 2 := by
    have hdef := redundancyZ_def witnessCSS
    rw [Fintype.card_fin, hrZ] at hdef
    have hle : witnessCSS.hZ.rank ≤ 3 := by simpa using witnessCSS.hZ.rank_le_card_height
    omega
  have hk : witnessCSS.logicalDim = 2 := by
    rw [CSSCode.logicalDim_def, Fintype.card_fin, hrkX, hrkZ]
  exact ⟨R, R, hcomm, by omega, by omega, by omega, hbasis, hbasisZ⟩

/-! ### Witness 2: Self-Reciprocal Coprime BB Code (Theorem 1) -/

/-- A self-reciprocal coprime BB code with `ℓ = 3`, `m = 5` (`N = 15`), `a(z) = 1 + z + z^2`,
`b(z) = 1 + z^3`, and self-reciprocal generator `g(z) = 1 + z + z^2 = g*(z)`. -/
noncomputable def witnessSelfRecipBB : CoprimeBBCode 3 5 where
  hℓ := by decide
  hm := by decide
  hcop := by decide
  a := 1 + X + X ^ 2
  b := 1 + X ^ 3

/-- Defining equation for `witnessSelfRecipBB`. -/
theorem witnessSelfRecipBB_def :
    witnessSelfRecipBB =
      { hℓ := (by decide), hm := (by decide), hcop := (by decide),
        a := 1 + X + X ^ 2, b := 1 + X ^ 3 } := by rfl

private lemma witnessSelfRecipBB_g : witnessSelfRecipBB.g = 1 + X + X ^ 2 := by
  rw [CoprimeBBCode.g_def, CoprimeBBCode.N_def, witnessSelfRecipBB_def]
  dsimp only
  set g0 : (ZMod 2)[X] := 1 + X + X ^ 2
  have hg0_ne : g0 ≠ 0 := fun h ↦ by
    have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) h; simp [g0] at hc
  have hdvd_b : g0 ∣ (1 + X ^ 3 : (ZMod 2)[X]) := by
    refine ⟨1 + X, ?_⟩
    apply sub_eq_zero.mp; dsimp only [g0]; ring_nf; simp [zmod2_poly_two]
  have hgcd_ab : EuclideanDomain.gcd g0 (1 + X ^ 3) = g0 :=
    zmod2_gcd_eq_of_dvd hg0_ne (dvd_refl _) hdvd_b ⟨1, 0, by ring⟩
  rw [hgcd_ab]
  have hdvd_15 : g0 ∣ (X ^ 15 - 1 : (ZMod 2)[X]) := by
    refine ⟨(1 + X) * (1 + X ^ 3 + X ^ 6 + X ^ 9 + X ^ 12), ?_⟩
    apply sub_eq_zero.mp; dsimp only [g0]; ring_nf; simp [zmod2_poly_two, CharTwo.neg_eq]
  exact zmod2_gcd_eq_of_dvd hg0_ne (dvd_refl _) hdvd_15 ⟨1, 0, by ring⟩

/-- Unconditional joint-hypothesis witness for Theorem 1 (`BivariateBicycle.lean`):
`witnessSelfRecipBB` commutes, has self-reciprocal `g` with `0 < g.natDegree`, positive logical
dimension `4`, and identical cyclic X- and Z-syndrome codes `C_S^Z = C_S^X`. -/
theorem witness_coprimeBB_theorem1 :
    witnessSelfRecipBB.toCSSCode.Commutes ∧
      witnessSelfRecipBB.g.reverse = witnessSelfRecipBB.g ∧
      0 < witnessSelfRecipBB.g.natDegree ∧
      0 < witnessSelfRecipBB.toCSSCode.logicalDim ∧
      ∃ (rX rZ : ℕ) (RX : Matrix (Fin rX) (Fin witnessSelfRecipBB.N) (ZMod 2))
        (RZ : Matrix (Fin rZ) (Fin witnessSelfRecipBB.N) (ZMod 2)),
        IsLeftNullspaceBasis witnessSelfRecipBB.toCSSCode.hX RX ∧
          IsLeftNullspaceBasis witnessSelfRecipBB.toCSSCode.hZ RZ ∧
          syndromeCodeZ witnessSelfRecipBB.toCSSCode RZ =
            syndromeCodeX witnessSelfRecipBB.toCSSCode RX := by
  have hdeg : witnessSelfRecipBB.g.natDegree = 2 := by
    rw [witnessSelfRecipBB_g]; compute_degree!
  have hrev : witnessSelfRecipBB.g.reverse = witnessSelfRecipBB.g := by
    rw [witnessSelfRecipBB_g]
    have hdeg2 : (1 + X + X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
    ext n
    rw [Polynomial.coeff_reverse, hdeg2]
    rcases Nat.lt_or_ge n 3 with hn | hn
    · rw [revAt_le (by omega)]
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_X_pow]
      interval_cases n <;> decide
    · rw [revAt_eq_self_of_lt (by omega)]
  have hk : witnessSelfRecipBB.toCSSCode.logicalDim = 4 := by
    rw [witnessSelfRecipBB.logicalDim_eq, hdeg]
  obtain ⟨RX, hRX⟩ := exists_isLeftNullspaceBasis witnessSelfRecipBB.toCSSCode.hX
  obtain ⟨RZ, hRZ⟩ := exists_isLeftNullspaceBasis witnessSelfRecipBB.toCSSCode.hZ
  exact ⟨witnessSelfRecipBB.toCSSCode_commutes, hrev, by omega, by omega, _, _, RX, RZ, hRX, hRZ,
    witnessSelfRecipBB.syndromeCodeZ_eq_syndromeCodeX_of_reverse_eq hRX hRZ hrev⟩

/-! ### Witness 3: Non-Degenerate `N = 15` Coprime BB Code (Theorems 2, 3, 4, 5) -/

/-- A non-degenerate `[[30, 8, ≥ 3]]` coprime BB code (`ℓ = 3`, `m = 5`, `N = 15`) with
`a(z) = 1 + z + z^4`, `b(z) = 1 + z^2 + z^8`, and primitive generator `g(z) = 1 + z + z^4`. -/
noncomputable def witnessBB15 : CoprimeBBCode 3 5 where
  hℓ := by decide
  hm := by decide
  hcop := by decide
  a := 1 + X + X ^ 4
  b := 1 + X ^ 2 + X ^ 8

/-- Defining equation for `witnessBB15`. -/
theorem witnessBB15_def :
    witnessBB15 =
      { hℓ := (by decide), hm := (by decide), hcop := (by decide),
        a := 1 + X + X ^ 4, b := 1 + X ^ 2 + X ^ 8 } := by rfl

private lemma witnessBB15_a : witnessBB15.a = 1 + X + X ^ 4 := rfl

private lemma witnessBB15_b : witnessBB15.b = 1 + X ^ 2 + X ^ 8 := rfl

private lemma witnessBB15_mul_h :
    (1 + X + X ^ 4 : (ZMod 2)[X]) *
      (1 + X + X ^ 2 + X ^ 3 + X ^ 5 + X ^ 7 + X ^ 8 + X ^ 11) = X ^ 15 - 1 := by
  apply sub_eq_zero.mp; ring_nf; simp [zmod2_poly_two]

private lemma witnessBB15_g : witnessBB15.g = 1 + X + X ^ 4 := by
  rw [CoprimeBBCode.g_def, CoprimeBBCode.N_def, witnessBB15_def]
  dsimp only
  set g₄ : (ZMod 2)[X] := 1 + X + X ^ 4
  have hg₄_ne : g₄ ≠ 0 := fun h ↦ by
    have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) h; simp [g₄] at hc
  have hdvd_b : g₄ ∣ (1 + X ^ 2 + X ^ 8 : (ZMod 2)[X]) := by
    refine ⟨g₄, ?_⟩
    apply sub_eq_zero.mp; dsimp only [g₄]; ring_nf; simp [zmod2_poly_two]
  have hgcd_ab : EuclideanDomain.gcd g₄ (1 + X ^ 2 + X ^ 8) = g₄ :=
    zmod2_gcd_eq_of_dvd hg₄_ne (dvd_refl _) hdvd_b ⟨1, 0, by ring⟩
  rw [hgcd_ab]
  exact zmod2_gcd_eq_of_dvd hg₄_ne (dvd_refl _) ⟨_, witnessBB15_mul_h.symm⟩ ⟨1, 0, by ring⟩

/-- Even for non-degenerate trinomials with `1 < ℓ` and `1 < m` (`witnessBB15`), `C_S^X ≠ C_S^Z`
when `g(z)` is not self-reciprocal. -/
theorem witnessBB15_syndromeCodeX_ne_syndromeCodeZ {rX rZ : ℕ}
    {RX : Matrix (Fin rX) (Fin witnessBB15.N) (ZMod 2)}
    (hRX : IsLeftNullspaceBasis witnessBB15.toCSSCode.hX RX)
    {RZ : Matrix (Fin rZ) (Fin witnessBB15.N) (ZMod 2)}
    (hRZ : IsLeftNullspaceBasis witnessBB15.toCSSCode.hZ RZ) :
    syndromeCodeX witnessBB15.toCSSCode RX ≠ syndromeCodeZ witnessBB15.toCSSCode RZ := by
  intro h
  have hrev := (witnessBB15.syndromeCodeZ_eq_syndromeCodeX_iff hRX hRZ).mp h.symm
  rw [witnessBB15_g] at hrev
  have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) hrev
  have hdeg : (1 + X + X ^ 4 : (ZMod 2)[X]).natDegree = 4 := by compute_degree!
  rw [Polynomial.coeff_reverse, hdeg, revAt_le (by decide)] at hc
  simp [Polynomial.coeff_one, Polynomial.coeff_X] at hc

private lemma irreducible_g4 : Irreducible (1 + X + X ^ 4 : (ZMod 2)[X]) := by
  set g₄ : (ZMod 2)[X] := 1 + X + X ^ 4
  have hg₄_deg : g₄.natDegree = 4 := by dsimp only [g₄]; compute_degree!
  have hg₄_ne : g₄ ≠ 0 := fun h ↦ by
    have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) h; simp [g₄] at hc
  have hno_root : ∀ x : ZMod 2, g₄.eval x ≠ 0 := fun x ↦ by
    rcases x with ⟨_ | _ | k, hk⟩
    · change (1 + X + X ^ 4 : (ZMod 2)[X]).eval 0 ≠ 0
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      simp [Polynomial.coeff_X]
    · change (1 + X + X ^ 4 : (ZMod 2)[X]).eval 1 ≠ 0
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
        Polynomial.eval_pow, one_pow, ne_eq]
      decide
    · simp at hk
  have hno_deg1 : ∀ p : (ZMod 2)[X], p ∣ g₄ → p.natDegree ≠ 1 := by
    intro p ⟨q, hq⟩ hp1
    have hp_ne : p ≠ 0 := fun h ↦ hg₄_ne (by simp [hq, h])
    have hp_lc : p.coeff 1 = 1 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
      rw [Polynomial.leadingCoeff, hp1] at this
      exact zmod2_eq_one_of_ne_zero this
    have hp_eq : p = C (p.coeff 0) + X := by
      ext n
      rcases n with _ | _ | n
      · simp
      · simp [hp_lc]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp [Polynomial.coeff_X]
    have hroot : p.eval (p.coeff 0) = 0 := by
      nth_rw 2 [hp_eq]
      rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, CharTwo.add_self_eq_zero]
    exact hno_root (p.coeff 0) (by rw [hq, Polynomial.eval_mul, hroot, zero_mul])
  refine ⟨fun hu ↦ ?_, fun p q hpq ↦ ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · have hp0 : p ≠ 0 := fun h ↦ hg₄_ne (by simp [hpq, h])
    have hq0 : q ≠ 0 := fun h ↦ hg₄_ne (by simp [hpq, h])
    have hdeg_sum : p.natDegree + q.natDegree = 4 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hg₄_deg]
    by_cases hp_deg0 : p.natDegree = 0
    · left; exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hp0, hp_deg0]; rfl)
    · by_cases hq_deg0 : q.natDegree = 0
      · right; exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hq0, hq_deg0]; rfl)
      · have hp1 : p.natDegree ≠ 1 := hno_deg1 p ⟨q, hpq⟩
        have hq1 : q.natDegree ≠ 1 := hno_deg1 q ⟨p, by rw [hpq, mul_comm]⟩
        have hp2 : p.natDegree = 2 := by omega
        have hp_lc : p.coeff 2 = 1 := by
          have := Polynomial.leadingCoeff_ne_zero.mpr hp0
          rw [Polynomial.leadingCoeff, hp2] at this
          exact zmod2_eq_one_of_ne_zero this
        have hp_c0 : p.coeff 0 = 1 := zmod2_eq_one_of_ne_zero fun h0 ↦ by
          have hev : p.eval 0 = 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero, h0]
          exact hno_root 0 (by rw [hpq, Polynomial.eval_mul, hev, zero_mul])
        have hp_eq : p = 1 + C (p.coeff 1) * X + X ^ 2 := by
          ext n
          rcases n with _ | _ | _ | n
          · simp [hp_c0]
          · simp [Polynomial.coeff_one]
          · simp [hp_lc, Polynomial.coeff_one]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp [Polynomial.coeff_one]
        rcases h1 : p.coeff 1 with ⟨_ | _ | k, hk⟩
        · have hc1 : p.coeff 1 = 0 := h1.trans (Fin.ext rfl)
          have hev1 : p.eval 1 = 0 := by
            rw [hp_eq, hc1]
            simp only [map_zero, zero_mul, add_zero, Polynomial.eval_add, Polynomial.eval_one,
              Polynomial.eval_pow, Polynomial.eval_X, one_pow]
            decide
          exact False.elim (hno_root 1 (by rw [hpq, Polynomial.eval_mul, hev1, zero_mul]))
        · have hc1 : p.coeff 1 = 1 := h1.trans (Fin.ext rfl)
          have hp_quad : p = 1 + X + X ^ 2 := by rw [hp_eq, hc1, map_one, one_mul]
          have hrem : g₄ = p * (X + X ^ 2) + 1 := by
            rw [hp_quad]; apply sub_eq_zero.mp; dsimp only [g₄]; ring_nf; simp [zmod2_poly_two]
          have hp_dvd1 : p ∣ (1 : (ZMod 2)[X]) := by
            have hd1 : p ∣ g₄ - p * (X + X ^ 2) := dvd_sub ⟨q, hpq⟩ (dvd_mul_right p _)
            simpa [hrem] using hd1
          have := Polynomial.natDegree_le_of_dvd hp_dvd1 one_ne_zero
          simp [hp2] at this
        · simp at hk

private lemma witnessBB15_syndromeDistance_ge_three_via_bch :
    ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod 2) K) (α : K),
      IsPrimitiveRoot α witnessBB15.N ∧
        witnessBB15.g.natDegree < witnessBB15.N ∧
        (∀ j ∈ Finset.range (3 - 1), aeval (α ^ (1 + j)) witnessBB15.g = 0) := by
  let : Fact (Irreducible (1 + X + X ^ 4 : (ZMod 2)[X])) := ⟨irreducible_g4⟩
  set g₄ : (ZMod 2)[X] := 1 + X + X ^ 4
  let K := AdjoinRoot g₄
  let α : K := AdjoinRoot.root g₄
  have h2K : (2 : K) = 0 := by
    have hmap : algebraMap (ZMod 2) K 2 = (2 : K) := map_ofNat (algebraMap (ZMod 2) K) 2
    rw [← hmap, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hroot1 : aeval α g₄ = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hpow15 : α ^ 15 = 1 := by
    have h0 : aeval α (X ^ 15 - 1 : (ZMod 2)[X]) = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
      exact ⟨_, witnessBB15_mul_h.symm⟩
    simpa [sub_eq_zero] using h0
  have hg₄_deg : g₄.natDegree = 4 := by dsimp only [g₄]; compute_degree!
  have hpow3 : α ^ 3 ≠ 1 := by
    intro h3
    have h0 : aeval α (X ^ 3 - 1 : (ZMod 2)[X]) = 0 := by simpa [sub_eq_zero] using h3
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h0
    have hne : (X ^ 3 - 1 : (ZMod 2)[X]) ≠ 0 := fun h ↦ by
      have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) h; simp at hc
    have hle := Polynomial.natDegree_le_of_dvd h0 hne
    have hd3 : (X ^ 3 - 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
    omega
  have hpow5 : α ^ 5 ≠ 1 := by
    intro h5
    have h0 : aeval α (X ^ 5 - 1 : (ZMod 2)[X]) = 0 := by simpa [sub_eq_zero] using h5
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h0
    have hrem : (X ^ 5 - 1 : (ZMod 2)[X]) - X * g₄ = 1 + X + X ^ 2 := by
      apply sub_eq_zero.mp; dsimp only [g₄]; ring_nf; simp [zmod2_poly_two, CharTwo.neg_eq]
    have hdvd2 : g₄ ∣ (1 + X + X ^ 2 : (ZMod 2)[X]) := by
      rw [← hrem]; exact dvd_sub h0 (dvd_mul_left g₄ X)
    have hne : (1 + X + X ^ 2 : (ZMod 2)[X]) ≠ 0 := fun h ↦ by
      have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) h; simp at hc
    have hle := Polynomial.natDegree_le_of_dvd hdvd2 hne
    have hd2 : (1 + X + X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
    omega
  have hord : orderOf α = 15 := by
    have hdvd : orderOf α ∣ 15 := orderOf_dvd_of_pow_eq_one hpow15
    have hpos : 0 < orderOf α := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hle : orderOf α ≤ 15 := Nat.le_of_dvd (by decide) hdvd
    have hnot3 : ¬ orderOf α ∣ 3 := fun h ↦ hpow3 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hnot5 : ¬ orderOf α ∣ 5 := fun h ↦ hpow5 (orderOf_dvd_iff_pow_eq_one.mp h)
    interval_cases h : orderOf α <;> simp_all
  have hprim : IsPrimitiveRoot α witnessBB15.N := by
    change IsPrimitiveRoot α 15
    rw [IsPrimitiveRoot.iff_def]
    exact ⟨hpow15, fun l hl ↦ hord ▸ orderOf_dvd_of_pow_eq_one hl⟩
  refine ⟨K, inferInstance, inferInstance, α, hprim, ?_, ?_⟩
  · rw [witnessBB15_g, CoprimeBBCode.N_def, hg₄_deg]; decide
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [witnessBB15_g]
    interval_cases j
    · rw [add_zero, pow_one]; exact hroot1
    · have hsq : aeval (α ^ 2) g₄ = (aeval α g₄) ^ 2 := by
        dsimp only [g₄]
        simp only [map_add, map_one, map_pow, aeval_X]
        apply sub_eq_zero.mp
        ring_nf
        simp [h2K]
      rw [show 1 + 1 = 2 from rfl, hsq, hroot1, zero_pow (by decide)]

/-- Unconditional joint-hypothesis witness for Theorem 2 (`bch_bound_syndromeDistanceX` and
`bch_bound_syndromeDistanceZ`): `witnessBB15` satisfies all BCH hypotheses with `δ = 3` in
`K = 𝔽₂[X] / (1 + X + X^4)`, yielding `3 ≤ d_S^X` and `3 ≤ d_S^Z`. -/
theorem witness_bch_bound :
    ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod 2) K) (α : K) (b δ : ℕ)
      (rX rZ : ℕ) (RX : Matrix (Fin rX) (Fin witnessBB15.N) (ZMod 2))
      (RZ : Matrix (Fin rZ) (Fin witnessBB15.N) (ZMod 2)),
      IsPrimitiveRoot α witnessBB15.N ∧
        2 ≤ δ ∧
        witnessBB15.g.natDegree < witnessBB15.N ∧
        (∀ j ∈ Finset.range (δ - 1), aeval (α ^ (b + j)) witnessBB15.g = 0) ∧
        IsLeftNullspaceBasis witnessBB15.toCSSCode.hX RX ∧
        IsLeftNullspaceBasis witnessBB15.toCSSCode.hZ RZ ∧
        δ ≤ syndromeDistanceX witnessBB15.toCSSCode RX ∧
        δ ≤ syndromeDistanceZ witnessBB15.toCSSCode RZ := by
  obtain ⟨K, hF, hAlg, α, hprim, hdeg, hroots⟩ := witnessBB15_syndromeDistance_ge_three_via_bch
  obtain ⟨RX, hRX⟩ := exists_isLeftNullspaceBasis witnessBB15.toCSSCode.hX
  obtain ⟨RZ, hRZ⟩ := exists_isLeftNullspaceBasis witnessBB15.toCSSCode.hZ
  exact ⟨K, hF, hAlg, α, 1, 3, _, _, RX, RZ, hprim, by decide, hdeg, hroots, hRX, hRZ,
    witnessBB15.bch_bound_syndromeDistanceX hprim (by decide) hdeg hroots hRX,
    witnessBB15.bch_bound_syndromeDistanceZ hprim (by decide) hdeg hroots hRZ⟩

/-- Unconditional joint-hypothesis witness for Theorem 3 (`singleton_bound_syndromeDistance` and
`singleton_bound_oneRoundRadius`): `witnessBB15` has `0 < g.natDegree < N` (`4 < 15`) and
satisfies both Singleton upper bounds. -/
theorem witness_singleton_bound :
    0 < witnessBB15.g.natDegree ∧
      witnessBB15.g.natDegree < witnessBB15.N ∧
      ∃ (rX rZ : ℕ) (RX : Matrix (Fin rX) (Fin witnessBB15.N) (ZMod 2))
        (RZ : Matrix (Fin rZ) (Fin witnessBB15.N) (ZMod 2)),
        IsLeftNullspaceBasis witnessBB15.toCSSCode.hX RX ∧
          IsLeftNullspaceBasis witnessBB15.toCSSCode.hZ RZ ∧
          syndromeDistanceX witnessBB15.toCSSCode RX ≤ witnessBB15.g.natDegree + 1 ∧
          syndromeDistanceZ witnessBB15.toCSSCode RZ ≤ witnessBB15.g.natDegree + 1 ∧
          oneRoundRadiusX witnessBB15.toCSSCode RX ≤ witnessBB15.toCSSCode.logicalDim / 4 ∧
          oneRoundRadiusZ witnessBB15.toCSSCode RZ ≤ witnessBB15.toCSSCode.logicalDim / 4 := by
  have hdeg : witnessBB15.g.natDegree = 4 := by rw [witnessBB15_g]; compute_degree!
  obtain ⟨RX, hRX⟩ := exists_isLeftNullspaceBasis witnessBB15.toCSSCode.hX
  obtain ⟨RZ, hRZ⟩ := exists_isLeftNullspaceBasis witnessBB15.toCSSCode.hZ
  obtain ⟨hsX, hsZ, _, _⟩ := witnessBB15.singleton_bound_syndromeDistance hRX hRZ
  obtain ⟨_, _, hrX, hrZ⟩ := witnessBB15.singleton_bound_oneRoundRadius hRX hRZ
  exact ⟨by omega, by rw [hdeg, CoprimeBBCode.N_def]; decide, _, _, RX, RZ, hRX, hRZ,
    hsX, hsZ, hrX, hrZ⟩

private lemma polyCirculantVec_15_a_iff (z : ZMod 15) :
    polyCirculantVec 15 (1 + X + X ^ 4) z ≠ 0 ↔ z ∈ ({0, 1, 4} : Finset (ZMod 15)) := by
  have hmod : (1 + X + X ^ 4 : (ZMod 2)[X]) % (X ^ 15 - 1) = 1 + X + X ^ 4 :=
    mod_X_pow_sub_one_eq_of_natDegree_lt (by compute_degree!)
  have hcoeff : ∀ n : ℕ, (1 + X + X ^ 4 : (ZMod 2)[X]).coeff n ≠ 0 ↔
      n = 0 ∨ n = 1 ∨ n = 4 := by
    intro n
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> by_cases h4 : n = 4 <;>
      simp [h0, h1, h4, eq_comm]
  rw [polyCirculantVec_def, hmod, hcoeff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h)
    · left; exact ZMod.val_injective 15 h
    · right; left; exact ZMod.val_injective 15 h
    · right; right; exact ZMod.val_injective 15 h
  · rintro (rfl | rfl | rfl)
    · left; rfl
    · right; left; rfl
    · right; right; rfl

private lemma polyCirculantVec_15_b_iff (z : ZMod 15) :
    polyCirculantVec 15 (1 + X ^ 2 + X ^ 8) z ≠ 0 ↔ z ∈ ({0, 2, 8} : Finset (ZMod 15)) := by
  have hmod : (1 + X ^ 2 + X ^ 8 : (ZMod 2)[X]) % (X ^ 15 - 1) = 1 + X ^ 2 + X ^ 8 :=
    mod_X_pow_sub_one_eq_of_natDegree_lt (by compute_degree!)
  have hcoeff : ∀ n : ℕ, (1 + X ^ 2 + X ^ 8 : (ZMod 2)[X]).coeff n ≠ 0 ↔
      n = 0 ∨ n = 2 ∨ n = 8 := by
    intro n
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    by_cases h0 : n = 0 <;> by_cases h2 : n = 2 <;> by_cases h8 : n = 8 <;>
      simp [h0, h2, h8]
  rw [polyCirculantVec_def, hmod, hcoeff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h)
    · left; exact ZMod.val_injective 15 h
    · right; left; exact ZMod.val_injective 15 h
    · right; right; exact ZMod.val_injective 15 h
  · rintro (rfl | rfl | rfl)
    · left; rfl
    · right; left; rfl
    · right; right; rfl

private lemma witnessBB15_ker_hX_weight_ge_three {v : Fin (15 + 15) → ZMod 2}
    (hv : witnessBB15.toCSSCode.hX *ᵥ v = 0) (hv0 : v ≠ 0) : 3 ≤ hammingNorm v := by
  let u₁ : Fin 15 → ZMod 2 := fun k ↦ v (finSumFinEquiv (Sum.inl k))
  let u₂ : Fin 15 → ZMod 2 := fun k ↦ v (finSumFinEquiv (Sum.inr k))
  have hsum :
      polyCirculantMatrix 15 (1 + X + X ^ 4) *ᵥ u₁ +
        polyCirculantMatrix 15 (1 + X ^ 2 + X ^ 8) *ᵥ u₂ = 0 := by
    ext i
    have hi := congrFun hv i
    rw [CoprimeBBCode.toCSSCode_def, CoprimeBBCode.HX_def, CoprimeBBCode.matrixA_def,
      CoprimeBBCode.matrixB_def, witnessBB15_a, witnessBB15_b] at hi
    simp only [Matrix.mulVec, dotProduct] at hi
    rw [← Equiv.sum_comp finSumFinEquiv] at hi
    simp only [Fintype.sum_sum_type] at hi
    change (∑ x : Fin 15, polyCirculantMatrix 15 (1 + X + X ^ 4) i x * u₁ x) +
      (∑ x : Fin 15, polyCirculantMatrix 15 (1 + X ^ 2 + X ^ 8) i x * u₂ x) = 0 at hi
    simpa [Matrix.mulVec, dotProduct] using hi
  have hnorm_split : hammingNorm v = hammingNorm u₁ + hammingNorm u₂ := by
    rw [hammingNorm, hammingNorm, hammingNorm]
    have hbij : (Finset.univ.filter fun idx : Fin (15 + 15) ↦ v idx ≠ 0).card =
        (Finset.univ.filter fun s : Fin 15 ⊕ Fin 15 ↦ v (finSumFinEquiv s) ≠ 0).card := by
      refine Finset.card_bij (fun idx _ ↦ finSumFinEquiv.symm idx) ?_ ?_ ?_
      · intro idx hidx; simp_all
      · intro a _ b _ h; exact finSumFinEquiv.symm.injective h
      · intro s hs; exact ⟨finSumFinEquiv s, by simp_all, finSumFinEquiv.symm_apply_apply s⟩
    rw [hbij]
    have hdisj :
        (Finset.univ.filter fun s : Fin 15 ⊕ Fin 15 ↦ v (finSumFinEquiv s) ≠ 0) =
          (Finset.univ.filter fun k : Fin 15 ↦ u₁ k ≠ 0).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (Finset.univ.filter fun k : Fin 15 ↦ u₂ k ≠ 0).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext s
      rcases s with k | k <;> simp [u₁, u₂]
    rw [hdisj, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hs1 hs2
    obtain ⟨_, _, rfl⟩ := hs1
    obtain ⟨_, _, h⟩ := hs2
    exact Sum.inl_ne_inr h.symm
  have hpos : 0 < hammingNorm v := hammingNorm_pos_iff.mpr hv0
  let e : Fin 15 ≃ ZMod 15 := (ZMod.finEquiv 15).toEquiv
  let fa : ZMod 15 → ZMod 2 := polyCirculantVec 15 (1 + X + X ^ 4)
  let fb : ZMod 15 → ZMod 2 := polyCirculantVec 15 (1 + X ^ 2 + X ^ 8)
  have hsingle_of_card1 : ∀ {u : Fin 15 → ZMod 2}, hammingNorm u = 1 →
      ∃ i : Fin 15, u = Pi.single i 1 := by
    intro u hu
    rw [hammingNorm, Finset.card_eq_one] at hu
    obtain ⟨i, hi⟩ := hu
    have hmem : i ∈ Finset.univ.filter fun k : Fin 15 ↦ u k ≠ 0 := by rw [hi]; simp
    have hui : u i = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hmem).2
    refine ⟨i, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji; simp [hui]
    · simp only [Pi.single_eq_of_ne hji]
      by_contra hne
      have hm : j ∈ Finset.univ.filter fun k : Fin 15 ↦ u k ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      rw [hi, Finset.mem_singleton] at hm
      exact hji hm
  have hpair_of_card2 : ∀ {u : Fin 15 → ZMod 2}, hammingNorm u = 2 →
      ∃ i j : Fin 15, i ≠ j ∧ u = Pi.single i 1 + Pi.single j 1 := by
    intro u hu
    rw [hammingNorm, Finset.card_eq_two] at hu
    obtain ⟨i, j, hij, hij_eq⟩ := hu
    have hmi : i ∈ Finset.univ.filter fun k : Fin 15 ↦ u k ≠ 0 := by rw [hij_eq]; simp
    have hmj : j ∈ Finset.univ.filter fun k : Fin 15 ↦ u k ≠ 0 := by rw [hij_eq]; simp
    have hui : u i = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hmi).2
    have huj : u j = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hmj).2
    refine ⟨i, j, hij, ?_⟩
    ext k
    by_cases hki : k = i
    · subst hki; simp [hui, Pi.single_eq_of_ne hij]
    · by_cases hkj : k = j
      · subst hkj; simp [huj, Pi.single_eq_of_ne hij.symm]
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, add_zero]
        by_contra hne
        have hm : k ∈ Finset.univ.filter fun m : Fin 15 ↦ u m ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
        rw [hij_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim hki hkj
  by_contra hlt
  have hcases : (hammingNorm u₁ = 1 ∧ hammingNorm u₂ = 0) ∨
      (hammingNorm u₁ = 0 ∧ hammingNorm u₂ = 1) ∨
      (hammingNorm u₁ = 2 ∧ hammingNorm u₂ = 0) ∨
      (hammingNorm u₁ = 0 ∧ hammingNorm u₂ = 2) ∨
      (hammingNorm u₁ = 1 ∧ hammingNorm u₂ = 1) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨i, hi⟩ := hsingle_of_card1 h1
    have hu2 : u₂ = 0 := hammingNorm_eq_zero.mp h2
    have h0 := congrFun hsum i
    rw [hi, hu2, Matrix.mulVec_zero, add_zero, Matrix.mulVec_single, Pi.smul_apply,
      MulOpposite.op_one, one_smul, Matrix.col_apply, polyCirculantMatrix_entry, sub_self] at h0
    exact ((polyCirculantVec_15_a_iff 0).mpr (by decide)) h0
  · obtain ⟨j, hj⟩ := hsingle_of_card1 h2
    have hu1 : u₁ = 0 := hammingNorm_eq_zero.mp h1
    have h0 := congrFun hsum j
    rw [hu1, hj, Matrix.mulVec_zero, zero_add, Matrix.mulVec_single, Pi.smul_apply,
      MulOpposite.op_one, one_smul, Matrix.col_apply, polyCirculantMatrix_entry, sub_self] at h0
    exact ((polyCirculantVec_15_b_iff 0).mpr (by decide)) h0
  · obtain ⟨i, j, hij, hij_eq⟩ := hpair_of_card2 h1
    have hu2 : u₂ = 0 := hammingNorm_eq_zero.mp h2
    let d : ZMod 15 := e i - e j
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (e.injective h)
    have hshift : ∀ x : ZMod 15, fa x = fa (x + d) := fun x ↦ by
      have hx := congrFun hsum (e.symm (x + e i))
      rw [hij_eq, hu2, Matrix.mulVec_zero, add_zero, Matrix.mulVec_add, Pi.add_apply,
        Matrix.mulVec_single, Matrix.mulVec_single, Pi.smul_apply, Pi.smul_apply,
        MulOpposite.op_one, one_smul, one_smul, Matrix.col_apply, Matrix.col_apply,
        polyCirculantMatrix_entry, polyCirculantMatrix_entry, Equiv.apply_symm_apply] at hx
      have h1' : x + e i - e i = x := by ring
      have h2' : x + e i - e j = x + d := by dsimp only [d]; ring
      rw [h1', h2'] at hx
      exact CharTwo.add_eq_zero.mp hx
    dsimp only [fa] at hshift
    have hd_mem : d ∈ ({0, 1, 4} : Finset (ZMod 15)) := by
      rw [← polyCirculantVec_15_a_iff, ← zero_add d, ← hshift 0]
      exact (polyCirculantVec_15_a_iff 0).mpr (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
    rcases hd_mem with hd0 | hd1 | hd4
    · exact hd_ne hd0
    · have h2mem : (1 + 1 : ZMod 15) ∈ ({0, 1, 4} : Finset (ZMod 15)) := by
        have h1d : (1 + 1 : ZMod 15) = 1 + d := by rw [hd1]
        rw [← polyCirculantVec_15_a_iff, h1d, ← hshift 1]
        exact (polyCirculantVec_15_a_iff 1).mpr (by decide)
      revert h2mem; decide
    · have h8mem : (4 + 4 : ZMod 15) ∈ ({0, 1, 4} : Finset (ZMod 15)) := by
        have h4d : (4 + 4 : ZMod 15) = 4 + d := by rw [hd4]
        rw [← polyCirculantVec_15_a_iff, h4d, ← hshift 4]
        exact (polyCirculantVec_15_a_iff 4).mpr (by decide)
      revert h8mem; decide
  · obtain ⟨i, j, hij, hij_eq⟩ := hpair_of_card2 h2
    have hu1 : u₁ = 0 := hammingNorm_eq_zero.mp h1
    let d : ZMod 15 := e i - e j
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (e.injective h)
    have hshift : ∀ x : ZMod 15, fb x = fb (x + d) := fun x ↦ by
      have hx := congrFun hsum (e.symm (x + e i))
      rw [hu1, hij_eq, Matrix.mulVec_zero, zero_add, Matrix.mulVec_add, Pi.add_apply,
        Matrix.mulVec_single, Matrix.mulVec_single, Pi.smul_apply, Pi.smul_apply,
        MulOpposite.op_one, one_smul, one_smul, Matrix.col_apply, Matrix.col_apply,
        polyCirculantMatrix_entry, polyCirculantMatrix_entry, Equiv.apply_symm_apply] at hx
      have h1' : x + e i - e i = x := by ring
      have h2' : x + e i - e j = x + d := by dsimp only [d]; ring
      rw [h1', h2'] at hx
      exact CharTwo.add_eq_zero.mp hx
    dsimp only [fb] at hshift
    have hd_mem : d ∈ ({0, 2, 8} : Finset (ZMod 15)) := by
      rw [← polyCirculantVec_15_b_iff, ← zero_add d, ← hshift 0]
      exact (polyCirculantVec_15_b_iff 0).mpr (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
    rcases hd_mem with hd0 | hd2 | hd8
    · exact hd_ne hd0
    · have h4mem : (2 + 2 : ZMod 15) ∈ ({0, 2, 8} : Finset (ZMod 15)) := by
        have h2d : (2 + 2 : ZMod 15) = 2 + d := by rw [hd2]
        rw [← polyCirculantVec_15_b_iff, h2d, ← hshift 2]
        exact (polyCirculantVec_15_b_iff 2).mpr (by decide)
      revert h4mem; decide
    · have h1mem : (8 + 8 : ZMod 15) ∈ ({0, 2, 8} : Finset (ZMod 15)) := by
        have h8d : (8 + 8 : ZMod 15) = 8 + d := by rw [hd8]
        rw [← polyCirculantVec_15_b_iff, h8d, ← hshift 8]
        exact (polyCirculantVec_15_b_iff 8).mpr (by decide)
      revert h1mem; decide
  · obtain ⟨i, hi⟩ := hsingle_of_card1 h1
    obtain ⟨j, hj⟩ := hsingle_of_card1 h2
    let d : ZMod 15 := e i - e j
    have hshift : ∀ x : ZMod 15, fa x = fb (x + d) := fun x ↦ by
      have hx := congrFun hsum (e.symm (x + e i))
      rw [hi, hj, Pi.add_apply, Matrix.mulVec_single, Matrix.mulVec_single,
        Pi.smul_apply, Pi.smul_apply, MulOpposite.op_one, one_smul, one_smul,
        Matrix.col_apply, Matrix.col_apply, polyCirculantMatrix_entry, polyCirculantMatrix_entry,
        Equiv.apply_symm_apply] at hx
      have h1' : x + e i - e i = x := by ring
      have h2' : x + e i - e j = x + d := by dsimp only [d]; ring
      rw [h1', h2'] at hx
      exact CharTwo.add_eq_zero.mp hx
    dsimp only [fa, fb] at hshift
    have hd_mem : d ∈ ({0, 2, 8} : Finset (ZMod 15)) := by
      rw [← polyCirculantVec_15_b_iff, ← zero_add d, ← hshift 0]
      exact (polyCirculantVec_15_a_iff 0).mpr (by decide)
    have h1_mem : (1 + d : ZMod 15) ∈ ({0, 2, 8} : Finset (ZMod 15)) := by
      rw [← polyCirculantVec_15_b_iff, ← hshift 1]
      exact (polyCirculantVec_15_a_iff 1).mpr (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
    rcases hd_mem with hd0 | hd2 | hd8
    · rw [hd0] at h1_mem; revert h1_mem; decide
    · rw [hd2] at h1_mem; revert h1_mem; decide
    · rw [hd8] at h1_mem; revert h1_mem; decide

private lemma witnessBB15_ker_hZ_weight_ge_three {v : Fin (15 + 15) → ZMod 2}
    (hv : witnessBB15.toCSSCode.hZ *ᵥ v = 0) (hv0 : v ≠ 0) : 3 ≤ hammingNorm v := by
  let σ : Equiv.Perm (Fin (15 + 15)) :=
    finSumFinEquiv.symm.trans
      ((Equiv.sumComm (Fin 15) (Fin 15)).trans
        ((Equiv.sumCongr (coordRevPerm 15) (coordRevPerm 15)).trans finSumFinEquiv))
  have hrev_inv : ∀ k : Fin 15, coordRevPerm 15 (coordRevPerm 15 k) = k := fun k ↦ by
    rw [coordRevPerm_def]; simp
  have hv'_ker : witnessBB15.toCSSCode.hX *ᵥ (v ∘ σ) = 0 := by
    refine funext fun (i : Fin 15) ↦ ?_
    have hi : (witnessBB15.toCSSCode.hZ *ᵥ v) (coordRevPerm 15 i) = 0 :=
      congrFun hv (coordRevPerm 15 i)
    rw [CoprimeBBCode.toCSSCode_def, CoprimeBBCode.HZ_def] at hi
    rw [CoprimeBBCode.toCSSCode_def, CoprimeBBCode.HX_def]
    simp only [Matrix.mulVec, dotProduct] at hi ⊢
    rw [← Equiv.sum_comp finSumFinEquiv] at hi ⊢
    simp only [Fintype.sum_sum_type] at hi ⊢
    have hA :
        ∑ j : Fin 15, witnessBB15.matrixA i j * (v ∘ σ) (finSumFinEquiv (Sum.inl j)) =
          ∑ j : Fin 15, witnessBB15.matrixA j (coordRevPerm 15 i) *
            v (finSumFinEquiv (Sum.inr j)) := by
      have h0 := polyCirculantMatrix_transpose_mulVec 15 witnessBB15.a
        (fun k ↦ v (finSumFinEquiv (Sum.inr k))) (coordRevPerm 15 i)
      rw [hrev_inv] at h0
      rw [CoprimeBBCode.matrixA_def]
      change ∑ j : Fin 15, polyCirculantMatrix 15 witnessBB15.a i j *
          (v ∘ σ) (finSumFinEquiv (Sum.inl j)) =
        ∑ j : Fin 15, polyCirculantMatrix 15 witnessBB15.a j (coordRevPerm 15 i) *
          v (finSumFinEquiv (Sum.inr j))
      simpa [σ, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Function.comp_apply] using h0.symm
    have hB :
        ∑ j : Fin 15, witnessBB15.matrixB i j * (v ∘ σ) (finSumFinEquiv (Sum.inr j)) =
          ∑ j : Fin 15, witnessBB15.matrixB j (coordRevPerm 15 i) *
            v (finSumFinEquiv (Sum.inl j)) := by
      have h0 := polyCirculantMatrix_transpose_mulVec 15 witnessBB15.b
        (fun k ↦ v (finSumFinEquiv (Sum.inl k))) (coordRevPerm 15 i)
      rw [hrev_inv] at h0
      rw [CoprimeBBCode.matrixB_def]
      change ∑ j : Fin 15, polyCirculantMatrix 15 witnessBB15.b i j *
          (v ∘ σ) (finSumFinEquiv (Sum.inr j)) =
        ∑ j : Fin 15, polyCirculantMatrix 15 witnessBB15.b j (coordRevPerm 15 i) *
          v (finSumFinEquiv (Sum.inl j))
      simpa [σ, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Function.comp_apply] using h0.symm
    change (∑ j : Fin 15, witnessBB15.matrixA i j * (v ∘ σ) (finSumFinEquiv (Sum.inl j))) +
      (∑ j : Fin 15, witnessBB15.matrixB i j * (v ∘ σ) (finSumFinEquiv (Sum.inr j))) = 0
    change (∑ j : Fin 15, witnessBB15.matrixB j (coordRevPerm 15 i) *
        v (finSumFinEquiv (Sum.inl j))) +
      (∑ j : Fin 15, witnessBB15.matrixA j (coordRevPerm 15 i) *
        v (finSumFinEquiv (Sum.inr j))) = 0 at hi
    rw [hA, hB, add_comm]
    exact hi
  have hv'_ne : v ∘ σ ≠ 0 := fun h0 ↦
    hv0 (funext fun x ↦ by simpa using congrFun h0 (σ.symm x))
  have hnorm_eq : hammingNorm (v ∘ σ) = hammingNorm v := by
    rw [hammingNorm, hammingNorm]
    refine Finset.card_bij (fun x _ ↦ σ x) ?_ ?_ ?_
    · intro x hx; simp_all
    · intro x _ y _ h; exact σ.injective h
    · intro y hy; exact ⟨σ.symm y, by simp_all, σ.apply_symm_apply y⟩
  rw [← hnorm_eq]
  exact witnessBB15_ker_hX_weight_ge_three hv'_ker hv'_ne

/-- Unconditional joint-hypothesis witness for Theorems 4 and 5 (`SingleShotDecoding.lean`):
`witnessBB15` commutes, has `xDist ≥ 3`, `zDist ≥ 3`, `d_S^X ≥ 3`, `d_S^Z ≥ 3`, `t_S^X ≥ 1`,
`t_S^Z ≥ 1`, `t_X ≥ 1`, and `t_Z ≥ 1`, so both `exists_oneRound_decoders_correct` and
`repeated_comparison_condition` with `R = 3` apply simultaneously with non-trivial radii. -/
theorem witness_oneRound_and_repeated :
    witnessBB15.toCSSCode.Commutes ∧
      3 ≤ witnessBB15.toCSSCode.xDist ∧
      3 ≤ witnessBB15.toCSSCode.zDist ∧
      ∃ (rX rZ : ℕ) (RX : Matrix (Fin rX) (Fin witnessBB15.N) (ZMod 2))
        (RZ : Matrix (Fin rZ) (Fin witnessBB15.N) (ZMod 2)),
        IsLeftNullspaceBasis witnessBB15.toCSSCode.hX RX ∧
          IsLeftNullspaceBasis witnessBB15.toCSSCode.hZ RZ ∧
          3 ≤ syndromeDistanceX witnessBB15.toCSSCode RX ∧
          3 ≤ syndromeDistanceZ witnessBB15.toCSSCode RZ ∧
          1 ≤ oneRoundRadiusX witnessBB15.toCSSCode RX ∧
          1 ≤ oneRoundRadiusZ witnessBB15.toCSSCode RZ ∧
          (∃ (decSynX : (Fin witnessBB15.N → ZMod 2) → (Fin witnessBB15.N → ZMod 2))
             (decSynZ : (Fin witnessBB15.N → ZMod 2) → (Fin witnessBB15.N → ZMod 2))
             (decDataX : (Fin witnessBB15.N → ZMod 2) → (Fin (witnessBB15.N + witnessBB15.N) →
               ZMod 2))
             (decDataZ : (Fin witnessBB15.N → ZMod 2) → (Fin (witnessBB15.N + witnessBB15.N) →
               ZMod 2)),
            ∀ (eX eZ : Fin (witnessBB15.N + witnessBB15.N) → ZMod 2)
              (νX νZ : Fin witnessBB15.N → ZMod 2),
              hammingNorm eX ≤ (witnessBB15.toCSSCode.xDist - 1) / 2 →
              hammingNorm νZ ≤ oneRoundRadiusZ witnessBB15.toCSSCode RZ →
              hammingNorm eZ ≤ (witnessBB15.toCSSCode.zDist - 1) / 2 →
              hammingNorm νX ≤ oneRoundRadiusX witnessBB15.toCSSCode RX →
              decDataX (decSynZ (witnessBB15.toCSSCode.xSyndrome eX + νZ)) - eX ∈
                  witnessBB15.toCSSCode.xStabilizerCode ∧
                decDataZ (decSynX (witnessBB15.toCSSCode.zSyndrome eZ + νX)) - eZ ∈
                  witnessBB15.toCSSCode.zStabilizerCode) ∧
          (((3 - 1) / 2 ≤ oneRoundRadiusX witnessBB15.toCSSCode RX ∧
            oneRoundRadiusX witnessBB15.toCSSCode RX ≤ witnessBB15.g.natDegree / 2 ∧
            oneRoundRadiusX witnessBB15.toCSSCode RX ≤ witnessBB15.toCSSCode.logicalDim / 4) ∧
          ((3 - 1) / 2 ≤ oneRoundRadiusZ witnessBB15.toCSSCode RZ ∧
            oneRoundRadiusZ witnessBB15.toCSSCode RZ ≤ witnessBB15.g.natDegree / 2 ∧
            oneRoundRadiusZ witnessBB15.toCSSCode RZ ≤ witnessBB15.toCSSCode.logicalDim / 4)) := by
  have hk_pos : 0 < witnessBB15.toCSSCode.logicalDim := by
    rw [witnessBB15.logicalDim_eq, witnessBB15_g]
    have hdeg : (1 + X + X ^ 4 : (ZMod 2)[X]).natDegree = 4 := by compute_degree!
    omega
  have hxDist : 3 ≤ witnessBB15.toCSSCode.xDist := by
    have hne_top : witnessBB15.toCSSCode.xDistENat ≠ ⊤ :=
      CSSCode.xDistENat_ne_top_of_logicalDim_pos hk_pos
    have hle : (3 : ℕ∞) ≤ witnessBB15.toCSSCode.xDistENat := by
      rw [CSSCode.le_xDistENat_iff]
      intro v hv_norm hv_nstab
      have hv0 : v ≠ 0 := fun h0 ↦ hv_nstab (h0 ▸ Submodule.zero_mem _)
      have hker : witnessBB15.toCSSCode.hZ *ᵥ v = 0 :=
        (CSSCode.mem_xNormalizerCode_iff witnessBB15.toCSSCode v).mp hv_norm
      exact ENat.natCast_le_natCast.mpr (witnessBB15_ker_hZ_weight_ge_three hker hv0)
    rw [CSSCode.xDistENat_eq_coe_xDist hne_top] at hle
    exact ENat.natCast_le_natCast.mp hle
  have hzDist : 3 ≤ witnessBB15.toCSSCode.zDist := by
    have hne_top : witnessBB15.toCSSCode.zDistENat ≠ ⊤ :=
      CSSCode.zDistENat_ne_top_of_logicalDim_pos hk_pos
    have hle : (3 : ℕ∞) ≤ witnessBB15.toCSSCode.zDistENat := by
      rw [CSSCode.le_zDistENat_iff]
      intro v hv_norm hv_nstab
      have hv0 : v ≠ 0 := fun h0 ↦ hv_nstab (h0 ▸ Submodule.zero_mem _)
      have hker : witnessBB15.toCSSCode.hX *ᵥ v = 0 :=
        (CSSCode.mem_zNormalizerCode_iff witnessBB15.toCSSCode v).mp hv_norm
      exact ENat.natCast_le_natCast.mpr (witnessBB15_ker_hX_weight_ge_three hker hv0)
    rw [CSSCode.zDistENat_eq_coe_zDist hne_top] at hle
    exact ENat.natCast_le_natCast.mp hle
  obtain ⟨K, _, _, α, hprim, hdeg, hroots⟩ := witnessBB15_syndromeDistance_ge_three_via_bch
  obtain ⟨RX, hRX⟩ := exists_isLeftNullspaceBasis witnessBB15.toCSSCode.hX
  obtain ⟨RZ, hRZ⟩ := exists_isLeftNullspaceBasis witnessBB15.toCSSCode.hZ
  have hdSX : 3 ≤ syndromeDistanceX witnessBB15.toCSSCode RX :=
    witnessBB15.bch_bound_syndromeDistanceX hprim (by decide) hdeg hroots hRX
  have hdSZ : 3 ≤ syndromeDistanceZ witnessBB15.toCSSCode RZ :=
    witnessBB15.bch_bound_syndromeDistanceZ hprim (by decide) hdeg hroots hRZ
  have htSX : 1 ≤ oneRoundRadiusX witnessBB15.toCSSCode RX := by rw [oneRoundRadiusX_def]; omega
  have htSZ : 1 ≤ oneRoundRadiusZ witnessBB15.toCSSCode RZ := by rw [oneRoundRadiusZ_def]; omega
  have hdec := exists_oneRound_decoders_correct hRX hRZ (by omega) (by omega)
    (by omega) (by omega)
  have hrep := witnessBB15.repeated_comparison_condition (R := 3) hRX hRZ
    (by rw [temporalRepetitionRadius_def]; omega)
    (by rw [temporalRepetitionRadius_def]; omega)
  exact ⟨witnessBB15.toCSSCode_commutes, hxDist, hzDist, _, _, RX, RZ, hRX, hRZ,
    hdSX, hdSZ, htSX, htSZ, hdec, hrep⟩

end Papers.arxiv_2601_01137
