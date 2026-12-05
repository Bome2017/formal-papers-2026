module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "ECCFROG522PP: An
   Enhanced 522 bit Weierstrass Elliptic Curve", arXiv:2604.21261,
   https://arxiv.org/abs/2604.21261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.QuadraticTwist
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2604_21261.Blake3
public import Papers.arxiv_2604_21261.Curve
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Papers.arxiv_2604_21261.PrimalityN
import Papers.arxiv_2604_21261.PrimalityP
import Papers.arxiv_2604_21261.PrimalityTwist

/-!
# ECCFROG522PP Security Checks, Quadratic Twist, and Published Facts Summary

This module formalizes the structural security checks of Section 6 and the published specification
summary of Appendices A–B of Victor Duarte Melo, *"ECCFROG522PP: An Enhanced 522 bit Weierstrass
Elliptic Curve"* (`arXiv:2604.21261`), unconditionally under standard Lean axioms:

* **CM discriminant sanity (Section 6.2)**: proves `D = t^2 - 4p = cmDiscriminantPublished` has no
  square-free core `≤ 100,000` (i.e., `∀ k m, 1 ≤ k → k ≤ 100000 → k * m^2 ≠ |D|`).
* **Embedding degree / anti-MOV check (Section 6.3)**: proves `p^k ≢ 1 (mod N)` for all
  `1 ≤ k ≤ 200`, hence `orderOf (fieldPrime : ZMod groupOrder) > 200` (exceeding the published
  lower bound `14`).
* **Quadratic twist security (Section 6.4)**: proves for every non-square `c : ZMod fieldPrime`
  (and specifically for the canonical twist `c = -1`, since `p ≡ 3 (mod 4)`) that
  `eccFrog522ppCurve.quadraticTwist c` is elliptic of exact order `twistOrderPublished =
  3 * 26647 * twistLargePrime`, where `twistLargePrime` is the unique largest prime divisor of
  exact bit length 505.
* **Complete specification summary (Appendices A–B)**: bundles all verified curve, derivation,
  order, trace, CM, embedding-degree, and twist properties in `eccFrog522pp_specification_summary`.

## Main definitions

* `eccFrog522ppTwist`: the canonical quadratic twist `eccFrog522ppCurve.quadraticTwist (-1)`.

## Main results

* `cmDiscriminant_no_small_squarefree_core`: no `k ∈ [1, 100000]` satisfies `k * m^2 = |D|`.
* `antiMov_check`: `(fieldPrime : ZMod groupOrder) ^ k ≠ 1` for all `1 ≤ k ≤ 200`.
* `embeddingDegree_gt_200`, `embeddingDegree_ge_14`: embedding-degree lower bounds.
* `card_quadraticTwist_eq`: `#E_c(𝔽_p) = twistOrderPublished` for every non-square `c`.
* `twistLargePrime_is_largest_prime_factor`: `twistLargePrime` is the largest prime dividing `N_t`.
* `eccFrog522pp_specification_summary`: end-to-end summary of Appendices A–B.
-/

public section

namespace Papers.arxiv_2604_21261

local instance instFactFieldPrimeSec : Fact fieldPrime.Prime := ⟨fieldPrime_prime⟩
local instance instFactGroupOrderSec : Fact groupOrder.Prime := ⟨groupOrder_prime⟩
local instance instIsEllipticEccFrogSec : eccFrog522ppCurve.IsElliptic :=
  eccFrog522ppCurve_isElliptic
local instance instIsShortNFEccFrogSec : eccFrog522ppCurve.IsShortNF :=
  eccFrog522ppCurve_isShortNF

/-! ### Section 6.2: CM Discriminant Square-Free Sanity Check (`≤ 100,000`) -/

/-- Cofactor `r = |D| / 33` of the published CM discriminant `D = t^2 - 4p`. -/
private def cmCofactor : Nat :=
  (777336207722793967369166356229173012145872224572955709814583609948304964 * 10 ^ 72 +
    469647535335205316499803938768712644514460625452742522158503185874079742) * 10 ^ 12 +
    634324622579

/-- Integer floor square root `⌊√(cmCofactor)⌋`. -/
private def cmCofactorSqrt : Nat :=
  881666721455899098272374493095792393320086763637746677539279137270126219 * 10 ^ 6 + 744486

private def noDivLoop (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, d => if n % d == 0 then false else noDivLoop n steps (d + 1)

private lemma noDivLoop_sound {n : Nat} :
    ∀ (steps d : Nat), noDivLoop n steps d = true →
      ∀ k, d ≤ k → k < d + steps → ¬ (k ∣ n)
  | 0, _, _, _, hd, hlt => by omega
  | steps + 1, d, hloop, k, hd, hlt => by
    unfold noDivLoop at hloop
    split_ifs at hloop with hmod
    by_cases hkd : k = d
    · subst hkd
      intro hdvd
      exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
    · exact noDivLoop_sound steps (d + 1) hloop k (by omega) (by omega)

/-- The CM discriminant `D = t^2 - 4p` of `eccFrog522ppCurve` equals `cmDiscriminantPublished`
(Section 6.2, eq. (7), `main.tex:227-235`). -/
theorem eccFrog522ppCurve_cmDiscriminant :
    eccFrog522ppCurve.frobeniusTrace ^ 2 - 4 * (fieldPrime : Int) = cmDiscriminantPublished := by
  rw [eccFrog522ppCurve_frobeniusTrace, ← cmDiscriminantPublished_eq]

/-- The CM discriminant passes all small square-free core checks up to `100,000`: no integer
`k ∈ [1, 100000]` satisfies `|D| = k * m^2` (Section 6.2, `main.tex:238`). -/
theorem cmDiscriminant_no_small_squarefree_core (k m : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 100000) :
    k * m ^ 2 ≠ cmDiscriminantPublished.natAbs := by
  intro heq
  have hfac : cmDiscriminantPublished.natAbs = 3 * 11 * cmCofactor := by decide +kernel
  have hr3 : cmCofactor % 3 ≠ 0 := by decide +kernel
  have hr11 : cmCofactor % 11 ≠ 0 := by decide +kernel
  have hnodiv : noDivLoop cmCofactor 3029 2 = true := by decide +kernel
  have hsq : cmCofactorSqrt * cmCofactorSqrt < cmCofactor ∧
      cmCofactor < (cmCofactorSqrt + 1) * (cmCofactorSqrt + 1) := by decide +kernel
  rw [hfac] at heq
  have h3k : 3 ∣ k := by
    by_contra h3nk
    have h3m2 : 3 ∣ m ^ 2 := by
      have h3km2 : 3 ∣ k * m ^ 2 := ⟨11 * cmCofactor, by linarith⟩
      exact (Nat.Prime.dvd_mul (by decide)).mp h3km2 |>.resolve_left h3nk
    have h3m : 3 ∣ m := (Nat.Prime.dvd_of_dvd_pow (by decide)) h3m2
    obtain ⟨m', rfl⟩ := h3m
    have h9 : 9 ∣ 3 * 11 * cmCofactor := ⟨k * m' ^ 2, by rw [← heq]; ring⟩
    have h3_11r : 3 ∣ 11 * cmCofactor := by
      obtain ⟨c, hc⟩ := h9
      exact ⟨c, by omega⟩
    have h3r : 3 ∣ cmCofactor :=
      ((Nat.Prime.dvd_mul (by decide)).mp h3_11r).resolve_left (by decide)
    exact hr3 (Nat.mod_eq_zero_of_dvd h3r)
  have h11k : 11 ∣ k := by
    by_contra h11nk
    have h11m2 : 11 ∣ m ^ 2 := by
      have h11km2 : 11 ∣ k * m ^ 2 := ⟨3 * cmCofactor, by linarith⟩
      exact (Nat.Prime.dvd_mul (by decide)).mp h11km2 |>.resolve_left h11nk
    have h11m : 11 ∣ m := (Nat.Prime.dvd_of_dvd_pow (by decide)) h11m2
    obtain ⟨m', rfl⟩ := h11m
    have h121 : 121 ∣ 3 * 11 * cmCofactor := ⟨k * m' ^ 2, by rw [← heq]; ring⟩
    have h11_3r : 11 ∣ 3 * cmCofactor := by
      obtain ⟨c, hc⟩ := h121
      exact ⟨c, by omega⟩
    have h11r : 11 ∣ cmCofactor :=
      ((Nat.Prime.dvd_mul (by decide)).mp h11_3r).resolve_left (by decide)
    exact hr11 (Nat.mod_eq_zero_of_dvd h11r)
  have h33k : 33 ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3k h11k
  obtain ⟨s, rfl⟩ := h33k
  have hsm2 : s * m ^ 2 = cmCofactor :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 33) (by linarith)
  have hs1 : 1 ≤ s := by omega
  have hs_le : s ≤ 3030 := by omega
  have hs_eq1 : s = 1 := by
    by_contra hsne1
    have hs_ge2 : 2 ≤ s := by omega
    have hs_lt : s < 2 + 3029 := by omega
    exact noDivLoop_sound 3029 2 hnodiv s hs_ge2 hs_lt ⟨m ^ 2, hsm2.symm⟩
  rw [hs_eq1, one_mul, sq] at hsm2
  by_cases hm : m ≤ cmCofactorSqrt
  · have : m * m ≤ cmCofactorSqrt * cmCofactorSqrt := Nat.mul_le_mul hm hm
    omega
  · have : (cmCofactorSqrt + 1) * (cmCofactorSqrt + 1) ≤ m * m :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

/-- Any decomposition `|D| = k * m^2` of the CM discriminant requires `k > 100,000`
(Section 6.2, `main.tex:238`). -/
theorem cmDiscriminant_squarefree_core_gt (k m : Nat)
    (h : k * m ^ 2 = cmDiscriminantPublished.natAbs) : 100000 < k := by
  by_contra hle
  have hk0 : 1 ≤ k := by
    by_contra hkzero
    have hk_eq0 : k = 0 := by omega
    rw [hk_eq0, zero_mul] at h
    have hpos : 0 < cmDiscriminantPublished.natAbs := by decide +kernel
    omega
  exact cmDiscriminant_no_small_squarefree_core k m hk0 (by omega) h

/-! ### Section 6.3: Anti-MOV / Embedding Degree Checks -/

/-- Check that `cur * p^j ≢ 1 (mod N)` for `j = 1, ..., steps`. -/
private def antiMovLoop (steps cur : Nat) : Bool :=
  match steps with
  | 0 => true
  | steps' + 1 =>
    let nxt := (cur * fieldPrime) % groupOrder
    if nxt == 1 then false else antiMovLoop steps' nxt

private lemma antiMovLoop_sound :
    ∀ (steps cur : Nat), antiMovLoop steps cur = true →
      ∀ j, 1 ≤ j → j ≤ steps →
        (cur : ZMod groupOrder) * (fieldPrime : ZMod groupOrder) ^ j ≠ 1
  | 0, _, _, _, hj1, hj0 => by omega
  | steps + 1, cur, hloop, j, hj1, hjle => by
    unfold antiMovLoop at hloop
    dsimp only at hloop
    split_ifs at hloop with h1
    by_cases hj_eq1 : j = 1
    · subst hj_eq1
      intro heq
      have hcast :
          (((cur * fieldPrime) % groupOrder : Nat) : ZMod groupOrder) =
            (1 : ZMod groupOrder) := by
        simp only [ZMod.natCast_mod, Nat.cast_mul]
        simpa using heq
      have hlt : (cur * fieldPrime) % groupOrder < groupOrder :=
        Nat.mod_lt _ groupOrder_prime.pos
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hval
      exact h1 (beq_iff_eq.mpr hval)
    · have ih := antiMovLoop_sound steps ((cur * fieldPrime) % groupOrder) hloop (j - 1)
        (by omega) (by omega)
      intro heq
      apply ih
      simp only [ZMod.natCast_mod, Nat.cast_mul]
      have hj : j = (j - 1) + 1 := by omega
      calc
        (cur : ZMod groupOrder) * (fieldPrime : ZMod groupOrder) *
            (fieldPrime : ZMod groupOrder) ^ (j - 1)
          = (cur : ZMod groupOrder) * (fieldPrime : ZMod groupOrder) ^ ((j - 1) + 1) := by
              rw [pow_succ]; ring
        _ = (cur : ZMod groupOrder) * (fieldPrime : ZMod groupOrder) ^ j := by rw [← hj]
        _ = 1 := heq

/-- Anti-MOV check: `p^k ≢ 1 (mod N)` for every `1 ≤ k ≤ 200` (Section 6.3, `main.tex:242-246`). -/
theorem antiMov_check (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 200) :
    (fieldPrime : ZMod groupOrder) ^ k ≠ 1 := by
  have hloop : antiMovLoop 200 1 = true := by decide +kernel
  have h := antiMovLoop_sound 200 1 hloop k hk1 hk
  simpa using h

/-- The embedding degree `orderOf (fieldPrime : ZMod groupOrder)` strictly exceeds `200`
(Section 6.3, `main.tex:246`). -/
theorem embeddingDegree_gt_200 : 200 < orderOf (fieldPrime : ZMod groupOrder) := by
  have hp_ne : (fieldPrime : ZMod groupOrder) ≠ 0 := by
    intro h0
    have hdvd : groupOrder ∣ fieldPrime := (ZMod.natCast_eq_zero_iff fieldPrime groupOrder).mp h0
    have hmod : fieldPrime % groupOrder ≠ 0 := by decide +kernel
    exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  have hpow : (fieldPrime : ZMod groupOrder) ^ (groupOrder - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one hp_ne
  have hfin : IsOfFinOrder (fieldPrime : ZMod groupOrder) :=
    isOfFinOrder_iff_pow_eq_one.mpr
      ⟨groupOrder - 1, Nat.sub_pos_of_lt groupOrder_prime.one_lt, hpow⟩
  have hpos : 0 < orderOf (fieldPrime : ZMod groupOrder) := hfin.orderOf_pos
  by_contra hle
  exact antiMov_check (orderOf (fieldPrime : ZMod groupOrder)) hpos (by omega)
    (pow_orderOf_eq_one _)

/-- The embedding degree satisfies the published lower bound `≥ 14` (Section 6.3, `main.tex:246`,
and Appendix A, `main.tex:346`). -/
theorem embeddingDegree_ge_14 : 14 ≤ orderOf (fieldPrime : ZMod groupOrder) :=
  le_trans (by decide : 14 ≤ 200) (le_of_lt embeddingDegree_gt_200)

/-! ### Section 6.4: Quadratic Twist Order and 505-Bit Prime Factor -/

/-- Because `fieldPrime ≡ 3 (mod 4)`, `-1` is a quadratic non-residue in `ZMod fieldPrime`. -/
theorem neg_one_not_isSquare_fieldPrime : ¬ IsSquare (-1 : ZMod fieldPrime) :=
  fun h ↦ (ZMod.exists_sq_eq_neg_one_iff (p := fieldPrime)).mp h fieldPrime_mod_four

/-- The canonical quadratic twist of `eccFrog522ppCurve` by the non-square
`-1 : ZMod fieldPrime`. -/
@[expose] def eccFrog522ppTwist : WeierstrassCurve (ZMod fieldPrime) :=
  eccFrog522ppCurve.quadraticTwist (-1)

/-- Every quadratic twist `eccFrog522ppCurve.quadraticTwist c` by a non-square `c : ZMod fieldPrime`
is non-singular (`IsElliptic`). -/
theorem isElliptic_quadraticTwist_of_not_isSquare {c : ZMod fieldPrime} (hc : ¬ IsSquare c) :
    (eccFrog522ppCurve.quadraticTwist c).IsElliptic := by
  have hc0 : c ≠ 0 := by
    intro h
    exact hc (h ▸ IsSquare.zero)
  exact eccFrog522ppCurve.isElliptic_quadraticTwist (isUnit_iff_ne_zero.mpr hc0)

/-- The canonical quadratic twist `eccFrog522ppTwist` is non-singular (`IsElliptic`). -/
theorem eccFrog522ppTwist_isElliptic : eccFrog522ppTwist.IsElliptic :=
  isElliptic_quadraticTwist_of_not_isSquare neg_one_not_isSquare_fieldPrime

/-- Every quadratic twist `eccFrog522ppCurve.quadraticTwist c` by a non-square `c : ZMod fieldPrime`
has exact group order `twistOrderPublished` (Section 6.4, `main.tex:250-256`, via
`WeierstrassCurve.natCard_point_add_quadraticTwist_zmod` from `CslibFrontier`). -/
theorem card_quadraticTwist_eq {c : ZMod fieldPrime} (hc : ¬ IsSquare c) :
    Nat.card (eccFrog522ppCurve.quadraticTwist c).toAffine.Point = twistOrderPublished := by
  have hsum := WeierstrassCurve.natCard_point_add_quadraticTwist_zmod eccFrog522ppCurve hc
  rw [card_eccFrog522ppCurve_points] at hsum
  have hpub := twistOrderPublished_add_groupOrder
  omega

/-- The canonical quadratic twist `eccFrog522ppTwist` has exact group order
`twistOrderPublished`. -/
theorem card_eccFrog522ppTwist_points :
    Nat.card eccFrog522ppTwist.toAffine.Point = twistOrderPublished :=
  card_quadraticTwist_eq neg_one_not_isSquare_fieldPrime

/-- The 505-bit prime `twistLargePrime` divides the quadratic twist order
`twistOrderPublished` (Section 6.4, `main.tex:258`). -/
theorem twistLargePrime_dvd_twistOrder : twistLargePrime ∣ twistOrderPublished :=
  ⟨3 * 26647, by rw [twistOrderPublished_factorization]; ring⟩

/-- `twistLargePrime` is the largest prime factor of `twistOrderPublished` (Section 6.4,
`main.tex:258`, and Appendix A, `main.tex:348`). -/
theorem twistLargePrime_is_largest_prime_factor (q : Nat) (hq : q.Prime)
    (hdvd : q ∣ twistOrderPublished) : q ≤ twistLargePrime := by
  rw [twistOrderPublished_factorization] at hdvd
  rcases hq.dvd_mul.mp hdvd with hsmall | hlarge
  · rcases hq.dvd_mul.mp hsmall with h3 | h26647
    · have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3
      rw [hq3]
      decide +kernel
    · have hq26 : q = 26647 := (Nat.prime_dvd_prime_iff_eq hq twistSmallPrime_prime).mp h26647
      rw [hq26]
      decide +kernel
  · have hqt : q = twistLargePrime :=
      (Nat.prime_dvd_prime_iff_eq hq twistLargePrime_prime).mp hlarge
    exact le_of_eq hqt

/-! ### Appendices A & B: End-to-End Published Specification Summary -/

/-- End-to-end summary of the published mathematical properties of ECCFROG522PP (Sections 4–6 and
Appendices A–B of `arXiv:2604.21261`), verified unconditionally under standard Lean axioms. -/
theorem eccFrog522pp_specification_summary :
    fieldPrime.Prime ∧
    (2 ^ 521 ≤ fieldPrime ∧ fieldPrime < 2 ^ 522) ∧
    deriveCoeffB publicSeed coeffIndex = coeffB ∧
    (2 ≤ coeffB ∧ coeffB ≤ fieldPrime - 2) ∧
    eccFrog522ppCurve.IsElliptic ∧
    deriveBasePointX publicSeed basePointIndex = basePointX ∧
    groupOrder.Prime ∧
    (2 ^ 520 ≤ groupOrder ∧ groupOrder < 2 ^ 521) ∧
    addOrderOf basePoint = groupOrder ∧
    Nat.card eccFrog522ppCurve.toAffine.Point = groupOrder ∧
    Nat.card eccFrog522ppCurve.toAffine.Point / groupOrder = 1 ∧
    eccFrog522ppCurve.frobeniusTrace = frobeniusTracePublished ∧
    eccFrog522ppCurve.frobeniusTrace ^ 2 - 4 * (fieldPrime : Int) = cmDiscriminantPublished ∧
    (∀ k m : Nat, 1 ≤ k → k ≤ 100000 → k * m ^ 2 ≠ cmDiscriminantPublished.natAbs) ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 200 → (fieldPrime : ZMod groupOrder) ^ k ≠ 1) ∧
    14 ≤ orderOf (fieldPrime : ZMod groupOrder) ∧
    Nat.card eccFrog522ppTwist.toAffine.Point = twistOrderPublished ∧
    twistLargePrime.Prime ∧
    twistLargePrime ∣ twistOrderPublished ∧
    (2 ^ 504 ≤ twistLargePrime ∧ twistLargePrime < 2 ^ 505) :=
  ⟨fieldPrime_prime, fieldPrime_bitLength, deriveCoeffB_eq_coeffB, coeffB_bounds,
    eccFrog522ppCurve_isElliptic, deriveBasePointX_eq_basePointX, groupOrder_prime,
    groupOrder_bitLength, addOrderOf_basePoint, card_eccFrog522ppCurve_points, cofactor_eq_one,
    eccFrog522ppCurve_frobeniusTrace, eccFrog522ppCurve_cmDiscriminant,
    cmDiscriminant_no_small_squarefree_core, antiMov_check, embeddingDegree_ge_14,
    card_eccFrog522ppTwist_points, twistLargePrime_prime, twistLargePrime_dvd_twistOrder,
    twistLargePrime_bitLength⟩

end Papers.arxiv_2604_21261
