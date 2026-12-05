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

public import Mathlib.Algebra.Group.Nat.Defs

/-!
# ECCFROG522PP Published Parameters

This module defines the exact published numerical parameters, public seed, search indices,
Frobenius trace, CM discriminant, and quadratic-twist order for the 522-bit short Weierstrass
elliptic curve ECCFROG522PP from Victor Duarte Melo, *"ECCFROG522PP: An Enhanced 522 bit
Weierstrass Elliptic Curve"* (`arXiv:2604.21261`, Sections 4 and 6).

Multi-line decimal decompositions follow the exact line breaks of `main.tex` to keep every source
line within 100 columns while remaining transparent for direct digit-by-digit inspection.

## Main definitions

* `publicSeed`, `coeffIndex`, `basePointIndex`: Section 4 public derivation seed and search indices.
* `fieldPrime`, `coeffB`, `groupOrder`, `basePointX`, `basePointY`: Sections 4.1–4.4 parameters.
* `frobeniusTracePublished`, `cmDiscriminantPublished`, `twistOrderPublished`, `twistLargePrime`:
  Sections 6.2 and 6.4 security-check quantities.

## Main results

* `fieldPrime_eq_two_pow_add`, `fieldPrime_bitLength`, `fieldPrime_mod_four`: basic arithmetic
  properties of the 522-bit prime modulus `p = 2 ^ 521 + 887`.
* `coeffB_bounds`, `groupOrder_bitLength`, `twistLargePrime_bitLength`: range and bit-length
  properties matching Section 5.1, Section 6.4, and Appendix A.
* `frobeniusTracePublished_eq`, `cmDiscriminantPublished_eq`, `twistOrderPublished_eq`,
  `twistOrderPublished_factorization`: exact integer identities among `p`, `N`, `t`, `D`, and `N_t`.
-/

public section

namespace Papers.arxiv_2604_21261

/-- Public ASCII seed string `ECCFrog522PP|v1` (Section 4, `main.tex:120`). -/
@[expose] def publicSeed : String := "ECCFrog522PP|v1"

/-- Published coefficient search index `i = 1,294,798` (Section 4, `main.tex:126`). -/
@[expose] def coeffIndex : Nat := 1294798

/-- Published base point search index `j = 0` (Section 4, `main.tex:127`). -/
@[expose] def basePointIndex : Nat := 0

/-- Published 522-bit field prime `p` (Section 4.1, `main.tex:137-139`). -/
@[expose] def fieldPrime : Nat :=
  (686479766013060971498190079908139321726943530014330540939446345918554318 * 10 ^ 72 +
    339765605212255964066145455497729631139148085803712198799971664381257402) * 10 ^ 13 +
    8291115058039

/-- Published deterministic curve coefficient `b` (Section 4.2, `main.tex:147-149`). -/
@[expose] def coeffB : Nat :=
  (661139136184195850860452469937744791138999490012975421307768311225096419 * 10 ^ 72 +
    509388251093415492337101182055425457255989613682399356563300695566619742) * 10 ^ 10 +
    8760619911

/-- Published 521-bit prime subgroup order `N` (Section 4.3, `main.tex:157-159`). -/
@[expose] def groupOrder : Nat :=
  (686479766013060971498190079908139321726943530014330540939446345918554318 * 10 ^ 72 +
    339765470783993099806907243717889863432321841973824511791072608043490749) * 10 ^ 13 +
    5541251156283

/-- Published deterministic base point coordinate `G_x` (Section 4.4, `main.tex:169-171`). -/
@[expose] def basePointX : Nat :=
  (114836598700559139646235363713136312609767670986199491984058026550790121 * 10 ^ 72 +
    317888159000151000981405923011587990724012666535482931446873066751491073) * 10 ^ 11 +
    89798128134

/-- Published deterministic base point coordinate `G_y` (Section 4.4, `main.tex:175-177`). -/
@[expose] def basePointY : Nat :=
  (303869445742844202438813211737067794312734393851211346303431863870960045 * 10 ^ 72 +
    113632574702513861080239149191409127648110569935391920249490281068659303) * 10 ^ 13 +
    0172286395020

/-- Published Frobenius trace `t = p + 1 - N` (Section 6.2, `main.tex:221-222`). -/
@[expose] def frobeniusTracePublished : Int :=
  134428262864259238211779839767706826243829887687008899056337766653274986 * 10 ^ 7 + 3901757

/-- Published CM discriminant quantity `D = t^2 - 4p` (Section 6.2, `main.tex:233-235`). -/
@[expose] def cmDiscriminantPublished : Int :=
  -((25652094854852200923182489755562709400813783410907538423881259128294063 * 10 ^ 72 +
    827498368666061775444493529979367517268977200639940503231230605133844631) * 10 ^ 15 +
    506932712545107)

/-- Published quadratic twist order `N_t = p + 1 + t` (Section 6.4, `main.tex:253-255`). -/
@[expose] def twistOrderPublished : Nat :=
  (686479766013060971498190079908139321726943530014330540939446345918554318 * 10 ^ 72 +
    339765739640518828325383667277569398845974329633599885808870720719024056) * 10 ^ 13 +
    1040978959797

/-- The 505-bit prime factor `q_t` of `twistOrderPublished` (`N_t = 3 * 26647 * q_t`,
Section 6.4, `main.tex:258`). -/
@[expose] def twistLargePrime : Nat :=
  (858733023120877861795812011243466208487438898705708636293574443550311252 * 10 ^ 72 +
    473406311705531364788260926530277828455954178248458095106229244966943190) * 10 ^ 8 +
    73328817

/-- The field prime equals `2 ^ 521 + 887`. -/
theorem fieldPrime_eq_two_pow_add : fieldPrime = 2 ^ 521 + 887 := by
  decide +kernel

/-- The field modulus `p` has exact bit length 522 (`2^521 ≤ p < 2^522`, Appendix A). -/
theorem fieldPrime_bitLength : 2 ^ 521 ≤ fieldPrime ∧ fieldPrime < 2 ^ 522 := by
  decide +kernel

/-- The field prime satisfies `p ≡ 3 (mod 4)`. -/
theorem fieldPrime_mod_four : fieldPrime % 4 = 3 := by
  decide +kernel

/-- The curve coefficient `b` lies in `[2, p - 2]` (Section 5.1, `main.tex:193`). -/
theorem coeffB_bounds : 2 ≤ coeffB ∧ coeffB ≤ fieldPrime - 2 := by
  decide +kernel

/-- The base point coordinates lie in `[0, p)`. -/
theorem basePoint_lt_fieldPrime : basePointX < fieldPrime ∧ basePointY < fieldPrime := by
  decide +kernel

/-- The group order `N` has exact bit length 521 (`2^520 ≤ N < 2^521`, Appendix A). -/
theorem groupOrder_bitLength : 2 ^ 520 ≤ groupOrder ∧ groupOrder < 2 ^ 521 := by
  decide +kernel

/-- The published Frobenius trace satisfies `t = p + 1 - N` (Section 6.2). -/
theorem frobeniusTracePublished_eq :
    frobeniusTracePublished = (fieldPrime : Int) + 1 - (groupOrder : Int) := by
  decide +kernel

/-- The published CM discriminant satisfies `D = t^2 - 4p` (Section 6.2, eq. (7)). -/
theorem cmDiscriminantPublished_eq :
    cmDiscriminantPublished = frobeniusTracePublished ^ 2 - 4 * (fieldPrime : Int) := by
  decide +kernel

/-- The published CM discriminant is negative. -/
theorem cmDiscriminantPublished_neg : cmDiscriminantPublished < 0 := by
  decide +kernel

/-- The published twist order satisfies `N_t = p + 1 + t` (Section 6.4). -/
theorem twistOrderPublished_eq :
    (twistOrderPublished : Int) = (fieldPrime : Int) + 1 + frobeniusTracePublished := by
  decide +kernel

/-- The published twist order equals `2 * p + 2 - N`. -/
theorem twistOrderPublished_add_groupOrder :
    twistOrderPublished + groupOrder = 2 * fieldPrime + 2 := by
  decide +kernel

/-- Complete prime factorization of the quadratic twist order `N_t = 3 * 26647 * q_t`. -/
theorem twistOrderPublished_factorization :
    twistOrderPublished = 3 * 26647 * twistLargePrime := by
  decide +kernel

/-- The large prime factor `q_t` of the quadratic twist order has exact bit length 505
(`2^504 ≤ q_t < 2^505`, Section 6.4 & Appendix A). -/
theorem twistLargePrime_bitLength :
    2 ^ 504 ≤ twistLargePrime ∧ twistLargePrime < 2 ^ 505 := by
  decide +kernel

/-- The curve discriminant factor `4 * (-9)^3 + 27 * b^2` is nonzero modulo `p`. -/
theorem discr_factor_mod_ne_zero :
    (27 * coeffB ^ 2 + (fieldPrime - 4 * 9 ^ 3 % fieldPrime)) % fieldPrime ≠ 0 := by
  decide +kernel

end Papers.arxiv_2604_21261
