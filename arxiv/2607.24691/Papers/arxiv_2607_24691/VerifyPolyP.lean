module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Matić, Radoš Radoičić, "A
   computer-assisted proof of Kuperberg's six-cylinder conjecture", arXiv:2607.24691,
   https://arxiv.org/abs/2607.24691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24691.CertificateData
public import Papers.arxiv_2607_24691.HarmonicRepr
public import Papers.arxiv_2607_24691.Poly4Int
public import Papers.arxiv_2607_24691.PolynomialReduction
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Kernel Verification of the Certificate Polynomial `P(q)`

Splits the pure-integer identity `450971566080 * P(q) = 13440 * certP25IntLiteral(q)` by harmonic
degree `ℓ ∈ {0, 1, 2, 3}` and column index `j` so every kernel `decide` check runs rapidly under
default recursion-depth and heartbeat budgets.

## Main declarations

* `Papers.arxiv_2607_24691.certP25IntLiteral`: explicit 35-term pure-integer polynomial
  `2^25 * P(q)`.
* `Papers.arxiv_2607_24691.toMvPoly4IntR_certP25IntLiteral`: bridge theorem identifying
  `toMvPoly4IntR certP25IntLiteral` with `2^25 * polyP (weightsRat) THarm certCMat`.

## Source correspondence

* `cylindersKuperberg.tex` (`arXiv:2607.24691`):
  - Section 6.4: explicit expansion of the certificate polynomial `P(q)` in
    quaternion coordinates.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24691

/-- Odd double factorial `(2ℓ + 3)!!` for `ℓ ∈ {0, 1, 2, 3}` as an integer. -/
@[expose] def oddDblFact : Fin 4 → ℤ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 15
  | ⟨2, _⟩ => 105
  | ⟨3, _⟩ => 945

private lemma oddDblFact_eq (ℓ : Fin 4) :
    oddDblFact ℓ = (Nat.doubleFactorial (2 * (ℓ.1 + 1) + 1) : ℤ) := by
  fin_cases ℓ <;> decide

/-- Common integer denominator `13440 * 2^25 = 450971566080` clearing harmonic weights in `P`. -/
@[expose] def certDPFull : ℤ := 450971566080

/-- Dyadic scale `2^25 = 33554432` for the explicit 35-term polynomial `certP25IntLiteral`. -/
@[expose] def certD25 : ℤ := 33554432

theorem certD25_def : certD25 = 33554432 := rfl

/-- Integer coefficient of `THarmInt4 ℓ i j` in `certDPFull * P(q)`. -/
@[expose] def certCoeffInt (ℓ : Fin 4) (i j : Fin (2 * (ℓ.1 + 1) + 1)) : ℤ :=
  (certDPFull * intMatGet (certCHatList ℓ) i.1 j.1 * oddDblFact ℓ) /
    (certScale * apolarInner3 (hBasisList ℓ j) (hBasisList ℓ j) *
      apolarInner3 (hBasisList ℓ i) (hBasisList ℓ i))

private lemma certCoeffInt_exact :
    ∀ (ℓ : Fin 4) (i j : Fin (2 * (ℓ.1 + 1) + 1)),
      (certScale * apolarInner3 (hBasisList ℓ j) (hBasisList ℓ j) *
          apolarInner3 (hBasisList ℓ i) (hBasisList ℓ i)) * certCoeffInt ℓ i j =
        certDPFull * intMatGet (certCHatList ℓ) i.1 j.1 * oddDblFact ℓ := by
  decide

/-- Column-`j` summand of level `ℓ` in `certDPFull * P(q)`, sharing `linSubst34Int` across `i`. -/
@[expose] def certPColInt (ℓ : Fin 4) (j : Fin (2 * (ℓ.1 + 1) + 1)) : Poly4Int :=
  let d := 2 * (ℓ.1 + 1) + 1
  let rotJ := linSubst34Int (Matrix.of fun r c ↦ quatRotInt4 c r) (hBasisList ℓ j)
  Poly4Int.mergeAll <| (List.finRange d).map fun i ↦
    let c := certCoeffInt ℓ i j
    if c = 0 then [] else Poly4Int.scale c (apolarInner34Int (hBasisList ℓ i) rotJ)

/-- Unscaled level-`ℓ` sum `∑ j, certPColInt ℓ j`. -/
@[expose] def certPLevelSumInt (ℓ : Fin 4) : Poly4Int :=
  Poly4Int.mergeAll <| (List.finRange (2 * (ℓ.1 + 1) + 1)).map (certPColInt ℓ)

/-- Explicit 35-term pure-integer polynomial `2^25 * P(q)`. -/
@[expose] def certP25IntLiteral : Poly4Int :=
  [((0, 0, 0, 8), 185450285), ((0, 0, 2, 6), -875643964), ((0, 0, 4, 4), 91417158),
   ((0, 0, 6, 2), -192001572), ((0, 0, 8, 0), -37764459), ((0, 2, 0, 6), 282042188),
   ((0, 2, 2, 4), -2312729268), ((0, 2, 4, 2), 274255500), ((0, 2, 6, 0), -176189484),
   ((0, 4, 0, 4), 172105494), ((0, 4, 2, 2), -915225084), ((0, 4, 4, 0), -136188738),
   ((0, 6, 0, 2), -164167596), ((0, 6, 2, 0), -171932460), ((0, 8, 0, 0), -37725867),
   ((2, 0, 0, 6), 354852644), ((2, 0, 2, 4), 749009460), ((2, 0, 4, 2), -483471732),
   ((2, 0, 6, 0), -167228508), ((2, 2, 0, 4), 732339036), ((2, 2, 2, 2), -4332934632),
   ((2, 2, 4, 0), -902372748), ((2, 4, 0, 2), -501023700), ((2, 4, 2, 0), 237628668),
   ((2, 6, 0, 0), -187099092), ((4, 0, 0, 4), 484325022), ((4, 0, 2, 2), 761744412),
   ((4, 0, 4, 0), 165908310), ((4, 2, 0, 2), 799889748), ((4, 2, 2, 0), -2292114324),
   ((4, 4, 0, 0), 93849126), ((6, 0, 0, 2), 349276932), ((6, 0, 2, 0), 279374508),
   ((6, 2, 0, 0), -877568700), ((8, 0, 0, 0), 187570269)]

private def certPLvlLit0 : Poly4Int :=
  [((0, 0, 0, 2), 993868001280), ((0, 0, 2, 0), -1002610667520), ((0, 2, 0, 0), -995898839040),
   ((2, 0, 0, 0), 1004641505280)]

private lemma certPLvl0_eq : certPLevelSumInt 0 = certPLvlLit0 := by
  decide

private def certPLvlLit1 : Poly4Int :=
  [((0, 0, 0, 4), 812321664000), ((0, 0, 2, 2), -4795987660800), ((0, 0, 4, 0), 811650739200),
   ((0, 2, 0, 2), -602862489600), ((0, 2, 2, 0), 558518016000), ((0, 4, 0, 0), 809289600000),
   ((2, 0, 0, 2), 524920166400), ((2, 0, 2, 0), -632434790400), ((2, 2, 0, 0), -4811393126400),
   ((4, 0, 0, 0), 819817958400)]

private lemma certPLvl1_eq : certPLevelSumInt 1 = certPLvlLit1 := by
  decide

private def certPColLit2_0 : Poly4Int :=
  [((0, 0, 0, 6), 198830929920), ((0, 0, 2, 4), -3694101626880), ((0, 0, 4, 2), 3694101626880),
   ((0, 0, 6, 0), -198830929920), ((0, 2, 0, 4), 115144888320), ((0, 2, 2, 2), 3578956738560),
   ((0, 2, 4, 0), -596492789760), ((0, 4, 0, 2), -115144888320), ((0, 4, 2, 0), -596492789760),
   ((0, 6, 0, 0), -198830929920), ((1, 1, 1, 3), 7618493030400), ((1, 1, 3, 1), -7618493030400),
   ((1, 3, 1, 1), -7618493030400), ((2, 0, 0, 4), 596492789760), ((2, 0, 2, 2), -3578956738560),
   ((2, 0, 4, 0), -115144888320), ((2, 2, 0, 2), -3578956738560), ((2, 2, 2, 0), 3578956738560),
   ((2, 4, 0, 0), 3694101626880), ((3, 1, 1, 1), 7618493030400), ((4, 0, 0, 2), 596492789760),
   ((4, 0, 2, 0), 115144888320), ((4, 2, 0, 0), -3694101626880), ((6, 0, 0, 0), 198830929920)]

private def certPColLit2_1 : Poly4Int :=
  [((0, 0, 0, 6), -365783040), ((0, 0, 2, 4), -69995520), ((0, 0, 4, 2), -69995520),
   ((0, 0, 6, 0), -365783040), ((0, 2, 0, 4), 5922524160), ((0, 2, 2, 2), 419973120),
   ((0, 2, 4, 0), -365783040), ((0, 4, 0, 2), -5922524160), ((0, 4, 2, 0), 365783040),
   ((0, 6, 0, 0), 365783040), ((1, 1, 1, 3), 6412492800), ((1, 1, 3, 1), 6412492800),
   ((1, 3, 1, 1), -6412492800), ((2, 0, 0, 4), -365783040), ((2, 0, 2, 2), 419973120),
   ((2, 0, 4, 0), 5922524160), ((2, 2, 0, 2), -419973120), ((2, 2, 2, 0), -419973120),
   ((2, 4, 0, 0), 69995520), ((3, 1, 1, 1), -6412492800), ((4, 0, 0, 2), 365783040),
   ((4, 0, 2, 0), -5922524160), ((4, 2, 0, 0), 69995520), ((6, 0, 0, 0), 365783040)]

private def certPColLit2_2 : Poly4Int :=
  [((0, 0, 0, 6), -235952640), ((0, 0, 2, 4), 2507420160), ((0, 0, 4, 2), -2507420160),
   ((0, 0, 6, 0), 235952640), ((0, 2, 0, 4), 1267822080), ((0, 2, 2, 2), -7606932480),
   ((0, 2, 4, 0), 235952640), ((0, 4, 0, 2), 1267822080), ((0, 4, 2, 0), -235952640),
   ((0, 6, 0, 0), -235952640), ((1, 1, 1, 3), 6367334400), ((1, 1, 3, 1), -6367334400),
   ((1, 3, 1, 1), 6367334400), ((2, 0, 0, 4), -235952640), ((2, 0, 2, 2), 7606932480),
   ((2, 0, 4, 0), -1267822080), ((2, 2, 0, 2), -7606932480), ((2, 2, 2, 0), 7606932480),
   ((2, 4, 0, 0), 2507420160), ((3, 1, 1, 1), -6367334400), ((4, 0, 0, 2), 235952640),
   ((4, 0, 2, 0), -1267822080), ((4, 2, 0, 0), -2507420160), ((6, 0, 0, 0), 235952640)]

private def certPColLit2_3 : Poly4Int :=
  [((0, 0, 0, 6), 305090150400), ((0, 0, 2, 4), -3430074009600), ((0, 0, 4, 2), 3430074009600),
   ((0, 0, 6, 0), -305090150400), ((0, 2, 0, 4), 379172505600), ((0, 2, 2, 2), -9152704512000),
   ((0, 2, 4, 0), 1525450752000), ((0, 4, 0, 2), -379172505600), ((0, 4, 2, 0), 1525450752000),
   ((0, 6, 0, 0), -305090150400), ((1, 1, 1, 3), -7618493030400), ((1, 1, 3, 1), 7618493030400),
   ((1, 3, 1, 1), 7618493030400), ((2, 0, 0, 4), -1525450752000), ((2, 0, 2, 2), 9152704512000),
   ((2, 0, 4, 0), -379172505600), ((2, 2, 0, 2), 9152704512000), ((2, 2, 2, 0), -9152704512000),
   ((2, 4, 0, 0), 3430074009600), ((3, 1, 1, 1), -7618493030400), ((4, 0, 0, 2), -1525450752000),
   ((4, 0, 2, 0), 379172505600), ((4, 2, 0, 0), -3430074009600), ((6, 0, 0, 0), 305090150400)]

private def certPColLit2_4 : Poly4Int :=
  [((0, 0, 0, 6), 1535385600), ((0, 0, 2, 4), -7676928000), ((0, 0, 4, 2), -7676928000),
   ((0, 0, 6, 0), 1535385600), ((0, 2, 0, 4), -7676928000), ((0, 2, 2, 2), 46061568000),
   ((0, 2, 4, 0), -7676928000), ((0, 4, 0, 2), -7676928000), ((0, 4, 2, 0), -7676928000),
   ((0, 6, 0, 0), 1535385600), ((2, 0, 0, 4), -7676928000), ((2, 0, 2, 2), 46061568000),
   ((2, 0, 4, 0), -7676928000), ((2, 2, 0, 2), 46061568000), ((2, 2, 2, 0), 46061568000),
   ((2, 4, 0, 0), -7676928000), ((4, 0, 0, 2), -7676928000), ((4, 0, 2, 0), -7676928000),
   ((4, 2, 0, 0), -7676928000), ((6, 0, 0, 0), 1535385600)]

private def certPColLit2_5 : Poly4Int :=
  [((0, 0, 0, 6), -675494400), ((0, 0, 2, 4), -801561600), ((0, 0, 4, 2), -801561600),
   ((0, 0, 6, 0), -675494400), ((0, 2, 0, 4), 801561600), ((0, 2, 2, 2), 4809369600),
   ((0, 2, 4, 0), 10132416000), ((0, 4, 0, 2), -801561600), ((0, 4, 2, 0), -10132416000),
   ((0, 6, 0, 0), 675494400), ((1, 1, 1, 3), -6412492800), ((1, 1, 3, 1), -6412492800),
   ((1, 3, 1, 1), 6412492800), ((2, 0, 0, 4), 10132416000), ((2, 0, 2, 2), 4809369600),
   ((2, 0, 4, 0), 801561600), ((2, 2, 0, 2), -4809369600), ((2, 2, 2, 0), -4809369600),
   ((2, 4, 0, 0), 801561600), ((3, 1, 1, 1), 6412492800), ((4, 0, 0, 2), -10132416000),
   ((4, 0, 2, 0), -801561600), ((4, 2, 0, 0), 801561600), ((6, 0, 0, 0), 675494400)]

private def certPColLit2_6 : Poly4Int :=
  [((0, 0, 0, 6), -703718400), ((0, 0, 2, 4), -795916800), ((0, 0, 4, 2), 795916800),
   ((0, 0, 6, 0), 703718400), ((0, 2, 0, 4), 795916800), ((0, 2, 2, 2), -4775500800),
   ((0, 2, 4, 0), -10555776000), ((0, 4, 0, 2), 795916800), ((0, 4, 2, 0), 10555776000),
   ((0, 6, 0, 0), -703718400), ((1, 1, 1, 3), -6367334400), ((1, 1, 3, 1), 6367334400),
   ((1, 3, 1, 1), -6367334400), ((2, 0, 0, 4), 10555776000), ((2, 0, 2, 2), 4775500800),
   ((2, 0, 4, 0), -795916800), ((2, 2, 0, 2), -4775500800), ((2, 2, 2, 0), 4775500800),
   ((2, 4, 0, 0), -795916800), ((3, 1, 1, 1), 6367334400), ((4, 0, 0, 2), -10555776000),
   ((4, 0, 2, 0), -795916800), ((4, 2, 0, 0), 795916800), ((6, 0, 0, 0), 703718400)]

private lemma certPCol2_0_eq : certPColInt 2 0 = certPColLit2_0 := by
  decide

private lemma certPCol2_1_eq : certPColInt 2 1 = certPColLit2_1 := by
  decide

private lemma certPCol2_2_eq : certPColInt 2 2 = certPColLit2_2 := by
  decide

private lemma certPCol2_3_eq : certPColInt 2 3 = certPColLit2_3 := by
  decide

private lemma certPCol2_4_eq : certPColInt 2 4 = certPColLit2_4 := by
  decide

private lemma certPCol2_5_eq : certPColInt 2 5 = certPColLit2_5 := by
  decide

private lemma certPCol2_6_eq : certPColInt 2 6 = certPColLit2_6 := by
  decide

private def certPLvlLit2 : Poly4Int :=
  [((0, 0, 0, 6), 503475517440), ((0, 0, 2, 4), -7131012618240), ((0, 0, 4, 2), 7113915648000),
   ((0, 0, 6, 0), -502487301120), ((0, 2, 0, 4), 495428290560), ((0, 2, 2, 2), -5534839296000),
   ((0, 2, 4, 0), 920727843840), ((0, 4, 0, 2), -506654668800), ((0, 4, 2, 0), 921834224640),
   ((0, 6, 0, 0), -502284088320), ((2, 0, 0, 4), -916548433920), ((2, 0, 2, 2), 5637421117440),
   ((2, 0, 4, 0), -497333975040), ((2, 2, 0, 2), 5602197565440), ((2, 2, 2, 0), -5520533114880),
   ((2, 4, 0, 0), 7119081768960), ((4, 0, 0, 2), -956721346560), ((4, 0, 2, 0), 477852641280),
   ((4, 2, 0, 0), -7132692510720), ((6, 0, 0, 0), 507437414400)]

private lemma certPLvl2_cols_eq :
    Poly4Int.mergeAll [certPColLit2_0, certPColLit2_1, certPColLit2_2, certPColLit2_3,
        certPColLit2_4, certPColLit2_5, certPColLit2_6] = certPLvlLit2 := by
  decide

private lemma toMvPoly4IntQ_certPLvl2 :
    toMvPoly4IntQ (certPLevelSumInt 2) = toMvPoly4IntQ certPLvlLit2 := by
  have hfr : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  rw [certPLevelSumInt]
  change toMvPoly4IntQ (Poly4Int.mergeAll ((List.finRange 7).map (certPColInt 2))) = _
  rw [hfr, toMvPoly4IntQ_mergeAll, ← certPLvl2_cols_eq, toMvPoly4IntQ_mergeAll]
  simp only [List.map_cons, List.map_nil, certPCol2_0_eq, certPCol2_1_eq, certPCol2_2_eq,
      certPCol2_3_eq, certPCol2_4_eq, certPCol2_5_eq, certPCol2_6_eq]

private def certPColLit3_0 : Poly4Int :=
  [((0, 0, 0, 8), 17327882880), ((0, 0, 2, 6), -965898017280), ((0, 0, 4, 4), 2647075697280),
   ((0, 0, 6, 2), -965898017280), ((0, 0, 8, 0), 17327882880), ((0, 2, 0, 6), 411405765120),
   ((0, 2, 2, 4), 126406344960), ((0, 2, 4, 2), -1520390269440), ((0, 2, 6, 0), 69311531520),
   ((0, 4, 0, 4), -1025734389120), ((0, 4, 2, 2), -143086487040), ((0, 4, 4, 0), 103967297280),
   ((0, 6, 0, 2), 411405765120), ((0, 6, 2, 0), 69311531520), ((0, 8, 0, 0), 17327882880),
   ((1, 1, 1, 5), 2754607564800), ((1, 1, 3, 3), -10335490099200), ((1, 1, 5, 1), 2754607564800),
   ((1, 3, 1, 3), -4355750246400), ((1, 3, 3, 1), 5509215129600), ((1, 5, 1, 1), 2754607564800),
   ((2, 0, 0, 6), 69311531520), ((2, 0, 2, 4), -1520390269440), ((2, 0, 4, 2), 126406344960),
   ((2, 0, 6, 0), 411405765120), ((2, 2, 0, 4), -143086487040), ((2, 2, 2, 2), 9222422469120),
   ((2, 2, 4, 0), -143086487040), ((2, 4, 0, 2), 126406344960), ((2, 4, 2, 0), -1520390269440),
   ((2, 6, 0, 0), -965898017280), ((3, 1, 1, 3), 5509215129600), ((3, 1, 3, 1), -4355750246400),
   ((3, 3, 1, 1), -10335490099200), ((4, 0, 0, 4), 103967297280), ((4, 0, 2, 2), -143086487040),
   ((4, 0, 4, 0), -1025734389120), ((4, 2, 0, 2), -1520390269440), ((4, 2, 2, 0), 126406344960),
   ((4, 4, 0, 0), 2647075697280), ((5, 1, 1, 1), 2754607564800), ((6, 0, 0, 2), 69311531520),
   ((6, 0, 2, 0), 411405765120), ((6, 2, 0, 0), -965898017280), ((8, 0, 0, 0), 17327882880)]

private def certPColLit3_1 : Poly4Int :=
  [((0, 0, 0, 8), -338688000), ((0, 0, 2, 6), 7586611200), ((0, 0, 6, 2), -7586611200),
   ((0, 0, 8, 0), 338688000), ((0, 2, 0, 6), 2574028800), ((0, 2, 2, 4), -79252992000),
   ((0, 2, 4, 2), 34546176000), ((0, 2, 6, 0), 677376000), ((0, 4, 0, 4), -677376000),
   ((0, 4, 2, 2), 44706816000), ((0, 6, 0, 2), 2574028800), ((0, 6, 2, 0), -677376000),
   ((0, 8, 0, 0), -338688000), ((1, 1, 1, 5), -47145369600), ((1, 1, 5, 1), 47145369600),
   ((1, 3, 1, 3), 157151232000), ((1, 5, 1, 1), -47145369600), ((2, 0, 0, 6), -677376000),
   ((2, 0, 2, 4), -34546176000), ((2, 0, 4, 2), 79252992000), ((2, 0, 6, 0), -2574028800),
   ((2, 2, 0, 4), 44706816000), ((2, 2, 4, 0), -44706816000), ((2, 4, 0, 2), -79252992000),
   ((2, 4, 2, 0), -34546176000), ((2, 6, 0, 0), 7586611200), ((3, 1, 3, 1), -157151232000),
   ((4, 0, 2, 2), -44706816000), ((4, 0, 4, 0), 677376000), ((4, 2, 0, 2), 34546176000),
   ((4, 2, 2, 0), 79252992000), ((5, 1, 1, 1), 47145369600), ((6, 0, 0, 2), 677376000),
   ((6, 0, 2, 0), -2574028800), ((6, 2, 0, 0), -7586611200), ((8, 0, 0, 0), 338688000)]

private def certPColLit3_2 : Poly4Int :=
  [((0, 0, 0, 8), -48384000), ((0, 0, 2, 6), 955584000), ((0, 0, 4, 4), -2056320000),
   ((0, 0, 6, 2), 955584000), ((0, 0, 8, 0), -48384000), ((0, 2, 0, 6), 495936000),
   ((0, 2, 2, 4), -5443200000), ((0, 2, 4, 2), 3447360000), ((0, 2, 6, 0), -96768000),
   ((0, 4, 2, 2), 1995840000), ((0, 6, 0, 2), -495936000), ((0, 6, 2, 0), 96768000),
   ((0, 8, 0, 0), 48384000), ((1, 1, 1, 5), 2032128000), ((1, 1, 3, 3), -6773760000),
   ((1, 1, 5, 1), 2032128000), ((1, 5, 1, 1), -2032128000), ((2, 0, 0, 6), -96768000),
   ((2, 0, 2, 4), 3447360000), ((2, 0, 4, 2), -5443200000), ((2, 0, 6, 0), 495936000),
   ((2, 2, 0, 4), -1995840000), ((2, 2, 4, 0), -1995840000), ((2, 4, 0, 2), 5443200000),
   ((2, 4, 2, 0), -3447360000), ((2, 6, 0, 0), -955584000), ((3, 3, 1, 1), 6773760000),
   ((4, 0, 2, 2), 1995840000), ((4, 2, 0, 2), -3447360000), ((4, 2, 2, 0), 5443200000),
   ((4, 4, 0, 0), 2056320000), ((5, 1, 1, 1), -2032128000), ((6, 0, 0, 2), 96768000),
   ((6, 0, 2, 0), -495936000), ((6, 2, 0, 0), -955584000), ((8, 0, 0, 0), 48384000)]

private def certPColLit3_3 : Poly4Int :=
  [((0, 0, 0, 8), 152361216000), ((0, 0, 2, 6), -2766184646400), ((0, 0, 4, 4), 6407241523200),
   ((0, 0, 6, 2), -2766184646400), ((0, 0, 8, 0), 152361216000), ((0, 2, 0, 6), -890484537600),
   ((0, 2, 2, 4), -9141672960000), ((0, 2, 4, 2), 12190993516800), ((0, 2, 6, 0), -609444864000),
   ((0, 4, 0, 4), 2734431436800), ((0, 4, 2, 2), 6092352403200), ((0, 4, 4, 0), -1523612160000),
   ((0, 6, 0, 2), -890484537600), ((0, 6, 2, 0), -609444864000), ((0, 8, 0, 0), 152361216000),
   ((1, 1, 1, 5), 235770393600), ((1, 1, 3, 3), 7345620172800), ((1, 1, 5, 1), 235770393600),
   ((1, 3, 1, 3), 7345620172800), ((1, 3, 3, 1), -15477141657600), ((1, 5, 1, 1), 235770393600),
   ((2, 0, 0, 6), -609444864000), ((2, 0, 2, 4), 12190993516800), ((2, 0, 4, 2), -9141672960000),
   ((2, 0, 6, 0), -890484537600), ((2, 2, 0, 4), 6092352403200), ((2, 2, 2, 2), -54850037760000),
   ((2, 2, 4, 0), 6092352403200), ((2, 4, 0, 2), -9141672960000), ((2, 4, 2, 0), 12190993516800),
   ((2, 6, 0, 0), -2766184646400), ((3, 1, 1, 3), -15477141657600), ((3, 1, 3, 1), 7345620172800),
   ((3, 3, 1, 1), 7345620172800), ((4, 0, 0, 4), -1523612160000), ((4, 0, 2, 2), 6092352403200),
   ((4, 0, 4, 0), 2734431436800), ((4, 2, 0, 2), 12190993516800), ((4, 2, 2, 0), -9141672960000),
   ((4, 4, 0, 0), 6407241523200), ((5, 1, 1, 1), 235770393600), ((6, 0, 0, 2), -609444864000),
   ((6, 0, 2, 0), -890484537600), ((6, 2, 0, 0), -2766184646400), ((8, 0, 0, 0), 152361216000)]

private def certPColLit3_4 : Poly4Int :=
  [((0, 0, 0, 8), 140313600), ((0, 0, 2, 6), -1277337600), ((0, 0, 6, 2), 1277337600),
   ((0, 0, 8, 0), -140313600), ((0, 2, 0, 6), -2090188800), ((0, 2, 2, 4), 16837632000),
   ((0, 2, 4, 2), -2322432000), ((0, 2, 6, 0), 561254400), ((0, 4, 2, 2), -14515200000),
   ((0, 4, 4, 0), 1403136000), ((0, 6, 0, 2), 2090188800), ((0, 6, 2, 0), 561254400),
   ((0, 8, 0, 0), -140313600), ((1, 1, 1, 5), -4877107200), ((1, 1, 5, 1), 4877107200),
   ((1, 3, 3, 1), -16257024000), ((1, 5, 1, 1), 4877107200), ((2, 0, 0, 6), -561254400),
   ((2, 0, 2, 4), 2322432000), ((2, 0, 4, 2), -16837632000), ((2, 0, 6, 0), 2090188800),
   ((2, 2, 0, 4), 14515200000), ((2, 2, 4, 0), -14515200000), ((2, 4, 0, 2), -16837632000),
   ((2, 4, 2, 0), -2322432000), ((2, 6, 0, 0), 1277337600), ((3, 1, 1, 3), 16257024000),
   ((4, 0, 0, 4), -1403136000), ((4, 0, 2, 2), 14515200000), ((4, 2, 0, 2), 2322432000),
   ((4, 2, 2, 0), 16837632000), ((5, 1, 1, 1), -4877107200), ((6, 0, 0, 2), -561254400),
   ((6, 0, 2, 0), -2090188800), ((6, 2, 0, 0), -1277337600), ((8, 0, 0, 0), 140313600)]

private def certPColLit3_5 : Poly4Int :=
  [((0, 0, 0, 8), -2235340800), ((0, 0, 2, 6), 21540556800), ((0, 0, 6, 2), -21540556800),
   ((0, 0, 8, 0), 2235340800), ((0, 2, 0, 6), 9754214400), ((0, 2, 2, 4), -58931712000),
   ((0, 2, 4, 2), 264176640000), ((0, 2, 6, 0), -31294771200), ((0, 4, 0, 4), 19643904000),
   ((0, 4, 2, 2), -205244928000), ((0, 6, 0, 2), 9754214400), ((0, 6, 2, 0), 31294771200),
   ((0, 8, 0, 0), -2235340800), ((1, 1, 1, 5), 47145369600), ((1, 1, 5, 1), -47145369600),
   ((1, 3, 1, 3), -157151232000), ((1, 5, 1, 1), 47145369600), ((2, 0, 0, 6), 31294771200),
   ((2, 0, 2, 4), -264176640000), ((2, 0, 4, 2), 58931712000), ((2, 0, 6, 0), -9754214400),
   ((2, 2, 0, 4), -205244928000), ((2, 2, 4, 0), 205244928000), ((2, 4, 0, 2), -58931712000),
   ((2, 4, 2, 0), -264176640000), ((2, 6, 0, 0), 21540556800), ((3, 1, 3, 1), 157151232000),
   ((4, 0, 2, 2), 205244928000), ((4, 0, 4, 0), -19643904000), ((4, 2, 0, 2), 264176640000),
   ((4, 2, 2, 0), 58931712000), ((5, 1, 1, 1), -47145369600), ((6, 0, 0, 2), -31294771200),
   ((6, 0, 2, 0), -9754214400), ((6, 2, 0, 0), -21540556800), ((8, 0, 0, 0), 2235340800)]

private def certPColLit3_6 : Poly4Int :=
  [((0, 0, 0, 8), -508032000), ((0, 0, 2, 6), 3302208000), ((0, 0, 4, 4), 846720000),
   ((0, 0, 6, 2), 3302208000), ((0, 0, 8, 0), -508032000), ((0, 2, 0, 6), 3810240000),
   ((0, 2, 2, 4), -2540160000), ((0, 2, 4, 2), -52073280000), ((0, 2, 6, 0), 7112448000),
   ((0, 4, 2, 2), 54613440000), ((0, 6, 0, 2), -3810240000), ((0, 6, 2, 0), -7112448000),
   ((0, 8, 0, 0), 508032000), ((1, 1, 1, 5), -2032128000), ((1, 1, 3, 3), 6773760000),
   ((1, 1, 5, 1), -2032128000), ((1, 5, 1, 1), 2032128000), ((2, 0, 0, 6), 7112448000),
   ((2, 0, 2, 4), -52073280000), ((2, 0, 4, 2), -2540160000), ((2, 0, 6, 0), 3810240000),
   ((2, 2, 0, 4), -54613440000), ((2, 2, 4, 0), -54613440000), ((2, 4, 0, 2), 2540160000),
   ((2, 4, 2, 0), 52073280000), ((2, 6, 0, 0), -3302208000), ((3, 3, 1, 1), -6773760000),
   ((4, 0, 2, 2), 54613440000), ((4, 2, 0, 2), 52073280000), ((4, 2, 2, 0), 2540160000),
   ((4, 4, 0, 0), -846720000), ((5, 1, 1, 1), 2032128000), ((6, 0, 0, 2), -7112448000),
   ((6, 0, 2, 0), -3810240000), ((6, 2, 0, 0), -3302208000), ((8, 0, 0, 0), 508032000)]

private def certPColLit3_7 : Poly4Int :=
  [((0, 0, 0, 8), 15207091200), ((0, 0, 2, 6), -249198163200), ((0, 0, 4, 4), 186866870400),
   ((0, 0, 6, 2), -249198163200), ((0, 0, 8, 0), 15207091200), ((0, 2, 0, 6), 249198163200),
   ((0, 2, 2, 4), -1121201222400), ((0, 2, 4, 2), 3737972448000), ((0, 2, 6, 0), -425798553600),
   ((0, 4, 0, 4), 186866870400), ((0, 4, 2, 2), -3737972448000), ((0, 4, 4, 0), 1064496384000),
   ((0, 6, 0, 2), 249198163200), ((0, 6, 2, 0), -425798553600), ((0, 8, 0, 0), 15207091200),
   ((1, 1, 1, 5), -2990377958400), ((1, 1, 3, 3), 2989869926400), ((1, 1, 5, 1), -2990377958400),
   ((1, 3, 1, 3), -2989869926400), ((1, 3, 3, 1), 9967926528000), ((1, 5, 1, 1), -2990377958400),
   ((2, 0, 0, 6), -425798553600), ((2, 0, 2, 4), 3737972448000), ((2, 0, 4, 2), -1121201222400),
   ((2, 0, 6, 0), 249198163200), ((2, 2, 0, 4), -3737972448000), ((2, 2, 2, 2), 6727207334400),
   ((2, 2, 4, 0), -3737972448000), ((2, 4, 0, 2), -1121201222400), ((2, 4, 2, 0), 3737972448000),
   ((2, 6, 0, 0), -249198163200), ((3, 1, 1, 3), 9967926528000), ((3, 1, 3, 1), -2989869926400),
   ((3, 3, 1, 1), 2989869926400), ((4, 0, 0, 4), 1064496384000), ((4, 0, 2, 2), -3737972448000),
   ((4, 0, 4, 0), 186866870400), ((4, 2, 0, 2), 3737972448000), ((4, 2, 2, 0), -1121201222400),
   ((4, 4, 0, 0), 186866870400), ((5, 1, 1, 1), -2990377958400), ((6, 0, 0, 2), -425798553600),
   ((6, 0, 2, 0), 249198163200), ((6, 2, 0, 0), -249198163200), ((8, 0, 0, 0), 15207091200)]

private def certPColLit3_8 : Poly4Int :=
  [((0, 0, 0, 8), 880588800), ((0, 0, 2, 6), 406425600), ((0, 0, 6, 2), -406425600),
   ((0, 0, 8, 0), -880588800), ((0, 2, 0, 6), -406425600), ((0, 2, 4, 2), 6096384000),
   ((0, 2, 6, 0), 24656486400), ((0, 4, 2, 2), -6096384000), ((0, 4, 4, 0), -61641216000),
   ((0, 6, 0, 2), 406425600), ((0, 6, 2, 0), 24656486400), ((0, 8, 0, 0), -880588800),
   ((1, 1, 1, 5), 4877107200), ((1, 1, 5, 1), -4877107200), ((1, 3, 3, 1), 16257024000),
   ((1, 5, 1, 1), -4877107200), ((2, 0, 0, 6), -24656486400), ((2, 0, 2, 4), -6096384000),
   ((2, 0, 6, 0), 406425600), ((2, 2, 0, 4), 6096384000), ((2, 2, 4, 0), -6096384000),
   ((2, 4, 2, 0), 6096384000), ((2, 6, 0, 0), -406425600), ((3, 1, 1, 3), -16257024000),
   ((4, 0, 0, 4), 61641216000), ((4, 0, 2, 2), 6096384000), ((4, 2, 0, 2), -6096384000),
   ((5, 1, 1, 1), 4877107200), ((6, 0, 0, 2), -24656486400), ((6, 0, 2, 0), -406425600),
   ((6, 2, 0, 0), 406425600), ((8, 0, 0, 0), 880588800)]

private lemma certPCol3_0_eq : certPColInt 3 0 = certPColLit3_0 := by
  decide

private lemma certPCol3_1_eq : certPColInt 3 1 = certPColLit3_1 := by
  decide

private lemma certPCol3_2_eq : certPColInt 3 2 = certPColLit3_2 := by
  decide

private lemma certPCol3_3_eq : certPColInt 3 3 = certPColLit3_3 := by
  decide

private lemma certPCol3_4_eq : certPColInt 3 4 = certPColLit3_4 := by
  decide

private lemma certPCol3_5_eq : certPColInt 3 5 = certPColLit3_5 := by
  decide

private lemma certPCol3_6_eq : certPColInt 3 6 = certPColLit3_6 := by
  decide

private lemma certPCol3_7_eq : certPColInt 3 7 = certPColLit3_7 := by
  decide

private lemma certPCol3_8_eq : certPColInt 3 8 = certPColLit3_8 := by
  decide

private def certPLvlLit3 : Poly4Int :=
  [((0, 0, 0, 8), 182786647680), ((0, 0, 2, 6), -3948766778880), ((0, 0, 4, 4), 9239974490880),
   ((0, 0, 6, 2), -4005279290880), ((0, 0, 8, 0), 185892900480), ((0, 2, 0, 6), -215742804480),
   ((0, 2, 2, 4), -10265798269440), ((0, 2, 4, 2), 14662446543360), ((0, 2, 6, 0), -964315860480),
   ((0, 4, 0, 4), 1914530446080), ((0, 4, 2, 2), 2086753052160), ((0, 4, 4, 0), -415386558720),
   ((0, 6, 0, 2), -219361927680), ((0, 6, 2, 0), -917112430080), ((0, 8, 0, 0), 181857674880),
   ((2, 0, 0, 6), -953516551680), ((2, 0, 2, 4), 14057453007360), ((2, 0, 4, 2), -10023104125440),
   ((2, 0, 6, 0), -235406062080), ((2, 2, 0, 4), 2014757660160), ((2, 2, 2, 2), -38900407956480),
   ((2, 2, 4, 0), 2294610716160), ((2, 4, 0, 2), -10283506813440), ((2, 4, 2, 0), 14162252751360),
   ((2, 6, 0, 0), -3955540538880), ((4, 0, 0, 4), -294910398720), ((4, 0, 2, 2), 2449052444160),
   ((4, 0, 4, 0), 1876597390080), ((4, 2, 0, 2), 14752150479360), ((4, 2, 2, 0), -9973462141440),
   ((4, 4, 0, 0), 9242393690880), ((6, 0, 0, 2), -1028782702080), ((6, 0, 2, 0), -249011642880),
   ((6, 2, 0, 0), -4015536698880), ((8, 0, 0, 0), 189047537280)]

private lemma certPLvl3_cols_eq :
    Poly4Int.mergeAll [certPColLit3_0, certPColLit3_1, certPColLit3_2, certPColLit3_3,
        certPColLit3_4, certPColLit3_5, certPColLit3_6, certPColLit3_7,
        certPColLit3_8] = certPLvlLit3 := by
  decide

private lemma toMvPoly4IntQ_certPLvl3 :
    toMvPoly4IntQ (certPLevelSumInt 3) = toMvPoly4IntQ certPLvlLit3 := by
  have hfr : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
  rw [certPLevelSumInt]
  change toMvPoly4IntQ (Poly4Int.mergeAll ((List.finRange 9).map (certPColInt 3))) = _
  rw [hfr, toMvPoly4IntQ_mergeAll, ← certPLvl3_cols_eq, toMvPoly4IntQ_mergeAll]
  simp only [List.map_cons, List.map_nil, certPCol3_0_eq, certPCol3_1_eq, certPCol3_2_eq,
      certPCol3_3_eq, certPCol3_4_eq, certPCol3_5_eq, certPCol3_6_eq, certPCol3_7_eq,
      certPCol3_8_eq]

private lemma certPLvl_sum_eq_literal :
    Poly4Int.mergeAll
      [Poly4Int.mul (Poly4Int.pow normSqInt4 3) certPLvlLit0,
       Poly4Int.mul (Poly4Int.pow normSqInt4 2) certPLvlLit1,
       Poly4Int.mul (Poly4Int.pow normSqInt4 1) certPLvlLit2,
       Poly4Int.mul (Poly4Int.pow normSqInt4 0) certPLvlLit3] =
      Poly4Int.scale 13440 certP25IntLiteral := by
  decide

private lemma toMvPoly4IntQ_certPLvl (ℓ : Fin 4) :
    toMvPoly4IntQ (certPLevelSumInt ℓ) =
      match ℓ with
      | ⟨0, _⟩ => toMvPoly4IntQ certPLvlLit0
      | ⟨1, _⟩ => toMvPoly4IntQ certPLvlLit1
      | ⟨2, _⟩ => toMvPoly4IntQ certPLvlLit2
      | ⟨3, _⟩ => toMvPoly4IntQ certPLvlLit3 := by
  fin_cases ℓ <;> dsimp only
  · exact congrArg toMvPoly4IntQ certPLvl0_eq
  · exact congrArg toMvPoly4IntQ certPLvl1_eq
  · exact toMvPoly4IntQ_certPLvl2
  · exact toMvPoly4IntQ_certPLvl3

private lemma certCoeffInt_cast_mul (ℓ : Fin 4) (i j : Fin (2 * (ℓ.1 + 1) + 1)) :
    (certCoeffInt ℓ i j : ℝ) * (apolarInner3 (hBasisList ℓ i) (hBasisList ℓ i) : ℝ) =
      (certDPFull : ℝ) * (certCMat ℓ i j / (weightsRat ℓ j : ℝ)) := by
  have hex := certCoeffInt_exact ℓ i j
  have hcast :
      ((certScale : ℝ) * (apolarInner3 (hBasisList ℓ j) (hBasisList ℓ j) : ℝ) *
          (apolarInner3 (hBasisList ℓ i) (hBasisList ℓ i) : ℝ)) * (certCoeffInt ℓ i j : ℝ) =
        (certDPFull : ℝ) * (intMatGet (certCHatList ℓ) i.1 j.1 : ℝ) * (oddDblFact ℓ : ℝ) := by
    exact_mod_cast hex
  have hsc : (certScale : ℝ) ≠ 0 := by
    have hscZ : certScale = 1048576 := rfl
    rw [hscZ]
    norm_num
  have haj : (apolarInner3 (hBasisList ℓ j) (hBasisList ℓ j) : ℝ) ≠ 0 := by
    have hpos : 0 < apolarInner (hBasis ℓ j) (hBasis ℓ j) := apolarInner_hBasis_self_pos ℓ j
    rw [hBasis_def, apolarInner_toMvPoly3] at hpos
    have hposR : (0 : ℝ) < (apolarInner3 (hBasisList ℓ j) (hBasisList ℓ j) : ℝ) := by
      exact_mod_cast hpos
    exact hposR.ne'
  have hodf : (oddDblFact ℓ : ℝ) = (Nat.doubleFactorial (2 * (ℓ.1 + 1) + 1) : ℝ) := by
    exact_mod_cast oddDblFact_eq ℓ
  have hw : (weightsRat ℓ j : ℝ) =
      (apolarInner3 (hBasisList ℓ j) (hBasisList ℓ j) : ℝ) / (oddDblFact ℓ : ℝ) := by
    rw [weightsRat_def, hodf]
    push_cast
    rfl
  rw [certCMat_def, Matrix.of_apply, hw]
  have hodf_ne : (oddDblFact ℓ : ℝ) ≠ 0 := by
    rw [hodf]
    exact_mod_cast (Nat.doubleFactorial_pos (2 * (ℓ.1 + 1) + 1)).ne'
  field_simp [hsc, haj, hodf_ne]
  linarith

private lemma toMvPoly4IntR_certPLevelSumInt (ℓ : Fin 4) :
    toMvPoly4IntR (Poly4Int.mul (Poly4Int.pow normSqInt4 (3 - ℓ.1)) (certPLevelSumInt ℓ)) =
      MvPolynomial.C (certDPFull : ℝ) *
        ((MvPolynomial.normSq (Fin 4) ℝ) ^ (3 - ℓ.1) *
          ∑ i : Fin (2 * (ℓ.1 + 1) + 1), ∑ j : Fin (2 * (ℓ.1 + 1) + 1),
            MvPolynomial.C (certCMat ℓ i j / (weightsRat ℓ j : ℝ)) * THarm ℓ i j) := by
  let d := 2 * (ℓ.1 + 1) + 1
  have hrat :
      toMvPoly4IntQ (Poly4Int.mul (Poly4Int.pow normSqInt4 (3 - ℓ.1)) (certPLevelSumInt ℓ)) =
        (MvPolynomial.normSq (Fin 4) ℚ) ^ (3 - ℓ.1) *
          ∑ i : Fin d, ∑ j : Fin d,
            toMvPoly4IntQ (let c := certCoeffInt ℓ i j;
              if c = 0 then [] else Poly4Int.scale c (THarmInt4 ℓ i j)) := by
    rw [toMvPoly4IntQ_mul, toMvPoly4IntQ_pow, toMvPoly4IntQ_normSqInt4, certPLevelSumInt,
      toMvPoly4IntQ_mergeAll, List.map_map]
    congr 1
    rw [Finset.sum_comm, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun j _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [certPColInt, toMvPoly4IntQ_mergeAll, List.map_map, Fin.sum_univ_def]
    rfl
  rw [toMvPoly4IntR_def, hrat, map_mul, map_pow, map_sum]
  have hnsq : MvPolynomial.map (algebraMap ℚ ℝ) (MvPolynomial.normSq (Fin 4) ℚ) =
      MvPolynomial.normSq (Fin 4) ℝ := by
    simp [MvPolynomial.normSq_def, map_sum, map_pow]
  rw [hnsq, mul_left_comm (MvPolynomial.C (certDPFull : ℝ))]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : MvPolynomial.map (algebraMap ℚ ℝ)
      (toMvPoly4IntQ (let c := certCoeffInt ℓ i j;
        if c = 0 then [] else Poly4Int.scale c (THarmInt4 ℓ i j))) =
      MvPolynomial.C ((certCoeffInt ℓ i j : ℝ) *
        (apolarInner3 (hBasisList ℓ i) (hBasisList ℓ i) : ℝ)) * THarm ℓ i j := by
    dsimp only
    split_ifs with hc
    · rw [toMvPoly4IntQ_nil, map_zero, hc]
      simp
    · rw [toMvPoly4IntQ_scale, toMvPoly4IntQ_THarmInt4, map_mul, map_mul,
        MvPolynomial.map_C, MvPolynomial.map_C, ← THarm_apply, ← mul_assoc, ← map_mul]
      simp
  rw [hterm, certCoeffInt_cast_mul, map_mul, mul_assoc]

/-- Exact bridge identifying `certP25IntLiteral` with `2^25 * P(q)` in `MvPolynomial (Fin 4) ℝ`. -/
theorem toMvPoly4IntR_certP25IntLiteral :
    toMvPoly4IntR certP25IntLiteral =
      MvPolynomial.C (certD25 : ℝ) *
        polyP (fun ℓ i ↦ (weightsRat ℓ i : ℝ)) THarm certCMat := by
  have hsumQ :
      ∑ ℓ : Fin 4,
          toMvPoly4IntQ (Poly4Int.mul (Poly4Int.pow normSqInt4 (3 - ℓ.1)) (certPLevelSumInt ℓ)) =
        toMvPoly4IntQ (Poly4Int.scale 13440 certP25IntLiteral) := by
    rw [← certPLvl_sum_eq_literal, toMvPoly4IntQ_mergeAll, Fin.sum_univ_four]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      toMvPoly4IntQ_mul, toMvPoly4IntQ_certPLvl]
    have h0 : (3 - (0 : Fin 4).1 : ℕ) = 3 := rfl
    have h1 : (3 - (1 : Fin 4).1 : ℕ) = 2 := rfl
    have h2 : (3 - (2 : Fin 4).1 : ℕ) = 1 := rfl
    have h3 : (3 - (3 : Fin 4).1 : ℕ) = 0 := rfl
    rw [h0, h1, h2, h3]
    ring
  have h1 :
      ∑ ℓ : Fin 4,
          toMvPoly4IntR (Poly4Int.mul (Poly4Int.pow normSqInt4 (3 - ℓ.1)) (certPLevelSumInt ℓ)) =
        MvPolynomial.C (certDPFull : ℝ) *
          polyP (fun ℓ i ↦ (weightsRat ℓ i : ℝ)) THarm certCMat := by
    rw [polyP_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ toMvPoly4IntR_certPLevelSumInt ℓ
  have h2 :
      ∑ ℓ : Fin 4,
          toMvPoly4IntR (Poly4Int.mul (Poly4Int.pow normSqInt4 (3 - ℓ.1)) (certPLevelSumInt ℓ)) =
        MvPolynomial.C (13440 : ℝ) * toMvPoly4IntR certP25IntLiteral := by
    simp only [toMvPoly4IntR_def, ← map_sum, hsumQ, toMvPoly4IntQ_scale, map_mul,
      MvPolynomial.map_C]
    simp
  have hmul : (certDPFull : ℝ) = (13440 : ℝ) * (certD25 : ℝ) := by
    norm_num [certDPFull, certD25]
  rw [h2, hmul, map_mul, mul_assoc] at h1
  have hne : (MvPolynomial.C (13440 : ℝ) : MvPolynomial (Fin 4) ℝ) ≠ 0 := by simp
  exact mul_left_cancel₀ hne h1

end Papers.arxiv_2607_24691
