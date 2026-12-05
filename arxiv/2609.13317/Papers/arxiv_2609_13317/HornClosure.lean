module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnus Boman, "A Catalogue of Properties of
   Binary Relations: Entailments, Incompatibilities, and Independence Results", arXiv:2609.13317
   (v1), https://arxiv.org/abs/2609.13317. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13317.Incompatibilities
public import Papers.arxiv_2609_13317.Semantics

/-!
# Table 1 Horn Basis, Semantic Soundness, and Kernel-Checked Bitmask Closure

This module formalizes Section 12 (, Table 1) and the Horn closure layer of
Section 10.4 in
`arXiv:2609.13317v1`:
- **Deductive Horn closure (`HornAtom`, `HornProvable`, `HornClosure`, `HornInconsistent`)**:
  the exact 38-rule Horn basis of Table 1 comprising the 7 solo rules, 24 compound rules in
  lexicographic order, and 7 structural rules ($\mathbf{P1}+\mathbf{P2}\to\bot$,
  $\mathbf{P3}+\mathbf{P7}+\mathbf{P8}\to\bot$, $\mathbf{P2}+\mathbf{P13}\to\mathsf{E}$,
  $\mathbf{P4}+\mathbf{P6}\to\mathsf{E}$, $\mathbf{P7}+\mathbf{P8}+\mathbf{P14}\to\mathsf{E}$,
  $\mathbf{P8}+\mathbf{P10}\to\mathsf{E}$, and $\mathsf{E}\to$ the 11 empty-relation properties).
- **Arbitrary-domain semantic soundness**: every rule of Table 1 is proved semantically sound on
  all non-empty domains (`HornProvable.sound`, `not_isConsistent_of_hornInconsistent`,
  `entails_of_mem_hornClosure`).
- **Computable bitmask closure coupled to `HornProvable`**: 15-bit property masks (`theoryMask`),
  17-bit deductive closure (`hornClosureMask`), and exact iff equivalence
  (`hornProvable_iff_testBit_hornClosureMask`, `mem_hornClosure_iff_testBit`,
  `hornInconsistent_iff_testBit`) certified across all $2^{15} = 32{,}768$ antecedent subsets by
  kernel reduction via a depth-15 binary tree (`checkPow2Masks`).

## Main declarations

- `RelProperty.IsEmptyProp`, `HornAtom`, `HornAtom.Holds`, `HornProvable`, `HornClosure`,
  `HornInconsistent`.
- `HornProvable.sound`, `not_isConsistent_of_hornInconsistent`, `entails_of_mem_hornClosure`.
- `RelProperty.bitIdx`, `HornAtom.bitIdx`, `allRelProperties`, `theoryMask`, `hornRules`,
  `hornStepMask`, `hornClosureMask`, `checkPow2Masks`, `checkPow2Masks_spec`,
  `hornProvable_iff_testBit_hornClosureMask`, `mem_hornClosure_iff_testBit`,
  `hornInconsistent_iff_testBit`.

## Source correspondence

- `binary_relations_catalogue_Final.tex`
  (, Table 1, ,
  ): `RelProperty.IsEmptyProp`, `HornAtom`, `HornAtom.Holds`,
  `HornProvable`, `HornClosure`, `HornInconsistent`, `HornProvable.sound`,
  `not_isConsistent_of_hornInconsistent`, `entails_of_mem_hornClosure`, `theoryMask`, `hornRules`,
  `hornStepMask`, `hornClosureMask`, `checkPow2Masks`,
  `hornProvable_iff_testBit_hornClosureMask`, `mem_hornClosure_iff_testBit`,
  `hornInconsistent_iff_testBit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13317

open SetRel

universe u

namespace RelProperty

/-- Boolean predicate identifying the eleven properties satisfied by the empty relation
($\mathbf{P2}, \mathbf{P4}, \mathbf{P5}, \mathbf{P6}, \mathbf{P7}, \mathbf{P8}, \mathbf{P9},
\mathbf{P10}, \mathbf{P13}, \mathbf{P14}, \mathbf{P15}$). -/
def IsEmptyProp : RelProperty → Bool
  | .p1 | .p3 | .p11 | .p12 => false
  | _ => true

/-- Every property `p` with `p.IsEmptyProp = true` holds on `(∅ : SetRel D D)`. -/
theorem holds_empty_of_isEmptyProp {D : Type u} {p : RelProperty} (hp : p.IsEmptyProp = true) :
    p.Holds (∅ : SetRel D D) := by
  cases p <;> simp_all [IsEmptyProp, isIrrefl_empty, SetRel.isSymm_empty,
    isAntisymm_empty, SetRel.isTrans_empty]

/-- Zero-based bit index `0..14` of a catalogued relational property `p : RelProperty`. -/
def bitIdx : RelProperty → Nat
  | .p1  => 0
  | .p2  => 1
  | .p3  => 2
  | .p4  => 3
  | .p5  => 4
  | .p6  => 5
  | .p7  => 6
  | .p8  => 7
  | .p9  => 8
  | .p10 => 9
  | .p11 => 10
  | .p12 => 11
  | .p13 => 12
  | .p14 => 13
  | .p15 => 14

/-- Every `p : RelProperty` has `p.bitIdx < 15`. -/
theorem bitIdx_lt (p : RelProperty) : p.bitIdx < 15 := by
  cases p <;> decide

/-- Injectivity of `RelProperty.bitIdx`. -/
theorem bitIdx_injective : Function.Injective RelProperty.bitIdx := by
  intro p q h
  cases p <;> cases q <;> simp_all [bitIdx]

end RelProperty

/-- Ordered list of all fifteen catalogued relational properties $\mathbf{P1}$--$\mathbf{P15}$. -/
def allRelProperties : List RelProperty :=
  [.p1, .p2, .p3, .p4, .p5, .p6, .p7, .p8, .p9, .p10, .p11, .p12, .p13, .p14, .p15]

/-- Every property `p : RelProperty` belongs to `allRelProperties`. -/
theorem mem_allRelProperties (p : RelProperty) : p ∈ allRelProperties := by
  cases p <;> decide

/-- Atomic deductive state in the Table 1 Horn closure system: one of the fifteen relational
properties (`prop p`), the empty-relation assertion $\mathsf{E}$ (`emptyRel`), or inconsistency
$\bot$ (`bot`). -/
inductive HornAtom : Type
  | prop     : RelProperty → HornAtom
  | emptyRel : HornAtom
  | bot      : HornAtom
  deriving DecidableEq, Repr

namespace HornAtom

/-- Zero-based bit index `0..16` of `a : HornAtom` (`0..14` for properties, `15` for
$\mathsf{E}$, `16` for $\bot$). -/
def bitIdx : HornAtom → Nat
  | .prop p   => p.bitIdx
  | .emptyRel => 15
  | .bot      => 16

/-- Every `a : HornAtom` has `a.bitIdx < 17`. -/
theorem bitIdx_lt (a : HornAtom) : a.bitIdx < 17 := by
  cases a with
  | prop p => exact Nat.lt_trans p.bitIdx_lt (by decide)
  | emptyRel => decide
  | bot => decide

/-- Injectivity of `HornAtom.bitIdx`. -/
theorem bitIdx_injective : Function.Injective HornAtom.bitIdx := by
  intro a b h
  cases a with
  | prop p =>
    cases b with
    | prop q => exact congrArg prop (RelProperty.bitIdx_injective h)
    | emptyRel => have := p.bitIdx_lt; simp [bitIdx] at h; omega
    | bot => have := p.bitIdx_lt; simp [bitIdx] at h; omega
  | emptyRel =>
    cases b with
    | prop q => have := q.bitIdx_lt; simp [bitIdx] at h; omega
    | emptyRel => rfl
    | bot => simp [bitIdx] at h
  | bot =>
    cases b with
    | prop q => have := q.bitIdx_lt; simp [bitIdx] at h; omega
    | emptyRel => simp [bitIdx] at h
    | bot => rfl

/-- Semantic interpretation of `a : HornAtom` on a binary relation `R : SetRel D D`. -/
def Holds {D : Type u} (R : SetRel D D) : HornAtom → Prop
  | .prop p   => p.Holds R
  | .emptyRel => R = ∅
  | .bot      => False

end HornAtom

/-- Inductive Horn derivability `HornProvable Γ a` under the 38-rule Table 1 Horn basis from a set
of relational properties `Γ : Set RelProperty`. -/
inductive HornProvable (Γ : Set RelProperty) : HornAtom → Prop
  | ax {p : RelProperty} : p ∈ Γ → HornProvable Γ (.prop p)
  | solo_p1_p3 : HornProvable Γ (.prop .p1) → HornProvable Γ (.prop .p3)
  | solo_p1_p10 : HornProvable Γ (.prop .p1) → HornProvable Γ (.prop .p10)
  | solo_p4_p14 : HornProvable Γ (.prop .p4) → HornProvable Γ (.prop .p14)
  | solo_p6_p2 : HornProvable Γ (.prop .p6) → HornProvable Γ (.prop .p2)
  | solo_p6_p5 : HornProvable Γ (.prop .p6) → HornProvable Γ (.prop .p5)
  | solo_p8_p2 : HornProvable Γ (.prop .p8) → HornProvable Γ (.prop .p2)
  | solo_p11_p1 : HornProvable Γ (.prop .p11) → HornProvable Γ (.prop .p1)
  | solo_p11_p12 : HornProvable Γ (.prop .p11) → HornProvable Γ (.prop .p12)
  | solo_p12_p15 : HornProvable Γ (.prop .p12) → HornProvable Γ (.prop .p15)
  | solo_p13_p10 : HornProvable Γ (.prop .p13) → HornProvable Γ (.prop .p10)
  | solo_p13_p14 : HornProvable Γ (.prop .p13) → HornProvable Γ (.prop .p14)
  | solo_p13_p15 : HornProvable Γ (.prop .p13) → HornProvable Γ (.prop .p15)
  | comp_p1_p4_p15_p13 :
      HornProvable Γ (.prop .p1) → HornProvable Γ (.prop .p4) →
      HornProvable Γ (.prop .p15) → HornProvable Γ (.prop .p13)
  | comp_p1_p9_p11 :
      HornProvable Γ (.prop .p1) → HornProvable Γ (.prop .p9) → HornProvable Γ (.prop .p11)
  | comp_p1_p12_p11 :
      HornProvable Γ (.prop .p1) → HornProvable Γ (.prop .p12) → HornProvable Γ (.prop .p11)
  | comp_p1_p13_p4 :
      HornProvable Γ (.prop .p1) → HornProvable Γ (.prop .p13) → HornProvable Γ (.prop .p4)
  | comp_p1_p13_p7 :
      HornProvable Γ (.prop .p1) → HornProvable Γ (.prop .p13) → HornProvable Γ (.prop .p7)
  | comp_p1_p15_p14 :
      HornProvable Γ (.prop .p1) → HornProvable Γ (.prop .p15) → HornProvable Γ (.prop .p14)
  | comp_p2_p5_p6 :
      HornProvable Γ (.prop .p2) → HornProvable Γ (.prop .p5) → HornProvable Γ (.prop .p6)
  | comp_p2_p7_p6 :
      HornProvable Γ (.prop .p2) → HornProvable Γ (.prop .p7) → HornProvable Γ (.prop .p6)
  | comp_p3_p4_p7_p1 :
      HornProvable Γ (.prop .p3) → HornProvable Γ (.prop .p4) →
      HornProvable Γ (.prop .p7) → HornProvable Γ (.prop .p1)
  | comp_p3_p4_p9_p15_p12 :
      HornProvable Γ (.prop .p3) → HornProvable Γ (.prop .p4) →
      HornProvable Γ (.prop .p9) → HornProvable Γ (.prop .p15) →
      HornProvable Γ (.prop .p12)
  | comp_p3_p7_p9_p14 :
      HornProvable Γ (.prop .p3) → HornProvable Γ (.prop .p7) →
      HornProvable Γ (.prop .p9) → HornProvable Γ (.prop .p14)
  | comp_p3_p7_p15_p14 :
      HornProvable Γ (.prop .p3) → HornProvable Γ (.prop .p7) →
      HornProvable Γ (.prop .p15) → HornProvable Γ (.prop .p14)
  | comp_p3_p8_p9_p4 :
      HornProvable Γ (.prop .p3) → HornProvable Γ (.prop .p8) →
      HornProvable Γ (.prop .p9) → HornProvable Γ (.prop .p4)
  | comp_p3_p8_p15_p14 :
      HornProvable Γ (.prop .p3) → HornProvable Γ (.prop .p8) →
      HornProvable Γ (.prop .p15) → HornProvable Γ (.prop .p14)
  | comp_p4_p5_p7 :
      HornProvable Γ (.prop .p4) → HornProvable Γ (.prop .p5) → HornProvable Γ (.prop .p7)
  | comp_p4_p7_p13 :
      HornProvable Γ (.prop .p4) → HornProvable Γ (.prop .p7) → HornProvable Γ (.prop .p13)
  | comp_p4_p12_p9 :
      HornProvable Γ (.prop .p4) → HornProvable Γ (.prop .p12) → HornProvable Γ (.prop .p9)
  | comp_p4_p13_p7 :
      HornProvable Γ (.prop .p4) → HornProvable Γ (.prop .p13) → HornProvable Γ (.prop .p7)
  | comp_p5_p9_p7 :
      HornProvable Γ (.prop .p5) → HornProvable Γ (.prop .p9) → HornProvable Γ (.prop .p7)
  | comp_p5_p13_p7 :
      HornProvable Γ (.prop .p5) → HornProvable Γ (.prop .p13) → HornProvable Γ (.prop .p7)
  | comp_p6_p9_p7 :
      HornProvable Γ (.prop .p6) → HornProvable Γ (.prop .p9) → HornProvable Γ (.prop .p7)
  | comp_p7_p12_p9 :
      HornProvable Γ (.prop .p7) → HornProvable Γ (.prop .p12) → HornProvable Γ (.prop .p9)
  | comp_p8_p9_p14_p4 :
      HornProvable Γ (.prop .p8) → HornProvable Γ (.prop .p9) →
      HornProvable Γ (.prop .p14) → HornProvable Γ (.prop .p4)
  | comp_p9_p13_p7 :
      HornProvable Γ (.prop .p9) → HornProvable Γ (.prop .p13) → HornProvable Γ (.prop .p7)
  | comp_p12_p13_p7 :
      HornProvable Γ (.prop .p12) → HornProvable Γ (.prop .p13) → HornProvable Γ (.prop .p7)
  | comp_p12_p13_p9 :
      HornProvable Γ (.prop .p12) → HornProvable Γ (.prop .p13) → HornProvable Γ (.prop .p9)
  | bot_p1_p2 :
      HornProvable Γ (.prop .p1) → HornProvable Γ (.prop .p2) → HornProvable Γ .bot
  | empty_p2_p13 :
      HornProvable Γ (.prop .p2) → HornProvable Γ (.prop .p13) → HornProvable Γ .emptyRel
  | bot_p3_p7_p8 :
      HornProvable Γ (.prop .p3) → HornProvable Γ (.prop .p7) →
      HornProvable Γ (.prop .p8) → HornProvable Γ .bot
  | empty_p4_p6 :
      HornProvable Γ (.prop .p4) → HornProvable Γ (.prop .p6) → HornProvable Γ .emptyRel
  | empty_p7_p8_p14 :
      HornProvable Γ (.prop .p7) → HornProvable Γ (.prop .p8) →
      HornProvable Γ (.prop .p14) → HornProvable Γ .emptyRel
  | empty_p8_p10 :
      HornProvable Γ (.prop .p8) → HornProvable Γ (.prop .p10) → HornProvable Γ .emptyRel
  | empty_prop {p : RelProperty} :
      p.IsEmptyProp = true → HornProvable Γ .emptyRel → HornProvable Γ (.prop p)

/-- Semantic soundness of `HornProvable Γ a` on every non-empty domain `D` in any universe `u`. -/
theorem HornProvable.sound {Γ : Set RelProperty} {a : HornAtom} (ha : HornProvable Γ a)
    {D : Type u} [Nonempty D] (R : SetRel D D) (hR : SatisfiesTheory R Γ) :
    a.Holds R := by
  induction ha with
  | ax hp => exact hR _ hp
  | solo_p1_p3 _ ih => exact @SetRel.isSerial_of_isRefl D R ih
  | solo_p1_p10 _ ih => exact isDense_of_isRefl ih
  | solo_p4_p14 _ ih => exact isConvergent_of_isSymm ih
  | solo_p6_p2 _ ih => exact isIrrefl_of_isAsymm ih
  | solo_p6_p5 _ ih => exact isAntisymm_of_isAsymm ih
  | solo_p8_p2 _ ih => exact isIrrefl_of_isAntiTrans ih
  | solo_p11_p1 _ ih => exact isRefl_of_isStronglyConnex ih
  | solo_p11_p12 _ ih => exact isConnex_of_isStronglyConnex ih
  | solo_p12_p15 _ ih => exact isWeaklyConnex_of_isConnex ih
  | solo_p13_p10 _ ih => exact isDense_of_isEuclidean ih
  | solo_p13_p14 _ ih => exact isConvergent_of_isEuclidean ih
  | solo_p13_p15 _ ih => exact isWeaklyConnex_of_isEuclidean ih
  | comp_p1_p4_p15_p13 _ _ _ ih1 ih4 ih15 =>
    exact isEuclidean_of_isRefl_of_isSymm_of_isWeaklyConnex ih1 ih4 ih15
  | comp_p1_p9_p11 _ _ ih1 ih9 =>
    exact isStronglyConnex_of_isRefl_of_isNegTrans ih1 ih9
  | comp_p1_p12_p11 _ _ ih1 ih12 =>
    exact isStronglyConnex_of_isRefl_of_isConnex ih1 ih12
  | comp_p1_p13_p4 _ _ ih1 ih13 =>
    exact isSymm_of_isRefl_of_isEuclidean ih1 ih13
  | comp_p1_p13_p7 _ _ ih1 ih13 =>
    exact isTrans_of_isRefl_of_isEuclidean ih1 ih13
  | comp_p1_p15_p14 _ _ ih1 ih15 =>
    exact isConvergent_of_isRefl_of_isWeaklyConnex ih1 ih15
  | comp_p2_p5_p6 _ _ ih2 ih5 =>
    exact isAsymm_of_isIrrefl_of_isAntisymm ih2 ih5
  | comp_p2_p7_p6 _ _ ih2 ih7 =>
    exact isAsymm_of_isIrrefl_of_isTrans ih2 ih7
  | comp_p3_p4_p7_p1 _ _ _ ih3 ih4 ih7 =>
    exact isRefl_of_isSerial_of_isSymm_of_isTrans ih3 ih4 ih7
  | comp_p3_p4_p9_p15_p12 _ _ _ _ ih3 ih4 ih9 ih15 =>
    exact isConnex_of_isSerial_of_isSymm_of_isNegTrans_of_isWeaklyConnex ih3 ih4 ih9 ih15
  | comp_p3_p7_p9_p14 _ _ _ ih3 ih7 ih9 =>
    exact isConvergent_of_isSerial_of_isTrans_of_isNegTrans ih3 ih7 ih9
  | comp_p3_p7_p15_p14 _ _ _ ih3 ih7 ih15 =>
    exact isConvergent_of_isSerial_of_isTrans_of_isWeaklyConnex ih3 ih7 ih15
  | comp_p3_p8_p9_p4 _ _ _ ih3 ih8 ih9 =>
    exact isSymm_of_isSerial_of_isAntiTrans_of_isNegTrans ih3 ih8 ih9
  | comp_p3_p8_p15_p14 _ _ _ ih3 ih8 ih15 =>
    exact isConvergent_of_isSerial_of_isAntiTrans_of_isWeaklyConnex ih3 ih8 ih15
  | comp_p4_p5_p7 _ _ ih4 ih5 =>
    exact isTrans_of_isSymm_of_isAntisymm ih4 ih5
  | comp_p4_p7_p13 _ _ ih4 ih7 =>
    exact @SetRel.isEuclidean_of_isSymm_of_isTrans D R ih4 ih7
  | comp_p4_p12_p9 _ _ ih4 ih12 =>
    exact isNegTrans_of_isSymm_of_isConnex ih4 ih12
  | comp_p4_p13_p7 _ _ ih4 ih13 =>
    exact isTrans_of_isSymm_of_isEuclidean ih4 ih13
  | comp_p5_p9_p7 _ _ ih5 ih9 =>
    exact isTrans_of_isAntisymm_of_isNegTrans ih5 ih9
  | comp_p5_p13_p7 _ _ ih5 ih13 =>
    exact isTrans_of_isAntisymm_of_isEuclidean ih5 ih13
  | comp_p6_p9_p7 _ _ ih6 ih9 =>
    exact isTrans_of_isAsymm_of_isNegTrans ih6 ih9
  | comp_p7_p12_p9 _ _ ih7 ih12 =>
    exact isNegTrans_of_isTrans_of_isConnex ih7 ih12
  | comp_p8_p9_p14_p4 _ _ _ ih8 ih9 ih14 =>
    exact isSymm_of_isAntiTrans_of_isNegTrans_of_isConvergent ih8 ih9 ih14
  | comp_p9_p13_p7 _ _ ih9 ih13 =>
    exact isTrans_of_isNegTrans_of_isEuclidean ih9 ih13
  | comp_p12_p13_p7 _ _ ih12 ih13 =>
    exact isTrans_of_isConnex_of_isEuclidean ih12 ih13
  | comp_p12_p13_p9 _ _ ih12 ih13 =>
    exact isNegTrans_of_isConnex_of_isEuclidean ih12 ih13
  | bot_p1_p2 _ _ ih1 ih2 =>
    exact not_isRefl_and_isIrrefl R ⟨ih1, ih2⟩
  | empty_p2_p13 _ _ ih2 ih13 =>
    exact eq_empty_of_isIrrefl_of_isEuclidean ih2 ih13
  | bot_p3_p7_p8 _ _ _ ih3 ih7 ih8 =>
    exact not_isSerial_and_isTrans_and_isAntiTrans R ⟨ih3, ih7, ih8⟩
  | empty_p4_p6 _ _ ih4 ih6 =>
    exact eq_empty_of_isSymm_of_isAsymm ih4 ih6
  | empty_p7_p8_p14 _ _ _ ih7 ih8 ih14 =>
    exact eq_empty_of_isTrans_of_isAntiTrans_of_isConvergent ih7 ih8 ih14
  | empty_p8_p10 _ _ ih8 ih10 =>
    exact eq_empty_of_isAntiTrans_of_isDense ih8 ih10
  | empty_prop hp _ ihE =>
    change _ = ∅ at ihE
    subst ihE
    exact RelProperty.holds_empty_of_isEmptyProp hp

/-- The *Horn closure* `HornClosure Γ` of `Γ : Set RelProperty` is the set of all catalogued
properties derivable from `Γ` under the Table 1 Horn basis. -/
def HornClosure (Γ : Set RelProperty) : Set RelProperty :=
  {p : RelProperty | HornProvable Γ (.prop p)}

/-- Definitional expansion of `HornClosure`. -/
lemma hornClosure_def (Γ : Set RelProperty) :
    HornClosure Γ = {p : RelProperty | HornProvable Γ (.prop p)} := rfl

/-- Membership in `HornClosure Γ`. -/
@[simp, grind =]
theorem mem_hornClosure_iff {Γ : Set RelProperty} {p : RelProperty} :
    p ∈ HornClosure Γ ↔ HornProvable Γ (.prop p) := Iff.rfl

/-- `Γ` is *Horn-inconsistent* (`HornInconsistent Γ`) when the Table 1 Horn closure reaches
$\bot$. -/
def HornInconsistent (Γ : Set RelProperty) : Prop :=
  HornProvable Γ .bot

/-- Definitional expansion of `HornInconsistent`. -/
lemma hornInconsistent_def (Γ : Set RelProperty) :
    HornInconsistent Γ = HornProvable Γ .bot := rfl

/-- Unfolding characterization of `HornInconsistent`. -/
@[simp, grind =]
theorem hornInconsistent_iff {Γ : Set RelProperty} :
    HornInconsistent Γ ↔ HornProvable Γ .bot := Iff.rfl

/-- Soundness of inconsistency: if `HornInconsistent Γ`, then `Γ` has no model on any non-empty
domain (`¬ RelProperty.IsConsistent.{u} Γ`). -/
theorem not_isConsistent_of_hornInconsistent {Γ : Set RelProperty} (hbot : HornInconsistent Γ) :
    ¬ RelProperty.IsConsistent.{u} Γ :=
  fun ⟨_, _, R, hR⟩ ↦ hbot.sound R hR

/-- Soundness of Horn closure: every property in `HornClosure Γ` is semantically entailed by `Γ`
on all non-empty domains (`RelProperty.Entails.{u} Γ p`). -/
theorem entails_of_mem_hornClosure {Γ : Set RelProperty} {p : RelProperty}
    (hp : p ∈ HornClosure Γ) : RelProperty.Entails.{u} Γ p :=
  fun _ _ R hR ↦ hp.sound R hR

/-! ### Computable bitmask closure coupled definitionally to `HornProvable` -/

private lemma testBit_shiftLeft_one_eq (i j : Nat) :
    (1 <<< i).testBit j = (i == j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hij : i ≤ j
  · have hsub : (1 : Nat).testBit (j - i) = (j - i == 0) := by
      rcases Nat.eq_zero_or_pos (j - i) with h0 | hpos
      · simp [h0]
      · have hlt : 1 < 2 ^ (j - i) := Nat.one_lt_two_pow (Nat.ne_of_gt hpos)
        simp [Nat.testBit_lt_two_pow hlt, Nat.ne_of_gt hpos]
    simp only [hij, decide_true, Bool.true_and, hsub]
    by_cases heq : i = j
    · subst heq; simp
    · have hne : j - i ≠ 0 := by omega
      simp [heq, hne]
  · have hne : i ≠ j := fun h ↦ hij (le_of_eq h)
    simp [hij, hne]

private lemma shiftLeft_one_lt_two_pow {i n : Nat} (hin : i < n) : (1 <<< i) < 2 ^ n := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.pow_lt_pow_right (by decide) hin

/-- Every index `k < 15` is `p.bitIdx` for some `p : RelProperty`. -/
theorem exists_relProperty_bitIdx {k : Nat} (hk : k < 15) :
    ∃ p : RelProperty, p.bitIdx = k := by
  rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact ⟨.p1, rfl⟩
  · exact ⟨.p2, rfl⟩
  · exact ⟨.p3, rfl⟩
  · exact ⟨.p4, rfl⟩
  · exact ⟨.p5, rfl⟩
  · exact ⟨.p6, rfl⟩
  · exact ⟨.p7, rfl⟩
  · exact ⟨.p8, rfl⟩
  · exact ⟨.p9, rfl⟩
  · exact ⟨.p10, rfl⟩
  · exact ⟨.p11, rfl⟩
  · exact ⟨.p12, rfl⟩
  · exact ⟨.p13, rfl⟩
  · exact ⟨.p14, rfl⟩
  · exact ⟨.p15, rfl⟩

/-- Encode any property set `Γ : Set RelProperty` as a 15-bit natural number mask. -/
noncomputable def theoryMask (Γ : Set RelProperty) : Nat :=
  allRelProperties.foldl
    (fun acc p ↦ @ite Nat (p ∈ Γ) (Classical.propDecidable _) (acc ||| (1 <<< p.bitIdx)) acc) 0

private lemma beq_false_iff_ne {a b : Nat} : (a == b) = false ↔ a ≠ b := by
  cases h : a == b
  · exact iff_of_true rfl (fun hab ↦ by subst hab; simp at h)
  · have hab : a = b := beq_iff_eq.mp h
    exact iff_of_false (by decide) (fun hne ↦ hne hab)

private lemma foldl_or_spec (L : List RelProperty) (P : RelProperty → Prop) [DecidablePred P]
    (init : Nat) (hinit : init < 2 ^ 15) :
    (L.foldl (fun acc p ↦ if P p then acc ||| (1 <<< p.bitIdx) else acc) init) < 2 ^ 15 ∧
      ∀ k, (L.foldl (fun acc p ↦ if P p then acc ||| (1 <<< p.bitIdx) else acc) init).testBit k =
        (init.testBit k || decide (∃ p ∈ L, P p ∧ p.bitIdx = k)) := by
  induction L generalizing init with
  | nil => exact ⟨hinit, fun k ↦ by simp⟩
  | cons p ps ih =>
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    split_ifs with hPp
    · have hstep_lt : (init ||| (1 <<< p.bitIdx)) < 2 ^ 15 :=
        Nat.or_lt_two_pow hinit (shiftLeft_one_lt_two_pow p.bitIdx_lt)
      obtain ⟨hlt, hbit⟩ := ih (init ||| (1 <<< p.bitIdx)) hstep_lt
      refine ⟨hlt, fun k ↦ ?_⟩
      rw [hbit k, Nat.testBit_or, testBit_shiftLeft_one_eq]
      by_cases hpk : p.bitIdx = k
      · subst hpk; simp [hPp]
      · simp [hpk, beq_false_iff_ne.mpr hpk]
    · obtain ⟨hlt, hbit⟩ := ih init hinit
      refine ⟨hlt, fun k ↦ ?_⟩
      rw [hbit k]
      simp [hPp]

/-- A property `p` belongs to `Γ` if and only if bit `p.bitIdx` of `theoryMask Γ` is set. -/
@[simp]
theorem testBit_theoryMask_iff {Γ : Set RelProperty} {p : RelProperty} :
    (theoryMask Γ).testBit p.bitIdx = true ↔ p ∈ Γ := by
  classical
  have h := (@foldl_or_spec allRelProperties (· ∈ Γ)
    (fun q ↦ Classical.propDecidable (q ∈ Γ)) 0 (by decide)).2 p.bitIdx
  change (theoryMask Γ).testBit p.bitIdx = _ at h
  rw [h]
  simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq,
    RelProperty.bitIdx_injective.eq_iff]
  exact ⟨fun ⟨q, _, hq, hqp⟩ ↦ hqp ▸ hq, fun hp ↦ ⟨p, mem_allRelProperties p, hp, rfl⟩⟩

/-- Every property set `Γ` has `theoryMask Γ < 32768`. -/
theorem theoryMask_lt (Γ : Set RelProperty) : theoryMask Γ < 32768 :=
  (@foldl_or_spec allRelProperties (· ∈ Γ)
    (fun q ↦ Classical.propDecidable (q ∈ Γ)) 0 (by decide)).1

/-- Eleven-bit mask for the empty-relation properties (`IsEmptyProp`). -/
def emptyPropsMask : Nat :=
  (1 <<< 1) ||| (1 <<< 3) ||| (1 <<< 4) ||| (1 <<< 5) ||| (1 <<< 6) ||| (1 <<< 7) |||
    (1 <<< 8) ||| (1 <<< 9) ||| (1 <<< 12) ||| (1 <<< 13) ||| (1 <<< 14)

/-- Single-bit natural number mask for property `p`. -/
abbrev pBit (p : RelProperty) : Nat := 1 <<< (HornAtom.prop p).bitIdx

/-- Single-bit natural number mask for `HornAtom.emptyRel` ($\mathsf{E}$). -/
abbrev eBit : Nat := 1 <<< HornAtom.emptyRel.bitIdx

/-- Single-bit natural number mask for `HornAtom.bot` ($\bot$). -/
abbrev bBit : Nat := 1 <<< HornAtom.bot.bitIdx

/-- Explicit `(premiseMask, conclusionMask)` table for all 38 rules of Table 1. -/
def hornRules : List (Nat × Nat) :=
  [ (pBit .p1, pBit .p3 ||| pBit .p10)
  , (pBit .p4, pBit .p14)
  , (pBit .p6, pBit .p2 ||| pBit .p5)
  , (pBit .p8, pBit .p2)
  , (pBit .p11, pBit .p1 ||| pBit .p12)
  , (pBit .p12, pBit .p15)
  , (pBit .p13, pBit .p10 ||| pBit .p14 ||| pBit .p15)
  , (pBit .p1 ||| pBit .p4 ||| pBit .p15, pBit .p13)
  , (pBit .p1 ||| pBit .p9, pBit .p11)
  , (pBit .p1 ||| pBit .p12, pBit .p11)
  , (pBit .p1 ||| pBit .p13, pBit .p4 ||| pBit .p7)
  , (pBit .p1 ||| pBit .p15, pBit .p14)
  , (pBit .p2 ||| pBit .p5, pBit .p6)
  , (pBit .p2 ||| pBit .p7, pBit .p6)
  , (pBit .p3 ||| pBit .p4 ||| pBit .p7, pBit .p1)
  , (pBit .p3 ||| pBit .p4 ||| pBit .p9 ||| pBit .p15, pBit .p12)
  , (pBit .p3 ||| pBit .p7 ||| pBit .p9, pBit .p14)
  , (pBit .p3 ||| pBit .p7 ||| pBit .p15, pBit .p14)
  , (pBit .p3 ||| pBit .p8 ||| pBit .p9, pBit .p4)
  , (pBit .p3 ||| pBit .p8 ||| pBit .p15, pBit .p14)
  , (pBit .p4 ||| pBit .p5, pBit .p7)
  , (pBit .p4 ||| pBit .p7, pBit .p13)
  , (pBit .p4 ||| pBit .p12, pBit .p9)
  , (pBit .p4 ||| pBit .p13, pBit .p7)
  , (pBit .p5 ||| pBit .p9, pBit .p7)
  , (pBit .p5 ||| pBit .p13, pBit .p7)
  , (pBit .p6 ||| pBit .p9, pBit .p7)
  , (pBit .p7 ||| pBit .p12, pBit .p9)
  , (pBit .p8 ||| pBit .p9 ||| pBit .p14, pBit .p4)
  , (pBit .p9 ||| pBit .p13, pBit .p7)
  , (pBit .p12 ||| pBit .p13, pBit .p7 ||| pBit .p9)
  , (pBit .p1 ||| pBit .p2, bBit)
  , (pBit .p2 ||| pBit .p13, eBit)
  , (pBit .p3 ||| pBit .p7 ||| pBit .p8, bBit)
  , (pBit .p4 ||| pBit .p6, eBit)
  , (pBit .p7 ||| pBit .p8 ||| pBit .p14, eBit)
  , (pBit .p8 ||| pBit .p10, eBit)
  , (eBit, emptyPropsMask)
  ]

/-- Single Horn rule application on a bitmask `s`. -/
def fireRule (prem conseq s : Nat) : Nat :=
  if (s &&& prem) == prem then s ||| conseq else s

/-- Definitional expansion of `fireRule`. -/
lemma fireRule_def (prem conseq s : Nat) :
    fireRule prem conseq s = (if (s &&& prem) == prem then s ||| conseq else s) := rfl

/-- Single full pass over all 38 rules in `hornRules`. -/
def hornStepMask (s : Nat) : Nat :=
  hornRules.foldl (fun acc r ↦ fireRule r.1 r.2 acc) s

/-- Definitional expansion of `hornStepMask`. -/
lemma hornStepMask_def (s : Nat) :
    hornStepMask s = hornRules.foldl (fun acc r ↦ fireRule r.1 r.2 acc) s := rfl

/-- Bounded fixed-point iteration of `hornStepMask`. -/
def hornClosureLoop : Nat → Nat → Nat
  | 0, s => s
  | fuel + 1, s =>
    let s' := hornStepMask s
    if s' == s then s else hornClosureLoop fuel s'

/-- Zero-fuel base equation for `hornClosureLoop`. -/
lemma hornClosureLoop_zero (s : Nat) : hornClosureLoop 0 s = s := rfl

/-- One-step equation for `hornClosureLoop`. -/
lemma hornClosureLoop_succ (fuel s : Nat) :
    hornClosureLoop (fuel + 1) s =
      (let s' := hornStepMask s; if s' == s then s else hornClosureLoop fuel s') := rfl

/-- Computable 17-bit deductive closure of an initial mask `m`. -/
def hornClosureMask (m : Nat) : Nat :=
  hornClosureLoop 17 m

/-- Definitional expansion of `hornClosureMask`. -/
lemma hornClosureMask_def (m : Nat) : hornClosureMask m = hornClosureLoop 17 m := rfl

/-- Depth-`d` binary tree check verifying `f m = true` for all `base ≤ m < base + 2^d`. -/
def checkPow2Masks : Nat → Nat → (Nat → Bool) → Bool
  | 0, base, f => f base
  | d + 1, base, f => checkPow2Masks d base f && checkPow2Masks d (base + (1 <<< d)) f

/-- Leaf equation for `checkPow2Masks`. -/
lemma checkPow2Masks_zero (base : Nat) (f : Nat → Bool) :
    checkPow2Masks 0 base f = f base := rfl

/-- Branching equation for `checkPow2Masks`. -/
lemma checkPow2Masks_succ (d base : Nat) (f : Nat → Bool) :
    checkPow2Masks (d + 1) base f =
      (checkPow2Masks d base f && checkPow2Masks d (base + (1 <<< d)) f) := rfl

/-- Soundness of `checkPow2Masks`: if `checkPow2Masks d base f = true`, then `f m = true` for
every `base ≤ m < base + 2^d`. -/
theorem checkPow2Masks_spec (d base : Nat) (f : Nat → Bool)
    (h : checkPow2Masks d base f = true) :
    ∀ m, base ≤ m → m < base + (1 <<< d) → f m = true := by
  induction d generalizing base with
  | zero =>
    intro m h1 h2
    have hm : m = base := by omega
    exact hm ▸ h
  | succ d ih =>
    unfold checkPow2Masks at h
    rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
    intro m h1 h2
    have hpow : (1 <<< (d + 1)) = (1 <<< d) + (1 <<< d) := by
      simp [Nat.shiftLeft_eq, pow_succ, mul_two]
    by_cases hlt : m < base + (1 <<< d)
    · exact ih base hl m h1 hlt
    · exact ih (base + (1 <<< d)) hr m (Nat.not_lt.mp hlt) (by omega)

private lemma testBit_fireRule (prem conseq s k : Nat) :
    (fireRule prem conseq s).testBit k =
      (s.testBit k || ((s &&& prem == prem) && conseq.testBit k)) := by
  unfold fireRule
  split_ifs with h
  · simp [h, Nat.testBit_or]
  · simp [h]

private lemma testBit_eq_of_and_eq {s prem : Nat} (h : (s &&& prem == prem) = true) (k : Nat)
    (hk : prem.testBit k = true) : s.testBit k = true := by
  have heq : s &&& prem = prem := beq_iff_eq.mp h
  have := congrArg (fun x ↦ x.testBit k) heq
  rw [Nat.testBit_and, hk, Bool.and_true] at this
  exact this

private def ValidHornRule (r : Nat × Nat) : Prop :=
  ∀ Γ : Set RelProperty,
    (∀ a : HornAtom, r.1.testBit a.bitIdx = true → HornProvable Γ a) →
    ∀ b : HornAtom, r.2.testBit b.bitIdx = true → HornProvable Γ b

private lemma prem_provable {Γ : Set RelProperty} {prem : Nat}
    (h : ∀ a : HornAtom, prem.testBit a.bitIdx = true → HornProvable Γ a)
    (a : HornAtom) (ha : prem.testBit a.bitIdx = true := by decide) :
    HornProvable Γ a :=
  h a ha

private lemma eq_of_bit_eq {a b : HornAtom}
    (hb : (1 <<< a.bitIdx).testBit b.bitIdx = true) : b = a := by
  apply HornAtom.bitIdx_injective
  rw [testBit_shiftLeft_one_eq] at hb
  exact (beq_iff_eq.mp hb).symm

private lemma eq_or_of_two_bits_eq {a₁ a₂ b : HornAtom}
    (hb : ((1 <<< a₁.bitIdx) ||| (1 <<< a₂.bitIdx)).testBit b.bitIdx = true) :
    b = a₁ ∨ b = a₂ := by
  rw [Nat.testBit_or] at hb
  rcases Bool.or_eq_true_iff.mp hb with h1 | h2
  · exact Or.inl (eq_of_bit_eq h1)
  · exact Or.inr (eq_of_bit_eq h2)

private lemma eq_or3_of_three_bits_eq {a₁ a₂ a₃ b : HornAtom}
    (hb : ((1 <<< a₁.bitIdx) ||| (1 <<< a₂.bitIdx) ||| (1 <<< a₃.bitIdx)).testBit b.bitIdx =
      true) : b = a₁ ∨ b = a₂ ∨ b = a₃ := by
  rw [Nat.testBit_or, Nat.testBit_or] at hb
  rcases Bool.or_eq_true_iff.mp hb with h12 | h3
  · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
    · exact Or.inl (eq_of_bit_eq h1)
    · exact Or.inr (Or.inl (eq_of_bit_eq h2))
  · exact Or.inr (Or.inr (eq_of_bit_eq h3))

private lemma validHornRule_hornRules : ∀ r ∈ hornRules, ValidHornRule r := by
  rw [hornRules, List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ ?_, ?_⟩
  · rcases eq_or_of_two_bits_eq hb with rfl | rfl
    · exact .solo_p1_p3 (prem_provable h (.prop .p1))
    · exact .solo_p1_p10 (prem_provable h (.prop .p1))
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .solo_p4_p14 (prem_provable h (.prop .p4)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ ?_, ?_⟩
  · rcases eq_or_of_two_bits_eq hb with rfl | rfl
    · exact .solo_p6_p2 (prem_provable h (.prop .p6))
    · exact .solo_p6_p5 (prem_provable h (.prop .p6))
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .solo_p8_p2 (prem_provable h (.prop .p8)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ ?_, ?_⟩
  · rcases eq_or_of_two_bits_eq hb with rfl | rfl
    · exact .solo_p11_p1 (prem_provable h (.prop .p11))
    · exact .solo_p11_p12 (prem_provable h (.prop .p11))
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .solo_p12_p15 (prem_provable h (.prop .p12)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ ?_, ?_⟩
  · rcases eq_or3_of_three_bits_eq hb with rfl | rfl | rfl
    · exact .solo_p13_p10 (prem_provable h (.prop .p13))
    · exact .solo_p13_p14 (prem_provable h (.prop .p13))
    · exact .solo_p13_p15 (prem_provable h (.prop .p13))
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p1_p4_p15_p13
    (prem_provable h (.prop .p1)) (prem_provable h (.prop .p4))
    (prem_provable h (.prop .p15)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p1_p9_p11
    (prem_provable h (.prop .p1)) (prem_provable h (.prop .p9)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p1_p12_p11
    (prem_provable h (.prop .p1)) (prem_provable h (.prop .p12)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ ?_, ?_⟩
  · rcases eq_or_of_two_bits_eq hb with rfl | rfl
    · exact .comp_p1_p13_p4 (prem_provable h (.prop .p1)) (prem_provable h (.prop .p13))
    · exact .comp_p1_p13_p7 (prem_provable h (.prop .p1)) (prem_provable h (.prop .p13))
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p1_p15_p14
    (prem_provable h (.prop .p1)) (prem_provable h (.prop .p15)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p2_p5_p6
    (prem_provable h (.prop .p2)) (prem_provable h (.prop .p5)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p2_p7_p6
    (prem_provable h (.prop .p2)) (prem_provable h (.prop .p7)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p3_p4_p7_p1
    (prem_provable h (.prop .p3)) (prem_provable h (.prop .p4))
    (prem_provable h (.prop .p7)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p3_p4_p9_p15_p12
    (prem_provable h (.prop .p3)) (prem_provable h (.prop .p4))
    (prem_provable h (.prop .p9)) (prem_provable h (.prop .p15)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p3_p7_p9_p14
    (prem_provable h (.prop .p3)) (prem_provable h (.prop .p7))
    (prem_provable h (.prop .p9)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p3_p7_p15_p14
    (prem_provable h (.prop .p3)) (prem_provable h (.prop .p7))
    (prem_provable h (.prop .p15)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p3_p8_p9_p4
    (prem_provable h (.prop .p3)) (prem_provable h (.prop .p8))
    (prem_provable h (.prop .p9)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p3_p8_p15_p14
    (prem_provable h (.prop .p3)) (prem_provable h (.prop .p8))
    (prem_provable h (.prop .p15)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p4_p5_p7
    (prem_provable h (.prop .p4)) (prem_provable h (.prop .p5)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p4_p7_p13
    (prem_provable h (.prop .p4)) (prem_provable h (.prop .p7)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p4_p12_p9
    (prem_provable h (.prop .p4)) (prem_provable h (.prop .p12)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p4_p13_p7
    (prem_provable h (.prop .p4)) (prem_provable h (.prop .p13)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p5_p9_p7
    (prem_provable h (.prop .p5)) (prem_provable h (.prop .p9)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p5_p13_p7
    (prem_provable h (.prop .p5)) (prem_provable h (.prop .p13)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p6_p9_p7
    (prem_provable h (.prop .p6)) (prem_provable h (.prop .p9)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p7_p12_p9
    (prem_provable h (.prop .p7)) (prem_provable h (.prop .p12)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p8_p9_p14_p4
    (prem_provable h (.prop .p8)) (prem_provable h (.prop .p9))
    (prem_provable h (.prop .p14)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .comp_p9_p13_p7
    (prem_provable h (.prop .p9)) (prem_provable h (.prop .p13)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ ?_, ?_⟩
  · rcases eq_or_of_two_bits_eq hb with rfl | rfl
    · exact .comp_p12_p13_p7 (prem_provable h (.prop .p12)) (prem_provable h (.prop .p13))
    · exact .comp_p12_p13_p9 (prem_provable h (.prop .p12)) (prem_provable h (.prop .p13))
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .bot_p1_p2
    (prem_provable h (.prop .p1)) (prem_provable h (.prop .p2)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .empty_p2_p13
    (prem_provable h (.prop .p2)) (prem_provable h (.prop .p13)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .bot_p3_p7_p8
    (prem_provable h (.prop .p3)) (prem_provable h (.prop .p7))
    (prem_provable h (.prop .p8)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .empty_p4_p6
    (prem_provable h (.prop .p4)) (prem_provable h (.prop .p6)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .empty_p7_p8_p14
    (prem_provable h (.prop .p7)) (prem_provable h (.prop .p8))
    (prem_provable h (.prop .p14)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ eq_of_bit_eq hb ▸ .empty_p8_p10
    (prem_provable h (.prop .p8)) (prem_provable h (.prop .p10)), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨fun Γ h b hb ↦ ?_, List.forall_mem_nil _⟩
  have hE : HornProvable Γ .emptyRel := prem_provable h .emptyRel
  cases b with
  | prop p =>
    have hp : p.IsEmptyProp = true := by
      cases p <;> revert hb <;> decide
    exact .empty_prop hp hE
  | emptyRel => exact absurd hb (by decide)
  | bot => exact absurd hb (by decide)

private lemma valid_foldl_fireRule (rules : List (Nat × Nat))
    (hrules : ∀ r ∈ rules, ValidHornRule r) {Γ : Set RelProperty} {s : Nat}
    (hs : ∀ a : HornAtom, s.testBit a.bitIdx = true → HornProvable Γ a) :
    ∀ a : HornAtom, (rules.foldl (fun acc r ↦ fireRule r.1 r.2 acc) s).testBit a.bitIdx = true →
      HornProvable Γ a := by
  induction rules generalizing s with
  | nil => exact hs
  | cons r rs ih =>
    simp only [List.foldl_cons]
    refine ih (fun r' hr' ↦ hrules r' (List.mem_cons_of_mem r hr')) ?_
    intro a ha
    rw [testBit_fireRule] at ha
    rcases Bool.or_eq_true_iff.mp ha with hs_a | hand
    · exact hs a hs_a
    · rcases Bool.and_eq_true_iff.mp hand with ⟨hprem, hconseq⟩
      exact hrules r (List.mem_cons_self ..) Γ
        (fun x hx ↦ hs x (testBit_eq_of_and_eq hprem x.bitIdx hx)) a hconseq

/-- Bit monotonicity of rule list folding: every set bit remains set. -/
theorem foldl_fireRule_mono (rules : List (Nat × Nat)) (s k : Nat)
    (hs : s.testBit k = true) :
    (rules.foldl (fun acc r ↦ fireRule r.1 r.2 acc) s).testBit k = true := by
  induction rules generalizing s with
  | nil => exact hs
  | cons r rs ih =>
    simp only [List.foldl_cons]
    exact ih (fireRule r.1 r.2 s) (by simp [testBit_fireRule, hs])

private lemma foldl_fireRule_fixed (rules : List (Nat × Nat)) (s : Nat)
    (hfix : rules.foldl (fun acc r ↦ fireRule r.1 r.2 acc) s = s) :
    ∀ r ∈ rules, fireRule r.1 r.2 s = s := by
  induction rules with
  | nil => intro r hr; cases hr
  | cons r₀ rs ih =>
    simp only [List.foldl_cons] at hfix
    have hr₀ : fireRule r₀.1 r₀.2 s = s := by
      apply Nat.eq_of_testBit_eq
      intro k
      apply Bool.eq_iff_iff.mpr
      refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
      · have h1 := foldl_fireRule_mono rs (fireRule r₀.1 r₀.2 s) k hk
        rwa [hfix] at h1
      · simp [testBit_fireRule, hk]
    rw [hr₀] at hfix
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hr₀
    · exact ih hfix r hr

/-- Bit monotonicity of `hornClosureLoop`: every set bit remains set across iterations. -/
theorem hornClosureLoop_mono (fuel s k : Nat) (hs : s.testBit k = true) :
    (hornClosureLoop fuel s).testBit k = true := by
  induction fuel generalizing s with
  | zero => exact hs
  | succ fuel ih =>
    unfold hornClosureLoop
    dsimp only
    split_ifs with heq
    · exact hs
    · exact ih (hornStepMask s) (foldl_fireRule_mono hornRules s k hs)

private lemma countP_lt_of_imp_of_exists {α : Type} (L : List α) (p q : α → Bool)
    (himp : ∀ x, q x = true → p x = true)
    (hex : ∃ x ∈ L, p x = true ∧ q x = false) :
    L.countP q < L.countP p := by
  induction L with
  | nil => rcases hex with ⟨_, hmem, _⟩; cases hmem
  | cons a as ih =>
    rcases hex with ⟨x, hmem, hpx, hqx⟩
    simp only [List.countP_cons]
    cases hqa : q a
    · have hle : as.countP q ≤ as.countP p := List.countP_mono_left fun z _ ↦ himp z
      cases hpa : p a
      · have hxmem : x ∈ as := by
          rcases List.mem_cons.mp hmem with rfl | h
          · simp [hpx] at hpa
          · exact h
        exact ih ⟨x, hxmem, hpx, hqx⟩
      · exact Nat.lt_succ_of_le hle
    · have hpa : p a = true := himp a hqa
      have hxmem : x ∈ as := by
        rcases List.mem_cons.mp hmem with rfl | h
        · simp [hqx] at hqa
        · exact h
      have hlt := ih ⟨x, hxmem, hpx, hqx⟩
      rw [hpa]
      exact Nat.succ_lt_succ hlt

private lemma hornRules_conseq_lt : ∀ r ∈ hornRules, r.2 < 2 ^ 17 := by
  have hdec : hornRules.all (fun r ↦ decide (r.2 < 2 ^ 17)) = true := by decide
  rw [List.all_eq_true] at hdec
  exact fun r hr ↦ of_decide_eq_true (hdec r hr)

private lemma foldl_fireRule_lt (rules : List (Nat × Nat))
    (hrules : ∀ r ∈ rules, r.2 < 2 ^ 17) (s : Nat) (hs : s < 2 ^ 17) :
    rules.foldl (fun acc r ↦ fireRule r.1 r.2 acc) s < 2 ^ 17 := by
  induction rules generalizing s with
  | nil => exact hs
  | cons r rs ih =>
    simp only [List.foldl_cons]
    refine ih (fun r' hr' ↦ hrules r' (List.mem_cons_of_mem r hr')) (fireRule r.1 r.2 s) ?_
    unfold fireRule
    split_ifs
    · exact Nat.or_lt_two_pow hs (hrules r (List.mem_cons_self ..))
    · exact hs

private def unsetBits (s : Nat) : Nat :=
  (List.range 17).countP (fun k ↦ !s.testBit k)

private lemma unsetBits_le (s : Nat) : unsetBits s ≤ 17 :=
  List.countP_le_length.trans_eq List.length_range

private lemma unsetBits_hornStepMask_lt {s : Nat} (hs : s < 2 ^ 17) (hne : hornStepMask s ≠ s) :
    unsetBits (hornStepMask s) < unsetBits s := by
  have hlt : hornStepMask s < 2 ^ 17 := foldl_fireRule_lt hornRules hornRules_conseq_lt s hs
  have hne_bit : ∃ k, (hornStepMask s).testBit k ≠ s.testBit k := by
    by_contra hall
    push Not at hall
    exact hne (Nat.eq_of_testBit_eq hall)
  obtain ⟨k, hk⟩ := hne_bit
  have hk17 : k < 17 := by
    by_contra hge
    have hpow : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hge)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hs hpow)] at hk
    exact hk rfl
  have hsk0 : s.testBit k = false := by
    by_contra hsk1
    have h1 : s.testBit k = true := Bool.eq_true_of_not_eq_false hsk1
    exact hk ((foldl_fireRule_mono hornRules s k h1).trans h1.symm)
  have hstep1 : (hornStepMask s).testBit k = true := by
    rw [hsk0] at hk
    exact Bool.eq_true_of_not_eq_false hk
  refine countP_lt_of_imp_of_exists (List.range 17) (fun j ↦ !s.testBit j)
    (fun j ↦ !(hornStepMask s).testBit j) (fun j hj ↦ ?_) ⟨k, List.mem_range.mpr hk17, ?_, ?_⟩
  · by_cases hsj : s.testBit j = true
    · have hm : (hornStepMask s).testBit j = true := foldl_fireRule_mono hornRules s j hsj
      simp [hm] at hj
    · simp [Bool.eq_false_of_not_eq_true hsj]
  · simp [hsk0]
  · simp [hstep1]

private lemma hornStepMask_hornClosureLoop_eq (fuel s : Nat) (hs : s < 2 ^ 17)
    (hfuel : unsetBits s ≤ fuel) :
    hornStepMask (hornClosureLoop fuel s) = hornClosureLoop fuel s := by
  induction fuel generalizing s with
  | zero =>
    by_contra hne
    have hlt := unsetBits_hornStepMask_lt hs hne
    omega
  | succ fuel ih =>
    unfold hornClosureLoop
    dsimp only
    split_ifs with heq
    · exact beq_iff_eq.mp heq
    · have hne : hornStepMask s ≠ s := fun h ↦ heq (beq_iff_eq.mpr h)
      have hlt1 : hornStepMask s < 2 ^ 17 := foldl_fireRule_lt hornRules hornRules_conseq_lt s hs
      have hlt2 : unsetBits (hornStepMask s) < unsetBits s := unsetBits_hornStepMask_lt hs hne
      exact ih (hornStepMask s) hlt1 (by omega)

private theorem hornStepMask_hornClosureMask_eq_of_lt {m : Nat} (hm : m < 32768) :
    hornStepMask (hornClosureMask m) = hornClosureMask m :=
  hornStepMask_hornClosureLoop_eq 17 m (by omega) (unsetBits_le m)

private lemma hornRules_prem_lt : ∀ r ∈ hornRules, r.1 < 2 ^ 17 := by
  have hdec : hornRules.all (fun r ↦ decide (r.1 < 2 ^ 17)) = true := by decide
  rw [List.all_eq_true] at hdec
  exact fun r hr ↦ of_decide_eq_true (hdec r hr)

private lemma rule_of_fixed {s prem conseq : Nat} (hmem : (prem, conseq) ∈ hornRules)
    (hfix : hornStepMask s = s) (hprem : ∀ a : HornAtom, prem.testBit a.bitIdx = true →
      s.testBit a.bitIdx = true) (b : HornAtom) (hb : conseq.testBit b.bitIdx = true) :
    s.testBit b.bitIdx = true := by
  have hfr := foldl_fireRule_fixed hornRules s hfix (prem, conseq) hmem
  have hand : (s &&& prem == prem) = true := by
    rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : prem.testBit k = true
    · obtain ⟨a, ha⟩ : ∃ a : HornAtom, a.bitIdx = k := by
        have hk17 : k < 17 := by
          by_contra hge
          have hfalse : prem.testBit k = false :=
            Nat.testBit_lt_two_pow
              (lt_of_lt_of_le (hornRules_prem_lt (prem, conseq) hmem)
                (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hge)))
          exact absurd hk (by simp [hfalse])
        rcases (by omega :
            k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
            k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨.prop .p1, rfl⟩
        · exact ⟨.prop .p2, rfl⟩
        · exact ⟨.prop .p3, rfl⟩
        · exact ⟨.prop .p4, rfl⟩
        · exact ⟨.prop .p5, rfl⟩
        · exact ⟨.prop .p6, rfl⟩
        · exact ⟨.prop .p7, rfl⟩
        · exact ⟨.prop .p8, rfl⟩
        · exact ⟨.prop .p9, rfl⟩
        · exact ⟨.prop .p10, rfl⟩
        · exact ⟨.prop .p11, rfl⟩
        · exact ⟨.prop .p12, rfl⟩
        · exact ⟨.prop .p13, rfl⟩
        · exact ⟨.prop .p14, rfl⟩
        · exact ⟨.prop .p15, rfl⟩
        · exact ⟨.emptyRel, rfl⟩
        · exact ⟨.bot, rfl⟩
      subst ha
      simp [hk, hprem a hk]
    · have hk0 : prem.testBit k = false := Bool.eq_false_iff.mpr hk
      simp [hk0]
  have htb := congrArg (fun x ↦ x.testBit b.bitIdx) hfr
  rw [testBit_fireRule, hand, hb, Bool.true_and, Bool.or_true] at htb
  exact htb.symm

/-- Lookup the conclusion bitmask associated with an antecedent bitmask `prem` in `hornRules`. -/
def conseqOfPrem (prem : Nat) : Nat :=
  match hornRules.find? (fun r ↦ r.1 == prem) with
  | some r => r.2
  | none   => 0

private lemma fire_rule_mem {s prem : Nat} (hfix : hornStepMask s = s)
    (hprem : ∀ a : HornAtom, prem.testBit a.bitIdx = true → s.testBit a.bitIdx = true)
    (b : HornAtom) (hmem : (prem, conseqOfPrem prem) ∈ hornRules := by decide)
    (hb : (conseqOfPrem prem).testBit b.bitIdx = true := by decide) :
    s.testBit b.bitIdx = true :=
  rule_of_fixed hmem hfix hprem b hb

private lemma check_prem1 {s : Nat} (a₁ : HornAtom) (h1 : s.testBit a₁.bitIdx = true) :
    ∀ a : HornAtom, (1 <<< a₁.bitIdx).testBit a.bitIdx = true → s.testBit a.bitIdx = true := by
  intro a ha
  rcases eq_of_bit_eq ha with rfl
  exact h1

private lemma check_prem2 {s : Nat} (a₁ a₂ : HornAtom)
    (h1 : s.testBit a₁.bitIdx = true) (h2 : s.testBit a₂.bitIdx = true) :
    ∀ a : HornAtom, ((1 <<< a₁.bitIdx) ||| (1 <<< a₂.bitIdx)).testBit a.bitIdx = true →
      s.testBit a.bitIdx = true := by
  intro a ha
  rcases eq_or_of_two_bits_eq ha with rfl | rfl <;> assumption

private lemma check_prem3 {s : Nat} (a₁ a₂ a₃ : HornAtom)
    (h1 : s.testBit a₁.bitIdx = true) (h2 : s.testBit a₂.bitIdx = true)
    (h3 : s.testBit a₃.bitIdx = true) :
    ∀ a : HornAtom,
      ((1 <<< a₁.bitIdx) ||| (1 <<< a₂.bitIdx) ||| (1 <<< a₃.bitIdx)).testBit a.bitIdx = true →
      s.testBit a.bitIdx = true := by
  intro a ha
  rcases eq_or3_of_three_bits_eq ha with rfl | rfl | rfl <;> assumption

private lemma check_prem4 {s : Nat} (a₁ a₂ a₃ a₄ : HornAtom)
    (h1 : s.testBit a₁.bitIdx = true) (h2 : s.testBit a₂.bitIdx = true)
    (h3 : s.testBit a₃.bitIdx = true) (h4 : s.testBit a₄.bitIdx = true) :
    ∀ a : HornAtom,
      ((1 <<< a₁.bitIdx) ||| (1 <<< a₂.bitIdx) ||| (1 <<< a₃.bitIdx) |||
        (1 <<< a₄.bitIdx)).testBit a.bitIdx = true →
      s.testBit a.bitIdx = true := by
  intro a ha
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or] at ha
  rcases Bool.or_eq_true_iff.mp ha with ha123 | ha4
  · rcases Bool.or_eq_true_iff.mp ha123 with ha12 | ha3
    · rcases Bool.or_eq_true_iff.mp ha12 with ha1 | ha2
      · rcases eq_of_bit_eq ha1 with rfl; exact h1
      · rcases eq_of_bit_eq ha2 with rfl; exact h2
    · rcases eq_of_bit_eq ha3 with rfl; exact h3
  · rcases eq_of_bit_eq ha4 with rfl; exact h4

/-- Exact equivalence between inductive Horn derivability `HornProvable Γ a` and the computable
17-bit closure `hornClosureMask (theoryMask Γ)`. -/
theorem hornProvable_iff_testBit_hornClosureMask (Γ : Set RelProperty) (a : HornAtom) :
    HornProvable Γ a ↔ (hornClosureMask (theoryMask Γ)).testBit a.bitIdx = true := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · have hfix : hornStepMask (hornClosureMask (theoryMask Γ)) = hornClosureMask (theoryMask Γ) :=
      hornStepMask_hornClosureMask_eq_of_lt (theoryMask_lt Γ)
    induction ha with
    | ax hp =>
      exact hornClosureLoop_mono 17 (theoryMask Γ) _ (testBit_theoryMask_iff.mpr hp)
    | solo_p1_p3 _ ih => exact fire_rule_mem hfix (check_prem1 (.prop .p1) ih) (.prop .p3)
    | solo_p1_p10 _ ih => exact fire_rule_mem hfix (check_prem1 (.prop .p1) ih) (.prop .p10)
    | solo_p4_p14 _ ih => exact fire_rule_mem hfix (check_prem1 (.prop .p4) ih) (.prop .p14)
    | solo_p6_p2 _ ih => exact fire_rule_mem hfix (check_prem1 (.prop .p6) ih) (.prop .p2)
    | solo_p6_p5 _ ih => exact fire_rule_mem hfix (check_prem1 (.prop .p6) ih) (.prop .p5)
    | solo_p8_p2 _ ih => exact fire_rule_mem hfix (check_prem1 (.prop .p8) ih) (.prop .p2)
    | solo_p11_p1 _ ih => exact fire_rule_mem hfix (check_prem1 (.prop .p11) ih) (.prop .p1)
    | solo_p11_p12 _ ih => exact fire_rule_mem hfix (check_prem1 (.prop .p11) ih) (.prop .p12)
    | solo_p12_p15 _ ih => exact fire_rule_mem hfix (check_prem1 (.prop .p12) ih) (.prop .p15)
    | solo_p13_p10 _ ih => exact fire_rule_mem hfix (check_prem1 (.prop .p13) ih) (.prop .p10)
    | solo_p13_p14 _ ih => exact fire_rule_mem hfix (check_prem1 (.prop .p13) ih) (.prop .p14)
    | solo_p13_p15 _ ih => exact fire_rule_mem hfix (check_prem1 (.prop .p13) ih) (.prop .p15)
    | comp_p1_p4_p15_p13 _ _ _ ih1 ih4 ih15 =>
      exact fire_rule_mem hfix (check_prem3 (.prop .p1) (.prop .p4) (.prop .p15) ih1 ih4 ih15)
        (.prop .p13)
    | comp_p1_p9_p11 _ _ ih1 ih9 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p1) (.prop .p9) ih1 ih9) (.prop .p11)
    | comp_p1_p12_p11 _ _ ih1 ih12 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p1) (.prop .p12) ih1 ih12) (.prop .p11)
    | comp_p1_p13_p4 _ _ ih1 ih13 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p1) (.prop .p13) ih1 ih13) (.prop .p4)
    | comp_p1_p13_p7 _ _ ih1 ih13 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p1) (.prop .p13) ih1 ih13) (.prop .p7)
    | comp_p1_p15_p14 _ _ ih1 ih15 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p1) (.prop .p15) ih1 ih15) (.prop .p14)
    | comp_p2_p5_p6 _ _ ih2 ih5 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p2) (.prop .p5) ih2 ih5) (.prop .p6)
    | comp_p2_p7_p6 _ _ ih2 ih7 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p2) (.prop .p7) ih2 ih7) (.prop .p6)
    | comp_p3_p4_p7_p1 _ _ _ ih3 ih4 ih7 =>
      exact fire_rule_mem hfix (check_prem3 (.prop .p3) (.prop .p4) (.prop .p7) ih3 ih4 ih7)
        (.prop .p1)
    | comp_p3_p4_p9_p15_p12 _ _ _ _ ih3 ih4 ih9 ih15 =>
      exact fire_rule_mem hfix
        (check_prem4 (.prop .p3) (.prop .p4) (.prop .p9) (.prop .p15) ih3 ih4 ih9 ih15)
        (.prop .p12)
    | comp_p3_p7_p9_p14 _ _ _ ih3 ih7 ih9 =>
      exact fire_rule_mem hfix (check_prem3 (.prop .p3) (.prop .p7) (.prop .p9) ih3 ih7 ih9)
        (.prop .p14)
    | comp_p3_p7_p15_p14 _ _ _ ih3 ih7 ih15 =>
      exact fire_rule_mem hfix (check_prem3 (.prop .p3) (.prop .p7) (.prop .p15) ih3 ih7 ih15)
        (.prop .p14)
    | comp_p3_p8_p9_p4 _ _ _ ih3 ih8 ih9 =>
      exact fire_rule_mem hfix (check_prem3 (.prop .p3) (.prop .p8) (.prop .p9) ih3 ih8 ih9)
        (.prop .p4)
    | comp_p3_p8_p15_p14 _ _ _ ih3 ih8 ih15 =>
      exact fire_rule_mem hfix (check_prem3 (.prop .p3) (.prop .p8) (.prop .p15) ih3 ih8 ih15)
        (.prop .p14)
    | comp_p4_p5_p7 _ _ ih4 ih5 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p4) (.prop .p5) ih4 ih5) (.prop .p7)
    | comp_p4_p7_p13 _ _ ih4 ih7 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p4) (.prop .p7) ih4 ih7) (.prop .p13)
    | comp_p4_p12_p9 _ _ ih4 ih12 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p4) (.prop .p12) ih4 ih12) (.prop .p9)
    | comp_p4_p13_p7 _ _ ih4 ih13 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p4) (.prop .p13) ih4 ih13) (.prop .p7)
    | comp_p5_p9_p7 _ _ ih5 ih9 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p5) (.prop .p9) ih5 ih9) (.prop .p7)
    | comp_p5_p13_p7 _ _ ih5 ih13 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p5) (.prop .p13) ih5 ih13) (.prop .p7)
    | comp_p6_p9_p7 _ _ ih6 ih9 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p6) (.prop .p9) ih6 ih9) (.prop .p7)
    | comp_p7_p12_p9 _ _ ih7 ih12 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p7) (.prop .p12) ih7 ih12) (.prop .p9)
    | comp_p8_p9_p14_p4 _ _ _ ih8 ih9 ih14 =>
      exact fire_rule_mem hfix (check_prem3 (.prop .p8) (.prop .p9) (.prop .p14) ih8 ih9 ih14)
        (.prop .p4)
    | comp_p9_p13_p7 _ _ ih9 ih13 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p9) (.prop .p13) ih9 ih13) (.prop .p7)
    | comp_p12_p13_p7 _ _ ih12 ih13 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p12) (.prop .p13) ih12 ih13) (.prop .p7)
    | comp_p12_p13_p9 _ _ ih12 ih13 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p12) (.prop .p13) ih12 ih13) (.prop .p9)
    | bot_p1_p2 _ _ ih1 ih2 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p1) (.prop .p2) ih1 ih2) .bot
    | empty_p2_p13 _ _ ih2 ih13 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p2) (.prop .p13) ih2 ih13) .emptyRel
    | bot_p3_p7_p8 _ _ _ ih3 ih7 ih8 =>
      exact fire_rule_mem hfix (check_prem3 (.prop .p3) (.prop .p7) (.prop .p8) ih3 ih7 ih8) .bot
    | empty_p4_p6 _ _ ih4 ih6 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p4) (.prop .p6) ih4 ih6) .emptyRel
    | empty_p7_p8_p14 _ _ _ ih7 ih8 ih14 =>
      exact fire_rule_mem hfix (check_prem3 (.prop .p7) (.prop .p8) (.prop .p14) ih7 ih8 ih14)
        .emptyRel
    | empty_p8_p10 _ _ ih8 ih10 =>
      exact fire_rule_mem hfix (check_prem2 (.prop .p8) (.prop .p10) ih8 ih10) .emptyRel
    | @empty_prop p hp _ ihE =>
      have hbit : (conseqOfPrem eBit).testBit (HornAtom.prop p).bitIdx = true := by
        cases p with
        | p1 | p3 | p11 | p12 => simp [RelProperty.IsEmptyProp] at hp
        | p2 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p13 | p14 | p15 => decide
      exact fire_rule_mem hfix (check_prem1 .emptyRel ihE) (.prop p) (by decide) hbit
  · suffices hinit :
        ∀ x : HornAtom, (theoryMask Γ).testBit x.bitIdx = true → HornProvable Γ x by
      have hloop : ∀ fuel s,
          (∀ x : HornAtom, s.testBit x.bitIdx = true → HornProvable Γ x) →
          ∀ x : HornAtom, (hornClosureLoop fuel s).testBit x.bitIdx = true →
            HornProvable Γ x := by
        intro fuel
        induction fuel with
        | zero => exact fun s hs ↦ hs
        | succ fuel ih =>
          intro s hs
          unfold hornClosureLoop
          dsimp only
          split_ifs
          · exact hs
          · exact ih (hornStepMask s) (valid_foldl_fireRule hornRules validHornRule_hornRules hs)
      exact hloop 17 (theoryMask Γ) hinit a ha
    have hlt15 : theoryMask Γ < 2 ^ 15 := lt_of_lt_of_le (theoryMask_lt Γ) (by decide)
    have hlt16 : theoryMask Γ < 2 ^ 16 := lt_of_lt_of_le (theoryMask_lt Γ) (by decide)
    intro x hx
    cases x with
    | prop p => exact .ax (testBit_theoryMask_iff.mp hx)
    | emptyRel => exact absurd hx (by simp [HornAtom.bitIdx, Nat.testBit_lt_two_pow hlt15])
    | bot => exact absurd hx (by simp [HornAtom.bitIdx, Nat.testBit_lt_two_pow hlt16])

/-- `p ∈ HornClosure Γ` holds iff bit `p.bitIdx` of `hornClosureMask (theoryMask Γ)` is `true`. -/
theorem mem_hornClosure_iff_testBit (Γ : Set RelProperty) (p : RelProperty) :
    p ∈ HornClosure Γ ↔ (hornClosureMask (theoryMask Γ)).testBit p.bitIdx = true :=
  hornProvable_iff_testBit_hornClosureMask Γ (.prop p)

/-- `HornInconsistent Γ` holds iff bit `16` of `hornClosureMask (theoryMask Γ)` is `true`. -/
theorem hornInconsistent_iff_testBit (Γ : Set RelProperty) :
    HornInconsistent Γ ↔ (hornClosureMask (theoryMask Γ)).testBit 16 = true :=
  hornProvable_iff_testBit_hornClosureMask Γ .bot

end Papers.arxiv_2609_13317
