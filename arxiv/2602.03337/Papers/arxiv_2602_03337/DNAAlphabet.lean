module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Antoine Limasset, Camille
   Marchet, Mikaël Salson, "Vigemers: on the number of $k$-mers sharing the same XOR-based
   minimizer", arXiv:2602.03337 (v1), https://arxiv.org/abs/2602.03337. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03337.Complexity

import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic

/-!
# DNA Alphabet, $b$-Bit Boolean Alphabets, Key Order Examples, and Joint Non-Vacuity

This module instantiates the general XOR-minimizer framework of Florian Ingels, Antoine Limasset,
Camille Marchet, and Mikaël Salson, *Vigemers: on the number of $k$-mers sharing the same XOR-based
minimizer* (`arXiv:2602.03337v1`), on concrete Boolean-group alphabets:

1. **DNA alphabet (`DNABase`) and Cayley table (`vigemer.tex`, Table 1 `tab:xor_dna`)**:
   - Four-letter ordered alphabet `A < C < G < T` equipped with computable Klein-four Boolean-group
     operations matching `A ↔ 00`, `C ↔ 01`, `G ↔ 10`, `T ↔ 11`.
   - Verification of all 16 entries of Table 1 (`dna_xor_cayley_table`) and concrete vigemin and
     dynamic-programming evaluations for the lexicographical (`AAA`), alternating (`ATA`), and
     anti-lexicographical (`ATT`) key orders.
2. **General $b$-bit Boolean-group alphabet (`BitWord b`, `vigemer.tex` Section 2.1)**:
   - Lexicographically ordered $b$-bit alphabet of cardinality $2^b$ with componentwise XOR.
3. **Joint intended-domain non-vacuity (`intended_domain_nonvacuity`)**:
   - Concrete non-degenerate DNA instance (`m = 4, k = 8, w = CGCA, γ = CACA`) simultaneously
     inhabiting every hypothesis of the main theorems across Sections 2–5 with nontrivial
     autocorrelation signs (`<`, `=`, `>`), tight bounds `iMax = 3 < 4` and `betaMax = 1 < 4`,
     positive vigemin count, and valid instrumented step and cell complexity bounds.

## Main declarations

- `Papers.arxiv_2602_03337.DNABase`, `Papers.arxiv_2602_03337.dnaEquiv`,
  `Papers.arxiv_2602_03337.dna_xor_cayley_table`: concrete DNA Boolean-group alphabet and Table 1
  verification.
- `Papers.arxiv_2602_03337.BitWord`, `Papers.arxiv_2602_03337.card_bitWord`: general $b$-bit
  lexicographically ordered Boolean-group alphabet ($|\Sigma| = 2^b$).
- `Papers.arxiv_2602_03337.dna_lex_vigemin_example`,
  `Papers.arxiv_2602_03337.dna_alt_vigemin_example`,
  `Papers.arxiv_2602_03337.dna_antilex_vigemin_example`,
  `Papers.arxiv_2602_03337.dna_dpPiCount_eq_piCount_lex`,
  `Papers.arxiv_2602_03337.dna_dpPiCount_eq_piCount_alt`: concrete key-order evaluations.
- `Papers.arxiv_2602_03337.intended_domain_nonvacuity`: joint satisfiability witness on
  non-degenerate DNA inputs.

## Source correspondence

- `vigemer.tex` (Section 2.1, lines 6–45, Table 1): `DNABase`, `dnaEquiv`,
  `dna_xor_cayley_table`, `BitWord`, `dna_lex_vigemin_example`, `dna_alt_vigemin_example`,
  `dna_antilex_vigemin_example`.
-/

public section

namespace Papers.arxiv_2602_03337

/-! ### 1. DNA Alphabet `DNABase` and Table 1 (`tab:xor_dna`) -/

section DNAAlphabet

/-- The four-letter DNA alphabet $\Sigma = \{\mathrm{A}, \mathrm{C}, \mathrm{G}, \mathrm{T}\}$
ordered by $\mathrm{A} < \mathrm{C} < \mathrm{G} < \mathrm{T}$. -/
inductive DNABase : Type
  | A : DNABase
  | C : DNABase
  | G : DNABase
  | T : DNABase
  deriving DecidableEq, Repr

/-- Encoding of `DNABase` into `Fin 4` (`A ↦ 0, C ↦ 1, G ↦ 2, T ↦ 3`). -/
@[expose] def DNABase.toFin4 : DNABase → Fin 4
  | .A => 0
  | .C => 1
  | .G => 2
  | .T => 3

/-- Decoding from `Fin 4` to `DNABase`. -/
@[expose] def DNABase.ofFin4 : Fin 4 → DNABase
  | ⟨0, _⟩ => .A
  | ⟨1, _⟩ => .C
  | ⟨2, _⟩ => .G
  | ⟨3, _⟩ => .T

/-- Componentwise 2-bit XOR on `DNABase`. -/
@[expose] def DNABase.xor : DNABase → DNABase → DNABase
  | .A, x => x
  | x, .A => x
  | .C, .C => .A
  | .C, .G => .T
  | .C, .T => .G
  | .G, .C => .T
  | .G, .G => .A
  | .G, .T => .C
  | .T, .C => .G
  | .T, .G => .C
  | .T, .T => .A

/-- Scalar multiplication by `ZMod 2` on `DNABase`. -/
@[expose] def DNABase.smul (c : ZMod 2) (x : DNABase) : DNABase :=
  if c = 0 then .A else x

/-- Finite enumeration of the four DNA letters `{A, C, G, T}`. -/
instance instFintypeDNABase : Fintype DNABase where
  elems := {.A, .C, .G, .T}
  complete x := by cases x <;> decide

@[simp]
theorem card_dnaBase : Fintype.card DNABase = 4 := rfl

/-- Standard alphabetical linear order `A < C < G < T` on `DNABase`. -/
instance instLinearOrderDNABase : LinearOrder DNABase where
  le x y := x.toFin4 ≤ y.toFin4
  lt x y := x.toFin4 < y.toFin4
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  lt_iff_le_not_ge x y := by cases x <;> cases y <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_total x y := by cases x <;> cases y <;> decide
  toDecidableLE x y := inferInstanceAs (Decidable (x.toFin4 ≤ y.toFin4))
  toDecidableLT x y := inferInstanceAs (Decidable (x.toFin4 < y.toFin4))
  toDecidableEq := inferInstance

/-- Neutral DNA letter `A` (`00`). -/
instance instZeroDNABase : Zero DNABase := ⟨.A⟩

/-- Componentwise 2-bit XOR addition on `DNABase`. -/
instance instAddDNABase : Add DNABase := ⟨DNABase.xor⟩

/-- Self-inverse negation on `DNABase`. -/
instance instNegDNABase : Neg DNABase := ⟨id⟩

/-- Componentwise 2-bit XOR subtraction on `DNABase`. -/
instance instSubDNABase : Sub DNABase := ⟨DNABase.xor⟩

/-- Klein-four abelian group structure on `DNABase` given by 2-bit XOR with neutral element `A`. -/
instance instAddCommGroupDNABase : AddCommGroup DNABase where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> decide
  zero_add x := by cases x <;> decide
  add_zero x := by cases x <;> decide
  neg_add_cancel x := by cases x <;> decide
  add_comm x y := by cases x <;> cases y <;> decide
  sub_eq_add_neg x y := by cases x <;> cases y <;> decide

/-- Elementary abelian 2-group (`ZMod 2`-module) structure on `DNABase`. -/
instance instModuleZMod2DNABase : Module (ZMod 2) DNABase where
  smul := DNABase.smul
  one_smul x := by cases x <;> decide
  mul_smul c d x := by fin_cases c <;> fin_cases d <;> cases x <;> decide
  smul_zero c := by fin_cases c <;> decide
  smul_add c x y := by fin_cases c <;> cases x <;> cases y <;> decide
  add_smul c d x := by fin_cases c <;> fin_cases d <;> cases x <;> decide
  zero_smul x := by cases x <;> decide

/-- Explicit 2-bit bijection `DNABase ≃ (Fin 2 → ZMod 2)` matching `A ↔ 00`, `C ↔ 01`,
`G ↔ 10`, `T ↔ 11`. -/
@[expose] def dnaEquiv : DNABase ≃ (Fin 2 → ZMod 2) where
  toFun
    | .A => ![0, 0]
    | .C => ![0, 1]
    | .G => ![1, 0]
    | .T => ![1, 1]
  invFun v :=
    if v 0 = 0 then (if v 1 = 0 then .A else .C)
    else (if v 1 = 0 then .G else .T)
  left_inv x := by cases x <;> decide
  right_inv v := by
    have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    ext i
    rcases hz (v 0) with h0 | h0 <;> rcases hz (v 1) with h1 | h1 <;> fin_cases i <;>
      simp [h0, h1]

/-- `dnaEquiv` preserves XOR componentwise (`dnaEquiv (x + y) = dnaEquiv x + dnaEquiv y`). -/
theorem dnaEquiv_add (x y : DNABase) : dnaEquiv (x + y) = dnaEquiv x + dnaEquiv y := by
  ext i
  cases x <;> cases y <;> fin_cases i <;> decide

/-- Strict alphabetical order `A < C < G < T` on `DNABase`. -/
theorem dna_order_chain :
    DNABase.A < DNABase.C ∧ DNABase.C < DNABase.G ∧ DNABase.G < DNABase.T := by
  decide

/-- Verification of all 16 entries of the DNA XOR Cayley table (`A, C, G, T`). -/
theorem dna_xor_cayley_table :
    (DNABase.A + DNABase.A = DNABase.A ∧ DNABase.A + DNABase.C = DNABase.C ∧
      DNABase.A + DNABase.G = DNABase.G ∧ DNABase.A + DNABase.T = DNABase.T) ∧
    (DNABase.C + DNABase.A = DNABase.C ∧ DNABase.C + DNABase.C = DNABase.A ∧
      DNABase.C + DNABase.G = DNABase.T ∧ DNABase.C + DNABase.T = DNABase.G) ∧
    (DNABase.G + DNABase.A = DNABase.G ∧ DNABase.G + DNABase.C = DNABase.T ∧
      DNABase.G + DNABase.G = DNABase.A ∧ DNABase.G + DNABase.T = DNABase.C) ∧
    (DNABase.T + DNABase.A = DNABase.T ∧ DNABase.T + DNABase.C = DNABase.G ∧
      DNABase.T + DNABase.G = DNABase.C ∧ DNABase.T + DNABase.T = DNABase.A) := by
  decide

end DNAAlphabet

/-! ### 2. General $b$-Bit Boolean-Group Alphabet `BitWord` -/

section BitWordAlphabet

/-- Concrete $b$-bit Boolean-group alphabet ($|\Sigma| = 2^b$) equipped with lexicographical bit
order and componentwise bitwise XOR (`vigemer.tex`, Section 2.1). -/
@[ext]
structure BitWord (b : ℕ) where
  /-- Coordinate bits in `ZMod 2`. -/
  bits : Fin b → ZMod 2
  deriving DecidableEq

/-- Finite enumeration of `BitWord b` transported from `Fin b → ZMod 2`. -/
instance instFintypeBitWord (b : ℕ) : Fintype (BitWord b) :=
  Fintype.ofEquiv (Fin b → ZMod 2) ⟨BitWord.mk, BitWord.bits, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

@[simp]
theorem card_bitWord (b : ℕ) : Fintype.card (BitWord b) = 2 ^ b := by
  rw [Fintype.card_congr ⟨BitWord.bits, BitWord.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩]
  simp

/-- Bit-list encoding of `BitWord b` into `List ℕ` (`0` and `1` entries) inducing lexicographical
order. -/
@[expose] def BitWord.toBitList {b : ℕ} (x : BitWord b) : List ℕ :=
  List.ofFn fun i : Fin b ↦ (x.bits i).val

/-- Injectivity of `BitWord.toBitList`. -/
theorem bitWord_toBitList_injective (b : ℕ) :
    Function.Injective (BitWord.toBitList (b := b)) := by
  intro x y hxy
  have hfn : (fun i : Fin b ↦ (x.bits i).val) = (fun i : Fin b ↦ (y.bits i).val) :=
    List.ofFn_injective hxy
  ext i
  exact ZMod.val_injective 2 (congrFun hfn i)

/-- Lexicographical linear order on `BitWord b` induced by `BitWord.toBitList`. -/
instance instLinearOrderBitWord (b : ℕ) : LinearOrder (BitWord b) where
  le x y := x.toBitList ≤ y.toBitList
  lt x y := x.toBitList < y.toBitList
  le_refl x := le_refl _
  le_trans x y z := le_trans
  lt_iff_le_not_ge x y := lt_iff_le_not_ge
  le_antisymm x y h1 h2 := bitWord_toBitList_injective b (le_antisymm h1 h2)
  le_total x y := le_total _ _
  toDecidableLE x y := inferInstanceAs (Decidable (x.toBitList ≤ y.toBitList))
  toDecidableLT x y := inferInstanceAs (Decidable (x.toBitList < y.toBitList))
  toDecidableEq := inferInstance

/-- Zero `b`-bit word `0⋯0`. -/
instance instZeroBitWord (b : ℕ) : Zero (BitWord b) := ⟨⟨0⟩⟩

/-- Componentwise bitwise XOR addition on `BitWord b`. -/
instance instAddBitWord (b : ℕ) : Add (BitWord b) := ⟨fun x y ↦ ⟨x.bits + y.bits⟩⟩

/-- Componentwise negation on `BitWord b`. -/
instance instNegBitWord (b : ℕ) : Neg (BitWord b) := ⟨fun x ↦ ⟨-x.bits⟩⟩

/-- Componentwise bitwise XOR subtraction on `BitWord b`. -/
instance instSubBitWord (b : ℕ) : Sub (BitWord b) := ⟨fun x y ↦ ⟨x.bits - y.bits⟩⟩

/-- Componentwise bitwise XOR group structure on `BitWord b`. -/
instance instAddCommGroupBitWord (b : ℕ) : AddCommGroup (BitWord b) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by ext i; exact add_assoc (x.bits i) (y.bits i) (z.bits i)
  zero_add x := by ext i; exact zero_add (x.bits i)
  add_zero x := by ext i; exact add_zero (x.bits i)
  neg_add_cancel x := by ext i; exact neg_add_cancel (x.bits i)
  add_comm x y := by ext i; exact add_comm (x.bits i) (y.bits i)
  sub_eq_add_neg x y := by ext i; exact sub_eq_add_neg (x.bits i) (y.bits i)

/-- Scalar multiplication by `ZMod 2` on `BitWord b`. -/
instance instSMulZMod2BitWord (b : ℕ) : SMul (ZMod 2) (BitWord b) :=
  ⟨fun c x ↦ ⟨c • x.bits⟩⟩

/-- Elementary abelian 2-group (`ZMod 2`-module) structure on `BitWord b`. -/
instance instModuleZMod2BitWord (b : ℕ) : Module (ZMod 2) (BitWord b) where
  one_smul x := by ext i; exact one_smul (ZMod 2) (x.bits i)
  mul_smul c d x := by ext i; exact mul_smul c d (x.bits i)
  smul_zero c := by ext i; exact smul_zero c
  smul_add c x y := by ext i; exact smul_add c (x.bits i) (y.bits i)
  add_smul c d x := by ext i; exact add_smul c d (x.bits i)
  zero_smul x := by ext i; exact zero_smul (ZMod 2) (x.bits i)

end BitWordAlphabet

/-! ### 3. Concrete Key Orders and DP Evaluations -/

section ConcreteExamples

/-- Length-2 DNA vector constructor. -/
@[expose] def dnaVec2 (a b : DNABase) : List.Vector DNABase 2 :=
  ⟨[a, b], rfl⟩

/-- Length-3 DNA vector constructor. -/
@[expose] def dnaVec3 (a b c : DNABase) : List.Vector DNABase 3 :=
  ⟨[a, b, c], rfl⟩

/-- Length-4 DNA vector constructor. -/
@[expose] def dnaVec4 (a b c d : DNABase) : List.Vector DNABase 4 :=
  ⟨[a, b, c, d], rfl⟩

/-- Length-5 DNA vector constructor. -/
@[expose] def dnaVec5 (a b c d e : DNABase) : List.Vector DNABase 5 :=
  ⟨[a, b, c, d, e], rfl⟩

/-- Concrete vigemin under the lexicographical key `γ = AAA`: on `x = GCAC`, the 3-mers are `GCA`
and `CAC`, and `CAC` is lexicographically smallest. -/
theorem dna_lex_vigemin_example :
    vigemin (dnaVec3 .A .A .A) [.G, .C, .A, .C] (by decide) = dnaVec3 .C .A .C := by
  decide

/-- Concrete vigemin under the alternating key `γ = ATA`: on `x = ACAT`, `ACA ⊕ ATA = AGA` and
`CAT ⊕ ATA = CGT`, so `ACA` is selected. -/
theorem dna_alt_vigemin_example :
    vigemin (dnaVec3 .A .T .A) [.A, .C, .A, .T] (by decide) = dnaVec3 .A .C .A := by
  decide

/-- Concrete vigemin under the anti-lexicographical key `γ = ATT`: on `x = AACT`,
`ACT ⊕ ATT = AGA < ATG = AAC ⊕ ATT`, so `ACT` is selected. -/
theorem dna_antilex_vigemin_example :
    vigemin (dnaVec3 .A .T .T) [.A, .A, .C, .T] (by decide) = dnaVec3 .A .C .T := by
  decide

/-- Exact DP vs combinatorial count check for `(k = 3, m = 2)` under the lexicographical key
`γ = AA` and `w = AC` (`dpPiCount 3 AA AC = piCount 3 AA AC = 7`). -/
theorem dna_dpPiCount_eq_piCount_lex :
    dpPiCount 3 (dnaVec2 .A .A) (dnaVec2 .A .C) = piCount 3 (dnaVec2 .A .A) (dnaVec2 .A .C) ∧
      piCount 3 (dnaVec2 .A .A) (dnaVec2 .A .C) = 7 :=
  ⟨dpPiCount_eq_piCount 3 (dnaVec2 .A .A) (dnaVec2 .A .C), by decide⟩

/-- Exact DP vs combinatorial count check for `(k = 3, m = 2)` under the alternating /
anti-lexicographical key `γ = AT` and `w = AC` (`dpPiCount 3 AT AC = piCount 3 AT AC = 8`). -/
theorem dna_dpPiCount_eq_piCount_alt :
    dpPiCount 3 (dnaVec2 .A .T) (dnaVec2 .A .C) = piCount 3 (dnaVec2 .A .T) (dnaVec2 .A .C) ∧
      piCount 3 (dnaVec2 .A .T) (dnaVec2 .A .C) = 8 :=
  ⟨dpPiCount_eq_piCount 3 (dnaVec2 .A .T) (dnaVec2 .A .C), by decide⟩

end ConcreteExamples

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Joint non-vacuity witness on a non-degenerate DNA instance (`m = 4, k = 8, w = CGCA,
γ = CACA`), demonstrating simultaneous satisfiability of every main theorem's hypotheses across
Sections 2–5 with all three autocorrelation signs (`<`, `=`, `>`), nontrivial truncation bounds
`iMax w γ = 3 < 4` and `betaMax w γ 8 = 1 < 4`, positive counts, and valid instrumented step and
cell bounds for preprocessing, antemer DP, postmer DP, and combined `dpPiCountWithCost`. -/
theorem intended_domain_nonvacuity :
    ∃ (m k : ℕ) (w γ : List.Vector DNABase m),
      1 ≤ m ∧ m ≤ k ∧ Fintype.card DNABase ≤ m ∧ Fintype.card DNABase ≤ k ∧
      1 ≤ iMax w γ ∧ iMax w γ < m ∧
      1 ≤ betaMax w γ k ∧ betaMax w γ k < k - m ∧
      autocorrLt w γ 4 3 = 1 ∧ autocorrEq w γ 3 3 = 1 ∧ autocorrGt w γ 2 2 = 1 ∧
      0 < antemerCount w γ (k - m - 1) ∧
      0 < postmerCountPrefix w γ m (1 + m) ∧
      dpPiCount k γ w = piCount k γ w ∧ 0 < dpPiCount k γ w ∧
      preprocessSteps w γ k ≤ 28 * (m ^ 2 * Fintype.card DNABase) ∧
      preprocessCells w γ k ≤ 36 * m ^ 2 ∧
      antemerDPSteps (computePreprocessTables w γ k) (k - m) ≤
        48 * (Fintype.card DNABase * (iMax w γ) ^ 2 * (k - m)) ∧
      antemerDPCells (computePreprocessTables w γ k) (k - m) ≤
        6 * (iMax w γ * (k - m)) ∧
      postmerDPSteps (computePreprocessTables w γ k) (m + betaMax w γ k) ≤
        44 * (Fintype.card DNABase * m ^ 2 * (m + betaMax w γ k)) ∧
      postmerDPCells (computePreprocessTables w γ k) (m + betaMax w γ k) ≤
        9 * (m * (m + betaMax w γ k)) ∧
      dpPiCountSteps k γ w ≤ 85 * (Fintype.card DNABase * k * m ^ 2) ∧
      dpPiCountCells k γ w ≤ 48 * (k * m) := by
  let w : List.Vector DNABase 4 := dnaVec4 .C .G .C .A
  let γ : List.Vector DNABase 4 := dnaVec4 .C .A .C .A
  have himax_eq : iMax w γ = 3 := by decide
  have hbmax_eq : betaMax w γ 8 = 1 := by decide
  have himax1 : 1 ≤ iMax w γ := by rw [himax_eq]; decide
  have himax_lt : iMax w γ < 4 := by rw [himax_eq]; decide
  have hbmax1 : 1 ≤ betaMax w γ 8 := by rw [hbmax_eq]
  have hbmax_lt : betaMax w γ 8 < 8 - 4 := by rw [hbmax_eq]; decide
  have hant : 0 < antemerCount w γ (8 - 4 - 1) := by
    rw [antemerCount_def]
    exact Finset.card_pos.mpr ⟨⟨[.T, .T, .T], rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
  have hpost : 0 < postmerCountPrefix w γ 4 (1 + 4) := by
    rw [postmerCountPrefix_def]
    exact Finset.card_pos.mpr ⟨⟨[.C, .G, .C, .A, .T], rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
  have hpi_pos : 0 < dpPiCount 8 γ w := by
    rw [dpPiCount_eq_piCount 8 γ w, piCount_eq_sum_betaMax 8 (by decide) γ w]
    have hterm : 0 < antemerCount w γ (8 - 4 - 1) * postmerCountPrefix w γ 4 (1 + 4) :=
      Nat.mul_pos hant hpost
    have hmem : 1 ∈ Finset.range (betaMax w γ 8 + 1) := by
      rw [hbmax_eq]; decide
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum
        (f := fun β ↦ antemerCount w γ (8 - 4 - β) * postmerCountPrefix w γ 4 (β + 4))
        (fun _ _ ↦ Nat.zero_le _) hmem)
  have hβ_pos : 1 ≤ 4 + betaMax w γ 8 := by rw [hbmax_eq]; decide
  have hsmb : Fintype.card DNABase ≤ 4 * (4 + betaMax w γ 8) := by rw [hbmax_eq]; decide
  exact ⟨4, 8, w, γ, by decide, by decide, by decide, by decide, himax1, himax_lt, hbmax1,
    hbmax_lt, by decide, by decide, by decide, hant, hpost, dpPiCount_eq_piCount 8 γ w, hpi_pos,
    preprocessSteps_le w γ 8 (by decide),
    preprocessCells_le_of_card_le w γ 8 (by decide) (by decide),
    antemerDPSteps_le w γ 8 (αmax := 8 - 4) (by decide) himax1 (by decide),
    antemerDPCells_le w γ 8 (αmax := 8 - 4) himax1 (by decide),
    postmerDPSteps_le w γ 8 (βmax := 4 + betaMax w γ 8) (by decide) hβ_pos,
    postmerDPCells_le_of_card_le w γ 8 (βmax := 4 + betaMax w γ 8) (by decide) hβ_pos hsmb,
    dpPiCountSteps_le 8 γ w (by decide) (by decide),
    dpPiCountCells_le_of_card_le 8 γ w (by decide) (by decide) (by decide)⟩

end NonVacuity

end Papers.arxiv_2602_03337
