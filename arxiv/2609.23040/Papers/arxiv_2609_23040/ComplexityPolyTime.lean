module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuanzhou Chen, Ashwin Pananjady, "Signal
   recovery in the polychromatic computed tomography model: Injectivity and complexity",
   arXiv:2609.23040 (v1), https://arxiv.org/abs/2609.23040. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23040.ComplexityEncoding
import PaperLib.Computability.Complexity.PartitionReduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Karp Reductions and Unconditional NP-Hardness for Polychromatic CT

This module completes the Turing-machine polynomial-time computability proofs and unconditional
$\mathsf{NP}$-hardness theorems for Proposition 1, Theorem 2, and the two-material diagonal
polychromatic CT model of Xuanzhou Chen and Ashwin Pananjady, *"Signal recovery in the
polychromatic computed tomography model: Injectivity and complexity"* (`arXiv:2609.23040v1`),
under standard Lean axioms:

1. **Proposition 1 on Nonzero Rational Lists**:
   - `computableInPolyTime_posNatListToNonzeroRatList`: polynomial-time computability of the map
     from positive binary natural lists to nonzero rational lists under `encodeRatList`.
   - `polyTimeManyOneReducible_posPartition_nonzeroRatPartition` and
     `proposition_1_nonzeroRatPartition_isNPHard`: unconditional $\mathsf{NP}$-hardness of
     `nonzeroRatPartitionLanguage`.
2. **Theorem 2 on General Polychromatic CT Instances**:
   - `computableInPolyTime_partitionToTwoWavelengthCT`: polynomial-time computability of the
     Equation `\eqref{eq:eq:y-LHS}` reduction `partitionToTwoWavelengthCT` into
     `TwoWavelengthCTInstance` under `encodeTwoWavelengthCT`.
   - `polyTimeManyOneReducible_partition_twoWavelengthCT` and
     `theorem_2_twoWavelengthCT_isNPHard`: unconditional $\mathsf{NP}$-hardness of
     `twoWavelengthCTLanguage`.
3. **Multimaterial Diagonal CT and Witness Separation**:
   - `theorem_2_twoMaterialDiagonalCT_isNPHard`: unconditional $\mathsf{NP}$-hardness of
     `twoMaterialDiagonalCTLanguage μ₁₁ μ₂₂` for any nonzero $\mu_{1,1}, \mu_{2,2} \neq 0$.
   - `polychromatic_ct_complexity_witness_separation`: explicit YES/NO non-vacuity witnesses for
     both `twoWavelengthCTLanguage` and `nonzeroRatPartitionLanguage`.
-/

public section

namespace Papers.arxiv_2609_23040

open Computability

/-! ### Section 1: Private Polynomial-Time Combinators -/

section PolyHelpers

private lemma reencode_target {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma encToBits {α : Type} (ea : α → List Bool) :
    ComputableInPolyTime ea (id : List Bool → List Bool) ea :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pcons {α αΓ : Type} {ea : α → List αΓ}
    {f : α → Bool} {g : α → List Bool}
    (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_cons

private lemma pbitCons {α αΓ : Type} {ea : α → List αΓ}
    {f : α → List Bool} {g : α → List (List Bool)}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea encodeBitChunks g) :
    ComputableInPolyTime ea encodeBitChunks (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_bitChunks_cons

private lemma pbitSingle {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea encodeBitChunks (fun x ↦ [f x]) :=
  pbitCons hf (pconst [])

private lemma pbitPair {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea encodeBitChunks (fun x ↦ [f x, g x]) :=
  pbitCons hf (pbitSingle hg)

private lemma pbitQuad {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f₁ f₂ f₃ f₄ : α → List Bool}
    (h₁ : ComputableInPolyTime ea (id : List Bool → List Bool) f₁)
    (h₂ : ComputableInPolyTime ea (id : List Bool → List Bool) f₂)
    (h₃ : ComputableInPolyTime ea (id : List Bool → List Bool) f₃)
    (h₄ : ComputableInPolyTime ea (id : List Bool → List Bool) f₄) :
    ComputableInPolyTime ea encodeBitChunks (fun x ↦ [f₁ x, f₂ x, f₃ x, f₄ x]) :=
  pbitCons h₁ (pbitCons h₂ (pbitPair h₃ h₄))

private lemma natOfBitsPoly :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
  reencode_target computableInPolyTime_stripTrailingFalse fun L ↦
    (stripTrailingFalse_eq_encodeBinaryNat L).symm

private lemma unaryToBinaryPoly :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  let step : (ℕ × ℕ) × List Bool → List Bool := fun q ↦ encodeBinaryNat (natOfBits q.2 + 1)
  have hstep :
      ComputableInPolyTime
        (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
        (id : List Bool → List Bool) step :=
    (((psnd.comp natOfBitsPoly).prodMk (pconst 1)).comp computableInPolyTime_add_binary).comp
      (encToBits encodeBinaryNat)
  have hinv : ∀ n j, iterUnary step (fun _ ↦ []) n j = encodeBinaryNat j := by
    intro n j
    induction j with
    | zero =>
      rw [iterUnary_zero, encodeBinaryNat_zero]
    | succ j ih =>
      rw [iterUnary_succ, ih]
      change encodeBinaryNat (natOfBits (encodeBinaryNat j) + 1) = encodeBinaryNat (j + 1)
      rw [natOfBits_encodeBinaryNat]
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary
    (pconst (eb := (id : List Bool → List Bool)) []) hstep (Polynomial.X + Polynomial.C 1)
    fun n j hj ↦ by
      rw [hinv n j]
      have hlen := length_encodeBinaryNat_le j
      have hlog : Nat.log 2 j ≤ j := Nat.log_le_self 2 j
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, length_unaryUnit,
        id_eq] at hj ⊢
      omega
  exact reencode_target hiter fun n ↦ (hinv n n).symm

private lemma encodeIntNegNatPoly :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool)
      (fun n : ℕ ↦ encodeInt (-(n : ℤ))) := by
  have heq0 : ComputableInPolyTime encodeBinaryNat encodeBool (fun n ↦ decide (n = 0)) :=
    ((computableInPolyTime_id encodeBinaryNat).prodMk (pconst 0)).comp
      computableInPolyTime_eq_binary
  have hsub1 : ComputableInPolyTime encodeBinaryNat encodeBinaryNat (fun n ↦ n - 1) :=
    ((computableInPolyTime_id encodeBinaryNat).prodMk (pconst 1)).comp
      computableInPolyTime_sub_binary
  have hneg : ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool)
      (fun n ↦ true :: encodeBinaryNat (n - 1)) :=
    pcons (pconst true) (hsub1.comp (encToBits encodeBinaryNat))
  refine (ComputableInPolyTime.ite heq0 (pconst [false]) hneg).of_eq fun n ↦ ?_
  rw [encodeInt_neg_natCast]
  by_cases h0 : n = 0 <;> simp [h0]

private lemma encodeRatNatPoly :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool)
      (fun n : ℕ ↦ encodeRat (n : ℚ)) := by
  have h := (pbitPair (pcons (pconst false) (encToBits encodeBinaryNat))
    (pconst (encodeBinaryNat 1))).comp (encToBits encodeBitChunks)
  refine h.of_eq fun n ↦ ?_
  dsimp only [Function.comp_apply]
  exact (encodeRat_natCast n).symm

private lemma encodeRatNegNatPoly :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool)
      (fun n : ℕ ↦ encodeRat (-(n : ℚ))) := by
  have h := (pbitPair encodeIntNegNatPoly
    (pconst (encodeBinaryNat 1))).comp (encToBits encodeBitChunks)
  refine h.of_eq fun n ↦ ?_
  dsimp only [Function.comp_apply]
  exact (encodeRat_neg_natCast n).symm

private lemma encodeRatNegHalfNatPoly :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool)
      (fun S : ℕ ↦ encodeRat (-((S : ℚ) / 2))) := by
  have hodd := (pbitPair encodeIntNegNatPoly
    (pconst (encodeBinaryNat 2))).comp (encToBits encodeBitChunks)
  have heven := (pbitPair (computableInPolyTime_divTwo_binary.comp encodeIntNegNatPoly)
    (pconst (encodeBinaryNat 1))).comp (encToBits encodeBitChunks)
  refine (ComputableInPolyTime.ite computableInPolyTime_modTwo_binary hodd heven).of_eq fun S ↦ ?_
  rw [encodeRat_neg_natCast_div_two]
  by_cases hmod : S % 2 = 1 <;> simp [hmod]

private lemma finRange_map_eq_range_map {n : ℕ} {β : Type*}
    (f : Fin n → β) (g : ℕ → β) (h : ∀ i (hi : i < n), f ⟨i, hi⟩ = g i) :
    (List.finRange n).map f = (List.range n).map g := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_finRange] at hi
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
  exact h i hi

private lemma list_flatMap_eq_flatten_map {α β : Type*} (L : List α) (f : α → List β) :
    L.flatMap f = (L.map f).flatten := by
  induction L with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons, ih]

private lemma finRange_flatMap_eq_range_flatMap {n : ℕ} {β : Type*}
    (f : Fin n → List β) (g : ℕ → List β) (h : ∀ i (hi : i < n), f ⟨i, hi⟩ = g i) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  rw [list_flatMap_eq_flatten_map, list_flatMap_eq_flatten_map,
    finRange_map_eq_range_map f g h]

end PolyHelpers

/-! ### Section 2: Proposition 1 — Poly-Time Reduction for Nonzero Rational Partition -/

private lemma range_all_one_le_getD_iff (ds : List ℕ) :
    ((List.range ds.length).all fun i ↦ decide (1 ≤ ds.getD i 0)) = true ↔
      ∀ d ∈ ds, 1 ≤ d := by
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    have hget := h i hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hget
  · intro h i hi
    have hmem : ds[i] ∈ ds := List.getElem_mem hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h ds[i] hmem

/-- `posNatListToNonzeroRatList` is computable in polynomial time from
`Computability.encodeBinaryNatList` to `encodeRatList`. -/
theorem computableInPolyTime_posNatListToNonzeroRatList :
    ComputableInPolyTime encodeBinaryNatList encodeRatList posNatListToNonzeroRatList := by
  have hlen : ComputableInPolyTime encodeBinaryNatList unaryUnit List.length :=
    computableInPolyTime_length_binaryNatList
  have hcondLen : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds : List ℕ ↦ decide (2 ≤ ds.length)) :=
    ple (pconst 2) hlen
  have hcondPos : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds : List ℕ ↦ (List.range ds.length).all fun i ↦ decide (1 ≤ ds.getD i 0)) :=
    hlen.forall_lt
      (((pconst (eb := encodeBinaryNat) 1).prodMk computableInPolyTime_getD_binaryNatList).comp
        computableInPolyTime_le_binary)
  have hvalid := hcondLen.and hcondPos
  have hmap : ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool)
      (fun ds : List ℕ ↦
        encodeBitChunks ((List.range ds.length).map fun i ↦ encodeRat (ds.getD i 0 : ℚ))) :=
    (hlen.build_bitChunks
      (computableInPolyTime_getD_binaryNatList.comp encodeRatNatPoly)).comp
      (encToBits encodeBitChunks)
  have hpoly := ComputableInPolyTime.ite hvalid hmap (pconst (encodeRatList [1]))
  refine reencode_target hpoly fun ds ↦ ?_
  rw [posNatListToNonzeroRatList_def]
  by_cases hok : 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d
  · have hbool : (decide (2 ≤ ds.length) &&
        (List.range ds.length).all fun i ↦ decide (1 ≤ ds.getD i 0)) = true := by
      rw [(range_all_one_le_getD_iff ds).mpr hok.2]
      simp [hok.1]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hok h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hbool h), encodeRatList_def]
    congr 1
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_map] at hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · have hbool : (decide (2 ≤ ds.length) &&
        (List.range ds.length).all fun i ↦ decide (1 ≤ ds.getD i 0)) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases h2 : 2 ≤ ds.length
      · right
        have hnot : ¬ ∀ d ∈ ds, 1 ≤ d := fun hall ↦ hok ⟨h2, hall⟩
        cases hval : (List.range ds.length).all fun i ↦ decide (1 ≤ ds.getD i 0) with
        | false => rfl
        | true => exact absurd ((range_all_one_le_getD_iff ds).mp hval) hnot
      · left
        simp [h2]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hok),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (Bool.false_ne_true (hbool.symm.trans h)))]

/-- Polynomial-time many-one reduction from `Computability.posPartitionLanguage` to
`nonzeroRatPartitionLanguage`. -/
theorem polyTimeManyOneReducible_posPartition_nonzeroRatPartition :
    PolyTimeManyOneReducible encodeBinaryNatList encodeRatList
      posPartitionLanguage nonzeroRatPartitionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨posNatListToNonzeroRatList, computableInPolyTime_posNatListToNonzeroRatList,
      fun ds ↦ (posNatListToNonzeroRatList_mem_iff ds).symm⟩

/-- **Proposition 1 (`\label{prop:partition}`, Nonzero Rational Inputs)**:
Deciding whether a list of nonzero rational numbers $(b_1, \dots, b_d) \in (\mathbb{Q} \setminus
\{0\})^d$ admits a balanced partition $\sum_{k \in S} b_k = \sum_{k \in S^c} b_k$ is
unconditionally $\mathsf{NP}$-hard under `encodeRatList`. -/
theorem proposition_1_nonzeroRatPartition_isNPHard :
    IsNPHard encodeRatList nonzeroRatPartitionLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_posPartition.trans
      polyTimeManyOneReducible_posPartition_nonzeroRatPartition)

/-! ### Section 3: Theorem 2 — Poly-Time Reduction for Two-Wavelength Polychromatic CT -/

private lemma computableInPolyTime_matrixA_bits :
    ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool)
      (fun ds : List ℕ ↦
        encodeBitChunks
          ((List.range (2 * ds.length + 1)).flatMap fun i ↦
            (List.range ds.length).map fun k ↦
              if decide (i < ds.length) then
                if decide (k = i) then encodeRat 1 else encodeRat 0
              else if decide (i < 2 * ds.length) then
                if decide (k = i - ds.length) then encodeRat (-1) else encodeRat 0
              else
                encodeRat 1)) := by
  let encDi := encodeProdList encodeBinaryNatList unaryUnit
  let encDik := encodeProdList encDi unaryUnit
  have hd_k : ComputableInPolyTime encDik unaryUnit (fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1.length) :=
    (pfst.comp pfst).comp computableInPolyTime_length_binaryNatList
  have hi_k : ComputableInPolyTime encDik unaryUnit (fun q : (List ℕ × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hk_k : ComputableInPolyTime encDik unaryUnit (fun q : (List ℕ × ℕ) × ℕ ↦ q.2) :=
    psnd
  have h2d_k := pmul (pconst 2) hd_k
  have hposBranch := ComputableInPolyTime.ite (peq hk_k hi_k)
    (pconst (eb := (id : List Bool → List Bool)) (encodeRat 1)) (pconst (encodeRat 0))
  have hnegBranch := ComputableInPolyTime.ite (peq hk_k (psub hi_k hd_k))
    (pconst (eb := (id : List Bool → List Bool)) (encodeRat (-1))) (pconst (encodeRat 0))
  have hEntry := ComputableInPolyTime.ite (plt hi_k hd_k) hposBranch
    (ComputableInPolyTime.ite (plt hi_k h2d_k) hnegBranch (pconst (encodeRat 1)))
  have hRow := (pfst.comp computableInPolyTime_length_binaryNatList).build_bitChunks hEntry
  have hN := padd (pmul (pconst 2) computableInPolyTime_length_binaryNatList) (pconst 1)
  exact (hN.build_flatMap_bitChunks hRow).comp (encToBits encodeBitChunks)

private lemma computableInPolyTime_obsY_bits :
    ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool)
      (fun ds : List ℕ ↦
        encodeBitChunks
          ((List.range (2 * ds.length + 1)).map fun i ↦
            if decide (i < ds.length) then
              encodeBitChunks
                [ encodeExpRatTerm (1 / 2, 0),
                  encodeBitChunks [encodeRat (1 / 2), encodeRat (-(ds.getD i 0 : ℚ))] ]
            else if decide (i < 2 * ds.length) then
              encodeBitChunks
                [ encodeExpRatTerm (1 / 2, 0),
                  encodeBitChunks
                    [encodeRat (1 / 2), encodeRat (ds.getD (i - ds.length) 0 : ℚ)] ]
            else
              encodeBitChunks
                [ encodeBitChunks [encodeRat 1, encodeRat (-((ds.sum : ℚ) / 2))] ])) := by
  let encDi := encodeProdList encodeBinaryNatList unaryUnit
  have hd_i : ComputableInPolyTime encDi unaryUnit (fun p : List ℕ × ℕ ↦ p.1.length) :=
    pfst.comp computableInPolyTime_length_binaryNatList
  have hi_i : ComputableInPolyTime encDi unaryUnit (fun p : List ℕ × ℕ ↦ p.2) :=
    psnd
  have h2d_i := pmul (pconst 2) hd_i
  have hPosTerm2 := (pbitPair (pconst (ea := encDi) (encodeRat (1 / 2)))
    (computableInPolyTime_getD_binaryNatList.comp encodeRatNegNatPoly)).comp
    (encToBits encodeBitChunks)
  have hPosY := (pbitPair (pconst (ea := encDi) (encodeExpRatTerm (1 / 2, 0))) hPosTerm2).comp
    (encToBits encodeBitChunks)
  have hGetSub : ComputableInPolyTime encDi encodeBinaryNat
      (fun p : List ℕ × ℕ ↦ p.1.getD (p.2 - p.1.length) 0) :=
    (pfst.prodMk (psub hi_i hd_i)).comp computableInPolyTime_getD_binaryNatList
  have hNegTerm2 := (pbitPair (pconst (ea := encDi) (encodeRat (1 / 2)))
    (hGetSub.comp encodeRatNatPoly)).comp (encToBits encodeBitChunks)
  have hNegY := (pbitPair (pconst (ea := encDi) (encodeExpRatTerm (1 / 2, 0))) hNegTerm2).comp
    (encToBits encodeBitChunks)
  have hSumRat : ComputableInPolyTime encDi (id : List Bool → List Bool)
      (fun p : List ℕ × ℕ ↦ encodeRat (-((p.1.sum : ℚ) / 2))) :=
    (pfst.comp computableInPolyTime_sum_binaryNatList).comp encodeRatNegHalfNatPoly
  have hSumTerm := (pbitPair (pconst (ea := encDi) (encodeRat 1)) hSumRat).comp
    (encToBits encodeBitChunks)
  have hSumY := (pbitSingle hSumTerm).comp (encToBits encodeBitChunks)
  have hEntry := ComputableInPolyTime.ite (plt hi_i hd_i) hPosY
    (ComputableInPolyTime.ite (plt hi_i h2d_i) hNegY hSumY)
  have hN := padd (pmul (pconst 2) computableInPolyTime_length_binaryNatList) (pconst 1)
  exact (hN.build_bitChunks hEntry).comp (encToBits encodeBitChunks)

/-- `partitionToTwoWavelengthCT` is computable in polynomial time from
`Computability.encodeBinaryNatList` to `encodeTwoWavelengthCT`. -/
theorem computableInPolyTime_partitionToTwoWavelengthCT :
    ComputableInPolyTime encodeBinaryNatList encodeTwoWavelengthCT partitionToTwoWavelengthCT := by
  have hd_bin : ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool)
      (fun ds : List ℕ ↦ encodeBinaryNat ds.length) :=
    (computableInPolyTime_length_binaryNatList.comp unaryToBinaryPoly).comp
      (encToBits encodeBinaryNat)
  have hN_unary := padd (pmul (pconst 2) computableInPolyTime_length_binaryNatList) (pconst 1)
  have hn_bin : ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool)
      (fun ds : List ℕ ↦ encodeBinaryNat (2 * ds.length + 1)) :=
    (hN_unary.comp unaryToBinaryPoly).comp (encToBits encodeBinaryNat)
  have hAll := (pbitQuad hd_bin hn_bin computableInPolyTime_matrixA_bits
    computableInPolyTime_obsY_bits).comp (encToBits encodeBitChunks)
  refine reencode_target hAll fun ds ↦ ?_
  dsimp only [Function.comp_apply]
  rw [encodeTwoWavelengthCT_def]
  congr 1
  refine List.cons_eq_cons.mpr ⟨rfl, List.cons_eq_cons.mpr ⟨rfl,
    List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩⟩
  · congr 1
    refine finRange_flatMap_eq_range_flatMap _ _ fun i hi ↦ ?_
    refine finRange_map_eq_range_map _ _ fun k hk ↦ ?_
    have hA : (partitionToTwoWavelengthCT ds).A (⟨i, hi⟩ : Fin (2 * ds.length + 1))
        (⟨k, hk⟩ : Fin ds.length) = _ :=
      partitionToTwoWavelengthCT_A_apply ds ⟨i, hi⟩ ⟨k, hk⟩
    change encodeRat ((partitionToTwoWavelengthCT ds).A
      (⟨i, hi⟩ : Fin (2 * ds.length + 1)) (⟨k, hk⟩ : Fin ds.length)) = _
    rw [hA]
    by_cases h₁ : i < ds.length
    · by_cases hki : k = i <;> simp [h₁, hki]
    · by_cases h₂ : i < 2 * ds.length
      · by_cases hki : k = i - ds.length <;> simp [h₁, h₂, hki]
      · simp [h₁, h₂]
  · congr 1
    refine finRange_map_eq_range_map _ _ fun i hi ↦ ?_
    have hy : (partitionToTwoWavelengthCT ds).y (⟨i, hi⟩ : Fin (2 * ds.length + 1)) = _ :=
      partitionToTwoWavelengthCT_y_apply ds ⟨i, hi⟩
    change encodeExpRatSum ((partitionToTwoWavelengthCT ds).y
      (⟨i, hi⟩ : Fin (2 * ds.length + 1))) = _
    rw [hy]
    by_cases h₁ : i < ds.length
    · rw [dite_eq_left h₁]
      simp only [h₁, decide_true, ↓reduceIte, encodeExpRatSum_def, List.map_cons, List.map_nil,
        encodeExpRatTerm_def]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁]
    · rw [dite_eq_right h₁]
      by_cases h₂ : i < 2 * ds.length
      · rw [dite_eq_left h₂]
        have hsub : i - ds.length < ds.length := by omega
        simp only [h₁, h₂, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
          encodeExpRatSum_def, List.map_cons, List.map_nil, encodeExpRatTerm_def]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsub]
      · rw [dite_eq_right h₂]
        simp only [h₁, h₂, decide_false, Bool.false_eq_true, ↓reduceIte, encodeExpRatSum_def,
          List.map_cons, List.map_nil, encodeExpRatTerm_def]

/-- Polynomial-time many-one reduction from `Computability.partitionLanguage` to
`twoWavelengthCTLanguage`. -/
theorem polyTimeManyOneReducible_partition_twoWavelengthCT :
    PolyTimeManyOneReducible encodeBinaryNatList encodeTwoWavelengthCT
      partitionLanguage twoWavelengthCTLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨partitionToTwoWavelengthCT, computableInPolyTime_partitionToTwoWavelengthCT,
      fun ds ↦ (partitionToTwoWavelengthCT_mem_iff ds).symm⟩

/-- **Theorem 2 (`\label{thm:NP-hard}`, General Polychromatic CT Feasibility)**:
Deciding whether a general rational-matrix two-wavelength balanced polychromatic CT instance
$(d, n, A, y)$ admits consistent signals $x_1^*, x_2^* \in \mathbb{R}^d$ is unconditionally
$\mathsf{NP}$-hard under `encodeTwoWavelengthCT`. -/
theorem theorem_2_twoWavelengthCT_isNPHard :
    IsNPHard encodeTwoWavelengthCT twoWavelengthCTLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_partition.trans
      polyTimeManyOneReducible_partition_twoWavelengthCT)

/-- **Theorem 2 (`\label{thm:NP-hard}`, Multimaterial Diagonal CT `\label{eq:model-MM}`)**:
For any nonzero diagonal absorption coefficients $\mu_{1,1} \neq 0$ and $\mu_{2,2} \neq 0$,
deciding feasibility in the two-wavelength, two-material diagonal CT model is unconditionally
$\mathsf{NP}$-hard under `encodeTwoWavelengthCT`. -/
theorem theorem_2_twoMaterialDiagonalCT_isNPHard {μ₁₁ μ₂₂ : ℝ}
    (hμ₁ : μ₁₁ ≠ 0) (hμ₂ : μ₂₂ ≠ 0) :
    IsNPHard encodeTwoWavelengthCT (twoMaterialDiagonalCTLanguage μ₁₁ μ₂₂) := by
  rw [twoMaterialDiagonalCTLanguage_eq_twoWavelengthCTLanguage hμ₁ hμ₂]
  exact theorem_2_twoWavelengthCT_isNPHard

/-! ### Section 4: Non-Vacuity YES/NO Witness Separation -/

/-- Explicit YES/NO witness separation confirming non-vacuity of both `twoWavelengthCTLanguage`
and `nonzeroRatPartitionLanguage` via the concrete Partition instances `[5, 5, 2, 2]` (YES) and
`[4, 3, 3]` (NO). -/
theorem polychromatic_ct_complexity_witness_separation :
    partitionToTwoWavelengthCT [5, 5, 2, 2] ∈ twoWavelengthCTLanguage ∧
      partitionToTwoWavelengthCT [4, 3, 3] ∉ twoWavelengthCTLanguage ∧
      posNatListToNonzeroRatList [5, 5, 2, 2] ∈ nonzeroRatPartitionLanguage ∧
      posNatListToNonzeroRatList [4, 3, 3] ∉ nonzeroRatPartitionLanguage := by
  have hyesPos : ([5, 5, 2, 2] : List ℕ) ∈ posPartitionLanguage :=
    threeSAT_partition_witness_separation.2.1
  have hnoPart : ([4, 3, 3] : List ℕ) ∉ partitionLanguage :=
    threeSAT_partition_witness_separation.2.2
  have hyesPart : ([5, 5, 2, 2] : List ℕ) ∈ partitionLanguage :=
    (mem_posPartitionLanguage_iff [5, 5, 2, 2]).mp hyesPos |>.2.2
  have hnoPos : ([4, 3, 3] : List ℕ) ∉ posPartitionLanguage := fun h ↦
    hnoPart ((mem_posPartitionLanguage_iff [4, 3, 3]).mp h).2.2
  exact ⟨(partitionToTwoWavelengthCT_mem_iff [5, 5, 2, 2]).mpr hyesPart,
    fun h ↦ hnoPart ((partitionToTwoWavelengthCT_mem_iff [4, 3, 3]).mp h),
    (posNatListToNonzeroRatList_mem_iff [5, 5, 2, 2]).mpr hyesPos,
    fun h ↦ hnoPos ((posNatListToNonzeroRatList_mem_iff [4, 3, 3]).mp h)⟩

end Papers.arxiv_2609_23040

end
