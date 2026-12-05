module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomislav Petrović, "How far is
   Kolmogorov-Loveland randomness from Martin-Löf randomness?", arXiv:2610.13585 (v1),
   https://arxiv.org/abs/2610.13585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13585.Defs
public import PaperLib.Computability.AlgorithmicRandomness.Supermartingale

import all Papers.arxiv_2610_13585.Defs
import TauCeti.Computability.RE
import TauCeti.Computability.Primrec.List

/-!
# Paper Encoding, Stage Anchor, and Stage Enumeration `M` (`arXiv:2610.13585v1`)

Formalizes the encoding `E`, rational supermartingale approximations
`univApprox`, `stageAnchor`, and stage enumeration `stageMList` / `stageMStr` from Section 4 of
`KLR=_EMLR.tex` (`L375-393`, `L436-449`, `L688-690`, `L771-775`,
`L807`).

## Main declarations

- `encVal`, `encPos`, `encPosEquiv`, `isTotalScanRule_encPos`, `encAssign`, `paperEncoding`,
  `isComputableEncoding_paperEncoding`, `claim_E_is_encoding`, `mem_paperEncoding_seqImage_iff`,
  `exists_computable_preimage_of_eventually_false`.
- `univApprox`, `computable₂_univApprox`, `monotone_univApprox`,
  `univApprox_le_optimalCESupermartingale`, `tendsto_univApprox`,
  `exists_univApprox_gt_of_not_isMartinLofRandom`.
- `stageAnchor`, `primrec_stageAnchor`, `computable_stageAnchor`, `length_le_encPos_stageAnchor`,
  `wordCylinder_subset_paperEncoding_stageAnchor`.
- `stageMCands`, `stageMList`, `stageMChunk`, `stageMStr`, `isPrefixFree_stageMList`,
  `fairCoinMeasure_stageMList_le`, `stageMList_strict_grow_of_two_pow_lt`,
  `exists_mem_stageMList_of_not_isMartinLofRandom`, `stageMStr_isPrefixFree`,
  `stageMStr_strict_ext`, `fairCoinMeasure_biUnion_stageMStr_le`,
  `exists_stageMStr_extends_nonMLR`.

## Formalization Notes

None (0-indexed positions; `cylinderDiffList` gives the disjoint cylinder cover of `v \ M`).
-/

public section

namespace Papers.arxiv_2610_13585

open Computability InformationTheory
open scoped ENNReal Topology

section EncValPos
/-- Least-significant-bit integer value `v(s)` of `s : List Bool` (`L378`). -/
def encVal (s : List Bool) : ℕ := Computability.ofBits s
/-- Definitional unfolding of `encVal`. -/
lemma encVal_def (s : List Bool) : encVal s = Computability.ofBits s := by rfl
/-- Value of the empty string under `encVal`. -/
@[simp, grind =] lemma encVal_nil : encVal [] = 0 := by rfl
/-- Step equation for `encVal` on `b :: s`. -/
@[simp, grind =] lemma encVal_cons (b : Bool) (s : List Bool) :
    encVal (b :: s) = Nat.bit b (encVal s) := by rfl
/-- Computing `encVal` is primitive recursive. -/
theorem primrec_encVal : Primrec encVal := primrec_ofBits
/-- Computing `encVal` is computable. -/
theorem computable_encVal : Computable encVal := primrec_encVal.to_comp
/-- Strict upper bound `encVal s < 2 ^ s.length`. -/
lemma encVal_lt_two_pow (s : List Bool) : encVal s < 2 ^ s.length := by
  induction s with | nil => simp | cons b s ih =>
    rw [encVal_cons, List.length_cons, pow_succ']; cases b <;> simp [Nat.bit] <;> omega
/-- Zero-indexed unique position `p(s) = 2 ^ |s| + v(s) - 1` assigned to `s` (`L379`). -/
def encPos (s : List Bool) : ℕ := 2 ^ s.length + encVal s - 1
/-- Definitional unfolding of `encPos`. -/
lemma encPos_def (s : List Bool) : encPos s = 2 ^ s.length + encVal s - 1 := by rfl
/-- Base value `encPos [] = 0`. -/
@[simp, grind =] lemma encPos_nil : encPos [] = 0 := by decide
/-- Step equation relating `encPos` to `binaryWordEquiv.symm` on `b :: s`. -/
@[simp, grind =] lemma encPos_cons (b : Bool) (s : List Bool) :
    encPos (b :: s) = if b then 2 * encPos s + 2 else 2 * encPos s + 1 := by
  have hge : 1 ≤ 2 ^ s.length + encVal s :=
    (Nat.one_le_pow _ _ zero_lt_two).trans (Nat.le_add_right _ _)
  rw [encPos_def, List.length_cons, encVal_cons, pow_succ', encPos_def]
  cases b <;> simp [Nat.bit] <;> omega
/-- `encPos` agrees pointwise with `binaryWordEquiv.symm`. -/
lemma encPos_eq_binaryWordEquiv_symm (s : List Bool) : encPos s = binaryWordEquiv.symm s := by
  induction s with | nil => simp | cons b s ih => rw [encPos_cons, binaryWordEquiv_symm_cons, ih]
/-- Computing `encPos` is primitive recursive. -/
theorem primrec_encPos : Primrec encPos :=
  primrec_binaryWordEquiv_symm.of_eq fun s ↦ (encPos_eq_binaryWordEquiv_symm s).symm
/-- Computing `encPos` is computable. -/
theorem computable_encPos : Computable encPos := primrec_encPos.to_comp
/-- Lower bound `2 ^ s.length - 1 ≤ encPos s`. -/
lemma encPos_ge_two_pow_sub_one (s : List Bool) : 2 ^ s.length - 1 ≤ encPos s := by
  rw [encPos_def]; omega
/-- Strict upper bound `encPos s < 2 ^ (s.length + 1) - 1`. -/
lemma encPos_lt_two_pow_succ_sub_one (s : List Bool) : encPos s < 2 ^ (s.length + 1) - 1 := by
  have := encVal_lt_two_pow s; have : 1 ≤ 2 ^ s.length := Nat.one_le_pow _ _ zero_lt_two
  rw [encPos_def, pow_succ']; omega
/-- Strict length monotonicity of `encPos` (`L436`). -/
lemma encPos_lt_of_length_lt {s₁ s₂ : List Bool} (h : s₁.length < s₂.length) :
    encPos s₁ < encPos s₂ := by
  have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) h
  have := encPos_lt_two_pow_succ_sub_one s₁; have := encPos_ge_two_pow_sub_one s₂; omega
/-- `encPos : List Bool → ℕ` is injective. -/
theorem encPos_injective : Function.Injective encPos := fun _ _ h ↦ by
  simp only [encPos_eq_binaryWordEquiv_symm] at h; exact binaryWordEquiv.symm.injective h
/-- `encPos` is a total scan rule in the sense of `Defs.lean`. -/
theorem isTotalScanRule_encPos : IsTotalScanRule encPos :=
  fun _ _ _ hne hpeq ↦ hne (encPos_injective hpeq)
/-- `encPos : List Bool → ℕ` is surjective. -/
theorem encPos_surjective : Function.Surjective encPos := fun n ↦
  ⟨binaryWordEquiv n, by rw [encPos_eq_binaryWordEquiv_symm, binaryWordEquiv.symm_apply_apply]⟩
/-- Explicit equivalence `List Bool ≃ ℕ` induced by `encPos`. -/
def encPosEquiv : List Bool ≃ ℕ where
  toFun := encPos; invFun := binaryWordEquiv
  left_inv s := by rw [encPos_eq_binaryWordEquiv_symm, binaryWordEquiv.apply_symm_apply]
  right_inv n := by rw [encPos_eq_binaryWordEquiv_symm, binaryWordEquiv.symm_apply_apply]
/-- Forward evaluation of `encPosEquiv`. -/
@[simp, grind =] lemma encPosEquiv_apply (s : List Bool) : encPosEquiv s = encPos s := by rfl
/-- Inverse evaluation of `encPosEquiv`. -/
@[simp, grind =] lemma encPosEquiv_symm_apply (n : ℕ) :
    encPosEquiv.symm n = binaryWordEquiv n := by rfl
/-- Computing `encPosEquiv.symm` is primitive recursive. -/
theorem primrec_encPosEquiv_symm : Primrec encPosEquiv.symm := primrec_binaryWordEquiv
end EncValPos

section EncAssignAndEncoding
/-- Finite assignment `e(s) = fa_p(s)` generated by `encPos` on `s` (`L380`). -/
def encAssign (s : List Bool) : FiniteAssignment := totalScanAssign encPos s
/-- Definitional unfolding of `encAssign`. -/
lemma encAssign_def (s : List Bool) : encAssign s = totalScanAssign encPos s := by rfl
/-- Length of `encAssign s` equals `s.length`. -/
@[simp, grind =] lemma length_encAssign (s : List Bool) : (encAssign s).length = s.length := by
  rw [encAssign_def, length_totalScanAssign]
/-- Base case `encAssign [] = []`. -/
@[simp, grind =] lemma encAssign_nil : encAssign [] = [] := by
  rw [encAssign_def, totalScanAssign_nil]
/-- Appending one bit `b` to `s` appends `(encPos s, b)` to `encAssign s`. -/
@[simp, grind =] lemma encAssign_append_singleton (s : List Bool) (b : Bool) :
    encAssign (s ++ [b]) = encAssign s ++ [(encPos s, b)] := by
  rw [encAssign_def, totalScanAssign_append_singleton, encAssign_def]
/-- Membership characterization for `encAssign s`. -/
lemma mem_encAssign_iff {s : List Bool} {p : ℕ} {v : Bool} :
    (p, v) ∈ encAssign s ↔
      ∃ i : ℕ, ∃ _ : i < s.length, encPos (s.take i) = p ∧ s[i] = v := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s b ih =>
    rw [encAssign_append_singleton, List.mem_append, List.mem_singleton, ih]; refine ⟨?_, ?_⟩
    · rintro (⟨i, hi, hp, hv⟩ | hpair)
      · exact ⟨i, by simp [Nat.lt_succ_of_lt hi],
          by rw [List.take_append_of_le_length hi.le, hp], by rw [List.getElem_append_left hi, hv]⟩
      · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨s.length, by simp, by simp, by simp⟩
    · rintro ⟨i, hi, rfl, rfl⟩; rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, by rw [List.take_append_of_le_length hlt.le],
          by rw [List.getElem_append_left hlt]⟩
      · exact Or.inr (by simp)
/-- Computing `encAssign` is primitive recursive. -/
theorem primrec_encAssign : Primrec encAssign := by
  have htake : Primrec (fun q : List Bool × (ℕ × FiniteAssignment) ↦ q.1.take q.2.1) :=
    Primrec.list_take.comp (Primrec.fst.comp Primrec.snd) Primrec.fst
  have hget : Primrec (fun q : List Bool × (ℕ × FiniteAssignment) ↦ q.1.getD q.2.1 false) :=
    (Primrec.list_getD false).comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hstep : Primrec₂ (fun (s : List Bool) (acc : ℕ × FiniteAssignment) ↦
      acc.2 ++ [(encPos (s.take acc.1), s.getD acc.1 false)]) :=
    Primrec₂.mk <| Primrec.list_concat.comp (Primrec.snd.comp Primrec.snd)
      ((primrec_encPos.comp htake).pair hget)
  refine ((Primrec.nat_rec (Primrec.const ([] : FiniteAssignment)) hstep).comp
    Primrec.id Primrec.list_length).of_eq fun s ↦ ?_
  suffices ∀ k ≤ s.length, Nat.rec ([] : FiniteAssignment)
      (fun i acc ↦ acc ++ [(encPos (s.take i), s.getD i false)]) k = encAssign (s.take k) by
    simpa using this s.length le_rfl
  intro k hk; induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < s.length := hk
    dsimp only; rw [ih (Nat.le_of_succ_le hk), List.take_succ_eq_append_getElem hlt,
      encAssign_append_singleton, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some]
/-- Computing `encAssign` is computable. -/
theorem computable_encAssign : Computable encAssign := primrec_encAssign.to_comp
/-- Every `encAssign s` has duplicate-free assigned positions. -/
lemma nodup_assignPos_encAssign (s : List Bool) : (assignPos (encAssign s)).Nodup :=
  isTotalScanRule_encPos.nodup_assignPos_totalScanAssign s
/-- Every `encAssign s` is self-consistent. -/
lemma isSelfConsistent_encAssign (s : List Bool) : IsSelfConsistent (encAssign s) :=
  isSelfConsistent_of_nodup_assignPos (nodup_assignPos_encAssign s)
/-- Exact fair-coin measure of `assignCyl (encAssign s)`. -/
theorem fairCoinMeasure_encAssign (s : List Bool) :
    fairCoinMeasure (assignCyl (encAssign s)) = (2 : ℝ≥0∞)⁻¹ ^ s.length := by
  rw [fairCoinMeasure_assignCyl (nodup_assignPos_encAssign s), length_encAssign]
/-- Splitting `assignCyl (encAssign s)` into its `false` and `true` children. -/
lemma assignCyl_encAssign_eq_union_children (s : List Bool) :
    assignCyl (encAssign s) =
      assignCyl (encAssign (s ++ [false])) ∪ assignCyl (encAssign (s ++ [true])) := by
  ext α; simp only [encAssign_append_singleton, assignCyl_append, Set.mem_union,
    Set.mem_inter_iff, mem_assignCyl_iff, List.mem_singleton, forall_eq]
  cases h : α (encPos s) <;> simp
/-- Disjointness of sibling cylinders `encAssign (s ++ [false])` and `encAssign (s ++ [true])`. -/
lemma disjoint_assignCyl_encAssign_append_singleton (s : List Bool) :
    Disjoint (assignCyl (encAssign (s ++ [false]))) (assignCyl (encAssign (s ++ [true]))) := by
  rw [Set.disjoint_left]; intro α hf ht
  rw [encAssign_append_singleton, assignCyl_append, Set.mem_inter_iff,
    mem_assignCyl_iff, mem_assignCyl_iff] at hf ht
  exact Bool.false_ne_true
    ((hf.2 _ (List.mem_singleton_self _)).symm.trans (ht.2 _ (List.mem_singleton_self _)))
/-- Prefix preservation of `encAssign`. -/
lemma isPrefix_encAssign_of_isPrefix {s₁ s₂ : List Bool} (h : s₁ <+: s₂) :
    encAssign s₁ <+: encAssign s₂ := by
  obtain ⟨t, rfl⟩ := h; induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton _ _ ih =>
    rw [← List.append_assoc, encAssign_append_singleton]; exact ih.trans (List.prefix_append _ _)
/-- The paper's computable encoding `E` (`L381`): `E(s̃) = e(s)̃`. -/
def paperEncoding : Encoding where
  gen s := assignToWords (encAssign s)
  measure_eq s := by
    rw [clopenSet_def, biUnion_assignToWords_wordCylinder, fairCoinMeasure_encAssign]
  eq_union_children s := by
    simp only [clopenSet_def, biUnion_assignToWords_wordCylinder]
    exact assignCyl_encAssign_eq_union_children s
  disjoint_children s := by
    simp only [clopenSet_def, biUnion_assignToWords_wordCylinder]
    exact disjoint_assignCyl_encAssign_append_singleton s
/-- Definitional generator formula for `paperEncoding`. -/
lemma paperEncoding_gen_def (s : List Bool) :
    paperEncoding.gen s = assignToWords (encAssign s) := by rfl
/-- `paperEncoding` is a computable encoding. -/
theorem isComputableEncoding_paperEncoding : IsComputableEncoding paperEncoding := by
  rw [isComputableEncoding_def]; exact primrec_assignToWords.to_comp.comp computable_encAssign
/-- `paperEncoding.set s` equals `assignCyl (encAssign s)`. -/
@[simp, grind =] lemma paperEncoding_set_eq_assignCyl (s : List Bool) :
    paperEncoding.set s = assignCyl (encAssign s) := by
  rw [Encoding.set_def, clopenSet_def, paperEncoding_gen_def, biUnion_assignToWords_wordCylinder]
/-- Compatibility of two encoded assignments characterizes prefix comparability. -/
lemma assignConsistent_encAssign_iff {s₁ s₂ : List Bool} :
    AssignConsistent (encAssign s₁) (encAssign s₂) ↔ s₁ <+: s₂ ∨ s₂ <+: s₁ := by
  rw [assignConsistent_iff]; refine ⟨fun hc ↦ ?_, ?_⟩
  · by_contra hnot
    have hdisj := paperEncoding.disjoint_of_disjoint_wordCylinder
      (PiNat.disjoint_wordCylinder_iff.mpr hnot)
    rw [paperEncoding_set_eq_assignCyl, paperEncoding_set_eq_assignCyl] at hdisj
    exact (AssignConsistent.nonempty_inter (isSelfConsistent_encAssign s₁)
      (isSelfConsistent_encAssign s₂) (assignConsistent_iff.mpr hc)).ne_empty hdisj.inter_eq
  · rintro (h | h) pb₁ h₁ pb₂ h₂ hfst
    · exact isSelfConsistent_iff.mp (isSelfConsistent_encAssign s₂) pb₁
        ((isPrefix_encAssign_of_isPrefix h).subset h₁) pb₂ h₂ hfst
    · exact (isSelfConsistent_iff.mp (isSelfConsistent_encAssign s₁) pb₂
        ((isPrefix_encAssign_of_isPrefix h).subset h₂) pb₁ h₁ hfst.symm).symm
/-- **Claim (`\label{E_is_encoding}`, `L383-385`)**: `paperEncoding` preserves measure and
disjointness on basic cylinders. -/
theorem claim_E_is_encoding :
    (∀ s : List Bool, fairCoinMeasure (paperEncoding.set s) = (2 : ℝ≥0∞)⁻¹ ^ s.length) ∧
      ∀ s₁ s₂ : List Bool, Disjoint (PiNat.wordCylinder s₁) (PiNat.wordCylinder s₂) →
        Disjoint (paperEncoding.set s₁) (paperEncoding.set s₂) :=
  ⟨fun s ↦ by rw [Encoding.set_def]; exact paperEncoding.measure_eq s,
    fun _ _ h ↦ paperEncoding.disjoint_of_disjoint_wordCylinder h⟩
end EncAssignAndEncoding

section SeqImagePreimages
/-- Explicit coordinate characterization of `β ∈ paperEncoding.seqImage σ`. -/
lemma mem_paperEncoding_seqImage_iff {σ β : ℕ → Bool} :
    β ∈ paperEncoding.seqImage σ ↔ ∀ n : ℕ, β (encPos (prefixWord σ n)) = σ n := by
  rw [Encoding.mem_seqImage_iff]; refine ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩
  · have hn := (paperEncoding_set_eq_assignCyl (prefixWord σ (n + 1))) ▸ h (n + 1)
    exact mem_assignCyl_iff.mp hn (encPos (prefixWord σ n), σ n)
      (mem_encAssign_iff.mpr ⟨n, by simp, by rw [take_prefixWord σ (Nat.le_succ n)], by simp⟩)
  · rw [paperEncoding_set_eq_assignCyl, mem_assignCyl_iff]; intro pb hpb
    obtain ⟨i, hi, hp, hv⟩ := mem_encAssign_iff.mp hpb; have hlt : i < n := by simpa using hi
    rw [← hp, take_prefixWord σ hlt.le, ← hv]; simpa [getElem_prefixWord σ n i hi] using h i
/-- A finite assignment has a nonempty cylinder iff it is self-consistent. -/
lemma nonempty_assignCyl_iff_isSelfConsistent {a : FiniteAssignment} :
    (assignCyl a).Nonempty ↔ IsSelfConsistent a := by
  refine ⟨fun ⟨α, hα⟩ ↦ isSelfConsistent_iff.mpr fun pb₁ h₁ pb₂ h₂ hfst ↦ ?_, fun ha ↦ ?_⟩
  · exact (mem_assignCyl_iff.mp hα pb₁ h₁).symm.trans
      ((congr_arg α hfst).trans (mem_assignCyl_iff.mp hα pb₂ h₂))
  · have hcc : AssignConsistent a a :=
      assignConsistent_iff.mpr fun pb₁ h₁ pb₂ h₂ ↦ isSelfConsistent_iff.mp ha pb₁ h₁ pb₂ h₂
    simpa using hcc.nonempty_inter ha ha
/-- Every computable sequence `ρ : ℕ → Bool` is encoded by some computable sequence `σ`. -/
theorem exists_computable_preimage_of_computable {ρ : ℕ → Bool} (hρ : Computable ρ) :
    ∃ σ : ℕ → Bool, Computable σ ∧ ρ ∈ paperEncoding.seqImage σ := by
  let pfun : ℕ → List Bool := Nat.rec [] fun _ acc ↦ acc ++ [ρ (encPos acc)]
  have hstep : Computable₂ (fun (_ : ℕ) (nacc : ℕ × List Bool) ↦
      nacc.2 ++ [ρ (encPos nacc.2)]) :=
    Computable₂.mk <| Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hρ.comp (computable_encPos.comp (Computable.snd.comp Computable.snd)))
  have hpfun : Computable pfun :=
    Computable.nat_rec Computable.id (Computable.const ([] : List Bool)) hstep
  let σ : ℕ → Bool := fun n ↦ ρ (encPos (pfun n))
  have hpref : ∀ n : ℕ, prefixWord σ n = pfun n := fun n ↦ by
    induction n with | zero => rw [prefixWord_zero]; rfl | succ n ih => rw [prefixWord_succ, ih]
  exact ⟨σ, hρ.comp (computable_encPos.comp hpfun),
    mem_paperEncoding_seqImage_iff.mpr fun n ↦ by rw [hpref n]⟩
/-- Density witness (`L807`): every nonempty finite-assignment cylinder contains an
eventually-`false` sequence `ρ` in `paperEncoding.seqImage σ` for a computable `σ`. -/
theorem exists_computable_preimage_of_eventually_false {a : FiniteAssignment}
    (ha : (assignCyl a).Nonempty) :
    ∃ ρ σ : ℕ → Bool, ρ ∈ assignCyl a ∧ (∃ N : ℕ, ∀ n ≥ N, ρ n = false) ∧
      Computable σ ∧ ρ ∈ paperEncoding.seqImage σ := by
  have hsnd := nonempty_assignCyl_iff_isSelfConsistent.mp ha
  let ρ : ℕ → Bool := fun p ↦ ((a.find? fun pb ↦ pb.1 == p).map Prod.snd).getD false
  have hfind : Primrec (fun p : ℕ ↦ a.find? fun pb ↦ pb.1 == p) := Primrec.list_find?
    (Primrec.const a) (Primrec₂.mk <| Primrec.beq.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
  have hρ : Computable ρ := Primrec.option_getD.to_comp.comp
    (Computable.option_map hfind.to_comp (Computable.snd.comp Computable.snd).to₂)
    (Computable.const false)
  have hρ_mem : ρ ∈ assignCyl a := mem_assignCyl_iff.mpr fun pb hpb ↦ by
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun r : ℕ × Bool ↦ r.1 == pb.1)).mpr
        ⟨pb, hpb, beq_self_eq_true pb.1⟩)
    have hq_beq := List.find?_some hq
    have hval := isSelfConsistent_iff.mp hsnd q (List.mem_of_find?_eq_some hq) pb hpb
      (beq_iff_eq.mp hq_beq)
    dsimp only [ρ]; rw [hq]; simp [hval]
  have hρ_ev : ∃ N : ℕ, ∀ n ≥ N, ρ n = false := ⟨assignMaxPosSucc a, fun n hn ↦ by
    have hnone : a.find? (fun pb ↦ pb.1 == n) = none := List.find?_eq_none.mpr fun pb hpb ↦ by
      have hlt := lt_assignMaxPosSucc hpb; simp [show pb.1 ≠ n by omega]
    simp [ρ, hnone]⟩
  obtain ⟨σ, hσ, himg⟩ := exists_computable_preimage_of_computable hρ
  exact ⟨ρ, σ, hρ_mem, hρ_ev, hσ, himg⟩
end SeqImagePreimages

section UnivApprox
private def univApproxAux (t : ℕ) (σ : List Bool) : ℕ → ℚ
  | 0 => 0
  | k + 1 => univApproxAux t σ k + (2 : ℚ)⁻¹ ^ (k + 1) * superEnvelope (trimmedBetList k t) σ
private lemma univApproxAux_eq_sum (t : ℕ) (σ : List Bool) :
    ∀ k : ℕ, univApproxAux t σ k =
      ∑ e ∈ Finset.range k, (2 : ℚ)⁻¹ ^ (e + 1) * superEnvelope (trimmedBetList e t) σ
  | 0 => by simp [univApproxAux]
  | k + 1 => by rw [univApproxAux, univApproxAux_eq_sum t σ k, Finset.sum_range_succ]
/-- Stage-`t` computable rational approximation to `optimalCESupermartingale σ`. -/
def univApprox (t : ℕ) (σ : List Bool) : ℚ :=
  ∑ e ∈ Finset.range t, (2 : ℚ)⁻¹ ^ (e + 1) * superEnvelope (trimmedBetList e t) σ
/-- Definitional unfolding of `univApprox`. -/
lemma univApprox_def (t : ℕ) (σ : List Bool) :
    univApprox t σ =
      ∑ e ∈ Finset.range t, (2 : ℚ)⁻¹ ^ (e + 1) * superEnvelope (trimmedBetList e t) σ := by rfl
/-- Stage-`0` value `univApprox 0 σ = 0`. -/
@[simp, grind =] lemma univApprox_zero (σ : List Bool) : univApprox 0 σ = 0 := by simp [univApprox]
/-- Computing `univApprox` is jointly computable in `(t, σ)`. -/
theorem computable₂_univApprox : Computable₂ univApprox := by
  have hterm : Computable₂ (fun (p : ℕ × List Bool) (eq : ℕ × ℚ) ↦
      eq.2 + (2 : ℚ)⁻¹ ^ (eq.1 + 1) * superEnvelope (trimmedBetList eq.1 p.1) p.2) :=
    Computable₂.mk <| (computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (computable_rat_mul.comp (computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
          (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).to_comp)
        (computable_superEnvelope_trimmedBetList.comp
          (((Computable.fst.comp Computable.snd).pair (Computable.fst.comp Computable.fst)).pair
            (Computable.snd.comp Computable.fst))))).of_eq fun _ ↦ rfl
  refine Computable₂.mk <| (Computable.nat_rec (α := ℕ × List Bool) Computable.fst
    (Computable.const (0 : ℚ)) hterm).of_eq fun ⟨t, σ⟩ ↦ ?_
  rw [univApprox_def, ← univApproxAux_eq_sum t σ t]
  suffices ∀ k : ℕ, Nat.rec (0 : ℚ)
      (fun e acc ↦ acc + (2 : ℚ)⁻¹ ^ (e + 1) * superEnvelope (trimmedBetList e t) σ) k =
    univApproxAux t σ k from this t
  intro k; induction k with | zero => rfl | succ _ ih => dsimp only [univApproxAux]; rw [ih]
/-- Every value `univApprox t σ` is nonnegative. -/
lemma univApprox_nonneg (t : ℕ) (σ : List Bool) : 0 ≤ univApprox t σ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (superEnvelope_nonneg _ σ)
/-- For every string `σ`, `t ↦ univApprox t σ` is monotone nondecreasing. -/
theorem monotone_univApprox (σ : List Bool) : Monotone (fun t ↦ univApprox t σ) := fun _ _ hle ↦ by
  dsimp only; rw [univApprox_def, univApprox_def]
  exact (Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
    (monotone_superEnvelope_trimmedBetList e σ hle) (by positivity)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun _ _ _ ↦
      mul_nonneg (by positivity) (superEnvelope_nonneg _ σ))
/-- Stagewise upper bound `(univApprox t σ : ℝ) ≤ optimalCESupermartingale σ`. -/
theorem univApprox_le_optimalCESupermartingale (t : ℕ) (σ : List Bool) :
    (univApprox t σ : ℝ) ≤ optimalCESupermartingale σ := by
  rw [univApprox_def, Rat.cast_sum, optimalCESupermartingale_def]
  refine (Finset.sum_le_sum fun e _ ↦ ?_).trans ((summable_optimalCESupermartingale σ).sum_le_tsum
    (Finset.range t) fun e _ ↦ mul_nonneg (by positivity) (enumCESupermartingale_nonneg e σ))
  push_cast; exact mul_le_mul_of_nonneg_left (le_enumCESupermartingale e t σ) (by positivity)
/-- `univApprox t σ` converges monotonically to `optimalCESupermartingale σ` as `t → ∞`. -/
theorem tendsto_univApprox (σ : List Bool) :
    Filter.Tendsto (fun t ↦ (univApprox t σ : ℝ)) Filter.atTop
      (𝓝 (optimalCESupermartingale σ)) := by
  have hsum : ∀ k : ℕ, Filter.Tendsto (fun t : ℕ ↦ ∑ e ∈ Finset.range k,
      (((2 : ℚ)⁻¹ ^ (e + 1) * superEnvelope (trimmedBetList e t) σ : ℚ) : ℝ)) Filter.atTop
      (𝓝 (∑ e ∈ Finset.range k, (2 : ℝ)⁻¹ ^ (e + 1) * enumCESupermartingale e σ)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (((tendsto_superEnvelope_trimmedBetList k σ).const_mul
        ((2 : ℝ)⁻¹ ^ (k + 1))).congr fun _ ↦ by push_cast; rfl)
  refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun u hu ↦ Filter.Eventually.of_forall fun t ↦
    (univApprox_le_optimalCESupermartingale t σ).trans_lt hu⟩
  rw [optimalCESupermartingale_def] at hl
  obtain ⟨N, hN⟩ := (((summable_optimalCESupermartingale σ).hasSum.tendsto_sum_nat).eventually
    (Ioi_mem_nhds hl)).exists
  filter_upwards [(hsum N).eventually (Ioi_mem_nhds hN), Filter.eventually_ge_atTop N]
    with t ht hNt
  rw [univApprox_def, Rat.cast_sum]
  exact ht.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNt) fun _ _ _ ↦
    Rat.cast_nonneg.mpr (mul_nonneg (by positivity) (superEnvelope_nonneg _ σ)))
/-- Every non-Martin-Löf-random `σ` has some prefix and stage with `H < univApprox t _`. -/
theorem exists_univApprox_gt_of_not_isMartinLofRandom {σ : ℕ → Bool} (hσ : ¬ IsMartinLofRandom σ)
    (H : ℚ) : ∃ n t : ℕ, H < univApprox t (prefixWord σ n) := by
  obtain ⟨n, hn⟩ := succeedsOn_iff_forall_gt.mp
    (succeedsOn_optimalCESupermartingale_of_not_isMartinLofRandom hσ) (H : ℝ)
  obtain ⟨t, ht⟩ := ((tendsto_univApprox (prefixWord σ n)).eventually (Ioi_mem_nhds hn)).exists
  exact ⟨n, t, Rat.cast_lt.mp ht⟩
end UnivApprox

section StageAnchor
private def stageAnchorStep (c acc : List Bool) : List Bool :=
  if encPos acc < c.length then acc ++ [c.getD (encPos acc) false] else acc
/-- Computable anchor string `s` for `c` with `c.length ≤ encPos s` and
`PiNat.wordCylinder c ⊆ paperEncoding.set s` (`L436-438`). -/
def stageAnchor (c : List Bool) : List Bool := (stageAnchorStep c)^[c.length] []
/-- Definitional unfolding of `stageAnchor`. -/
lemma stageAnchor_def (c : List Bool) : stageAnchor c = (fun acc ↦
    if encPos acc < c.length then acc ++ [c.getD (encPos acc) false] else acc)^[c.length] [] := by
  rfl
/-- Computing `stageAnchor` is primitive recursive. -/
theorem primrec_stageAnchor : Primrec stageAnchor := by
  have hlt : Primrec (fun p : List Bool × List Bool ↦ decide (encPos p.2 < p.1.length)) :=
    Primrec.nat_lt.decide.comp (primrec_encPos.comp Primrec.snd)
      (Primrec.list_length.comp Primrec.fst)
  have hget : Primrec (fun p : List Bool × List Bool ↦ p.1.getD (encPos p.2) false) :=
    (Primrec.list_getD false).comp Primrec.fst (primrec_encPos.comp Primrec.snd)
  have hstep : Primrec₂ stageAnchorStep := Primrec₂.mk <|
    (Primrec.cond hlt (Primrec.list_concat.comp Primrec.snd hget) Primrec.snd).of_eq fun p ↦ by
      dsimp only [stageAnchorStep]; by_cases h : encPos p.2 < p.1.length <;> simp [h]
  exact Primrec.nat_iterate Primrec.list_length (Primrec.const ([] : List Bool)) hstep
/-- Computing `stageAnchor` is computable. -/
theorem computable_stageAnchor : Computable stageAnchor := primrec_stageAnchor.to_comp
private lemma stageAnchor_invariant (c : List Bool) (k : ℕ) :
    let acc := (stageAnchorStep c)^[k] []
    (c.length ≤ encPos acc ∨ acc.length = k) ∧ acc.length ≤ k ∧
      (∀ i < acc.length, encPos (acc.take i) < c.length) ∧
      AssignRefines (stringAssign c) (encAssign acc) := by
  induction k with
  | zero =>
    refine ⟨Or.inr rfl, le_rfl, fun _ hi ↦ by simp at hi,
      assignRefines_iff.mpr fun _ hpb ↦ by simp at hpb⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']; rcases ih with ⟨hpos_or_len, hlen, htake, href⟩
    dsimp only [stageAnchorStep]; split_ifs with hlt
    · have hlen_eq : ((stageAnchorStep c)^[k] []).length = k := hpos_or_len.resolve_left (by omega)
      refine ⟨Or.inr (by simp [hlen_eq]), by simp [hlen], fun i hi ↦ ?_,
        assignRefines_iff.mpr fun pb hpb ↦ ?_⟩
      · rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · rw [List.take_append_of_le_length hi'.le]; exact htake i hi'
        · rw [List.take_left]; exact hlt
      · rw [encAssign_append_singleton, List.mem_append, List.mem_singleton] at hpb
        rcases hpb with hp | rfl
        · exact assignRefines_iff.mp href pb hp
        · rw [mem_stringAssign_iff]
          exact ⟨hlt, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
            Option.getD_some]⟩
    · exact ⟨Or.inl (not_lt.mp hlt), hlen.trans (Nat.le_succ k), htake, href⟩
/-- Length upper bound `(stageAnchor c).length ≤ c.length`. -/
lemma length_stageAnchor_le (c : List Bool) : (stageAnchor c).length ≤ c.length :=
  (stageAnchor_invariant c c.length).2.1
/-- The anchor string `stageAnchor c` satisfies `c.length ≤ encPos (stageAnchor c)`. -/
theorem length_le_encPos_stageAnchor (c : List Bool) : c.length ≤ encPos (stageAnchor c) := by
  rcases (stageAnchor_invariant c c.length).1 with h | hlen
  · exact h
  · have hlen' : (stageAnchor c).length = c.length := hlen
    have := Nat.lt_two_pow_self (n := (stageAnchor c).length)
    have := encPos_ge_two_pow_sub_one (stageAnchor c); omega
/-- Every prefix queried by `encAssign (stageAnchor c)` lies below `c.length`. -/
lemma encPos_take_lt_of_lt_length_stageAnchor (c : List Bool) :
    ∀ i < (stageAnchor c).length, encPos ((stageAnchor c).take i) < c.length :=
  (stageAnchor_invariant c c.length).2.2.1
/-- `stringAssign c` refines `encAssign (stageAnchor c)`. -/
lemma assignRefines_stringAssign_encAssign_stageAnchor (c : List Bool) :
    AssignRefines (stringAssign c) (encAssign (stageAnchor c)) :=
  (stageAnchor_invariant c c.length).2.2.2
/-- Cylinder inclusion `PiNat.wordCylinder c ⊆ paperEncoding.set (stageAnchor c)` (`L438`). -/
theorem wordCylinder_subset_paperEncoding_stageAnchor (c : List Bool) :
    PiNat.wordCylinder c ⊆ paperEncoding.set (stageAnchor c) := by
  rw [paperEncoding_set_eq_assignCyl, ← assignCyl_stringAssign c]
  exact (assignRefines_stringAssign_encAssign_stageAnchor c).assignCyl_subset
end StageAnchor

section StageMEnumeration
/-- Raw list of witness words `v` extending `s` with `H < univApprox t v` found in `n` steps. -/
def stageMCands (s : List Bool) (H : ℚ) : ℕ → List (List Bool)
  | 0 => []
  | n + 1 => let v := binaryWordEquiv n.unpair.2
    if s <+: v ∧ H < univApprox n.unpair.1 v then stageMCands s H n ++ [v] else stageMCands s H n
/-- Base case `stageMCands s H 0 = []`. -/
@[simp, grind =] lemma stageMCands_zero (s : List Bool) (H : ℚ) : stageMCands s H 0 = [] := by rfl
/-- Step equation for `stageMCands`. -/
lemma stageMCands_succ (s : List Bool) (H : ℚ) (n : ℕ) :
    stageMCands s H (n + 1) =
      if s <+: binaryWordEquiv n.unpair.2 ∧ H < univApprox n.unpair.1 (binaryWordEquiv n.unpair.2)
      then stageMCands s H n ++ [binaryWordEquiv n.unpair.2] else stageMCands s H n := by rfl
/-- Prefix-free disjoint cylinder cover `M` accumulated in `n` dovetailing steps (`L441-449`). -/
def stageMList (s : List Bool) (H : ℚ) : ℕ → List (List Bool)
  | 0 => []
  | n + 1 => let prev := stageMList s H n; let v := binaryWordEquiv n.unpair.2
    if s <+: v ∧ H < univApprox n.unpair.1 v then prev ++ cylinderDiffList v prev else prev
/-- Base case `stageMList s H 0 = []`. -/
@[simp, grind =] lemma stageMList_zero (s : List Bool) (H : ℚ) : stageMList s H 0 = [] := by rfl
/-- Step equation for `stageMList`. -/
lemma stageMList_succ (s : List Bool) (H : ℚ) (n : ℕ) :
    stageMList s H (n + 1) =
      if s <+: binaryWordEquiv n.unpair.2 ∧ H < univApprox n.unpair.1 (binaryWordEquiv n.unpair.2)
      then stageMList s H n ++ cylinderDiffList (binaryWordEquiv n.unpair.2) (stageMList s H n)
      else stageMList s H n := by rfl
/-- Disjoint chunk of strings newly added to `M` at dovetailing step `n`. -/
def stageMChunk (s : List Bool) (H : ℚ) (n : ℕ) : List (List Bool) :=
  let v := binaryWordEquiv n.unpair.2
  if s <+: v ∧ H < univApprox n.unpair.1 v then cylinderDiffList v (stageMList s H n) else []
/-- Definitional unfolding of `stageMChunk`. -/
lemma stageMChunk_def (s : List Bool) (H : ℚ) (n : ℕ) :
    stageMChunk s H n =
      if s <+: binaryWordEquiv n.unpair.2 ∧ H < univApprox n.unpair.1 (binaryWordEquiv n.unpair.2)
      then cylinderDiffList (binaryWordEquiv n.unpair.2) (stageMList s H n) else [] := by rfl
/-- Step update of `stageMList` in terms of `stageMChunk`. -/
lemma stageMList_succ_eq_append_stageMChunk (s : List Bool) (H : ℚ) (n : ℕ) :
    stageMList s H (n + 1) = stageMList s H n ++ stageMChunk s H n := by
  rw [stageMList_succ, stageMChunk_def]; split_ifs <;> simp
private lemma computable_ratLeDecide : Computable (fun p : ℚ × ℚ ↦ decide (p.1 ≤ p.2)) := by
  obtain ⟨fle, hfle, heq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  exact hfle.of_eq fun p ↦ Bool.eq_iff_iff.mpr
    ((Eq.to_iff (congr_fun heq p)).symm.trans decide_eq_true_iff.symm)
private lemma computable_ratLtDecide : Computable (fun p : ℚ × ℚ ↦ decide (p.1 < p.2)) :=
  (Primrec.not.to_comp.comp (computable_ratLeDecide.comp
    (Computable.snd.pair Computable.fst))).of_eq fun ⟨a, b⟩ ↦ by
      dsimp only
      by_cases h : a < b
      · simp [h, not_le_of_gt h]
      · simp [h, le_of_not_gt h]
private lemma computable_natLtDecide {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun a ↦ decide (f a < g a)) :=
  Primrec.nat_lt.decide.to_comp.comp hf hg
private def stageMCondBool (p : (List Bool × ℚ) × ℕ) : Bool :=
  decide (p.1.1 <+: binaryWordEquiv p.2.unpair.2) &&
    decide (p.1.2 < univApprox p.2.unpair.1 (binaryWordEquiv p.2.unpair.2))
private lemma computable_stageMCondBool : Computable stageMCondBool := by
  let P := (List Bool × ℚ) × ℕ
  have hv : Computable (fun p : P ↦ binaryWordEquiv p.2.unpair.2) :=
    computable_binaryWordEquiv.comp (Computable.snd.comp (Computable.unpair.comp Computable.snd))
  have hpref := List.primrecRel_isPrefix.decide.to_comp.comp (Computable.fst.comp Computable.fst) hv
  have hu := computable₂_univApprox.comp
    (Computable.fst.comp (Computable.unpair.comp Computable.snd)) hv
  have hlt := computable_ratLtDecide.comp ((Computable.snd.comp Computable.fst).pair hu)
  exact (Primrec.and.to_comp.comp hpref hlt).of_eq fun _ ↦ rfl
/-- Computing `stageMList` is computable jointly in `((s, H), n)`. -/
theorem computable_stageMList :
    Computable (fun p : (List Bool × ℚ) × ℕ ↦ stageMList p.1.1 p.1.2 p.2) := by
  let Q := ((List Bool × ℚ) × ℕ) × (ℕ × List (List Bool))
  have hv : Computable (fun q : Q ↦ binaryWordEquiv q.2.1.unpair.2) :=
    computable_binaryWordEquiv.comp
      (Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.snd)))
  have hprev : Computable (fun q : Q ↦ q.2.2) := Computable.snd.comp Computable.snd
  have happ :=
    Primrec.list_append.to_comp.comp hprev (primrec_cylinderDiffList.to_comp.comp hv hprev)
  have hcond : Computable (fun q : Q ↦ stageMCondBool (q.1.1, q.2.1)) :=
    computable_stageMCondBool.comp
      ((Computable.fst.comp Computable.fst).pair (Computable.fst.comp Computable.snd))
  have hstep : Computable₂ (fun (a : (List Bool × ℚ) × ℕ) (b : ℕ × List (List Bool)) ↦
      if a.1.1 <+: binaryWordEquiv b.1.unpair.2 ∧
          a.1.2 < univApprox b.1.unpair.1 (binaryWordEquiv b.1.unpair.2)
      then b.2 ++ cylinderDiffList (binaryWordEquiv b.1.unpair.2) b.2 else b.2) :=
    Computable₂.mk <| (Computable.cond hcond happ hprev).of_eq fun q ↦ by
      by_cases hp : q.1.1.1 <+: binaryWordEquiv q.2.1.unpair.2 ∧
          q.1.1.2 < univApprox q.2.1.unpair.1 (binaryWordEquiv q.2.1.unpair.2) <;>
        simp [stageMCondBool, hp]
  refine (Computable.nat_rec Computable.snd (Computable.const ([] : List (List Bool)))
    hstep).of_eq fun ⟨⟨s, H⟩, n⟩ ↦ ?_
  induction n with | zero => rfl | succ n ih => dsimp only; rw [ih, stageMList_succ]
/-- Computing `stageMChunk` is computable jointly in `((s, H), n)`. -/
theorem computable_stageMChunk :
    Computable (fun p : (List Bool × ℚ) × ℕ ↦ stageMChunk p.1.1 p.1.2 p.2) := by
  have hv : Computable (fun p : (List Bool × ℚ) × ℕ ↦ binaryWordEquiv p.2.unpair.2) :=
    computable_binaryWordEquiv.comp (Computable.snd.comp (Computable.unpair.comp Computable.snd))
  have hdiff := primrec_cylinderDiffList.to_comp.comp hv computable_stageMList
  refine (Computable.cond computable_stageMCondBool hdiff
    (Computable.const ([] : List (List Bool)))).of_eq fun p ↦ ?_
  rw [stageMChunk_def]; by_cases hp : p.1.1 <+: binaryWordEquiv p.2.unpair.2 ∧
      p.1.2 < univApprox p.2.unpair.1 (binaryWordEquiv p.2.unpair.2) <;> simp [stageMCondBool, hp]
/-- Monotonicity of `stageMList` in step count under list prefix order. -/
lemma isPrefix_stageMList_of_le (s : List Bool) (H : ℚ) {m n : ℕ} (h : m ≤ n) :
    stageMList s H m <+: stageMList s H n := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step _ _ ih =>
    rw [stageMList_succ_eq_append_stageMChunk]; exact ih.trans (List.prefix_append _ _)
private lemma stageMList_props (s : List Bool) (H : ℚ) (n : ℕ) :
    (stageMList s H n).Nodup ∧
      InformationTheory.IsPrefixFree {τ : List Bool | τ ∈ stageMList s H n} := by
  induction n with
  | zero => simp [InformationTheory.isPrefixFree_empty]
  | succ n ih =>
    rcases ih with ⟨hnodup, hpf⟩; rw [stageMList_succ]; split_ifs with hc
    · set prev := stageMList s H n; set v := binaryWordEquiv n.unpair.2
      set diff := cylinderDiffList v prev
      have hnot₁ : ∀ ρ ∈ prev, ∀ τ ∈ diff, ¬ ρ <+: τ := fun ρ hρ τ hτ ↦
        (mem_cylinderDiffList_iff.mp hτ).2.2 ρ hρ
      have hnot₂ : ∀ ρ ∈ prev, ∀ τ ∈ diff, ¬ τ <+: ρ := fun ρ hρ τ hτ htp ↦
        hnot₁ ρ hρ τ hτ (htp.eq_of_length_le ((length_mem_cylinderDiffList hτ).symm ▸
          (length_le_maxLenList hρ).trans (le_max_right _ _)) ▸ List.prefix_rfl)
      refine ⟨List.nodup_append.mpr ⟨hnodup, nodup_cylinderDiffList v prev, fun ρ hρ τ hτ heq ↦
        hnot₁ ρ hρ τ hτ (heq ▸ List.prefix_rfl)⟩, fun x hx y hy hxy ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, List.mem_append] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hpf x hx y hy hxy
      · exact False.elim (hnot₁ x hx y hy hxy)
      · exact False.elim (hnot₂ y hy x hx hxy)
      · exact isPrefixFree_cylinderDiffList v prev x hx y hy hxy
    · exact ⟨hnodup, hpf⟩
/-- Every stage list `stageMList s H n` is duplicate-free. -/
lemma nodup_stageMList (s : List Bool) (H : ℚ) (n : ℕ) : (stageMList s H n).Nodup :=
  (stageMList_props s H n).1
/-- Every stage list `stageMList s H n` is prefix-free. -/
theorem isPrefixFree_stageMList (s : List Bool) (H : ℚ) (n : ℕ) :
    InformationTheory.IsPrefixFree {τ : List Bool | τ ∈ stageMList s H n} :=
  (stageMList_props s H n).2
/-- Every word in `stageMList s H n` extends `s`. -/
theorem stageMList_subset_extensions (s : List Bool) (H : ℚ) (n : ℕ) :
    ∀ τ ∈ stageMList s H n, s <+: τ := by
  induction n with | zero => simp | succ n ih =>
    intro τ hτ; rw [stageMList_succ] at hτ; split_ifs at hτ with hc
    · rcases List.mem_append.mp hτ with hprev | hdiff
      · exact ih τ hprev
      · exact hc.1.trans (mem_cylinderDiffList_iff.mp hdiff).2.1
    · exact ih τ hτ
private lemma stageMCands_props (s : List Bool) (H : ℚ) (n : ℕ) :
    ∀ v ∈ stageMCands s H n, (H : ℝ) ≤ optimalCESupermartingale v := by
  induction n with | zero => simp | succ n ih =>
    intro v hv; rw [stageMCands_succ] at hv; split_ifs at hv with hc
    · rcases List.mem_append.mp hv with hprev | hsing
      · exact ih v hprev
      · rw [List.mem_singleton] at hsing; subst hsing
        exact (Rat.cast_lt.mpr hc.2).le.trans (univApprox_le_optimalCESupermartingale _ _)
    · exact ih v hv
/-- The cylinder union over `stageMList s H n` equals that over `stageMCands s H n`. -/
lemma biUnion_stageMList_eq_stageMCands (s : List Bool) (H : ℚ) (n : ℕ) :
    (⋃ τ ∈ stageMList s H n, PiNat.wordCylinder τ) =
      ⋃ v ∈ stageMCands s H n, PiNat.wordCylinder v := by
  induction n with | zero => simp | succ n ih =>
    rw [stageMList_succ, stageMCands_succ]; split_ifs with hc
    · set prev := stageMList s H n; set v := binaryWordEquiv n.unpair.2
      have h1 : (⋃ τ ∈ prev ++ cylinderDiffList v prev, PiNat.wordCylinder τ) =
          (⋃ τ ∈ prev, PiNat.wordCylinder τ) ∪
            (⋃ τ ∈ cylinderDiffList v prev, PiNat.wordCylinder τ) := by
        ext X; simp [or_and_right, exists_or]
      have h2 : (⋃ w ∈ stageMCands s H n ++ [v], PiNat.wordCylinder w) =
          (⋃ w ∈ stageMCands s H n, PiNat.wordCylinder w) ∪ PiNat.wordCylinder v := by
        ext X; simp [or_and_right, exists_or]
      rw [h1, h2, ← wordCylinder_diff_biUnion_eq_cylinderDiffList v prev, ih, Set.union_sdiff_self]
    · exact ih
/-- **Ville measure bound on `M`** (`L689`): for `0 < H`, the fair-coin measure of
`⋃ τ ∈ stageMList s H n, PiNat.wordCylinder τ` is at most `ENNReal.ofReal (1 / (H : ℝ))`. -/
theorem fairCoinMeasure_stageMList_le (s : List Bool) {H : ℚ} (hH : 0 < H) (n : ℕ) :
    fairCoinMeasure (⋃ τ ∈ stageMList s H n, PiNat.wordCylinder τ) ≤
      ENNReal.ofReal (1 / (H : ℝ)) := by
  let S : Set (List Bool) := {v : List Bool | v ∈ stageMCands s H n}
  let M : Set (List Bool) := minimalPrefixes S
  have hM : InformationTheory.IsPrefixFree M := isPrefixFree_minimalPrefixes S
  have hEq : (⋃ τ ∈ stageMList s H n, PiNat.wordCylinder τ) = ⋃ v ∈ M, PiNat.wordCylinder v := by
    rw [biUnion_stageMList_eq_stageMCands]
    simpa [S, M] using (biUnion_minimalPrefixes_wordCylinder S).symm
  rw [hEq, fairCoinMeasure_biUnion_of_isPrefixFree hM]
  have hsup := isCESupermartingale_optimalCESupermartingale.isSupermartingale
  calc ∑' v : M, (2 : ℝ≥0∞)⁻¹ ^ v.1.length
      ≤ ENNReal.ofReal (optimalCESupermartingale [] / (H : ℝ)) :=
        hsup.tsum_ennreal_two_inv_pow_le_of_forall_ge hM (Rat.cast_pos.mpr hH) fun v hv ↦
          stageMCands_props s H n v (minimalPrefixes_subset S hv)
    _ ≤ ENNReal.ofReal (1 / (H : ℝ)) := ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right optimalCESupermartingale_nil_le_one (Rat.cast_nonneg.mpr hH.le))
private lemma exists_prefixWord_univApprox_gt {w : List Bool} {σ : ℕ → Bool}
    (hσ : ¬ IsMartinLofRandom σ) (H : ℚ) :
    ∃ k t : ℕ, w.length ≤ k ∧ H < univApprox t (prefixWord σ k) := by
  let B : ℝ := max (H : ℝ)
    (∑ j ∈ Finset.range w.length, optimalCESupermartingale (prefixWord σ j)) + 1
  obtain ⟨k, hk⟩ := succeedsOn_iff_forall_gt.mp
    (succeedsOn_optimalCESupermartingale_of_not_isMartinLofRandom hσ) B
  have hwk : w.length ≤ k := by
    by_contra hlt
    have hsum := Finset.single_le_sum (fun j _ ↦ optimalCESupermartingale_nonneg (prefixWord σ j))
      (Finset.mem_range.mpr (not_le.mp hlt))
    exact (hsum.trans_lt ((lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)).trans hk)).false
  obtain ⟨t, ht⟩ := ((tendsto_univApprox (prefixWord σ k)).eventually
    (Ioi_mem_nhds ((lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)).trans hk))).exists
  exact ⟨k, t, hwk, Rat.cast_lt.mp ht⟩
private lemma prefixWord_mem_stageMCands_of {s : List Bool} {H : ℚ} {σ : ℕ → Bool} {k t : ℕ}
    (hs : s <+: prefixWord σ k) (hH : H < univApprox t (prefixWord σ k)) :
    prefixWord σ k ∈ stageMCands s H (Nat.pair t (binaryWordEquiv.symm (prefixWord σ k)) + 1) := by
  rw [stageMCands_succ, Nat.unpair_pair, binaryWordEquiv.apply_symm_apply]; dsimp only
  split_ifs with hc
  · simp
  · exact absurd ⟨hs, hH⟩ hc
/-- Any non-Martin-Löf-random `σ ∈ PiNat.wordCylinder s` is covered at some stage `stageMList`. -/
theorem exists_mem_stageMList_of_not_isMartinLofRandom {s : List Bool} {H : ℚ} {σ : ℕ → Bool}
    (hσ_ext : σ ∈ PiNat.wordCylinder s) (hσ : ¬ IsMartinLofRandom σ) :
    ∃ n : ℕ, ∃ τ ∈ stageMList s H n, σ ∈ PiNat.wordCylinder τ := by
  obtain ⟨k, t, hsk, hv_gt⟩ := exists_prefixWord_univApprox_gt (w := s) hσ H
  let m := Nat.pair t (binaryWordEquiv.symm (prefixWord σ k))
  have hσ_in : σ ∈ ⋃ τ ∈ stageMList s H (m + 1), PiNat.wordCylinder τ := by
    rw [biUnion_stageMList_eq_stageMCands]
    exact Set.mem_iUnion₂.mpr ⟨_, prefixWord_mem_stageMCands_of
      (isPrefix_prefixWord_of_mem_wordCylinder hσ_ext hsk) hv_gt,
      prefixWord_self_mem_wordCylinder σ k⟩
  obtain ⟨τ, hτ, hστ⟩ := Set.mem_iUnion₂.mp hσ_in; exact ⟨m + 1, τ, hτ, hστ⟩
/-- When `(2 : ℚ) ^ s.length < H`, `stageMList s H` grows strictly infinitely often. -/
theorem stageMList_strict_grow_of_two_pow_lt {s : List Bool} {H : ℚ}
    (hH : (2 : ℚ) ^ s.length < H) :
    ∀ i : ℕ, ∃ n : ℕ, i < (stageMList s H n).length := by
  have hstep : ∀ n : ℕ, ∃ m > n, (stageMList s H n).length < (stageMList s H m).length := by
    intro n; let L := stageMList s H n; let U : Set (ℕ → Bool) := ⋃ τ ∈ L, PiNat.wordCylinder τ
    have hH_pos : (0 : ℚ) < H := lt_trans (by positivity) hH
    have hmeas_lt : fairCoinMeasure U < fairCoinMeasure (PiNat.wordCylinder s) := by
      have hreal : (1 : ℝ) / (H : ℝ) < (2 : ℝ)⁻¹ ^ s.length := by
        rw [one_div, inv_pow]; exact inv_strictAnti₀ (by positivity) (by exact_mod_cast hH)
      have heq_two : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ s.length) = (2 : ℝ≥0∞)⁻¹ ^ s.length := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat]
      exact ((fairCoinMeasure_stageMList_le s hH_pos n).trans_lt
        (heq_two ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal)).trans_eq
        (fairCoinMeasure_wordCylinder s).symm
    have hdiff_ne : (PiNat.wordCylinder s \ U).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hmeas_lt.not_ge (MeasureTheory.measure_mono hempty)
    rw [wordCylinder_diff_biUnion_eq_cylinderDiffList s L] at hdiff_ne
    obtain ⟨_, hX⟩ := hdiff_ne; obtain ⟨w, hwL, -⟩ := Set.mem_iUnion₂.mp hX
    have hw_disj : ∀ X ∈ PiNat.wordCylinder w, X ∉ U := fun X hXw hXU ↦ by
      obtain ⟨ρ, hρ, hXρ⟩ := Set.mem_iUnion₂.mp hXU
      have hρw : ρ.length ≤ w.length :=
        (length_mem_cylinderDiffList hwL).symm ▸ (length_le_maxLenList hρ).trans (le_max_right _ _)
      exact (mem_cylinderDiffList_iff.mp hwL).2.2 ρ hρ
        (mem_wordCylinder_iff_prefixWord.mp hXw ▸ (mem_wordCylinder_iff_isPrefix hρw).mp hXρ)
    let σ : ℕ → Bool := PiNat.prependWord w (fun _ ↦ false)
    have hσ_comp : Computable σ := by
      have heq : σ = fun k ↦ (w[k]?).getD false := funext fun k ↦ by
        by_cases hk : k < w.length
        · simp [σ, PiNat.prependWord_apply_of_lt hk, hk]
        · simp [σ, PiNat.prependWord_apply_of_le (not_lt.mp hk), not_lt.mp hk]
      rw [heq]; exact Primrec.option_getD.to_comp.comp
        (Primrec.list_getElem?.to_comp.comp (Computable.const w) Computable.id)
        (Computable.const false)
    have hσ_w := PiNat.prependWord_mem_wordCylinder w (fun _ ↦ false)
    obtain ⟨k, t, hwk, hv_gt⟩ :=
      exists_prefixWord_univApprox_gt (w := w) (not_isMartinLofRandom_of_computable hσ_comp) H
    let v := prefixWord σ k; let m := Nat.pair t (binaryWordEquiv.symm v)
    have hv_s : s <+: v :=
      (mem_cylinderDiffList_iff.mp hwL).2.1.trans (isPrefix_prefixWord_of_mem_wordCylinder hσ_w hwk)
    have hnm : n ≤ m := by
      by_contra hmn
      have hσ_in : σ ∈ ⋃ τ ∈ stageMList s H (m + 1), PiNat.wordCylinder τ := by
        rw [biUnion_stageMList_eq_stageMCands]
        exact Set.mem_iUnion₂.mpr
          ⟨_, prefixWord_mem_stageMCands_of hv_s hv_gt, prefixWord_self_mem_wordCylinder σ k⟩
      obtain ⟨τ, hτ, hστ⟩ := Set.mem_iUnion₂.mp hσ_in
      exact hw_disj σ hσ_w (Set.mem_iUnion₂.mpr
        ⟨τ, (isPrefix_stageMList_of_le s H (not_le.mp hmn)).subset hτ, hστ⟩)
    by_cases hσ_m : σ ∈ ⋃ τ ∈ stageMList s H m, PiNat.wordCylinder τ
    · have hne : stageMList s H m ≠ stageMList s H n := fun heq ↦ by
        obtain ⟨τ, hτ, hστ⟩ := Set.mem_iUnion₂.mp hσ_m; dsimp only [U, L] at hw_disj
        exact hw_disj σ hσ_w (Set.mem_iUnion₂.mpr ⟨τ, heq ▸ hτ, hστ⟩)
      obtain ⟨r, hr⟩ := isPrefix_stageMList_of_le s H hnm
      have hr_ne : r ≠ [] := fun hnil ↦ by subst hnil; rw [List.append_nil] at hr; exact hne hr.symm
      have hlen_lt : (stageMList s H n).length < (stageMList s H m).length := by
        have := List.length_pos_iff.mpr hr_ne; rw [← hr, List.length_append]; omega
      exact ⟨m + 1, Nat.lt_succ_of_le hnm,
        hlen_lt.trans_le (isPrefix_stageMList_of_le s H (Nat.le_succ m)).length_le⟩
    · have hdiff_ne' : cylinderDiffList v (stageMList s H m) ≠ [] := by
        have hσ_diff : σ ∈ PiNat.wordCylinder v \ ⋃ τ ∈ stageMList s H m, PiNat.wordCylinder τ :=
          ⟨prefixWord_self_mem_wordCylinder σ k, hσ_m⟩
        rw [wordCylinder_diff_biUnion_eq_cylinderDiffList] at hσ_diff
        obtain ⟨τ, hτ, _⟩ := Set.mem_iUnion₂.mp hσ_diff; exact List.ne_nil_of_mem hτ
      have hlen_lt : (stageMList s H m).length < (stageMList s H (m + 1)).length := by
        rw [stageMList_succ, Nat.unpair_pair, binaryWordEquiv.apply_symm_apply]
        dsimp only at hv_s hv_gt ⊢; split_ifs with hc
        · rw [List.length_append]; have := List.length_pos_iff.mpr hdiff_ne'; omega
        · exact absurd ⟨hv_s, hv_gt⟩ hc
      exact ⟨m + 1, Nat.lt_succ_of_le hnm,
        (isPrefix_stageMList_of_le s H hnm).length_le.trans_lt hlen_lt⟩
  intro i; induction i with
  | zero => obtain ⟨m, _, hm⟩ := hstep 0; exact ⟨m, by simpa using hm⟩
  | succ i ih => obtain ⟨n, hn⟩ := ih; obtain ⟨m, _, hm⟩ := hstep n; exact ⟨m, by omega⟩
/-- Termination witness for `stageMStr` when `(2 : ℚ) ^ s.length < H`. -/
lemma exists_stageMStop (s : List Bool) (H : ℚ) (i : ℕ) :
    ∃ n : ℕ, ((2 : ℚ) ^ s.length < H → i < (stageMList s H n).length) := by
  by_cases hH : (2 : ℚ) ^ s.length < H
  · obtain ⟨n, hn⟩ := stageMList_strict_grow_of_two_pow_lt hH i; exact ⟨n, fun _ ↦ hn⟩
  · exact ⟨0, fun h ↦ absurd h hH⟩
/-- The `i`-th prefix-free string enumerated into `M` (totalized by `[]` when `H ≤ 2 ^ |s|`). -/
def stageMStr (s : List Bool) (H : ℚ) (i : ℕ) : List Bool :=
  (stageMList s H (Nat.find (exists_stageMStop s H i))).getD i []
/-- Definitional unfolding of `stageMStr`. -/
lemma stageMStr_def (s : List Bool) (H : ℚ) (i : ℕ) :
    stageMStr s H i = (stageMList s H (Nat.find (exists_stageMStop s H i))).getD i [] := by rfl
private def stageMStopBool (p : (List Bool × ℚ) × ℕ) (n : ℕ) : Bool :=
  decide (p.1.2 ≤ (2 : ℚ) ^ p.1.1.length) || decide (p.2 < (stageMList p.1.1 p.1.2 n).length)
private lemma stageMStopBool_eq_true_iff (s : List Bool) (H : ℚ) (i n : ℕ) :
    stageMStopBool ((s, H), i) n = true ↔
      ((2 : ℚ) ^ s.length < H → i < (stageMList s H n).length) := by
  simp [stageMStopBool, ← not_lt, imp_iff_not_or]
private lemma computable_stageMStopBool :
    Computable (fun r : ((List Bool × ℚ) × ℕ) × ℕ ↦ stageMStopBool r.1 r.2) := by
  have hpow : Computable (fun r : ((List Bool × ℚ) × ℕ) × ℕ ↦ (2 : ℚ) ^ r.1.1.1.length) :=
    computable_rat_pow.comp (Computable.const (2 : ℚ))
      (Primrec.list_length.comp
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst (α := (List Bool × ℚ) × ℕ))))).to_comp
  have hr1 : Computable (fun r : ((List Bool × ℚ) × ℕ) × ℕ ↦ r.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp (Computable.fst (α := (List Bool × ℚ) × ℕ)))
  have hle := computable_ratLeDecide.comp (hr1.pair hpow)
  have hlen0 : Computable (fun p : (List Bool × ℚ) × ℕ ↦ (stageMList p.1.1 p.1.2 p.2).length) :=
    Primrec.list_length.to_comp.comp computable_stageMList
  have harg : Computable (fun r : ((List Bool × ℚ) × ℕ) × ℕ ↦ (r.1.1, r.2)) :=
    (Computable.fst.comp (Computable.fst (α := (List Bool × ℚ) × ℕ))).pair
      (Computable.snd (α := (List Bool × ℚ) × ℕ))
  have hi : Computable (fun r : ((List Bool × ℚ) × ℕ) × ℕ ↦ r.1.2) :=
    Computable.snd.comp (Computable.fst (α := (List Bool × ℚ) × ℕ))
  exact (Primrec.or.to_comp.comp hle (computable_natLtDecide hi (hlen0.comp harg))).of_eq
    fun r ↦ by rw [stageMStopBool]
private lemma exists_stageMStopBool (p : (List Bool × ℚ) × ℕ) :
    ∃ n : ℕ, stageMStopBool p n = true := by
  obtain ⟨n, hn⟩ := exists_stageMStop p.1.1 p.1.2 p.2
  exact ⟨n, (stageMStopBool_eq_true_iff p.1.1 p.1.2 p.2 n).mpr hn⟩
/-- Computing `stageMStr` is computable jointly in `((s, H), i)`. -/
theorem computable_stageMStr :
    Computable (fun p : (List Bool × ℚ) × ℕ ↦ stageMStr p.1.1 p.1.2 p.2) := by
  have hpred : ComputablePred (fun r : ((List Bool × ℚ) × ℕ) × ℕ ↦
      stageMStopBool r.1 r.2 = true) :=
    ComputablePred.computable_iff.mpr
      ⟨fun r ↦ stageMStopBool r.1 r.2, computable_stageMStopBool, rfl⟩
  have hfind : Computable (fun p : (List Bool × ℚ) × ℕ ↦
      Nat.find (exists_stageMStopBool p)) :=
    Computable.find hpred exists_stageMStopBool
  refine ((Primrec.list_getD ([] : List Bool)).to_comp.comp
    (computable_stageMList.comp (Computable.fst.pair hfind)) Computable.snd).of_eq fun p ↦ ?_
  rw [stageMStr_def]; congr 2
  exact Nat.find_congr' fun {_} ↦ stageMStopBool_eq_true_iff p.1.1 p.1.2 p.2 _
/-- For `i < (stageMList s H n).length`, `stageMStr s H i` equals `(stageMList s H n)[i]`. -/
lemma stageMStr_eq_getElem_stageMList {s : List Bool} {H : ℚ} (hH : (2 : ℚ) ^ s.length < H)
    {i n : ℕ} (hi : i < (stageMList s H n).length) :
    stageMStr s H i = (stageMList s H n)[i] := by
  let m := Nat.find (exists_stageMStop s H i)
  have hm : i < (stageMList s H m).length := Nat.find_spec (exists_stageMStop s H i) hH
  rw [stageMStr_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
  rcases le_total m n with hmn | hnm
  · exact (isPrefix_stageMList_of_le s H hmn).getElem hm
  · exact ((isPrefix_stageMList_of_le s H hnm).getElem hi).symm
/-- Every `stageMStr s H i` belongs to `stageMList s H n` for all sufficiently large `n`. -/
lemma stageMStr_mem_stageMList {s : List Bool} {H : ℚ} (hH : (2 : ℚ) ^ s.length < H) (i : ℕ) :
    ∃ n : ℕ, i < (stageMList s H n).length ∧ stageMStr s H i ∈ stageMList s H n := by
  obtain ⟨n, hn⟩ := stageMList_strict_grow_of_two_pow_lt hH i
  exact ⟨n, hn, stageMStr_eq_getElem_stageMList hH hn ▸ List.getElem_mem hn⟩
/-- Injectivity of `i ↦ stageMStr s H i` when `(2 : ℚ) ^ s.length < H`. -/
theorem stageMStr_injective {s : List Bool} {H : ℚ} (hH : (2 : ℚ) ^ s.length < H) :
    Function.Injective (stageMStr s H) := by
  intro i j hij; obtain ⟨n₁, h₁, _⟩ := stageMStr_mem_stageMList hH i
  obtain ⟨n₂, h₂, _⟩ := stageMStr_mem_stageMList hH j; let n := max n₁ n₂
  have h₁' : i < (stageMList s H n).length :=
    h₁.trans_le (isPrefix_stageMList_of_le s H (le_max_left n₁ n₂)).length_le
  have h₂' : j < (stageMList s H n).length :=
    h₂.trans_le (isPrefix_stageMList_of_le s H (le_max_right n₁ n₂)).length_le
  rw [stageMStr_eq_getElem_stageMList hH h₁', stageMStr_eq_getElem_stageMList hH h₂'] at hij
  exact (nodup_stageMList s H n).getElem_inj_iff.mp hij
/-- The range of `stageMStr s H` is prefix-free when `(2 : ℚ) ^ s.length < H`. -/
theorem stageMStr_isPrefixFree {s : List Bool} {H : ℚ} (hH : (2 : ℚ) ^ s.length < H) :
    InformationTheory.IsPrefixFree (Set.range (stageMStr s H)) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hxy
  obtain ⟨n₁, _, hm₁⟩ := stageMStr_mem_stageMList hH i
  obtain ⟨n₂, _, hm₂⟩ := stageMStr_mem_stageMList hH j
  exact isPrefixFree_stageMList s H (max n₁ n₂) _
    ((isPrefix_stageMList_of_le s H (le_max_left n₁ n₂)).subset hm₁) _
    ((isPrefix_stageMList_of_le s H (le_max_right n₁ n₂)).subset hm₂) hxy
/-- Distinct `stageMStr s H i`, `stageMStr s H j` yield disjoint cylinders. -/
theorem disjoint_wordCylinder_stageMStr {s : List Bool} {H : ℚ} (hH : (2 : ℚ) ^ s.length < H)
    {i j : ℕ} (hne : i ≠ j) :
    Disjoint (PiNat.wordCylinder (stageMStr s H i)) (PiNat.wordCylinder (stageMStr s H j)) := by
  rw [PiNat.disjoint_wordCylinder_iff]; rintro (h | h)
  · exact hne (stageMStr_injective hH (stageMStr_isPrefixFree hH _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h))
  · exact hne (stageMStr_injective hH (stageMStr_isPrefixFree hH _ ⟨j, rfl⟩ _ ⟨i, rfl⟩ h)).symm
/-- Every enumerated string `stageMStr s H i` strictly extends `s` when `2 ^ s.length < H`. -/
theorem stageMStr_strict_ext {s : List Bool} {H : ℚ} (hH : (2 : ℚ) ^ s.length < H) (i : ℕ) :
    s <+: stageMStr s H i ∧ s.length < (stageMStr s H i).length := by
  obtain ⟨n, _, hmem⟩ := stageMStr_mem_stageMList hH i
  suffices ∀ m : ℕ, ∀ τ ∈ stageMList s H m, s <+: τ ∧ s.length < τ.length from
    this n (stageMStr s H i) hmem
  intro m; induction m with | zero => simp | succ m ih =>
    intro τ hτ; rw [stageMList_succ] at hτ; split_ifs at hτ with hc
    · rcases List.mem_append.mp hτ with hprev | hdiff
      · exact ih τ hprev
      · have hnot : binaryWordEquiv m.unpair.2 ≠ s := fun heq ↦ by
          have hsup := isCESupermartingale_optimalCESupermartingale.isSupermartingale
          have hle : optimalCESupermartingale s ≤ (2 : ℝ) ^ s.length :=
            (hsup.le_two_pow_mul_nil s).trans
              (mul_le_of_le_one_right (by positivity) optimalCESupermartingale_nil_le_one)
          have hle' := (univApprox_le_optimalCESupermartingale m.unpair.1 s).trans hle
          have hHr : (2 : ℝ) ^ s.length < (H : ℝ) := by exact_mod_cast hH
          have hgt : (H : ℝ) < (univApprox m.unpair.1 s : ℝ) := Rat.cast_lt.mpr (heq ▸ hc.2)
          linarith
        have hlen_v : s.length < (binaryWordEquiv m.unpair.2).length := by
          obtain ⟨r, hr⟩ := hc.1; rcases r with _ | ⟨_, _⟩
          · exact False.elim (hnot (by simpa using hr.symm))
          · rw [← hr, List.length_append, List.length_cons]; omega
        have hv_tau := (mem_cylinderDiffList_iff.mp hdiff).2.1
        exact ⟨hc.1.trans hv_tau, hlen_v.trans_le hv_tau.length_le⟩
    · exact ih τ hτ
/-- Finite prefix Ville bound for `stageMStr`. -/
theorem fairCoinMeasure_biUnion_stageMStr_le {s : List Bool} {H : ℚ}
    (hH : (2 : ℚ) ^ s.length < H) (k : ℕ) :
    fairCoinMeasure (⋃ i ∈ Finset.range k, PiNat.wordCylinder (stageMStr s H i)) ≤
      ENNReal.ofReal (1 / (H : ℝ)) := by
  obtain ⟨n, hn⟩ := stageMList_strict_grow_of_two_pow_lt hH k
  have hsub : (⋃ i ∈ Finset.range k, PiNat.wordCylinder (stageMStr s H i)) ⊆
      ⋃ τ ∈ stageMList s H n, PiNat.wordCylinder τ := fun X hX ↦ by
    obtain ⟨i, hi, hXi⟩ := Set.mem_iUnion₂.mp hX
    have hik : i < (stageMList s H n).length := (Finset.mem_range.mp hi).trans hn
    exact Set.mem_iUnion₂.mpr ⟨stageMStr s H i,
      (stageMStr_eq_getElem_stageMList hH hik).symm ▸ List.getElem_mem hik, hXi⟩
  exact (MeasureTheory.measure_mono hsub).trans
    (fairCoinMeasure_stageMList_le s (lt_trans (by positivity) hH) n)
/-- Every non-Martin-Löf-random sequence extending `s` is covered by `stageMStr s H i` (`L771-775`).
-/
theorem exists_stageMStr_extends_nonMLR {s : List Bool} {H : ℚ} {σ : ℕ → Bool}
    (hH : (2 : ℚ) ^ s.length < H) (hσ_ext : σ ∈ PiNat.wordCylinder s)
    (hσ : ¬ IsMartinLofRandom σ) :
    ∃ i : ℕ, σ ∈ PiNat.wordCylinder (stageMStr s H i) := by
  obtain ⟨n, τ, hτ, hστ⟩ := exists_mem_stageMList_of_not_isMartinLofRandom (H := H) hσ_ext hσ
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
  exact ⟨i, (stageMStr_eq_getElem_stageMList hH hi).symm ▸ hστ⟩
end StageMEnumeration

end Papers.arxiv_2610_13585
