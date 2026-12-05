module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Florath, "A Lean-Certified Proof of
   $K_8(4, 2) = 23$", arXiv:2606.16688 (v1), https://arxiv.org/abs/2606.16688v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate

/-!
# Explicit Upper Bound $K_8(4, 2) \le 23$

Formalization of the explicit 23-word radius-two covering code in
$\mathrm{Fin}\,4 \to \mathrm{Fin}\,8$ establishing $K_8(4, 2) \le 23$ in Lean with standard
axioms. Rather than running kernel reduction over `Finset.univ` for `Fin 4 → Fin 8`, covering is
verified by a fast Boolean checker over `Fin 8` quadruples bridged back to `hammingDist`,
`TauCeti.coveringRadius`, and `TauCeti.minCoveringCard`.

## Main declarations
* `Papers.arxiv_2606_16688.vec4`: four-coordinate octonary codeword constructor.
* `Papers.arxiv_2606_16688.octonaryFourRadiusTwoWordList`: explicit list of the 23 codewords.
* `Papers.arxiv_2606_16688.octonaryFourRadiusTwoCode`: the corresponding `Finset (Fin 4 → Fin 8)`.
* `Papers.arxiv_2606_16688.octonaryFourRadiusTwoCode_card`,
  `Papers.arxiv_2606_16688.octonaryFourRadiusTwoCode_card_le`,
  `Papers.arxiv_2606_16688.octonaryFourRadiusTwoCode_nonempty`: cardinality and nonemptiness.
* `Papers.arxiv_2606_16688.octonaryFourRadiusTwoCode_covers`: exhaustive radius-two covering over
  `Fin 4 → Fin 8`.
* `Papers.arxiv_2606_16688.coveringRadius_le_of_forall_hammingDist_le`,
  `Papers.arxiv_2606_16688.minCoveringCard_le_card_of_cover`: general bridges to
  `TauCeti.coveringRadius` and `TauCeti.minCoveringCard`.
* `Papers.arxiv_2606_16688.coveringRadius_octonaryFourRadiusTwoCode_le`,
  `Papers.arxiv_2606_16688.minCoveringCard_eight_four_two_le`: `K_8(4, 2) ≤ 23`.

## Source correspondence
* `K8_4_2_exact23_draft.tex`:
  `octonaryFourRadiusTwoWordList`, `octonaryFourRadiusTwoCode`,
  `octonaryFourRadiusTwoCode_card`, `octonaryFourRadiusTwoCode_covers`,
  `coveringRadius_octonaryFourRadiusTwoCode_le`, and `minCoveringCard_eight_four_two_le`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_16688

/-- Constructs a length-`4` octonary word `(a, b, c, d)` as a map `Fin 4 → Fin 8`. -/
def vec4 (a b c d : Fin 8) : Fin 4 → Fin 8
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

/-- Definitional evaluation of `vec4` at coordinate `0`. -/
@[simp] theorem vec4_zero (a b c d : Fin 8) : vec4 a b c d 0 = a := by rfl

/-- Definitional evaluation of `vec4` at coordinate `1`. -/
@[simp] theorem vec4_one (a b c d : Fin 8) : vec4 a b c d 1 = b := by rfl

/-- Definitional evaluation of `vec4` at coordinate `2`. -/
@[simp] theorem vec4_two (a b c d : Fin 8) : vec4 a b c d 2 = c := by rfl

/-- Definitional evaluation of `vec4` at coordinate `3`. -/
@[simp] theorem vec4_three (a b c d : Fin 8) : vec4 a b c d 3 = d := by rfl

/-- Coordinatewise injectivity of `vec4`. -/
theorem vec4_inj {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Fin 8} :
    vec4 a₁ b₁ c₁ d₁ = vec4 a₂ b₂ c₂ d₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-- Explicit list of 23 octonary words of length `4` witnessing the radius-two upper bound. -/
def octonaryFourRadiusTwoWordList : List (Fin 4 → Fin 8) :=
  [ vec4 0 0 0 0, vec4 4 4 6 5, vec4 4 5 7 6, vec4 7 6 0 7
  , vec4 7 7 1 0, vec4 7 0 2 1, vec4 1 1 3 2, vec4 1 2 3 3
  , vec4 6 5 6 4, vec4 6 3 7 5, vec4 6 4 5 6, vec4 5 0 1 7
  , vec4 5 6 2 0, vec4 5 7 0 1, vec4 2 2 3 2, vec4 2 1 4 3
  , vec4 1 2 4 2, vec4 4 3 5 4, vec4 3 5 5 5, vec4 3 4 7 4
  , vec4 3 3 6 6, vec4 0 7 2 7, vec4 0 6 1 1 ]

/-- Definitional expansion of `octonaryFourRadiusTwoWordList`. -/
theorem octonaryFourRadiusTwoWordList_def :
    octonaryFourRadiusTwoWordList =
      [ vec4 0 0 0 0, vec4 4 4 6 5, vec4 4 5 7 6, vec4 7 6 0 7
      , vec4 7 7 1 0, vec4 7 0 2 1, vec4 1 1 3 2, vec4 1 2 3 3
      , vec4 6 5 6 4, vec4 6 3 7 5, vec4 6 4 5 6, vec4 5 0 1 7
      , vec4 5 6 2 0, vec4 5 7 0 1, vec4 2 2 3 2, vec4 2 1 4 3
      , vec4 1 2 4 2, vec4 4 3 5 4, vec4 3 5 5 5, vec4 3 4 7 4
      , vec4 3 3 6 6, vec4 0 7 2 7, vec4 0 6 1 1 ] := by
  rfl

/-- Explicit 23-word radius-two covering code in `Fin 4 → Fin 8`. -/
def octonaryFourRadiusTwoCode : Finset (Fin 4 → Fin 8) :=
  octonaryFourRadiusTwoWordList.toFinset

/-- Definitional expansion of `octonaryFourRadiusTwoCode`. -/
theorem octonaryFourRadiusTwoCode_def :
    octonaryFourRadiusTwoCode = octonaryFourRadiusTwoWordList.toFinset := by
  rfl

/-- Membership characterization for `octonaryFourRadiusTwoCode`. -/
theorem mem_octonaryFourRadiusTwoCode {c : Fin 4 → Fin 8} :
    c ∈ octonaryFourRadiusTwoCode ↔ c ∈ octonaryFourRadiusTwoWordList := by
  rw [octonaryFourRadiusTwoCode_def, List.mem_toFinset]

private def codeTuples : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  [ (0, 0, 0, 0), (4, 4, 6, 5), (4, 5, 7, 6), (7, 6, 0, 7)
  , (7, 7, 1, 0), (7, 0, 2, 1), (1, 1, 3, 2), (1, 2, 3, 3)
  , (6, 5, 6, 4), (6, 3, 7, 5), (6, 4, 5, 6), (5, 0, 1, 7)
  , (5, 6, 2, 0), (5, 7, 0, 1), (2, 2, 3, 2), (2, 1, 4, 3)
  , (1, 2, 4, 2), (4, 3, 5, 4), (3, 5, 5, 5), (3, 4, 7, 4)
  , (3, 3, 6, 6), (0, 7, 2, 7), (0, 6, 1, 1) ]

private def tupleToWord (t : Fin 8 × Fin 8 × Fin 8 × Fin 8) : Fin 4 → Fin 8 :=
  vec4 t.1 t.2.1 t.2.2.1 t.2.2.2

private lemma tupleToWord_injective : Function.Injective tupleToWord := by
  rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := vec4_inj.mp h
  rfl

private lemma octonaryFourRadiusTwoWordList_eq_map :
    octonaryFourRadiusTwoWordList = codeTuples.map tupleToWord :=
  rfl

private lemma codeTuples_nodup : codeTuples.Nodup := by
  decide

/-- The 23 listed octonary codewords are pairwise distinct. -/
theorem octonaryFourRadiusTwoWordList_nodup : octonaryFourRadiusTwoWordList.Nodup := by
  rw [octonaryFourRadiusTwoWordList_eq_map]
  exact codeTuples_nodup.map tupleToWord_injective

/-- The explicit codeword list has length `23`. -/
theorem octonaryFourRadiusTwoWordList_length : octonaryFourRadiusTwoWordList.length = 23 := by
  rw [octonaryFourRadiusTwoWordList_eq_map, List.length_map]
  decide

/-- The explicit octonary covering code has cardinality `23`. -/
theorem octonaryFourRadiusTwoCode_card : octonaryFourRadiusTwoCode.card = 23 := by
  rw [octonaryFourRadiusTwoCode_def,
    List.toFinset_card_of_nodup octonaryFourRadiusTwoWordList_nodup,
    octonaryFourRadiusTwoWordList_length]

/-- The explicit octonary covering code has cardinality at most `23`. -/
theorem octonaryFourRadiusTwoCode_card_le : octonaryFourRadiusTwoCode.card ≤ 23 :=
  octonaryFourRadiusTwoCode_card.le

/-- The explicit octonary covering code is nonempty (in particular, it contains `0000`). -/
theorem octonaryFourRadiusTwoCode_nonempty : octonaryFourRadiusTwoCode.Nonempty := by
  refine ⟨vec4 0 0 0 0, mem_octonaryFourRadiusTwoCode.mpr ?_⟩
  rw [octonaryFourRadiusTwoWordList_def]
  simp

private def allFin8 (p : Fin 8 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7

private lemma allFin8_eq_true_iff {p : Fin 8 → Bool} :
    allFin8 p = true ↔ ∀ a : Fin 8, p a = true := by
  constructor
  · intro h a
    fin_cases a <;> simp_all [allFin8]
  · intro h
    simp [allFin8, h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7]

private def matchAtLeastTwo (b0 b1 b2 b3 : Bool) : Bool :=
  (b0 && (b1 || b2 || b3)) || (b1 && (b2 || b3)) || (b2 && b3)

private def coversAB (a b : Fin 8) : Bool :=
  codeTuples.any (fun t ↦ a == t.1 && b == t.2.1) ||
    allFin8 (fun c ↦ allFin8 (fun d ↦
      codeTuples.any (fun t ↦
        matchAtLeastTwo (a == t.1) (b == t.2.1) (c == t.2.2.1) (d == t.2.2.2))))

private lemma covers_allFin8 : allFin8 (fun a ↦ allFin8 (fun b ↦ coversAB a b)) = true := by
  decide

private lemma hammingDist_eq_sum_four (x y : Fin 4 → Fin 8) :
    hammingDist x y =
      (if x 0 ≠ y 0 then 1 else 0) + (if x 1 ≠ y 1 then 1 else 0) +
        (if x 2 ≠ y 2 then 1 else 0) + (if x 3 ≠ y 3 then 1 else 0) := by
  rw [hammingDist, Finset.card_filter, Fin.sum_univ_four]

private lemma hammingDist_tupleToWord_le_two_of_fst_snd {x : Fin 4 → Fin 8}
    {t : Fin 8 × Fin 8 × Fin 8 × Fin 8} (h0 : x 0 = t.1) (h1 : x 1 = t.2.1) :
    hammingDist x (tupleToWord t) ≤ 2 := by
  rw [hammingDist_eq_sum_four]
  by_cases h2 : x 2 = t.2.2.1 <;> by_cases h3 : x 3 = t.2.2.2 <;>
    simp [tupleToWord, h0, h1, h2, h3]

private lemma hammingDist_tupleToWord_le_two_of_match {x : Fin 4 → Fin 8}
    {t : Fin 8 × Fin 8 × Fin 8 × Fin 8}
    (h : matchAtLeastTwo (x 0 == t.1) (x 1 == t.2.1) (x 2 == t.2.2.1) (x 3 == t.2.2.2) = true) :
    hammingDist x (tupleToWord t) ≤ 2 := by
  rw [hammingDist_eq_sum_four]
  simp only [tupleToWord, vec4_zero, vec4_one, vec4_two, vec4_three]
  by_cases h0 : x 0 = t.1 <;> by_cases h1 : x 1 = t.2.1 <;>
    by_cases h2 : x 2 = t.2.2.1 <;> by_cases h3 : x 3 = t.2.2.2 <;>
    simp_all [matchAtLeastTwo]

/-- Every word in `Fin 4 → Fin 8` lies within Hamming distance `2` of some codeword in
`octonaryFourRadiusTwoCode`. -/
theorem octonaryFourRadiusTwoCode_covers :
    ∀ x : Fin 4 → Fin 8, ∃ c ∈ octonaryFourRadiusTwoCode, hammingDist x c ≤ 2 := by
  intro x
  have hab : coversAB (x 0) (x 1) = true :=
    (allFin8_eq_true_iff.mp ((allFin8_eq_true_iff.mp covers_allFin8) (x 0))) (x 1)
  rw [coversAB, Bool.or_eq_true] at hab
  rcases hab with hpair | hrest
  · obtain ⟨t, ht, hm⟩ := List.any_eq_true.mp hpair
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    refine ⟨tupleToWord t, mem_octonaryFourRadiusTwoCode.mpr ?_,
      hammingDist_tupleToWord_le_two_of_fst_snd hm.1 hm.2⟩
    rw [octonaryFourRadiusTwoWordList_eq_map]
    exact List.mem_map_of_mem ht
  · have hcd : codeTuples.any (fun t ↦
        matchAtLeastTwo (x 0 == t.1) (x 1 == t.2.1) (x 2 == t.2.2.1) (x 3 == t.2.2.2)) = true :=
      (allFin8_eq_true_iff.mp ((allFin8_eq_true_iff.mp hrest) (x 2))) (x 3)
    obtain ⟨t, ht, hm⟩ := List.any_eq_true.mp hcd
    refine ⟨tupleToWord t, mem_octonaryFourRadiusTwoCode.mpr ?_,
      hammingDist_tupleToWord_le_two_of_match hm⟩
    rw [octonaryFourRadiusTwoWordList_eq_map]
    exact List.mem_map_of_mem ht

/-- A nonempty code `C ⊆ ι → α` in which every word is within Hamming distance `r` of some
codeword has covering radius at most `r`. -/
theorem coveringRadius_le_of_forall_hammingDist_le {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] {C : Set (ι → α)} (hC : C.Nonempty) {r : ℕ}
    (hcov : ∀ x : ι → α, ∃ c ∈ C, hammingDist x c ≤ r) :
    TauCeti.coveringRadius C ≤ r := by
  refine (TauCeti.coveringRadius_le_iff hC).mpr fun y ↦ ?_
  obtain ⟨c, hc, hdist⟩ := hcov y
  exact ⟨c, hc, TauCeti.mem_hammingBall.mpr ((hammingDist_comm c y).trans_le hdist)⟩

/-- Any nonempty finite covering code `C ⊆ Fin n → Fin q` of radius `r` upper-bounds
`TauCeti.minCoveringCard q n r` by `C.card`. -/
theorem minCoveringCard_le_card_of_cover {q n r : ℕ} {C : Finset (Fin n → Fin q)}
    (hC : C.Nonempty) (hcov : ∀ x : Fin n → Fin q, ∃ c ∈ C, hammingDist x c ≤ r) :
    TauCeti.minCoveringCard q n r ≤ C.card := by
  have hle := TauCeti.minCoveringCard_le_natCard (q := q) (n := n) (r := r)
    (Finset.coe_nonempty.mpr hC)
    (coveringRadius_le_of_forall_hammingDist_le (Finset.coe_nonempty.mpr hC) hcov)
  simpa [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hle

/-- The explicit 23-word octonary code has covering radius at most `2`. -/
theorem coveringRadius_octonaryFourRadiusTwoCode_le :
    TauCeti.coveringRadius (octonaryFourRadiusTwoCode : Set (Fin 4 → Fin 8)) ≤ 2 :=
  coveringRadius_le_of_forall_hammingDist_le
    (Finset.coe_nonempty.mpr octonaryFourRadiusTwoCode_nonempty)
    octonaryFourRadiusTwoCode_covers

/-- **Upper bound on $K_8(4, 2)$**: `TauCeti.minCoveringCard 8 4 2 ≤ 23`. -/
theorem minCoveringCard_eight_four_two_le : TauCeti.minCoveringCard 8 4 2 ≤ 23 :=
  (minCoveringCard_le_card_of_cover octonaryFourRadiusTwoCode_nonempty
    octonaryFourRadiusTwoCode_covers).trans octonaryFourRadiusTwoCode_card_le

end Papers.arxiv_2606_16688
