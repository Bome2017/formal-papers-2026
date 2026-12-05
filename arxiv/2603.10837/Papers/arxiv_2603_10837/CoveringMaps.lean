module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliann Geraci, Alexander B. Kunin,
   Alexandra Seceleanu, "Adjoints of Morphisms of Neural Codes", arXiv:2603.10837,
   https://arxiv.org/abs/2603.10837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10837.AdjointsCovering
public import Mathlib.Order.Cover

/-!
# Covering Relations and Adjoints of Covering Maps

Formalization of Section 5.3 of `arXiv:2603.10837v1` under standard Lean axioms: covering
relations in `PCode`, the covering map `f_i : C → C^(i)` and covered code `C^(i)`
(`def:excessivecovering`), the explicit formula (`eq:coveringformula`), Remark 5.15,
Proposition 5.14 (`jeffs2019sunflowers` Theorem 3.20), `√[C]{i} ∉ im(f_iᵀ ∘ f_i)`
(`lem:norootinkernel`), `cor:BMFimpliesfree`, the squeeze and collision lemmas
(`lem:squeezeandcollision`) with Erratum #4 on `collisionErratumCode = {∅, {0}}`, and
`IsBMF f_i ↔ IsFreeNeuron C i` (`thm:coveringBMF`).

## Main declarations

* `Covers`, `covers_iff`, `covers_iff_pcode_covBy`: covering relation in `PCode`.
* `coveringTrunk`, `coveringMapRaw`, `coveredCode`, `coveringMap`,
  `coveringMap_apply_of_not_redundant`, `coveringMap_apply_of_isReduced`: covering map & formula.
* `isTrivialNeuron_coveredCode_fst`, `isTrivialNeuron_coveredCode_snd`,
  `image_preimage_nonemptyTrunks_coveredCode`, `trunkNum_coveredCode`,
  `trunkNum_coveredCode_of_isTrivial`, `covers_coveredCode`: Remark 5.15 and Proposition 5.14.
* `coveringMap_adjoint_comp_eq`, `neuronRoot_notMem_range_canonicalAdjoint_comp`,
  `isFreeNeuron_of_isBMF_coveringMap`, `covering_squeeze`, `covering_weak_collision_symm`,
  `covering_strong_collision_symm`, `card_coveredCode_of_not_redundant`, `collisionErratumCode`,
  `not_unoriented_weak_collision`, `isBMF_coveringMap_iff_isFreeNeuron`,
  `isFactor_coveredCode_of_isFreeNeuron`: Lemma 5.16 through Theorem 5.19 and Erratum #4.

## Source correspondence

Corresponds to Section 5.3 (Definition 5.13 through Theorem 5.19) of `arXiv:2603.10837v1`.
-/

public section

namespace Papers.arxiv_2603_10837

open scoped Papers.arxiv_2603_10837

/-! ### Covering relation in PCode -/

/-- `C` covers `D` if `D ≤ C`, `¬ (C ≅ D)`, and any intermediate `E` with `D ≤ E ≤ C` is
isomorphic to `C` or `D`. -/
def Covers {n r : ℕ} (C : NeuralCode n) (D : NeuralCode r) : Prop :=
  CodeLE D C ∧ ¬ CodesIso C D ∧
    ∀ {k : ℕ} (E : NeuralCode k), CodeLE D E → CodeLE E C → CodesIso C E ∨ CodesIso E D

theorem covers_iff {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r} :
    Covers C D ↔ CodeLE D C ∧ ¬ CodesIso C D ∧
      ∀ {k : ℕ} (E : NeuralCode k), CodeLE D E → CodeLE E C → CodesIso C E ∨ CodesIso E D := by
  rw [Covers]

private theorem pcode_lt_iff {r n : ℕ} {D : NeuralCode r} {C : NeuralCode n} :
    (⟦⟨r, D⟩⟧ : PCode) < ⟦⟨n, C⟩⟧ ↔ CodeLE D C ∧ ¬ CodesIso C D := by
  rw [lt_iff_le_and_ne, pcode_le_iff, ne_eq, pcode_mk_eq_iff]
  exact ⟨fun ⟨h, hn⟩ ↦ ⟨h, fun h' ↦ hn h'.symm⟩, fun ⟨h, hn⟩ ↦ ⟨h, fun h' ↦ hn h'.symm⟩⟩

/-- Covering of codes coincides with the order-theoretic covering relation `⋖` in `PCode`. -/
theorem covers_iff_pcode_covBy {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r} :
    Covers C D ↔ (⟦⟨r, D⟩⟧ : PCode) ⋖ ⟦⟨n, C⟩⟧ := by
  rw [covers_iff, covBy_iff_lt_and_eq_or_eq, pcode_lt_iff]; constructor
  · rintro ⟨hle, hni, hmid⟩; refine ⟨⟨hle, hni⟩, fun c hDc hcC ↦ ?_⟩
    obtain ⟨⟨k, E⟩, rfl⟩ := Quotient.exists_rep c
    exact (hmid E (pcode_le_iff.mp hDc) (pcode_le_iff.mp hcC)).elim
      (fun h ↦ Or.inr (pcode_mk_eq_iff.mpr h.symm)) (fun h ↦ Or.inl (pcode_mk_eq_iff.mpr h))
  · rintro ⟨⟨hle, hni⟩, hmid⟩; refine ⟨hle, hni, fun {k} E hDE hEC ↦ ?_⟩
    exact (hmid ⟦⟨k, E⟩⟧ (pcode_le_iff.mpr hDE) (pcode_le_iff.mpr hEC)).elim
      (fun h ↦ Or.inr (pcode_mk_eq_iff.mp h)) (fun h ↦ Or.inl (pcode_mk_eq_iff.mp h).symm)

/-! ### Covering trunks, covered code, and covering map (`def:excessivecovering`) -/

/-- The `j`-th trunk `T_j` (`j : Fin (2 * n)`) defining the `i`-th covering map of `C`. -/
def coveringTrunk {n : ℕ} (C : NeuralCode n) (i : Fin n) (j : Fin (2 * n)) : NeuralCode n :=
  if hj : j.1 < n then
    let j' : Fin n := ⟨j.1, hj⟩
    if simpleTrunk C j' = simpleTrunk C i then ∅ else simpleTrunk C j'
  else
    let j' : Fin n := ⟨j.1 - n, by omega⟩
    if simpleTrunk C j' ∩ simpleTrunk C i = simpleTrunk C i then ∅
    else simpleTrunk C j' ∩ simpleTrunk C i

theorem coveringTrunk_def {n : ℕ} (C : NeuralCode n) (i : Fin n) (j : Fin (2 * n)) :
    coveringTrunk C i j =
      if hj : j.1 < n then
        let j' : Fin n := ⟨j.1, hj⟩
        if simpleTrunk C j' = simpleTrunk C i then ∅ else simpleTrunk C j'
      else
        let j' : Fin n := ⟨j.1 - n, by omega⟩
        if simpleTrunk C j' ∩ simpleTrunk C i = simpleTrunk C i then ∅
        else simpleTrunk C j' ∩ simpleTrunk C i := by rw [coveringTrunk]

theorem coveringTrunk_lt {n : ℕ} (C : NeuralCode n) (i : Fin n) {j : Fin (2 * n)} (hj : j.1 < n) :
    coveringTrunk C i j =
      if simpleTrunk C ⟨j.1, hj⟩ = simpleTrunk C i then ∅ else simpleTrunk C ⟨j.1, hj⟩ := by
  rw [coveringTrunk_def]; simp only [hj, ↓reduceDIte]

theorem coveringTrunk_ge {n : ℕ} (C : NeuralCode n) (i : Fin n) {j : Fin (2 * n)} (hj : n ≤ j.1) :
    coveringTrunk C i j =
      if simpleTrunk C ⟨j.1 - n, by omega⟩ ∩ simpleTrunk C i = simpleTrunk C i then ∅
      else simpleTrunk C ⟨j.1 - n, by omega⟩ ∩ simpleTrunk C i := by
  rw [coveringTrunk_def]; simp only [Nat.not_lt.mpr hj, ↓reduceDIte]

private theorem coveringTrunk_fst {n : ℕ} (C : NeuralCode n) (i k : Fin n) :
    coveringTrunk C i ⟨k.1, by omega⟩ =
      if simpleTrunk C k = simpleTrunk C i then ∅ else simpleTrunk C k :=
  coveringTrunk_lt C i k.2

private theorem coveringTrunk_snd {n : ℕ} (C : NeuralCode n) (i k : Fin n) :
    coveringTrunk C i ⟨n + k.1, by omega⟩ =
      if simpleTrunk C k ∩ simpleTrunk C i = simpleTrunk C i then ∅
      else simpleTrunk C k ∩ simpleTrunk C i := by
  have hsub : (⟨(⟨n + k.1, by omega⟩ : Fin (2 * n)).1 - n, by omega⟩ : Fin n) = k :=
    Fin.ext (Nat.add_sub_cancel_left n k.1)
  rw [coveringTrunk_ge C i (Nat.le_add_right n k.1), hsub]

private theorem coveringTrunk_fst_of_ne {n : ℕ} {C : NeuralCode n} {i k : Fin n}
    (h : simpleTrunk C k ≠ simpleTrunk C i) :
    coveringTrunk C i ⟨k.1, by omega⟩ = simpleTrunk C k := by
  rw [coveringTrunk_fst, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

private theorem coveringTrunk_snd_of_ne {n : ℕ} {C : NeuralCode n} {i k : Fin n}
    (h : simpleTrunk C k ∩ simpleTrunk C i ≠ simpleTrunk C i) :
    coveringTrunk C i ⟨n + k.1, by omega⟩ = simpleTrunk C k ∩ simpleTrunk C i := by
  rw [coveringTrunk_snd, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

private theorem simpleTrunk_subset_iff_mem_neuronRoot {n : ℕ} {C : NeuralCode n} {i j : Fin n} :
    simpleTrunk C i ⊆ simpleTrunk C j ↔ j ∈ neuronRoot C i := by
  rw [neuronRoot_def, mem_codeRoot_iff]
  exact ⟨fun h s hs ↦ (mem_simpleTrunk_iff.mp (h hs)).2,
    fun h s hs ↦ mem_simpleTrunk_iff.mpr ⟨(IsTrunk.simpleTrunk C i).subset hs, h s hs⟩⟩

private theorem fin_two_mul_cases {n : ℕ} (k : Fin (2 * n)) :
    (∃ j : Fin n, k = ⟨j.1, by omega⟩) ∨ (∃ j : Fin n, k = ⟨n + j.1, by omega⟩) := by
  by_cases hk : k.1 < n
  · exact Or.inl ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨k.1 - n, by omega⟩, Fin.ext (by dsimp; omega)⟩

/-- Every `coveringTrunk C i j` is a trunk of `C`. -/
theorem coveringTrunk_isTrunk {n : ℕ} (C : NeuralCode n) (i : Fin n) (j : Fin (2 * n)) :
    IsTrunk C (coveringTrunk C i j) := by
  rcases fin_two_mul_cases j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [coveringTrunk_fst]; split_ifs
    · exact IsTrunk.empty C
    · exact IsTrunk.simpleTrunk C k
  · rw [coveringTrunk_snd]; split_ifs
    · exact IsTrunk.empty C
    · exact (IsTrunk.simpleTrunk C k).inter (IsTrunk.simpleTrunk C i)

theorem coveringTrunk_subset {n : ℕ} (C : NeuralCode n) (i : Fin n) (j : Fin (2 * n)) :
    coveringTrunk C i j ⊆ C := (coveringTrunk_isTrunk C i j).subset

/-- Raw image of `c ⊆ Fin n` under the `i`-th covering map (`Fin (2 * n)`). -/
def coveringMapRaw {n : ℕ} (C : NeuralCode n) (i : Fin n) (c : Finset (Fin n)) :
    Finset (Fin (2 * n)) := Finset.univ.filter (fun j ↦ c ∈ coveringTrunk C i j)

theorem coveringMapRaw_def {n : ℕ} (C : NeuralCode n) (i : Fin n) (c : Finset (Fin n)) :
    coveringMapRaw C i c = Finset.univ.filter (fun j ↦ c ∈ coveringTrunk C i j) := by
  rw [coveringMapRaw]

@[simp] theorem mem_coveringMapRaw_iff {n : ℕ} {C : NeuralCode n} {i : Fin n}
    {c : Finset (Fin n)} {j : Fin (2 * n)} :
    j ∈ coveringMapRaw C i c ↔ c ∈ coveringTrunk C i j := by simp [coveringMapRaw]

/-- The `i`-th covered code `C^(i) = f_i(C) ⊆ 2^[2n]`. -/
def coveredCode {n : ℕ} (C : NeuralCode n) (i : Fin n) : NeuralCode (2 * n) :=
  C.image (coveringMapRaw C i)

theorem coveredCode_def {n : ℕ} (C : NeuralCode n) (i : Fin n) :
    coveredCode C i = C.image (coveringMapRaw C i) := by rw [coveredCode]

@[simp] theorem mem_coveredCode_iff {n : ℕ} {C : NeuralCode n} {i : Fin n}
    {d : Finset (Fin (2 * n))} : d ∈ coveredCode C i ↔ ∃ c ∈ C, coveringMapRaw C i c = d := by
  simp [coveredCode]

/-- The `i`-th covering map `f_i : C → C^(i)`. -/
def coveringMap {n : ℕ} (C : NeuralCode n) (i : Fin n) : CodeMorphism C (coveredCode C i) :=
  CodeMorphism.ofTrunks (coveringTrunk C i) (coveringTrunk_isTrunk C i)
    (fun c hc ↦ mem_coveredCode_iff.mpr ⟨c, hc, coveringMapRaw_def C i c⟩)

theorem coveringMap_def {n : ℕ} (C : NeuralCode n) (i : Fin n) :
    coveringMap C i = CodeMorphism.ofTrunks (coveringTrunk C i) (coveringTrunk_isTrunk C i)
      (fun c hc ↦ mem_coveredCode_iff.mpr ⟨c, hc, coveringMapRaw_def C i c⟩) := by
  rw [coveringMap]

@[simp] theorem coveringMap_apply {n : ℕ} (C : NeuralCode n) (i : Fin n) (c : C) :
    (coveringMap C i c).1 = coveringMapRaw C i c.1 := by
  rw [coveringMap, CodeMorphism.ofTrunks_apply, coveringMapRaw]

/-- Every covering map `f_i : C → C^(i)` is surjective onto `C^(i)`. -/
theorem coveringMap_surjective {n : ℕ} (C : NeuralCode n) (i : Fin n) :
    Function.Surjective (coveringMap C i) := by
  rintro ⟨d, hd⟩; obtain ⟨c, hc, rfl⟩ := mem_coveredCode_iff.mp hd
  exact ⟨⟨c, hc⟩, Subtype.ext (coveringMap_apply C i ⟨c, hc⟩)⟩

theorem coveringMap_preimage_simpleTrunk {n : ℕ} (C : NeuralCode n) (i : Fin n)
    (j : Fin (2 * n)) :
    (coveringMap C i).preimage (simpleTrunk (coveredCode C i) j) = coveringTrunk C i j := by
  ext c; simp only [CodeMorphism.mem_preimage_iff, mem_simpleTrunk_iff, coveringMap_apply,
    mem_coveringMapRaw_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨coveringTrunk_subset C i j h,
    mem_coveredCode_iff.mpr ⟨c, coveringTrunk_subset C i j h, rfl⟩, h⟩⟩

private theorem mem_preimage_trunk_coveringMap_iff {n : ℕ} (C : NeuralCode n) (i : Fin n)
    (τ : Finset (Fin (2 * n))) (c : Finset (Fin n)) :
    c ∈ (coveringMap C i).preimage (trunk (coveredCode C i) τ) ↔
      c ∈ C ∧ ∀ j ∈ τ, c ∈ coveringTrunk C i j := by
  simp only [CodeMorphism.mem_preimage_iff, mem_trunk_iff, coveringMap_apply,
    Finset.subset_iff, mem_coveringMapRaw_iff]
  exact ⟨fun ⟨hc, _, h⟩ ↦ ⟨hc, h⟩, fun ⟨hc, h⟩ ↦ ⟨hc, mem_coveredCode_iff.mpr ⟨c, hc, rfl⟩, h⟩⟩

private theorem simpleTrunk_ne_of_not_redundant {n : ℕ} {C : NeuralCode n} {i j : Fin n}
    (hnr : ¬ IsRedundantNeuron C i) (hne : j ≠ i) : simpleTrunk C j ≠ simpleTrunk C i := fun heq ↦
  hnr (isRedundantNeuron_iff.mpr ⟨{j}, isRedundantTo_iff.mpr
    ⟨Finset.notMem_singleton.mpr hne.symm, by rw [← heq, simpleTrunk_def]⟩⟩)

private theorem mem_coveringMap_fst_iff {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hnr : ¬ IsRedundantNeuron C i) (c : C) (j : Fin n) :
    (⟨j.1, by omega⟩ : Fin (2 * n)) ∈ (coveringMap C i c).1 ↔ j ∈ c.1 ∧ j ≠ i := by
  rw [coveringMap_apply, mem_coveringMapRaw_iff, coveringTrunk_fst C i j]; split_ifs with heq
  · simp only [Finset.notMem_empty, false_iff, not_and, ne_eq, not_not]
    intro _; by_contra hne; exact simpleTrunk_ne_of_not_redundant hnr hne heq
  · rw [mem_simpleTrunk_iff, and_iff_right c.2]
    exact ⟨fun hmem ↦ ⟨hmem, fun hfi ↦ heq (by rw [hfi])⟩, fun ⟨hmem, _⟩ ↦ hmem⟩

private theorem mem_coveringMap_snd_iff {n : ℕ} {C : NeuralCode n} (i : Fin n) (c : C)
    (j : Fin n) :
    (⟨n + j.1, by omega⟩ : Fin (2 * n)) ∈ (coveringMap C i c).1 ↔
      i ∈ c.1 ∧ j ∈ c.1 ∧ simpleTrunk C j ∩ simpleTrunk C i ≠ simpleTrunk C i := by
  rw [coveringMap_apply, mem_coveringMapRaw_iff, coveringTrunk_snd C i j]; split_ifs with heq
  · simp [heq]
  · simp only [Finset.mem_inter, mem_simpleTrunk_iff, ne_eq, heq, not_false_eq_true, and_true,
      c.2, true_and]
    exact and_comm

/-- Explicit coordinate formula for `coveringMap C i c` whenever `i` is not redundant in `C`. -/
theorem coveringMap_apply_of_not_redundant {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hnr : ¬ IsRedundantNeuron C i) (c : C) :
    (∀ (k : ℕ) (hk : k < n), (⟨k, by omega⟩ : Fin (2 * n)) ∈ (coveringMap C i c).1 ↔
        (⟨k, hk⟩ : Fin n) ∈ c.1 ∧ (⟨k, hk⟩ : Fin n) ≠ i) ∧
    (∀ (k : ℕ) (hk : n ≤ k) (hk2 : k < 2 * n), (⟨k, hk2⟩ : Fin (2 * n)) ∈ (coveringMap C i c).1 ↔
        i ∈ c.1 ∧ (⟨k - n, by omega⟩ : Fin n) ∈ c.1 ∧
          simpleTrunk C ⟨k - n, by omega⟩ ∩ simpleTrunk C i ≠ simpleTrunk C i) := by
  refine ⟨fun k hk ↦ mem_coveringMap_fst_iff hnr c ⟨k, hk⟩, fun k hk hk2 ↦ ?_⟩
  have hsub : (⟨n + (⟨k - n, by omega⟩ : Fin n).1, by omega⟩ : Fin (2 * n)) = ⟨k, hk2⟩ :=
    Fin.ext (by dsimp; omega)
  simpa [hsub] using mem_coveringMap_snd_iff i c ⟨k - n, by omega⟩

/-- Explicit coordinate formula for `coveringMap C i c` when `C` is reduced. -/
theorem coveringMap_apply_of_isReduced {n : ℕ} {C : NeuralCode n} (hC : IsReduced C)
    (i : Fin n) (c : C) :
    (∀ (k : ℕ) (hk : k < n), (⟨k, by omega⟩ : Fin (2 * n)) ∈ (coveringMap C i c).1 ↔
        (⟨k, hk⟩ : Fin n) ∈ c.1 ∧ (⟨k, hk⟩ : Fin n) ≠ i) ∧
    (∀ (k : ℕ) (hk : n ≤ k) (hk2 : k < 2 * n), (⟨k, hk2⟩ : Fin (2 * n)) ∈ (coveringMap C i c).1 ↔
        i ∈ c.1 ∧ (⟨k - n, by omega⟩ : Fin n) ∈ c.1 ∧
          simpleTrunk C ⟨k - n, by omega⟩ ∩ simpleTrunk C i ≠ simpleTrunk C i) :=
  coveringMap_apply_of_not_redundant ((isReduced_iff.mp hC).2 i) c

/-! ### Remark 5.15 and Proposition 5.14 (`jeffs2019sunflowers` Theorem 3.20) -/

/-- Neuron `i` is always trivial in `coveredCode C i`. -/
theorem isTrivialNeuron_coveredCode_fst {n : ℕ} (C : NeuralCode n) (i : Fin n) :
    IsTrivialNeuron (coveredCode C i) ⟨i.1, by omega⟩ := by
  rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem]; intro d hd
  obtain ⟨c, _, rfl⟩ := mem_coveredCode_iff.mp (mem_simpleTrunk_iff.mp hd).1
  simpa [mem_coveringMapRaw_iff, coveringTrunk_fst C i i] using (mem_simpleTrunk_iff.mp hd).2

/-- Neuron `n + i` is always trivial in `coveredCode C i`. -/
theorem isTrivialNeuron_coveredCode_snd {n : ℕ} (C : NeuralCode n) (i : Fin n) :
    IsTrivialNeuron (coveredCode C i) ⟨n + i.1, by omega⟩ := by
  rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem]; intro d hd
  obtain ⟨c, _, rfl⟩ := mem_coveredCode_iff.mp (mem_simpleTrunk_iff.mp hd).1
  simpa [mem_coveringMapRaw_iff, coveringTrunk_snd C i i] using (mem_simpleTrunk_iff.mp hd).2

private theorem coveringMap_preimage_ne_simpleTrunk {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hnt : ¬ IsTrivialNeuron C i) (hnr : ¬ IsRedundantNeuron C i)
    {T : NeuralCode (2 * n)} (hTD : IsTrunk (coveredCode C i) T) (hne : T.Nonempty) :
    (coveringMap C i).preimage T ≠ simpleTrunk C i := by
  intro heq; obtain ⟨τ, rfl⟩ := hTD.exists_eq_trunk_of_nonempty hne
  obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr (mt isTrivialNeuron_iff.mpr hnt)
  have hj_lt : ∀ j ∈ τ, ∃ k : Fin n, j = ⟨k.1, by omega⟩ ∧
      simpleTrunk C k ≠ simpleTrunk C i ∧ coveringTrunk C i j = simpleTrunk C k := fun j hj ↦ by
    have hsub : simpleTrunk C i ⊆ coveringTrunk C i j := by
      rw [← heq, ← coveringMap_preimage_simpleTrunk C i j]
      exact (coveringMap C i).preimage_mono fun d hd ↦ mem_simpleTrunk_iff.mpr
        ⟨(IsTrunk.trunk _ τ).subset hd, (mem_trunk_iff.mp hd).2 hj⟩
    have hcm := hsub hc₀
    rcases fin_two_mul_cases j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [coveringTrunk_fst] at hcm; split_ifs at hcm with hEq
      · exact absurd hcm (Finset.notMem_empty _)
      · exact ⟨k, rfl, hEq, coveringTrunk_fst_of_ne hEq⟩
    · rw [coveringTrunk_snd] at hcm; split_ifs at hcm with hEq
      · exact absurd hcm (Finset.notMem_empty _)
      · exact absurd (Finset.Subset.antisymm Finset.inter_subset_right fun x hx ↦
          (coveringTrunk_snd_of_ne hEq ▸ hsub hx)) hEq
  let σ := Finset.univ.filter (fun k : Fin n ↦ (⟨k.1, by omega⟩ : Fin (2 * n)) ∈ τ)
  have hiσ : i ∉ σ := fun hi ↦ by
    obtain ⟨k, hjk, hne_ki, _⟩ := hj_lt ⟨i.1, by omega⟩ (Finset.mem_filter.mp hi).2
    exact hne_ki ((Fin.ext (congrArg Fin.val hjk).symm : k = i) ▸ rfl)
  have hpre : (coveringMap C i).preimage (trunk (coveredCode C i) τ) = trunk C σ := by
    ext c; rw [mem_preimage_trunk_coveringMap_iff, mem_trunk_iff]; constructor
    · rintro ⟨hc, hτ⟩; refine ⟨hc, fun k hk ↦ ?_⟩
      obtain ⟨k', hjk, _, hcov⟩ := hj_lt ⟨k.1, by omega⟩ (Finset.mem_filter.mp hk).2
      have hkk : k' = k := Fin.ext (congrArg Fin.val hjk).symm
      exact (mem_simpleTrunk_iff.mp ((hkk ▸ hcov) ▸ hτ _ (Finset.mem_filter.mp hk).2)).2
    · rintro ⟨hc, hσ⟩; refine ⟨hc, fun j hj ↦ ?_⟩
      obtain ⟨k, rfl, _, hcov⟩ := hj_lt j hj
      exact hcov ▸ mem_simpleTrunk_iff.mpr ⟨hc, hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
  exact hnr (isRedundantNeuron_iff.mpr ⟨σ, isRedundantTo_iff.mpr ⟨hiσ, (hpre ▸ heq).symm⟩⟩)

private theorem exists_preimage_eq_of_mem_nonemptyTrunks {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hnr : ¬ IsRedundantNeuron C i) {S : NeuralCode n}
    (hS : S ∈ (nonemptyTrunks C).erase (simpleTrunk C i)) :
    ∃ T ∈ nonemptyTrunks (coveredCode C i), (coveringMap C i).preimage T = S := by
  rw [Finset.mem_erase, mem_nonemptyTrunks_iff] at hS
  obtain ⟨hne_i, hS_trunk, hS_ne⟩ := hS
  obtain ⟨σ, rfl⟩ := hS_trunk.exists_eq_trunk_of_nonempty hS_ne
  obtain ⟨τ, hpre⟩ : ∃ τ : Finset (Fin (2 * n)),
      (coveringMap C i).preimage (trunk (coveredCode C i) τ) = trunk C σ := by
    by_cases hiσ : i ∈ σ
    · let σ₁ := σ.filter (fun k ↦ simpleTrunk C k ∩ simpleTrunk C i ≠ simpleTrunk C i)
      have hinter : ∀ k, simpleTrunk C k ∩ simpleTrunk C i = simpleTrunk C i →
          simpleTrunk C i ⊆ simpleTrunk C k := fun k h x hx ↦ (Finset.mem_inter.mp (h.symm ▸ hx)).1
      have hσ₁_ne : σ₁.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; apply hne_i
        refine Finset.Subset.antisymm (fun c hc ↦ mem_simpleTrunk_iff.mpr
          ⟨(mem_trunk_iff.mp hc).1, (mem_trunk_iff.mp hc).2 hiσ⟩) fun c hc ↦
          mem_trunk_iff.mpr ⟨(mem_simpleTrunk_iff.mp hc).1, fun k hk ↦ (mem_simpleTrunk_iff.mp
            (hinter k (by_contra fun hne ↦ Finset.notMem_empty k
              (hemp ▸ Finset.mem_filter.mpr ⟨hk, hne⟩)) hc)).2⟩
      refine ⟨σ₁.image (fun k : Fin n ↦ (⟨n + k.1, by omega⟩ : Fin (2 * n))), ?_⟩
      ext c; rw [mem_preimage_trunk_coveringMap_iff, mem_trunk_iff]; constructor
      · rintro ⟨hc, hτ⟩; obtain ⟨k₀, hk₀⟩ := hσ₁_ne
        have hci : i ∈ c := (mem_simpleTrunk_iff.mp (Finset.mem_inter.mp
          (coveringTrunk_snd_of_ne (Finset.mem_filter.mp hk₀).2 ▸
            hτ _ (Finset.mem_image_of_mem _ hk₀))).2).2
        refine ⟨hc, fun k hk ↦ ?_⟩; by_cases hk1 : k ∈ σ₁
        · exact (mem_simpleTrunk_iff.mp (Finset.mem_inter.mp (coveringTrunk_snd_of_ne
            (Finset.mem_filter.mp hk1).2 ▸ hτ _ (Finset.mem_image_of_mem _ hk1))).1).2
        · exact (mem_simpleTrunk_iff.mp (hinter k (by_contra fun hne ↦
            hk1 (Finset.mem_filter.mpr ⟨hk, hne⟩)) (mem_simpleTrunk_iff.mpr ⟨hc, hci⟩))).2
      · rintro ⟨hc, hσ⟩; refine ⟨hc, fun j hj ↦ ?_⟩
        obtain ⟨k, hk1, rfl⟩ := Finset.mem_image.mp hj; have hkf := Finset.mem_filter.mp hk1
        rw [coveringTrunk_snd_of_ne hkf.2, Finset.mem_inter]
        exact ⟨mem_simpleTrunk_iff.mpr ⟨hc, hσ hkf.1⟩, mem_simpleTrunk_iff.mpr ⟨hc, hσ hiσ⟩⟩
    · refine ⟨σ.image (fun k : Fin n ↦ (⟨k.1, by omega⟩ : Fin (2 * n))), ?_⟩
      ext c; rw [mem_preimage_trunk_coveringMap_iff, mem_trunk_iff]; constructor
      · rintro ⟨hc, hτ⟩; refine ⟨hc, fun k hk ↦ ?_⟩
        have hne := simpleTrunk_ne_of_not_redundant hnr (fun h' ↦ hiσ (h' ▸ hk))
        have hkm : c ∈ simpleTrunk C k :=
          coveringTrunk_fst_of_ne hne ▸ hτ _ (Finset.mem_image_of_mem _ hk)
        exact (mem_simpleTrunk_iff.mp hkm).2
      · rintro ⟨hc, hσ⟩; refine ⟨hc, fun j hj ↦ ?_⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        rw [coveringTrunk_fst_of_ne (simpleTrunk_ne_of_not_redundant hnr (fun h' ↦ hiσ (h' ▸ hk)))]
        exact mem_simpleTrunk_iff.mpr ⟨hc, hσ hk⟩
  obtain ⟨c₀, hc₀⟩ := hS_ne
  exact ⟨trunk (coveredCode C i) τ, mem_nonemptyTrunks_iff.mpr ⟨IsTrunk.trunk _ τ,
    ⟨_, (CodeMorphism.mem_preimage_iff.mp (hpre.symm ▸ hc₀)).2⟩⟩, hpre⟩

/-- When `i` is neither trivial nor redundant in `C`, `(coveringMap C i).preimage` maps
`nonemptyTrunks (coveredCode C i)` onto `(nonemptyTrunks C).erase (simpleTrunk C i)`. -/
theorem image_preimage_nonemptyTrunks_coveredCode {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hnt : ¬ IsTrivialNeuron C i) (hnr : ¬ IsRedundantNeuron C i) :
    (nonemptyTrunks (coveredCode C i)).image (coveringMap C i).preimage =
      (nonemptyTrunks C).erase (simpleTrunk C i) := by
  ext S; rw [Finset.mem_image]; constructor
  · rintro ⟨T, hT, rfl⟩; obtain ⟨hTD, d, hdT⟩ := mem_nonemptyTrunks_iff.mp hT
    obtain ⟨c, hc⟩ := coveringMap_surjective C i ⟨d, hTD.subset hdT⟩
    exact Finset.mem_erase.mpr ⟨coveringMap_preimage_ne_simpleTrunk hnt hnr hTD ⟨d, hdT⟩,
      mem_nonemptyTrunks_iff.mpr ⟨(coveringMap C i).preimage_isTrunk' hTD,
        ⟨c.1, CodeMorphism.coe_mem_preimage_iff.mpr (by rw [hc]; exact hdT)⟩⟩⟩
  · exact exists_preimage_eq_of_mem_nonemptyTrunks hnr

/-- Preimage under `coveringMap C i` gives a bijection between `nonemptyTrunks (coveredCode C i)`
and `(nonemptyTrunks C).erase (simpleTrunk C i)` (Jeffs, 2019). -/
theorem preimage_bijOn_nonemptyTrunks_coveredCode {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hnt : ¬ IsTrivialNeuron C i) (hnr : ¬ IsRedundantNeuron C i) :
    Set.BijOn (coveringMap C i).preimage
      (nonemptyTrunks (coveredCode C i) : Set (NeuralCode (2 * n)))
      (((nonemptyTrunks C).erase (simpleTrunk C i) : Finset (NeuralCode n)) :
        Set (NeuralCode n)) := by
  have himg := image_preimage_nonemptyTrunks_coveredCode hnt hnr
  refine ⟨fun T hT ↦ Finset.mem_coe.mpr (himg ▸ Finset.mem_image_of_mem _ hT),
    fun S hS T hT ↦ (coveringMap C i).preimage_surjective_injective (coveringMap_surjective C i)
      (mem_nonemptyTrunks_iff.mp hS).1.subset (mem_nonemptyTrunks_iff.mp hT).1.subset,
    fun S hS ↦ by simpa [← himg] using hS⟩

/-- Trunk number drops by `1` under `coveringMap C i` when `i` is non-trivial and
non-redundant. -/
theorem trunkNum_coveredCode {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hnt : ¬ IsTrivialNeuron C i) (hnr : ¬ IsRedundantNeuron C i) :
    trunkNum (coveredCode C i) = trunkNum C - 1 := by
  have hinj := (preimage_bijOn_nonemptyTrunks_coveredCode hnt hnr).injOn
  have hmem : simpleTrunk C i ∈ nonemptyTrunks C := mem_nonemptyTrunks_iff.mpr
    ⟨IsTrunk.simpleTrunk C i, Finset.nonempty_iff_ne_empty.mpr (mt isTrivialNeuron_iff.mpr hnt)⟩
  rw [trunkNum_def, trunkNum_def, ← Finset.card_image_of_injOn hinj,
    image_preimage_nonemptyTrunks_coveredCode hnt hnr, Finset.card_erase_of_mem hmem]

/-- When `i` is trivial in `C`, the `i`-th covering map is an isomorphism `C ≅ C^(i)`. -/
def coveringMap_codeIso_of_isTrivial {n : ℕ} (C : NeuralCode n) (i : Fin n)
    (hi : IsTrivialNeuron C i) : CodeIso C (coveredCode C i) := by
  have htriv : simpleTrunk C i = ∅ := isTrivialNeuron_iff.mp hi
  have hfilt : ∀ c ∈ C, Finset.univ.filter (fun k : Fin n ↦
      (⟨k.1, by omega⟩ : Fin (2 * n)) ∈ coveringMapRaw C i c) = c := fun c hc ↦ by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_coveringMapRaw_iff,
      coveringTrunk_fst C i k]; split_ifs with heq
    · simp only [Finset.notMem_empty, false_iff]; intro hkc
      exact Finset.notMem_empty _ (htriv ▸ heq ▸ mem_simpleTrunk_iff.mpr ⟨hc, hkc⟩)
    · rw [mem_simpleTrunk_iff, and_iff_right hc]
  have hmem_g : ∀ d ∈ coveredCode C i,
      Finset.univ.filter (fun k : Fin n ↦ (⟨k.1, by omega⟩ : Fin (2 * n)) ∈ d) ∈ C :=
    fun d hd ↦ by obtain ⟨c, hc, rfl⟩ := mem_coveredCode_iff.mp hd; rwa [hfilt c hc]
  let gFun : coveredCode C i → C := fun d ↦
    ⟨Finset.univ.filter (fun k : Fin n ↦ (⟨k.1, by omega⟩ : Fin (2 * n)) ∈ d.1), hmem_g d.1 d.2⟩
  have hg_trunk : ∀ T, IsTrunk C T → IsTrunk (coveredCode C i)
      ((coveredCode C i).filter (fun d ↦ ∃ hd, (gFun ⟨d, hd⟩).1 ∈ T)) := by
    rw [CodeMorphism.isTrunk_preimage_iff_simpleTrunk gFun]; intro k
    have heq : (coveredCode C i).filter (fun d ↦ ∃ hd, (gFun ⟨d, hd⟩).1 ∈ simpleTrunk C k) =
        simpleTrunk (coveredCode C i) ⟨k.1, by omega⟩ := by
      ext d; simp only [Finset.mem_filter, mem_simpleTrunk_iff, gFun, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hd, _, _, hkd⟩ ↦ ⟨hd, hkd⟩, fun ⟨hd, hkd⟩ ↦ ⟨hd, hd, hmem_g d hd, hkd⟩⟩
    exact heq ▸ IsTrunk.simpleTrunk (coveredCode C i) ⟨k.1, by omega⟩
  refine ⟨coveringMap C i, ⟨gFun, hg_trunk⟩, fun c ↦ Subtype.ext ?_, fun d ↦ Subtype.ext ?_⟩
  · simp only [gFun, coveringMap_apply]; exact hfilt c.1 c.2
  · obtain ⟨c, hc, hcd⟩ := mem_coveredCode_iff.mp d.2
    rw [coveringMap_apply, show (gFun d).1 = c from by simp only [gFun, ← hcd]; exact hfilt c hc,
      hcd]

/-- When `i` is trivial in `C`, `coveredCode C i` preserves trunk number and cardinality. -/
theorem trunkNum_coveredCode_of_isTrivial {n : ℕ} (C : NeuralCode n) (i : Fin n)
    (hi : IsTrivialNeuron C i) :
    trunkNum (coveredCode C i) = trunkNum C ∧ (coveredCode C i).card = C.card :=
  ⟨(trunkNum_eq_of_codeIso (coveringMap_codeIso_of_isTrivial C i hi)).symm,
    (coveringMap_codeIso_of_isTrivial C i hi).card_eq.symm⟩

private theorem codesIso_of_surjective_of_trunkNum_eq {n r : ℕ} {C : NeuralCode n}
    {D : NeuralCode r} (f : CodeMorphism C D) (hf : Function.Surjective f)
    (hcard : trunkNum C = trunkNum D) : CodesIso C D := by
  classical
  rw [trunkNum_def, trunkNum_def] at hcard
  have himg_eq : (nonemptyTrunks D).image f.preimage = nonemptyTrunks C :=
    Finset.eq_of_subset_of_card_le (fun S hS ↦ by
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨hDT, d, hdT⟩ := mem_nonemptyTrunks_iff.mp hT
      obtain ⟨c, hc⟩ := hf ⟨d, hDT.subset hdT⟩
      exact mem_nonemptyTrunks_iff.mpr ⟨f.preimage_isTrunk' hDT,
        ⟨c.1, CodeMorphism.coe_mem_preimage_iff.mpr (by rw [hc]; exact hdT)⟩⟩) (by
      rw [Finset.card_image_of_injOn fun _ hS _ hT ↦ f.preimage_surjective_injective hf
        (mem_nonemptyTrunks_iff.mp hS).1.subset (mem_nonemptyTrunks_iff.mp hT).1.subset]
      exact le_of_eq hcard)
  have hinj : Function.Injective f := fun c₁ c₂ hfc ↦ by
    have hsub : ∀ a b : C, f a = f b → a.1 ⊆ b.1 := fun a b hab ↦ by
      have hsa : trunk C a.1 ∈ nonemptyTrunks C := mem_nonemptyTrunks_iff.mpr
        ⟨IsTrunk.trunk C a.1, ⟨a.1, mem_trunk_iff.mpr ⟨a.2, Finset.Subset.rfl⟩⟩⟩
      obtain ⟨T, _, hT⟩ := Finset.mem_image.mp (himg_eq ▸ hsa)
      have hm : b.1 ∈ f.preimage T := CodeMorphism.coe_mem_preimage_iff.mpr
        (hab ▸ CodeMorphism.coe_mem_preimage_iff.mp (hT ▸ mem_trunk_iff.mpr ⟨a.2, le_rfl⟩))
      exact (mem_trunk_iff.mp (hT ▸ hm)).2
    exact Subtype.ext (Finset.Subset.antisymm (hsub c₁ c₂ hfc) (hsub c₂ c₁ hfc.symm))
  let e : C ≃ D := Equiv.ofBijective f ⟨hinj, hf⟩
  have hg_trunk : ∀ S : NeuralCode n, IsTrunk C S →
      IsTrunk D (D.filter (fun d ↦ ∃ hd : d ∈ D, (e.symm ⟨d, hd⟩).1 ∈ S)) := fun S hS ↦ by
    by_cases hne : S.Nonempty
    · obtain ⟨T, hT, hTS⟩ := Finset.mem_image.mp (himg_eq ▸ mem_nonemptyTrunks_iff.mpr ⟨hS, hne⟩)
      have hTD : IsTrunk D T := (mem_nonemptyTrunks_iff.mp hT).1
      have he : ∀ d : D, (f (e.symm d)).1 = d.1 :=
        fun d ↦ congrArg Subtype.val (e.apply_symm_apply d)
      have heq : D.filter (fun d ↦ ∃ hd : d ∈ D, (e.symm ⟨d, hd⟩).1 ∈ S) = T := by
        ext d; simp only [Finset.mem_filter, ← hTS, CodeMorphism.coe_mem_preimage_iff]
        exact ⟨fun ⟨hd, _, h⟩ ↦ by rwa [he ⟨d, hd⟩] at h,
          fun hdT ↦ ⟨hTD.subset hdT, hTD.subset hdT, by rw [he ⟨d, hTD.subset hdT⟩]; exact hdT⟩⟩
      exact heq ▸ hTD
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp [IsTrunk.empty]
  exact codesIso_iff.mpr ⟨⟨f, ⟨e.symm, hg_trunk⟩, e.symm_apply_apply, e.apply_symm_apply⟩⟩

/-- If `C` is reduced, then `C` covers `coveredCode C i` in `PCode` for every `i` (Jeffs, 2019). -/
theorem covers_coveredCode {n : ℕ} {C : NeuralCode n} (hC : IsReduced C) (i : Fin n) :
    Covers C (coveredCode C i) := by
  have hnt := (isReduced_iff.mp hC).1 i; have hnr := (isReduced_iff.mp hC).2 i
  have htr_pos : 1 ≤ trunkNum C := by
    rw [trunkNum_def, Finset.one_le_card]
    exact ⟨simpleTrunk C i, mem_nonemptyTrunks_iff.mpr ⟨IsTrunk.simpleTrunk C i,
      Finset.nonempty_iff_ne_empty.mpr (mt isTrivialNeuron_iff.mpr hnt)⟩⟩
  have hdrop : trunkNum (coveredCode C i) = trunkNum C - 1 := trunkNum_coveredCode hnt hnr
  refine covers_iff.mpr ⟨codeLE_iff.mpr ⟨coveringMap C i, coveringMap_surjective C i⟩,
    fun hiso ↦ ?_, fun {k} E hDE hEC ↦ ?_⟩
  · have hEq := trunkNum_eq_of_codeIso (codesIso_iff.mp hiso).some; omega
  · obtain ⟨g, hg⟩ := codeLE_iff.mp hDE; obtain ⟨h, hh⟩ := codeLE_iff.mp hEC
    have hle1 := trunkNum_le_of_surjective g hg; have hle2 := trunkNum_le_of_surjective h hh
    rcases (by omega : trunkNum E = trunkNum C ∨ trunkNum E = trunkNum (coveredCode C i)) with
      hCE | hED
    · exact Or.inl (codesIso_of_surjective_of_trunkNum_eq h hh hCE.symm)
    · exact Or.inr (codesIso_of_surjective_of_trunkNum_eq g hg hED)

/-! ### Lemma 5.16 (`lem:norootinkernel`) and Corollary 5.17 (`cor:BMFimpliesfree`) -/

/-- Explicit formula for `canonicalAdjoint (coveringMap C i) (coveringMap C i c)` when `i` is
not redundant in `C`. -/
theorem coveringMap_adjoint_comp_eq {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hnr : ¬ IsRedundantNeuron C i) (c : C) :
    canonicalAdjoint (coveringMap C i) (coveringMap C i c) =
      c.1.erase i ∪
        (c.1.filter (fun j ↦ i ∈ c.1 ∧
          simpleTrunk C j ∩ simpleTrunk C i ≠ simpleTrunk C i)).biUnion
          (fun j ↦ relRoot C {i, j}) := by
  have hinter : ∀ j : Fin n, simpleTrunk C j ∩ simpleTrunk C i = trunk C {i, j} := fun j ↦ by
    rw [simpleTrunk_def, simpleTrunk_def, ← trunk_union]; congr 1; ext x; simp [or_comm]
  ext x; rw [canonicalAdjoint_def, Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase,
    Finset.mem_biUnion]; constructor
  · rintro ⟨k, hk, hxk⟩; rw [coveringMap_preimage_simpleTrunk] at hxk
    rcases fin_two_mul_cases k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hmem := (mem_coveringMap_fst_iff hnr c j).mp hk
      rw [coveringTrunk_fst_of_ne (simpleTrunk_ne_of_not_redundant hnr hmem.2)] at hxk
      have hxk_root : x ∈ neuronRoot C j := (neuronRoot_def C j).symm ▸ hxk
      have hxc : x ∈ c.1 := (mem_codeRoot_iff.mp hxk) c.1 (mem_simpleTrunk_iff.mpr ⟨c.2, hmem.1⟩)
      by_cases hxi : x = i
      · have hsub2 := simpleTrunk_subset_iff_mem_neuronRoot.mpr (hxi ▸ hxk_root)
        refine Or.inr ⟨j, Finset.mem_filter.mpr ⟨hmem.1, hxi ▸ hxc, fun heq ↦
          simpleTrunk_ne_of_not_redundant hnr hmem.2 (Finset.Subset.antisymm hsub2 fun s hs ↦
            (Finset.mem_inter.mp (heq.symm ▸ hs)).1)⟩, ?_⟩
        rwa [relRoot_def, ← hinter, Finset.inter_eq_left.mpr hsub2]
      · exact Or.inl ⟨hxi, hxc⟩
    · have hmem := (mem_coveringMap_snd_iff i c j).mp hk
      rw [coveringTrunk_snd_of_ne hmem.2.2, hinter] at hxk
      exact Or.inr ⟨j, Finset.mem_filter.mpr ⟨hmem.2.1, hmem.1, hmem.2.2⟩,
        (relRoot_def C {i, j}).symm ▸ hxk⟩
  · rintro (⟨hxi, hxc⟩ | ⟨j, hjf, hxj⟩)
    · refine ⟨⟨x.1, by omega⟩, (mem_coveringMap_fst_iff hnr c x).mpr ⟨hxc, hxi⟩, ?_⟩
      rw [coveringMap_preimage_simpleTrunk,
        coveringTrunk_fst_of_ne (simpleTrunk_ne_of_not_redundant hnr hxi)]
      exact mem_codeRoot_iff.mpr fun s hs ↦ (mem_simpleTrunk_iff.mp hs).2
    · rw [Finset.mem_filter] at hjf
      refine ⟨⟨n + j.1, by omega⟩, (mem_coveringMap_snd_iff i c j).mpr ⟨hjf.2.1, hjf.1, hjf.2.2⟩,
        ?_⟩
      rw [coveringMap_preimage_simpleTrunk, coveringTrunk_snd_of_ne hjf.2.2, hinter, ← relRoot_def]
      exact hxj

private theorem mem_neuronRoot_self {n : ℕ} (C : NeuralCode n) (i : Fin n) :
    i ∈ neuronRoot C i := by
  rw [neuronRoot_def, mem_codeRoot_iff]; exact fun _ hσ ↦ (mem_simpleTrunk_iff.mp hσ).2

/-- If `i` is not redundant in `C`, then `√[C]{i} ∉ im(f_iᵀ ∘ f_i)`. -/
theorem neuronRoot_notMem_range_canonicalAdjoint_comp {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hnr : ¬ IsRedundantNeuron C i) (c : C) :
    canonicalAdjoint (coveringMap C i) (coveringMap C i c) ≠ neuronRoot C i := by
  intro heq
  have hi_mem : i ∈ canonicalAdjoint (coveringMap C i) (coveringMap C i c) :=
    heq ▸ mem_neuronRoot_self C i
  rw [coveringMap_adjoint_comp_eq hnr c, Finset.mem_union] at hi_mem
  rcases hi_mem with hi_erase | hi_union
  · exact (Finset.mem_erase.mp hi_erase).1 rfl
  · rw [Finset.mem_biUnion] at hi_union; obtain ⟨j, hjf, _⟩ := hi_union
    rw [Finset.mem_filter] at hjf
    have hssub := (simpleTrunk_inter_ne_iff_neuronRoot_ssubset C i j).mp
      (Finset.inter_comm (simpleTrunk C i) (simpleTrunk C j) ▸ hjf.2.2)
    have hsub : relRoot C {i, j} ⊆ neuronRoot C i := fun x hx ↦ by
      rw [← heq, coveringMap_adjoint_comp_eq hnr c, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr ⟨j, Finset.mem_filter.mpr hjf, hx⟩
    exact absurd (lt_of_lt_of_le hssub hsub) (lt_irrefl _)

/-- If `coveringMap C i` is a BMF, then `i` is free in `C` (proved unconditionally). -/
theorem isFreeNeuron_of_isBMF_coveringMap {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hf : IsBMF (coveringMap C i)) : IsFreeNeuron C i := by
  rw [isFreeNeuron_iff]; intro hmem
  have hi_mem : i ∈ canonicalAdjoint (coveringMap C i)
      (coveringMap C i ⟨neuronRoot C i, hmem⟩) :=
    (isBMF_iff.mp hf).2 ⟨neuronRoot C i, hmem⟩ ▸ mem_neuronRoot_self C i
  rw [canonicalAdjoint_def, Finset.mem_biUnion] at hi_mem; obtain ⟨k, hk, hik⟩ := hi_mem
  rw [coveringMap_preimage_simpleTrunk] at hik
  have hck : neuronRoot C i ∈ coveringTrunk C i k :=
    mem_coveringMapRaw_iff.mp (coveringMap_apply C i ⟨neuronRoot C i, hmem⟩ ▸ hk)
  rcases fin_two_mul_cases k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [coveringTrunk_fst C i j] at hck hik; split_ifs at hck with heq
    · exact Finset.notMem_empty _ hck
    · exact heq (Finset.Subset.antisymm (simpleTrunk_subset_iff_mem_neuronRoot.mpr (by
        simpa [neuronRoot_def, ite_eq_right_iff.mpr fun h ↦ absurd h heq] using hik))
        (simpleTrunk_subset_iff_mem_neuronRoot.mpr (mem_simpleTrunk_iff.mp hck).2))
  · rw [coveringTrunk_snd C i j] at hck; split_ifs at hck with heq
    · exact Finset.notMem_empty _ hck
    · exact heq (Finset.inter_eq_right.mpr (simpleTrunk_subset_iff_mem_neuronRoot.mpr
        (mem_simpleTrunk_iff.mp (Finset.mem_inter.mp hck).1).2))

/-! ### Lemma 5.18 (`lem:squeezeandcollision`) and Erratum #4 -/

/-- Squeeze property: `c \ {i} ⊆ f_iᵀ(f_i(c)) ⊆ c` whenever `i` is not redundant in `C`. -/
theorem covering_squeeze {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hnr : ¬ IsRedundantNeuron C i) (c : C) :
    c.1.erase i ⊆ canonicalAdjoint (coveringMap C i) (coveringMap C i c) ∧
      canonicalAdjoint (coveringMap C i) (coveringMap C i c) ⊆ c.1 := by
  rw [coveringMap_adjoint_comp_eq hnr c]
  refine ⟨Finset.subset_union_left, Finset.union_subset (Finset.erase_subset i c.1) ?_⟩
  rw [Finset.biUnion_subset_iff_forall_subset]; intro j hj x hx; rw [Finset.mem_filter] at hj
  refine (mem_codeRoot_iff.mp (relRoot_def C {i, j} ▸ hx)) c.1 (mem_trunk_iff.mpr ⟨c.2, ?_⟩)
  intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyj
  · exact hj.2.1
  · exact (Finset.mem_singleton.mp hyj).symm ▸ hj.1

/-- Weak collision property (symmetric): distinct codewords colliding under `coveringMap C i`
differ only at neuron `i`. -/
theorem covering_weak_collision_symm {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hnr : ¬ IsRedundantNeuron C i) {σ τ : C} (hne : σ ≠ τ)
    (heq : coveringMap C i σ = coveringMap C i τ) :
    (i ∉ σ.1 ∧ τ.1 = insert i σ.1) ∨ (i ∉ τ.1 ∧ σ.1 = insert i τ.1) := by
  have herase : σ.1.erase i = τ.1.erase i := by
    ext j; by_cases hji : j = i
    · subst hji; simp
    · have hmem : (⟨j.1, by omega⟩ : Fin (2 * n)) ∈ (coveringMap C i σ).1 ↔
          (⟨j.1, by omega⟩ : Fin (2 * n)) ∈ (coveringMap C i τ).1 := by rw [heq]
      rw [mem_coveringMap_fst_iff hnr σ j, mem_coveringMap_fst_iff hnr τ j] at hmem
      simpa [Finset.mem_erase, hji] using hmem
  by_cases hiσ : i ∈ σ.1 <;> by_cases hiτ : i ∈ τ.1
  · exact absurd (Subtype.ext (by rw [← Finset.insert_erase hiσ, herase, Finset.insert_erase hiτ]))
      hne
  · exact Or.inr ⟨hiτ, by rw [← Finset.insert_erase hiσ, herase, Finset.erase_eq_of_notMem hiτ]⟩
  · exact Or.inl ⟨hiσ, by rw [← Finset.insert_erase hiτ, ← herase, Finset.erase_eq_of_notMem hiσ]⟩
  · exact absurd (Subtype.ext (by
      rw [← Finset.erase_eq_of_notMem hiσ, herase, Finset.erase_eq_of_notMem hiτ])) hne

private theorem coveringMap_eq_of_eq_neuronRoot_erase {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hnr : ¬ IsRedundantNeuron C i) {a b : C}
    (ha : a.1 = (neuronRoot C i).erase i) (hb : b.1 = neuronRoot C i) :
    coveringMap C i a = coveringMap C i b := by
  ext k; rcases fin_two_mul_cases k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [mem_coveringMap_fst_iff hnr a j, mem_coveringMap_fst_iff hnr b j, ha, hb, Finset.mem_erase]
    tauto
  · rw [mem_coveringMap_snd_iff i a j, mem_coveringMap_snd_iff i b j, ha, hb]
    exact ⟨fun ⟨hi, _⟩ ↦ absurd hi (Finset.notMem_erase i _), fun ⟨_, hj, hne⟩ ↦ absurd
      (Finset.inter_eq_right.mpr (simpleTrunk_subset_iff_mem_neuronRoot.mpr hj)) hne⟩

private theorem eq_neuronRoot_of_coveringMap_collision {n : ℕ} {C : NeuralCode n} {i : Fin n}
    {a b : C} (heq : coveringMap C i a = coveringMap C i b)
    (hia : i ∉ a.1) (hb : b.1 = insert i a.1) :
    a.1 = (neuronRoot C i).erase i ∧ b.1 = neuronRoot C i := by
  have hb_root : b.1 = neuronRoot C i := by
    refine Finset.Subset.antisymm (fun j hj ↦ ?_) (fun j hj ↦
      (mem_codeRoot_iff.mp (neuronRoot_def C i ▸ hj)) b.1
        (mem_simpleTrunk_iff.mpr ⟨b.2, hb ▸ Finset.mem_insert_self i a.1⟩))
    by_cases hji : j = i
    · exact hji ▸ mem_neuronRoot_self C i
    · have hnot_a : (⟨n + j.1, by omega⟩ : Fin (2 * n)) ∉ (coveringMap C i a).1 := by
        rw [mem_coveringMap_snd_iff i a j]; exact fun ⟨hi, _⟩ ↦ hia hi
      rw [heq, mem_coveringMap_snd_iff i b j] at hnot_a
      exact simpleTrunk_subset_iff_mem_neuronRoot.mp fun s hs ↦
        (Finset.mem_inter.mp ((by_contra fun hne ↦
          hnot_a ⟨hb ▸ Finset.mem_insert_self i a.1, hj, hne⟩ :
            simpleTrunk C j ∩ simpleTrunk C i = simpleTrunk C i).symm ▸ hs)).1
  exact ⟨by rw [← hb_root, hb, Finset.erase_insert hia], hb_root⟩

/-- Strong collision property (symmetric): distinct codewords collide under `coveringMap C i` iff
they form `{√[C]{i} \ {i}, √[C]{i}}`. -/
theorem covering_strong_collision_symm {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hnr : ¬ IsRedundantNeuron C i) {σ τ : C} (hne : σ ≠ τ) :
    coveringMap C i σ = coveringMap C i τ ↔
      (σ.1 = (neuronRoot C i).erase i ∧ τ.1 = neuronRoot C i) ∨
        (τ.1 = (neuronRoot C i).erase i ∧ σ.1 = neuronRoot C i) := by
  constructor
  · intro heq; rcases covering_weak_collision_symm hnr hne heq with ⟨hiσ, hτ⟩ | ⟨hiτ, hσ⟩
    · exact Or.inl (eq_neuronRoot_of_coveringMap_collision heq hiσ hτ)
    · exact Or.inr (eq_neuronRoot_of_coveringMap_collision heq.symm hiτ hσ)
  · rintro (⟨hσ, hτ⟩ | ⟨hτ, hσ⟩)
    · exact coveringMap_eq_of_eq_neuronRoot_erase hnr hσ hτ
    · exact (coveringMap_eq_of_eq_neuronRoot_erase hnr hτ hσ).symm

/-- Exact cardinality of `coveredCode C i` when `i` is not redundant in `C`. -/
theorem card_coveredCode_of_not_redundant {n : ℕ} {C : NeuralCode n} {i : Fin n}
    (hnr : ¬ IsRedundantNeuron C i) :
    (coveredCode C i).card =
      if neuronRoot C i ∈ C ∧ (neuronRoot C i).erase i ∈ C then C.card - 1 else C.card := by
  classical
  by_cases hpair : neuronRoot C i ∈ C ∧ (neuronRoot C i).erase i ∈ C
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpair h)]
    let b : C := ⟨neuronRoot C i, hpair.1⟩
    let a : C := ⟨(neuronRoot C i).erase i, hpair.2⟩
    have hab_ne : a ≠ b := fun h ↦ by
      have h' : (neuronRoot C i).erase i = neuronRoot C i := congrArg Subtype.val h
      exact Finset.notMem_erase i _ (h' ▸ mem_neuronRoot_self C i)
    have hfab := coveringMap_eq_of_eq_neuronRoot_erase hnr (a := a) (b := b) rfl rfl
    have himg : ((Finset.univ : Finset C).erase b).image (fun c : C ↦ (coveringMap C i c).1) =
        coveredCode C i := by
      ext d; rw [Finset.mem_image]
      refine ⟨fun ⟨c, _, hc⟩ ↦ hc ▸ (coveringMap C i c).2, fun hd ↦ ?_⟩
      obtain ⟨c, hc⟩ := coveringMap_surjective C i ⟨d, hd⟩
      by_cases hcb : c = b
      · exact ⟨a, Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_univ a⟩, by rw [hfab, ← hcb, hc]⟩
      · exact ⟨c, Finset.mem_erase.mpr ⟨hcb, Finset.mem_univ c⟩, congrArg Subtype.val hc⟩
    have hinj : Set.InjOn (fun c : C ↦ (coveringMap C i c).1)
        (((Finset.univ : Finset C).erase b : Finset C) : Set C) := fun x hx y hy hxy ↦ by
      rw [Finset.mem_coe, Finset.mem_erase] at hx hy; by_contra hne
      rcases (covering_strong_collision_symm hnr hne).mp (Subtype.ext hxy) with ⟨_, hb⟩ | ⟨_, hb⟩
      · exact hy.1 (Subtype.ext hb)
      · exact hx.1 (Subtype.ext hb)
    rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ, Fintype.card_coe]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpair)]
    have hinj : Function.Injective (coveringMap C i) := fun σ τ hst ↦ by
      by_contra hne
      rcases (covering_strong_collision_symm hnr hne).mp hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpair ⟨h2 ▸ τ.2, h1 ▸ σ.2⟩
      · exact hpair ⟨h2 ▸ σ.2, h1 ▸ τ.2⟩
    simpa only [Fintype.card_coe] using
      (Fintype.card_of_bijective ⟨hinj, coveringMap_surjective C i⟩).symm

/-- Erratum #4 witness code `{∅, {0}} ⊆ 2^[1]`. -/
def collisionErratumCode : NeuralCode 1 := {∅, {0}}

theorem collisionErratumCode_def : collisionErratumCode = {∅, {0}} := by rw [collisionErratumCode]

@[simp] theorem mem_collisionErratumCode_iff {c : Finset (Fin 1)} :
    c ∈ collisionErratumCode ↔ c = ∅ ∨ c = {0} := by simp [collisionErratumCode]

theorem isReduced_collisionErratumCode : IsReduced collisionErratumCode := by
  rw [isReduced_iff]; refine ⟨fun i htriv ↦ ?_, fun i hred ↦ ?_⟩ <;> fin_cases i
  · rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem] at htriv
    exact htriv {0} (mem_simpleTrunk_iff.mpr
      ⟨mem_collisionErratumCode_iff.mpr (Or.inr rfl), Finset.mem_singleton_self 0⟩)
  · obtain ⟨σ, hredTo⟩ := isRedundantNeuron_iff.mp hred
    obtain ⟨h0σ, htr⟩ := isRedundantTo_iff.mp hredTo
    have hσ_empty : σ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      fin_cases x; exact h0σ hx
    rw [hσ_empty, trunk_empty] at htr
    exact Finset.notMem_empty 0 (mem_simpleTrunk_iff.mp (htr.symm ▸
      mem_collisionErratumCode_iff.mpr (Or.inl rfl))).2

/-- Witness on `collisionErratumCode = {∅, {0}}`: swapping `({0}, ∅)` falsifies the unoriented
weak and strong collision statements. -/
theorem not_unoriented_weak_collision :
    ∃ σ τ : collisionErratumCode, σ ≠ τ ∧
      coveringMap collisionErratumCode 0 σ = coveringMap collisionErratumCode 0 τ ∧
      ¬ ((0 : Fin 1) ∉ σ.1 ∧ τ.1 = insert 0 σ.1) ∧
      ¬ (σ.1 = (neuronRoot collisionErratumCode 0).erase 0 ∧
        τ.1 = neuronRoot collisionErratumCode 0) := by
  let σ : collisionErratumCode := ⟨{0}, mem_collisionErratumCode_iff.mpr (Or.inr rfl)⟩
  let τ : collisionErratumCode := ⟨∅, mem_collisionErratumCode_iff.mpr (Or.inl rfl)⟩
  refine ⟨σ, τ, by decide, ?_, by simp [σ], ?_⟩
  · apply Subtype.ext; rw [coveringMap_apply, coveringMap_apply]; ext k
    simp only [mem_coveringMapRaw_iff]; fin_cases k <;> simp [coveringTrunk_lt, coveringTrunk_ge]
  · intro ⟨_, hτ⟩; exact Finset.notMem_empty 0 (hτ ▸ mem_neuronRoot_self collisionErratumCode 0)

/-! ### Theorem 5.19 (`thm:coveringBMF`) -/

/-- Non-redundant form: when `i` is not redundant in `C`, `coveringMap C i` is a BMF if and only
if `i` is free in `C`. -/
theorem isBMF_coveringMap_iff_isFreeNeuron_of_not_redundant {n : ℕ} {C : NeuralCode n}
    {i : Fin n} (hnr : ¬ IsRedundantNeuron C i) :
    IsBMF (coveringMap C i) ↔ IsFreeNeuron C i := by
  refine ⟨isFreeNeuron_of_isBMF_coveringMap, fun hfree ↦ ?_⟩
  rw [isBMF_iff]; refine ⟨coveringMap_surjective C i, fun c ↦ ?_⟩
  have hsq := covering_squeeze hnr c
  by_cases hic : i ∈ c.1
  · have hsub : neuronRoot C i ⊆ c.1 := fun x hx ↦
      (mem_codeRoot_iff.mp (neuronRoot_def C i ▸ hx)) c.1 (mem_simpleTrunk_iff.mpr ⟨c.2, hic⟩)
    obtain ⟨j, hjc, hj_not⟩ := Finset.exists_of_ssubset (ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq ↦ (isFreeNeuron_iff.mp hfree) (heq ▸ c.2)⟩)
    have htr_ne : simpleTrunk C j ∩ simpleTrunk C i ≠ simpleTrunk C i := fun heq ↦ hj_not
      (simpleTrunk_subset_iff_mem_neuronRoot.mp fun s hs ↦ (Finset.mem_inter.mp (heq.symm ▸ hs)).1)
    have hi_adj : i ∈ canonicalAdjoint (coveringMap C i) (coveringMap C i c) := by
      rw [coveringMap_adjoint_comp_eq hnr c, Finset.mem_union, Finset.mem_biUnion]
      refine Or.inr ⟨j, Finset.mem_filter.mpr ⟨hjc, hic, htr_ne⟩, ?_⟩
      rw [relRoot_def, mem_codeRoot_iff]
      exact fun s hs ↦ (mem_trunk_iff.mp hs).2 (Finset.mem_insert_self i {j})
    exact Finset.Subset.antisymm hsq.2 fun x hx ↦
      if hxi : x = i then hxi ▸ hi_adj else hsq.1 (Finset.mem_erase.mpr ⟨hxi, hx⟩)
  · exact Finset.Subset.antisymm hsq.2 ((Finset.erase_eq_of_notMem hic) ▸ hsq.1)

/-- If `C` is reduced, then `coveringMap C i` is a BMF iff `i` is free in `C`. -/
theorem isBMF_coveringMap_iff_isFreeNeuron {n : ℕ} {C : NeuralCode n} (hC : IsReduced C)
    (i : Fin n) : IsBMF (coveringMap C i) ↔ IsFreeNeuron C i :=
  isBMF_coveringMap_iff_isFreeNeuron_of_not_redundant ((isReduced_iff.mp hC).2 i)

/-- If `C` is reduced and `i` is free in `C`, then `coveredCode C i` is a factor of `C`. -/
theorem isFactor_coveredCode_of_isFreeNeuron {n : ℕ} {C : NeuralCode n} (hC : IsReduced C)
    {i : Fin n} (hfree : IsFreeNeuron C i) : IsFactor (coveredCode C i) C :=
  isFactor_iff.mpr ⟨coveringMap C i, (isBMF_coveringMap_iff_isFreeNeuron hC i).mpr hfree⟩

/-! ### Positive repair and Erratum #8 for Remark 5.15 -/

/-- Positive repair of Remark 5.15: if `C` is reduced and `i` is free in `C`, deleting the two
guaranteed trivial neurons `n + 1 + i` and `i` from `coveredCode C i` preserves being a factor
of `C` (leaving `2 * n` neurons). -/
theorem isFactor_deleteTrivial_coveredCode {n : ℕ} {C : NeuralCode (n + 1)} (hC : IsReduced C)
    (i : Fin (n + 1)) (hfree : IsFreeNeuron C i) :
    IsFactor
      (deleteNeuron
        (deleteNeuron (coveredCode C i)
          ⟨(n + 1) + i.1, by change (n + 1) + i.1 < 2 * (n + 1); omega⟩)
        ⟨i.1, by change i.1 < 2 * n + 1; omega⟩)
      C := by
  let k₂ : Fin (2 * (n + 1)) := ⟨(n + 1) + i.1, by omega⟩
  let k₁ : Fin (2 * n + 1) := ⟨i.1, by omega⟩
  have hbmf₀ : IsBMF (coveringMap C i) :=
    (isBMF_coveringMap_iff_isFreeNeuron hC i).mpr hfree
  have htriv₂ : IsTrivialNeuron (coveredCode C i) k₂ := isTrivialNeuron_coveredCode_snd C i
  have hbmf₁ : IsBMF ((deleteNeuronMorphism (coveredCode C i) k₂).comp (coveringMap C i)) :=
    isBMF_comp_deleteNeuron_of_trivial hbmf₀ htriv₂
  have htriv₁ : IsTrivialNeuron (deleteNeuron (coveredCode C i) k₂) k₁ := by
    rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem]
    intro d hd
    obtain ⟨hd_mem, hk₁_mem⟩ := mem_simpleTrunk_iff.mp hd
    obtain ⟨c, hc_mem, rfl⟩ := mem_deleteNeuron_iff.mp hd_mem
    have hi2 : i.1 < 2 * (n + 1) := by omega
    have hsucc : k₂.succAbove k₁ = ⟨i.1, hi2⟩ := by
      rw [Fin.succAbove_of_castSucc_lt]
      · exact Fin.ext rfl
      · change i.1 < (n + 1) + i.1; omega
    have hi_mem : (⟨i.1, hi2⟩ : Fin (2 * (n + 1))) ∈ c :=
      hsucc ▸ (mem_deleteNeuronWord_iff k₂ c k₁).mp hk₁_mem
    have htriv_fst := isTrivialNeuron_coveredCode_fst C i
    rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem] at htriv_fst
    exact htriv_fst c (mem_simpleTrunk_iff.mpr ⟨hc_mem, hi_mem⟩)
  exact isFactor_iff.mpr ⟨_, isBMF_comp_deleteNeuron_of_trivial hbmf₁ htriv₁⟩

/-- Erratum #8 witness code `{∅, {0}, {1}, {2, 3}, {0, 1, 2}} ⊆ 2^[4]`. -/
def coveringRedundancyErratumCode : NeuralCode 4 := {∅, {0}, {1}, {2, 3}, {0, 1, 2}}

theorem coveringRedundancyErratumCode_def :
    coveringRedundancyErratumCode = {∅, {0}, {1}, {2, 3}, {0, 1, 2}} := by
  rw [coveringRedundancyErratumCode]

@[simp] theorem mem_coveringRedundancyErratumCode_iff {c : Finset (Fin 4)} :
    c ∈ coveringRedundancyErratumCode ↔
      c = ∅ ∨ c = {0} ∨ c = {1} ∨ c = {2, 3} ∨ c = {0, 1, 2} := by
  simp [coveringRedundancyErratumCode]

private theorem isReduced_of_forall {m : ℕ} {C : NeuralCode m}
    (ht : ∀ i : Fin m, ∃ c ∈ C, i ∈ c)
    (hr : ∀ (i : Fin m) (σ : Finset (Fin m)), i ∉ σ → ∃ c ∈ C, ¬ (i ∈ c ↔ σ ⊆ c)) :
    IsReduced C := by
  rw [isReduced_iff]
  refine ⟨fun i htriv ↦ ?_, fun i hred ↦ ?_⟩
  · obtain ⟨c, hc, hic⟩ := ht i
    rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem] at htriv
    exact htriv c (mem_simpleTrunk_iff.mpr ⟨hc, hic⟩)
  · obtain ⟨σ, hrt⟩ := isRedundantNeuron_iff.mp hred
    obtain ⟨hiσ, htr⟩ := isRedundantTo_iff.mp hrt
    obtain ⟨c, hc, hne⟩ := hr i σ hiσ
    have hext := Finset.ext_iff.mp htr c
    simp only [mem_simpleTrunk_iff, mem_trunk_iff, hc, true_and] at hext
    exact hne hext

theorem isReduced_coveringRedundancyErratumCode : IsReduced coveringRedundancyErratumCode := by
  rw [coveringRedundancyErratumCode_def]
  exact isReduced_of_forall (by decide) (by decide)

theorem isFreeNeuron_coveringRedundancyErratumCode_two :
    IsFreeNeuron coveringRedundancyErratumCode 2 := by
  rw [isFreeNeuron_iff, neuronRoot_def]
  have hroot : codeRoot (simpleTrunk coveringRedundancyErratumCode 2) = {2} := by
    ext x
    rw [mem_codeRoot_iff]
    fin_cases x <;> simp [mem_simpleTrunk_iff, mem_coveringRedundancyErratumCode_iff]
  rw [hroot]
  decide

theorem isBMF_coveringMap_coveringRedundancyErratumCode_two :
    IsBMF (coveringMap coveringRedundancyErratumCode 2) :=
  (isBMF_coveringMap_iff_isFreeNeuron isReduced_coveringRedundancyErratumCode 2).mpr
    isFreeNeuron_coveringRedundancyErratumCode_two

private def erratum8SimpleTrunk (a : Fin 4) : Finset (Finset (Fin 4)) :=
  ({∅, {0}, {1}, {2, 3}, {0, 1, 2}} : Finset (Finset (Fin 4))).filter (fun c ↦ a ∈ c)

private theorem simpleTrunk_erratum8_eq (a : Fin 4) :
    simpleTrunk coveringRedundancyErratumCode a = erratum8SimpleTrunk a := by
  ext c
  simp [mem_simpleTrunk_iff, mem_coveringRedundancyErratumCode_iff, erratum8SimpleTrunk]

private theorem coveringMapRaw_erratum8_two_eq (c : Finset (Fin 4)) :
    coveringMapRaw coveringRedundancyErratumCode 2 c =
      Finset.univ.filter fun j : Fin 8 ↦
        if hj : j.1 < 4 then
          erratum8SimpleTrunk ⟨j.1, hj⟩ ≠ erratum8SimpleTrunk 2 ∧
            c ∈ erratum8SimpleTrunk ⟨j.1, hj⟩
        else
          erratum8SimpleTrunk ⟨j.1 - 4, by omega⟩ ∩ erratum8SimpleTrunk 2 ≠
              erratum8SimpleTrunk 2 ∧
            c ∈ erratum8SimpleTrunk ⟨j.1 - 4, by omega⟩ ∩ erratum8SimpleTrunk 2 := by
  ext j
  rw [mem_coveringMapRaw_iff, Finset.mem_filter, and_iff_right (Finset.mem_univ j)]
  by_cases hj : j.1 < 4
  · rw [coveringTrunk_lt coveringRedundancyErratumCode 2 hj]
    simp only [hj, ↓reduceDIte, simpleTrunk_erratum8_eq]
    split_ifs with h <;> simp [h]
  · rw [coveringTrunk_ge coveringRedundancyErratumCode 2 (Nat.not_lt.mp hj)]
    simp only [hj, ↓reduceDIte, simpleTrunk_erratum8_eq]
    split_ifs with h <;> simp [h]

private theorem coveredCode_erratum8_two_eq :
    coveredCode coveringRedundancyErratumCode 2 =
      {∅, {0}, {1}, {3, 7}, {0, 1, 4, 5}} := by
  ext d
  rw [mem_coveredCode_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [coveringMapRaw_erratum8_two_eq]
    rcases mem_coveringRedundancyErratumCode_iff.mp hc with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton]; decide
  · intro hd
    rcases show d = ∅ ∨ d = {0} ∨ d = {1} ∨ d = {3, 7} ∨ d = {0, 1, 4, 5} by simpa using hd with
      rfl | rfl | rfl | rfl | rfl
    · exact ⟨∅, by simp, by rw [coveringMapRaw_erratum8_two_eq]; decide⟩
    · exact ⟨{0}, by simp, by rw [coveringMapRaw_erratum8_two_eq]; decide⟩
    · exact ⟨{1}, by simp, by rw [coveringMapRaw_erratum8_two_eq]; decide⟩
    · exact ⟨{2, 3}, by simp, by rw [coveringMapRaw_erratum8_two_eq]; decide⟩
    · exact ⟨{0, 1, 2}, by simp, by rw [coveringMapRaw_erratum8_two_eq]; decide⟩

private theorem deleteNeuron_eq_image_filter {m : ℕ} (C : NeuralCode (m + 1)) (k : Fin (m + 1)) :
    deleteNeuron C k =
      C.image (fun s ↦ Finset.univ.filter (fun j : Fin m ↦ k.succAbove j ∈ s)) := by
  ext d
  simp only [mem_deleteNeuron_iff, Finset.mem_image]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  rw [show deleteNeuronWord k s = Finset.univ.filter (fun j : Fin m ↦ k.succAbove j ∈ s) from
    Finset.ext fun j ↦ by simp [mem_deleteNeuronWord_iff]]

private theorem isTrivialNeuron_of_forall {m : ℕ} {C : NeuralCode m} {k : Fin m}
    (h : ∀ c ∈ C, k ∉ c) : IsTrivialNeuron C k := by
  rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem]
  exact fun c hc ↦ h c (mem_simpleTrunk_iff.mp hc).1 (mem_simpleTrunk_iff.mp hc).2

private theorem isRedundantNeuron_of_forall {m : ℕ} {C : NeuralCode m} {k : Fin m}
    (σ : Finset (Fin m)) (hk : k ∉ σ) (h : ∀ c ∈ C, k ∈ c ↔ σ ⊆ c) :
    IsRedundantNeuron C k := by
  refine isRedundantNeuron_iff.mpr ⟨σ, isRedundantTo_iff.mpr ⟨hk, ?_⟩⟩
  ext c; simp only [mem_simpleTrunk_iff, mem_trunk_iff]
  exact ⟨fun ⟨hc, hkc⟩ ↦ ⟨hc, (h c hc).mp hkc⟩, fun ⟨hc, hσc⟩ ↦ ⟨hc, (h c hc).mpr hσc⟩⟩

private theorem codesIso_coveredCode_erratum8_reducedModel :
    CodesIso (coveredCode coveringRedundancyErratumCode 2)
      ({∅, {0}, {1}, {2}, {0, 1}} : NeuralCode 3) := by
  let D₈ : NeuralCode 8 := {∅, {0}, {1}, {3, 7}, {0, 1, 4, 5}}
  let D₇ : NeuralCode 7 := {∅, {0}, {1}, {3}, {0, 1, 4, 5}}
  let D₆ : NeuralCode 6 := {∅, {0}, {1}, {3}, {0, 1, 4, 5}}
  let D₅ : NeuralCode 5 := {∅, {0}, {1}, {3}, {0, 1, 4}}
  let D₄ : NeuralCode 4 := {∅, {0}, {1}, {3}, {0, 1}}
  let D₃ : NeuralCode 3 := {∅, {0}, {1}, {2}, {0, 1}}
  have h7 : deleteNeuron D₈ 7 = D₇ := by rw [deleteNeuron_eq_image_filter]; decide
  have h6 : deleteNeuron D₇ 6 = D₆ := by rw [deleteNeuron_eq_image_filter]; decide
  have h5 : deleteNeuron D₆ 5 = D₅ := by rw [deleteNeuron_eq_image_filter]; decide
  have h4 : deleteNeuron D₅ 4 = D₄ := by rw [deleteNeuron_eq_image_filter]; decide
  have h3 : deleteNeuron D₄ 2 = D₃ := by rw [deleteNeuron_eq_image_filter]; decide
  have iso7 : CodesIso D₈ D₇ := h7 ▸ codesIso_iff.mpr
    ⟨deleteNeuronIso_of_redundant D₈ 7 (isRedundantNeuron_of_forall {3} (by decide) fun c hc ↦ by
      simp only [D₈, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide)⟩
  have iso6 : CodesIso D₇ D₆ := h6 ▸ codesIso_iff.mpr
    ⟨deleteNeuronIso_of_trivial D₇ 6 (isTrivialNeuron_of_forall fun c hc ↦ by
      simp only [D₇, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide)⟩
  have iso5 : CodesIso D₆ D₅ := h5 ▸ codesIso_iff.mpr
    ⟨deleteNeuronIso_of_redundant D₆ 5 (isRedundantNeuron_of_forall {4} (by decide) fun c hc ↦ by
      simp only [D₆, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide)⟩
  have iso4 : CodesIso D₅ D₄ := h4 ▸ codesIso_iff.mpr
    ⟨deleteNeuronIso_of_redundant D₅ 4 (isRedundantNeuron_of_forall {0, 1} (by decide)
      fun c hc ↦ by
        simp only [D₅, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide)⟩
  have iso3 : CodesIso D₄ D₃ := h3 ▸ codesIso_iff.mpr
    ⟨deleteNeuronIso_of_trivial D₄ 2 (isTrivialNeuron_of_forall fun c hc ↦ by
      simp only [D₄, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide)⟩
  rw [coveredCode_erratum8_two_eq]
  exact (((iso7.trans iso6).trans iso5).trans iso4).trans iso3

/-- Erratum #8 counterexample to Remark 5.15: although `coveringRedundancyErratumCode` is reduced
and `coveringMap coveringRedundancyErratumCode 2` is a BMF, the reduced covered code
`ρ(C^(2))` is not a factor of `coveringRedundancyErratumCode`. -/
theorem not_isFactor_reducedCode_coveredCode_erratum :
    ¬ IsFactor (reducedCode (coveredCode coveringRedundancyErratumCode 2))
      coveringRedundancyErratumCode := by
  let D₃ : NeuralCode 3 := {∅, {0}, {1}, {2}, {0, 1}}
  have hD₃_red : IsReduced D₃ := isReduced_of_forall (by decide) (by decide)
  obtain ⟨π, hperm⟩ := reducedCode_eq_perm_of_isReduced
    codesIso_coveredCode_erratum8_reducedModel hD₃_red
  rw [isFactor_iff]
  rintro ⟨g, hg⟩
  obtain ⟨hg_surj, hg_adj⟩ := isBMF_iff.mp hg
  have hsing_mem : ∀ j : Fin (reduceDim (coveredCode coveringRedundancyErratumCode 2)),
      ({j} : Finset _) ∈ reducedCode (coveredCode coveringRedundancyErratumCode 2) := fun j ↦ by
    have hπj : ({π j} : Finset (Fin 3)) ∈ D₃ := by
      have : ∀ a : Fin 3, ({a} : Finset (Fin 3)) ∈ D₃ := by decide
      exact this (π j)
    dsimp only [D₃] at hπj
    rw [hperm, Finset.mem_image] at hπj
    obtain ⟨s, hs, hse⟩ := hπj
    have hseq : s = {j} := Finset.ext fun x ↦ by
      have := congrArg (π x ∈ ·) hse
      simpa using this
    exact hseq ▸ hs
  have hrep_mem : ∀ j : Fin (reduceDim (coveredCode coveringRedundancyErratumCode 2)),
      canonicalRep g j ∈ coveringRedundancyErratumCode := fun j ↦ by
    obtain ⟨c, hc⟩ := hg_surj ⟨{j}, hsing_mem j⟩
    have hca := hg_adj c
    rw [hc, canonicalAdjoint_def] at hca
    dsimp only at hca
    rw [Finset.singleton_biUnion, ← canonicalRep_def] at hca
    rw [hca]
    exact c.2
  have has_atom : ∀ w ∈ coveringRedundancyErratumCode, ∀ x ∈ w,
      ∃ j : Fin (reduceDim (coveredCode coveringRedundancyErratumCode 2)),
        x ∈ canonicalRep g j ∧ canonicalRep g j ⊆ w := fun w hw x hxw ↦ by
    have heq : w = (g ⟨w, hw⟩).1.biUnion (canonicalRep g) := by
      have hca := hg_adj ⟨w, hw⟩
      rw [canonicalAdjoint_def] at hca
      simp_rw [← canonicalRep_def] at hca
      exact hca.symm
    rw [heq, Finset.mem_biUnion] at hxw
    obtain ⟨j, hj, hxj⟩ := hxw
    exact ⟨j, hxj, fun y hy ↦ by rw [heq, Finset.mem_biUnion]; exact ⟨j, hj, hy⟩⟩
  have huniq : ∀ w ∈ ({({0} : Finset (Fin 4)), {1}, {2, 3}, {0, 1, 2}} :
      Finset (Finset (Fin 4))), w ∈ coveringRedundancyErratumCode ∧
        ∃ x ∈ w, ∀ s ∈ coveringRedundancyErratumCode, x ∈ s → s ⊆ w → s = w := by
    rw [coveringRedundancyErratumCode_def]; decide
  have hsub4 : ({({0} : Finset (Fin 4)), {1}, {2, 3}, {0, 1, 2}} :
      Finset (Finset (Fin 4))) ⊆ Finset.univ.image (canonicalRep g) := fun w hw ↦ by
    obtain ⟨hwC, x, hxw, hxuniq⟩ := huniq w hw
    obtain ⟨j, hxj, hsub⟩ := has_atom w hwC x hxw
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hxuniq _ (hrep_mem j) hxj hsub⟩
  have hcard : 4 ≤ (Finset.univ.image (canonicalRep g)).card :=
    le_trans (by decide) (Finset.card_le_card hsub4)
  have hle : (Finset.univ.image (canonicalRep g)).card ≤
      reduceDim (coveredCode coveringRedundancyErratumCode 2) :=
    (Finset.card_image_le).trans (by simp)
  have hdim : reduceDim (coveredCode coveringRedundancyErratumCode 2) = 3 := by
    simpa [Fintype.card_fin] using Fintype.card_congr π
  omega

end Papers.arxiv_2603_10837
