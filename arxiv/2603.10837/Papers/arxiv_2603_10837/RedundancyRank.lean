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

public import Papers.arxiv_2603_10837.IntersectionRank

/-!
# Redundancy Rank Invariance, Non-Simple Redundancy Bound, and Conjecture 7.3

Formalization of Section 7.3 of `arXiv:2603.10837v1` under standard Lean axioms.

## Main declarations

* Rank invariance under column deletion: `codeBoolRank_deleteNeuron_of_isTrivial` (all-`0`s
  column), `codeBoolRank_deleteNeuron_of_singleton_redundant` (repeated column), and
  `codeBoolRank_deleteNeuron_of_isRedundantTo_empty` (all-`1`s column when
  `∅ ∉ deleteNeuron C i`), with positive witness `allOnesRankWitnessCode`
  (`codeBoolRank_allOnesRankWitnessCode`) and counterexample `allOnesRankErratumCode` showing an
  all-`1`s column can increase Boolean rank when `{i} ∈ C` (`∅ ∈ deleteNeuron C i`).
* Upper bound `ℓ ≤ 2^λ(C) - 1` (`card_nonSimplyRedundantNeurons_le`) on the number
  `ℓ = (nonSimplyRedundantNeurons C).card` of non-simply redundant neurons.
* Conjecture 7.3 (`RedundancyRankConjecture`) and its disproof (`not_redundancyRankConjecture`)
  via `redundancyConjCounterexample = {{0, 1, 3}, {0, 2}, {1, 2}}` (`ℓ = 1`,
  `brank(C) = brank(ρ(C)) = 3`), together with `redundancyConjCounterexampleZero = {∅, {0}, {1},
  {0, 1, 2, 3}}` (`ℓ = 0`, `brank(C) = 3 > 2 = brank(ρ(C))`) refuting the upper bound
  `brank(C) ≤ brank(ρ(C)) + ℓ` (`not_codeBoolRank_le_reduced_add_nonSimplyRedundant`), and
  isomorphism invariance of `codeBoolRank` among reduced codes
  (`codeBoolRank_eq_of_codesIso_isReduced`).

## Source correspondence & errata

Corresponds to Section 7.3 (Conjecture 7.3 and surrounding rank-invariance and `2^λ - 1` bound
remarks) of `arXiv:2603.10837v1`.
The discussion in Section 7.3 asserts that adding an all-`1`s column never changes Boolean rank,
which fails when `∅ ∈ deleteNeuron C i` (equivalently `{i} ∈ C`, as witnessed by
`allOnesRankErratumCode = {{2}, {0, 2}, {1, 2}}`), and Conjecture 7.3 is refuted by both
`redundancyConjCounterexample` and `redundancyConjCounterexampleZero`.
-/

public section

namespace Papers.arxiv_2603_10837

open scoped Papers.arxiv_2603_10837

/-! ### Boolean rank invariance under trivial, repeated, and guarded all-`1`s columns -/

private theorem representsCode_deleteCol {m n : ℕ} {C : NeuralCode (n + 1)}
    {M : Matrix (Fin m) (Fin (n + 1)) BoolSemifield} (hM : RepresentsCode M C)
    (i : Fin (n + 1)) :
    RepresentsCode (Matrix.of fun row (j : Fin n) ↦ M row (i.succAbove j))
      (deleteNeuron C i) := by
  rw [representsCode_iff, matrixCode_def, deleteNeuron_def]
  ext d
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨row, rfl⟩
    refine ⟨boolVecSupport (M row), (mem_code_iff_exists_row hM).mpr ⟨row, rfl⟩, ?_⟩
    ext j
    simp [mem_deleteNeuronWord_iff, mem_boolVecSupport_iff]
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨row, hrow⟩ := (mem_code_iff_exists_row hM).mp hc
    exact ⟨row, Finset.ext fun j ↦ by
      simp [mem_deleteNeuronWord_iff, mem_boolVecSupport_iff, ← hrow]⟩

private theorem codeBoolRank_deleteNeuron_le {n : ℕ} (C : NeuralCode (n + 1)) (i : Fin (n + 1)) :
    codeBoolRank (deleteNeuron C i) ≤ codeBoolRank C := by
  let M := Classical.choose (exists_representsCode C)
  have hM : RepresentsCode M C := Classical.choose_spec (exists_representsCode C)
  let M' : Matrix (Fin C.card) (Fin n) BoolSemifield :=
    Matrix.of fun row j ↦ M row (i.succAbove j)
  have hM' : RepresentsCode M' (deleteNeuron C i) := representsCode_deleteCol hM i
  rw [codeBoolRank_eq_boolRank_of_representsCode hM',
    codeBoolRank_eq_boolRank_of_representsCode hM]
  obtain ⟨V, H, hprod⟩ := isBoolRankFactorization_iff.mp (boolRank_spec M)
  let H' : Matrix (Fin (boolRank M)) (Fin n) BoolSemifield :=
    Matrix.of fun a j ↦ H a (i.succAbove j)
  refine boolRank_le_iff.mpr (isBoolRankFactorization_iff.mpr ⟨V, H', Matrix.ext fun row j ↦ ?_⟩)
  change M row (i.succAbove j) = (V * H') row j
  rw [congrFun (congrFun hprod row) (i.succAbove j), Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [H']

private theorem codeBoolRank_deleteNeuron_eq_of_col_factor {n : ℕ} {C : NeuralCode (n + 1)}
    (i : Fin (n + 1))
    (hex : ∀ {m : ℕ} {M : Matrix (Fin m) (Fin (n + 1)) BoolSemifield},
      RepresentsCode M C → ∀ {r : ℕ}
      (V : Matrix (Fin m) (Fin r) BoolSemifield) (H' : Matrix (Fin r) (Fin n) BoolSemifield),
      (Matrix.of fun row (j : Fin n) ↦ M row (i.succAbove j)) = V * H' →
      ∃ col : Fin r → BoolSemifield, ∀ row : Fin m, (∑ a : Fin r, V row a * col a) = M row i) :
    codeBoolRank (deleteNeuron C i) = codeBoolRank C := by
  classical
  refine le_antisymm (codeBoolRank_deleteNeuron_le C i) ?_
  let M := Classical.choose (exists_representsCode C)
  have hM : RepresentsCode M C := Classical.choose_spec (exists_representsCode C)
  let M' : Matrix (Fin C.card) (Fin n) BoolSemifield :=
    Matrix.of fun row j ↦ M row (i.succAbove j)
  have hM' : RepresentsCode M' (deleteNeuron C i) := representsCode_deleteCol hM i
  rw [codeBoolRank_eq_boolRank_of_representsCode hM,
    codeBoolRank_eq_boolRank_of_representsCode hM']
  obtain ⟨V, H', hprod⟩ := isBoolRankFactorization_iff.mp (boolRank_spec M')
  obtain ⟨col, hcol⟩ := hex hM V H' hprod
  let H : Matrix (Fin (boolRank M')) (Fin (n + 1)) BoolSemifield := Matrix.of fun a k ↦
    if hk : k = i then col a else H' a (Classical.choose (Fin.exists_succAbove_eq hk))
  refine boolRank_le_iff.mpr (isBoolRankFactorization_iff.mpr ⟨V, H, Matrix.ext fun row k ↦ ?_⟩)
  rw [Matrix.mul_apply]
  by_cases hik : k = i
  · subst hik
    rw [← hcol row]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [H]
  · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hik
    have hb_eq : Classical.choose (Fin.exists_succAbove_eq (Fin.succAbove_ne i b)) = b :=
      Fin.succAbove_right_injective
        (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne i b)))
    rw [show M row (i.succAbove b) = (V * H') row b from congrFun (congrFun hprod row) b,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [H]
    simp only [Matrix.of_apply, Fin.succAbove_ne i b, ↓reduceDIte, hb_eq]

/-- Deleting a trivial neuron (all-`0`s column) preserves Boolean rank. -/
theorem codeBoolRank_deleteNeuron_of_isTrivial {n : ℕ} {C : NeuralCode (n + 1)}
    {i : Fin (n + 1)} (hi : IsTrivialNeuron C i) :
    codeBoolRank (deleteNeuron C i) = codeBoolRank C := by
  apply codeBoolRank_deleteNeuron_eq_of_col_factor i
  intro m M hM r V H' _
  refine ⟨fun _ ↦ 0, fun row ↦ ?_⟩
  rw [(isTrivialNeuron_iff_matrix_col_zero hM i).mp hi row]
  exact Finset.sum_eq_zero fun _ _ ↦ by simp

/-- Deleting a singleton-redundant neuron (repeated column) preserves Boolean rank. -/
theorem codeBoolRank_deleteNeuron_of_singleton_redundant {n : ℕ} {C : NeuralCode (n + 1)}
    {i j : Fin (n + 1)} (hi : IsRedundantTo C i {j}) :
    codeBoolRank (deleteNeuron C i) = codeBoolRank C := by
  have hne_ji : j ≠ i := Ne.symm (Finset.mem_singleton.not.mp (isRedundantTo_iff.mp hi).1)
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hne_ji
  apply codeBoolRank_deleteNeuron_eq_of_col_factor i
  intro m M hM r V H' hprod
  refine ⟨fun a ↦ H' a j', fun row ↦ ?_⟩
  have hcol_eq : M row i = M row (i.succAbove j') := by
    have hmem : boolVecSupport (M row) ∈ C := (mem_code_iff_exists_row hM).mpr ⟨row, rfl⟩
    have htr := Finset.ext_iff.mp (isRedundantTo_iff.mp hi).2 (boolVecSupport (M row))
    simp only [mem_simpleTrunk_iff, mem_trunk_iff, Finset.singleton_subset_iff, hmem, true_and,
      mem_boolVecSupport_iff] at htr
    rcases BoolSemifield.eq_zero_or_eq_one (M row i) with h0 | h1 <;>
      rcases BoolSemifield.eq_zero_or_eq_one (M row (i.succAbove j')) with k0 | k1
    · rw [h0, k0]
    · exfalso; exact boolSemifield_zero_ne_one (h0.symm.trans (htr.mpr k1))
    · exfalso; exact boolSemifield_zero_ne_one (k0.symm.trans (htr.mp h1))
    · rw [h1, k1]
  rw [hcol_eq, show M row (i.succAbove j') = (V * H') row j' from
    congrFun (congrFun hprod row) j', Matrix.mul_apply]

/-- Deleting an all-`1`s column (`IsRedundantTo C i ∅`) preserves Boolean rank whenever
`∅ ∉ deleteNeuron C i` (equivalently every codeword in `C` contains some neuron `k ≠ i`). -/
theorem codeBoolRank_deleteNeuron_of_isRedundantTo_empty {n : ℕ} {C : NeuralCode (n + 1)}
    {i : Fin (n + 1)} (hi : IsRedundantTo C i ∅)
    (hnonempty_word : ∀ c ∈ C, ∃ k : Fin (n + 1), k ≠ i ∧ k ∈ c) :
    codeBoolRank (deleteNeuron C i) = codeBoolRank C := by
  apply codeBoolRank_deleteNeuron_eq_of_col_factor i
  intro m M hM r V H' hprod
  refine ⟨fun _ ↦ 1, fun row ↦ ?_⟩
  have hmem : boolVecSupport (M row) ∈ C := (mem_code_iff_exists_row hM).mpr ⟨row, rfl⟩
  have hcol1 : M row i = 1 := by
    have htr := Finset.ext_iff.mp (isRedundantTo_iff.mp hi).2 (boolVecSupport (M row))
    simp only [mem_simpleTrunk_iff, trunk_empty, mem_boolVecSupport_iff] at htr
    exact (htr.mpr hmem).2
  obtain ⟨j₀, hne, hj₀⟩ := hnonempty_word _ hmem
  obtain ⟨b₀, rfl⟩ := Fin.exists_succAbove_eq hne
  have hM'1 : (V * H') row b₀ = 1 := by
    rw [← congrFun (congrFun hprod row) b₀, Matrix.of_apply]
    exact (mem_boolVecSupport_iff _ _).mp hj₀
  rw [Matrix.mul_apply, boolSemifield_sum_eq_one_iff] at hM'1
  obtain ⟨a₀, _, ha₀⟩ := hM'1
  obtain ⟨hVa, _⟩ := (boolSemifield_mul_eq_one_iff _ _).mp ha₀
  rw [hcol1, boolSemifield_sum_eq_one_iff]
  exact ⟨a₀, Finset.mem_univ a₀, by simp [hVa]⟩

/-- When neuron `i` is redundant to `∅`, avoiding `{i} ∈ C` is equivalent to
`∅ ∉ deleteNeuron C i`. -/
theorem empty_notMem_deleteNeuron_iff_of_isRedundantTo_empty {n : ℕ} {C : NeuralCode (n + 1)}
    {i : Fin (n + 1)} (hi : IsRedundantTo C i ∅) :
    ∅ ∉ deleteNeuron C i ↔ ∀ c ∈ C, ∃ k : Fin (n + 1), k ≠ i ∧ k ∈ c := by
  have hall : ∀ c ∈ C, i ∈ c := fun c hc ↦ by
    have htr := Finset.ext_iff.mp (isRedundantTo_iff.mp hi).2 c
    simp only [mem_simpleTrunk_iff, trunk_empty] at htr
    exact (htr.mpr hc).2
  constructor
  · intro h0 c hc
    by_contra hnone
    push Not at hnone
    apply h0
    refine mem_deleteNeuron_iff.mpr ⟨c, hc, Finset.ext fun j ↦ ?_⟩
    simp only [mem_deleteNeuronWord_iff, Finset.notMem_empty, iff_false]
    exact hnone (i.succAbove j) (Fin.succAbove_ne i j)
  · intro hne hmem
    obtain ⟨c, hc, heq⟩ := mem_deleteNeuron_iff.mp hmem
    obtain ⟨k, hki, hkc⟩ := hne c hc
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
    have hj : j ∈ deleteNeuronWord i c := (mem_deleteNeuronWord_iff i c j).mpr hkc
    rw [heq] at hj
    exact Finset.notMem_empty j hj

/-- Witness code `{{2}, {0, 2}, {1, 2}} ⊆ 2^[3]` with an all-`1`s column at neuron `2` whose
Boolean rank is `3`, while deleting neuron `2` gives `{∅, {0}, {1}}` of Boolean rank `2`. -/
def allOnesRankErratumCode : NeuralCode 3 := {{2}, {0, 2}, {1, 2}}

theorem allOnesRankErratumCode_def : allOnesRankErratumCode = {{2}, {0, 2}, {1, 2}} := by
  rw [allOnesRankErratumCode]

@[simp] theorem mem_allOnesRankErratumCode_iff {c : Finset (Fin 3)} :
    c ∈ allOnesRankErratumCode ↔ c = {2} ∨ c = {0, 2} ∨ c = {1, 2} := by
  simp [allOnesRankErratumCode]

theorem isRedundantTo_allOnesRankErratumCode : IsRedundantTo allOnesRankErratumCode 2 ∅ := by
  refine isRedundantTo_iff.mpr ⟨Finset.notMem_empty 2, ?_⟩
  ext c
  simp only [mem_simpleTrunk_iff, trunk_empty, mem_allOnesRankErratumCode_iff]
  constructor
  · exact fun ⟨h, _⟩ ↦ h
  · intro h; refine ⟨h, ?_⟩; rcases h with rfl | rfl | rfl <;> decide

private theorem boolRank_eq_three_of_antiDiag {M : Matrix (Fin 3) (Fin 3) BoolSemifield}
    (h00 : M 0 0 = 0) (h01 : M 0 1 = 0) (h02 : M 0 2 = 1)
    (h10 : M 1 0 = 1) (h11 : M 1 1 = 0) (h21 : M 2 1 = 1) : boolRank M = 3 := by
  refine le_antisymm (boolRank_le_rows M) ?_
  by_contra hlt
  have hle2 : boolRank M ≤ 2 := Nat.lt_succ_iff.mp (not_le.mp hlt)
  obtain ⟨V, H, hprod⟩ := isBoolRankFactorization_iff.mp (boolRank_le_iff.mp hle2)
  rw [hprod, Matrix.mul_apply, boolSemifield_sum_eq_one_iff] at h02 h10 h21
  rw [hprod, Matrix.mul_apply, Finset.sum_eq_zero_iff_of_isZeroSumFree] at h00 h01 h11
  obtain ⟨a₀, _, ha₀⟩ := h02
  obtain ⟨hV0, _⟩ := (boolSemifield_mul_eq_one_iff _ _).mp ha₀
  have hH00 : H a₀ 0 = 0 :=
    ((boolSemifield_mul_eq_zero_iff _ _).mp (h00 a₀ (Finset.mem_univ _))).resolve_left
      fun h ↦ boolSemifield_zero_ne_one (h.symm.trans hV0)
  have hH01 : H a₀ 1 = 0 :=
    ((boolSemifield_mul_eq_zero_iff _ _).mp (h01 a₀ (Finset.mem_univ _))).resolve_left
      fun h ↦ boolSemifield_zero_ne_one (h.symm.trans hV0)
  obtain ⟨a₁, _, ha₁⟩ := h10
  obtain ⟨hV1, hH10⟩ := (boolSemifield_mul_eq_one_iff _ _).mp ha₁
  have hne01 : a₁ ≠ a₀ := fun h ↦ boolSemifield_zero_ne_one (hH00.symm.trans (h ▸ hH10))
  have hH11 : H a₁ 1 = 0 :=
    ((boolSemifield_mul_eq_zero_iff _ _).mp (h11 a₁ (Finset.mem_univ _))).resolve_left
      fun h ↦ boolSemifield_zero_ne_one (h.symm.trans hV1)
  obtain ⟨a₂, _, ha₂⟩ := h21
  obtain ⟨_, hH21⟩ := (boolSemifield_mul_eq_one_iff _ _).mp ha₂
  have hne20 : a₂ ≠ a₀ := fun h ↦ boolSemifield_zero_ne_one (hH01.symm.trans (h ▸ hH21))
  have hne21 : a₂ ≠ a₁ := fun h ↦ boolSemifield_zero_ne_one (hH11.symm.trans (h ▸ hH21))
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> simp_all

theorem codeBoolRank_allOnesRankErratumCode :
    codeBoolRank allOnesRankErratumCode = 3 ∧
      codeBoolRank (deleteNeuron allOnesRankErratumCode 2) = 2 := by
  let M : Matrix (Fin 3) (Fin 3) BoolSemifield :=
    Matrix.of ![![0, 0, 1], ![1, 0, 1], ![0, 1, 1]]
  have hM : RepresentsCode M allOnesRankErratumCode := by
    rw [representsCode_iff, matrixCode_def]
    ext c
    have hrow : ∀ r : Fin 3, boolVecSupport (M r) = ![{2}, {0, 2}, {1, 2}] r := by
      intro r; ext i; rw [mem_boolVecSupport_iff]
      fin_cases r <;> fin_cases i <;> simp [M]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hrow, Fin.exists_fin_succ, Fin.isValue,
      IsEmpty.exists_iff, or_false, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [mem_allOnesRankErratumCode_iff]; tauto
  have hdel : deleteNeuron allOnesRankErratumCode 2 = ({∅, {0}, {1}} : NeuralCode 2) := by
    have hdw : ∀ s : Finset (Fin 3),
        deleteNeuronWord 2 s = Finset.univ.filter (fun j : Fin 2 ↦ (2 : Fin 3).succAbove j ∈ s) :=
      fun s ↦ Finset.ext fun j ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_deleteNeuronWord_iff]
    ext d; rw [mem_deleteNeuron_iff, allOnesRankErratumCode_def]; simp_rw [hdw]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases show s = {2} ∨ s = {0, 2} ∨ s = {1, 2} by simpa using hs with
        rfl | rfl | rfl <;> decide
    · intro hd
      rcases show d = ∅ ∨ d = {0} ∨ d = {1} by simpa using hd with rfl | rfl | rfl
      · exact ⟨{2}, by simp, by decide⟩
      · exact ⟨{0, 2}, by simp, by decide⟩
      · exact ⟨{1, 2}, by simp, by decide⟩
  let M' : Matrix (Fin 3) (Fin 2) BoolSemifield := Matrix.of ![![0, 0], ![1, 0], ![0, 1]]
  have hM' : RepresentsCode M' ({∅, {0}, {1}} : NeuralCode 2) := by
    rw [representsCode_iff, matrixCode_def]
    ext c
    have hrow : ∀ r : Fin 3, boolVecSupport (M' r) = ![∅, {0}, {1}] r := by
      intro r; ext i; rw [mem_boolVecSupport_iff]
      fin_cases r <;> fin_cases i <;> simp [M']
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hrow, Fin.exists_fin_succ, Fin.isValue,
      IsEmpty.exists_iff, or_false, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨?_, ?_⟩
  · rw [codeBoolRank_eq_boolRank_of_representsCode hM]
    exact boolRank_eq_three_of_antiDiag (by simp [M]) (by simp [M]) (by simp [M])
      (by simp [M]) (by simp [M]) (by simp [M])
  · rw [hdel, codeBoolRank_eq_boolRank_of_representsCode hM']
    refine le_antisymm (boolRank_le_cols M') ?_
    by_contra hlt
    have hle1 : boolRank M' ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hlt)
    obtain ⟨V, H, hprod⟩ := isBoolRankFactorization_iff.mp (boolRank_le_iff.mp hle1)
    have h10 : M' 1 0 = 1 := by simp [M']
    have h11 : M' 1 1 = 0 := by simp [M']
    have h21 : M' 2 1 = 1 := by simp [M']
    rw [hprod, Matrix.mul_apply, Fin.sum_univ_one, boolSemifield_mul_eq_one_iff] at h10 h21
    rw [hprod, Matrix.mul_apply, Fin.sum_univ_one, boolSemifield_mul_eq_zero_iff] at h11
    rcases h11 with hv | hh
    · exact boolSemifield_zero_ne_one (hv.symm.trans h10.1)
    · exact boolSemifield_zero_ne_one (hh.symm.trans h21.2)

/-- Witness code `{{0, 2}, {1, 2}, {0, 1, 2}} ⊆ 2^[3]` with an all-`1`s column at neuron `2` and
every codeword containing a neuron `k ≠ 2`, witnessing
`codeBoolRank_deleteNeuron_of_isRedundantTo_empty`. -/
def allOnesRankWitnessCode : NeuralCode 3 := {{0, 2}, {1, 2}, {0, 1, 2}}

theorem allOnesRankWitnessCode_def : allOnesRankWitnessCode = {{0, 2}, {1, 2}, {0, 1, 2}} := by
  rw [allOnesRankWitnessCode]

@[simp] theorem mem_allOnesRankWitnessCode_iff {c : Finset (Fin 3)} :
    c ∈ allOnesRankWitnessCode ↔ c = {0, 2} ∨ c = {1, 2} ∨ c = {0, 1, 2} := by
  simp [allOnesRankWitnessCode]

theorem isRedundantTo_allOnesRankWitnessCode : IsRedundantTo allOnesRankWitnessCode 2 ∅ := by
  refine isRedundantTo_iff.mpr ⟨Finset.notMem_empty 2, ?_⟩
  ext c
  simp only [mem_simpleTrunk_iff, trunk_empty, mem_allOnesRankWitnessCode_iff]
  constructor
  · exact fun ⟨h, _⟩ ↦ h
  · intro h; refine ⟨h, ?_⟩; rcases h with rfl | rfl | rfl <;> decide

theorem codeBoolRank_allOnesRankWitnessCode :
    IsRedundantTo allOnesRankWitnessCode 2 ∅ ∧
      (∀ c ∈ allOnesRankWitnessCode, ∃ k : Fin 3, k ≠ 2 ∧ k ∈ c) ∧
      codeBoolRank (deleteNeuron allOnesRankWitnessCode 2) = codeBoolRank allOnesRankWitnessCode ∧
      codeBoolRank allOnesRankWitnessCode = 2 := by
  have hne : ∀ c ∈ allOnesRankWitnessCode, ∃ k : Fin 3, k ≠ 2 ∧ k ∈ c := fun c hc ↦ by
    rcases mem_allOnesRankWitnessCode_iff.mp hc with rfl | rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  have hinv := codeBoolRank_deleteNeuron_of_isRedundantTo_empty
    isRedundantTo_allOnesRankWitnessCode hne
  have hdel : deleteNeuron allOnesRankWitnessCode 2 = ({{0}, {1}, {0, 1}} : NeuralCode 2) := by
    have hdw : ∀ s : Finset (Fin 3),
        deleteNeuronWord 2 s = Finset.univ.filter (fun j : Fin 2 ↦ (2 : Fin 3).succAbove j ∈ s) :=
      fun s ↦ Finset.ext fun j ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_deleteNeuronWord_iff]
    ext d; rw [mem_deleteNeuron_iff, allOnesRankWitnessCode_def]; simp_rw [hdw]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases show s = {0, 2} ∨ s = {1, 2} ∨ s = {0, 1, 2} by simpa using hs with
        rfl | rfl | rfl <;> decide
    · intro hd
      rcases show d = {0} ∨ d = {1} ∨ d = {0, 1} by simpa using hd with rfl | rfl | rfl
      · exact ⟨{0, 2}, by simp, by decide⟩
      · exact ⟨{1, 2}, by simp, by decide⟩
      · exact ⟨{0, 1, 2}, by simp, by decide⟩
  let M' : Matrix (Fin 3) (Fin 2) BoolSemifield := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
  have hM' : RepresentsCode M' ({{0}, {1}, {0, 1}} : NeuralCode 2) := by
    rw [representsCode_iff, matrixCode_def]; ext c
    have hrow : ∀ r : Fin 3, boolVecSupport (M' r) = ![{0}, {1}, {0, 1}] r := fun r ↦ by
      ext i; rw [mem_boolVecSupport_iff]; fin_cases r <;> fin_cases i <;> simp [M']
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hrow, Fin.exists_fin_succ, Fin.isValue,
      IsEmpty.exists_iff, or_false, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hrank : codeBoolRank (deleteNeuron allOnesRankWitnessCode 2) = 2 := by
    rw [hdel, codeBoolRank_eq_boolRank_of_representsCode hM']
    refine le_antisymm (boolRank_le_cols M') ?_
    by_contra hlt
    obtain ⟨V, H, hprod⟩ := isBoolRankFactorization_iff.mp
      (boolRank_le_iff.mp (Nat.lt_succ_iff.mp (not_le.mp hlt)))
    have h00 : M' 0 0 = 1 := by simp [M']
    have h01 : M' 0 1 = 0 := by simp [M']
    have h11 : M' 1 1 = 1 := by simp [M']
    rw [hprod, Matrix.mul_apply, Fin.sum_univ_one, boolSemifield_mul_eq_one_iff] at h00 h11
    rw [hprod, Matrix.mul_apply, Fin.sum_univ_one, boolSemifield_mul_eq_zero_iff] at h01
    rcases h01 with hv | hh
    · exact boolSemifield_zero_ne_one (hv.symm.trans h00.1)
    · exact boolSemifield_zero_ne_one (hh.symm.trans h11.2)
  exact ⟨isRedundantTo_allOnesRankWitnessCode, hne, hinv, hinv.symm.trans hrank⟩

/-! ### Non-simply redundant neuron bound (`2^λ - 1`) and disproof of Conjecture 7.3 -/

/-- The finite set of non-simply redundant neurons of `C`. -/
noncomputable def nonSimplyRedundantNeurons {n : ℕ} (C : NeuralCode n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i ↦ IsRedundantNeuron C i ∧ ¬ IsSimplyRedundantNeuron C i)

@[simp] theorem mem_nonSimplyRedundantNeurons_iff {n : ℕ} {C : NeuralCode n} {i : Fin n} :
    i ∈ nonSimplyRedundantNeurons C ↔ IsRedundantNeuron C i ∧ ¬ IsSimplyRedundantNeuron C i := by
  classical
  simp [nonSimplyRedundantNeurons]

private theorem univ_mem_reducedCode_forall_mem {n : ℕ} {C : NeuralCode n}
    (hu : Finset.univ ∈ reducedCode C) :
    ∃ c₀ ∈ C, ∀ k : Fin n, ¬ IsTrivialNeuron C k → k ∈ c₀ := by
  let e := reductionIso C
  let c₀ := e.invMorphism ⟨Finset.univ, hu⟩
  refine ⟨c₀.1, c₀.2, fun k hk ↦ ?_⟩
  have hne : (simpleTrunk C k).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt isTrivialNeuron_iff.mpr hk)
  let Sk := e.invMorphism.preimage (simpleTrunk C k)
  have hSk_trunk : IsTrunk (reducedCode C) Sk := e.invMorphism.preimage_simpleTrunk_isTrunk k
  obtain ⟨c, hc⟩ := hne
  let d := e ⟨c, (IsTrunk.simpleTrunk C k).subset hc⟩
  have hc_eq : (e.invMorphism d).1 = c := congrArg Subtype.val (e.left_inv _)
  have hSk_ne : Sk.Nonempty :=
    ⟨d.1, CodeMorphism.mem_preimage_iff.mpr ⟨d.2, by rw [hc_eq]; exact hc⟩⟩
  have hSk_eq := trunk_codeRoot_eq_of_nonempty hSk_trunk hSk_ne
  have hu_Sk : Finset.univ ∈ Sk := by
    rw [hSk_eq, mem_trunk_iff]
    exact ⟨hu, Finset.subset_univ _⟩
  exact (mem_simpleTrunk_iff.mp (CodeMorphism.mem_preimage_iff.mp hu_Sk).2).2

/-- Upper bound `ℓ ≤ 2^λ(C) - 1` on the number of non-simply redundant neurons of `C`. -/
theorem card_nonSimplyRedundantNeurons_le {n : ℕ} (C : NeuralCode n) :
    (nonSimplyRedundantNeurons C).card ≤ 2 ^ minNeuronNum C - 1 := by
  classical
  let e := reductionIso C
  let Tmap : Fin n → NeuralCode (reduceDim C) := fun i ↦ e.invMorphism.preimage (simpleTrunk C i)
  let rootMap : Fin n → Finset (Fin (reduceDim C)) :=
    fun i ↦ if (Tmap i).Nonempty then codeRoot (Tmap i) else Finset.univ
  have hnot_empty_C : C ≠ ∅ ∨ nonSimplyRedundantNeurons C = ∅ := by
    by_cases hC : C = ∅
    · right
      ext i
      simp only [mem_nonSimplyRedundantNeurons_iff, Finset.notMem_empty, iff_false, not_and,
        not_not]
      intro _
      refine isSimplyRedundantNeuron_iff.mpr ⟨∅, by simp, isRedundantTo_iff.mpr
        ⟨Finset.notMem_empty i, by subst hC; ext c; simp⟩⟩
    · exact Or.inl hC
  rcases hnot_empty_C with _ | hemp
  · have hT_trunk : ∀ i, IsTrunk (reducedCode C) (Tmap i) :=
      fun i ↦ e.invMorphism.preimage_simpleTrunk_isTrunk i
    have hinv_surj : Function.Surjective e.invMorphism := fun c ↦ ⟨e c, e.left_inv c⟩
    have hT_inj : Set.InjOn Tmap (nonSimplyRedundantNeurons C : Set (Fin n)) :=
      fun i hi j _ hEq ↦ by
        by_contra hne
        have hst : simpleTrunk C i = simpleTrunk C j :=
          e.invMorphism.preimage_surjective_injective hinv_surj
            (IsTrunk.simpleTrunk C i).subset (IsTrunk.simpleTrunk C j).subset hEq
        have hsr : IsSimplyRedundantNeuron C i := isSimplyRedundantNeuron_iff.mpr
          ⟨{j}, by simp, isRedundantTo_iff.mpr ⟨Finset.mem_singleton.not.mpr hne,
            hst.trans (simpleTrunk_def C j)⟩⟩
        exact (mem_nonSimplyRedundantNeurons_iff.mp (Finset.mem_coe.mp hi)).2 hsr
    have hT_ne_self : ∀ i ∈ nonSimplyRedundantNeurons C, Tmap i ≠ reducedCode C := by
      intro i hi hEq
      have hst : simpleTrunk C i = C := by
        have himg := congrArg e.toMorphism.preimage hEq
        have hleft : e.toMorphism.preimage (Tmap i) = simpleTrunk C i :=
          e.inv_preimage_preimage (IsTrunk.simpleTrunk C i).subset
        have hright : e.toMorphism.preimage (reducedCode C) = C := CodeMorphism.preimage_self _
        rw [hleft, hright] at himg
        exact himg
      have hsr : IsSimplyRedundantNeuron C i := isSimplyRedundantNeuron_iff.mpr
        ⟨∅, by simp, isRedundantTo_iff.mpr ⟨Finset.notMem_empty i, by rw [hst, trunk_empty]⟩⟩
      exact (mem_nonSimplyRedundantNeurons_iff.mp hi).2 hsr
    have hT_empty_univ : ∀ i ∈ nonSimplyRedundantNeurons C,
        Tmap i = ∅ → Finset.univ ∉ reducedCode C := by
      intro i hi hTi hu
      obtain ⟨σ, hσ⟩ := isRedundantNeuron_iff.mp (mem_nonSimplyRedundantNeurons_iff.mp hi).1
      obtain ⟨hiσ, htr⟩ := isRedundantTo_iff.mp hσ
      have hst0 : simpleTrunk C i = ∅ := by
        ext c
        simp only [Finset.notMem_empty, iff_false]
        intro hc
        let d := e ⟨c, (IsTrunk.simpleTrunk C i).subset hc⟩
        have hc_eq : (e.invMorphism d).1 = c := congrArg Subtype.val (e.left_inv _)
        have hd_mem : d.1 ∈ Tmap i :=
          CodeMorphism.mem_preimage_iff.mpr ⟨d.2, by rw [hc_eq]; exact hc⟩
        rw [hTi] at hd_mem
        exact Finset.notMem_empty _ hd_mem
      obtain ⟨c₀, hc₀, hc₀_mem⟩ := univ_mem_reducedCode_forall_mem hu
      have hnot_sub : ¬ σ ⊆ c₀ := fun hsub ↦ by
        have hmem : c₀ ∈ trunk C σ := mem_trunk_iff.mpr ⟨hc₀, hsub⟩
        rw [← htr, hst0] at hmem
        exact Finset.notMem_empty _ hmem
      obtain ⟨k, hkσ, hk_not⟩ := Finset.not_subset.mp hnot_sub
      have hkt : IsTrivialNeuron C k := by
        by_contra hnt; exact hk_not (hc₀_mem k hnt)
      have hki : k ≠ i := fun h ↦ hiσ (h ▸ hkσ)
      have hsr : IsSimplyRedundantNeuron C i := isSimplyRedundantNeuron_iff.mpr
        ⟨{k}, by simp, isRedundantTo_iff.mpr ⟨Finset.mem_singleton.not.mpr hki.symm, by
          calc
            simpleTrunk C i = ∅ := hst0
            _ = simpleTrunk C k := (isTrivialNeuron_iff.mp hkt).symm
            _ = trunk C {k} := simpleTrunk_def C k⟩⟩
      exact (mem_nonSimplyRedundantNeurons_iff.mp hi).2 hsr
    have htrunk_rootMap : ∀ i ∈ nonSimplyRedundantNeurons C,
        trunk (reducedCode C) (rootMap i) = Tmap i := by
      intro i hi
      dsimp only [rootMap]
      split_ifs with hne
      · exact (trunk_codeRoot_eq_of_nonempty (hT_trunk i) hne).symm
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne]
        have hnu := hT_empty_univ i hi hne
        ext d
        simp only [mem_trunk_iff, Finset.notMem_empty, iff_false, not_and]
        intro hd hsub
        have hdu : d = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ hsub (Finset.mem_univ x)
        exact hnu (hdu ▸ hd)
    have hroot_mem : ∀ i ∈ nonSimplyRedundantNeurons C,
        rootMap i ∈ (Finset.univ : Finset (Fin (reduceDim C))).powerset.erase ∅ := by
      intro i hi
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
      intro hemp_r
      have htr := htrunk_rootMap i hi
      rw [hemp_r, trunk_empty] at htr
      exact hT_ne_self i hi htr.symm
    have hroot_inj : Set.InjOn rootMap (nonSimplyRedundantNeurons C : Set (Fin n)) :=
      fun i hi j hj hEq ↦ hT_inj hi hj (by
        rw [← htrunk_rootMap i (Finset.mem_coe.mp hi),
          ← htrunk_rootMap j (Finset.mem_coe.mp hj), hEq])
    have hcard := Finset.card_le_card_of_injOn rootMap
      (fun i hi ↦ Finset.mem_coe.mpr (hroot_mem i hi)) hroot_inj
    have hpow : ((Finset.univ : Finset (Fin (reduceDim C))).powerset.erase ∅).card =
        2 ^ reduceDim C - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
        Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    rwa [hpow, ← minNeuronNum_eq_reduceDim] at hcard
  · rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-- Conjecture asserting that for every code `C`,
`codeBoolRank C = codeBoolRank (reducedCode C) + ℓ`, where `ℓ` is the number of non-simply
redundant neurons in `C`. -/
def RedundancyRankConjecture : Prop :=
  ∀ {n : ℕ} (C : NeuralCode n),
    codeBoolRank C = codeBoolRank (reducedCode C) + (nonSimplyRedundantNeurons C).card

theorem redundancyRankConjecture_iff :
    RedundancyRankConjecture ↔
      ∀ {n : ℕ} (C : NeuralCode n),
        codeBoolRank C = codeBoolRank (reducedCode C) + (nonSimplyRedundantNeurons C).card := by
  rw [RedundancyRankConjecture]

theorem codeBoolRank_image_map {n r : ℕ} (C : NeuralCode n) (π : Fin n ≃ Fin r) :
    codeBoolRank (C.image (Finset.map π.toEmbedding)) = codeBoolRank C := by
  let M := Classical.choose (exists_representsCode C)
  have hM : RepresentsCode M C := Classical.choose_spec (exists_representsCode C)
  let D : NeuralCode r := C.image (Finset.map π.toEmbedding)
  let M' : Matrix (Fin C.card) (Fin r) BoolSemifield :=
    Matrix.of fun row j ↦ M row (π.symm j)
  have hM' : RepresentsCode M' D := by
    rw [representsCode_iff, matrixCode_def]
    ext d
    simp only [D, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨row, rfl⟩
      refine ⟨boolVecSupport (M row), (mem_code_iff_exists_row hM).mpr ⟨row, rfl⟩, ?_⟩
      ext j
      simp [mem_boolVecSupport_iff, M']
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨row, hrow⟩ := (mem_code_iff_exists_row hM).mp hc
      refine ⟨row, Finset.ext fun j ↦ ?_⟩
      simp [mem_boolVecSupport_iff, M', ← hrow]
  rw [codeBoolRank_eq_boolRank_of_representsCode hM,
    codeBoolRank_eq_boolRank_of_representsCode hM']
  refine le_antisymm ?_ ?_
  · obtain ⟨V, H, hprod⟩ := isBoolRankFactorization_iff.mp (boolRank_spec M)
    let H₀ : Matrix (Fin (boolRank M)) (Fin r) BoolSemifield :=
      Matrix.of fun a j ↦ H a (π.symm j)
    refine boolRank_le_iff.mpr (isBoolRankFactorization_iff.mpr
      ⟨V, H₀, Matrix.ext fun row j ↦ ?_⟩)
    change M row (π.symm j) = (V * H₀) row j
    rw [congrFun (congrFun hprod row) (π.symm j), Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [H₀]
  · obtain ⟨V, H', hprod⟩ := isBoolRankFactorization_iff.mp (boolRank_spec M')
    let H₁ : Matrix (Fin (boolRank M')) (Fin n) BoolSemifield :=
      Matrix.of fun a i ↦ H' a (π i)
    refine boolRank_le_iff.mpr (isBoolRankFactorization_iff.mpr
      ⟨V, H₁, Matrix.ext fun row i ↦ ?_⟩)
    have hM'_eq : M' row (π i) = M row i := by simp [M']
    have hprod_eq := congrFun (congrFun hprod row) (π i)
    rw [hM'_eq] at hprod_eq
    rw [hprod_eq, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [H₁]

theorem codeBoolRank_eq_of_codesIso_isReduced {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (hC : IsReduced C) (hD : IsReduced D) (h : CodesIso C D) :
    codeBoolRank C = codeBoolRank D := by
  obtain ⟨π, _, hDeq⟩ := isReduced_codeIso_exists_equiv hC hD (codesIso_iff.mp h).some
  rw [hDeq, codeBoolRank_image_map C π]

theorem codeBoolRank_reducedCode_eq_of_isReduced_iso {n r : ℕ} {C : NeuralCode n}
    {D : NeuralCode r} (hD : IsReduced D) (h : CodesIso C D) :
    codeBoolRank (reducedCode C) = codeBoolRank D :=
  codeBoolRank_eq_of_codesIso_isReduced (isReduced_reducedCode C) hD
    ((CodesIso.symm (codesIso_iff.mpr ⟨reductionIso C⟩)).trans h)

/-- Witness code `{{0, 1, 3}, {0, 2}, {1, 2}} ⊆ 2^[4]` with `1` non-simply redundant neuron whose
reduced core already has Boolean rank `3`, refuting `RedundancyRankConjecture`. -/
def redundancyConjCounterexample : NeuralCode 4 := {{0, 1, 3}, {0, 2}, {1, 2}}

theorem redundancyConjCounterexample_def :
    redundancyConjCounterexample = {{0, 1, 3}, {0, 2}, {1, 2}} := by
  rw [redundancyConjCounterexample]

@[simp] theorem mem_redundancyConjCounterexample_iff {c : Finset (Fin 4)} :
    c ∈ redundancyConjCounterexample ↔ c = {0, 1, 3} ∨ c = {0, 2} ∨ c = {1, 2} := by
  simp [redundancyConjCounterexample]

private def redundancyConjCore : NeuralCode 3 := {{0, 1}, {0, 2}, {1, 2}}

private theorem isReduced_redundancyConjCore : IsReduced redundancyConjCore := by
  rw [isReduced_iff]
  refine ⟨fun i htriv ↦ ?_, fun i hred ↦ ?_⟩
  · rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem] at htriv
    fin_cases i
    · exact htriv {0, 1} (mem_simpleTrunk_iff.mpr ⟨by simp [redundancyConjCore], by decide⟩)
    · exact htriv {0, 1} (mem_simpleTrunk_iff.mpr ⟨by simp [redundancyConjCore], by decide⟩)
    · exact htriv {0, 2} (mem_simpleTrunk_iff.mpr ⟨by simp [redundancyConjCore], by decide⟩)
  · obtain ⟨σ, hr⟩ := isRedundantNeuron_iff.mp hred
    obtain ⟨hiσ, htr⟩ := isRedundantTo_iff.mp hr
    have hmem : ∀ c ∈ ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3))),
        i ∈ c ↔ σ ⊆ c := fun c hc ↦ by
      have hext := Finset.ext_iff.mp htr c
      simpa [mem_simpleTrunk_iff, mem_trunk_iff, redundancyConjCore, hc] using hext
    have hdec : ∀ (a : Fin 3) (τ : Finset (Fin 3)),
        ¬ (a ∉ τ ∧ ∀ c ∈ ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} :
          Finset (Finset (Fin 3))), a ∈ c ↔ τ ⊆ c) := by decide
    exact hdec i σ ⟨hiσ, hmem⟩

private theorem codeBoolRank_redundancyConjCore : codeBoolRank redundancyConjCore = 3 := by
  let M : Matrix (Fin 3) (Fin 3) BoolSemifield :=
    Matrix.of ![![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]
  have hM : RepresentsCode M redundancyConjCore := by
    rw [representsCode_iff, matrixCode_def]
    ext c
    have hrow : ∀ r : Fin 3, boolVecSupport (M r) = ![{0, 1}, {0, 2}, {1, 2}] r := by
      intro r; ext i; rw [mem_boolVecSupport_iff]
      fin_cases r <;> fin_cases i <;> simp [M]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hrow, Fin.exists_fin_succ, Fin.isValue,
      IsEmpty.exists_iff, or_false, Matrix.cons_val_zero, Matrix.cons_val_succ,
      redundancyConjCore, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [codeBoolRank_eq_boolRank_of_representsCode hM]
  refine le_antisymm (boolRank_le_rows M) ?_
  by_contra hlt
  have hle2 : boolRank M ≤ 2 := Nat.lt_succ_iff.mp (not_le.mp hlt)
  obtain ⟨V, H, hprod⟩ := isBoolRankFactorization_iff.mp (boolRank_le_iff.mp hle2)
  have h00 : M 0 0 = 1 := by simp [M]
  have h02 : M 0 2 = 0 := by simp [M]
  have h20 : M 2 0 = 0 := by simp [M]
  have h21 : M 2 1 = 1 := by simp [M]
  have h11 : M 1 1 = 0 := by simp [M]
  have h12 : M 1 2 = 1 := by simp [M]
  rw [hprod, Matrix.mul_apply, boolSemifield_sum_eq_one_iff] at h00 h21 h12
  rw [hprod, Matrix.mul_apply, Finset.sum_eq_zero_iff_of_isZeroSumFree] at h02 h20 h11
  obtain ⟨a₀, _, ha₀⟩ := h00
  obtain ⟨hV0, hH00⟩ := (boolSemifield_mul_eq_one_iff _ _).mp ha₀
  have hH02 : H a₀ 2 = 0 :=
    ((boolSemifield_mul_eq_zero_iff _ _).mp (h02 a₀ (Finset.mem_univ _))).resolve_left
      fun h ↦ boolSemifield_zero_ne_one (h.symm.trans hV0)
  have hV20 : V 2 a₀ = 0 :=
    ((boolSemifield_mul_eq_zero_iff _ _).mp (h20 a₀ (Finset.mem_univ _))).resolve_right
      fun h ↦ boolSemifield_zero_ne_one (h.symm.trans hH00)
  obtain ⟨a₁, _, ha₁⟩ := h21
  obtain ⟨hV21, hH11⟩ := (boolSemifield_mul_eq_one_iff _ _).mp ha₁
  have hne10 : a₁ ≠ a₀ := fun h ↦ boolSemifield_zero_ne_one (hV20.symm.trans (h ▸ hV21))
  have hV11 : V 1 a₁ = 0 :=
    ((boolSemifield_mul_eq_zero_iff _ _).mp (h11 a₁ (Finset.mem_univ _))).resolve_right
      fun h ↦ boolSemifield_zero_ne_one (h.symm.trans hH11)
  obtain ⟨a₂, _, ha₂⟩ := h12
  obtain ⟨hV12, hH22⟩ := (boolSemifield_mul_eq_one_iff _ _).mp ha₂
  have hne20 : a₂ ≠ a₀ := fun h ↦ boolSemifield_zero_ne_one (hH02.symm.trans (h ▸ hH22))
  have hne21 : a₂ ≠ a₁ := fun h ↦ boolSemifield_zero_ne_one (hV11.symm.trans (h ▸ hV12))
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> simp_all

theorem redundancyConjCounterexample_witness :
    (nonSimplyRedundantNeurons redundancyConjCounterexample).card = 1 ∧
      codeBoolRank redundancyConjCounterexample = 3 ∧
      codeBoolRank (reducedCode redundancyConjCounterexample) = 3 := by
  have hred3 : IsRedundantTo redundancyConjCounterexample 3 {0, 1} := by
    refine isRedundantTo_iff.mpr ⟨by decide, ?_⟩
    ext c; rw [mem_simpleTrunk_iff, mem_trunk_iff, mem_redundancyConjCounterexample_iff]
    constructor <;> rintro ⟨hc, hcond⟩ <;> refine ⟨hc, ?_⟩ <;>
      rcases hc with rfl | rfl | rfl <;> revert hcond <;> decide
  have hnsr3 : ¬ IsSimplyRedundantNeuron redundancyConjCounterexample 3 := by
    intro hsr
    obtain ⟨σ, hcard, hred⟩ := isSimplyRedundantNeuron_iff.mp hsr
    obtain ⟨h3σ, htr⟩ := isRedundantTo_iff.mp hred
    have hmem : ∀ c ∈ ({({0, 1, 3} : Finset (Fin 4)), {0, 2}, {1, 2}} :
        Finset (Finset (Fin 4))), (3 : Fin 4) ∈ c ↔ σ ⊆ c := fun c hc ↦ by
      have hext := Finset.ext_iff.mp htr c
      simpa [mem_simpleTrunk_iff, mem_trunk_iff, redundancyConjCounterexample_def, hc] using hext
    have hdec : ∀ τ : Finset (Fin 4), ¬ (τ.card ≤ 1 ∧ (3 : Fin 4) ∉ τ ∧
        ∀ c ∈ ({({0, 1, 3} : Finset (Fin 4)), {0, 2}, {1, 2}} : Finset (Finset (Fin 4))),
          (3 : Fin 4) ∈ c ↔ τ ⊆ c) := by decide
    exact hdec σ ⟨hcard, h3σ, hmem⟩
  have hnot012 : ∀ a : Fin 4, a ≠ 3 → ¬ IsRedundantNeuron redundancyConjCounterexample a := by
    intro a ha hred
    obtain ⟨σ, hr⟩ := isRedundantNeuron_iff.mp hred
    obtain ⟨haσ, htr⟩ := isRedundantTo_iff.mp hr
    have hmem : ∀ c ∈ ({({0, 1, 3} : Finset (Fin 4)), {0, 2}, {1, 2}} :
        Finset (Finset (Fin 4))), a ∈ c ↔ σ ⊆ c := fun c hc ↦ by
      have hext := Finset.ext_iff.mp htr c
      simpa [mem_simpleTrunk_iff, mem_trunk_iff, redundancyConjCounterexample_def, hc] using hext
    have hdec : ∀ (x : Fin 4) (τ : Finset (Fin 4)), x ≠ 3 →
        ¬ (x ∉ τ ∧ ∀ c ∈ ({({0, 1, 3} : Finset (Fin 4)), {0, 2}, {1, 2}} :
          Finset (Finset (Fin 4))), x ∈ c ↔ τ ⊆ c) := by decide
    exact hdec a σ ha ⟨haσ, hmem⟩
  have hset : nonSimplyRedundantNeurons redundancyConjCounterexample = {3} := by
    ext a
    rw [mem_nonSimplyRedundantNeurons_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, _⟩
      by_contra hne
      exact hnot012 a hne hr
    · rintro rfl
      exact ⟨isRedundantNeuron_iff.mpr ⟨{0, 1}, hred3⟩, hnsr3⟩
  have hdel : deleteNeuron redundancyConjCounterexample 3 = redundancyConjCore := by
    have hdw : ∀ s : Finset (Fin 4),
        deleteNeuronWord 3 s =
          Finset.univ.filter (fun j : Fin 3 ↦ (3 : Fin 4).succAbove j ∈ s) :=
      fun s ↦ Finset.ext fun j ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_deleteNeuronWord_iff]
    ext d
    rw [mem_deleteNeuron_iff, redundancyConjCounterexample_def]
    simp_rw [hdw]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases show s = {0, 1, 3} ∨ s = {0, 2} ∨ s = {1, 2} by simpa using hs with
        rfl | rfl | rfl
      · simp only [redundancyConjCore, Finset.mem_insert, Finset.mem_singleton]; decide
      · simp only [redundancyConjCore, Finset.mem_insert, Finset.mem_singleton]; decide
      · simp only [redundancyConjCore, Finset.mem_insert, Finset.mem_singleton]; decide
    · intro hd
      rcases show d = {0, 1} ∨ d = {0, 2} ∨ d = {1, 2} by simpa [redundancyConjCore] using hd with
        rfl | rfl | rfl
      · exact ⟨{0, 1, 3}, by simp, by decide⟩
      · exact ⟨{0, 2}, by simp, by decide⟩
      · exact ⟨{1, 2}, by simp, by decide⟩
  have hiso : CodesIso redundancyConjCounterexample redundancyConjCore := by
    have hr3 := isRedundantNeuron_iff.mpr ⟨{0, 1}, hred3⟩
    exact codesIso_iff.mpr ⟨hdel ▸ deleteNeuronIso_of_redundant redundancyConjCounterexample 3 hr3⟩
  have hred_eq : codeBoolRank (reducedCode redundancyConjCounterexample) = 3 :=
    (codeBoolRank_reducedCode_eq_of_isReduced_iso isReduced_redundancyConjCore hiso).trans
      codeBoolRank_redundancyConjCore
  have hrank : codeBoolRank redundancyConjCounterexample = 3 := by
    have hle : codeBoolRank redundancyConjCounterexample ≤ 3 :=
      (codeBoolRank_le_min redundancyConjCounterexample).trans
        (by rw [show redundancyConjCounterexample.card = 3 from by decide]; exact min_le_left 3 4)
    have hge : 3 ≤ codeBoolRank redundancyConjCounterexample := by
      rw [← codeBoolRank_redundancyConjCore, ← hdel]
      exact codeBoolRank_deleteNeuron_le redundancyConjCounterexample 3
    exact le_antisymm hle hge
  refine ⟨by rw [hset, Finset.card_singleton], hrank, hred_eq⟩

/-- Negation of `RedundancyRankConjecture`. -/
theorem not_redundancyRankConjecture : ¬ RedundancyRankConjecture := by
  intro hconj
  have hw := redundancyConjCounterexample_witness
  have heq := hconj redundancyConjCounterexample
  omega

/-- Second witness refuting `RedundancyRankConjecture`, with `0` non-simply redundant neurons:
`{∅, {0}, {1}, {0, 1, 2, 3}}` has mutually redundant neurons `2` and `3`, `codeBoolRank = 3`, and
`codeBoolRank (reducedCode _) = 2`. -/
def redundancyConjCounterexampleZero : NeuralCode 4 := {∅, {0}, {1}, {0, 1, 2, 3}}

theorem redundancyConjCounterexampleZero_def :
    redundancyConjCounterexampleZero = {∅, {0}, {1}, {0, 1, 2, 3}} := by
  rw [redundancyConjCounterexampleZero]

@[simp] theorem mem_redundancyConjCounterexampleZero_iff {c : Finset (Fin 4)} :
    c ∈ redundancyConjCounterexampleZero ↔ c = ∅ ∨ c = {0} ∨ c = {1} ∨ c = {0, 1, 2, 3} := by
  simp [redundancyConjCounterexampleZero]

theorem redundancyConjCounterexampleZero_witness :
    (nonSimplyRedundantNeurons redundancyConjCounterexampleZero).card = 0 ∧
      codeBoolRank redundancyConjCounterexampleZero = 3 ∧
      codeBoolRank (reducedCode redundancyConjCounterexampleZero) = 2 := by
  have h23 : IsRedundantTo redundancyConjCounterexampleZero 2 {3} := by
    refine isRedundantTo_iff.mpr ⟨by decide, ?_⟩
    ext c; simp only [mem_simpleTrunk_iff, mem_trunk_iff, mem_redundancyConjCounterexampleZero_iff]
    constructor <;> rintro ⟨hc, hcond⟩ <;> refine ⟨hc, ?_⟩ <;>
      rcases hc with rfl | rfl | rfl | rfl <;> revert hcond <;> decide
  have h32 : IsRedundantTo redundancyConjCounterexampleZero 3 {2} := by
    refine isRedundantTo_iff.mpr ⟨by decide, ?_⟩
    ext c; simp only [mem_simpleTrunk_iff, mem_trunk_iff, mem_redundancyConjCounterexampleZero_iff]
    constructor <;> rintro ⟨hc, hcond⟩ <;> refine ⟨hc, ?_⟩ <;>
      rcases hc with rfl | rfl | rfl | rfl <;> revert hcond <;> decide
  have hdel3 : deleteNeuron redundancyConjCounterexampleZero 3 = example61CodeC' := by
    have hdw : ∀ s : Finset (Fin 4),
        deleteNeuronWord 3 s =
          Finset.univ.filter (fun j : Fin 3 ↦ (3 : Fin 4).succAbove j ∈ s) :=
      fun s ↦ Finset.ext fun j ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_deleteNeuronWord_iff]
    ext d
    rw [mem_deleteNeuron_iff, redundancyConjCounterexampleZero_def, example61CodeC'_def]
    simp_rw [hdw]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases show s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {0, 1, 2, 3} by simpa using hs with
        rfl | rfl | rfl | rfl <;> decide
    · intro hd
      rcases show d = ∅ ∨ d = {0} ∨ d = {1} ∨ d = {0, 1, 2} by simpa using hd with
        rfl | rfl | rfl | rfl
      · exact ⟨∅, by simp, by decide⟩
      · exact ⟨{0}, by simp, by decide⟩
      · exact ⟨{1}, by simp, by decide⟩
      · exact ⟨{0, 1, 2, 3}, by simp, by decide⟩
  have hrank : codeBoolRank redundancyConjCounterexampleZero = 3 := by
    rw [← codeBoolRank_deleteNeuron_of_singleton_redundant h32, hdel3]
    exact codeBoolRank_example61CodeC'
  have hnsr : nonSimplyRedundantNeurons redundancyConjCounterexampleZero = ∅ := by
    ext a
    simp only [mem_nonSimplyRedundantNeurons_iff, Finset.notMem_empty, iff_false, not_and]
    intro hr
    have hnot01 : ∀ x : Fin 4, x = 0 ∨ x = 1 →
        ¬ IsRedundantNeuron redundancyConjCounterexampleZero x := by
      intro x hx hrx
      obtain ⟨σ, hσ⟩ := isRedundantNeuron_iff.mp hrx
      obtain ⟨hxσ, htr⟩ := isRedundantTo_iff.mp hσ
      have hmem : ∀ c ∈ ({∅, {0}, {1}, {0, 1, 2, 3}} : Finset (Finset (Fin 4))),
          x ∈ c ↔ σ ⊆ c := fun c hc ↦ by
        have hext := Finset.ext_iff.mp htr c
        simpa [mem_simpleTrunk_iff, mem_trunk_iff, redundancyConjCounterexampleZero_def, hc]
          using hext
      have hdec : ∀ (y : Fin 4) (τ : Finset (Fin 4)), (y = 0 ∨ y = 1) →
          ¬ (y ∉ τ ∧ ∀ c ∈ ({∅, {0}, {1}, {0, 1, 2, 3}} : Finset (Finset (Fin 4))),
            y ∈ c ↔ τ ⊆ c) := by decide
      exact hdec x σ hx ⟨hxσ, hmem⟩
    fin_cases a
    · exact absurd hr (hnot01 0 (Or.inl rfl))
    · exact absurd hr (hnot01 1 (Or.inr rfl))
    · exact not_not.mpr (isSimplyRedundantNeuron_iff.mpr ⟨{3}, by simp, h23⟩)
    · exact not_not.mpr (isSimplyRedundantNeuron_iff.mpr ⟨{2}, by simp, h32⟩)
  have hredC : IsReduced example61CodeC := by
    rw [isReduced_iff]
    refine ⟨fun i htriv ↦ ?_, fun i hred ↦ ?_⟩
    · rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem] at htriv
      fin_cases i
      · exact htriv {0} (mem_simpleTrunk_iff.mpr
          ⟨mem_example61CodeC_iff.mpr (Or.inr (Or.inl rfl)), by decide⟩)
      · exact htriv {1} (mem_simpleTrunk_iff.mpr
          ⟨mem_example61CodeC_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), by decide⟩)
    · obtain ⟨σ, hσ⟩ := isRedundantNeuron_iff.mp hred
      obtain ⟨hiσ, htr⟩ := isRedundantTo_iff.mp hσ
      have hmem : ∀ c ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))),
          i ∈ c ↔ σ ⊆ c := fun c hc ↦ by
        have hext := Finset.ext_iff.mp htr c
        simpa [mem_simpleTrunk_iff, mem_trunk_iff, example61CodeC_def, hc] using hext
      have hdec : ∀ (x : Fin 2) (τ : Finset (Fin 2)),
          ¬ (x ∉ τ ∧ ∀ c ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))),
            x ∈ c ↔ τ ⊆ c) := by decide
      exact hdec i σ ⟨hiσ, hmem⟩
  have hiso0 : CodesIso redundancyConjCounterexampleZero example61CodeC := by
    have hiso3 : CodesIso redundancyConjCounterexampleZero example61CodeC' :=
      codesIso_iff.mpr ⟨hdel3 ▸ deleteNeuronIso_of_redundant redundancyConjCounterexampleZero 3
        (isRedundantNeuron_iff.mpr ⟨{2}, h32⟩)⟩
    exact hiso3.trans codesIso_example61
  have hred_eq : codeBoolRank (reducedCode redundancyConjCounterexampleZero) = 2 :=
    (codeBoolRank_reducedCode_eq_of_isReduced_iso hredC hiso0).trans codeBoolRank_example61CodeC
  refine ⟨by rw [hnsr, Finset.card_empty], hrank, hred_eq⟩

/-- Refutation of the upper bound `codeBoolRank C ≤ codeBoolRank (reducedCode C) + ℓ` via
`redundancyConjCounterexampleZero`. -/
theorem not_codeBoolRank_le_reduced_add_nonSimplyRedundant :
    ¬ (∀ {n : ℕ} (C : NeuralCode n),
      codeBoolRank C ≤ codeBoolRank (reducedCode C) + (nonSimplyRedundantNeurons C).card) := by
  intro hle
  have hw := redundancyConjCounterexampleZero_witness
  have h0 := hle redundancyConjCounterexampleZero
  omega

end Papers.arxiv_2603_10837
