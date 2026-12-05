module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolei Shao, Mengya Yue, "The unique limit
   subvariety of the max-plus variety and finite basis properties", arXiv:2609.25843,
   https://arxiv.org/abs/2609.25843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25843.Basic

/-!
# Odd-Cycle Subvarieties Above the Limit Variety of `TR6`

This module formalizes the odd-cycle terms `oddCycleTerm n hn`, the odd-cycle greatest-element
identities `sigmaOddEq n hn`, the triple-product-equals-square equation `tripleEqSq`, and the
finitely based odd-cycle varieties `varB N` defined by `sigmaB N`. Using a graph-walk parity
analysis connecting bipartite variable partitions and odd closed walks, we prove that the
intersection of all `varB N` (`N ≥ 1`) equals `aiVarietyOf TR6`, and characterize single-word
greatest-element identities `w + z ≈ w` (`z ∉ w.content`) across `TR6` and every `varB N`, all
proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25843.oddCycleTerm`, `Papers.arxiv_2609_25843.oddCycleLift`,
  `Papers.arxiv_2609_25843.oddCycleLastVar`, `Papers.arxiv_2609_25843.sigmaOddEq`,
  `Papers.arxiv_2609_25843.satisfiesEquation_sigmaOddEq_iff`.
- `Papers.arxiv_2609_25843.tripleEqSq`,
  `Papers.arxiv_2609_25843.satisfiesEquation_tripleEqSq_iff`,
  `Papers.arxiv_2609_25843.sigmaB`, `Papers.arxiv_2609_25843.varB`.
- `Papers.arxiv_2609_25843.isFinitelyBasedClass_varB`,
  `Papers.arxiv_2609_25843.varB_succ_le_varB`, `Papers.arxiv_2609_25843.antitone_varB`,
  `Papers.arxiv_2609_25843.satisfies_sigmaOddEq_TR6`,
  `Papers.arxiv_2609_25843.bundled_TR6_mem_varB`,
  `Papers.arxiv_2609_25843.iInf_varB_eq_aiVarietyOf_TR6`.
- `Papers.arxiv_2609_25843.satisfies_greatestWord_TR6_iff`,
  `Papers.arxiv_2609_25843.varB_models_greatestWord_iff`.

## Source correspondence

- Source file: `SY.tex`:
  - Section 2 (lines 120–130): equational properties of `TR6` and bipartite partition criterion.
  - Section 12 (, lines 1052–1087): odd-cycle identities `\sigma_n`, varieties
    `\mathcal{B}_N`, finite basedness, intersection equality `\bigcap_{N \ge 1} \mathcal{B}_N =
    \mathbf{V}(\mathrm{TR}_6)`, and characterization of greatest commutative words in Proposition
    12.1.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language CategoryTheory

namespace Papers.arxiv_2609_25843

/-! ### Odd-Cycle Terms, Defining Identities, and the Varieties `varB N` -/

section OddCycleVarieties

/-- Odd-cycle sum term `u^{(n)} = x₀ x₁ + x₁ x₂ + ⋯ + x_{2n} x₀` over `Fin (2 * n + 1)` for
`1 ≤ n`. -/
def oddCycleTerm (n : ℕ) (hn : 1 ≤ n) : addIdempSemiring.Term (Fin (2 * n + 1)) :=
  AddIdempSemiring.termListSum
    ((List.finRange (2 * n + 1)).map fun i ↦
      AddIdempSemiring.mulTerm (.var i)
        (.var ⟨(i.1 + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩))
    (List.length_pos_iff_ne_nil.mp (by rw [List.length_map, List.length_finRange]; omega))

/-- Definitional unfolding of `oddCycleTerm`. -/
theorem oddCycleTerm_def (n : ℕ) (hn : 1 ≤ n) :
    oddCycleTerm n hn =
      AddIdempSemiring.termListSum
        ((List.finRange (2 * n + 1)).map fun i ↦
          AddIdempSemiring.mulTerm (.var i)
            (.var ⟨(i.1 + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩))
        (List.length_pos_iff_ne_nil.mp
          (by rw [List.length_map, List.length_finRange]; omega)) := rfl

/-- Inclusion of the `2 * n + 1` cycle variables into `Fin (2 * n + 2)`. -/
def oddCycleLift (n : ℕ) : Fin (2 * n + 1) → Fin (2 * n + 2) :=
  fun i ↦ ⟨i.1, by omega⟩

/-- Definitional equality for `oddCycleLift`. -/
theorem oddCycleLift_def (n : ℕ) (i : Fin (2 * n + 1)) :
    oddCycleLift n i = ⟨i.1, by omega⟩ := rfl

/-- Underlying index of `oddCycleLift n i` is `i.1`. -/
@[simp, grind =] theorem val_oddCycleLift (n : ℕ) (i : Fin (2 * n + 1)) :
    (oddCycleLift n i).1 = i.1 := rfl

/-- Fresh variable `z = x_{2n+1}` in `Fin (2 * n + 2)` adjoined to `oddCycleTerm`. -/
def oddCycleLastVar (n : ℕ) : Fin (2 * n + 2) :=
  ⟨2 * n + 1, Nat.lt_succ_self _⟩

/-- Definitional equality for `oddCycleLastVar`. -/
theorem oddCycleLastVar_def (n : ℕ) :
    oddCycleLastVar n = ⟨2 * n + 1, Nat.lt_succ_self _⟩ := rfl

/-- Underlying index of `oddCycleLastVar n` is `2 * n + 1`. -/
@[simp, grind =] theorem val_oddCycleLastVar (n : ℕ) :
    (oddCycleLastVar n).1 = 2 * n + 1 := rfl

/-- Odd-cycle greatest-element identity `u^{(n)} + z ≈ u^{(n)}` in `2 * n + 2` variables for
`1 ≤ n`. -/
def sigmaOddEq (n : ℕ) (hn : 1 ≤ n) : addIdempSemiring.FinEquation :=
  ⟨2 * n + 2,
    AddIdempSemiring.addTerm ((oddCycleTerm n hn).relabel (oddCycleLift n))
      (.var (oddCycleLastVar n)),
    (oddCycleTerm n hn).relabel (oddCycleLift n)⟩

/-- Definitional equality for `sigmaOddEq`. -/
theorem sigmaOddEq_def (n : ℕ) (hn : 1 ≤ n) :
    sigmaOddEq n hn =
      ⟨2 * n + 2,
        AddIdempSemiring.addTerm ((oddCycleTerm n hn).relabel (oddCycleLift n))
          (.var (oddCycleLastVar n)),
        (oddCycleTerm n hn).relabel (oddCycleLift n)⟩ := rfl

/-- Left-hand term of `sigmaOddEq n hn`. -/
@[simp, grind =] theorem sigmaOddEq_lhs (n : ℕ) (hn : 1 ≤ n) :
    (sigmaOddEq n hn).2.1 =
      AddIdempSemiring.addTerm ((oddCycleTerm n hn).relabel (oddCycleLift n))
        (.var (oddCycleLastVar n)) := rfl

/-- Right-hand term of `sigmaOddEq n hn`. -/
@[simp, grind =] theorem sigmaOddEq_rhs (n : ℕ) (hn : 1 ≤ n) :
    (sigmaOddEq n hn).2.2 = (oddCycleTerm n hn).relabel (oddCycleLift n) := rfl

/-- Semantic characterization of `sigmaOddEq n hn` in a compatible `addIdempSemiring`-structure. -/
theorem satisfiesEquation_sigmaOddEq_iff {S : Type*} [Add S] [Mul S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    (n : ℕ) (hn : 1 ≤ n) :
    SatisfiesEquation S (sigmaOddEq n hn).2.1 (sigmaOddEq n hn).2.2 ↔
      ∀ v : Fin (2 * n + 2) → S,
        ((oddCycleTerm n hn).relabel (oddCycleLift n)).realize v +
          v (oddCycleLastVar n) =
          ((oddCycleTerm n hn).relabel (oddCycleLift n)).realize v := by
  change (∀ v : Fin (2 * n + 2) → S,
      (AddIdempSemiring.addTerm ((oddCycleTerm n hn).relabel (oddCycleLift n))
        (.var (oddCycleLastVar n))).realize v =
      ((oddCycleTerm n hn).relabel (oddCycleLift n)).realize v) ↔ _
  simp

/-- Three-variable equation `x₀ x₁ x₂ ≈ x₀^2` equating every triple product with a square. -/
def tripleEqSq : addIdempSemiring.FinEquation :=
  ⟨3, AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 2),
    powPosTerm (.var 0) 2⟩

/-- Definitional equality for `tripleEqSq`. -/
theorem tripleEqSq_def :
    tripleEqSq =
      ⟨3, AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 2),
        powPosTerm (.var 0) 2⟩ := rfl

/-- Semantic characterization of `tripleEqSq` in an additively idempotent semiring. -/
theorem satisfiesEquation_tripleEqSq_iff {S : Type*} [AddIdempSemiring S] :
    SatisfiesEquation S tripleEqSq.2.1 tripleEqSq.2.2 ↔
      ∀ x y z : S, (x * y) * z = x * x := by
  refine ⟨fun h x y z ↦ ?_, fun h ↦ ?_⟩
  · simpa [tripleEqSq_def] using h (![x, y, z] : Fin 3 → S)
  · rw [satisfiesEquation_iff]; change ∀ v : Fin 3 → S, _
    intro v; simpa [tripleEqSq_def] using h (v 0) (v 1) (v 2)

/-- Finite defining equation set `sigmaB N` consisting of `commAiAxioms`, `eqA`,
`greatestPowEq 2`, `tripleEqSq`, and `sigmaOddEq n` for `1 ≤ n ≤ N`. -/
def sigmaB (N : ℕ) : Finset addIdempSemiring.FinEquation :=
  insert eqA (insert (greatestPowEq 2) (insert tripleEqSq commAiAxioms)) ∪
    (Finset.Icc 1 N).attach.image fun n ↦
      sigmaOddEq n.1 (Finset.mem_Icc.mp n.2).1

/-- Definitional equality for `sigmaB`. -/
theorem sigmaB_def (N : ℕ) :
    sigmaB N =
      insert eqA (insert (greatestPowEq 2) (insert tripleEqSq commAiAxioms)) ∪
        (Finset.Icc 1 N).attach.image fun n ↦
          sigmaOddEq n.1 (Finset.mem_Icc.mp n.2).1 := rfl

/-- Equational variety `varB N` defined by the finite equation set `sigmaB N`. -/
def varB (N : ℕ) : AiVariety :=
  aiVarietyModels (sigmaB N : Set addIdempSemiring.FinEquation)

/-- Definitional equality for `varB`. -/
theorem varB_def (N : ℕ) :
    varB N = aiVarietyModels (sigmaB N : Set addIdempSemiring.FinEquation) := rfl

/-- Every variety `varB N` is finitely based. -/
theorem isFinitelyBasedClass_varB (N : ℕ) : IsFinitelyBasedClass (varB N : AiClass) :=
  isFinitelyBasedClass_modelsFinEquations_of_finite (sigmaB N).finite_toSet

/-- Inclusion `varB (N + 1) ≤ varB N` along the odd-cycle hierarchy. -/
theorem varB_succ_le_varB (N : ℕ) : varB (N + 1) ≤ varB N := by
  refine modelsFinEquations_anti (Finset.coe_subset.mpr ?_)
  intro e he
  rw [sigmaB_def, Finset.mem_union] at he ⊢
  rcases he with h0 | h1
  · exact Or.inl h0
  · right
    rcases Finset.mem_image.mp h1 with ⟨⟨n, hn⟩, _, rfl⟩
    have hn' : n ∈ Finset.Icc 1 (N + 1) := by
      rw [Finset.mem_Icc] at hn ⊢; omega
    exact Finset.mem_image.mpr ⟨⟨n, hn'⟩, Finset.mem_attach _ _, rfl⟩

/-- The sequence of varieties `varB` is antitone on `ℕ`. -/
theorem antitone_varB : Antitone varB :=
  antitone_nat_of_succ_le varB_succ_le_varB

/-! ### Satisfaction in `TR6`, Odd Closed Walks, and Intersection Theorem -/

private lemma commWordSupport_termListSum {α : Type*} [DecidableEq α]
    (l : List (addIdempSemiring.Term α)) (hl : l ≠ []) :
    commWordSupport (AddIdempSemiring.termListSum l hl) =
      l.toFinset.biUnion commWordSupport := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b s =>
      rw [AddIdempSemiring.termListSum_cons_cons, commWordSupport_addTerm,
        ih (List.cons_ne_nil b s)]
      ext w
      simp [List.toFinset_cons]

private lemma commWordSupport_oddCycleTerm (n : ℕ) (hn : 1 ≤ n) :
    commWordSupport (oddCycleTerm n hn) =
      Finset.univ.image fun i : Fin (2 * n + 1) ↦
        CommWord.of i * CommWord.of ⟨(i.1 + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩ := by
  rw [oddCycleTerm_def, commWordSupport_termListSum]
  ext w
  simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_univ]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hw⟩
    rw [commWordSupport_mulTerm, commWordSupport_var, commWordSupport_var] at hw
    simp only [Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_image, exists_eq_left] at hw
    exact ⟨i, hw⟩
  · rintro ⟨i, rfl⟩
    refine ⟨AddIdempSemiring.mulTerm (.var i)
        (.var ⟨(i.1 + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩), ⟨i, rfl⟩, ?_⟩
    simp

private def mapCommWord {α β : Type*} (f : α → β) (w : CommWord α) : CommWord β :=
  ⟨w.multiset.map f, by simp [w.ne_zero]⟩

private lemma mapCommWord_of {α β : Type*} (f : α → β) (a : α) :
    mapCommWord f (CommWord.of a) = CommWord.of (f a) :=
  CommWord.ext (by simp [mapCommWord])

private lemma mapCommWord_mul {α β : Type*} (f : α → β) (w₁ w₂ : CommWord α) :
    mapCommWord f (w₁ * w₂) = mapCommWord f w₁ * mapCommWord f w₂ :=
  CommWord.ext (by simp [mapCommWord])

private lemma commWordSupport_relabel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (t : addIdempSemiring.Term α) (f : α → β) :
    commWordSupport (t.relabel f) = (commWordSupport t).image (mapCommWord f) := by
  induction t using AddIdempSemiring.term_ind with
  | var a =>
    change commWordSupport (.var (f a)) = _
    rw [commWordSupport_var, commWordSupport_var, Finset.image_singleton, mapCommWord_of]
  | add t₁ t₂ ih₁ ih₂ =>
    rw [AddIdempSemiring.relabel_addTerm, commWordSupport_addTerm, commWordSupport_addTerm,
      Finset.image_union, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    rw [AddIdempSemiring.relabel_mulTerm, commWordSupport_mulTerm, commWordSupport_mulTerm,
      ih₁, ih₂]
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, rfl⟩
      exact ⟨u₁ * u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, mapCommWord_mul f u₁ u₂⟩
    · rintro ⟨_, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩
      exact ⟨mapCommWord f u₁, ⟨u₁, hu₁, rfl⟩, mapCommWord f u₂, ⟨u₂, hu₂, rfl⟩,
        (mapCommWord_mul f u₁ u₂).symm⟩

/-- `TR6` satisfies every odd-cycle greatest-element identity `sigmaOddEq n hn`. -/
theorem satisfies_sigmaOddEq_TR6 (n : ℕ) (hn : 1 ≤ n) :
    SatisfiesEquation TR6 (sigmaOddEq n hn).2.1 (sigmaOddEq n hn).2.2 := by
  by_contra hnot
  let u : addIdempSemiring.Term (Fin (2 * n + 2)) :=
    (oddCycleTerm n hn).relabel (oddCycleLift n)
  let q : CommWord (Fin (2 * n + 2)) := CommWord.of (oddCycleLastVar n)
  have hfail : ¬ SatisfiesEquation TR6 u (AddIdempSemiring.addTerm u q.toTerm) := by
    intro hsat; apply hnot
    rw [satisfiesEquation_sigmaOddEq_iff]
    intro v
    have hv := (hsat v).symm
    rwa [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, CommWord.eval_of] at hv
  obtain ⟨_, _, ⟨A, B, hdisj, _, hpart⟩, _⟩ := (not_satisfies_absorb_TR6_iff u q).mp hfail
  have hu_supp : commWordSupport u =
      Finset.univ.image fun i : Fin (2 * n + 1) ↦
        CommWord.of (oddCycleLift n i) *
          CommWord.of (oddCycleLift n ⟨(i.1 + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩) := by
    change commWordSupport ((oddCycleTerm n hn).relabel (oddCycleLift n)) = _
    rw [commWordSupport_relabel, commWordSupport_oddCycleTerm, Finset.image_image]
    refine Finset.image_congr fun i _ ↦ ?_
    rw [Function.comp_apply, mapCommWord_mul, mapCommWord_of, mapCommWord_of]
  have hmem_u : ∀ i : Fin (2 * n + 1),
      CommWord.of (oddCycleLift n i) *
        CommWord.of (oddCycleLift n ⟨(i.1 + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩) ∈
        commWordSupport u := fun i ↦
    hu_supp ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hcross : ∀ i : Fin (2 * n + 1),
      (oddCycleLift n i ∈ A ↔
        oddCycleLift n ⟨(i.1 + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩ ∉ A) := by
    intro i
    let j : Fin (2 * n + 1) := ⟨(i.1 + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩
    change oddCycleLift n i ∈ A ↔ oddCycleLift n j ∉ A
    have h2 : (CommWord.of (oddCycleLift n i) * CommWord.of (oddCycleLift n j)).length = 2 := by
      simp
    obtain ⟨a, haA, b, hbB, hab⟩ := hpart _ (hmem_u i) h2
    have hcont := congrArg CommWord.content hab
    simp only [CommWord.content_mul, CommWord.content_of] at hcont
    have ha_mem : a ∈ ({oddCycleLift n i} ∪ {oddCycleLift n j} : Finset (Fin (2 * n + 2))) := by
      rw [hcont]; simp
    have hb_mem : b ∈ ({oddCycleLift n i} ∪ {oddCycleLift n j} : Finset (Fin (2 * n + 2))) := by
      rw [hcont]; simp
    have hbA : b ∉ A := Finset.disjoint_right.mp hdisj hbB
    simp only [Finset.mem_union, Finset.mem_singleton] at ha_mem hb_mem
    rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
    · exact absurd haA hbA
    · exact ⟨fun _ ↦ hbA, fun _ ↦ haA⟩
    · exact ⟨fun hi ↦ absurd hi hbA, fun hj ↦ absurd haA hj⟩
    · exact absurd haA hbA
  have hstep : ∀ k : ℕ, k ≤ 2 * n + 1 →
      ((Even k ∧ (oddCycleLift n ⟨0, by omega⟩ ∈ A ↔
          oddCycleLift n ⟨k % (2 * n + 1), Nat.mod_lt _ (by omega)⟩ ∈ A)) ∨
        (Odd k ∧ (oddCycleLift n ⟨0, by omega⟩ ∈ A ↔
          oddCycleLift n ⟨k % (2 * n + 1), Nat.mod_lt _ (by omega)⟩ ∉ A))) := by
    intro k hk
    induction k with
    | zero => exact Or.inl ⟨Even.zero, Iff.rfl⟩
    | succ k ih =>
      have hk' := ih (by omega)
      have hcr := hcross ⟨k % (2 * n + 1), Nat.mod_lt _ (by omega)⟩
      have hmod : ((k % (2 * n + 1)) + 1) % (2 * n + 1) = (k + 1) % (2 * n + 1) := by simp
      have hfin : (⟨((k % (2 * n + 1)) + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩ :
          Fin (2 * n + 1)) = ⟨(k + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext hmod
      rw [hfin] at hcr
      rcases hk' with ⟨he, hiff⟩ | ⟨ho, hiff⟩
      · exact Or.inr ⟨he.add_one, hiff.trans hcr⟩
      · refine Or.inl ⟨ho.add_one, hiff.trans ?_⟩
        exact ⟨fun hn ↦ Classical.byContradiction fun h ↦ hn (hcr.mpr h),
          fun hy hx ↦ (hcr.mp hx) hy⟩
  have hfin := hstep (2 * n + 1) le_rfl
  have hfin0 : (⟨(2 * n + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n + 1)) =
      ⟨0, by omega⟩ := Fin.ext (Nat.mod_self _)
  rw [hfin0] at hfin
  have hnot_even : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
  rcases hfin with ⟨he, _⟩ | ⟨_, hiff⟩
  · exact hnot_even he
  · by_cases h0A : oddCycleLift n ⟨0, by omega⟩ ∈ A
    · exact (hiff.mp h0A) h0A
    · exact h0A (hiff.mpr h0A)

/-- `TR6` belongs to `varB N` for every `N : ℕ`. -/
theorem bundled_TR6_mem_varB (N : ℕ) : AddIdempSemiring.bundled TR6 ∈ varB N := by
  rw [varB_def, AiVariety.mem_iff, coe_aiVarietyModels, mem_modelsFinEquations_iff]
  intro e he
  rw [sigmaB_def, Finset.mem_coe, Finset.mem_union] at he
  rcases he with hbase | hodd
  · rcases Finset.mem_insert.mp hbase with rfl | he1
    · exact TR6.satisfies_eqA
    · rcases Finset.mem_insert.mp he1 with rfl | he2
      · exact TR6.satisfies_greatestPowEq_two
      · rcases Finset.mem_insert.mp he2 with rfl | hec
        · change SatisfiesEquation TR6 tripleEqSq.2.1 tripleEqSq.2.2
          rw [satisfiesEquation_tripleEqSq_iff]; intro x y z; simp
        · change SatisfiesEquation TR6 e.2.1 e.2.2
          exact satisfies_commAiAxioms e hec
  · rcases Finset.mem_image.mp hodd with ⟨⟨n, _⟩, _, rfl⟩
    exact satisfies_sigmaOddEq_TR6 n _

private inductive GraphWalk {α : Type*} (V : Finset α) (E : α → α → Prop) :
    α → α → ℕ → Prop
  | nil {x : α} (hx : x ∈ V) : GraphWalk V E x x 0
  | cons {x y z : α} {k : ℕ} (hx : x ∈ V) (hy : y ∈ V) (hxy : E x y) :
      GraphWalk V E y z k → GraphWalk V E x z (k + 1)

private lemma graphWalk_append {α : Type*} {V : Finset α} {E : α → α → Prop}
    {x y z : α} {k₁ k₂ : ℕ} (h₁ : GraphWalk V E x y k₁) (h₂ : GraphWalk V E y z k₂) :
    GraphWalk V E x z (k₁ + k₂) := by
  induction h₁ with
  | nil _ => simpa using h₂
  | cons hx hy hxy _ ih =>
    simpa [Nat.succ_add] using GraphWalk.cons hx hy hxy (ih h₂)

private lemma graphWalk_reverse {α : Type*} {V : Finset α} {E : α → α → Prop}
    (hsym : ∀ x y, E x y → E y x) {x y : α} {k : ℕ} (h : GraphWalk V E x y k) :
    GraphWalk V E y x k := by
  induction h with
  | nil hx => exact GraphWalk.nil hx
  | @cons a b _ _ ha hb hab _ ih =>
    exact graphWalk_append ih (GraphWalk.cons hb ha (hsym a b hab) (GraphWalk.nil ha))

private lemma graphWalk_to_fn {α : Type*} {V : Finset α} {E : α → α → Prop}
    {r : α} {m : ℕ} (hm : 0 < m) (h : GraphWalk V E r r m) :
    ∃ f : Fin m → α, (∀ i, f i ∈ V) ∧
      ∀ i : Fin m, E (f i) (f ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩) := by
  have hex : ∀ {x y : α} {k : ℕ}, GraphWalk V E x y k →
      ∃ g : Fin (k + 1) → α, g ⟨0, Nat.zero_lt_succ k⟩ = x ∧
        g ⟨k, Nat.lt_succ_self k⟩ = y ∧ (∀ i, g i ∈ V) ∧
        ∀ i (hi : i + 1 < k + 1), E (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩) := by
    intro _ _ _ hw
    induction hw with
    | @nil z hz =>
      refine ⟨fun _ ↦ z, rfl, rfl, fun _ ↦ hz, fun i hi ↦ by omega⟩
    | @cons a b c k ha _ hab _ ih =>
      rcases ih with ⟨g, hg0, hgk, hgV, hgE⟩
      refine ⟨fun i ↦ if hi : i.1 = 0 then a else g ⟨i.1 - 1, by omega⟩, rfl, ?_, ?_, ?_⟩
      · simp [hgk]
      · intro i; dsimp; split_ifs
        · exact ha
        · exact hgV _
      · intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
          rw [hg0]
          exact hab
        · simp only [hi0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel]
          have hstep := hgE (i - 1) (by omega)
          have heq2 : (⟨(i - 1) + 1, by omega⟩ : Fin (k + 1)) = ⟨i, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq2] at hstep
          exact hstep
  obtain ⟨g, hg0, hgm, hgV, hgE⟩ := hex h
  refine ⟨fun i ↦ g ⟨i.1, Nat.lt_succ_of_lt i.2⟩, fun i ↦ hgV _, fun i ↦ ?_⟩
  dsimp only
  by_cases hil : i.1 + 1 < m
  · have hmod : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt hil
    have heq : (⟨(i.1 + 1) % m, Nat.lt_succ_of_lt (Nat.mod_lt _ hm)⟩ : Fin (m + 1)) =
        ⟨i.1 + 1, by omega⟩ := Fin.ext hmod
    rw [heq]
    exact hgE i.1 (by omega)
  · have him : i.1 + 1 = m := by omega
    have hmod : (i.1 + 1) % m = 0 := by rw [him, Nat.mod_self]
    have hstep := hgE i.1 (by omega)
    have heq1 : (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
    rw [heq1, hgm, ← hg0] at hstep
    have heq0 : (⟨(i.1 + 1) % m, Nat.lt_succ_of_lt (Nat.mod_lt _ hm)⟩ : Fin (m + 1)) =
        ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hmod
    rw [heq0]
    exact hstep

private lemma not_twoColorable_exists_odd_closed_walk_aux {α : Type*} [DecidableEq α] :
    ∀ (N : ℕ) (V : Finset α), V.card ≤ N →
    ∀ (E : α → α → Prop), (∀ x y, E x y → E y x) → (∀ x, ¬ E x x) →
    (¬ ∃ A B : Finset α, Disjoint A B ∧ V = A ∪ B ∧
      ∀ x ∈ V, ∀ y ∈ V, E x y → (x ∈ A ∧ y ∈ B) ∨ (y ∈ A ∧ x ∈ B)) →
    ∃ (n : ℕ) (hn : 1 ≤ n) (f : Fin (2 * n + 1) → α),
      (∀ i, f i ∈ V) ∧
      ∀ i : Fin (2 * n + 1), E (f i) (f ⟨(i.1 + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩) := by
  intro N
  induction N with
  | zero =>
    intro V hV _ _ _ hnot
    have hVe : V = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hV)
    subst hVe
    exact (hnot ⟨∅, ∅, Finset.disjoint_empty_left _, by simp, fun x hx ↦ by simp at hx⟩).elim
  | succ N ih =>
    intro V hV E hsym hirr hnot
    by_cases hVe : V = ∅
    · subst hVe
      exact (hnot ⟨∅, ∅, Finset.disjoint_empty_left _, by simp, fun x hx ↦ by simp at hx⟩).elim
    · obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hVe
      classical
      let ReachEven (x : α) : Prop := ∃ k : ℕ, Even k ∧ GraphWalk V E r x k
      let ReachOdd (x : α) : Prop := ∃ k : ℕ, Odd k ∧ GraphWalk V E r x k
      by_cases hboth : ∃ x : α, ReachEven x ∧ ReachOdd x
      · obtain ⟨x, ⟨k₁, hk₁, w₁⟩, ⟨k₂, hk₂, w₂⟩⟩ := hboth
        have w_closed : GraphWalk V E r r (k₁ + k₂) :=
          graphWalk_append w₁ (graphWalk_reverse hsym w₂)
        have hodd : Odd (k₁ + k₂) := hk₁.add_odd hk₂
        rcases hodd with ⟨m, hm⟩
        have hm1 : 1 ≤ m := by
          by_contra hm0
          have hk12 : k₁ + k₂ = 1 := by omega
          rw [hk12] at w_closed
          cases w_closed with
          | cons _ _ hrr h0 =>
            cases h0
            exact hirr r hrr
        obtain ⟨f, hfV, hfE⟩ := graphWalk_to_fn (by omega : 0 < 2 * m + 1) (hm ▸ w_closed)
        exact ⟨m, hm1, f, hfV, hfE⟩
      · push Not at hboth
        let C : Finset α := V.filter (fun x ↦ ReachEven x ∨ ReachOdd x)
        let A₁ : Finset α := C.filter (fun x ↦ ReachEven x)
        let B₁ : Finset α := C.filter (fun x ↦ ReachOdd x)
        have hrC : r ∈ C := Finset.mem_filter.mpr ⟨hr, Or.inl ⟨0, Even.zero, GraphWalk.nil hr⟩⟩
        have hC_sub : C ⊆ V := Finset.filter_subset _ _
        let V' : Finset α := V \ C
        have hV'_card : V'.card ≤ N := by
          have hs := Finset.card_sdiff_add_card_inter V C
          have hint : V ∩ C = C := Finset.inter_eq_right.mpr hC_sub
          have hpos : 0 < C.card := Finset.card_pos.mpr ⟨r, hrC⟩
          have hV'def : V' = V \ C := rfl
          rw [hint, ← hV'def] at hs
          omega
        have hdisj1 : Disjoint A₁ B₁ := by
          rw [Finset.disjoint_left]
          intro x hxA hxB
          exact hboth x (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2
        have hC_eq : C = A₁ ∪ B₁ := by
          ext x
          simp only [A₁, B₁, C, Finset.mem_union, Finset.mem_filter]
          exact ⟨fun ⟨hxV, hEO⟩ ↦ hEO.elim (fun hE ↦ Or.inl ⟨⟨hxV, Or.inl hE⟩, hE⟩)
              (fun hO ↦ Or.inr ⟨⟨hxV, Or.inr hO⟩, hO⟩),
            fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩
        have hno_cross : ∀ x ∈ C, ∀ y ∈ V, E x y → y ∈ C := by
          intro x hx y hy hxy
          rcases (Finset.mem_filter.mp hx).2 with ⟨k, hk, w⟩ | ⟨k, hk, w⟩
          · refine Finset.mem_filter.mpr ⟨hy, Or.inr ⟨k + 1, hk.add_one,
              graphWalk_append w (GraphWalk.cons (hC_sub hx) hy hxy (GraphWalk.nil hy))⟩⟩
          · refine Finset.mem_filter.mpr ⟨hy, Or.inl ⟨k + 1, hk.add_one,
              graphWalk_append w (GraphWalk.cons (hC_sub hx) hy hxy (GraphWalk.nil hy))⟩⟩
        have h2col1 : ∀ x ∈ C, ∀ y ∈ C, E x y → (x ∈ A₁ ∧ y ∈ B₁) ∨ (y ∈ A₁ ∧ x ∈ B₁) := by
          intro x hx y hy hxy
          rcases (Finset.mem_filter.mp hx).2 with ⟨k, hk, w⟩ | ⟨k, hk, w⟩
          · have hyO : ReachOdd y := ⟨k + 1, hk.add_one,
              graphWalk_append w
                (GraphWalk.cons (hC_sub hx) (hC_sub hy) hxy (GraphWalk.nil (hC_sub hy)))⟩
            exact Or.inl ⟨Finset.mem_filter.mpr ⟨hx, ⟨k, hk, w⟩⟩,
              Finset.mem_filter.mpr ⟨hy, hyO⟩⟩
          · have hyE : ReachEven y := ⟨k + 1, hk.add_one,
              graphWalk_append w
                (GraphWalk.cons (hC_sub hx) (hC_sub hy) hxy (GraphWalk.nil (hC_sub hy)))⟩
            exact Or.inr ⟨Finset.mem_filter.mpr ⟨hy, hyE⟩,
              Finset.mem_filter.mpr ⟨hx, ⟨k, hk, w⟩⟩⟩
        have hnot2 : ¬ ∃ A₂ B₂ : Finset α, Disjoint A₂ B₂ ∧ V' = A₂ ∪ B₂ ∧
            ∀ x ∈ V', ∀ y ∈ V', E x y → (x ∈ A₂ ∧ y ∈ B₂) ∨ (y ∈ A₂ ∧ x ∈ B₂) := by
          rintro ⟨A₂, B₂, hdisj2, hV'eq, h2col2⟩
          apply hnot
          have hA₂_sub : A₂ ⊆ V' := hV'eq ▸ Finset.subset_union_left
          have hB₂_sub : B₂ ⊆ V' := hV'eq ▸ Finset.subset_union_right
          have hA₁_sub : A₁ ⊆ C := Finset.filter_subset _ _
          have hB₁_sub : B₁ ⊆ C := Finset.filter_subset _ _
          have hdisjCV' : Disjoint C V' := disjoint_sdiff_self_right
          refine ⟨A₁ ∪ A₂, B₁ ∪ B₂, ?_, ?_, ?_⟩
          · rw [Finset.disjoint_union_left, Finset.disjoint_union_right,
              Finset.disjoint_union_right]
            refine ⟨⟨hdisj1, hdisjCV'.mono hA₁_sub hB₂_sub⟩,
              ⟨hdisjCV'.symm.mono hA₂_sub hB₁_sub, hdisj2⟩⟩
          · calc
              V = C ∪ V' := (Finset.union_sdiff_of_subset hC_sub).symm
              _ = (A₁ ∪ B₁) ∪ (A₂ ∪ B₂) := by rw [← hC_eq, ← hV'eq]
              _ = (A₁ ∪ A₂) ∪ (B₁ ∪ B₂) := by ac_rfl
          · intro x hx y hy hxy
            by_cases hxC : x ∈ C
            · have hyC : y ∈ C := hno_cross x hxC y hy hxy
              rcases h2col1 x hxC y hyC hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
              · exact Or.inr ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
            · have hxV' : x ∈ V' := Finset.mem_sdiff.mpr ⟨hx, hxC⟩
              have hyC : y ∉ C := fun hyC ↦ hxC (hno_cross y hyC x hx (hsym x y hxy))
              have hyV' : y ∈ V' := Finset.mem_sdiff.mpr ⟨hy, hyC⟩
              rcases h2col2 x hxV' y hyV' hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Finset.mem_union_right _ h1, Finset.mem_union_right _ h2⟩
              · exact Or.inr ⟨Finset.mem_union_right _ h1, Finset.mem_union_right _ h2⟩
        obtain ⟨n, hn, f, hfV', hfE⟩ := ih V' hV'_card E hsym hirr hnot2
        exact ⟨n, hn, f, fun i ↦ Finset.sdiff_subset (hfV' i), hfE⟩

private lemma not_twoColorable_exists_odd_closed_walk {α : Type*} [DecidableEq α]
    (V : Finset α) (E : α → α → Prop)
    (hsym : ∀ x y, E x y → E y x) (hirr : ∀ x, ¬ E x x)
    (hnot : ¬ ∃ A B : Finset α, Disjoint A B ∧ V = A ∪ B ∧
      ∀ x ∈ V, ∀ y ∈ V, E x y → (x ∈ A ∧ y ∈ B) ∨ (y ∈ A ∧ x ∈ B)) :
    ∃ (n : ℕ) (hn : 1 ≤ n) (f : Fin (2 * n + 1) → α),
      (∀ i, f i ∈ V) ∧
      ∀ i : Fin (2 * n + 1), E (f i) (f ⟨(i.1 + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩) :=
  not_twoColorable_exists_odd_closed_walk_aux V.card V le_rfl E hsym hirr hnot

private lemma eq_of_length_one {α : Type*} {w : CommWord α} (h : w.length = 1) :
    ∃ x : α, w = CommWord.of x := by
  rcases w with ⟨m, hm⟩
  rw [CommWord.length_def] at h
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hm
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hx
  have hs : s = 0 := Multiset.card_eq_zero.mp (by simp only [Multiset.card_cons] at h; omega)
  subst hs
  exact ⟨x, CommWord.ext (by simp)⟩

private lemma eq_mul_of_length_two {α : Type*} {w : CommWord α} (h : w.length = 2) :
    ∃ x y : α, w = CommWord.of x * CommWord.of y := by
  rcases w with ⟨m, hm⟩
  rw [CommWord.length_def] at h
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hm
  obtain ⟨s₁, rfl⟩ := Multiset.exists_cons_of_mem hx
  have hs₁ : 0 < s₁.card := by simp only [Multiset.card_cons] at h; omega
  obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hs₁)
  obtain ⟨s₂, rfl⟩ := Multiset.exists_cons_of_mem hy
  have hs₂ : s₂ = 0 := Multiset.card_eq_zero.mp (by simp only [Multiset.card_cons] at h; omega)
  subst hs₂
  exact ⟨x, y, CommWord.ext (by simp [Multiset.singleton_add])⟩

private lemma natLE_eval_of_three_le_or_not_isLinear {S α : Type*}
    [AddIdempSemiring S] [IsCommMul S] [addIdempSemiring.Structure S]
    [AddIdempSemiring.CompatibleAddIdempSemiring S] [LinearOrder α]
    (hA : SatisfiesEquation S eqA.2.1 eqA.2.2)
    (hsq : ∀ x z : S, x * x + z = x * x)
    (h3 : ∀ x y z : S, (x * y) * z = x * x)
    {w : CommWord α} (hw : 3 ≤ w.length ∨ ¬ w.IsLinear) (v : α → S) (z : S) :
    AddIdempSemiring.natLE z (w.eval v) := by
  by_cases hlin : w.IsLinear
  · have hlen3 : 3 ≤ w.length := hw.resolve_right (not_not.mpr hlin)
    rcases w with ⟨m, hm⟩
    rw [CommWord.length_def] at hlen3
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hm
    obtain ⟨s₁, rfl⟩ := Multiset.exists_cons_of_mem ha
    have hs₁ : 0 < s₁.card := by simp only [Multiset.card_cons] at hlen3; omega
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hs₁)
    obtain ⟨s₂, rfl⟩ := Multiset.exists_cons_of_mem hb
    have hs₂ : 0 < s₂.card := by simp only [Multiset.card_cons] at hlen3; omega
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hs₂)
    obtain ⟨s₃, rfl⟩ := Multiset.exists_cons_of_mem hc
    let w' : CommWord α := ⟨c ::ₘ s₃, Multiset.cons_ne_zero⟩
    have hw_eq : (⟨a ::ₘ b ::ₘ c ::ₘ s₃, hm⟩ : CommWord α) =
        CommWord.of a * CommWord.of b * w' := by
      apply CommWord.ext; classical
      refine Multiset.ext.mpr fun t ↦ ?_
      dsimp only [w']
      simp only [CommWord.multiset_mul, CommWord.multiset_of, Multiset.count_add,
        Multiset.count_cons, Multiset.count_singleton]
      omega
    rw [hw_eq, CommWord.eval_mul, CommWord.eval_mul, CommWord.eval_of, CommWord.eval_of,
      h3 (v a) (v b) (w'.eval v), AddIdempSemiring.natLE_iff, add_comm]
    exact hsq (v a) z
  · rw [CommWord.isLinear_iff_count_le_one] at hlin
    push Not at hlin
    obtain ⟨x, hx⟩ := hlin
    have hfac : (CommWord.of x * CommWord.of x).IsFactorOf w := by
      rw [CommWord.isFactorOf_iff_forall_count_le]
      intro a; by_cases hax : a = x
      · subst hax; simp; omega
      · simp [Ne.symm hax]
    have hle_xx : AddIdempSemiring.natLE (v x * v x) (w.eval v) := by
      have hs := satisfiesEquation_factor_absorb hA hfac v
      rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm,
        CommWord.realize_toTerm, CommWord.eval_mul, CommWord.eval_of, eq_comm, add_comm] at hs
      exact AddIdempSemiring.natLE_iff.mpr hs
    have hle_zx : AddIdempSemiring.natLE z (v x * v x) := by
      rw [AddIdempSemiring.natLE_iff, add_comm]; exact hsq (v x) z
    exact AddIdempSemiring.natLE_trans hle_zx hle_xx

/-- The intersection of all odd-cycle varieties `varB N` (`1 ≤ N`) equals `aiVarietyOf TR6`. -/
theorem iInf_varB_eq_aiVarietyOf_TR6 :
    (⨅ (N : ℕ) (_ : 1 ≤ N), varB N) = aiVarietyOf TR6 := by
  apply le_antisymm
  · rw [AiVariety.le_iff]
    intro B hB
    rw [coe_aiVarietyOf, AddIdempSemiring.mem_variety_iff]
    rintro ⟨k, t₁, t₂⟩ hTR
    change SatisfiesEquation TR6 t₁ t₂ at hTR
    change SatisfiesEquation B t₁ t₂
    have hB1 : B ∈ varB 1 := AiVariety.le_iff.mp (iInf₂_le 1 le_rfl) hB
    have hcomm : B ∈ modelsFinEquations.{0, 0, 0}
        (commAiAxioms : Set addIdempSemiring.FinEquation) := by
      rw [varB_def, AiVariety.mem_iff, coe_aiVarietyModels] at hB1
      exact modelsFinEquations_anti (by
        rw [sigmaB_def]
        intro x hx; exact Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
          Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
            Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)) hB1
    rcases models_commAiAxioms_iff.mp hcomm with ⟨inst1, inst2, hstr, hsemi⟩
    have hB_mem : ∀ N : ℕ, 1 ≤ N → B ∈ varB N :=
      fun N hN ↦ AiVariety.le_iff.mp (iInf₂_le N hN) hB
    have hB_sat : ∀ N : ℕ, 1 ≤ N → ∀ e ∈ sigmaB N, SatisfiesEquation B e.2.1 e.2.2 :=
      fun N hN e he ↦ by
        have hBN := hB_mem N hN
        rw [varB_def, AiVariety.mem_iff, coe_aiVarietyModels, mem_modelsFinEquations_iff] at hBN
        exact hBN e (Finset.mem_coe.mpr he)
    have hA_B : SatisfiesEquation B eqA.2.1 eqA.2.2 :=
      hB_sat 1 le_rfl eqA (by simp [sigmaB_def])
    have h2_B : SatisfiesEquation B (greatestPowEq 2).2.1 (greatestPowEq 2).2.2 :=
      hB_sat 1 le_rfl (greatestPowEq 2) (by simp [sigmaB_def])
    have h3_B : SatisfiesEquation B tripleEqSq.2.1 tripleEqSq.2.2 :=
      hB_sat 1 le_rfl tripleEqSq (by simp [sigmaB_def])
    have hodd_B : ∀ (n : ℕ) (hn : 1 ≤ n),
        SatisfiesEquation B (sigmaOddEq n hn).2.1 (sigmaOddEq n hn).2.2 := fun n hn ↦ by
      refine hB_sat n hn (sigmaOddEq n hn) ?_
      rw [sigmaB_def, Finset.mem_union]
      right; exact Finset.mem_image.mpr ⟨⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩,
        Finset.mem_attach _ _, rfl⟩
    rcases B with ⟨β, str⟩
    dsimp only at inst1 inst2 hstr hsemi hA_B h2_B h3_B hodd_B
    subst hstr
    let _ := inst1
    let _ := isCommMul_of_toSemigroup_eq inst1 inst2 hsemi
    let _ := AddIdempSemiring.toStructure (S := β)
    let _ := AddIdempSemiring.instCompatibleToStructure (S := β)
    have h2' : ∀ x z : β, powPos x 2 + z = powPos x 2 :=
      (satisfiesEquation_greatestPowEq_iff 2).mp h2_B
    have h3' : ∀ x y z : β, (x * y) * z = x * x :=
      satisfiesEquation_tripleEqSq_iff.mp h3_B
    have hsq_greatest : ∀ x z : β, x * x + z = x * x := fun x z ↦ by
      simpa only [powPos_two] using h2' x z
    have h_abs : ∀ (u : addIdempSemiring.Term (Fin k)) (q : CommWord (Fin k)),
        SatisfiesEquation TR6 u (AddIdempSemiring.addTerm u q.toTerm) →
        SatisfiesEquation β u (AddIdempSemiring.addTerm u q.toTerm) := by
      intro u q hTRq
      by_cases hnot : ∀ w ∈ commWordSupport u, w.IsLinear ∧ w.length ≤ 2
      · by_cases hvar : ∃ x ∈ u.varFinset, q = CommWord.of x
        · rcases hvar with ⟨x, hx, rfl⟩
          rw [varFinset_eq_biUnion_content, Finset.mem_biUnion] at hx
          rcases hx with ⟨w, hw, hxw⟩
          have hfac : (CommWord.of x).IsFactorOf w := by
            rw [CommWord.isFactorOf_iff_forall_count_le]
            intro a; by_cases hax : a = x
            · subst hax; simpa using Nat.succ_le_of_lt (CommWord.mem_content_iff_count_pos.mp hxw)
            · simp [Ne.symm hax]
          intro v
          rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
            ← AddIdempSemiring.natLE_iff]
          have h1 : AddIdempSemiring.natLE ((CommWord.of x).eval v) (w.eval v) := by
            have hs := satisfiesEquation_factor_absorb hA_B hfac v
            rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, CommWord.realize_toTerm,
              eq_comm, add_comm] at hs
            exact AddIdempSemiring.natLE_iff.mpr hs
          have h2 : AddIdempSemiring.natLE (w.eval v) (u.realize v) := by
            rw [realize_eq_finsetSum_commWordSupport]
            exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) _ hw
          exact AddIdempSemiring.natLE_trans h1 h2
        · by_cases hq_mem : q ∈ commWordSupport u
          · intro v
            rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
              ← AddIdempSemiring.natLE_iff, realize_eq_finsetSum_commWordSupport]
            exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) _ hq_mem
          · have hnbip : ¬ ∃ A B : Finset (Fin k), Disjoint A B ∧ u.varFinset = A ∪ B ∧
                ∀ w ∈ commWordSupport u, w.length = 2 →
                  ∃ a ∈ A, ∃ b ∈ B, w = CommWord.of a * CommWord.of b := by
              intro hbip
              exact ((not_satisfies_absorb_TR6_iff u q).mpr ⟨hq_mem, hnot, hbip, hvar⟩) hTRq
            let E : Fin k → Fin k → Prop := fun a b ↦
              a ≠ b ∧ CommWord.of a * CommWord.of b ∈ commWordSupport u
            have hsym : ∀ a b, E a b → E b a := fun a b ⟨hab, hmem⟩ ↦
              ⟨hab.symm, mul_comm (CommWord.of a) (CommWord.of b) ▸ hmem⟩
            have hirr : ∀ a, ¬ E a a := fun a ⟨haa, _⟩ ↦ haa rfl
            have hnbip_E : ¬ ∃ A B : Finset (Fin k), Disjoint A B ∧ u.varFinset = A ∪ B ∧
                ∀ x ∈ u.varFinset, ∀ y ∈ u.varFinset, E x y →
                  (x ∈ A ∧ y ∈ B) ∨ (y ∈ A ∧ x ∈ B) := by
              rintro ⟨A, B, hdisj, hAB, hcol⟩
              apply hnbip
              refine ⟨A, B, hdisj, hAB, fun w hw hlen ↦ ?_⟩
              obtain ⟨x, y, rfl⟩ := eq_mul_of_length_two hlen
              have hxy_ne : x ≠ y := by
                intro hEq; subst hEq
                have hl := CommWord.isLinear_iff_count_le_one.mp (hnot _ hw).1 x
                simp at hl
              have hxV : x ∈ u.varFinset :=
                (varFinset_eq_biUnion_content u).symm ▸ Finset.mem_biUnion.mpr
                  ⟨CommWord.of x * CommWord.of y, hw, by simp⟩
              have hyV : y ∈ u.varFinset :=
                (varFinset_eq_biUnion_content u).symm ▸ Finset.mem_biUnion.mpr
                  ⟨CommWord.of x * CommWord.of y, hw, by simp⟩
              rcases hcol x hxV y hyV ⟨hxy_ne, hw⟩ with ⟨hxA, hyB⟩ | ⟨hyA, hxB⟩
              · exact ⟨x, hxA, y, hyB, rfl⟩
              · exact ⟨y, hyA, x, hxB, mul_comm _ _⟩
            obtain ⟨n, hn, f, _, hfE⟩ :=
              not_twoColorable_exists_odd_closed_walk u.varFinset E hsym hirr hnbip_E
            intro v
            rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
              ← AddIdempSemiring.natLE_iff]
            let vOdd : Fin (2 * n + 2) → β := fun j ↦
              if hj : j.1 < 2 * n + 1 then v (f ⟨j.1, hj⟩) else q.eval v
            have hodd_eq := (satisfiesEquation_sigmaOddEq_iff n hn).mp (hodd_B n hn) vOdd
            have hq_eq : vOdd (oddCycleLastVar n) = q.eval v := by
              simp [vOdd]
            have hsat_odd : AddIdempSemiring.natLE (q.eval v)
                (((oddCycleTerm n hn).relabel (oddCycleLift n)).realize vOdd) := by
              rw [AddIdempSemiring.natLE_iff, ← hq_eq, add_comm]
              exact hodd_eq
            have hu_odd_le : AddIdempSemiring.natLE
                (((oddCycleTerm n hn).relabel (oddCycleLift n)).realize vOdd) (u.realize v) := by
              rw [Term.realize_relabel, oddCycleTerm_def, AddIdempSemiring.realize_termListSum]
              apply AddIdempSemiring.listSum_natLE_of_forall
              intro x hx
              rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
              rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
              simp only [AddIdempSemiring.realize_mulTerm, Term.realize_var, Function.comp_apply,
                vOdd, val_oddCycleLift, i.2, ↓reduceDIte,
                Nat.mod_lt _ (by omega : 0 < 2 * n + 1)]
              have hmem : CommWord.of (f i) *
                  CommWord.of (f ⟨(i.1 + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩) ∈
                  commWordSupport u := (hfE i).2
              rw [← CommWord.eval_of v (f i),
                ← CommWord.eval_of v (f ⟨(i.1 + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩),
                ← CommWord.eval_mul, realize_eq_finsetSum_commWordSupport]
              exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) _ hmem
            exact AddIdempSemiring.natLE_trans hsat_odd hu_odd_le
      · push Not at hnot
        rcases hnot with ⟨w, hw, hbad⟩
        have hw_cond : 3 ≤ w.length ∨ ¬ w.IsLinear := by
          by_cases hlin : w.IsLinear
          · exact Or.inl (by have := hbad hlin; omega)
          · exact Or.inr hlin
        intro v
        rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
          ← AddIdempSemiring.natLE_iff]
        have hw_le := natLE_eval_of_three_le_or_not_isLinear hA_B hsq_greatest h3' hw_cond v
          (q.eval v)
        have hw_u : AddIdempSemiring.natLE (w.eval v) (u.realize v) := by
          rw [realize_eq_finsetSum_commWordSupport]
          exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) _ hw
        exact AddIdempSemiring.natLE_trans hw_le hw_u
    change SatisfiesEquation β t₁ t₂
    rw [satisfiesEquation_iff_forall_commWordSupport_absorb] at hTR ⊢
    exact ⟨fun q hq ↦ h_abs t₁ q (hTR.1 q hq), fun q hq ↦ h_abs t₂ q (hTR.2 q hq)⟩
  · refine le_iInf fun N ↦ le_iInf fun _ ↦ ?_
    rw [AiVariety.le_iff, varB_def, coe_aiVarietyOf, AddIdempSemiring.variety_def,
      coe_aiVarietyModels]
    have hcl := isEquationalVariety_iff_closed.mp (varB N).isEquationalVariety
    rw [varB_def, coe_aiVarietyModels] at hcl
    exact (classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2).mpr
      (Set.singleton_subset_iff.mpr (by simpa [varB_def] using bundled_TR6_mem_varB N))

/-- For a commutative word `w` and a variable `z ∉ w.content`, the identity `w + z ≈ w` holds in
`TR6` if and only if `3 ≤ w.length` or `w` is not linear. -/
theorem satisfies_greatestWord_TR6_iff {α : Type*} [LinearOrder α]
    (w : CommWord α) {z : α} (hz : z ∉ w.content) :
    SatisfiesEquation TR6 (AddIdempSemiring.addTerm w.toTerm (.var z)) w.toTerm ↔
      3 ≤ w.length ∨ ¬ w.IsLinear := by
  constructor
  · intro hsat
    by_contra hcond
    push Not at hcond
    rcases hcond with ⟨hlen_lt, hlin⟩
    have h12 : w.length = 1 ∨ w.length = 2 := by
      have h1 := w.one_le_length; omega
    rcases h12 with hlen1 | hlen2
    · obtain ⟨x, rfl⟩ := eq_of_length_one hlen1
      have hzx : z ≠ x := by simpa using hz
      let v : α → TR6 := fun t ↦ if t = x then .e5 else .e1
      have hv := hsat v
      simp only [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, CommWord.eval_of,
        Term.realize_var, v, ↓reduceIte, hzx] at hv
      exact (by decide : TR6.e5 + TR6.e1 ≠ TR6.e5) hv
    · obtain ⟨x, y, rfl⟩ := eq_mul_of_length_two hlen2
      have hxy : x ≠ y := by
        intro hEq; subst hEq
        have hl := CommWord.isLinear_iff_count_le_one.mp hlin x
        simp at hl
      have hzx : z ≠ x := fun hEq ↦ hz (by simp [hEq])
      have hzy : z ≠ y := fun hEq ↦ hz (by simp [hEq])
      let v : α → TR6 := fun t ↦ if t = x then .e5 else if t = y then .e6 else .e1
      have hv := hsat v
      simp only [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, CommWord.eval_mul,
        CommWord.eval_of, Term.realize_var, v, ↓reduceIte, Ne.symm hxy, hzx, hzy] at hv
      exact (by decide : TR6.e5 * TR6.e6 + TR6.e1 ≠ TR6.e5 * TR6.e6) hv
  · intro hw v
    rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, Term.realize_var, add_comm,
      ← AddIdempSemiring.natLE_iff]
    exact natLE_eval_of_three_le_or_not_isLinear TR6.satisfies_eqA
      (fun x t ↦ by
        simpa only [powPos_two] using
          (satisfiesEquation_greatestPowEq_iff 2).mp TR6.satisfies_greatestPowEq_two x t)
      (fun x y t ↦ by simp) hw v (v z)

/-- For a commutative word `w` and a variable `z ∉ w.content`, `w + z ≈ w` holds in some `varB N`
(`1 ≤ N`) if and only if it holds in all `varB N` (`1 ≤ N`), if and only if it holds in `TR6`. -/
theorem varB_models_greatestWord_iff {α : Type*} [LinearOrder α]
    (w : CommWord α) {z : α} (hz : z ∉ w.content) :
    ((∃ N ≥ 1, ∀ B ∈ varB N,
        SatisfiesEquation B (AddIdempSemiring.addTerm w.toTerm (.var z)) w.toTerm) ↔
      ∀ N ≥ 1, ∀ B ∈ varB N,
        SatisfiesEquation B (AddIdempSemiring.addTerm w.toTerm (.var z)) w.toTerm) ∧
    ((∀ N ≥ 1, ∀ B ∈ varB N,
        SatisfiesEquation B (AddIdempSemiring.addTerm w.toTerm (.var z)) w.toTerm) ↔
      SatisfiesEquation TR6 (AddIdempSemiring.addTerm w.toTerm (.var z)) w.toTerm) := by
  have hall_of_tr6 :
      SatisfiesEquation TR6 (AddIdempSemiring.addTerm w.toTerm (.var z)) w.toTerm →
      ∀ N ≥ 1, ∀ B ∈ varB N,
        SatisfiesEquation B (AddIdempSemiring.addTerm w.toTerm (.var z)) w.toTerm := by
    intro hTR N _ B hB
    have hw := (satisfies_greatestWord_TR6_iff w hz).mp hTR
    have hcomm : B ∈ modelsFinEquations.{0, 0, 0}
        (commAiAxioms : Set addIdempSemiring.FinEquation) := by
      rw [varB_def, AiVariety.mem_iff, coe_aiVarietyModels] at hB
      exact modelsFinEquations_anti (by
        rw [sigmaB_def]
        intro x hx; exact Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
          Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
            Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)) hB
    have hB_sat : ∀ e ∈ sigmaB N, SatisfiesEquation B e.2.1 e.2.2 := fun e he ↦ by
      rw [varB_def, AiVariety.mem_iff, coe_aiVarietyModels, mem_modelsFinEquations_iff] at hB
      exact hB e (Finset.mem_coe.mpr he)
    have hA_B := hB_sat eqA (by simp [sigmaB_def])
    have h2_B := hB_sat (greatestPowEq 2) (by simp [sigmaB_def])
    have h3_B := hB_sat tripleEqSq (by simp [sigmaB_def])
    rcases models_commAiAxioms_iff.mp hcomm with ⟨inst1, inst2, hstr, hsemi⟩
    rcases B with ⟨β, str⟩
    dsimp only at inst1 inst2 hstr hsemi hA_B h2_B h3_B
    subst hstr
    let _ := inst1
    let _ := isCommMul_of_toSemigroup_eq inst1 inst2 hsemi
    let _ := AddIdempSemiring.toStructure (S := β)
    let _ := AddIdempSemiring.instCompatibleToStructure (S := β)
    have hsq : ∀ x t : β, x * x + t = x * x := fun x t ↦ by
      simpa only [powPos_two] using (satisfiesEquation_greatestPowEq_iff 2).mp h2_B x t
    have h3' : ∀ x y t : β, (x * y) * t = x * x :=
      satisfiesEquation_tripleEqSq_iff.mp h3_B
    change SatisfiesEquation β (AddIdempSemiring.addTerm w.toTerm (.var z)) w.toTerm
    intro v
    rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, Term.realize_var, add_comm,
      ← AddIdempSemiring.natLE_iff]
    exact natLE_eval_of_three_le_or_not_isLinear hA_B hsq h3' hw v (v z)
  refine ⟨⟨?_, fun hall ↦ ⟨1, le_rfl, hall 1 le_rfl⟩⟩,
    ⟨fun hall ↦ hall 1 le_rfl (AddIdempSemiring.bundled TR6) (bundled_TR6_mem_varB 1),
      hall_of_tr6⟩⟩
  rintro ⟨N, _, hN⟩
  exact hall_of_tr6 (hN (AddIdempSemiring.bundled TR6) (bundled_TR6_mem_varB N))

end OddCycleVarieties

end Papers.arxiv_2609_25843
