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
# Greatest-Subterm Identities and Single-Identity Subvarieties of `varM`

This module introduces variable-map pushforwards `mapCommWord` on commutative words, canonical
finitary greatest-subterm identities `greatestWordEq w` (`w + z_w ≈ w` for `z_w ∉ w.content`),
the relative subvarieties `varVOmega Ω = varM ⊓ [w + z_w ≈ w : w ∈ Ω]`, and the two
single-identity families `linearGreatestEq r hr` (`x_0 ⋯ x_{r-1} + z ≈ x_0 ⋯ x_{r-1}`, `1 ≤ r`)
and `singleSquareGreatestEq m` (`x_0^2 x_1 ⋯ x_m + z ≈ x_0^2 x_1 ⋯ x_m`), together with their
absorption-transfer lemmas, all proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25843.mapCommWord`, `Papers.arxiv_2609_25843.isFactorOf_mapCommWord`,
  `Papers.arxiv_2609_25843.eval_congr_content`, `Papers.arxiv_2609_25843.factor_eval_natLE`,
  `Papers.arxiv_2609_25843.length_eq_card_content_of_isLinear`.
- `Papers.arxiv_2609_25843.greatestWordEq`,
  `Papers.arxiv_2609_25843.satisfiesEquation_greatestWordEq_iff`,
  `Papers.arxiv_2609_25843.satisfiesEquation_greatestWordEq_iff_var`,
  `Papers.arxiv_2609_25843.satisfiesEquation_greatestWordEq_of_factor`,
  `Papers.arxiv_2609_25843.varVOmega`, `Papers.arxiv_2609_25843.varVOmega_le_varM`,
  `Papers.arxiv_2609_25843.mem_varVOmega_iff`.
- `Papers.arxiv_2609_25843.linearGreatestWord`, `Papers.arxiv_2609_25843.linearGreatestEq`,
  `Papers.arxiv_2609_25843.singleSquareWord`,
  `Papers.arxiv_2609_25843.singleSquareGreatestEq`,
  `Papers.arxiv_2609_25843.satisfiesEquation_linearGreatestEq_imp_of_le_length`,
  `Papers.arxiv_2609_25843.satisfiesEquation_singleSquareGreatestEq_imp_of_not_isLinear`.

## Source correspondence

- Source file: `SY.tex`, Section 9 (, lines
  811–826):
  - `\eqref{V-Omega}` (lines 812–815): `greatestWordEq`, `varVOmega`, `varVOmega_le_varM`,
    `mem_varVOmega_iff`.
  - `\eqref{linear-greatest}` and `\eqref{single-square-greatest}` (lines 819–825):
    `linearGreatestWord`, `linearGreatestEq`, `singleSquareWord`, `singleSquareGreatestEq`,
    `satisfiesEquation_linearGreatestEq_imp_of_le_length`,
    `satisfiesEquation_singleSquareGreatestEq_imp_of_not_isLinear`.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language CategoryTheory

namespace Papers.arxiv_2609_25843

/-! ### Alphabet Pushforward and Canonical Greatest-Word Equations -/

section GreatestWordEquations

/-- Pushforward of a commutative word `w : CommWord α` along a variable map `f : α → β`. -/
def mapCommWord {α β : Type*} (f : α → β) (w : CommWord α) : CommWord β :=
  ⟨w.multiset.map f, fun h ↦ w.ne_zero (Multiset.map_eq_zero.mp h)⟩

/-- Definitional equality for `mapCommWord`. -/
theorem mapCommWord_def {α β : Type*} (f : α → β) (w : CommWord α) :
    mapCommWord f w = ⟨w.multiset.map f, fun h ↦ w.ne_zero (Multiset.map_eq_zero.mp h)⟩ := rfl

/-- Underlying multiset of `mapCommWord f w` is `w.multiset.map f`. -/
@[simp, grind =] theorem multiset_mapCommWord {α β : Type*} (f : α → β) (w : CommWord α) :
    (mapCommWord f w).multiset = w.multiset.map f := rfl

/-- Pushforward of a single-letter word `CommWord.of a`. -/
@[simp, grind =] theorem mapCommWord_of {α β : Type*} (f : α → β) (a : α) :
    mapCommWord f (CommWord.of a) = CommWord.of (f a) := rfl

/-- `mapCommWord f` preserves products of commutative words. -/
@[simp, grind =] theorem mapCommWord_mul {α β : Type*} (f : α → β) (w₁ w₂ : CommWord α) :
    mapCommWord f (w₁ * w₂) = mapCommWord f w₁ * mapCommWord f w₂ :=
  CommWord.ext (Multiset.map_add f w₁.multiset w₂.multiset)

/-- `mapCommWord f` preserves word length. -/
@[simp, grind =] theorem length_mapCommWord {α β : Type*} (f : α → β) (w : CommWord α) :
    (mapCommWord f w).length = w.length :=
  Multiset.card_map f w.multiset

/-- Content of `mapCommWord f w` is `w.content.image f`. -/
@[simp, grind =] theorem content_mapCommWord {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (w : CommWord α) : (mapCommWord f w).content = w.content.image f := by
  ext b; simp [CommWord.content_def]

/-- Evaluating `mapCommWord f w` under `v : β → S` agrees with evaluating `w` under `v ∘ f`. -/
@[simp, grind =] theorem eval_mapCommWord {α β S : Type*} [Semigroup S] [IsCommMul S]
    (f : α → β) (w : CommWord α) (v : β → S) :
    (mapCommWord f w).eval v = w.eval (v ∘ f) := by
  induction w using CommWord.recOnMul with
  | of a => simp
  | mul w₁ w₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- `mapCommWord f` preserves the factor order `IsFactorOf`. -/
theorem isFactorOf_mapCommWord {α β : Type*} (f : α → β) {q w : CommWord α}
    (hqw : q.IsFactorOf w) : (mapCommWord f q).IsFactorOf (mapCommWord f w) :=
  Multiset.map_le_map hqw

/-- Evaluating a commutative word depends only on the valuation restricted to `w.content`. -/
theorem eval_congr_content {α S : Type*} [DecidableEq α] [Semigroup S] [IsCommMul S]
    {w : CommWord α} {v₁ v₂ : α → S} (hv : ∀ a ∈ w.content, v₁ a = v₂ a) :
    w.eval v₁ = w.eval v₂ := by
  induction w using CommWord.recOnMul with
  | of a => simpa using hv a (by simp)
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [CommWord.eval_mul, CommWord.eval_mul,
      ih₁ (fun a ha ↦ hv a (by simp [ha])), ih₂ (fun a ha ↦ hv a (by simp [ha]))]

/-- In any commutative `AddIdempSemiring` satisfying `x * y + x = x * y`, evaluating a factor `q`
of `w` lies below `w.eval v` in `natLE`. -/
theorem factor_eval_natLE {α S : Type*} [AddIdempSemiring S] [IsCommMul S]
    (hA : ∀ x y : S, x * y + x = x * y) {q w : CommWord α} (hqw : q.IsFactorOf w) (v : α → S) :
    AddIdempSemiring.natLE (q.eval v) (w.eval v) := by
  rcases CommWord.isFactorOf_iff_eq_or_exists_mul.mp hqw with rfl | ⟨p, rfl⟩
  · exact AddIdempSemiring.natLE_refl _
  · rw [CommWord.eval_mul, AddIdempSemiring.natLE_iff, add_comm]; exact hA _ _

/-- For a linear commutative word `w`, `w.length` equals `w.content.card`. -/
theorem length_eq_card_content_of_isLinear {α : Type*} [DecidableEq α] {w : CommWord α}
    (hw : w.IsLinear) : w.length = w.content.card := by
  rw [CommWord.length_def, CommWord.content_def, Multiset.toFinset_card_of_nodup hw]

/-- Canonical variable index map relabeling `w.content` into `Fin w.content.card` and all
other variables to `Fin.last w.content.card`. -/
noncomputable def greatestWordVarIdx {α : Type*} [LinearOrder α] (w : CommWord α) (a : α) :
    Fin (w.content.card + 1) :=
  if ha : a ∈ w.content then (w.content.equivFin ⟨a, ha⟩).castSucc else Fin.last w.content.card

/-- Definitional equality for `greatestWordVarIdx`. -/
theorem greatestWordVarIdx_def {α : Type*} [LinearOrder α] (w : CommWord α) (a : α) :
    greatestWordVarIdx w a =
      if ha : a ∈ w.content then (w.content.equivFin ⟨a, ha⟩).castSucc
      else Fin.last w.content.card := rfl

/-- Canonical finitary equation `w + z_w ≈ w` (`z_w ∉ w.content`) in arity `w.content.card + 1`,
relabeling `w.content` into `Fin w.content.card` and placing the fresh variable `z_w` at
`Fin.last w.content.card`. -/
noncomputable def greatestWordEq {α : Type*} [LinearOrder α] (w : CommWord α) :
    addIdempSemiring.FinEquation :=
  ⟨w.content.card + 1,
    AddIdempSemiring.addTerm (w.toTerm.relabel (greatestWordVarIdx w))
      (.var (Fin.last w.content.card)),
    w.toTerm.relabel (greatestWordVarIdx w)⟩

/-- Definitional equality for `greatestWordEq`. -/
theorem greatestWordEq_def {α : Type*} [LinearOrder α] (w : CommWord α) :
    greatestWordEq w =
      ⟨w.content.card + 1,
        AddIdempSemiring.addTerm (w.toTerm.relabel (greatestWordVarIdx w))
          (.var (Fin.last w.content.card)),
        w.toTerm.relabel (greatestWordVarIdx w)⟩ := rfl

/-- Semantic characterization of `greatestWordEq w`: `w.eval v + z = w.eval v` for all
valuations `v : α → S` and elements `z : S`. -/
theorem satisfiesEquation_greatestWordEq_iff {S α : Type*} [Add S] [Semigroup S] [IsCommMul S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S] [LinearOrder α]
    (w : CommWord α) :
    SatisfiesEquation S (greatestWordEq w).2.1 (greatestWordEq w).2.2 ↔
      ∀ (v : α → S) (z : S), w.eval v + z = w.eval v := by
  refine ⟨fun h v z ↦ ?_, fun h u ↦ ?_⟩
  · let u : Fin (w.content.card + 1) → S :=
      Fin.snoc (fun i : Fin w.content.card ↦ v (w.content.equivFin.symm i).1) z
    have hu_eq : ∀ a ∈ w.content, u (greatestWordVarIdx w a) = v a := fun a ha ↦ by
      have hidx : greatestWordVarIdx w a = (w.content.equivFin ⟨a, ha⟩).castSucc := by
        rw [greatestWordVarIdx_def, dite_eq_left ha]
      rw [hidx]
      simp [u, Fin.snoc_castSucc]
    have hsat := h u
    dsimp only [greatestWordEq] at hsat
    rw [AddIdempSemiring.realize_addTerm, Term.realize_relabel, CommWord.realize_toTerm,
      Term.realize_var, eval_congr_content (v₁ := u ∘ greatestWordVarIdx w) hu_eq] at hsat
    simpa [u] using hsat
  · let u' : Fin (w.content.card + 1) → S := u
    change Term.realize u' (AddIdempSemiring.addTerm (w.toTerm.relabel (greatestWordVarIdx w))
        (.var (Fin.last w.content.card))) =
      Term.realize u' (w.toTerm.relabel (greatestWordVarIdx w))
    rw [AddIdempSemiring.realize_addTerm, Term.realize_relabel, CommWord.realize_toTerm,
      Term.realize_var]
    exact h (u' ∘ greatestWordVarIdx w) (u' (Fin.last w.content.card))

/-- Equivalence between `greatestWordEq w` and `w + z ≈ w` for any explicit fresh variable
`z ∉ w.content`. -/
theorem satisfiesEquation_greatestWordEq_iff_var {S α : Type*} [Add S] [Semigroup S] [IsCommMul S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S] [LinearOrder α]
    (w : CommWord α) {z : α} (hz : z ∉ w.content) :
    SatisfiesEquation S (greatestWordEq w).2.1 (greatestWordEq w).2.2 ↔
      SatisfiesEquation S (AddIdempSemiring.addTerm w.toTerm (.var z)) w.toTerm := by
  rw [satisfiesEquation_greatestWordEq_iff]
  refine ⟨fun h v ↦ by
      rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, Term.realize_var]
      exact h v (v z),
    fun h v z₀ ↦ ?_⟩
  let v' : α → S := fun a ↦ if a = z then z₀ else v a
  have hcon : ∀ a ∈ w.content, v' a = v a := fun a ha ↦ by
    have haz : a ≠ z := fun hEq ↦ hz (hEq ▸ ha)
    simp [v', haz]
  have hv := h v'
  rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, Term.realize_var,
    eval_congr_content hcon] at hv
  simpa [v'] using hv

/-- If `greatestWordEq w₀` holds in `S` (satisfying `x * y + x = x * y`) and `mapCommWord f w₀`
divides `w`, then `greatestWordEq w` also holds in `S`. -/
theorem satisfiesEquation_greatestWordEq_of_factor {S α β : Type*} [AddIdempSemiring S]
    [IsCommMul S] [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    [LinearOrder α] [LinearOrder β] (hA : ∀ x y : S, x * y + x = x * y)
    {w₀ : CommWord β} (hw₀ : SatisfiesEquation S (greatestWordEq w₀).2.1 (greatestWordEq w₀).2.2)
    (f : β → α) {w : CommWord α} (hfac : (mapCommWord f w₀).IsFactorOf w) :
    SatisfiesEquation S (greatestWordEq w).2.1 (greatestWordEq w).2.2 := by
  rw [satisfiesEquation_greatestWordEq_iff] at hw₀ ⊢
  intro v z
  have hz_w₀ : AddIdempSemiring.natLE z ((mapCommWord f w₀).eval v) := by
    rw [eval_mapCommWord, AddIdempSemiring.natLE_iff, add_comm]
    exact hw₀ (v ∘ f) z
  have hw₀_w : AddIdempSemiring.natLE ((mapCommWord f w₀).eval v) (w.eval v) :=
    factor_eval_natLE hA hfac v
  rw [add_comm, ← AddIdempSemiring.natLE_iff]
  exact AddIdempSemiring.natLE_trans hz_w₀ hw₀_w

/-- Subvariety `varVOmega Ω = varM ⊓ [w + z_w ≈ w : w ∈ Ω]` of `varM`. -/
noncomputable def varVOmega {α : Type*} [LinearOrder α] (Ω : Set (CommWord α)) : AiVariety :=
  varM ⊓ aiVarietyModels (greatestWordEq '' Ω)

/-- Definitional equality for `varVOmega`. -/
theorem varVOmega_def {α : Type*} [LinearOrder α] (Ω : Set (CommWord α)) :
    varVOmega Ω = varM ⊓ aiVarietyModels (greatestWordEq '' Ω) := rfl

/-- `varVOmega Ω` is always a subvariety of `varM`. -/
theorem varVOmega_le_varM {α : Type*} [LinearOrder α] (Ω : Set (CommWord α)) :
    varVOmega Ω ≤ varM := by
  rw [varVOmega_def]; exact inf_le_left

/-- Membership characterization for `varVOmega Ω`. -/
theorem mem_varVOmega_iff {α : Type*} [LinearOrder α] (Ω : Set (CommWord α))
    {B : Bundled.{0} addIdempSemiring.Structure} :
    B ∈ varVOmega Ω ↔
      B ∈ varM ∧ ∀ w ∈ Ω, SatisfiesEquation B (greatestWordEq w).2.1 (greatestWordEq w).2.2 := by
  rw [varVOmega_def, AiVariety.mem_iff, AiVariety.coe_inf, coe_aiVarietyModels, Set.mem_inter_iff,
    mem_modelsFinEquations_iff]
  exact ⟨fun ⟨hM, hΩ⟩ ↦ ⟨hM, fun w hw ↦ hΩ _ ⟨w, hw, rfl⟩⟩,
    fun ⟨hM, hΩ⟩ ↦ ⟨hM, fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ hΩ w hw⟩⟩

/-- Extract compatible `AddIdempSemiring`, `IsCommMul`, and `eqA` satisfaction from `B ∈ varM`. -/
theorem exists_addIdempSemiring_of_mem_varM {B : Bundled.{0} addIdempSemiring.Structure}
    (hB : B ∈ varM) :
    ∃ (inst1 : AddIdempSemiring B) (_ : @IsCommMul B inst1.toMul),
      @AddIdempSemiring.toStructure B inst1 = B.str ∧
      @SatisfiesEquation _ B (@AddIdempSemiring.toStructure B inst1) _ eqA.2.1 eqA.2.2 := by
  have hBA : B ∈ varA := varM_le_varA hB
  rw [AiVariety.mem_iff, varA_def, coe_aiVarietyModels, sigmaA_def] at hBA
  have hcomm : B ∈ modelsFinEquations.{0, 0, 0}
      (commAiAxioms : Set addIdempSemiring.FinEquation) :=
    modelsFinEquations_anti (Finset.coe_subset.mpr
      ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))) hBA
  rcases models_commAiAxioms_iff.mp hcomm with ⟨inst1, inst2, hstr, hsemi⟩
  have hA0 := (mem_modelsFinEquations_iff.mp hBA) eqA
    (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  rcases B with ⟨β, str⟩; dsimp only at inst1 inst2 hstr hsemi hA0; subst hstr
  let _ := inst1
  let hc : IsCommMul β := isCommMul_of_toSemigroup_eq inst1 inst2 hsemi
  exact ⟨inst1, hc, rfl, hA0⟩

end GreatestWordEquations

/-! ### Linear and Single-Square Greatest Words and Equations -/

section LinearAndSingleSquareWords

/-- Linear product `x_0 ⋯ x_{r-1}` over `Fin r` for `1 ≤ r`. -/
def linearGreatestWord (r : ℕ) (hr : 1 ≤ r) : CommWord (Fin r) :=
  ⟨(Finset.univ : Finset (Fin r)).val, by
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    simpa using hne.ne_empty⟩

/-- Definitional equality for `linearGreatestWord`. -/
theorem linearGreatestWord_def (r : ℕ) (hr : 1 ≤ r) :
    linearGreatestWord r hr = ⟨(Finset.univ : Finset (Fin r)).val, by
      have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      simpa using hne.ne_empty⟩ := rfl

/-- Multiplicity of every `i : Fin r` in `linearGreatestWord r hr` is `1`. -/
@[simp] theorem count_linearGreatestWord (r : ℕ) (hr : 1 ≤ r) (i : Fin r) :
    (linearGreatestWord r hr).count i = 1 := by
  rw [CommWord.count_def, linearGreatestWord_def]
  exact Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ i)

/-- Length of `linearGreatestWord r hr` is `r`. -/
@[simp] theorem length_linearGreatestWord (r : ℕ) (hr : 1 ≤ r) :
    (linearGreatestWord r hr).length = r := by
  simp [CommWord.length_def, linearGreatestWord_def]

/-- Greatest linear-word equation `x_0 ⋯ x_{r-1} + z ≈ x_0 ⋯ x_{r-1}` (`1 ≤ r`). -/
noncomputable def linearGreatestEq (r : ℕ) (hr : 1 ≤ r) : addIdempSemiring.FinEquation :=
  greatestWordEq (linearGreatestWord r hr)

/-- Definitional equality for `linearGreatestEq`. -/
theorem linearGreatestEq_def (r : ℕ) (hr : 1 ≤ r) :
    linearGreatestEq r hr = greatestWordEq (linearGreatestWord r hr) := rfl

/-- Single-square word `x_0^2 x_1 ⋯ x_m` over `Fin (m + 1)`. -/
def singleSquareWord (m : ℕ) : CommWord (Fin (m + 1)) :=
  ⟨(0 : Fin (m + 1)) ::ₘ (Finset.univ : Finset (Fin (m + 1))).val,
    Multiset.cons_ne_zero⟩

/-- Definitional equality for `singleSquareWord`. -/
theorem singleSquareWord_def (m : ℕ) :
    singleSquareWord m =
      ⟨(0 : Fin (m + 1)) ::ₘ (Finset.univ : Finset (Fin (m + 1))).val,
        Multiset.cons_ne_zero⟩ := rfl

/-- Multiplicity of `i : Fin (m + 1)` in `singleSquareWord m` is `2` at `0` and `1` elsewhere. -/
@[simp] theorem count_singleSquareWord (m : ℕ) (i : Fin (m + 1)) :
    (singleSquareWord m).count i = if i = 0 then 2 else 1 := by
  rw [CommWord.count_def, singleSquareWord_def]
  by_cases hi : i = 0
  · subst hi
    rw [Multiset.count_cons_self,
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ _)]
    simp
  · rw [Multiset.count_cons_of_ne hi,
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ _)]
    simp [hi]

/-- Length of `singleSquareWord m` is `m + 2`. -/
@[simp] theorem length_singleSquareWord (m : ℕ) :
    (singleSquareWord m).length = m + 2 := by
  simp [CommWord.length_def, singleSquareWord_def]

/-- Greatest single-square-word equation `x_0^2 x_1 ⋯ x_m + z ≈ x_0^2 x_1 ⋯ x_m`. -/
noncomputable def singleSquareGreatestEq (m : ℕ) : addIdempSemiring.FinEquation :=
  greatestWordEq (singleSquareWord m)

/-- Definitional equality for `singleSquareGreatestEq`. -/
theorem singleSquareGreatestEq_def (m : ℕ) :
    singleSquareGreatestEq m = greatestWordEq (singleSquareWord m) := rfl

private lemma finUniv_val_eq_finRange (r : ℕ) :
    (Finset.univ : Finset (Fin r)).val = (List.finRange r : Multiset (Fin r)) :=
  Multiset.ext.mpr fun j ↦ by
    rw [Multiset.coe_count,
      List.count_eq_one_of_mem (List.nodup_finRange r) (List.mem_finRange j),
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ j)]

/-- Under `x * y + x = x * y`, `linearGreatestEq r hr` makes every word of length at least `r`
greatest. -/
theorem satisfiesEquation_linearGreatestEq_imp_of_le_length {S α : Type*}
    [AddIdempSemiring S] [IsCommMul S] [addIdempSemiring.Structure S]
    [AddIdempSemiring.CompatibleAddIdempSemiring S] [LinearOrder α]
    (hA : ∀ x y : S, x * y + x = x * y) {r : ℕ} (hr : 1 ≤ r)
    (hlin : SatisfiesEquation S (linearGreatestEq r hr).2.1 (linearGreatestEq r hr).2.2)
    {w : CommWord α} (hw : r ≤ w.length) :
    SatisfiesEquation S (greatestWordEq w).2.1 (greatestWordEq w).2.2 := by
  classical
  let l : List α := w.multiset.toList.take r
  have hlen_full : w.multiset.toList.length = w.length := Multiset.length_toList _
  have hlen : l.length = r := by simp [l, hlen_full, hw]
  let f : Fin r → α := fun i ↦ l[i.1]'(by omega)
  have hfac : (mapCommWord f (linearGreatestWord r hr)).IsFactorOf w := by
    rw [CommWord.isFactorOf_def, multiset_mapCommWord, linearGreatestWord_def]
    change Multiset.map f (Finset.univ : Finset (Fin r)).val ≤ w.multiset
    rw [finUniv_val_eq_finRange]
    have hl_ms : ((List.finRange r).map f : Multiset α) = (l : Multiset α) := by
      congr 1
      rw [← List.ofFn_eq_map]
      have hof : List.ofFn f = l := List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [f]
      exact hof
    change ((List.finRange r).map f : Multiset α) ≤ w.multiset
    rw [hl_ms]
    have htake : (l : Multiset α) ≤ (w.multiset.toList : Multiset α) :=
      Multiset.coe_le.mpr (List.take_sublist r w.multiset.toList).subperm
    simpa [Multiset.coe_toList] using htake
  exact satisfiesEquation_greatestWordEq_of_factor hA hlin f hfac

/-- Under `x * y + x = x * y`, `singleSquareGreatestEq m` makes every nonlinear word of length
at least `m + 2` greatest. -/
theorem satisfiesEquation_singleSquareGreatestEq_imp_of_not_isLinear {S α : Type*}
    [AddIdempSemiring S] [IsCommMul S] [addIdempSemiring.Structure S]
    [AddIdempSemiring.CompatibleAddIdempSemiring S] [LinearOrder α]
    (hA : ∀ x y : S, x * y + x = x * y) {m : ℕ}
    (hsq : SatisfiesEquation S (singleSquareGreatestEq m).2.1 (singleSquareGreatestEq m).2.2)
    {w : CommWord α} (hnl : ¬ w.IsLinear) (hw : m + 2 ≤ w.length) :
    SatisfiesEquation S (greatestWordEq w).2.1 (greatestWordEq w).2.2 := by
  classical
  rw [CommWord.isLinear_iff_count_le_one] at hnl
  push Not at hnl
  obtain ⟨x₀, hx₀⟩ := hnl
  have hx₀_le : ({x₀, x₀} : Multiset α) ≤ w.multiset := Multiset.le_iff_count.mpr fun a ↦ by
    by_cases ha : a = x₀
    · subst ha
      change Multiset.count a (a ::ₘ {a}) ≤ w.count a
      rw [Multiset.count_cons_self, Multiset.count_singleton_self]
      exact hx₀
    · change Multiset.count a (x₀ ::ₘ {x₀}) ≤ w.count a
      rw [Multiset.count_cons_of_ne ha, Multiset.count_singleton]
      simp [ha]
  obtain ⟨s, hs⟩ := Multiset.le_iff_exists_add.mp hx₀_le
  have hs_card : m ≤ s.card := by
    have hcard := congrArg Multiset.card hs
    rw [Multiset.card_add] at hcard
    change w.length = 2 + s.card at hcard
    omega
  let l : List α := s.toList.take m
  have hlen : l.length = m := by simp [l, Multiset.length_toList, hs_card]
  let f : Fin (m + 1) → α := fun i ↦ Fin.cases x₀ (fun j ↦ l[j.1]'(by omega)) i
  have hfac : (mapCommWord f (singleSquareWord m)).IsFactorOf w := by
    rw [CommWord.isFactorOf_def, hs, multiset_mapCommWord, singleSquareWord_def]
    have hcons : ((0 :: (List.finRange m).map Fin.succ : List (Fin (m + 1))) :
        Multiset (Fin (m + 1))) = (Finset.univ : Finset (Fin (m + 1))).val := by
      rw [finUniv_val_eq_finRange]
      refine Multiset.ext.mpr fun j ↦ ?_
      rw [Multiset.coe_count, Multiset.coe_count,
        List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange j)]
      induction j using Fin.cases with
      | zero => simp [List.count_cons_self, List.count_eq_zero]
      | succ k =>
        rw [List.count_cons_of_ne (Fin.succ_ne_zero k).symm,
          List.count_map_of_injective _ _ (Fin.succ_injective m)]
        exact List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange k)
    have hf_ms : (Finset.univ : Finset (Fin (m + 1))).val.map f = x₀ ::ₘ (l : Multiset α) := by
      rw [← hcons]
      change ((0 :: (List.finRange m).map Fin.succ).map f : Multiset α) = x₀ ::ₘ (l : Multiset α)
      have hlist : (0 :: (List.finRange m).map Fin.succ).map f = x₀ :: l := by
        rw [List.map_cons, List.map_map]
        have hf0 : f 0 = x₀ := rfl
        have htail : (List.finRange m).map (f ∘ Fin.succ) = l := by
          rw [← List.ofFn_eq_map]
          exact List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [f]
        rw [hf0, htail]
      rw [hlist]; rfl
    change Multiset.map f ((0 : Fin (m + 1)) ::ₘ (Finset.univ : Finset (Fin (m + 1))).val) ≤
      {x₀, x₀} + s
    rw [Multiset.map_cons, hf_ms]
    have htake : (l : Multiset α) ≤ (s.toList : Multiset α) :=
      Multiset.coe_le.mpr (List.take_sublist m s.toList).subperm
    have hls : (l : Multiset α) ≤ s := by simpa [Multiset.coe_toList] using htake
    have h2 : ({x₀, x₀} : Multiset α) + (l : Multiset α) = f 0 ::ₘ (x₀ ::ₘ (l : Multiset α)) := by
      simp [f, Multiset.cons_add]
    rw [← h2]
    exact add_le_add le_rfl hls
  exact satisfiesEquation_greatestWordEq_of_factor hA hsq f hfac

end LinearAndSingleSquareWords

end Papers.arxiv_2609_25843
