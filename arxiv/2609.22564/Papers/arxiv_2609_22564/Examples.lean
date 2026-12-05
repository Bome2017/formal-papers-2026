module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, "Generating Dicke State
   Graphs", arXiv:2609.22564 (v1), https://arxiv.org/abs/2609.22564. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22564.DickeGeneration

/-!
# Even Core Generation and Concrete Worked Examples

This module formalizes the even-size doubled complete core generation result and the concrete
worked examples and diagram witnesses from Figures 1--3 and Section 4 of the paper:
1. General even-mode doubled complete core generation (`coreVertexEquiv`,
   `doubledCoreGraph_even_card_coincidence`, `doubledCoreGraph_even_bitWeight`,
   `doubledCoreGraph_even_multiplicity`, `doubledCoreGraph_even_areProportional_dickeState`),
   proving that `doubledCoreGraph (Fin (2 * d))` generates $|D_d^{2d}\rangle$ with
   $2^d((2d - 1)!!)$ coincidences and uniform multiplicity $d!$.
2. `fig:k6-full`: doubled $K_6$ (`doubledCoreGraph (Fin 6)`), having $30$ crystals, $120$
   coincidences, Hamming weight $3$, uniform multiplicity $6$, and post-selected state
   proportional to $|D_3^6\rangle$.
3. `fig:n6-full`: $\texttt{G}(5, 1, \mathrm{sink})$ and $\texttt{G}(5, 1, \mathrm{source})$ on $6$
   paths and $25$ crystals, having $60$ coincidences, $10$ weight-$2$ support patterns with
   multiplicity $6$, and post-selected states proportional to $|D_2^5\rangle \otimes |0\rangle$
   and $|D_3^5\rangle \otimes |0\rangle$.
4. `fig:n6-matching`: explicit perfect matching $\{13, 24, 56\}$ (`figN6Matching`) in
   $\texttt{G}(5, 1, \mathrm{sink})$ registering the bitstring $110000$, together with concrete
   witnesses of the design rule and half-filling optimality (`designWitness_examples`).

## Main declarations

- `Papers.arxiv_2609_22564.coreVertexEquiv`,
  `Papers.arxiv_2609_22564.doubledCoreGraph_even_card_coincidence`,
  `Papers.arxiv_2609_22564.doubledCoreGraph_even_bitWeight`,
  `Papers.arxiv_2609_22564.doubledCoreGraph_even_multiplicity`,
  `Papers.arxiv_2609_22564.doubledCoreGraph_even_areProportional_dickeState`: general
  even-size doubled complete core Dicke state generation for $a = 2d$.
- `Papers.arxiv_2609_22564.figK6_card_crystals`,
  `Papers.arxiv_2609_22564.figK6_card_coincidence`,
  `Papers.arxiv_2609_22564.figK6_bitWeight`,
  `Papers.arxiv_2609_22564.figK6_multiplicity`,
  `Papers.arxiv_2609_22564.figK6_areProportional`: `fig:k6-full` witnesses.
- `Papers.arxiv_2609_22564.figN6Sink_card_paths`,
  `Papers.arxiv_2609_22564.figN6Sink_card_crystals`,
  `Papers.arxiv_2609_22564.figN6Sink_card_coincidence`,
  `Papers.arxiv_2609_22564.figN6Sink_multiplicity`,
  `Papers.arxiv_2609_22564.figN6Sink_card_support`,
  `Papers.arxiv_2609_22564.figN6Sink_areProportional`,
  `Papers.arxiv_2609_22564.figN6Source_card_coincidence`,
  `Papers.arxiv_2609_22564.figN6Source_areProportional`: `fig:n6-full` witnesses.
- `Papers.arxiv_2609_22564.figN6Edge13`, `Papers.arxiv_2609_22564.figN6Edge24`,
  `Papers.arxiv_2609_22564.figN6Edge56`, `Papers.arxiv_2609_22564.figN6Matching`,
  `Papers.arxiv_2609_22564.figN6Matching_registeredWord`,
  `Papers.arxiv_2609_22564.figN6Matching_bitWeight`,
  `Papers.arxiv_2609_22564.designWitness_examples`: `fig:n6-matching` witness and concrete
  design-rule / optimality parameters.

## Source correspondence

- `main.tex` (`arXiv:2609.22564v1`, Sections 3--4):
  - Section 3 prose (`|D_d^a⟩` for `a = 2 * d`) and : `coreVertexEquiv`,
    `doubledCoreGraph_even_card_coincidence`, `doubledCoreGraph_even_bitWeight`,
    `doubledCoreGraph_even_multiplicity`, `doubledCoreGraph_even_areProportional_dickeState`,
    `figK6_card_crystals`, `figK6_card_coincidence`, `figK6_bitWeight`, `figK6_multiplicity`,
    `figK6_areProportional`
  - : `figN6Sink_card_paths`, `figN6Sink_card_crystals`,
    `figN6Sink_card_coincidence`, `figN6Sink_multiplicity`, `figN6Sink_card_support`,
    `figN6Sink_areProportional`, `figN6Source_card_coincidence`, `figN6Source_areProportional`
  - : `figN6Edge13`, `figN6Edge24`, `figN6Edge56`, `figN6Matching`,
    `figN6Matching_registeredWord`, `figN6Matching_bitWeight`
  - , : `designWitness_examples`

## Formalization Notes

None.
-/

public section

open scoped Graph

namespace Papers.arxiv_2609_22564

section EvenCoreGeneration

open scoped Nat

/-- Canonical vertex enumeration `V((doubledCoreGraph (Fin a)).graph) ≃ Fin a`. -/
@[expose]
def coreVertexEquiv (a : ℕ) : V((doubledCoreGraph (Fin a)).graph) ≃ Fin a :=
  Equiv.Set.univ (Fin a)

/-- Inverse evaluation of `coreVertexEquiv a`. -/
theorem coreVertexEquiv_symm_apply (a : ℕ) (i : Fin a) :
    (coreVertexEquiv a).symm i = ⟨i, Set.mem_univ i⟩ :=
  rfl

/-- Number of coincidences of `doubledCoreGraph (Fin (2 * d))`: equals `2 ^ d * (2 * d - 1)‼`. -/
theorem doubledCoreGraph_even_card_coincidence (d : ℕ) :
    Fintype.card (doubledCoreGraph (Fin (2 * d))).Coincidence = 2 ^ d * (2 * d - 1)‼ :=
  card_coreCoincidence (Fin (2 * d)) (Fintype.card_fin (2 * d))

/-- Every coincidence of `doubledCoreGraph (Fin (2 * d))` registers a bitstring of Hamming weight
`d`. -/
theorem doubledCoreGraph_even_bitWeight (d : ℕ) (M : (doubledCoreGraph (Fin (2 * d))).Coincidence) :
    QuantumInformation.bitWeight
        ((doubledCoreGraph (Fin (2 * d))).registeredWord (coreVertexEquiv (2 * d)) M) =
      d := by
  classical
  rw [QuantumInformation.bitWeight_def,
    (doubledCoreGraph (Fin (2 * d))).wordWeight_registeredWord_eq_sum_excitationYield
      (coreVertexEquiv (2 * d)) M]
  have hsum : (∑ e ∈ M.1.toFinite.toFinset, (doubledCoreGraph (Fin (2 * d))).excitationYield e.1) =
      M.1.ncard := by
    have h1 : ∀ e ∈ M.1.toFinite.toFinset,
        (doubledCoreGraph (Fin (2 * d))).excitationYield e.1 = 1 :=
      fun e _ ↦ doubledCoreGraph_excitationYield (Fin (2 * d)) e.1
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, ← Set.ncard_coe_finset,
      M.1.toFinite.coe_toFinset]
  have hV : V((doubledCoreGraph (Fin (2 * d))).graph).ncard = 2 * d := by
    rw [doubledCoreGraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have htwo := (doubledCoreGraph (Fin (2 * d))).ncard_vertexSet_eq_two_mul_ncard_coincidence M
  rw [hV] at htwo
  omega

private def sigmaFiberEquiv {α : Type*} (P : α → Type*) (a : α) :
    {p : Σ x : α, P x // p.1 = a} ≃ P a where
  toFun p := p.2 ▸ p.1.2
  invFun y := ⟨⟨a, y⟩, rfl⟩
  left_inv := by rintro ⟨⟨x, y⟩, rfl⟩; rfl
  right_inv _ := rfl

private lemma core_registeredWord_eq_iff (a : ℕ) (x : Fin a → Bool)
    (M : (doubledCoreGraph (Fin a)).Coincidence) :
    (doubledCoreGraph (Fin a)).registeredWord (coreVertexEquiv a) M = x ↔
      (coreCoincidenceEquiv (Fin a) M).1 = Finset.univ.filter fun i : Fin a ↦ x i = true := by
  obtain ⟨⟨S', f⟩, rfl⟩ := (coreCoincidenceEquiv (Fin a)).symm.surjective M
  rw [Equiv.apply_symm_apply]
  constructor
  · intro hreg
    ext i
    have hi := congr_arg (fun b ↦ b = true) (congr_fun hreg i)
    rw [ExperimentGraph.registeredWord_eq_true_iff, coreVertexEquiv_symm_apply,
      mem_registeredSet_coreCoincidenceEquiv_symm] at hi
    simpa [Finset.mem_coe] using hi
  · rintro rfl
    ext i
    rw [Bool.eq_iff_iff, ExperimentGraph.registeredWord_eq_true_iff, coreVertexEquiv_symm_apply,
      mem_registeredSet_coreCoincidenceEquiv_symm]
    simp

/-- Exact bitstring multiplicity in `doubledCoreGraph (Fin (2 * d))`: equals `d !` on every
weight-`d` bitstring and `0` elsewhere. -/
theorem doubledCoreGraph_even_multiplicity (d : ℕ) (x : Fin (2 * d) → Bool) :
    (doubledCoreGraph (Fin (2 * d))).multiplicity (coreVertexEquiv (2 * d)) x =
      if QuantumInformation.bitWeight x = d then d ! else 0 := by
  classical
  let S : Finset (Fin (2 * d)) := Finset.univ.filter fun i : Fin (2 * d) ↦ x i = true
  have hS_card : S.card = QuantumInformation.bitWeight x := by
    rw [QuantumInformation.bitWeight_def]
  split_ifs with hwt
  · rw [ExperimentGraph.multiplicity_def]
    have h1 : (Finset.univ.filter fun M : (doubledCoreGraph (Fin (2 * d))).Coincidence ↦
        (doubledCoreGraph (Fin (2 * d))).registeredWord (coreVertexEquiv (2 * d)) M = x).card =
        Fintype.card {M : (doubledCoreGraph (Fin (2 * d))).Coincidence //
          (doubledCoreGraph (Fin (2 * d))).registeredWord (coreVertexEquiv (2 * d)) M = x} :=
      (Fintype.card_subtype _).symm
    have he₁ :
        {M : (doubledCoreGraph (Fin (2 * d))).Coincidence //
          (doubledCoreGraph (Fin (2 * d))).registeredWord (coreVertexEquiv (2 * d)) M = x} ≃
        {p : Σ S' : Finset (Fin (2 * d)), (S' ≃ {j : Fin (2 * d) // j ∉ S'}) // p.1 = S} :=
      (Equiv.subtypeEquivRight fun M ↦ core_registeredWord_eq_iff (2 * d) x M).trans
        (Equiv.subtypeEquiv (coreCoincidenceEquiv (Fin (2 * d))) fun _ ↦ Iff.rfl)
    have he₂ := he₁.trans
      (sigmaFiberEquiv (fun S' : Finset (Fin (2 * d)) ↦ S' ≃ {j : Fin (2 * d) // j ∉ S'}) S)
    have hcompl : Fintype.card {j : Fin (2 * d) // j ∉ S} = d := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS_card, hwt]
      omega
    have hS_eq : Fintype.card S = d := by rw [Fintype.card_coe, hS_card, hwt]
    let eS := Fintype.equivOfCardEq (hS_eq.trans (Fintype.card_fin d).symm)
    let eC := Fintype.equivOfCardEq (hcompl.trans (Fintype.card_fin d).symm)
    rw [h1, Fintype.card_congr he₂, Fintype.card_congr (eS.equivCongr eC), Fintype.card_perm,
      Fintype.card_fin]
  · rw [ExperimentGraph.multiplicity_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro M _ hMx
    exact hwt (hMx ▸ doubledCoreGraph_even_bitWeight d M)

/-- Even-size doubled complete core gadget `doubledCoreGraph (Fin (2 * d))` generates a state
projectively proportional to $|D_d^{2d}\rangle$. -/
theorem doubledCoreGraph_even_areProportional_dickeState (d : ℕ) :
    QuantumInformation.AreProportional
      ((doubledCoreGraph (Fin (2 * d))).postSelectedState (coreVertexEquiv (2 * d)))
      (QuantumInformation.dickeState (2 * d) d) := by
  refine QuantumInformation.areProportional_of_pos_real
    (r := (d ! : ℝ) * Real.sqrt (Nat.choose (2 * d) d : ℝ)) ?_ ?_
  · exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos d))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega))))
  · ext x
    rw [ExperimentGraph.postSelectedState_apply, doubledCoreGraph_even_multiplicity d x,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, QuantumInformation.dickeState_apply]
    have hpos : Real.sqrt (Nat.choose (2 * d) d : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).ne'
    split_ifs with hx
    · simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos, Complex.ofReal_one,
        mul_one]
    · simp

end EvenCoreGeneration

section FigureK6

/-- In `fig:k6-full`, `doubledCoreGraph (Fin 6)` contains `30` crystals. -/
theorem figK6_card_crystals : Fintype.card (CoreEdge (Fin 6)) = 30 := by
  rw [card_coreEdge, Fintype.card_fin]

/-- In `fig:k6-full`, `doubledCoreGraph (Fin 6)` admits `120` coincidences. -/
theorem figK6_card_coincidence :
    Fintype.card (doubledCoreGraph (Fin 6)).Coincidence = 120 := by
  rw [doubledCoreGraph_even_card_coincidence 3]
  decide

/-- In `fig:k6-full`, every coincidence registers a bitstring of Hamming weight `3`. -/
theorem figK6_bitWeight (M : (doubledCoreGraph (Fin 6)).Coincidence) :
    QuantumInformation.bitWeight
        ((doubledCoreGraph (Fin 6)).registeredWord (coreVertexEquiv 6) M) = 3 :=
  doubledCoreGraph_even_bitWeight 3 M

/-- In `fig:k6-full`, every weight-`3` bitstring arises from `6` coincidences. -/
theorem figK6_multiplicity (x : Fin 6 → Bool) (hx : QuantumInformation.bitWeight x = 3) :
    (doubledCoreGraph (Fin 6)).multiplicity (coreVertexEquiv 6) x = 6 := by
  rw [doubledCoreGraph_even_multiplicity 3 x, ite_eq_left hx]
  decide

/-- In `fig:k6-full`, `doubledCoreGraph (Fin 6)` generates a post-selected state proportional to
$|D_3^6\rangle$. -/
theorem figK6_areProportional :
    QuantumInformation.AreProportional
      ((doubledCoreGraph (Fin 6)).postSelectedState (coreVertexEquiv 6))
      (QuantumInformation.dickeState 6 3) :=
  doubledCoreGraph_even_areProportional_dickeState 3

end FigureK6

section FigureN6

/-- In `fig:n6-full`, `dickeGadgetGraph (Fin 5) (Fin 1) .sink` has `6` optical paths. -/
theorem figN6Sink_card_paths :
    V((dickeGadgetGraph (Fin 5) (Fin 1) .sink).graph).ncard = 6 := by
  rw [card_gadgetVertex, Fintype.card_fin, Fintype.card_fin]

/-- In `fig:n6-full`, `dickeGadgetGraph (Fin 5) (Fin 1) .sink` contains `25` crystals. -/
theorem figN6Sink_card_crystals : Fintype.card (GadgetEdge (Fin 5) (Fin 1)) = 25 := by
  rw [card_gadgetEdge, Fintype.card_fin, Fintype.card_fin]

/-- In `fig:n6-full`, `dickeGadgetGraph (Fin 5) (Fin 1) .sink` admits `60` coincidences. -/
theorem figN6Sink_card_coincidence :
    Fintype.card (dickeGadgetGraph (Fin 5) (Fin 1) .sink).Coincidence = 60 := by
  rw [card_gadgetCoincidence_eq_div (Fin 5) (Fin 1) .sink (Fintype.card_fin 5)
    (Fintype.card_fin 1) (by decide) (by decide)]
  decide

/-- In `fig:n6-full`, each weight-`2` signal bitstring extended by vacuum on the spectator path has
multiplicity `3! = 6` in `dickeGadgetGraph (Fin 5) (Fin 1) .sink`. -/
theorem figN6Sink_multiplicity (x : Fin 5 → Bool) (hx : QuantumInformation.bitWeight x = 2) :
    (dickeGadgetGraph (Fin 5) (Fin 1) .sink).multiplicity (gadgetVertexEquiv 5 1)
      (Fin.append x (fun _ : Fin 1 ↦ false)) = 6 := by
  rw [dickeGadgetGraph_multiplicity_append_false (a := 5) (b := 1) .sink (by decide) (by decide)
    x hx]
  decide

/-- In `fig:n6-full`, precisely `10` weight-`2` computational-basis bitstrings appear in the support
of `dickeGadgetGraph (Fin 5) (Fin 1) .sink`. -/
theorem figN6Sink_card_support :
    (Finset.univ.filter fun z : Fin 6 → Bool ↦
      0 < (dickeGadgetGraph (Fin 5) (Fin 1) .sink).multiplicity
        (gadgetVertexEquiv 5 1) z).card = 10 := by
  rw [dickeGadgetGraph_card_support_eq_choose (a := 5) (b := 1) .sink (by decide) (by decide),
    targetWeight_sink]
  decide

/-- In `fig:n6-full`, `dickeGadgetGraph (Fin 5) (Fin 1) .sink` generates a post-selected state
proportional to $|D_2^5\rangle \otimes |0\rangle$. -/
theorem figN6Sink_areProportional :
    QuantumInformation.AreProportional
      ((dickeGadgetGraph (Fin 5) (Fin 1) .sink).postSelectedState (gadgetVertexEquiv 5 1))
      (QuantumInformation.qubitTensor (QuantumInformation.dickeState 5 2)
        (QuantumInformation.ket (fun _ : Fin 1 ↦ false))) :=
  dickeGadgetGraph_postSelectedState_areProportional .sink (by decide) (by decide)

/-- In `fig:n6-full` (source configuration), `dickeGadgetGraph (Fin 5) (Fin 1) .source` also
admits `60` coincidences. -/
theorem figN6Source_card_coincidence :
    Fintype.card (dickeGadgetGraph (Fin 5) (Fin 1) .source).Coincidence = 60 := by
  rw [← card_gadgetCoincidence_sink_eq_source (Fin 5) (Fin 1), figN6Sink_card_coincidence]

/-- In `fig:n6-full` (source configuration), `dickeGadgetGraph (Fin 5) (Fin 1) .source` generates
a post-selected state proportional to $|D_3^5\rangle \otimes |0\rangle$. -/
theorem figN6Source_areProportional :
    QuantumInformation.AreProportional
      ((dickeGadgetGraph (Fin 5) (Fin 1) .source).postSelectedState (gadgetVertexEquiv 5 1))
      (QuantumInformation.qubitTensor (QuantumInformation.dickeState 5 3)
        (QuantumInformation.ket (fun _ : Fin 1 ↦ false))) :=
  dickeGadgetGraph_postSelectedState_areProportional .source (by decide) (by decide)

/-- Crystal `13` (0-indexed `(0, 2)`) of `fig:n6-matching`, excited at vertex `0` (label `1`) and
ground at vertex `2` (label `3`). -/
def figN6Edge13 : GadgetEdge (Fin 5) (Fin 1) :=
  .inl ⟨(0, 2), by decide⟩

/-- Crystal `24` (0-indexed `(1, 3)`) of `fig:n6-matching`, excited at vertex `1` (label `2`) and
ground at vertex `3` (label `4`). -/
def figN6Edge24 : GadgetEdge (Fin 5) (Fin 1) :=
  .inl ⟨(1, 3), by decide⟩

/-- Crystal `56` (0-indexed `(4, 0)`) of `fig:n6-matching`, ground at both vertex `4` (label `5`)
and spectator `0` (label `6`). -/
def figN6Edge56 : GadgetEdge (Fin 5) (Fin 1) :=
  .inr (4, 0)

private def figN6Set : Set E((dickeGadgetGraph (Fin 5) (Fin 1) .sink).graph) :=
  {⟨figN6Edge13, Set.mem_univ _⟩, ⟨figN6Edge24, Set.mem_univ _⟩, ⟨figN6Edge56, Set.mem_univ _⟩}

/-- The explicit perfect matching `{13, 24, 56}` of `dickeGadgetGraph (Fin 5) (Fin 1) .sink` shown
in `fig:n6-matching`. -/
noncomputable def figN6Matching : (dickeGadgetGraph (Fin 5) (Fin 1) .sink).Coincidence := by
  refine ⟨figN6Set, Graph.isPerfectMatching_def.mpr ⟨Graph.isMatching_def.mpr
    ⟨fun e _ x hloop ↦ (dickeGadgetGraph _ _ _).loopless.not_isLoopAt e.1 x hloop, ?_⟩, ?_⟩⟩
  · rintro e₁ he₁ e₂ he₂ hee' w ⟨hw₁, hw₂⟩
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl
    · exact hee' rfl
    · rcases w with i | v <;> simp [figN6Edge13, figN6Edge24] at hw₁ hw₂ ; omega
    · rcases w with i | v <;> simp [figN6Edge13, figN6Edge56] at hw₁ hw₂ ; omega
    · rcases w with i | v <;> simp [figN6Edge24, figN6Edge13] at hw₁ hw₂ ; omega
    · exact hee' rfl
    · rcases w with i | v <;> simp [figN6Edge24, figN6Edge56] at hw₁ hw₂ ; omega
    · rcases w with i | v <;> simp [figN6Edge56, figN6Edge13] at hw₁ hw₂ ; omega
    · rcases w with i | v <;> simp [figN6Edge56, figN6Edge24] at hw₁ hw₂ ; omega
    · exact hee' rfl
  · rintro ⟨i | v, _⟩
    · fin_cases i
      · exact ⟨⟨figN6Edge13, Set.mem_univ _⟩, Or.inl rfl, by simp [figN6Edge13]⟩
      · exact ⟨⟨figN6Edge24, Set.mem_univ _⟩, Or.inr (Or.inl rfl), by simp [figN6Edge24]⟩
      · exact ⟨⟨figN6Edge13, Set.mem_univ _⟩, Or.inl rfl, by simp [figN6Edge13]⟩
      · exact ⟨⟨figN6Edge24, Set.mem_univ _⟩, Or.inr (Or.inl rfl), by simp [figN6Edge24]⟩
      · exact ⟨⟨figN6Edge56, Set.mem_univ _⟩, Or.inr (Or.inr rfl), by simp [figN6Edge56]⟩
    · fin_cases v
      exact ⟨⟨figN6Edge56, Set.mem_univ _⟩, Or.inr (Or.inr rfl), by simp [figN6Edge56]⟩

/-- The explicit matching `figN6Matching` (`{13, 24, 56}`) registers the computational-basis
bitstring `110000`. -/
theorem figN6Matching_registeredWord :
    (dickeGadgetGraph (Fin 5) (Fin 1) .sink).registeredWord (gadgetVertexEquiv 5 1)
      figN6Matching = fun i : Fin 6 ↦ decide (i.val < 2) := by
  ext k
  have h13 : ⟨figN6Edge13, Set.mem_univ _⟩ ∈ figN6Matching.1 := Or.inl rfl
  have h24 : ⟨figN6Edge24, Set.mem_univ _⟩ ∈ figN6Matching.1 := Or.inr (Or.inl rfl)
  have h56 : ⟨figN6Edge56, Set.mem_univ _⟩ ∈ figN6Matching.1 := Or.inr (Or.inr rfl)
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · rw [ExperimentGraph.registeredWord_eq_armColor_feedingCrystal, gadgetVertexEquiv_symm_castAdd]
    fin_cases i
    · rw [← (dickeGadgetGraph (Fin 5) (Fin 1) .sink).eq_feedingCrystal_of_inc figN6Matching h13
          ((dickeGadgetGraph_inc_inl_inl _ _ _ _ _).mpr (Or.inl rfl))]
      simp only [figN6Edge13, dickeGadgetGraph_armColor_inl]
      decide
    · rw [← (dickeGadgetGraph (Fin 5) (Fin 1) .sink).eq_feedingCrystal_of_inc figN6Matching h24
          ((dickeGadgetGraph_inc_inl_inl _ _ _ _ _).mpr (Or.inl rfl))]
      simp only [figN6Edge24, dickeGadgetGraph_armColor_inl]
      decide
    · rw [← (dickeGadgetGraph (Fin 5) (Fin 1) .sink).eq_feedingCrystal_of_inc figN6Matching h13
          ((dickeGadgetGraph_inc_inl_inl _ _ _ _ _).mpr (Or.inr rfl))]
      simp only [figN6Edge13, dickeGadgetGraph_armColor_inl]
      decide
    · rw [← (dickeGadgetGraph (Fin 5) (Fin 1) .sink).eq_feedingCrystal_of_inc figN6Matching h24
          ((dickeGadgetGraph_inc_inl_inl _ _ _ _ _).mpr (Or.inr rfl))]
      simp only [figN6Edge24, dickeGadgetGraph_armColor_inl]
      decide
    · rw [← (dickeGadgetGraph (Fin 5) (Fin 1) .sink).eq_feedingCrystal_of_inc figN6Matching h56
          ((dickeGadgetGraph_inc_inr_inl _ _ _ _ _).mpr rfl)]
      simp only [figN6Edge56, dickeGadgetGraph_armColor_inl]
      decide
  · rw [ExperimentGraph.registeredWord_eq_armColor_feedingCrystal, gadgetVertexEquiv_symm_natAdd]
    fin_cases j
    rw [← (dickeGadgetGraph (Fin 5) (Fin 1) .sink).eq_feedingCrystal_of_inc figN6Matching h56
        ((dickeGadgetGraph_inc_inr_inr _ _ _ _ _).mpr rfl)]
    simp only [dickeGadgetGraph_armColor_inr]
    decide

/-- The explicit matching `figN6Matching` registers Hamming weight `2`. -/
theorem figN6Matching_bitWeight :
    QuantumInformation.bitWeight ((dickeGadgetGraph (Fin 5) (Fin 1) .sink).registeredWord
      (gadgetVertexEquiv 5 1) figN6Matching) = 2 := by
  rw [figN6Matching_registeredWord]
  decide

end FigureN6

section DesignWitnesses

/-- Concrete witnesses of the design rule and half-filling regimes on `(5, 2)` (sink, below half),
`(5, 3)` (source, above half, mode-optimal), `(6, 3)` (sink, zero spectators, mode-optimal), and
the $W$-state instance `(4, 1)` (sink, non-optimal). -/
theorem designWitness_examples :
    (designSpectators 5 2 = 1 ∧ designMode 5 2 = .sink ∧ 5 + designSpectators 5 2 = 6) ∧
      (designSpectators 5 3 = 1 ∧ designMode 5 3 = .source ∧ 5 + designSpectators 5 3 = 6) ∧
      (designSpectators 6 3 = 0 ∧ designMode 6 3 = .sink ∧ 6 + designSpectators 6 3 = 6) ∧
      (designSpectators 4 1 = 2 ∧ designMode 4 1 = .sink ∧ 4 + designSpectators 4 1 = 6) := by
  decide

end DesignWitnesses

end Papers.arxiv_2609_22564
