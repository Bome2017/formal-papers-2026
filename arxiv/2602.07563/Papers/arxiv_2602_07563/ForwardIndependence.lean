module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Moment generating
   functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 (v1),
   https://arxiv.org/abs/2602.07563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2602_07563.ProbabilisticProof
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Forward Independence and the Independence Lemma

Formalization of Section 3.3 of `arXiv:2602.07563v1` under standard
Lean axioms.

## Source correspondence

- `\label{L:forward}` (`Moments1.tex`, lines 5936–5960): `forward_integral_ghost_succ`,
  `forward_integral_ghost_eq`, `forward_integral_unmatched_matched`,
  `forward_cond_prob_ghost_succ`, `forward_cond_prob_unmatched_matched`,
  `forward_cond_indepFun_cost_newGhost`.
- `\label{L:independence}` (`Moments1.tex`, lines 5964–6001): `ghostExpectation_eq_finite_h`
  (`\eqref{hd}`), `tendsto_ghostExpectation_div_pow_of_mixed` (`\eqref{independenceLemma}`).

## Formalization Notes

None.
-/

open scoped BigOperators Topology MeasureTheory ProbabilityTheory Polynomial
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2602_07563

public section

/-! ### Section 1: Combinatorial Cells and Single-Column Conditioning for Lemma 6 -/

section ForwardConditioning

private def isInEdge {m n : ℕ} (S_A : Finset (Fin m)) (S_g : Finset (Fin n))
    (e : Option (Fin m) × Fin n) : Prop :=
  match e.1 with | some a => a ∈ S_A | none => e.2 ∈ S_g

private instance instDecidableIsInEdge {m n : ℕ} (S_A : Finset (Fin m)) (S_g : Finset (Fin n))
    (e : Option (Fin m) × Fin n) : Decidable (isInEdge S_A S_g e) := by
  rcases e with ⟨_ | a, b⟩ <;> simp only [isInEdge] <;> infer_instance

private def freeRows {m : ℕ} (S_A : Finset (Fin m)) : Finset (Option (Fin m)) :=
  insert none ((Finset.univ \ S_A).map ⟨some, Option.some_injective _⟩)

private lemma mem_freeRows {m : ℕ} {S_A : Finset (Fin m)} {r : Option (Fin m)} :
    r ∈ freeRows S_A ↔ match r with | none => True | some a => a ∉ S_A := by
  rcases r with _ | a <;> simp [freeRows]

private lemma none_mem_freeRows {m : ℕ} (S_A : Finset (Fin m)) :
    (none : Option (Fin m)) ∈ freeRows S_A := Finset.mem_insert_self _ _

private lemma freeRows_nonempty {m : ℕ} (S_A : Finset (Fin m)) : (freeRows S_A).Nonempty :=
  ⟨none, none_mem_freeRows S_A⟩

private lemma isInEdge_iff_not_mem_freeRows {m n : ℕ} {S_A : Finset (Fin m)}
    {S_g : Finset (Fin n)} {b : Fin n} (hb : b ∉ S_g) (r : Option (Fin m)) :
    ¬ isInEdge S_A S_g (r, b) ↔ r ∈ freeRows S_A := by
  rcases r with _ | a <;> simp [isInEdge, mem_freeRows, hb]

private lemma sum_freeRows_rate {m n : ℕ} (S_A : Finset (Fin m)) (b : Fin n) (h : ℝ) :
    (∑ r : {r : Option (Fin m) // r ∈ freeRows S_A}, ghostEdgeRate m n h (r.1, b)) =
      ((m - S_A.card : ℕ) : ℝ) + h := by
  have hcard : (Finset.univ \ S_A).card = m - S_A.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_coe_sort (freeRows S_A) (fun r ↦ ghostEdgeRate m n h (r, b)), freeRows,
    Finset.sum_insert (by simp), ghostEdgeRate_none, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, ghostEdgeRate_some, Finset.sum_const, nsmul_eq_mul,
    mul_one, hcard, add_comm]

private def allSubMatch (k m n : ℕ) : Finset (Finset (Option (Fin m) × Fin n)) :=
  (ghostKMatchings m n (k - 1)).filter fun M ↦ ∀ e ∈ M, ∀ _ : 1 ≤ n, e.2 ≠ ⟨n - 1, by omega⟩

private lemma mem_allSubMatch {k m n : ℕ} {M : Finset (Option (Fin m) × Fin n)} :
    M ∈ allSubMatch k m n ↔ IsSubgraphGhostKMatching (k - 1) m n M := by
  simp [allSubMatch, isSubgraphGhostKMatching_iff]

private def subMatchInCell {k m n : ℕ} (S_A : Finset (Fin m)) (S_g : Finset (Fin n)) :
    Finset (Finset (Option (Fin m) × Fin n)) :=
  (allSubMatch k m n).filter fun M ↦ matchedOrdinary M = S_A ∧ ghostMatchedB M = S_g

private lemma mem_subMatchInCell {k m n : ℕ} {S_A : Finset (Fin m)} {S_g : Finset (Fin n)}
    {M : Finset (Option (Fin m) × Fin n)} :
    M ∈ subMatchInCell (k := k) S_A S_g ↔
      IsSubgraphGhostKMatching (k - 1) m n M ∧ matchedOrdinary M = S_A ∧ ghostMatchedB M = S_g := by
  simp [subMatchInCell, mem_allSubMatch]

private def CellWeak {k m n : ℕ} (S_A : Finset (Fin m)) (S_g : Finset (Fin n))
    (ω : Option (Fin m) × Fin n → ℝ) : Prop :=
  ∃ M ∈ subMatchInCell (k := k) S_A S_g,
    ∀ M' ∈ allSubMatch k m n, matchingCost ω M ≤ matchingCost ω M'

private lemma measurableSet_cellWeak {k m n : ℕ} (S_A : Finset (Fin m)) (S_g : Finset (Fin n)) :
    MeasurableSet {ω : Option (Fin m) × Fin n → ℝ | CellWeak (k := k) S_A S_g ω} := by
  rw [show {ω : Option (Fin m) × Fin n → ℝ | CellWeak (k := k) S_A S_g ω} =
      ⋃ M ∈ subMatchInCell (k := k) S_A S_g,
        ⋂ M' ∈ allSubMatch k m n, {ω | matchingCost ω M ≤ matchingCost ω M'} by
    ext ω; simp [CellWeak]]
  refine Finset.measurableSet_biUnion _ fun M _ ↦ Finset.measurableSet_biInter _ fun M' _ ↦ ?_
  simp_rw [matchingCost_def]
  exact measurableSet_le (Finset.measurable_sum M fun e _ ↦ measurable_pi_apply e)
    (Finset.measurable_sum M' fun e _ ↦ measurable_pi_apply e)

private def OutMinAgree {m n : ℕ} (S_A : Finset (Fin m)) (S_g : Finset (Fin n))
    (ω₁ ω₂ : Option (Fin m) × Fin n → ℝ) : Prop :=
  ∀ b : Fin n,
    (∀ e : Option (Fin m) × Fin n, e.2 = b → ¬ isInEdge S_A S_g e →
      ∃ e' : Option (Fin m) × Fin n, e'.2 = b ∧ ¬ isInEdge S_A S_g e' ∧ ω₂ e' ≤ ω₁ e) ∧
    (∀ e : Option (Fin m) × Fin n, e.2 = b → ¬ isInEdge S_A S_g e →
      ∃ e' : Option (Fin m) × Fin n, e'.2 = b ∧ ¬ isInEdge S_A S_g e' ∧ ω₁ e' ≤ ω₂ e)

private lemma cellWeak_iff_of_agree_in_and_outMin {k m n : ℕ} (hn : 1 ≤ n)
    {S_A : Finset (Fin m)} {S_g : Finset (Fin n)} {ω₁ ω₂ : Option (Fin m) × Fin n → ℝ}
    (hin : ∀ e, isInEdge S_A S_g e → ω₁ e = ω₂ e) (hout : OutMinAgree S_A S_g ω₁ ω₂) :
    CellWeak (k := k) S_A S_g ω₁ ↔ CellWeak (k := k) S_A S_g ω₂ := by
  let eqv := subgraphGhostKMatchingEquiv (k := k - 1) (m := m) hn
  suffices hM : ∀ M ∈ subMatchInCell (k := k) S_A S_g,
      (∀ M' ∈ allSubMatch k m n, matchingCost ω₁ M ≤ matchingCost ω₁ M') ↔
        (∀ M' ∈ allSubMatch k m n, matchingCost ω₂ M ≤ matchingCost ω₂ M') from
    ⟨fun ⟨M, hMm, h⟩ ↦ ⟨M, hMm, (hM M hMm).mp h⟩, fun ⟨M, hMm, h⟩ ↦ ⟨M, hMm, (hM M hMm).mpr h⟩⟩
  intro M hMm; rcases mem_subMatchInCell.mp hMm with ⟨hMsub, hMA, hMg⟩
  let M₀ := eqv.symm ⟨M, hMsub⟩
  have hM_eq : (eqv M₀).1 = M := congrArg Subtype.val (eqv.apply_symm_apply ⟨M, hMsub⟩)
  have hmem_iff : ∀ x : Option (Fin m) × Fin (n - 1),
      x ∈ M₀.1 ↔ embedSubgraphGhostEdge m n x ∈ M := fun x ↦ by
    have hc := matchingCost_subgraphGhostKMatchingEquiv hn
      (fun e' ↦ if e' = embedSubgraphGhostEdge m n x then (1 : ℝ) else 0) M₀
    rw [hM_eq, matchingCost_def, matchingCost_def] at hc
    simp only [Finset.sum_ite_eq', (embedSubgraphGhostEdge m n).injective.eq_iff] at hc
    split_ifs at hc with h1 h2 h2 <;> simp_all
  have hcond_eq : ∀ e : Option (Fin m) × Fin (n - 1),
      IsConditionedEdge M₀.1 e ↔ isInEdge S_A S_g (embedSubgraphGhostEdge m n e) := by
    rintro ⟨_ | a, b⟩
    · simp only [isConditionedEdge_none, hmem_iff, isInEdge, embedSubgraphGhostEdge_apply,
        ← hMg, mem_ghostMatchedB]
    · simp only [isConditionedEdge_some, isInEdge, embedSubgraphGhostEdge_apply, ← hMA,
        mem_matchedOrdinary]
      constructor
      · rintro ⟨b', hb'⟩
        have hb'M := (hmem_iff (some a, b')).mp hb'
        rw [embedSubgraphGhostEdge_apply] at hb'M; exact ⟨⟨b'.1, by omega⟩, hb'M⟩
      · rintro ⟨b', hb'⟩
        have hne : b' ≠ ⟨n - 1, by omega⟩ := (isSubgraphGhostKMatching_iff.mp hMsub).2 _ hb' hn
        have hlt : b'.1 < n - 1 := by
          have := b'.2; have : b'.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h); omega
        exact ⟨⟨b'.1, hlt⟩, (hmem_iff (some a, ⟨b'.1, hlt⟩)).mpr
          (by simpa [embedSubgraphGhostEdge_apply] using hb')⟩
  have hout_dir : ∀ {c₁ c₂ : Option (Fin m) × Fin n → ℝ} (b : Fin (n - 1)),
      (∀ e : Option (Fin m) × Fin n, e.2 = ⟨b.1, by omega⟩ → ¬ isInEdge S_A S_g e →
        ∃ e' : Option (Fin m) × Fin n, e'.2 = ⟨b.1, by omega⟩ ∧ ¬ isInEdge S_A S_g e' ∧
          c₂ e' ≤ c₁ e) →
      ∀ e : Option (Fin m) × Fin (n - 1), e.2 = b → ¬ IsConditionedEdge M₀.1 e →
        ∃ e' : Option (Fin m) × Fin (n - 1), e'.2 = b ∧ ¬ IsConditionedEdge M₀.1 e' ∧
          c₂ (embedSubgraphGhostEdge m n e') ≤ c₁ (embedSubgraphGhostEdge m n e) := by
    intro c₁ c₂ b ho e he2 hne
    obtain ⟨e', he'2, hne', hle⟩ := ho (embedSubgraphGhostEdge m n e)
      (by simp [embedSubgraphGhostEdge_apply, he2]) (mt (hcond_eq e).mpr hne)
    exact ⟨(e'.1, b), rfl, mt (hcond_eq _).mp (by simpa [embedSubgraphGhostEdge_apply, ← he'2]
      using hne'), by simpa [embedSubgraphGhostEdge_apply, ← he'2] using hle⟩
  have hiff0 := isMinGhostKMatching_iff_outsideMin M₀.2
    (cost₁ := fun e ↦ ω₁ (embedSubgraphGhostEdge m n e))
    (cost₂ := fun e ↦ ω₂ (embedSubgraphGhostEdge m n e))
    (fun e he ↦ hin _ ((hcond_eq e).mp he))
    (fun b ↦ ⟨hout_dir b (hout ⟨b.1, by omega⟩).1, hout_dir b (hout ⟨b.1, by omega⟩).2⟩)
  have htrans : ∀ ω : Option (Fin m) × Fin n → ℝ,
      (∀ M' ∈ allSubMatch k m n, matchingCost ω M ≤ matchingCost ω M') ↔
        (∀ X, IsGhostKMatching (k - 1) X →
          matchingCost (fun e ↦ ω (embedSubgraphGhostEdge m n e)) M₀.1 ≤
            matchingCost (fun e ↦ ω (embedSubgraphGhostEdge m n e)) X) := fun ω ↦
    ⟨fun hopt X hX ↦ by
      have hle := hopt (eqv ⟨X, hX⟩).1 (mem_allSubMatch.mpr (eqv ⟨X, hX⟩).2)
      rwa [← hM_eq, matchingCost_subgraphGhostKMatchingEquiv,
        matchingCost_subgraphGhostKMatchingEquiv] at hle,
     fun hopt M' hM'mem ↦ by
      let X := eqv.symm ⟨M', mem_allSubMatch.mp hM'mem⟩
      have hX_eq : (eqv X).1 = M' := congrArg Subtype.val (eqv.apply_symm_apply _)
      have hle := hopt X.1 X.2
      rwa [← matchingCost_subgraphGhostKMatchingEquiv hn ω M₀,
        ← matchingCost_subgraphGhostKMatchingEquiv hn ω X, hM_eq, hX_eq] at hle⟩
  rw [htrans ω₁, htrans ω₂]; exact hiff0

private def inMatchForCol {k m n : ℕ} (S_A : Finset (Fin m)) (S_g : Finset (Fin n)) (b₀ : Fin n) :
    Finset (Finset (Option (Fin m) × Fin n)) :=
  (ghostKMatchings m n (k - 1)).filter fun K ↦
    (∀ e ∈ K, isInEdge S_A S_g e) ∧ b₀ ∉ K.image Prod.snd

private lemma isGhostKMatching_insert_out {k m n : ℕ} (hk1 : 1 ≤ k)
    {S_A : Finset (Fin m)} {S_g : Finset (Fin n)} {b₀ : Fin n}
    {K : Finset (Option (Fin m) × Fin n)} (hK : K ∈ inMatchForCol (k := k) S_A S_g b₀)
    {r : Option (Fin m)} (hr : r ∈ freeRows S_A) :
    IsGhostKMatching k (insert (r, b₀) K) ∧ (r, b₀) ∉ K := by
  rcases Finset.mem_filter.mp hK with ⟨hKgh, hKin, hb₀not⟩
  have hnotmem : (r, b₀) ∉ K := fun hm ↦ hb₀not (Finset.mem_image.mpr ⟨(r, b₀), hm, rfl⟩)
  rcases (isGhostKMatching_def (k - 1) K).mp (mem_ghostKMatchings.mp hKgh) with ⟨hcK, h2K, haK⟩
  have hno_row : ∀ e ∈ K, ∀ a : Fin m, r = some a → e.1 = some a → False := by
    rintro ⟨_ | a', b'⟩ he a rfl ha
    · exact nomatch ha
    · cases ha; exact (mem_freeRows.mp hr) (hKin _ he)
  refine ⟨(isGhostKMatching_def k (insert (r, b₀) K)).mpr
    ⟨by rw [Finset.card_insert_of_notMem hnotmem, hcK]; omega,
     fun e₁ h₁ e₂ h₂ h2 ↦ ?_, fun e₁ h₁ e₂ h₂ a ha₁ ha₂ ↦ ?_⟩, hnotmem⟩
  · rcases Finset.mem_insert.mp h₁ with rfl | h₁ <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂
    · rfl
    · exact (hb₀not (Finset.mem_image.mpr ⟨e₂, h₂, h2.symm⟩)).elim
    · exact (hb₀not (Finset.mem_image.mpr ⟨e₁, h₁, h2⟩)).elim
    · exact h2K e₁ h₁ e₂ h₂ h2
  · rcases Finset.mem_insert.mp h₁ with rfl | h₁ <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂
    · rfl
    · exact (hno_row e₂ h₂ a ha₁ ha₂).elim
    · exact (hno_row e₁ h₁ a ha₂ ha₁).elim
    · exact haK e₁ h₁ e₂ h₂ a ha₁ ha₂

private noncomputable def colCost {k m n : ℕ} (S_A : Finset (Fin m)) (S_g : Finset (Fin n))
    (b₀ : Fin n) (ω : Option (Fin m) × Fin n → ℝ) : ℝ :=
  if hne : (inMatchForCol (k := k) S_A S_g b₀).Nonempty then
    (inMatchForCol (k := k) S_A S_g b₀).inf' hne (matchingCost ω) +
      (freeRows S_A).inf' (freeRows_nonempty S_A) (fun r ↦ ω (r, b₀))
  else 0

private lemma continuous_colCost {k m n : ℕ} (S_A : Finset (Fin m)) (S_g : Finset (Fin n))
    (b₀ : Fin n) : Continuous (colCost (k := k) S_A S_g b₀) := by
  change Continuous (fun ω ↦ colCost (k := k) S_A S_g b₀ ω); simp_rw [colCost]
  by_cases hne : (inMatchForCol (k := k) S_A S_g b₀).Nonempty
  · simp only [hne, ↓reduceDIte]
    refine (Continuous.finset_inf'_apply hne fun K _ ↦ ?_).add
      (Continuous.finset_inf'_apply (freeRows_nonempty S_A) fun r _ ↦ continuous_apply (r, b₀))
    simp_rw [matchingCost_def]; exact continuous_finsetSum K fun e _ ↦ continuous_apply e
  · simp only [hne, ↓reduceDIte]; exact continuous_const

private def WinCol {k m n : ℕ} (S_A : Finset (Fin m)) (S_g : Finset (Fin n)) (b₀ : Fin n)
    (ω : Option (Fin m) × Fin n → ℝ) : Prop :=
  CellWeak (k := k) S_A S_g ω ∧ (inMatchForCol (k := k) S_A S_g b₀).Nonempty ∧
    ∀ b₁ : Fin n, b₁ ∉ S_g → b₁ ≠ b₀ → (inMatchForCol (k := k) S_A S_g b₁).Nonempty →
      colCost (k := k) S_A S_g b₀ ω < colCost (k := k) S_A S_g b₁ ω

private lemma measurableSet_winCol {k m n : ℕ} (S_A : Finset (Fin m)) (S_g : Finset (Fin n))
    (b₀ : Fin n) :
    MeasurableSet {ω : Option (Fin m) × Fin n → ℝ | WinCol (k := k) S_A S_g b₀ ω} := by
  rw [show {ω : Option (Fin m) × Fin n → ℝ | WinCol (k := k) S_A S_g b₀ ω} =
      {ω | CellWeak (k := k) S_A S_g ω} ∩ ({ω | (inMatchForCol (k := k) S_A S_g b₀).Nonempty} ∩
          ⋂ b₁ : Fin n, ⋂ (_ : b₁ ∉ S_g), ⋂ (_ : b₁ ≠ b₀),
            ⋂ (_ : (inMatchForCol (k := k) S_A S_g b₁).Nonempty),
              {ω | colCost (k := k) S_A S_g b₀ ω < colCost (k := k) S_A S_g b₁ ω}) by
    ext ω; simp [WinCol]]
  exact (measurableSet_cellWeak S_A S_g).inter (MeasurableSet.inter (MeasurableSet.const _)
    (MeasurableSet.iInter fun b₁ ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_lt (continuous_colCost S_A S_g b₀).measurable
        (continuous_colCost S_A S_g b₁).measurable))

private lemma unique_outEdge_of_nesting {k m n : ℕ} {S_A : Finset (Fin m)} {S_g : Finset (Fin n)}
    {M N : Finset (Option (Fin m) × Fin n)} (hN : IsGhostKMatching k N)
    (hMA : matchedOrdinary M = S_A) (hMg : ghostMatchedB M = S_g)
    (hsubg : ghostEdgeSet M ⊆ ghostEdgeSet N)
    (hsum1 : (matchedOrdinary N \ matchedOrdinary M).card +
      (ghostEdgeSet N \ ghostEdgeSet M).card = 1) :
    ∃ e₀ ∈ N, ¬ isInEdge S_A S_g e₀ ∧ e₀.2 ∉ S_g ∧
      (∀ e ∈ N, e ≠ e₀ → isInEdge S_A S_g e) ∧
      N.erase e₀ ∈ inMatchForCol (k := k) S_A S_g e₀.2 := by
  let outN := N.filter fun e ↦ ¬ isInEdge S_A S_g e
  rcases (isGhostKMatching_def k N).mp hN with ⟨hcN, h2N, haN⟩
  have hcard1 : outN.card = 1 := by
    let outA := outN.filter fun e ↦ e.1.isSome; let outG := outN.filter fun e ↦ e.1.isNone
    have hdisj : Disjoint outA outG := by
      rw [Finset.disjoint_left]; rintro ⟨_ | a, b⟩ h1 h2 <;> simp [outA, outG] at h1 h2
    have hcardA : outA.card = (matchedOrdinary N \ matchedOrdinary M).card := by
      refine Finset.card_bij (fun e he ↦ Option.get e.1 (Finset.mem_filter.mp he).2) ?_ ?_ ?_
      · rintro ⟨_ | a, b⟩ he
        · simp [outA] at he
        · rcases Finset.mem_filter.mp (Finset.mem_filter.mp he).1 with ⟨heN, hnot⟩
          exact Finset.mem_sdiff.mpr ⟨mem_matchedOrdinary.mpr ⟨b, heN⟩, by rwa [hMA]⟩
      · rintro ⟨_ | a₁, b₁⟩ h1 ⟨_ | a₂, b₂⟩ h2 heq
        · simp [outA] at h1
        · simp [outA] at h1
        · simp [outA] at h2
        · change a₁ = a₂ at heq; subst heq
          exact haN _ (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
            _ (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1 a₁ rfl rfl
      · intro a ha; rcases Finset.mem_sdiff.mp ha with ⟨haN', haNotM⟩
        rcases mem_matchedOrdinary.mp haN' with ⟨b, hbN⟩
        exact ⟨(some a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hbN, by simp [isInEdge, ← hMA, haNotM]⟩, rfl⟩, rfl⟩
    have heqG : outG = ghostEdgeSet N \ ghostEdgeSet M := by
      ext ⟨_ | a, b⟩
      · dsimp only [outG, outN]
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_sdiff, mem_ghostEdgeSet,
          mem_ghostEdgeSet]; simp [isInEdge, ← hMg, mem_ghostMatchedB]
      · simp [outG, mem_ghostEdgeSet]
    rw [show outN = outA ∪ outG by ext ⟨_ | a, b⟩ <;> simp [outA, outG],
      Finset.card_union_of_disjoint hdisj, hcardA, heqG, hsum1]
  obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hcard1
  rcases Finset.mem_filter.mp (he₀_eq ▸ Finset.mem_singleton_self e₀ : e₀ ∈ outN) with
    ⟨he₀N, hnotIn⟩
  have hb₀_not : e₀.2 ∉ S_g := fun hbmem ↦ by
    have hghN : (none, e₀.2) ∈ N := (mem_ghostEdgeSet.mp (hsubg (mem_ghostEdgeSet.mpr
      ⟨mem_ghostMatchedB.mp (hMg.symm ▸ hbmem), rfl⟩))).1
    rw [h2N e₀ he₀N (none, e₀.2) hghN rfl] at hnotIn; exact hnotIn hbmem
  have hall_in : ∀ e ∈ N, e ≠ e₀ → isInEdge S_A S_g e := fun e heN hne ↦ by
    by_contra hnot; have : e ∈ outN := Finset.mem_filter.mpr ⟨heN, hnot⟩
    rw [he₀_eq, Finset.mem_singleton] at this; exact hne this
  refine ⟨e₀, he₀N, hnotIn, hb₀_not, hall_in, Finset.mem_filter.mpr
    ⟨mem_ghostKMatchings.mpr ((isGhostKMatching_def (k - 1) _).mpr
      ⟨by rw [Finset.card_erase_of_mem he₀N, hcN],
       fun e₁ h₁ e₂ h₂ h2 ↦ h2N _ (Finset.mem_erase.mp h₁).2 _ (Finset.mem_erase.mp h₂).2 h2,
       fun e₁ h₁ e₂ h₂ a ha₁ ha₂ ↦
         haN _ (Finset.mem_erase.mp h₁).2 _ (Finset.mem_erase.mp h₂).2 a ha₁ ha₂⟩),
     fun e he ↦ hall_in e (Finset.mem_erase.mp he).2 (Finset.mem_erase.mp he).1, fun hm ↦ by
       rcases Finset.mem_image.mp hm with ⟨e, he, he2⟩
       exact (Finset.mem_erase.mp he).1 (h2N e (Finset.mem_erase.mp he).2 e₀ he₀N he2)⟩⟩

private lemma minGhostMatchingCost_eq_of_cellWeak_agree {k m n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S_A : Finset (Fin m)} {S_g : Finset (Fin n)} {ω₁ ω₂ : Option (Fin m) × Fin n → ℝ}
    (hcell₁ : CellWeak (k := k) S_A S_g ω₁)
    (hin : ∀ e, isInEdge S_A S_g e → ω₁ e = ω₂ e) (hout : OutMinAgree S_A S_g ω₁ ω₂) :
    minGhostMatchingCost k m n ω₁ = minGhostMatchingCost k m n ω₂ := by
  have hn : 1 ≤ n := le_trans hk1 hkn
  have hcell₂ := (cellWeak_iff_of_agree_in_and_outMin hn hin hout).mp hcell₁
  have hdir : ∀ (c₁ c₂ : Option (Fin m) × Fin n → ℝ),
      CellWeak (k := k) S_A S_g c₁ → (∀ e, isInEdge S_A S_g e → c₁ e = c₂ e) →
      (∀ b : Fin n, ∀ e : Option (Fin m) × Fin n, e.2 = b → ¬ isInEdge S_A S_g e →
        ∃ e' : Option (Fin m) × Fin n, e'.2 = b ∧ ¬ isInEdge S_A S_g e' ∧ c₂ e' ≤ c₁ e) →
      minGhostMatchingCost k m n c₂ ≤ minGhostMatchingCost k m n c₁ := by
    intro c₁ c₂ ⟨M, hMm, hMopt⟩ hc ho
    rcases mem_subMatchInCell.mp hMm with ⟨hMsub, hMA, hMg⟩
    have hb_not : (⟨n - 1, by omega⟩ : Fin n) ∉ M.image Prod.snd := fun hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨e, he, he2⟩
      exact (isSubgraphGhostKMatching_iff.mp hMsub).2 e he hn he2
    obtain ⟨Y₀, hY₀, _⟩ := exists_isGhostKMatching_matchingCost_eq (m := m) hkn c₁
    obtain ⟨N, hN, hNopt, _, hsubg, hsum1⟩ := exists_minCost_isGhostKMatching_nesting hk1
      (⟨n - 1, by omega⟩ : Fin n) c₁ (isSubgraphGhostKMatching_iff.mp hMsub).1 hb_not
      (fun X hX hbX ↦ hMopt X (mem_allSubMatch.mpr (isSubgraphGhostKMatching_iff.mpr
        ⟨hX, fun e he _ he2 ↦ hbX (Finset.mem_image.mpr ⟨e, he, he2⟩)⟩))) ⟨Y₀, hY₀⟩
    obtain ⟨e₀, he₀N, hnotIn, hb₀not, hall_in, hKmem⟩ :=
      unique_outEdge_of_nesting hN hMA hMg hsubg hsum1
    obtain ⟨⟨r', b'⟩, he'2, hne', hle⟩ := ho e₀.2 e₀ rfl hnotIn; dsimp only at he'2; subst he'2
    obtain ⟨hN', hnot_er⟩ :=
      isGhostKMatching_insert_out hk1 hKmem ((isInEdge_iff_not_mem_freeRows hb₀not r').mp hne')
    have hcostN : matchingCost c₁ N = minGhostMatchingCost k m n c₁ :=
      le_antisymm (by
        obtain ⟨N₁, hN₁, hm₁⟩ := exists_isGhostKMatching_matchingCost_eq (m := m) hkn c₁
        exact hm₁ ▸ hNopt N₁ hN₁) (minGhostMatchingCost_le_of_isGhostKMatching hN)
    have hrest : ∑ e ∈ N.erase e₀, c₂ e = ∑ e ∈ N.erase e₀, c₁ e := Finset.sum_congr rfl fun e he ↦
      (hc e (hall_in e (Finset.mem_erase.mp he).2 (Finset.mem_erase.mp he).1)).symm
    calc minGhostMatchingCost k m n c₂
        ≤ matchingCost c₂ (insert (r', e₀.2) (N.erase e₀)) :=
          minGhostMatchingCost_le_of_isGhostKMatching hN'
      _ = c₂ (r', e₀.2) + ∑ e ∈ N.erase e₀, c₂ e := by
          rw [matchingCost_def, Finset.sum_insert hnot_er]
      _ ≤ c₁ e₀ + ∑ e ∈ N.erase e₀, c₁ e := by rw [hrest]; linarith
      _ = minGhostMatchingCost k m n c₁ := by
          rw [← hcostN, matchingCost_def, Finset.add_sum_erase _ _ he₀N]
  exact le_antisymm
    (hdir ω₂ ω₁ hcell₂ (fun e he ↦ (hin e he).symm) (fun b ↦ (hout b).2))
    (hdir ω₁ ω₂ hcell₁ hin (fun b ↦ (hout b).1))

private lemma integrable_indicator_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℂ} (hf : Measurable f) {C : ℝ} (hbd : ∀ x, ‖f x‖ ≤ C)
    {S : Set α} (hS : MeasurableSet S) : Integrable (Set.indicator S f) μ :=
  Integrable.of_bound (hf.indicator hS).aestronglyMeasurable (max C 0) (ae_of_all _ fun x ↦ by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact (hbd x).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact le_max_right _ _)

private lemma measurableSet_rowMin {m n : ℕ} (S_A : Finset (Fin m)) (b₀ : Fin n)
    (r₀ : Option (Fin m)) :
    MeasurableSet {ω : Option (Fin m) × Fin n → ℝ |
      ∀ r ∈ freeRows S_A, r ≠ r₀ → ω (r₀, b₀) < ω (r, b₀)} := by
  rw [show {ω : Option (Fin m) × Fin n → ℝ |
        ∀ r ∈ freeRows S_A, r ≠ r₀ → ω (r₀, b₀) < ω (r, b₀)} =
      ⋂ r ∈ freeRows S_A, ⋂ (_ : r ≠ r₀), {ω | ω (r₀, b₀) < ω (r, b₀)} by ext ω; simp]
  exact Finset.measurableSet_biInter _ fun r _ ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply (r₀, b₀)) (measurable_pi_apply (r, b₀))

private lemma singleCol_competition_integral {k m n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S_A : Finset (Fin m)} {S_g : Finset (Fin n)} {b₀ : Fin n} (hb₀ : b₀ ∉ S_g)
    (r₀ : Option (Fin m)) (hr₀ : r₀ ∈ freeRows S_A)
    {h : ℝ} (hh : 0 < h) {φ : ℝ → ℂ} (hφ_meas : Measurable φ) {C : ℝ}
    (hφ_bd : ∀ x, ‖φ x‖ ≤ C) :
    (∫ ω, Set.indicator
        ({ω | WinCol (k := k) S_A S_g b₀ ω} ∩
          {ω | ∀ r ∈ freeRows S_A, r ≠ r₀ → ω (r₀, b₀) < ω (r, b₀)})
        (fun ω ↦ φ (ghostCostRV k m n ω)) ω ∂(ghostCostMeasure m n h)) =
      ((ghostEdgeRate m n h (r₀, b₀) / (((m - S_A.card : ℕ) : ℝ) + h) : ℝ) : ℂ) *
        ∫ ω, Set.indicator {ω | WinCol (k := k) S_A S_g b₀ ω}
          (fun ω ↦ φ (ghostCostRV k m n ω)) ω ∂(ghostCostMeasure m n h) := by
  classical
  have hn : 1 ≤ n := le_trans hk1 hkn
  have hprob : ∀ e, IsProbabilityMeasure (expMeasure (ghostEdgeRate m n h e)) := fun e ↦
    isProbabilityMeasure_expMeasure (ghostEdgeRate_pos hh e)
  have := isProbabilityMeasure_ghostCostMeasure (m := m) (n := n) hh
  let p : Option (Fin m) × Fin n → Prop := fun e ↦ e.2 = b₀ ∧ e.1 ∈ freeRows S_A
  let eCol : {r : Option (Fin m) // r ∈ freeRows S_A} ≃ {e : Option (Fin m) × Fin n // p e} :=
    { toFun := fun r ↦ ⟨(r.1, b₀), ⟨rfl, r.2⟩⟩, invFun := fun e ↦ ⟨e.1.1, e.2.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨hb, _⟩⟩ ↦ Subtype.ext (Prod.ext rfl hb.symm) }
  let Φ₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Option (Fin m) × Fin n ↦ ℝ) p
  let Φ := Φ₁.trans ((MeasurableEquiv.piCongrLeft (fun _ : {e // p e} ↦ ℝ) eCol).symm.prodCongr
    (MeasurableEquiv.refl ({e : Option (Fin m) × Fin n // ¬ p e} → ℝ)))
  let μ_col : Measure ({r : Option (Fin m) // r ∈ freeRows S_A} → ℝ) :=
    Measure.pi fun r ↦ expMeasure (ghostEdgeRate m n h (r.1, b₀))
  let μ_rest : Measure ({e : Option (Fin m) × Fin n // ¬ p e} → ℝ) :=
    Measure.pi fun e ↦ expMeasure (ghostEdgeRate m n h e.1)
  have hmp_symm : MeasurePreserving Φ.symm (μ_col.prod μ_rest) (ghostCostMeasure m n h) :=
    (((measurePreserving_piCongrLeft (fun e : {e // p e} ↦
      expMeasure (ghostEdgeRate m n h e.1)) eCol).symm.prod (MeasurePreserving.id μ_rest)).comp
      (by rw [ghostCostMeasure_def]
          exact measurePreserving_piEquivPiSubtypeProd
            (fun e ↦ expMeasure (ghostEdgeRate m n h e)) p)).symm
  have hΦ_col : ∀ x y (r : {r : Option (Fin m) // r ∈ freeRows S_A}),
      Φ.symm (x, y) (r.1, b₀) = x r := fun x y r ↦ by
    have hp : p (r.1, b₀) := ⟨rfl, r.2⟩
    have h1 : Φ.symm (x, y) (r.1, b₀) =
        ((MeasurableEquiv.piCongrLeft (fun _ : {e // p e} ↦ ℝ) eCol) x) ⟨(r.1, b₀), hp⟩ := by
      simp [Φ, Φ₁, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hp]; rfl
    rw [h1]; rfl
  have hΦ_rest : ∀ x y (e : Option (Fin m) × Fin n) (hnp : ¬ p e),
      Φ.symm (x, y) e = y ⟨e, hnp⟩ := fun x y e hnp ↦ by
    simp [Φ, Φ₁, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hnp]; rfl
  let patch : ({e : Option (Fin m) × Fin n // ¬ p e} → ℝ) → ℝ →
      (Option (Fin m) × Fin n → ℝ) := fun y t ↦ Φ.symm (fun _ ↦ t, y)
  have hagree : ∀ (x : {r : Option (Fin m) // r ∈ freeRows S_A} → ℝ)
      (y : {e : Option (Fin m) × Fin n // ¬ p e} → ℝ),
      let t := Finset.univ.inf' ⟨⟨none, none_mem_freeRows S_A⟩, Finset.mem_univ _⟩ x
      (WinCol (k := k) S_A S_g b₀ (Φ.symm (x, y)) ↔ WinCol (k := k) S_A S_g b₀ (patch y t)) ∧
      (WinCol (k := k) S_A S_g b₀ (Φ.symm (x, y)) →
        ghostCostRV k m n (Φ.symm (x, y)) = ghostCostRV k m n (patch y t)) := by
    intro x y
    let t := Finset.univ.inf' ⟨⟨none, none_mem_freeRows S_A⟩, Finset.mem_univ _⟩ x
    let ω₁ := Φ.symm (x, y); let ω₂ := patch y t
    have hin : ∀ e, isInEdge S_A S_g e → ω₁ e = ω₂ e := fun e he ↦ by
      have hnp : ¬ p e := fun ⟨he2, hr⟩ ↦
        (isInEdge_iff_not_mem_freeRows hb₀ e.1).mpr hr (he2 ▸ he)
      exact (hΦ_rest x y e hnp).trans (hΦ_rest (fun _ ↦ t) y e hnp).symm
    obtain ⟨r_m, _, hr_m⟩ :=
      Finset.exists_mem_eq_inf' ⟨⟨none, none_mem_freeRows S_A⟩, Finset.mem_univ _⟩ x
    have hout : OutMinAgree S_A S_g ω₁ ω₂ := fun b ↦ by
      by_cases hbb : b = b₀
      · subst b
        refine ⟨fun ⟨r, b'⟩ he2 hnot ↦ ?_, fun ⟨r, b'⟩ he2 hnot ↦ ?_⟩
        · dsimp only at he2; subst b'
          have hr := (isInEdge_iff_not_mem_freeRows hb₀ r).mp hnot
          refine ⟨(r, b₀), rfl, hnot, ?_⟩
          rw [show ω₁ (r, b₀) = x ⟨r, hr⟩ from hΦ_col x y ⟨r, hr⟩,
            show ω₂ (r, b₀) = t from hΦ_col (fun _ ↦ t) y ⟨r, hr⟩]
          exact Finset.inf'_le x (Finset.mem_univ ⟨r, hr⟩)
        · dsimp only at he2; subst b'
          have hr := (isInEdge_iff_not_mem_freeRows hb₀ r).mp hnot
          refine ⟨(r_m.1, b₀), rfl, (isInEdge_iff_not_mem_freeRows hb₀ r_m.1).mpr r_m.2, ?_⟩
          rw [show ω₁ (r_m.1, b₀) = t from (hΦ_col x y r_m).trans hr_m.symm,
            show ω₂ (r, b₀) = t from hΦ_col (fun _ ↦ t) y ⟨r, hr⟩]
      · have heq : ∀ e : Option (Fin m) × Fin n, e.2 = b → ω₁ e = ω₂ e := fun e he2 ↦ by
          have hnp : ¬ p e := fun hp ↦ hbb (he2.symm.trans hp.1)
          exact (hΦ_rest x y e hnp).trans (hΦ_rest (fun _ ↦ t) y e hnp).symm
        exact ⟨fun e he2 hnot ↦ ⟨e, he2, hnot, (heq e he2).symm.le⟩,
          fun e he2 hnot ↦ ⟨e, he2, hnot, (heq e he2).le⟩⟩
    have hcol_eq : ∀ b : Fin n, b ∉ S_g →
        colCost (k := k) S_A S_g b ω₁ = colCost (k := k) S_A S_g b ω₂ := fun b _ ↦ by
      simp only [colCost]; split_ifs with hne
      · congr 1
        · exact Finset.inf'_congr _ rfl fun K hK ↦ by
            rw [matchingCost_def, matchingCost_def]
            exact Finset.sum_congr rfl fun e he ↦ hin e ((Finset.mem_filter.mp hK).2.1 e he)
        · by_cases hbb : b = b₀
          · subst b
            rw [le_antisymm ((Finset.inf'_le _ r_m.2).trans_eq ((hΦ_col x y r_m).trans hr_m.symm))
                  (Finset.le_inf' _ _ fun r hr ↦ by
                    rw [show ω₁ (r, b₀) = x ⟨r, hr⟩ from hΦ_col x y ⟨r, hr⟩]
                    exact Finset.inf'_le x (Finset.mem_univ ⟨r, hr⟩)),
                le_antisymm ((Finset.inf'_le _ (none_mem_freeRows S_A)).trans_eq
                  (hΦ_col (fun _ ↦ t) y ⟨none, none_mem_freeRows S_A⟩))
                  (Finset.le_inf' _ _ fun r hr ↦ (hΦ_col (fun _ ↦ t) y ⟨r, hr⟩).symm.le)]
          · exact Finset.inf'_congr _ rfl fun r _ ↦ by
              have hnp : ¬ p (r, b) := fun hp ↦ hbb hp.1
              exact (hΦ_rest x y (r, b) hnp).trans (hΦ_rest (fun _ ↦ t) y (r, b) hnp).symm
      · rfl
    refine ⟨?_, fun hw ↦ by
      rw [ghostCostRV_def, ghostCostRV_def]
      exact minGhostMatchingCost_eq_of_cellWeak_agree hk1 hkn hw.1 hin hout⟩
    change WinCol (k := k) S_A S_g b₀ ω₁ ↔ WinCol (k := k) S_A S_g b₀ ω₂; simp only [WinCol]
    refine and_congr (cellWeak_iff_of_agree_in_and_outMin hn hin hout) (and_congr_right fun _ ↦
      forall_congr' fun b₁ ↦ forall_congr' fun hb₁ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_)
    rw [hcol_eq b₀ hb₀, hcol_eq b₁ hb₁]
  let W_set : Set (Option (Fin m) × Fin n → ℝ) := {ω | WinCol (k := k) S_A S_g b₀ ω}
  let L_set : Set (Option (Fin m) × Fin n → ℝ) :=
    {ω | ∀ r ∈ freeRows S_A, r ≠ r₀ → ω (r₀, b₀) < ω (r, b₀)}
  have hWm := measurableSet_winCol (k := k) S_A S_g b₀
  have hmeas_phi := hφ_meas.comp (measurable_ghostCostRV k m n)
  have hint_W_prod : Integrable (fun q ↦ Set.indicator W_set
      (fun ω ↦ φ (ghostCostRV k m n ω)) (Φ.symm q)) (μ_col.prod μ_rest) :=
    (hmp_symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr
      (integrable_indicator_of_bounded hmeas_phi (fun _ ↦ hφ_bd _) hWm)
  have hint_WL_prod : Integrable (fun q ↦ Set.indicator (W_set ∩ L_set)
      (fun ω ↦ φ (ghostCostRV k m n ω)) (Φ.symm q)) (μ_col.prod μ_rest) :=
    (hmp_symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr
      (integrable_indicator_of_bounded hmeas_phi (fun _ ↦ hφ_bd _)
        (hWm.inter (measurableSet_rowMin (n := n) S_A b₀ r₀)))
  rw [← hmp_symm.integral_comp' (f := Φ.symm)
        (g := Set.indicator (W_set ∩ L_set) (fun ω ↦ φ (ghostCostRV k m n ω))),
    ← hmp_symm.integral_comp' (f := Φ.symm)
        (g := Set.indicator W_set (fun ω ↦ φ (ghostCostRV k m n ω))),
    integral_prod_symm _ hint_WL_prod, integral_prod_symm _ hint_W_prod, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  let fy : ℝ → ℂ := fun t ↦ Set.indicator W_set (fun ω ↦ φ (ghostCostRV k m n ω)) (patch y t)
  have hfy_meas : Measurable fy := (hmeas_phi.indicator hWm).comp
    (Φ.symm.measurable.comp ((measurable_pi_iff.mpr fun _ ↦ measurable_id).prodMk measurable_const))
  have hr_pos : ∀ r : {r : Option (Fin m) // r ∈ freeRows S_A},
      0 < ghostEdgeRate m n h (r.1, b₀) := fun r ↦ ghostEdgeRate_pos hh (r.1, b₀)
  let R : ℝ := ∑ r : {r : Option (Fin m) // r ∈ freeRows S_A}, ghostEdgeRate m n h (r.1, b₀)
  have := isProbabilityMeasure_expMeasure
    (Finset.sum_pos (fun r _ ↦ hr_pos r) ⟨⟨r₀, hr₀⟩, Finset.mem_univ _⟩ : 0 < R)
  have hfy_int : Integrable fy (expMeasure R) :=
    Integrable.of_bound hfy_meas.aestronglyMeasurable (max C 0) (ae_of_all _ fun t ↦ by
      by_cases hm : patch y t ∈ W_set
      · dsimp only [fy]; rw [Set.indicator_of_mem hm]; exact (hφ_bd _).trans (le_max_left _ _)
      · dsimp only [fy]; rw [Set.indicator_of_notMem hm, norm_zero]; exact le_max_right _ _)
  have hnonempty : Nonempty {r : Option (Fin m) // r ∈ freeRows S_A} := ⟨⟨r₀, hr₀⟩⟩
  have hcomp := expMinCompetition_integral_eq_mul_integral hr_pos ⟨r₀, hr₀⟩ hfy_meas hfy_int
  rw [sum_freeRows_rate S_A b₀ h] at hcomp
  have hW_pt : ∀ x, Set.indicator W_set (fun ω ↦ φ (ghostCostRV k m n ω)) (Φ.symm (x, y)) =
      fy (Finset.univ.inf' Finset.univ_nonempty x) := fun x ↦ by
    obtain ⟨hW_iff, hcost_eq⟩ := hagree x y
    by_cases hW : Φ.symm (x, y) ∈ W_set
    · rw [Set.indicator_of_mem hW]; dsimp only [fy]
      rw [Set.indicator_of_mem (show patch y _ ∈ W_set from hW_iff.mp hW), hcost_eq hW]
    · rw [Set.indicator_of_notMem hW]; dsimp only [fy]
      rw [Set.indicator_of_notMem (show patch y _ ∉ W_set from mt hW_iff.mpr hW)]
  have hLHS_eq : (∫ x, Set.indicator (W_set ∩ L_set) (fun ω ↦ φ (ghostCostRV k m n ω))
        (Φ.symm (x, y)) ∂μ_col) =
      ∫ x, Set.indicator {x : {r : Option (Fin m) // r ∈ freeRows S_A} → ℝ |
          ∀ j, j ≠ ⟨r₀, hr₀⟩ → x ⟨r₀, hr₀⟩ < x j}
        (fun x ↦ fy (Finset.univ.inf' Finset.univ_nonempty x)) x ∂μ_col := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    have hL_iff : Φ.symm (x, y) ∈ L_set ↔
        ∀ j : {r : Option (Fin m) // r ∈ freeRows S_A}, j ≠ ⟨r₀, hr₀⟩ → x ⟨r₀, hr₀⟩ < x j :=
      ⟨fun hL ⟨r, hr⟩ hne ↦ by
        simpa [hΦ_col x y ⟨r₀, hr₀⟩, hΦ_col x y ⟨r, hr⟩] using
          hL r hr (fun e ↦ hne (Subtype.ext e)),
       fun hx r hr hne ↦ by
        simpa [hΦ_col x y ⟨r₀, hr₀⟩, hΦ_col x y ⟨r, hr⟩] using
          hx ⟨r, hr⟩ (fun e ↦ hne (congrArg Subtype.val e))⟩
    rw [Set.inter_comm, ← Set.indicator_indicator]
    by_cases hL : Φ.symm (x, y) ∈ L_set
    · rw [Set.indicator_of_mem hL, hW_pt x, Set.indicator_of_mem (show x ∈ _ from hL_iff.mp hL)]
    · rw [Set.indicator_of_notMem hL, Set.indicator_of_notMem (show x ∉ _ from mt hL_iff.mpr hL)]
  rw [hLHS_eq, integral_congr_ae (ae_of_all _ hW_pt)]; exact hcomp

private def IsStrictPair (k m n : ℕ) (ω : Option (Fin m) × Fin n → ℝ)
    (M N : Finset (Option (Fin m) × Fin n)) : Prop :=
  IsSubgraphGhostKMatching (k - 1) m n M ∧
  (∀ M', IsSubgraphGhostKMatching (k - 1) m n M' → M' ≠ M → matchingCost ω M < matchingCost ω M') ∧
  IsGhostKMatching k N ∧
  (∀ N', IsGhostKMatching k N' → N' ≠ N → matchingCost ω N < matchingCost ω N')

private lemma winCol_characterization {k m n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {ω : Option (Fin m) × Fin n → ℝ} {M N : Finset (Option (Fin m) × Fin n)}
    (hp : IsStrictPair k m n ω M N) :
    let S_A := matchedOrdinary M; let S_g := ghostMatchedB M
    (∀ S_A' S_g', CellWeak (k := k) S_A' S_g' ω → S_A' = S_A ∧ S_g' = S_g) ∧
    (∃ (r₀ : Option (Fin m)) (b₀ : Fin n),
      r₀ ∈ freeRows S_A ∧ b₀ ∉ S_g ∧ (r₀, b₀) ∈ N ∧
      (∀ b : Fin n, b ∉ S_g → (WinCol (k := k) S_A S_g b ω ↔ b = b₀)) ∧
      (∀ r ∈ freeRows S_A, r ≠ r₀ → ω (r₀, b₀) < ω (r, b₀)) ∧
      (∀ r ∈ freeRows S_A, (∀ r' ∈ freeRows S_A, r' ≠ r → ω (r, b₀) < ω (r', b₀)) ↔ r = r₀) ∧
      (r₀ = none → (ghostEdgeSet N).card = (ghostEdgeSet M).card + 1 ∧ matchedOrdinary N = S_A) ∧
      (∀ a : Fin m, r₀ = some a → a ∉ S_A ∧ (ghostEdgeSet N).card = (ghostEdgeSet M).card ∧
        matchedOrdinary N = insert a S_A)) := by
  rcases hp with ⟨hM, hM_strict, hN, hN_strict⟩
  have hn : 1 ≤ n := le_trans hk1 hkn
  let S_A := matchedOrdinary M; let S_g := ghostMatchedB M
  have hcell_uniq : ∀ S_A' S_g', CellWeak (k := k) S_A' S_g' ω → S_A' = S_A ∧ S_g' = S_g := by
    intro S_A' S_g' ⟨M', hM'mem, hM'opt⟩
    rcases mem_subMatchInCell.mp hM'mem with ⟨hM'sub, rfl, rfl⟩
    have hM'eq : M' = M := by
      by_contra hne; linarith [hM'opt M (mem_allSubMatch.mpr hM), hM_strict M' hM'sub hne]
    rw [hM'eq]; exact ⟨rfl, rfl⟩
  have hb_not : (⟨n - 1, by omega⟩ : Fin n) ∉ M.image Prod.snd := fun hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨e, he, he2⟩
    exact (isSubgraphGhostKMatching_iff.mp hM).2 e he hn he2
  obtain ⟨hsubA, hsubg, hdich⟩ := ghostNesting_of_unique_min hk1 (⟨n - 1, by omega⟩ : Fin n) ω
    (isSubgraphGhostKMatching_iff.mp hM).1 hb_not
    (fun X hX hbX ↦ by
      by_cases hXM : X = M
      · rw [hXM]
      · exact (hM_strict X (isSubgraphGhostKMatching_iff.mpr
          ⟨hX, fun e he _ he2 ↦ hbX (Finset.mem_image.mpr ⟨e, he, he2⟩)⟩) hXM).le)
    hN hN_strict
  have hsum1 : (matchedOrdinary N \ matchedOrdinary M).card +
      (ghostEdgeSet N \ ghostEdgeSet M).card = 1 := by
    rcases hdich with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  obtain ⟨⟨r₀, b₀⟩, he₀N, hnotIn, hb₀not, hall_in, hKmem⟩ :=
    unique_outEdge_of_nesting hN rfl rfl hsubg hsum1
  have hr₀_free : r₀ ∈ freeRows S_A := (isInEdge_iff_not_mem_freeRows hb₀not r₀).mp hnotIn
  have hr₀_strict : ∀ r ∈ freeRows S_A, r ≠ r₀ → ω (r₀, b₀) < ω (r, b₀) := fun r hr hne ↦ by
    obtain ⟨hN', hnot_er⟩ := isGhostKMatching_insert_out hk1 hKmem hr
    have hlt := hN_strict _ hN' (fun heq ↦ (isInEdge_iff_not_mem_freeRows hb₀not r).mpr hr
      (hall_in (r, b₀) (heq ▸ Finset.mem_insert_self _ _) (fun h ↦ hne (congrArg Prod.fst h))))
    rw [matchingCost_def, matchingCost_def, Finset.sum_insert hnot_er,
      ← Finset.add_sum_erase _ _ he₀N] at hlt; linarith
  have hr₀_min_val : (freeRows S_A).inf' (freeRows_nonempty S_A) (fun r ↦ ω (r, b₀)) =
      ω (r₀, b₀) :=
    le_antisymm (Finset.inf'_le _ hr₀_free) (Finset.le_inf' _ _ fun r hr ↦ by
      by_cases hrr : r = r₀
      · rw [hrr]
      · exact (hr₀_strict r hr hrr).le)
  have hcol_b₀_eq : colCost (k := k) S_A S_g b₀ ω = matchingCost ω N := by
    have hne : (inMatchForCol (k := k) S_A S_g b₀).Nonempty := ⟨N.erase (r₀, b₀), hKmem⟩
    rw [colCost, dite_eq_left_of_eq_true (eq_true hne), hr₀_min_val]
    refine le_antisymm ?_ (by
      rw [← sub_le_iff_le_add]; refine Finset.le_inf' _ _ fun K hK ↦ ?_
      obtain ⟨hNK, hnotK⟩ := isGhostKMatching_insert_out hk1 hK hr₀_free
      have hle : matchingCost ω N ≤ matchingCost ω (insert (r₀, b₀) K) := by
        by_cases hEq : insert (r₀, b₀) K = N
        · rw [hEq]
        · exact (hN_strict _ hNK hEq).le
      rw [matchingCost_def, matchingCost_def, Finset.sum_insert hnotK,
        ← matchingCost_def, ← matchingCost_def] at hle; linarith)
    have hle := Finset.inf'_le (matchingCost ω) hKmem
    rw [matchingCost_def, ← Finset.add_sum_erase _ _ he₀N, ← matchingCost_def]; linarith
  have hwin_b₀ : WinCol (k := k) S_A S_g b₀ ω := by
    refine ⟨⟨M, mem_subMatchInCell.mpr ⟨hM, rfl, rfl⟩, fun M' hM' ↦ by
      by_cases hEq : M' = M
      · rw [hEq]
      · exact (hM_strict M' (mem_allSubMatch.mp hM') hEq).le⟩,
      ⟨N.erase (r₀, b₀), hKmem⟩, fun b₁ hb₁ hne₁ hneK₁ ↦ ?_⟩
    rw [hcol_b₀_eq, colCost, dite_eq_left_of_eq_true (eq_true hneK₁)]
    obtain ⟨K₁, hK₁, hK₁_min⟩ := Finset.exists_mem_eq_inf' hneK₁ (matchingCost ω)
    obtain ⟨r₁, hr₁, hr₁_min⟩ :=
      Finset.exists_mem_eq_inf' (freeRows_nonempty S_A) (fun r ↦ ω (r, b₁))
    rw [hK₁_min, hr₁_min]
    obtain ⟨hN₁, hnot₁⟩ := isGhostKMatching_insert_out hk1 hK₁ hr₁
    have hlt := hN_strict _ hN₁ (fun heq ↦ (isInEdge_iff_not_mem_freeRows hb₁ r₁).mpr hr₁
      (hall_in (r₁, b₁) (heq ▸ Finset.mem_insert_self _ _) (fun h ↦ hne₁ (congrArg Prod.snd h))))
    rw [matchingCost_def, matchingCost_def, Finset.sum_insert hnot₁,
      ← matchingCost_def, ← matchingCost_def] at hlt; linarith
  refine ⟨hcell_uniq, r₀, b₀, hr₀_free, hb₀not, he₀N, fun b hb ↦ ⟨fun hwb ↦ by
      by_contra hne
      linarith [hwb.2.2 b₀ hb₀not (Ne.symm hne) hwin_b₀.2.1,
        hwin_b₀.2.2 b hb hne hwb.2.1], by rintro rfl; exact hwin_b₀⟩,
    hr₀_strict, fun r hr ↦ ⟨fun hst ↦ by
      by_contra hne; linarith [hst r₀ hr₀_free (Ne.symm hne), hr₀_strict r hr hne],
      by rintro rfl; exact hr₀_strict⟩, ?_, ?_⟩
  · rintro rfl
    have hgh_eq : ghostEdgeSet N = insert (none, b₀) (ghostEdgeSet M) := by
      ext ⟨r, b⟩; simp only [mem_ghostEdgeSet, Finset.mem_insert]
      constructor
      · rintro ⟨heN, rfl⟩
        by_cases hbb : b = b₀
        · exact Or.inl (Prod.ext rfl hbb)
        · exact Or.inr ⟨mem_ghostMatchedB.mp
            (hall_in (none, b) heN (fun h ↦ hbb (congrArg Prod.snd h))), rfl⟩
      · rintro (heq | ⟨heM, hr⟩)
        · cases heq; exact ⟨he₀N, rfl⟩
        · exact mem_ghostEdgeSet.mp (hsubg (mem_ghostEdgeSet.mpr ⟨heM, hr⟩))
    have hA_eq : matchedOrdinary N = S_A := Finset.Subset.antisymm (fun a ha ↦ by
      rcases mem_matchedOrdinary.mp ha with ⟨b, hbN⟩
      exact hall_in (some a, b) hbN (fun h ↦ nomatch congrArg Prod.fst h)) hsubA
    exact ⟨by rw [hgh_eq, Finset.card_insert_of_notMem (fun hm ↦
      hb₀not (mem_ghostMatchedB.mpr (mem_ghostEdgeSet.mp hm).1))], hA_eq⟩
  · rintro a rfl
    have hgh_eq : ghostEdgeSet N = ghostEdgeSet M := by
      ext ⟨r, b⟩; simp only [mem_ghostEdgeSet]
      exact ⟨fun ⟨heN, hr⟩ ↦ by
        subst hr; exact ⟨mem_ghostMatchedB.mp
          (hall_in (none, b) heN (fun h ↦ nomatch congrArg Prod.fst h)), rfl⟩,
        fun ⟨heM, hr⟩ ↦ mem_ghostEdgeSet.mp (hsubg (mem_ghostEdgeSet.mpr ⟨heM, hr⟩))⟩
    have hA_eq : matchedOrdinary N = insert a S_A := by
      ext a'; simp only [Finset.mem_insert]
      constructor
      · intro ha'; rcases mem_matchedOrdinary.mp ha' with ⟨b, hbN⟩
        by_cases haa : a' = a
        · exact Or.inl haa
        · exact Or.inr (hall_in (some a', b) hbN
            (fun h ↦ haa (Option.some.inj (congrArg Prod.fst h))))
      · rintro (rfl | ha')
        · exact mem_matchedOrdinary.mpr ⟨b₀, he₀N⟩
        · exact hsubA ha'
    exact ⟨mem_freeRows.mp hr₀_free, congrArg Finset.card hgh_eq, hA_eq⟩

/-- Event that the induced subgraph `(A + g, B - b_n)` has a unique minimum-cost ghost
`k`-matching with `d` ghost edges that leaves ordinary vertex `a : Fin m` unmatched. -/
def HasUniqueMinSubgraphGhostUnmatched (k m n d : ℕ) (a : Fin m)
    (ω : Option (Fin m) × Fin n → ℝ) : Prop :=
  ∃ M : Finset (Option (Fin m) × Fin n),
    IsSubgraphGhostKMatching k m n M ∧ (ghostEdgeSet M).card = d ∧ a ∉ matchedOrdinary M ∧
      ∀ M' : Finset (Option (Fin m) × Fin n),
        IsSubgraphGhostKMatching k m n M' → M' ≠ M → matchingCost ω M < matchingCost ω M'

/-- Event that `(A + g, B)` has a unique minimum-cost ghost `k`-matching matching `a : Fin m`. -/
def HasUniqueMinGhostMatched (k m n : ℕ) (a : Fin m)
    (ω : Option (Fin m) × Fin n → ℝ) : Prop :=
  ∃ N : Finset (Option (Fin m) × Fin n),
    IsGhostKMatching k N ∧ a ∈ matchedOrdinary N ∧
      ∀ N' : Finset (Option (Fin m) × Fin n),
        IsGhostKMatching k N' → N' ≠ N → matchingCost ω N < matchingCost ω N'

private lemma measurableSet_strictMin_aux {E : Type} (ℱ₀ ℱ : Finset (Finset E)) :
    MeasurableSet {ω : E → ℝ | ∃ M ∈ ℱ₀, ∀ M' ∈ ℱ, M' ≠ M →
      matchingCost ω M < matchingCost ω M'} := by
  classical
  rw [show {ω : E → ℝ | ∃ M ∈ ℱ₀, ∀ M' ∈ ℱ, M' ≠ M → matchingCost ω M < matchingCost ω M'} =
      ⋃ M ∈ ℱ₀, ⋂ M' ∈ ℱ.erase M, {ω : E → ℝ | matchingCost ω M < matchingCost ω M'} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_erase,
      exists_prop]
    exact ⟨fun ⟨M, hM, hs⟩ ↦ ⟨M, hM, fun M' ⟨hne, hM'⟩ ↦ hs M' hM' hne⟩,
      fun ⟨M, hM, hs⟩ ↦ ⟨M, hM, fun M' hM' hne ↦ hs M' ⟨hne, hM'⟩⟩⟩]
  refine Finset.measurableSet_biUnion _ fun M _ ↦ Finset.measurableSet_biInter _ fun M' _ ↦ ?_
  simp_rw [matchingCost_def]
  exact measurableSet_lt (Finset.measurable_sum M fun e _ ↦ measurable_pi_apply e)
    (Finset.measurable_sum M' fun e _ ↦ measurable_pi_apply e)

/-- Measurability of `{ω | HasUniqueMinSubgraphGhostUnmatched k m n d a ω}`. -/
theorem measurableSet_hasUniqueMinSubgraphGhostUnmatched (k m n d : ℕ) (a : Fin m) :
    MeasurableSet {ω | HasUniqueMinSubgraphGhostUnmatched k m n d a ω} := by
  let allS := (ghostKMatchings m n k).filter fun M ↦ ∀ e ∈ M, ∀ _ : 1 ≤ n, e.2 ≠ ⟨n - 1, by omega⟩
  rw [show {ω | HasUniqueMinSubgraphGhostUnmatched k m n d a ω} =
      {ω : Option (Fin m) × Fin n → ℝ |
        ∃ M ∈ allS.filter fun M ↦ (ghostEdgeSet M).card = d ∧ a ∉ matchedOrdinary M,
          ∀ M' ∈ allS, M' ≠ M → matchingCost ω M < matchingCost ω M'} by
    ext ω; simp only [Set.mem_ofPred_eq, HasUniqueMinSubgraphGhostUnmatched, allS,
      Finset.mem_filter, mem_ghostKMatchings, isSubgraphGhostKMatching_iff, and_assoc]]
  exact measurableSet_strictMin_aux _ _

/-- Measurability of `{ω | HasUniqueMinGhostMatched k m n a ω}`. -/
theorem measurableSet_hasUniqueMinGhostMatched (k m n : ℕ) (a : Fin m) :
    MeasurableSet {ω | HasUniqueMinGhostMatched k m n a ω} := by
  rw [show {ω | HasUniqueMinGhostMatched k m n a ω} =
      {ω : Option (Fin m) × Fin n → ℝ |
        ∃ N ∈ (ghostKMatchings m n k).filter fun N ↦ a ∈ matchedOrdinary N,
          ∀ N' ∈ ghostKMatchings m n k, N' ≠ N → matchingCost ω N < matchingCost ω N'} by
    ext ω; simp only [Set.mem_ofPred_eq, HasUniqueMinGhostMatched, Finset.mem_filter,
      mem_ghostKMatchings, and_assoc]]
  exact measurableSet_strictMin_aux _ _

end ForwardConditioning

/-! ### Section 2: Forward Independence Lemma -/

section ForwardLemma

private lemma strictMin_unique {E : Type*} {P : Finset E → Prop} {ω : E → ℝ}
    {M₁ M₂ : Finset E} (h₁ : P M₁) (h₂ : P M₂)
    (hs₁ : ∀ M', P M' → M' ≠ M₁ → matchingCost ω M₁ < matchingCost ω M')
    (hs₂ : ∀ M', P M' → M' ≠ M₂ → matchingCost ω M₂ < matchingCost ω M') : M₁ = M₂ := by
  by_contra hne; linarith [hs₁ M₂ h₂ (Ne.symm hne), hs₂ M₁ h₁ hne]

private lemma ae_unique_strict_pair {k m n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {h : ℝ} (hh : 0 < h) :
    ∀ᵐ ω ∂(ghostCostMeasure m n h),
      ∃ M N : Finset (Option (Fin m) × Fin n), IsStrictPair k m n ω M N := by
  have hn : 1 ≤ n := le_trans hk1 hkn
  refine ((ae_unique_minSubgraphGhostKMatching (m := m) hn (by omega : k - 1 ≤ n - 1) hh).and
    (ae_unique_minGhostKMatching (m := m) hkn hh)).mono
    fun ω ⟨⟨M, ⟨hM, hMmin⟩, hMuniq⟩, ⟨N, ⟨hN, hNmin⟩, hNuniq⟩⟩ ↦
      ⟨M, N, hM, fun M' hM' hne ↦ lt_of_le_of_ne
        (hMmin.trans_le (minSubgraphGhostCost_le_of_isSubgraphGhostKMatching hn hM'))
        (fun heq ↦ hne (hMuniq M' ⟨hM', heq.symm.trans hMmin⟩)),
       hN, fun N' hN' hne ↦ lt_of_le_of_ne
        (hNmin.trans_le (minGhostMatchingCost_le_of_isGhostKMatching hN'))
        (fun heq ↦ hne (hNuniq N' ⟨hN', heq.symm.trans hNmin⟩))⟩

private lemma integrable_mul_ghost_sub {k m n d₁ d₂ : ℕ} {h : ℝ} (hh : 0 < h)
    {φ : ℝ → ℂ} (hφ_meas : Measurable φ) {C : ℝ} (hφ_bd : ∀ x, ‖φ x‖ ≤ C) :
    Integrable (fun ω ↦ φ (ghostCostRV k m n ω) * (ghostCountIndicator k m n d₁ ω : ℂ) *
      (subgraphGhostCountIndicator (k - 1) m n d₂ ω : ℂ)) (ghostCostMeasure m n h) := by
  have := isProbabilityMeasure_ghostCostMeasure (m := m) (n := n) hh
  refine Integrable.of_bound
    ((((hφ_meas.comp (measurable_ghostCostRV k m n)).mul
      (Complex.measurable_ofReal.comp (measurable_ghostCountIndicator k m n d₁))).mul
      (Complex.measurable_ofReal.comp
        (measurable_subgraphGhostCountIndicator (k - 1) m n d₂))).aestronglyMeasurable)
    (max C 0) (ae_of_all _ fun ω ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (ghostCountIndicator_nonneg _ _ _ _ _),
        abs_of_nonneg (subgraphGhostCountIndicator_nonneg _ _ _ _ _)]
      calc ‖φ (ghostCostRV k m n ω)‖ * ghostCountIndicator k m n d₁ ω *
            subgraphGhostCountIndicator (k - 1) m n d₂ ω
          ≤ ‖φ (ghostCostRV k m n ω)‖ * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (ghostCountIndicator_le_one _ _ _ _ _)
                (norm_nonneg _))
              (subgraphGhostCountIndicator_le_one _ _ _ _ _)
              (subgraphGhostCountIndicator_nonneg _ _ _ _ _) (by positivity)
        _ ≤ max C 0 := by rw [mul_one, mul_one]; exact (hφ_bd _).trans (le_max_left _ _))

private lemma forward_master_integral {k m n d : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n) (hd : d ≤ k - 1) {h : ℝ} (hh : 0 < h)
    {φ : ℝ → ℂ} (hφ_meas : Measurable φ) {C : ℝ} (hφ_bd : ∀ x, ‖φ x‖ ≤ C)
    (P : Finset (Fin m) × Finset (Fin n) → Prop) (r₀ : Option (Fin m))
    (hr₀ : ∀ p, P p → r₀ ∈ freeRows p.1) (E_cell E_win : Set (Option (Fin m) × Fin n → ℝ))
    (hE_cell : ∀ ω M N, IsStrictPair k m n ω M N →
      (ω ∈ E_cell ↔ (ghostEdgeSet M).card = d ∧ P (matchedOrdinary M, ghostMatchedB M)))
    (hE_win : ∀ ω M N r_star, IsStrictPair k m n ω M N →
      (r_star = none → (ghostEdgeSet N).card = (ghostEdgeSet M).card + 1 ∧
        matchedOrdinary N = matchedOrdinary M) →
      (∀ a : Fin m, r_star = some a → a ∉ matchedOrdinary M ∧
        (ghostEdgeSet N).card = (ghostEdgeSet M).card ∧
        matchedOrdinary N = insert a (matchedOrdinary M)) →
      (ω ∈ E_win ↔ ω ∈ E_cell ∧ r_star = r₀)) :
    (∫ ω, Set.indicator E_win (fun ω ↦ φ (ghostCostRV k m n ω)) ω ∂(ghostCostMeasure m n h)) =
      ((ghostEdgeRate m n h (r₀, ⟨0, by omega⟩) / ((m : ℝ) - k + d + 1 + h) : ℝ) : ℂ) *
        ∫ ω, Set.indicator E_cell (fun ω ↦ φ (ghostCostRV k m n ω)) ω
          ∂(ghostCostMeasure m n h) := by
  classical
  have := isProbabilityMeasure_ghostCostMeasure (m := m) (n := n) hh
  set cells : Finset (Finset (Fin m) × Finset (Fin n)) :=
    ((Finset.univ.powersetCard (k - 1 - d) : Finset (Finset (Fin m))) ×ˢ
      (Finset.univ.powersetCard d : Finset (Finset (Fin n)))).filter P
  have hmeas_phi := hφ_meas.comp (measurable_ghostCostRV k m n)
  have hint_W : ∀ (p : Finset (Fin m) × Finset (Fin n)) (b₀ : Fin n),
      Integrable (Set.indicator {ω | WinCol (k := k) p.1 p.2 b₀ ω}
        (fun ω ↦ φ (ghostCostRV k m n ω))) (ghostCostMeasure m n h) := fun p b₀ ↦
    integrable_indicator_of_bounded hmeas_phi (fun _ ↦ hφ_bd _) (measurableSet_winCol p.1 p.2 b₀)
  have hint_WL : ∀ (p : Finset (Fin m) × Finset (Fin n)) (b₀ : Fin n),
      Integrable (Set.indicator ({ω | WinCol (k := k) p.1 p.2 b₀ ω} ∩
          {ω | ∀ r ∈ freeRows p.1, r ≠ r₀ → ω (r₀, b₀) < ω (r, b₀)})
        (fun ω ↦ φ (ghostCostRV k m n ω))) (ghostCostMeasure m n h) := fun p b₀ ↦
    integrable_indicator_of_bounded hmeas_phi (fun _ ↦ hφ_bd _)
      ((measurableSet_winCol p.1 p.2 b₀).inter (measurableSet_rowMin p.1 b₀ r₀))
  have hsum_eq :
      (∫ ω, ∑ p ∈ cells, ∑ b₀ ∈ Finset.univ \ p.2,
          Set.indicator ({ω | WinCol (k := k) p.1 p.2 b₀ ω} ∩
              {ω | ∀ r ∈ freeRows p.1, r ≠ r₀ → ω (r₀, b₀) < ω (r, b₀)})
            (fun ω ↦ φ (ghostCostRV k m n ω)) ω ∂(ghostCostMeasure m n h)) =
        ((ghostEdgeRate m n h (r₀, ⟨0, by omega⟩) / ((m : ℝ) - k + d + 1 + h) : ℝ) : ℂ) *
          ∫ ω, ∑ p ∈ cells, ∑ b₀ ∈ Finset.univ \ p.2,
            Set.indicator {ω | WinCol (k := k) p.1 p.2 b₀ ω}
              (fun ω ↦ φ (ghostCostRV k m n ω)) ω ∂(ghostCostMeasure m n h) := by
    rw [integral_finsetSum cells (fun p _ ↦ integrable_finsetSum _ fun b₀ _ ↦ hint_WL p b₀),
      integral_finsetSum cells (fun p _ ↦ integrable_finsetSum _ fun b₀ _ ↦ hint_W p b₀),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpA : p.1.card = k - 1 - d := (Finset.mem_powersetCard.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
    have hden : ((m - p.1.card : ℕ) : ℝ) + h = (m : ℝ) - k + d + 1 + h := by
      rw [hpA, Nat.cast_sub (by omega : k - 1 - d ≤ m), Nat.cast_sub (by omega : d ≤ k - 1),
        Nat.cast_sub hk1]; push_cast; ring
    rw [integral_finsetSum _ (fun b₀ _ ↦ hint_WL p b₀),
      integral_finsetSum _ (fun b₀ _ ↦ hint_W p b₀), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₀ hb₀ ↦ ?_
    have hrate : ghostEdgeRate m n h (r₀, b₀) = ghostEdgeRate m n h (r₀, ⟨0, by omega⟩) := by
      rcases r₀ with _ | _ <;> simp [ghostEdgeRate_some, ghostEdgeRate_none]
    rw [singleCol_competition_integral hk1 hkn (Finset.mem_sdiff.mp hb₀).2 r₀
      (hr₀ p (Finset.mem_filter.mp hp).2) hh hφ_meas hφ_bd, hden, hrate]
  have hboth : ∀ᵐ ω ∂(ghostCostMeasure m n h),
      (Set.indicator E_win (fun ω ↦ φ (ghostCostRV k m n ω)) ω =
        ∑ p ∈ cells, ∑ b₀ ∈ Finset.univ \ p.2,
          Set.indicator ({ω | WinCol (k := k) p.1 p.2 b₀ ω} ∩
            {ω | ∀ r ∈ freeRows p.1, r ≠ r₀ → ω (r₀, b₀) < ω (r, b₀)})
            (fun ω ↦ φ (ghostCostRV k m n ω)) ω) ∧
      (Set.indicator E_cell (fun ω ↦ φ (ghostCostRV k m n ω)) ω =
        ∑ p ∈ cells, ∑ b₀ ∈ Finset.univ \ p.2,
          Set.indicator {ω | WinCol (k := k) p.1 p.2 b₀ ω}
            (fun ω ↦ φ (ghostCostRV k m n ω)) ω) := by
    refine (ae_unique_strict_pair hk1 hkn hh).mono fun ω ⟨M, N, hpair⟩ ↦ ?_
    obtain ⟨hcell_u, r_s, b_s, _, hb_n, _, hb_iff, _, hr_iff, hnone_c, hsome_c⟩ :=
      winCol_characterization hk1 hkn hpair
    have hcell_iff := hE_cell ω M N hpair
    have hwin_iff := hE_win ω M N r_s hpair hnone_c hsome_c
    by_cases hC : ω ∈ E_cell
    · rcases hcell_iff.mp hC with ⟨hMd, hPM⟩
      have hcardA :=
        (isSubgraphGhostKMatching_iff.mp hpair.1).1.card_matchedOrdinary_add_card_ghostEdgeSet
      have hp₀ : (matchedOrdinary M, ghostMatchedB M) ∈ cells :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by dsimp only; omega⟩,
           Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
             by rw [card_ghostMatchedB]; exact hMd⟩⟩,
          hPM⟩
      have hW_mem : WinCol (k := k) (matchedOrdinary M) (ghostMatchedB M) b_s ω :=
        (hb_iff b_s hb_n).mpr rfl
      have hcollapse : ∀ (Q : Finset (Fin m) × Finset (Fin n) → Fin n →
            Set (Option (Fin m) × Fin n → ℝ)),
          (∀ p b, ω ∈ Q p b → WinCol (k := k) p.1 p.2 b ω) →
          (∑ p ∈ cells, ∑ b₀ ∈ Finset.univ \ p.2,
            Set.indicator (Q p b₀) (fun ω ↦ φ (ghostCostRV k m n ω)) ω) =
          Set.indicator (Q (matchedOrdinary M, ghostMatchedB M) b_s)
            (fun ω ↦ φ (ghostCostRV k m n ω)) ω := fun Q hQ ↦ by
        rw [Finset.sum_eq_single (matchedOrdinary M, ghostMatchedB M)]
        · rw [Finset.sum_eq_single b_s]
          · intro b hb hne; exact Set.indicator_of_notMem (fun hq ↦
              hne ((hb_iff b (Finset.mem_sdiff.mp hb).2).mp (hQ _ _ hq))) _
          · intro hnot; exact (hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb_n⟩)).elim
        · intro p _ hne; exact Finset.sum_eq_zero fun b _ ↦ Set.indicator_of_notMem (fun hq ↦ by
            obtain ⟨h1, h2⟩ := hcell_u p.1 p.2 (hQ p b hq).1; exact hne (Prod.ext h1 h2)) _
        · intro hnot; exact (hnot hp₀).elim
      refine ⟨?_, ?_⟩
      · rw [hcollapse (fun p b₀ ↦ {ω | WinCol (k := k) p.1 p.2 b₀ ω} ∩
          {ω | ∀ r ∈ freeRows p.1, r ≠ r₀ → ω (r₀, b₀) < ω (r, b₀)}) (fun _ _ h ↦ h.1)]
        by_cases hreq : r_s = r₀
        · have hmem : ω ∈ {ω | WinCol (k := k) (matchedOrdinary M) (ghostMatchedB M) b_s ω} ∩
              {ω | ∀ r ∈ freeRows (matchedOrdinary M), r ≠ r₀ → ω (r₀, b_s) < ω (r, b_s)} :=
            ⟨hW_mem, (hr_iff r₀ (hr₀ _ hPM)).mpr hreq.symm⟩
          rw [Set.indicator_of_mem (hwin_iff.mpr ⟨hC, hreq⟩), Set.indicator_of_mem hmem]
        · have hnot : ω ∉ {ω | WinCol (k := k) (matchedOrdinary M) (ghostMatchedB M) b_s ω} ∩
              {ω | ∀ r ∈ freeRows (matchedOrdinary M), r ≠ r₀ → ω (r₀, b_s) < ω (r, b_s)} :=
            fun ⟨_, hst⟩ ↦ hreq ((hr_iff r₀ (hr₀ _ hPM)).mp hst).symm
          rw [Set.indicator_of_notMem (fun hw ↦ hreq (hwin_iff.mp hw).2),
            Set.indicator_of_notMem hnot]
      · rw [hcollapse (fun p b₀ ↦ {ω | WinCol (k := k) p.1 p.2 b₀ ω}) (fun _ _ h ↦ h),
          Set.indicator_of_mem hC, Set.indicator_of_mem (show ω ∈ _ from hW_mem)]
    · have hnoW : ∀ p ∈ cells, ∀ b : Fin n, ¬ WinCol (k := k) p.1 p.2 b ω := fun p hp _ hw ↦ by
        obtain ⟨h1, h2⟩ := hcell_u p.1 p.2 hw.1
        have hpc : p.2.card = d := (Finset.mem_powersetCard.mp
          (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2
        have hPp : P p := (Finset.mem_filter.mp hp).2
        rw [h2, card_ghostMatchedB] at hpc; exact hC (hcell_iff.mpr ⟨hpc, by rwa [← h1, ← h2]⟩)
      exact ⟨by
        rw [Set.indicator_of_notMem (fun hw ↦ hC (hwin_iff.mp hw).1)]
        symm; exact Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun b _ ↦
          Set.indicator_of_notMem (show ω ∉ {ω | WinCol (k := k) p.1 p.2 b ω} ∩
            {ω | ∀ r ∈ freeRows p.1, r ≠ r₀ → ω (r₀, b) < ω (r, b)} from
              fun h ↦ hnoW p hp b h.1) _,
        by
        rw [Set.indicator_of_notMem hC]
        symm; exact Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun b _ ↦
          Set.indicator_of_notMem (hnoW p hp b) _⟩
  rw [integral_congr_ae (hboth.mono fun _ h ↦ h.1),
    integral_congr_ae (hboth.mono fun _ h ↦ h.2)]
  exact hsum_eq

/-- **Lemma 6, expectation factorization for the ghost-winning case**:
for `1 ≤ k`, `k ≤ m`, `k ≤ n`, `0 < h`, any `d : ℕ`, and any bounded measurable `φ : ℝ → ℂ`,
$$\mathbb{E}_h[\varphi(C_{k,m,n}) I_{k,m,n}(d+1) I_{k-1,m,n-1}(d)]
  = \frac{h}{m - k + d + 1 + h} \mathbb{E}_h[\varphi(C_{k,m,n}) I_{k-1,m,n-1}(d)].$$ -/
theorem forward_integral_ghost_succ {k m n d : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    {h : ℝ} (hh : 0 < h) {φ : ℝ → ℂ} (hφ_meas : Measurable φ) {C : ℝ}
    (hφ_bd : ∀ x, ‖φ x‖ ≤ C) :
    (∫ ω, φ (ghostCostRV k m n ω) * (ghostCountIndicator k m n (d + 1) ω : ℂ) *
        (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ) ∂(ghostCostMeasure m n h)) =
      ((h : ℂ) / ((m : ℂ) - (k : ℂ) + (d : ℂ) + 1 + (h : ℂ))) *
        ∫ ω, φ (ghostCostRV k m n ω) *
          (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ) ∂(ghostCostMeasure m n h) := by
  by_cases hd : d ≤ k - 1
  · let E_cell := {ω : Option (Fin m) × Fin n → ℝ |
      HasUniqueMinSubgraphGhostWithCount (k - 1) m n d ω}
    let E_win := E_cell ∩ {ω | HasUniqueMinGhostWithCount k m n (d + 1) ω}
    have hmain := forward_master_integral (k := k) (m := m) (n := n) (d := d) hk1 hkm hkn hd hh
      hφ_meas hφ_bd (fun _ ↦ True) none (fun p _ ↦ none_mem_freeRows p.1) E_cell E_win
      (fun ω M _ ⟨hM, hMst, _, _⟩ ↦ by
        simp only [E_cell, Set.mem_ofPred_eq, hasUniqueMinSubgraphGhostWithCount_iff_strict,
          and_true]
        exact ⟨fun ⟨M', hM', hM'd, hM'st⟩ ↦ strictMin_unique hM' hM hM'st hMst ▸ hM'd,
          fun hMd ↦ ⟨M, hM, hMd, hMst⟩⟩)
      (fun ω M N r_s ⟨hM, hMst, hN, hNst⟩ hnone_c hsome_c ↦ by
        simp only [E_win, Set.mem_inter_iff, Set.mem_ofPred_eq,
          hasUniqueMinGhostWithCount_iff_strict]
        refine and_congr_right fun hC ↦ ?_
        have hMd : (ghostEdgeSet M).card = d := by
          rcases hasUniqueMinSubgraphGhostWithCount_iff_strict.mp hC with ⟨M', hM', hM'd, hM'st⟩
          exact strictMin_unique hM' hM hM'st hMst ▸ hM'd
        refine ⟨fun ⟨N', hN', hN'd, hN'st⟩ ↦ ?_,
          fun hr ↦ ⟨N, hN, by rw [(hnone_c hr).1, hMd], hNst⟩⟩
        have hNd : (ghostEdgeSet N).card = d + 1 := strictMin_unique hN' hN hN'st hNst ▸ hN'd
        rcases r_s with _ | a
        · rfl
        · have := (hsome_c a rfl).2.1; omega)
    have hfn1 : (fun ω ↦ φ (ghostCostRV k m n ω) * (ghostCountIndicator k m n (d + 1) ω : ℂ) *
          (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ)) =
        Set.indicator E_win (fun ω ↦ φ (ghostCostRV k m n ω)) := by
      ext ω; rw [ghostCountIndicator_def, subgraphGhostCountIndicator_def]
      by_cases hE : ω ∈ E_cell <;>
        by_cases hA : ω ∈ {ω | HasUniqueMinGhostWithCount k m n (d + 1) ω} <;>
        simp [E_win, E_cell, Set.indicator_of_mem, Set.indicator_of_notMem, hE, hA]
    have hfn2 : (fun ω ↦ φ (ghostCostRV k m n ω) *
          (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ)) =
        Set.indicator E_cell (fun ω ↦ φ (ghostCostRV k m n ω)) := by
      ext ω; rw [subgraphGhostCountIndicator_def]
      by_cases hE : ω ∈ E_cell <;> simp [E_cell, Set.indicator_of_mem, Set.indicator_of_notMem, hE]
    rw [hfn1, hfn2, hmain, ghostEdgeRate_none]; push_cast; rfl
  · simp [subgraphGhostCountIndicator_of_gt (by omega : k - 1 < d)]

private lemma re_pos_ne_zero {z : ℂ} (h : 0 < z.re) : z ≠ 0 := fun e ↦ by
  have := congrArg Complex.re e; simp at this; linarith

/-- **Lemma 6, expectation factorization for the ordinary-winning case**:
for `1 ≤ k`, `k ≤ m`, `k ≤ n`, `0 < h`, any `d : ℕ`, and any bounded measurable `φ : ℝ → ℂ`,
$$\mathbb{E}_h[\varphi(C_{k,m,n}) I_{k,m,n}(d) I_{k-1,m,n-1}(d)]
  = \frac{m - k + d + 1}{m - k + d + 1 + h} \mathbb{E}_h[\varphi(C_{k,m,n}) I_{k-1,m,n-1}(d)].$$ -/
theorem forward_integral_ghost_eq {k m n d : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    {h : ℝ} (hh : 0 < h) {φ : ℝ → ℂ} (hφ_meas : Measurable φ) {C : ℝ}
    (hφ_bd : ∀ x, ‖φ x‖ ≤ C) :
    (∫ ω, φ (ghostCostRV k m n ω) * (ghostCountIndicator k m n d ω : ℂ) *
        (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ) ∂(ghostCostMeasure m n h)) =
      (((m : ℂ) - (k : ℂ) + (d : ℂ) + 1) / ((m : ℂ) - (k : ℂ) + (d : ℂ) + 1 + (h : ℂ))) *
        ∫ ω, φ (ghostCostRV k m n ω) *
          (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ) ∂(ghostCostMeasure m n h) := by
  have hsum_ae : ∀ᵐ ω ∂(ghostCostMeasure m n h),
      φ (ghostCostRV k m n ω) * (ghostCountIndicator k m n d ω : ℂ) *
          (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ) +
        φ (ghostCostRV k m n ω) * (ghostCountIndicator k m n (d + 1) ω : ℂ) *
          (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ) =
      φ (ghostCostRV k m n ω) * (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ) := by
    refine (ae_unique_strict_pair hk1 hkn hh).mono fun ω ⟨M, N, hpair⟩ ↦ ?_
    obtain ⟨_, r₀, _, _, _, _, _, _, _, hnone_c, hsome_c⟩ := winCol_characterization hk1 hkn hpair
    rcases hpair with ⟨hM, hMst, hN, hNst⟩
    have hNind : ∀ d', ghostCountIndicator k m n d' ω =
        if (ghostEdgeSet N).card = d' then 1 else 0 := fun d' ↦ by
      rw [ghostCountIndicator_def]; split_ifs with hd'
      · exact Set.indicator_of_mem (hasUniqueMinGhostWithCount_iff_strict.mpr ⟨N, hN, hd', hNst⟩) _
      · refine Set.indicator_of_notMem (fun hm ↦ ?_) _
        rcases hasUniqueMinGhostWithCount_iff_strict.mp hm with ⟨N', hN', hN'd, hN'st⟩
        exact hd' (strictMin_unique hN' hN hN'st hNst ▸ hN'd)
    by_cases hMd : (ghostEdgeSet M).card = d
    · rcases r₀ with _ | a
      · have hNd : (ghostEdgeSet N).card = d + 1 := by rw [(hnone_c rfl).1, hMd]
        rw [hNind d, hNind (d + 1), hNd]; simp
      · have hNd : (ghostEdgeSet N).card = d := by rw [(hsome_c a rfl).2.1, hMd]
        rw [hNind d, hNind (d + 1), hNd]; simp
    · have hsub0 : subgraphGhostCountIndicator (k - 1) m n d ω = 0 := by
        rw [subgraphGhostCountIndicator_def]; refine Set.indicator_of_notMem (fun hm ↦ ?_) _
        rcases hasUniqueMinSubgraphGhostWithCount_iff_strict.mp hm with ⟨M', hM', hM'd, hM'st⟩
        exact hMd (strictMin_unique hM' hM hM'st hMst ▸ hM'd)
      rw [hsub0]; simp
  have hadd := (integral_add (integrable_mul_ghost_sub hh hφ_meas hφ_bd)
    (integrable_mul_ghost_sub hh hφ_meas hφ_bd)).symm.trans (integral_congr_ae hsum_ae)
  have hsucc := forward_integral_ghost_succ (d := d) hk1 hkm hkn hh hφ_meas hφ_bd
  have hden_ne : (m : ℂ) - (k : ℂ) + (d : ℂ) + 1 + (h : ℂ) ≠ 0 := re_pos_ne_zero (by
    simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.one_re,
      Complex.ofReal_re]
    have : (k : ℝ) ≤ m := by exact_mod_cast hkm
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have h1 : (∫ ω, φ (ghostCostRV k m n ω) * (ghostCountIndicator k m n d ω : ℂ) *
        (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ) ∂(ghostCostMeasure m n h)) =
      (1 - (h : ℂ) / ((m : ℂ) - (k : ℂ) + (d : ℂ) + 1 + (h : ℂ))) *
        ∫ ω, φ (ghostCostRV k m n ω) *
          (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ) ∂(ghostCostMeasure m n h) := by
    rw [hsucc] at hadd; linear_combination hadd
  rw [h1]; congr 1; field_simp [hden_ne]; ring

/-- **Lemma 6, per-unmatched-vertex expectation factorization**: for any
ordinary vertex `a : Fin m`, conditioning on `M` having `d` ghost edges and leaving `a` unmatched,
`a` is matched by `N` with probability `1 / (m - k + d + 1 + h)` independently of `ghostCostRV`. -/
theorem forward_integral_unmatched_matched {k m n d : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n) (a : Fin m) {h : ℝ} (hh : 0 < h) {φ : ℝ → ℂ} (hφ_meas : Measurable φ)
    {C : ℝ} (hφ_bd : ∀ x, ‖φ x‖ ≤ C) :
    (∫ ω, Set.indicator
        ({ω | HasUniqueMinGhostMatched k m n a ω} ∩
          {ω | HasUniqueMinSubgraphGhostUnmatched (k - 1) m n d a ω})
        (fun ω ↦ φ (ghostCostRV k m n ω)) ω ∂(ghostCostMeasure m n h)) =
      ((1 : ℂ) / ((m : ℂ) - (k : ℂ) + (d : ℂ) + 1 + (h : ℂ))) *
        ∫ ω, Set.indicator {ω | HasUniqueMinSubgraphGhostUnmatched (k - 1) m n d a ω}
          (fun ω ↦ φ (ghostCostRV k m n ω)) ω ∂(ghostCostMeasure m n h) := by
  by_cases hd : d ≤ k - 1
  · let E_cell := {ω : Option (Fin m) × Fin n → ℝ |
      HasUniqueMinSubgraphGhostUnmatched (k - 1) m n d a ω}
    let E_win := {ω : Option (Fin m) × Fin n → ℝ | HasUniqueMinGhostMatched k m n a ω} ∩ E_cell
    have hmain := forward_master_integral (k := k) (m := m) (n := n) (d := d) hk1 hkm hkn hd hh
      hφ_meas hφ_bd (fun p ↦ a ∉ p.1) (some a) (fun p hp ↦ mem_freeRows.mpr hp) E_cell E_win
      (fun ω M _ ⟨hM, hMst, _, _⟩ ↦ by
        simp only [E_cell, Set.mem_ofPred_eq, HasUniqueMinSubgraphGhostUnmatched]
        exact ⟨fun ⟨M', hM', hM'd, hM'a, hM'st⟩ ↦
            strictMin_unique hM' hM hM'st hMst ▸ ⟨hM'd, hM'a⟩,
          fun ⟨hMd, hMa⟩ ↦ ⟨M, hM, hMd, hMa, hMst⟩⟩)
      (fun ω M N r_s ⟨hM, hMst, hN, hNst⟩ hnone_c hsome_c ↦ by
        simp only [E_win, Set.mem_inter_iff, Set.mem_ofPred_eq, HasUniqueMinGhostMatched]
        rw [and_comm]; refine and_congr_right fun hC ↦ ?_
        have hMa : a ∉ matchedOrdinary M := by
          rcases hC with ⟨M', hM', _, hM'a, hM'st⟩
          exact strictMin_unique hM' hM hM'st hMst ▸ hM'a
        refine ⟨fun ⟨N', hN', ha', hN'st⟩ ↦ ?_,
          fun hr ↦ ⟨N, hN, (hsome_c a hr).2.2 ▸ Finset.mem_insert_self _ _, hNst⟩⟩
        have haN : a ∈ matchedOrdinary N := strictMin_unique hN' hN hN'st hNst ▸ ha'
        rcases r_s with _ | a'
        · exact (hMa ((hnone_c rfl).2 ▸ haN)).elim
        · rw [(hsome_c a' rfl).2.2, Finset.mem_insert] at haN
          rcases haN with rfl | hm
          · rfl
          · exact (hMa hm).elim)
    rw [ghostEdgeRate_some] at hmain
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_natCast] using hmain
  · have hemp : {ω | HasUniqueMinSubgraphGhostUnmatched (k - 1) m n d a ω} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨M, hM, hd', -, -⟩
      have hle : (ghostEdgeSet M).card ≤ k - 1 :=
        (Finset.card_le_card fun _ he ↦ (mem_ghostEdgeSet.mp he).1).trans_eq
          ((isGhostKMatching_def (k - 1) M).mp (isSubgraphGhostKMatching_iff.mp hM).1).1
      omega
    simp [hemp]

private lemma expMeasure_Ioc_ne_zero {r u v : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (huv : u < v) :
    expMeasure r (Set.Ioc u v) ≠ 0 := by
  have := isProbabilityMeasure_expMeasure hr
  have hIoi : Set.Ioi u = Set.Ioc u v ∪ Set.Ioi v := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h ↦ (le_or_gt x v).imp (fun hxv ↦ ⟨h, hxv⟩) id, fun h ↦ h.elim And.left huv.trans⟩
  have hdisj : Disjoint (Set.Ioc u v) (Set.Ioi v) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hmeas : (expMeasure r).real (Set.Ioi u) =
      (expMeasure r).real (Set.Ioc u v) + (expMeasure r).real (Set.Ioi v) := by
    rw [hIoi, measureReal_union hdisj measurableSet_Ioi]
  rw [TauCeti.Probability.measureReal_Ioi_expMeasure hr u,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr v,
    ite_eq_left_iff.mpr (fun hnot ↦ (hnot hu).elim),
    ite_eq_left_iff.mpr (fun hnot ↦ (hnot (hu.trans huv.le)).elim)] at hmeas
  have hpos : 0 < (expMeasure r).real (Set.Ioc u v) := by
    have := Real.exp_strictMono (neg_lt_neg (mul_lt_mul_of_pos_left huv hr)); linarith
  intro h0; simp [Measure.real, h0] at hpos

private lemma measure_hasUniqueMinSubgraphGhostUnmatched_ne_zero {k m n d : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ m) (hkn : k ≤ n) (hd : d ≤ k - 1) (a : Fin m) {h : ℝ} (hh : 0 < h) :
    ghostCostMeasure m n h {ω | HasUniqueMinSubgraphGhostUnmatched (k - 1) m n d a ω} ≠ 0 := by
  have hn : 1 ≤ n := le_trans hk1 hkn
  have hprob : ∀ e, IsProbabilityMeasure (expMeasure (ghostEdgeRate m n h e)) := fun e ↦
    isProbabilityMeasure_expMeasure (ghostEdgeRate_pos hh e)
  obtain ⟨S_A, hSA_sub, hSA_card⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase a)
    (n := k - 1 - d) (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]; omega)
  have ha_not : a ∉ S_A := fun hm ↦ (Finset.mem_erase.mp (hSA_sub hm)).1 rfl
  let eA : Fin (k - 1 - d) ≃ S_A := (Fintype.equivFinOfCardEq (by simp [hSA_card])).symm
  let g : Fin (k - 1) → Option (Fin m) × Fin n := fun j ↦
    (if hj : j.1 < k - 1 - d then some (eA ⟨j.1, hj⟩).1 else none, ⟨j.1, by omega⟩)
  have hg_inj : Function.Injective g := fun j₁ j₂ heq ↦
    Fin.ext (by have := congrArg (fun x : Option (Fin m) × Fin n ↦ x.2.1) heq; exact this)
  let M₀ : Finset (Option (Fin m) × Fin n) := Finset.univ.image g
  have hM₀ : IsSubgraphGhostKMatching (k - 1) m n M₀ := by
    refine isSubgraphGhostKMatching_iff.mpr ⟨(isGhostKMatching_def (k - 1) M₀).mpr
      ⟨by rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin],
       fun e₁ h₁ e₂ h₂ h2 ↦ ?_, fun e₁ h₁ e₂ h₂ a' ha₁ ha₂ ↦ ?_⟩, fun e he _ hlast ↦ ?_⟩
    · rcases Finset.mem_image.mp h₁ with ⟨j₁, -, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨j₂, -, rfl⟩
      rw [Fin.ext (by have := congrArg Fin.val h2; exact this : j₁.1 = j₂.1)]
    · rcases Finset.mem_image.mp h₁ with ⟨j₁, -, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨j₂, -, rfl⟩
      dsimp only [g] at ha₁ ha₂; split_ifs at ha₁ ha₂ with h1 h2
      have hfin : (⟨j₁.1, h1⟩ : Fin (k - 1 - d)) = ⟨j₂.1, h2⟩ :=
        eA.injective (Subtype.ext ((Option.some.inj ha₁).trans (Option.some.inj ha₂).symm))
      exact congrArg g (Fin.ext (congrArg (fun x : Fin (k - 1 - d) ↦ x.1) hfin))
    · rcases Finset.mem_image.mp he with ⟨j, -, rfl⟩
      have : j.1 = n - 1 := congrArg Fin.val hlast; omega
  have hM₀_gh : (ghostEdgeSet M₀).card = d := by
    have heq : ghostEdgeSet M₀ =
        (Finset.univ.filter fun j : Fin (k - 1) ↦ k - 1 - d ≤ j.1).image g := by
      ext e; simp only [mem_ghostEdgeSet, M₀, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hnone⟩
        refine ⟨j, ?_, rfl⟩
        dsimp only [g] at hnone; split_ifs at hnone with hj
        omega
      · rintro ⟨j, hge, rfl⟩
        refine ⟨⟨j, rfl⟩, ?_⟩
        dsimp only [g]; split_ifs with hj
        · omega
        · rfl
    rw [heq, Finset.card_image_of_injective _ hg_inj]
    refine (Finset.card_bij (fun (j : Fin d) _ ↦ (⟨k - 1 - d + j.1, by omega⟩ : Fin (k - 1)))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun j₁ _ j₂ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
      (fun j hj ↦ ⟨⟨j.1 - (k - 1 - d), by have := (Finset.mem_filter.mp hj).2; omega⟩,
        Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)).symm.trans
      (Finset.card_fin d)
  have hM₀_not_a : a ∉ matchedOrdinary M₀ := fun hm ↦ by
    rcases mem_matchedOrdinary.mp hm with ⟨b, hb⟩
    rcases Finset.mem_image.mp hb with ⟨j, -, heq⟩
    have h1 := congrArg Prod.fst heq; dsimp only [g] at h1; split_ifs at h1 with hj
    exact ha_not (Option.some.inj h1 ▸ (eA ⟨j.1, hj⟩).2)
  let box : Set (Option (Fin m) × Fin n → ℝ) :=
    Set.univ.pi fun e ↦ if e ∈ M₀ then Set.Ioc (0 : ℝ) 1 else Set.Ioc (k : ℝ) ((k : ℝ) + 1)
  have hsub : box ⊆ {ω | HasUniqueMinSubgraphGhostUnmatched (k - 1) m n d a ω} := fun ω hω ↦ by
    refine ⟨M₀, hM₀, hM₀_gh, hM₀_not_a, fun M' hM' hne ↦ ?_⟩
    have hM'c := ((isGhostKMatching_def (k - 1) M').mp (isSubgraphGhostKMatching_iff.mp hM').1).1
    have hM₀c := ((isGhostKMatching_def (k - 1) M₀).mp (isSubgraphGhostKMatching_iff.mp hM₀).1).1
    obtain ⟨e₀, he₀M', he₀not⟩ : ∃ e₀ ∈ M', e₀ ∉ M₀ := by
      by_contra hall; push Not at hall; exact hne (Finset.eq_of_subset_of_card_le hall (by omega))
    have hlt_M₀ : matchingCost ω M₀ < (k : ℝ) := by
      rw [matchingCost_def]
      calc ∑ e ∈ M₀, ω e ≤ ∑ _e ∈ M₀, (1 : ℝ) := Finset.sum_le_sum fun e he ↦ by
              have hm := hω e (Set.mem_univ e)
              dsimp only at hm; simp only [he, ↓reduceIte, Set.mem_Ioc] at hm; exact hm.2
        _ = ((k - 1 : ℕ) : ℝ) := by simp [hM₀c]
        _ < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
    have hge_M' : (k : ℝ) < matchingCost ω M' := by
      rw [matchingCost_def, ← Finset.add_sum_erase _ _ he₀M']
      have he₀_gt : (k : ℝ) < ω e₀ := by
        have hm := hω e₀ (Set.mem_univ e₀)
        dsimp only at hm; simp only [he₀not, ↓reduceIte, Set.mem_Ioc] at hm; exact hm.1
      have hrest_nn : 0 ≤ ∑ e ∈ M'.erase e₀, ω e := Finset.sum_nonneg fun e _ ↦ by
        have hm := hω e (Set.mem_univ e); dsimp only at hm; by_cases he : e ∈ M₀
        · simp only [he, ↓reduceIte, Set.mem_Ioc] at hm; exact hm.1.le
        · simp only [he, ↓reduceIte, Set.mem_Ioc] at hm; exact le_trans (Nat.cast_nonneg k) hm.1.le
      linarith
    linarith
  have hbox_ne : ghostCostMeasure m n h box ≠ 0 := by
    rw [ghostCostMeasure_def, Measure.pi_pi, Finset.prod_ne_zero_iff]
    intro e _; split_ifs
    · exact expMeasure_Ioc_ne_zero (ghostEdgeRate_pos hh e) le_rfl one_pos
    · exact expMeasure_Ioc_ne_zero (ghostEdgeRate_pos hh e) (Nat.cast_nonneg k) (by linarith)
  exact fun h0 ↦ hbox_ne (measure_mono_null hsub h0)

private lemma measure_hasUniqueMinSubgraphGhostWithCount_ne_zero {k m n d : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ m) (hkn : k ≤ n) (hd : d ≤ k - 1) {h : ℝ} (hh : 0 < h) :
    ghostCostMeasure m n h {ω | HasUniqueMinSubgraphGhostWithCount (k - 1) m n d ω} ≠ 0 :=
  fun h0 ↦ measure_hasUniqueMinSubgraphGhostUnmatched_ne_zero hk1 hkm hkn hd ⟨0, by omega⟩ hh
    (measure_mono_null (fun _ ⟨M, hM, hMd, _, hMst⟩ ↦
      hasUniqueMinSubgraphGhostWithCount_iff_strict.mpr ⟨M, hM, hMd, hMst⟩) h0)

private lemma cond_real_eq_of_indicator_integral_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {E A : Set α} (hEm : MeasurableSet E)
    (hAm : MeasurableSet A) (hEne : μ E ≠ 0) {c : ℝ}
    (hint : (∫ ω, Set.indicator (E ∩ A) (fun _ ↦ (1 : ℂ)) ω ∂μ) =
      (c : ℂ) * ∫ ω, Set.indicator E (fun _ ↦ (1 : ℂ)) ω ∂μ) :
    (μ[|E]).real A = c := by
  rw [integral_indicator_const (1 : ℂ) (hEm.inter hAm), integral_indicator_const (1 : ℂ) hEm,
    Complex.real_smul, Complex.real_smul, mul_one, mul_one] at hint
  have hreal : μ.real (E ∩ A) = c * μ.real E :=
    Complex.ofReal_injective (by simpa only [Complex.ofReal_mul] using hint)
  have hEreal : μ.real E ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hEne, measure_ne_top _ _⟩
  rw [Measure.real, cond_apply hEm, ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real,
    ← Measure.real, hreal]
  field_simp [hEreal]

/-- **Lemma 6, Part 1 (ghost edge wins)**: conditioning on
`I_{k-1,m,n-1}(d) = 1`, the probability that the optimal `k`-matching `N` on `(A + g, B)` has
`d + 1` ghost edges equals `h / (m - k + d + 1 + h)`. -/
theorem forward_cond_prob_ghost_succ {k m n d : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    (hd : d ≤ k - 1) {h : ℝ} (hh : 0 < h) :
    ((ghostCostMeasure m n h)[|{ω | HasUniqueMinSubgraphGhostWithCount (k - 1) m n d ω}]).real
        {ω | HasUniqueMinGhostWithCount k m n (d + 1) ω} =
      h / ((m : ℝ) - k + d + 1 + h) := by
  have := isProbabilityMeasure_ghostCostMeasure (m := m) (n := n) hh
  refine cond_real_eq_of_indicator_integral_eq
    (measurableSet_hasUniqueMinSubgraphGhostWithCount (k - 1) m n d)
    (measurableSet_hasUniqueMinGhostWithCount k m n (d + 1))
    (measure_hasUniqueMinSubgraphGhostWithCount_ne_zero hk1 hkm hkn hd hh) ?_
  have hf := forward_integral_ghost_succ (d := d) hk1 hkm hkn hh (φ := fun _ ↦ (1 : ℂ))
    measurable_const (C := 1) (fun _ ↦ by simp)
  have hfn1 : (fun ω ↦ (1 : ℂ) * (ghostCountIndicator k m n (d + 1) ω : ℂ) *
        (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ)) =
      Set.indicator ({ω | HasUniqueMinSubgraphGhostWithCount (k - 1) m n d ω} ∩
        {ω | HasUniqueMinGhostWithCount k m n (d + 1) ω}) (fun _ ↦ (1 : ℂ)) := by
    ext ω; rw [ghostCountIndicator_def, subgraphGhostCountIndicator_def]
    by_cases hE : HasUniqueMinSubgraphGhostWithCount (k - 1) m n d ω <;>
      by_cases hA : HasUniqueMinGhostWithCount k m n (d + 1) ω <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hE, hA]
  have hfn2 : (fun ω ↦ (1 : ℂ) * (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ)) =
      Set.indicator {ω | HasUniqueMinSubgraphGhostWithCount (k - 1) m n d ω} (fun _ ↦ (1 : ℂ)) := by
    ext ω; rw [subgraphGhostCountIndicator_def]
    by_cases hE : HasUniqueMinSubgraphGhostWithCount (k - 1) m n d ω <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hE]
  rw [hfn1, hfn2] at hf; push_cast; exact hf

/-- **Lemma 6, Part 1 (unmatched ordinary vertex wins)**: conditioning on
`M` having `d` ghost edges and leaving `a : Fin m` unmatched, the probability that `a` is matched
by `N` equals `1 / (m - k + d + 1 + h)`. -/
theorem forward_cond_prob_unmatched_matched {k m n d : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n) (hd : d ≤ k - 1) (a : Fin m) {h : ℝ} (hh : 0 < h) :
    ((ghostCostMeasure m n h)[|{ω | HasUniqueMinSubgraphGhostUnmatched (k - 1) m n d a ω}]).real
        {ω | HasUniqueMinGhostMatched k m n a ω} =
      1 / ((m : ℝ) - k + d + 1 + h) := by
  have := isProbabilityMeasure_ghostCostMeasure (m := m) (n := n) hh
  refine cond_real_eq_of_indicator_integral_eq
    (measurableSet_hasUniqueMinSubgraphGhostUnmatched (k - 1) m n d a)
    (measurableSet_hasUniqueMinGhostMatched k m n a)
    (measure_hasUniqueMinSubgraphGhostUnmatched_ne_zero hk1 hkm hkn hd a hh) ?_
  have hf := forward_integral_unmatched_matched (d := d) hk1 hkm hkn a hh (φ := fun _ ↦ (1 : ℂ))
    measurable_const (C := 1) (fun _ ↦ by simp)
  rw [Set.inter_comm] at hf; push_cast; exact hf

/-- **Lemma 6, Part 2 (conditional independence)**: conditioned on
`I_{k-1,m,n-1}(d) = 1`, the optimal `k`-matching cost `ghostCostRV k m n` is independent of the
indicator `ghostCountIndicator k m n (d + 1)` that the new edge in `N` is a ghost edge. -/
theorem forward_cond_indepFun_cost_newGhost {k m n d : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n) (hd : d ≤ k - 1) {h : ℝ} (hh : 0 < h) :
    IndepFun (ghostCostRV k m n) (ghostCountIndicator k m n (d + 1))
      ((ghostCostMeasure m n h)[|{ω | HasUniqueMinSubgraphGhostWithCount (k - 1) m n d ω}]) := by
  have := isProbabilityMeasure_ghostCostMeasure (m := m) (n := n) hh
  let E := {ω : Option (Fin m) × Fin n → ℝ | HasUniqueMinSubgraphGhostWithCount (k - 1) m n d ω}
  let A := {ω : Option (Fin m) × Fin n → ℝ | HasUniqueMinGhostWithCount k m n (d + 1) ω}
  have hEm := measurableSet_hasUniqueMinSubgraphGhostWithCount (k - 1) m n d
  have hAm := measurableSet_hasUniqueMinGhostWithCount k m n (d + 1)
  have : IsProbabilityMeasure ((ghostCostMeasure m n h)[|E]) :=
    cond_isProbabilityMeasure (measure_hasUniqueMinSubgraphGhostWithCount_ne_zero hk1 hkm hkn hd hh)
  let μc := (ghostCostMeasure m n h)[|E]
  have hfactor : ∀ S : Set ℝ, MeasurableSet S →
      μc ((ghostCostRV k m n ⁻¹' S) ∩ A) = μc (ghostCostRV k m n ⁻¹' S) * μc A := by
    intro S hSm
    have hSm' : MeasurableSet (ghostCostRV k m n ⁻¹' S) := (measurable_ghostCostRV k m n) hSm
    have hf := forward_integral_ghost_succ (d := d) hk1 hkm hkn hh
      (φ := Set.indicator S (fun _ ↦ (1 : ℂ))) (measurable_const.indicator hSm) (C := 1)
      (fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])
    have hfn1 : (fun ω ↦ Set.indicator S (fun _ ↦ (1 : ℂ)) (ghostCostRV k m n ω) *
          (ghostCountIndicator k m n (d + 1) ω : ℂ) *
          (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ)) =
        Set.indicator (E ∩ (ghostCostRV k m n ⁻¹' S ∩ A)) (fun _ ↦ (1 : ℂ)) := by
      ext ω; rw [ghostCountIndicator_def, subgraphGhostCountIndicator_def]
      by_cases hE : ω ∈ E <;> by_cases hA : ω ∈ A <;> by_cases hS : ghostCostRV k m n ω ∈ S <;>
        simp [E, A, Set.indicator_of_mem, Set.indicator_of_notMem, hE, hA, hS]
    have hfn2 : (fun ω ↦ Set.indicator S (fun _ ↦ (1 : ℂ)) (ghostCostRV k m n ω) *
          (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ)) =
        Set.indicator (E ∩ ghostCostRV k m n ⁻¹' S) (fun _ ↦ (1 : ℂ)) := by
      ext ω; rw [subgraphGhostCountIndicator_def]
      by_cases hE : ω ∈ E <;> by_cases hS : ghostCostRV k m n ω ∈ S <;>
        simp [E, Set.indicator_of_mem, Set.indicator_of_notMem, hE, hS]
    rw [hfn1, hfn2, integral_indicator_const (1 : ℂ) (hEm.inter (hSm'.inter hAm)),
      integral_indicator_const (1 : ℂ) (hEm.inter hSm'), Complex.real_smul, Complex.real_smul,
      mul_one, mul_one] at hf
    have hreal : (ghostCostMeasure m n h).real (E ∩ (ghostCostRV k m n ⁻¹' S ∩ A)) =
        (h / ((m : ℝ) - k + d + 1 + h)) *
          (ghostCostMeasure m n h).real (E ∩ ghostCostRV k m n ⁻¹' S) :=
      Complex.ofReal_injective (by
        simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
          Complex.ofReal_natCast, Complex.ofReal_one] using hf)
    have hreal_c : μc.real (ghostCostRV k m n ⁻¹' S ∩ A) =
        μc.real (ghostCostRV k m n ⁻¹' S) * μc.real A := by
      rw [forward_cond_prob_ghost_succ hk1 hkm hkn hd hh]; dsimp only [μc]
      rw [Measure.real, Measure.real, cond_apply hEm, cond_apply hEm, ENNReal.toReal_mul,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real, ← Measure.real, ← Measure.real,
        hreal]; ring
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μc _)
      (ENNReal.mul_ne_top (measure_ne_top μc _) (measure_ne_top μc _))).mp
      (by rwa [ENNReal.toReal_mul])
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro S T hSm _
  have hT_cases : ghostCountIndicator k m n (d + 1) ⁻¹' T = ∅ ∨
      ghostCountIndicator k m n (d + 1) ⁻¹' T = A ∨
      ghostCountIndicator k m n (d + 1) ⁻¹' T = Aᶜ ∨
      ghostCountIndicator k m n (d + 1) ⁻¹' T = Set.univ := by
    by_cases h1 : (1 : ℝ) ∈ T <;> by_cases h0 : (0 : ℝ) ∈ T
    · refine Or.inr (Or.inr (Or.inr (Set.ext fun ω ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩)))
      rw [Set.mem_preimage, ghostCountIndicator_def]
      by_cases hA : ω ∈ A
      · rwa [Set.indicator_of_mem hA]
      · rwa [Set.indicator_of_notMem hA]
    · refine Or.inr (Or.inl (Set.ext fun ω ↦ ?_))
      rw [Set.mem_preimage, ghostCountIndicator_def]
      by_cases hA : ω ∈ A
      · rw [Set.indicator_of_mem hA]; exact ⟨fun _ ↦ hA, fun _ ↦ h1⟩
      · rw [Set.indicator_of_notMem hA]; exact ⟨fun h ↦ (h0 h).elim, fun h ↦ (hA h).elim⟩
    · refine Or.inr (Or.inr (Or.inl (Set.ext fun ω ↦ ?_)))
      rw [Set.mem_preimage, Set.mem_compl_iff, ghostCountIndicator_def]
      by_cases hA : ω ∈ A
      · rw [Set.indicator_of_mem hA]; exact ⟨fun h ↦ (h1 h).elim, fun h ↦ (h hA).elim⟩
      · rw [Set.indicator_of_notMem hA]; exact ⟨fun _ ↦ hA, fun _ ↦ h0⟩
    · refine Or.inl (Set.ext fun ω ↦ ⟨fun h ↦ ?_, False.elim⟩)
      rw [Set.mem_preimage, ghostCountIndicator_def] at h
      by_cases hA : ω ∈ A
      · rw [Set.indicator_of_mem hA] at h; exact h1 h
      · rw [Set.indicator_of_notMem hA] at h; exact h0 h
  rcases hT_cases with hT | hT | hT | hT
  · rw [hT, Set.inter_empty, measure_empty, mul_zero]
  · rw [hT]; exact hfactor S hSm
  · rw [hT]
    have hdisj : Disjoint (ghostCostRV k m n ⁻¹' S ∩ A) (ghostCostRV k m n ⁻¹' S ∩ Aᶜ) :=
      Set.disjoint_left.mpr fun _ ⟨_, hA⟩ ⟨_, hAc⟩ ↦ hAc hA
    have hcompl : μc (ghostCostRV k m n ⁻¹' S ∩ A) + μc (ghostCostRV k m n ⁻¹' S ∩ Aᶜ) =
        μc (ghostCostRV k m n ⁻¹' S) := by
      rw [← measure_union hdisj (((measurable_ghostCostRV k m n) hSm).inter hAm.compl),
        ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    have hAc : μc Aᶜ = 1 - μc A := ENNReal.eq_sub_of_add_eq (measure_ne_top μc A) (by
      rw [add_comm, ← measure_union disjoint_compl_right hAm.compl, Set.union_compl_self,
        measure_univ])
    rw [hfactor S hSm] at hcompl
    rw [hAc, ENNReal.mul_sub (fun _ _ ↦ measure_ne_top _ _), mul_one]
    exact ENNReal.eq_sub_of_add_eq (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (by rwa [add_comm])
  · rw [hT, Set.inter_univ, measure_univ, mul_one]

end ForwardLemma

/-! ### Section 3: Independence Lemma -/

section IndependenceLemma

private lemma tendsto_div_add_nhdsWithin (a b : ℂ) (hb : b ≠ 0) :
    Tendsto (fun h : ℝ ↦ a / (b + (h : ℂ))) (𝓝[>] 0) (𝓝 (a / b)) := by
  have h0 : Tendsto (fun h : ℝ ↦ (h : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun h : ℝ ↦ b + (h : ℂ)) (𝓝[>] 0) (𝓝 b) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := b)).add h0
  exact tendsto_const_nhds.div hden hb

/-- **Lemma 7, finite-$h$ identity `\eqref{hd}`**: for `1 ≤ d`,
`1 ≤ k`, `k ≤ m`, `k ≤ n`, `0 < h`, and `z.re ≤ 0`,
$$\mathbb{E}_h[e^{z C_{k,m,n}} I_{k,m,n}(d)]
  = \frac{h}{m-k+d+h} \mathbb{E}_h[e^{z C_{k,m,n}} I_{k-1,m,n-1}(d-1)]
  + \frac{m-k+d+1}{m-k+d+1+h} \mathbb{E}_h[e^{z C_{k,m,n}} I_{k-1,m,n-1}(d)].$$ -/
theorem ghostExpectation_eq_finite_h {k m n d : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n) (hd1 : 1 ≤ d) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re ≤ 0) :
    ghostExpectation k m n d h z =
      ((h : ℂ) / ((m : ℂ) - (k : ℂ) + (d : ℂ) + (h : ℂ))) *
        mixedGhostExpectation k m n (d - 1) h z +
      (((m : ℂ) - (k : ℂ) + (d : ℂ) + 1) /
        ((m : ℂ) - (k : ℂ) + (d : ℂ) + 1 + (h : ℂ))) *
        mixedGhostExpectation k m n d h z := by
  let φ : ℝ → ℂ := fun c ↦ if 0 ≤ c then Complex.exp (z * (c : ℂ)) else 0
  have hφ_meas : Measurable φ :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable.ite
      (measurableSet_Ici : MeasurableSet {c : ℝ | 0 ≤ c}) measurable_const
  have hφ_bd : ∀ c : ℝ, ‖φ c‖ ≤ 1 := fun c ↦ by
    dsimp only [φ]; split_ifs with hc
    · rw [Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr (by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg hz hc)
    · simp
  have hφ_int : ∀ g : (Option (Fin m) × Fin n → ℝ) → ℂ,
      (∫ ω, φ (ghostCostRV k m n ω) * g ω ∂(ghostCostMeasure m n h)) =
        ∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) * g ω ∂(ghostCostMeasure m n h) :=
    fun g ↦ integral_congr_ae ((ae_nonneg_ghostCostRV k m n hh).mono fun ω hω ↦ by
      simp only [φ, ite_eq_left_iff.mpr (fun hn ↦ (hn hω).elim)])
  have hdiv_ae : ∀ᵐ ω ∂(ghostCostMeasure m n h),
      φ (ghostCostRV k m n ω) * (ghostCountIndicator k m n d ω : ℂ) =
        φ (ghostCostRV k m n ω) * (ghostCountIndicator k m n d ω : ℂ) *
            (subgraphGhostCountIndicator (k - 1) m n (d - 1) ω : ℂ) +
          φ (ghostCostRV k m n ω) * (ghostCountIndicator k m n d ω : ℂ) *
            (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ) := by
    refine (ae_unique_strict_pair hk1 hkn hh).mono fun ω ⟨M, N, hpair⟩ ↦ ?_
    obtain ⟨_, r₀, _, _, _, _, _, _, _, hnone_c, hsome_c⟩ := winCol_characterization hk1 hkn hpair
    rcases hpair with ⟨hM, hMst, hN, hNst⟩
    have hMind : ∀ d', subgraphGhostCountIndicator (k - 1) m n d' ω =
        if (ghostEdgeSet M).card = d' then 1 else 0 := fun d' ↦ by
      rw [subgraphGhostCountIndicator_def]; split_ifs with hd'
      · exact Set.indicator_of_mem
          (hasUniqueMinSubgraphGhostWithCount_iff_strict.mpr ⟨M, hM, hd', hMst⟩) _
      · refine Set.indicator_of_notMem (fun hm ↦ ?_) _
        rcases hasUniqueMinSubgraphGhostWithCount_iff_strict.mp hm with ⟨M', hM', hM'd, hM'st⟩
        exact hd' (strictMin_unique hM' hM hM'st hMst ▸ hM'd)
    by_cases hNd : (ghostEdgeSet N).card = d
    · rcases r₀ with _ | a
      · have hMd : (ghostEdgeSet M).card = d - 1 := by have := (hnone_c rfl).1; omega
        rw [hMind (d - 1), hMind d, hMd, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          ite_eq_right_iff.mpr (fun h ↦ by omega)]; simp
      · have hMd : (ghostEdgeSet M).card = d := by have := (hsome_c a rfl).2.1; omega
        rw [hMind (d - 1), hMind d, hMd, ite_eq_right_iff.mpr (fun h ↦ by omega),
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]; simp
    · have hN0 : ghostCountIndicator k m n d ω = 0 := by
        rw [ghostCountIndicator_def]; refine Set.indicator_of_notMem (fun hm ↦ ?_) _
        rcases hasUniqueMinGhostWithCount_iff_strict.mp hm with ⟨N', hN', hN'd, hN'st⟩
        exact hNd (strictMin_unique hN' hN hN'st hNst ▸ hN'd)
      rw [hN0]; simp
  have h1 := forward_integral_ghost_succ (d := d - 1) hk1 hkm hkn hh hφ_meas hφ_bd
  have h2 := forward_integral_ghost_eq (d := d) hk1 hkm hkn hh hφ_meas hφ_bd
  rw [Nat.sub_add_cancel hd1,
    show (m : ℂ) - (k : ℂ) + ((d - 1 : ℕ) : ℂ) + 1 + (h : ℂ) =
      (m : ℂ) - (k : ℂ) + (d : ℂ) + (h : ℂ) by rw [Nat.cast_sub hd1]; push_cast; ring] at h1
  rw [ghostExpectation_def, mixedGhostExpectation_def, mixedGhostExpectation_def,
    ← hφ_int _, integral_congr_ae hdiv_ae,
    integral_add (integrable_mul_ghost_sub hh hφ_meas hφ_bd)
      (integrable_mul_ghost_sub hh hφ_meas hφ_bd),
    h1, h2, hφ_int _, hφ_int _]

/-- **Lemma 7, limit `\eqref{independenceLemma}`**: for `1 ≤ d`,
`1 ≤ k`, `k ≤ m`, `k ≤ n`, and `z.re ≤ 0`, dividing `\eqref{hd}` by `h^d` and taking `h → 0⁺`
yields `F^{(d)}_{k,m,n}(z) = (1 / (m - k + d)) M_1 + M_2`. -/
theorem tendsto_ghostExpectation_div_pow_of_mixed {k m n d : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n) (hd1 : 1 ≤ d) {z : ℂ} (hz : z.re ≤ 0) {M₁ M₂ : ℂ}
    (hM₁ : Tendsto (fun h ↦ mixedGhostExpectation k m n (d - 1) h z / (h : ℂ) ^ (d - 1))
      (𝓝[>] 0) (𝓝 M₁))
    (hM₂ : Tendsto (fun h ↦ mixedGhostExpectation k m n d h z / (h : ℂ) ^ d)
      (𝓝[>] 0) (𝓝 M₂)) :
    Tendsto (fun h ↦ ghostExpectation k m n d h z / (h : ℂ) ^ d) (𝓝[>] 0)
      (𝓝 ((1 / ((m : ℂ) - (k : ℂ) + (d : ℂ))) * M₁ + M₂)) := by
  have hmkd_pos : (0 : ℝ) < (m : ℝ) - k + d := by
    have : (k : ℝ) ≤ m := by exact_mod_cast hkm
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  have hmkd_ne : (m : ℂ) - (k : ℂ) + (d : ℂ) ≠ 0 := re_pos_ne_zero (by simp; linarith)
  have hmkd1_ne : (m : ℂ) - (k : ℂ) + (d : ℂ) + 1 ≠ 0 := re_pos_ne_zero (by simp; linarith)
  have hc1 := tendsto_div_add_nhdsWithin 1 ((m : ℂ) - (k : ℂ) + (d : ℂ)) hmkd_ne
  have hc2 := tendsto_div_add_nhdsWithin ((m : ℂ) - (k : ℂ) + (d : ℂ) + 1)
    ((m : ℂ) - (k : ℂ) + (d : ℂ) + 1) hmkd1_ne
  rw [div_self hmkd1_ne] at hc2
  have hlim := (hc1.mul hM₁).add (hc2.mul hM₂); rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [ghostExpectation_eq_finite_h hk1 hkm hkn hd1 hh hz, add_div,
    show (h : ℂ) ^ d = (h : ℂ) * (h : ℂ) ^ (d - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hd1]]
  ring_nf; field_simp [hh_ne]

end IndependenceLemma

end

end Papers.arxiv_2602_07563
