module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, "Constant-factor approximation
   of maximum distance-2 independent set in graphs of bounded merge-width", arXiv:2606.31369,
   https://arxiv.org/abs/2606.31369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Papers.arxiv_2606_31369.Defs
public import Papers.arxiv_2606_31369.MergeWidth

import CslibFrontier.MachineLearning.PACLearning.GrowthFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Neighbourhood Complexity and Degeneracy Bounds

Formalizes Lemma 2.2 (Sauer–Shelah–Perles), Theorem 2.3 (Bonamy–Geniet linear neighbourhood
complexity for bounded radius-$2$ merge-width), and the Section 4 degeneracy bound from Maël
Dumas, *"Constant-factor approximation of maximum distance-2 independent set in graphs of bounded
merge-width"* (`arXiv:2606.31369`):

- **Lemma 2.2** (`sauer_shelah_lemma`, `main.tex:337-339`):
  `\pi_G(m) ≤ (m + 1)^{\VC(G)} ≤ 2^{\VC(G)} m^{\VC(G)}` via
  `Cslib.MachineLearning.PACLearning.growthFunction_le_sum_choose` and
  `growthFunction_le_add_one_pow`.
- **Theorem 2.3** (`neighborhoodComplexity_le_of_mergeWidth_two`, `thm:nbd_complexity`,
  `main.tex:344-347`): `\pi_G(m) ≤ k · 2^{k+2} · m` for `\mw_2(G) ≤ k` (`m ≥ 1`).
- **Section 4 remark** (`mergeWidth_one_le_degeneracy_add_two`, `main.tex:534`):
  `\mw_1(G) ≤ G.degeneracy + 2` reusing `PaperLib.Combinatorics.SimpleGraph.Degeneracy`.
-/

public section

namespace Papers.arxiv_2606_31369

open SimpleGraph

/-! ### 1. Sauer–Shelah–Perles Lemma (Lemma 2.2, `main.tex:337-339`) -/

section SauerShelah

variable {V : Type*}

/-- The binary concept class of open neighborhoods `{a ↦ decide (G.Adj v a) | v : V}`. -/
private def openNeighborConceptClass (G : SimpleGraph V) [DecidableRel G.Adj] :
    Cslib.MachineLearning.PACLearning.ConceptClass V Bool :=
  {c | ∃ v : V, ∀ a, c a = decide (G.Adj v a)}

/-- Shattering by `openNeighborConceptClass G` coincides with graph shattering `IsShattered G`. -/
private theorem setShatters_openNeighborConceptClass_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Finset V) :
    Cslib.MachineLearning.PACLearning.SetShatters (openNeighborConceptClass G) (W : Set V) ↔
      IsShattered G W := by
  classical
  rw [isShattered_iff, Cslib.MachineLearning.PACLearning.SetShatters]
  constructor
  · intro h S hSW
    obtain ⟨c, ⟨v, hv⟩, hc⟩ := h (S : Set V) (Finset.coe_subset.mpr hSW)
    refine ⟨v, fun a ha ↦ ?_⟩
    have hmem : a ∈ c ⁻¹' {true} ∩ (W : Set V) ↔ a ∈ (S : Set V) := by rw [hc]
    simpa [hv a, ha] using hmem
  · intro h W' hW'
    let S : Finset V := W.filter fun a ↦ a ∈ W'
    have hSW : S ⊆ W := Finset.filter_subset _ W
    obtain ⟨v, hv⟩ := h S hSW
    refine ⟨fun a ↦ decide (G.Adj v a), ⟨v, fun _ ↦ rfl⟩, ?_⟩
    ext a
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
      Finset.mem_coe]
    constructor
    · rintro ⟨hadj, haW⟩
      exact (Finset.mem_filter.mp ((hv a haW).mp hadj)).2
    · intro haW'
      have haW : a ∈ W := Finset.mem_coe.mp (hW' haW')
      exact ⟨(hv a haW).mpr (Finset.mem_filter.mpr ⟨haW, haW'⟩), haW⟩

/-- Common trace-to-growth-function bridge for Sauer–Shelah–Perles. -/
private theorem card_openNeighborhoodTrace_le_growthFunction [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) :
    (openNeighborhoodTrace G A).card ≤
      Cslib.MachineLearning.PACLearning.growthFunction (openNeighborConceptClass G) A.card := by
  classical
  let C := openNeighborConceptClass G
  let m' := A.card
  let e : Fin m' ≃ A := (Fintype.equivFinOfCardEq (by simp [m'])).symm
  let x : Fin m' → V := fun i ↦ (e i : V)
  let φ : Finset V → (Fin m' → Bool) := fun T i ↦ decide (x i ∈ T)
  have hmaps : Set.MapsTo φ (openNeighborhoodTrace G A : Set (Finset V))
      (Cslib.MachineLearning.PACLearning.restriction C x) := by
    intro T hT
    obtain ⟨v, hv⟩ := mem_openNeighborhoodTrace.mp (Finset.mem_coe.mp hT)
    rw [Cslib.MachineLearning.PACLearning.mem_restriction]
    refine ⟨fun a ↦ decide (G.Adj v a), ⟨v, fun _ ↦ rfl⟩, fun i ↦ ?_⟩
    simp only [φ, decide_eq_decide]
    exact ⟨fun hadj ↦ (hv (x i)).mpr ⟨(e i).2, hadj⟩, fun hmem ↦ ((hv (x i)).mp hmem).2⟩
  have hinj : Set.InjOn φ (openNeighborhoodTrace G A : Set (Finset V)) := by
    intro T₁ hT₁ T₂ hT₂ hEq
    have hsub₁ := Finset.mem_powerset.mp (openNeighborhoodTrace_subset_powerset G A
      (Finset.mem_coe.mp hT₁))
    have hsub₂ := Finset.mem_powerset.mp (openNeighborhoodTrace_subset_powerset G A
      (Finset.mem_coe.mp hT₂))
    ext a
    by_cases ha : a ∈ A
    · have hi := congrFun hEq (e.symm ⟨a, ha⟩)
      simpa [φ, x] using hi
    · exact ⟨fun h ↦ absurd (hsub₁ h) ha, fun h ↦ absurd (hsub₂ h) ha⟩
  have hcard : (openNeighborhoodTrace G A).card ≤
      (Cslib.MachineLearning.PACLearning.restriction C x).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn φ hmaps hinj (Set.toFinite _)
  exact hcard.trans (Cslib.MachineLearning.PACLearning.ncard_restriction_le_growthFunction C x)

/-- Binomial Sauer–Shelah–Perles bound on neighbourhood complexity (`main.tex:337-339`). -/
theorem neighborhoodComplexity_le_sum_choose [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    neighborhoodComplexity G m ≤ ∑ i ∈ Finset.range (vcDim G + 1), m.choose i := by
  classical
  rw [neighborhoodComplexity_le_iff]
  intro A hA
  have hC : ∀ W : Finset V, Cslib.MachineLearning.PACLearning.SetShatters
      (openNeighborConceptClass G) (W : Set V) → W.card ≤ vcDim G := fun W hW ↦
    ((setShatters_openNeighborConceptClass_iff G W).mp hW).card_le_vcDim
  calc (openNeighborhoodTrace G A).card
      ≤ Cslib.MachineLearning.PACLearning.growthFunction (openNeighborConceptClass G) A.card :=
        card_openNeighborhoodTrace_le_growthFunction G A
    _ ≤ ∑ i ∈ Finset.range (vcDim G + 1), A.card.choose i :=
        Cslib.MachineLearning.PACLearning.growthFunction_le_sum_choose hC A.card
    _ ≤ ∑ i ∈ Finset.range (vcDim G + 1), m.choose i :=
        Finset.sum_le_sum fun i _ ↦ Nat.choose_le_choose i hA

/-- Polynomial Sauer–Shelah–Perles bound `\pi_G(m) ≤ (m + 1)^{\VC(G)}` (`main.tex:337-339`). -/
theorem neighborhoodComplexity_le_add_one_pow [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    neighborhoodComplexity G m ≤ (m + 1) ^ vcDim G := by
  classical
  rw [neighborhoodComplexity_le_iff]
  intro A hA
  have hC : ∀ W : Finset V, Cslib.MachineLearning.PACLearning.SetShatters
      (openNeighborConceptClass G) (W : Set V) → W.card ≤ vcDim G := fun W hW ↦
    ((setShatters_openNeighborConceptClass_iff G W).mp hW).card_le_vcDim
  calc (openNeighborhoodTrace G A).card
      ≤ Cslib.MachineLearning.PACLearning.growthFunction (openNeighborConceptClass G) A.card :=
        card_openNeighborhoodTrace_le_growthFunction G A
    _ ≤ (A.card + 1) ^ vcDim G :=
        Cslib.MachineLearning.PACLearning.growthFunction_le_add_one_pow hC A.card
    _ ≤ (m + 1) ^ vcDim G := Nat.pow_le_pow_left (Nat.add_le_add_right hA 1) _

/-- **Lemma 2.2** (Sauer–Shelah–Perles lemma, `sauer_shelah_lemma`, `main.tex:337-339`):
for every graph `G` of VC-dimension `d` and every `m ≥ 1`, `\pi_G(m) ≤ 2^d m^d = O(m^d)`. -/
theorem sauer_shelah_lemma [Fintype V] (G : SimpleGraph V) {m : ℕ} (hm : 1 ≤ m) :
    neighborhoodComplexity G m ≤ 2 ^ vcDim G * m ^ vcDim G := by
  calc neighborhoodComplexity G m
      ≤ (m + 1) ^ vcDim G := neighborhoodComplexity_le_add_one_pow G m
    _ ≤ (2 * m) ^ vcDim G := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ vcDim G * m ^ vcDim G := Nat.mul_pow 2 m (vcDim G)

end SauerShelah

/-! ### 2. Linear Neighbourhood Complexity from Radius-2 Merge-Width (Theorem 2.3) -/

section NbdComplexity

variable {V : Type*}

/-- If `IsContractionStep P Q` merges `X, Y ∈ P` and the `A`-restriction strictly loses parts,
then both `X ∩ A` and `Y ∩ A` are nonempty. -/
private theorem contractionStep_both_inter_nonempty [Fintype V] [DecidableEq V]
    {P Q : Finset (Finset V)} {X Y A : Finset V} (hP : IsFinsetPartition P)
    (hXP : X ∈ P) (hYP : Y ∈ P) (hXY : X ≠ Y)
    (hQ : ∀ Z, Z ∈ Q ↔ Z = X ∪ Y ∨ Z ∈ P ∧ Z ≠ X ∧ Z ≠ Y)
    (hlt : (partitionRestriction Q A).card < (partitionRestriction P A).card) :
    (X ∩ A).Nonempty ∧ (Y ∩ A).Nonempty := by
  have hQpart : IsFinsetPartition Q := (hP.of_isContractionStep ⟨X, hXP, Y, hYP, hXY, hQ⟩).1
  rw [card_partitionRestriction_eq_card_filter hQpart.2.1,
    card_partitionRestriction_eq_card_filter hP.2.1] at hlt
  have hnot_one : ∀ U W : Finset V, U ∈ P → W ∈ P → U ≠ W →
      (∀ Z, Z ∈ Q ↔ Z = U ∪ W ∨ Z ∈ P ∧ Z ≠ U ∧ Z ≠ W) →
      ¬ (U ∩ A).Nonempty →
      (P.filter fun B ↦ (B ∩ A).Nonempty).card ≤ (Q.filter fun B ↦ (B ∩ A).Nonempty).card := by
    intro U W hUP hWP hUW hQ' hUemp
    refine Finset.card_le_card_of_injOn (fun B ↦ if B = W then U ∪ W else B) ?_ ?_
    · intro B hB
      obtain ⟨hBP, hBA⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hB)
      have hBU : B ≠ U := fun h ↦ hUemp (h ▸ hBA)
      rw [Finset.mem_coe, Finset.mem_filter]
      by_cases hBW : B = W
      · subst hBW
        simp only [↓reduceIte]
        refine ⟨(hQ' _).mpr (Or.inl rfl), ?_⟩
        obtain ⟨a, ha⟩ := hBA
        exact ⟨a, Finset.mem_inter.mpr
          ⟨Finset.mem_union_right U (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩⟩
      · simp only [hBW, ↓reduceIte]
        exact ⟨(hQ' _).mpr (Or.inr ⟨hBP, hBU, hBW⟩), hBA⟩
    · intro B₁ hB₁ B₂ hB₂ hEq
      obtain ⟨hB₁P, hB₁A⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hB₁)
      obtain ⟨hB₂P, hB₂A⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hB₂)
      have hB₁U : B₁ ≠ U := fun h ↦ hUemp (h ▸ hB₁A)
      have hB₂U : B₂ ≠ U := fun h ↦ hUemp (h ▸ hB₂A)
      by_cases h1 : B₁ = W <;> by_cases h2 : B₂ = W
      · exact h1.trans h2.symm
      · simp only [h1, h2, ↓reduceIte] at hEq
        have hdisj : Disjoint W B₂ := hP.2.1 hWP hB₂P (Ne.symm h2)
        have hdisjU : Disjoint U B₂ := hP.2.1 hUP hB₂P (Ne.symm hB₂U)
        obtain ⟨x, hx⟩ := hP.1 B₂ hB₂P
        have hx' : x ∈ U ∪ W := hEq.symm ▸ hx
        rcases Finset.mem_union.mp hx' with hxU | hxW
        · exact absurd hx (Finset.disjoint_left.mp hdisjU hxU)
        · exact absurd hx (Finset.disjoint_left.mp hdisj hxW)
      · simp only [h1, h2, ↓reduceIte] at hEq
        have hdisj : Disjoint W B₁ := hP.2.1 hWP hB₁P (Ne.symm h1)
        have hdisjU : Disjoint U B₁ := hP.2.1 hUP hB₁P (Ne.symm hB₁U)
        obtain ⟨x, hx⟩ := hP.1 B₁ hB₁P
        have hx' : x ∈ U ∪ W := hEq ▸ hx
        rcases Finset.mem_union.mp hx' with hxU | hxW
        · exact absurd hx (Finset.disjoint_left.mp hdisjU hxU)
        · exact absurd hx (Finset.disjoint_left.mp hdisj hxW)
      · simpa [h1, h2] using hEq
  constructor
  · by_contra hX
    exact (hnot_one X Y hXP hYP hXY hQ hX).not_gt hlt
  · by_contra hY
    have hQswap : ∀ Z, Z ∈ Q ↔ Z = Y ∪ X ∨ Z ∈ P ∧ Z ≠ Y ∧ Z ≠ X := by
      intro Z; rw [hQ, Finset.union_comm]; tauto
    exact (hnot_one Y X hYP hXP hXY.symm hQswap hY).not_gt hlt

/-- **Theorem 2.3** (`thm:nbd_complexity`, Bonamy–Geniet, `main.tex:344-347`):
any finite graph `G` with `\mw_2(G) ≤ k` satisfies `\pi_G(m) ≤ k · 2^{k+2} · m` for all `m ≥ 1`. -/
theorem neighborhoodComplexity_le_of_mergeWidth_two [Fintype V] {G : SimpleGraph V} {k m : ℕ}
    (hm : 1 ≤ m) (hG : mergeWidth G 2 ≤ k) :
    neighborhoodComplexity G m ≤ k * 2 ^ (k + 2) * m := by
  classical
  by_cases hV : IsEmpty V
  · rw [neighborhoodComplexity_le_iff]
    intro A _
    have htr : openNeighborhoodTrace G A = ∅ := by
      ext T
      simp only [Finset.notMem_empty, iff_false]
      intro hT
      obtain ⟨v, _⟩ := mem_openNeighborhoodTrace.mp hT
      exact hV.false v
    simp [htr]
  have : Nonempty V := not_isEmpty_iff.mp hV
  have hk1 : 1 ≤ k := (one_le_mergeWidth G 2).trans hG
  rw [neighborhoodComplexity_le_iff]
  intro A hAm
  by_cases hAemp : A = ∅
  · subst hAemp
    have h2 : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by norm_num)
    calc (openNeighborhoodTrace G ∅).card
        ≤ 1 := by
          have := openNeighborhoodTrace_subset_powerset G (∅ : Finset V)
          simpa using Finset.card_le_card this
      _ = 1 * 1 * 1 := by norm_num
      _ ≤ k * 2 ^ (k + 2) * m := by gcongr
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAemp
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr hAne
  obtain ⟨seq0, hseq0, hw0⟩ := hasMergeWidthLe_iff.mp (mergeWidth_le_iff.mp hG)
  obtain ⟨seq, hmax, hw⟩ := exists_isMaximalMergeSeq_of_isMergeSeq hseq0 2
  have hwk : mergeSeqRadiusWidth seq 2 ≤ k := hw.trans hw0
  obtain ⟨⟨hne, hhd, hlast, hall, htrans⟩, hsteps⟩ := hmax
  by_cases hlen1 : seq.length = 1
  · have hEq : (singletonPartition (V := V)) = coarsePartition (V := V) := by
      rw [← hhd, ← hlast, List.head_eq_getElem_zero hne, List.getLast_eq_getElem hne]
      congr 2; omega
    have hV1 : Fintype.card V ≤ 1 := by
      have hcard : (singletonPartition (V := V)).card = (coarsePartition (V := V)).card :=
        congrArg Finset.card hEq
      rw [card_singletonPartition, coarsePartition_eq_singleton, Finset.card_singleton] at hcard
      omega
    have hA1 : A.card ≤ 1 := (Finset.card_le_univ A).trans hV1
    have h2 : 4 ≤ 2 ^ (k + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (openNeighborhoodTrace G A).card
        ≤ 2 ^ A.card := by
          simpa [Finset.card_powerset] using
            Finset.card_le_card (openNeighborhoodTrace_subset_powerset G A)
      _ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hA1
      _ ≤ 1 * 4 * 1 := by norm_num
      _ ≤ k * 2 ^ (k + 2) * m := by gcongr
  have hlen2 : 2 ≤ seq.length := by
    have := List.length_pos_of_ne_nil hne; omega
  have hwstep : ∀ t (ht : t + 1 < seq.length), pairRadiusWidth seq[t].1 seq[t + 1].2 2 ≤ k :=
    (mergeSeqRadiusWidth_le_iff_of_two_le hlen2).mp hwk
  -- Partition traces into trivial ({∅, A}), internal (from v ∈ A), and proper external traces.
  let 𝒯_triv : Finset (Finset V) := {∅, A}
  let 𝒯_int : Finset (Finset V) := A.image fun v ↦ A.filter (G.Adj v)
  let 𝒯_ext : Finset (Finset V) :=
    (openNeighborhoodTrace G A).filter fun T ↦
      T ≠ ∅ ∧ T ≠ A ∧ ∃ v : V, v ∉ A ∧ T = A.filter (G.Adj v)
  have hcov : openNeighborhoodTrace G A ⊆ 𝒯_triv ∪ (𝒯_int ∪ 𝒯_ext) := by
    intro T hT
    by_cases h0 : T = ∅
    · exact Finset.mem_union_left _ (by simp [𝒯_triv, h0])
    by_cases hfull : T = A
    · exact Finset.mem_union_left _ (by simp [𝒯_triv, hfull])
    obtain ⟨v, hv⟩ := mem_openNeighborhoodTrace.mp hT
    have hTeq : T = A.filter (G.Adj v) := by
      ext a; simpa [Finset.mem_filter] using hv a
    by_cases hvA : v ∈ A
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hvA, hTeq.symm⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, h0, hfull, v, hvA, hTeq⟩))
  -- Active merge steps where `|P_t|_A|` strictly drops.
  let f : ℕ → ℕ := fun t ↦
    if ht : t < seq.length then (partitionRestriction seq[t].1 A).card else 0
  let M : Finset ℕ := (Finset.range (seq.length - 1)).filter fun t ↦ f (t + 1) < f t
  have hf_anti : ∀ t, t + 1 < seq.length → f (t + 1) ≤ f t := by
    intro t ht
    simp only [f, ht, show t < seq.length by omega, ↓reduceDIte]
    exact card_partitionRestriction_le_of_refines
      (hall seq[t] (List.getElem_mem _)).1
      (hall seq[t + 1] (List.getElem_mem _)).1 (htrans t ht).1 A
  have hM_card : M.card ≤ A.card - 1 := by
    have hsum_le : M.card ≤ ∑ t ∈ Finset.range (seq.length - 1), (f t - f (t + 1)) := by
      calc M.card = ∑ _t ∈ M, 1 := by simp
        _ ≤ ∑ t ∈ M, (f t - f (t + 1)) :=
            Finset.sum_le_sum fun t ht ↦ by
              have hlt := (Finset.mem_filter.mp ht).2; omega
        _ ≤ ∑ t ∈ Finset.range (seq.length - 1), (f t - f (t + 1)) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have htele : ∀ n : ℕ, n ≤ seq.length - 1 →
        ∑ t ∈ Finset.range n, (f t - f (t + 1)) = f 0 - f n := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        rw [Finset.sum_range_succ, ih (by omega)]
        have h1 : f (j + 1) ≤ f j := hf_anti j (by omega)
        have h2 : f j ≤ f 0 := by
          clear ih h1 hsum_le
          induction j with
          | zero => exact le_rfl
          | succ r ihr => exact (hf_anti r (by omega)).trans (ihr (by omega))
        omega
    have hf0 : f 0 = A.card := by
      simp only [f, show 0 < seq.length by omega, ↓reduceDIte]
      have h0eq : seq[0].1 = singletonPartition := by
        rw [← List.head_eq_getElem_zero hne]; exact hhd
      rw [h0eq, card_partitionRestriction_eq_card_filter
        isFinsetPartition_singletonPartition.2.1]
      have hfilt : (singletonPartition.filter fun B : Finset V ↦ (B ∩ A).Nonempty) =
          A.image (fun v ↦ ({v} : Finset V)) := by
        ext B
        simp only [Finset.mem_filter, mem_singletonPartition, Finset.mem_image]
        constructor
        · rintro ⟨⟨v, rfl⟩, ⟨x, hx⟩⟩
          rw [Finset.mem_inter, Finset.mem_singleton] at hx
          exact ⟨v, hx.1 ▸ hx.2, rfl⟩
        · rintro ⟨v, hvA, rfl⟩
          exact ⟨⟨v, rfl⟩, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hvA⟩⟩⟩
      rw [hfilt, Finset.card_image_of_injective _ Finset.singleton_injective]
    have hflast : f (seq.length - 1) = 1 := by
      simp only [f, show seq.length - 1 < seq.length by omega, ↓reduceDIte]
      have hleq : seq[seq.length - 1].1 = coarsePartition := by
        rw [← List.getLast_eq_getElem hne]; exact hlast
      rw [hleq, card_partitionRestriction_eq_card_filter
        isFinsetPartition_coarsePartition.2.1, coarsePartition_eq_singleton]
      simp only [Finset.filter_singleton, Finset.univ_inter, hAne, ↓reduceIte,
        Finset.card_singleton]
    have := htele (seq.length - 1) le_rfl
    omega
  -- For each active step `t ∈ M`, pick the merged parts `X_t, Y_t` and fixed reps `a₁, a₂ ∈ A`.
  have hM_lt : ∀ t ∈ M, t + 1 < seq.length := fun t ht ↦ by
    have := Finset.mem_range.mp (Finset.mem_filter.mp ht).1; omega
  have hM_parts : ∀ t (ht : t ∈ M), ∃ X Y : Finset V, ∃ a₁ a₂ : V,
      X ∈ (seq[t]'(Nat.lt_of_succ_lt (hM_lt t ht))).1 ∧
      Y ∈ (seq[t]'(Nat.lt_of_succ_lt (hM_lt t ht))).1 ∧
      X ≠ Y ∧
      (∀ Z, Z ∈ (seq[t + 1]'(hM_lt t ht)).1 ↔ Z = X ∪ Y ∨
        Z ∈ (seq[t]'(Nat.lt_of_succ_lt (hM_lt t ht))).1 ∧ Z ≠ X ∧ Z ≠ Y) ∧
      a₁ ∈ X ∩ A ∧ a₂ ∈ Y ∩ A := by
    intro t ht
    have h1 := hM_lt t ht
    have h0 := Nat.lt_of_succ_lt h1
    have hlt := (Finset.mem_filter.mp ht).2
    simp only [f, h1, h0, ↓reduceDIte] at hlt
    obtain ⟨X, hXP, Y, hYP, hXY, hQ⟩ := hsteps t h1
    obtain ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ := contractionStep_both_inter_nonempty
      (hall seq[t] (List.getElem_mem h0)).1 hXP hYP hXY hQ hlt
    exact ⟨X, Y, a₁, a₂, hXP, hYP, hXY, hQ, ha₁, ha₂⟩
  choose Xm Ym a1m a2m hXm hYm hXYm hQm ha1m ha2m using hM_parts
  -- Define the near-parts family at `(t, b)` for `t ∈ M, b : Bool`.
  let anchor (t : ℕ) (ht : t ∈ M) (b : Bool) : V := if b then a2m t ht else a1m t ht
  let near (t : ℕ) (ht : t ∈ M) (b : Bool) : Finset (Finset V) :=
    (seq[t]'(Nat.lt_of_succ_lt (hM_lt t ht))).1.filter
      fun B ↦ (B ∩ metricBallFinset (seq[t + 1]'(hM_lt t ht)).2 (anchor t ht b) 2).Nonempty
  have hnear_card : ∀ t (ht : t ∈ M) (b : Bool), (near t ht b).card ≤ k := by
    intro t ht b
    have h1 := hM_lt t ht
    have hPt := (hall seq[t] (List.getElem_mem (Nat.lt_of_succ_lt h1))).1
    rw [← card_partitionRestriction_eq_card_filter hPt.2.1]
    exact pairRadiusWidth_le_iff.mp (hwstep t h1) (anchor t ht b)
  -- Build the finite encoding codomain of size `≤ (A.card - 1) * (2 * k * 2^k)`.
  let codomain : Finset (ℕ × Bool × Finset V × Finset (Finset V)) :=
    M.attach.biUnion fun ⟨t, ht⟩ ↦
      (Finset.univ : Finset Bool).biUnion fun b ↦
        (near t ht b).biUnion fun Pv ↦
          (near t ht b).powerset.image fun S ↦ (t, b, Pv, S)
  have hcod_card : codomain.card ≤ (A.card - 1) * (2 * k * 2 ^ k) := by
    calc codomain.card
        ≤ ∑ x ∈ M.attach,
            ((Finset.univ : Finset Bool).biUnion fun b ↦
              (near x.1 x.2 b).biUnion fun Pv ↦
                (near x.1 x.2 b).powerset.image fun S ↦ (x.1, b, Pv, S)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ M.attach, (2 * k * 2 ^ k) := by
          refine Finset.sum_le_sum fun ⟨t, ht⟩ _ ↦ ?_
          calc ((Finset.univ : Finset Bool).biUnion fun b ↦ _).card
              ≤ ∑ b : Bool,
                  ((near t ht b).biUnion fun Pv ↦
                    (near t ht b).powerset.image fun S ↦ (t, b, Pv, S)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _b : Bool, (k * 2 ^ k) := by
                refine Finset.sum_le_sum fun b _ ↦ ?_
                calc ((near t ht b).biUnion fun Pv ↦ _).card
                    ≤ ∑ Pv ∈ near t ht b,
                        ((near t ht b).powerset.image fun S ↦ (t, b, Pv, S)).card :=
                      Finset.card_biUnion_le
                  _ ≤ ∑ _Pv ∈ near t ht b, 2 ^ k := by
                      refine Finset.sum_le_sum fun Pv _ ↦ ?_
                      calc ((near t ht b).powerset.image _).card
                          ≤ (near t ht b).powerset.card := Finset.card_image_le
                        _ = 2 ^ (near t ht b).card := Finset.card_powerset _
                        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (hnear_card t ht b)
                  _ = (near t ht b).card * 2 ^ k := by simp
                  _ ≤ k * 2 ^ k := Nat.mul_le_mul_right _ (hnear_card t ht b)
            _ = 2 * k * 2 ^ k := by simp [mul_assoc]
      _ = M.card * (2 * k * 2 ^ k) := by simp
      _ ≤ (A.card - 1) * (2 * k * 2 ^ k) := Nat.mul_le_mul_right _ hM_card
  -- Every proper external trace `T ∈ 𝒯_ext` admits a faithful encoding into `codomain`.
  let IsPure (P : Finset (Finset V)) (T : Finset V) : Prop :=
    ∀ B ∈ P, B ∩ A ⊆ T ∨ Disjoint (B ∩ A) T
  have henc : ∀ T ∈ 𝒯_ext,
      ∃ code ∈ codomain, ∃ (t : ℕ) (ht : t ∈ M) (b : Bool) (Pv : Finset V)
        (S : Finset (Finset V)) (v : V),
        code = (t, b, Pv, S) ∧
        v ∉ A ∧ T = A.filter (G.Adj v) ∧
        IsPure (seq[t]'(Nat.lt_of_succ_lt (hM_lt t ht))).1 T ∧
        v ∈ Pv ∧ Pv ∈ near t ht b ∧
        (seq[t + 1]'(hM_lt t ht)).2.Adj v (anchor t ht b) ∧
        S = (near t ht b).filter fun B ↦ (B ∩ A).Nonempty ∧ B ∩ A ⊆ T := by
    intro T hT
    obtain ⟨hTmem, hTne, hTneA, v, hvA, hTeq⟩ := Finset.mem_filter.mp hT
    have hTA : T ⊆ A := Finset.mem_powerset.mp (openNeighborhoodTrace_subset_powerset G A hTmem)
    let pureIdx : Finset ℕ := (Finset.range seq.length).filter fun t ↦
      if ht : t < seq.length then IsPure seq[t].1 T else False
    have h0pure : 0 ∈ pureIdx := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      simp only [show 0 < seq.length by omega, ↓reduceDIte]
      have h0eq : seq[0].1 = singletonPartition := by
        rw [← List.head_eq_getElem_zero hne]; exact hhd
      rw [h0eq]
      intro B hB
      obtain ⟨u, rfl⟩ := mem_singletonPartition.mp hB
      by_cases hu : u ∈ T
      · left; intro x hx
        have hxu : x = u := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
        exact hxu ▸ hu
      · right; rw [Finset.disjoint_left]
        intro x hx hxT
        have hxu : x = u := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
        exact hu (hxu ▸ hxT)
    let t := pureIdx.max' ⟨0, h0pure⟩
    have ht_mem : t ∈ pureIdx := Finset.max'_mem pureIdx ⟨0, h0pure⟩
    have ht_lt : t < seq.length := Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1
    have ht_pure : IsPure seq[t].1 T := by
      have h := (Finset.mem_filter.mp ht_mem).2
      simpa [ht_lt] using h
    have ht_not_last : t ≠ seq.length - 1 := by
      intro hlast_t
      have hleq : seq[t].1 = coarsePartition := by
        rw [← hlast, List.getLast_eq_getElem hne]
        congr 2
      have huniv : (Finset.univ : Finset V) ∈ seq[t].1 := by
        simp [hleq, coarsePartition_eq_singleton]
      rcases ht_pure Finset.univ huniv with hsub | hdisj
      · simp only [Finset.univ_inter] at hsub
        exact hTneA (Finset.Subset.antisymm hTA hsub)
      · simp only [Finset.univ_inter] at hdisj
        obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hTne
        exact Finset.disjoint_left.mp hdisj (hTA hu) hu
    have ht1_lt : t + 1 < seq.length := by omega
    have ht1_not_pure : ¬ IsPure seq[t + 1].1 T := by
      intro hp
      have hmem : t + 1 ∈ pureIdx :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht1_lt, by simpa [ht1_lt] using hp⟩
      have hle : t + 1 ≤ t := Finset.le_max' pureIdx (t + 1) hmem
      omega
    obtain ⟨X, hXP, Y, hYP, hXY, hQ⟩ := hsteps t ht1_lt
    have hXY_not_pure : ¬ ((X ∪ Y) ∩ A ⊆ T ∨ Disjoint ((X ∪ Y) ∩ A) T) := by
      intro hXYp
      apply ht1_not_pure
      intro B hB
      rcases (hQ B).mp hB with rfl | ⟨hBP, _, _⟩
      · exact hXYp
      · exact ht_pure B hBP
    have hX_ne : (X ∩ A).Nonempty := by
      by_contra hXe
      have hX0 : X ∩ A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXe
      have hunion : (X ∪ Y) ∩ A = Y ∩ A := by
        rw [Finset.union_inter_distrib_right, hX0, Finset.empty_union]
      rw [hunion] at hXY_not_pure
      exact hXY_not_pure (ht_pure Y hYP)
    have hY_ne : (Y ∩ A).Nonempty := by
      by_contra hYe
      have hY0 : Y ∩ A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hYe
      have hunion : (X ∪ Y) ∩ A = X ∩ A := by
        rw [Finset.union_inter_distrib_right, hY0, Finset.union_empty]
      rw [hunion] at hXY_not_pure
      exact hXY_not_pure (ht_pure X hXP)
    have htM : t ∈ M := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      simp only [f, ht1_lt, ht_lt, ↓reduceDIte]
      have hPt := (hall seq[t] (List.getElem_mem ht_lt)).1
      have hPt1 := (hall seq[t + 1] (List.getElem_mem ht1_lt)).1
      rw [card_partitionRestriction_eq_card_filter hPt1.2.1,
        card_partitionRestriction_eq_card_filter hPt.2.1]
      let P' := seq[t].1.filter fun B ↦ (B ∩ A).Nonempty
      let Q' := seq[t + 1].1.filter fun B ↦ (B ∩ A).Nonempty
      have hQ'eq : Q' = insert (X ∪ Y) ((P'.erase X).erase Y) := by
        ext B
        simp only [Q', P', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, hQ B]
        constructor
        · rintro ⟨rfl | ⟨hBP, hBX, hBY⟩, hBA⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hBY, hBX, hBP, hBA⟩
        · rintro (rfl | ⟨hBY, hBX, hBP, hBA⟩)
          · refine ⟨Or.inl rfl, ?_⟩
            obtain ⟨a, ha⟩ := hX_ne
            exact ⟨a, Finset.mem_inter.mpr
              ⟨Finset.mem_union_left Y (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩⟩
          · exact ⟨Or.inr ⟨hBP, hBX, hBY⟩, hBA⟩
      have hXP' : X ∈ P' := Finset.mem_filter.mpr ⟨hXP, hX_ne⟩
      have hYP' : Y ∈ P' := Finset.mem_filter.mpr ⟨hYP, hY_ne⟩
      have hXYnot : X ∪ Y ∉ (P'.erase X).erase Y := by
        intro hmem
        have hmemP := (Finset.mem_filter.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).2).1
        have hneX := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
        have hdisj := hPt.2.1 hXP hmemP (Ne.symm hneX)
        obtain ⟨u, hu⟩ := hPt.1 X hXP
        exact Finset.disjoint_left.mp hdisj hu (Finset.mem_union_left Y hu)
      have hcard_Q' : Q'.card = ((P'.erase X).erase Y).card + 1 := by
        rw [hQ'eq, Finset.card_insert_of_notMem hXYnot]
      have hY_in : Y ∈ P'.erase X := Finset.mem_erase.mpr ⟨hXY.symm, hYP'⟩
      have hcard1 : ((P'.erase X).erase Y).card + 1 = (P'.erase X).card :=
        Finset.card_erase_add_one hY_in
      have hcard2 : (P'.erase X).card + 1 = P'.card := Finset.card_erase_add_one hXP'
      exact show Q'.card < P'.card by omega
    have hpair_eq : (Xm t htM = X ∧ Ym t htM = Y) ∨ (Xm t htM = Y ∧ Ym t htM = X) := by
      have hXm_not : Xm t htM ∉ seq[t + 1].1 := by
        intro hXQ
        rcases (hQm t htM _).mp hXQ with hEq | ⟨_, hneX, _⟩
        · have hsub : Ym t htM ⊆ Xm t htM := by rw [hEq]; exact Finset.subset_union_right
          obtain ⟨u, hu⟩ := (hall seq[t] (List.getElem_mem ht_lt)).1.1 _ (hYm t htM)
          exact Finset.disjoint_left.mp
            ((hall seq[t] (List.getElem_mem ht_lt)).1.2.1 (hXm t htM) (hYm t htM) (hXYm t htM))
            (hsub hu) hu
        · exact hneX rfl
      have hYm_not : Ym t htM ∉ seq[t + 1].1 := by
        intro hYQ
        rcases (hQm t htM _).mp hYQ with hEq | ⟨_, _, hneY⟩
        · have hsub : Xm t htM ⊆ Ym t htM := by rw [hEq]; exact Finset.subset_union_left
          obtain ⟨u, hu⟩ := (hall seq[t] (List.getElem_mem ht_lt)).1.1 _ (hXm t htM)
          exact Finset.disjoint_left.mp
            ((hall seq[t] (List.getElem_mem ht_lt)).1.2.1 (hXm t htM) (hYm t htM) (hXYm t htM))
            hu (hsub hu)
        · exact hneY rfl
      by_cases h1 : Xm t htM = X
      · left; refine ⟨h1, ?_⟩
        by_contra h2
        have hmem : Ym t htM ∈ seq[t + 1].1 :=
          (hQ _).mpr (Or.inr ⟨hYm t htM, h1 ▸ (hXYm t htM).symm, h2⟩)
        exact hYm_not hmem
      · by_cases h2 : Xm t htM = Y
        · right; refine ⟨h2, ?_⟩
          by_contra h3
          have hmem : Ym t htM ∈ seq[t + 1].1 :=
            (hQ _).mpr (Or.inr ⟨hYm t htM, h3, h2 ▸ (hXYm t htM).symm⟩)
          exact hYm_not hmem
        · exact absurd ((hQ _).mpr (Or.inr ⟨hXm t htM, h1, h2⟩)) hXm_not
    have hdisagree : ¬ (G.Adj v (a1m t htM) ↔ G.Adj v (a2m t htM)) := by
      have ha1_in : a1m t htM ∈ Xm t htM ∩ A := ha1m t htM
      have ha2_in : a2m t htM ∈ Ym t htM ∩ A := ha2m t htM
      have hXYm_not_pure : ¬ ((Xm t htM ∪ Ym t htM) ∩ A ⊆ T ∨
          Disjoint ((Xm t htM ∪ Ym t htM) ∩ A) T) := by
        rcases hpair_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [h1, h2]
        · rwa [h1, h2, Finset.union_comm]
      have hp1 := ht_pure (Xm t htM) (hXm t htM)
      have hp2 := ht_pure (Ym t htM) (hYm t htM)
      rcases hp1 with h1sub | h1disj <;> rcases hp2 with h2sub | h2disj
      · have hsub' : (Xm t htM ∪ Ym t htM) ∩ A ⊆ T := by
          rw [Finset.union_inter_distrib_right]
          exact Finset.union_subset h1sub h2sub
        exact absurd (Or.inl hsub') hXYm_not_pure
      · intro hiff
        have h1T : a1m t htM ∈ T := h1sub ha1_in
        have h1adj : G.Adj v (a1m t htM) := (Finset.mem_filter.mp (hTeq ▸ h1T)).2
        have h2adj : G.Adj v (a2m t htM) := hiff.mp h1adj
        have h2T : a2m t htM ∈ T := hTeq ▸ Finset.mem_filter.mpr
          ⟨(Finset.mem_inter.mp ha2_in).2, h2adj⟩
        exact Finset.disjoint_left.mp h2disj ha2_in h2T
      · intro hiff
        have h2T : a2m t htM ∈ T := h2sub ha2_in
        have h2adj : G.Adj v (a2m t htM) := (Finset.mem_filter.mp (hTeq ▸ h2T)).2
        have h1adj : G.Adj v (a1m t htM) := hiff.mpr h2adj
        have h1T : a1m t htM ∈ T := hTeq ▸ Finset.mem_filter.mpr
          ⟨(Finset.mem_inter.mp ha1_in).2, h1adj⟩
        exact Finset.disjoint_left.mp h1disj ha1_in h1T
      · have hdisj' : Disjoint ((Xm t htM ∪ Ym t htM) ∩ A) T := by
          rw [Finset.union_inter_distrib_right]
          exact Finset.disjoint_union_left.mpr ⟨h1disj, h2disj⟩
        exact absurd (Or.inr hdisj') hXYm_not_pure
    have hRadj_or : seq[t + 1].2.Adj v (a1m t htM) ∨ seq[t + 1].2.Adj v (a2m t htM) := by
      by_contra hneither
      push Not at hneither
      obtain ⟨Pv', hPv', hvPv'⟩ := Finset.mem_biUnion.mp
        ((hall seq[t + 1] (List.getElem_mem ht1_lt)).1.2.2.symm ▸ Finset.mem_univ v)
      have hMpart : Xm t htM ∪ Ym t htM ∈ seq[t + 1].1 := (hQm t htM _).mpr (Or.inl rfl)
      have ha1M : a1m t htM ∈ Xm t htM ∪ Ym t htM :=
        Finset.mem_union_left _ (Finset.mem_inter.mp (ha1m t htM)).1
      have ha2M : a2m t htM ∈ Xm t htM ∪ Ym t htM :=
        Finset.mem_union_right _ (Finset.mem_inter.mp (ha2m t htM)).1
      have hne1 : v ≠ a1m t htM := fun h ↦ hvA (h ▸ (Finset.mem_inter.mp (ha1m t htM)).2)
      have hne2 : v ≠ a2m t htM := fun h ↦ hvA (h ▸ (Finset.mem_inter.mp (ha2m t htM)).2)
      exact hdisagree ((hall seq[t + 1] (List.getElem_mem ht1_lt)).2
        Pv' hPv' (Xm t htM ∪ Ym t htM) hMpart v hvPv' (a1m t htM) ha1M
        v hvPv' (a2m t htM) ha2M hne1 hne2 hneither.1 hneither.2)
    have hchoose_b : ∃ b : Bool, seq[t + 1].2.Adj v (anchor t htM b) := by
      rcases hRadj_or with h1 | h2
      · exact ⟨false, by simpa [anchor] using h1⟩
      · exact ⟨true, by simpa [anchor] using h2⟩
    obtain ⟨b, hvb⟩ := hchoose_b
    obtain ⟨Pv, hPv, hvPv⟩ := Finset.mem_biUnion.mp
      ((hall seq[t] (List.getElem_mem ht_lt)).1.2.2.symm ▸ Finset.mem_univ v)
    have hPv_near : Pv ∈ near t htM b := by
      refine Finset.mem_filter.mpr ⟨hPv, ⟨v, Finset.mem_inter.mpr ⟨hvPv, ?_⟩⟩⟩
      rw [mem_metricBallFinset]
      calc seq[t + 1].2.edist (anchor t htM b) v
          ≤ 1 := SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hvb.symm)
        _ ≤ (2 : ℕ) := by norm_num
    let S := (near t htM b).filter fun B ↦ (B ∩ A).Nonempty ∧ B ∩ A ⊆ T
    have hS_pow : S ∈ (near t htM b).powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have hcode_mem : (t, b, Pv, S) ∈ codomain := by
      simp only [codomain, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_univ,
        Finset.mem_image, Subtype.exists]
      exact ⟨t, htM, b, Pv, hPv_near, S, hS_pow, rfl⟩
    exact ⟨(t, b, Pv, S), hcode_mem, t, htM, b, Pv, S, v, rfl, hvA, hTeq, ht_pure, hvPv,
      hPv_near, hvb, rfl⟩
  choose code hcode_mem ct cht cb cPv cS cv hcode_eq hcvA hcTeq hcpure hcvPv hcPv_near hcvb hcS
    using henc
  have h𝒯_ext_card : 𝒯_ext.card ≤ codomain.card := by
    refine Finset.card_le_card_of_injOn (fun T ↦ if h : T ∈ 𝒯_ext then code T h else
      (0, false, ∅, ∅)) ?_ ?_
    · intro T hT
      have hT' := Finset.mem_coe.mp hT
      simp only [Finset.mem_coe, hT', ↓reduceDIte]
      exact hcode_mem T hT'
    · intro T₁ hT₁ T₂ hT₂ hEq
      have h1 := Finset.mem_coe.mp hT₁
      have h2 := Finset.mem_coe.mp hT₂
      simp only [h1, h2, ↓reduceDIte] at hEq
      rw [hcode_eq T₁ h1, hcode_eq T₂ h2] at hEq
      have htEq : ct T₁ h1 = ct T₂ h2 := congrArg Prod.fst hEq
      have hbEq : cb T₁ h1 = cb T₂ h2 := congrArg (fun p ↦ p.2.1) hEq
      have hPvEq : cPv T₁ h1 = cPv T₂ h2 := congrArg (fun p ↦ p.2.2.1) hEq
      have hSEq : cS T₁ h1 = cS T₂ h2 := congrArg (fun p ↦ p.2.2.2) hEq
      have hTA₁ : T₁ ⊆ A := Finset.mem_powerset.mp
        (openNeighborhoodTrace_subset_powerset G A (Finset.mem_filter.mp h1).1)
      have hTA₂ : T₂ ⊆ A := Finset.mem_powerset.mp
        (openNeighborhoodTrace_subset_powerset G A (Finset.mem_filter.mp h2).1)
      let t := ct T₁ h1
      have htM : t ∈ M := cht T₁ h1
      have ht1_lt : t + 1 < seq.length := hM_lt t htM
      have ht_lt : t < seq.length := Nat.lt_of_succ_lt ht1_lt
      let b := cb T₁ h1
      let Pv := cPv T₁ h1
      let v₁ := cv T₁ h1
      let v₂ := cv T₂ h2
      have hv₁_Pv : v₁ ∈ Pv := hcvPv T₁ h1
      have hv₂_Pv : v₂ ∈ Pv := by
        change cv T₂ h2 ∈ cPv T₁ h1; rw [hPvEq]; exact hcvPv T₂ h2
      have hPv_mem : Pv ∈ seq[t].1 := (Finset.mem_filter.mp (hcPv_near T₁ h1)).1
      have hanch_congr : ∀ {t₁ t₂} (h₁ : t₁ ∈ M) (h₂ : t₂ ∈ M) {b₁ b₂},
          t₁ = t₂ → b₁ = b₂ → anchor t₁ h₁ b₁ = anchor t₂ h₂ b₂ := by
        rintro t' _ h₁ h₂ b' _ rfl rfl; rfl
      have hnear_congr : ∀ {t₁ t₂} (h₁ : t₁ ∈ M) (h₂ : t₂ ∈ M) {b₁ b₂},
          t₁ = t₂ → b₁ = b₂ → near t₁ h₁ b₁ = near t₂ h₂ b₂ := by
        rintro t' _ h₁ h₂ b' _ rfl rfl; rfl
      have hv₁_b : seq[t + 1].2.Adj v₁ (anchor t htM b) := hcvb T₁ h1
      have hv₂_b : seq[t + 1].2.Adj v₂ (anchor t htM b) := by
        have h := hcvb T₂ h2
        have hanch : anchor (ct T₂ h2) (cht T₂ h2) (cb T₂ h2) = anchor t htM b :=
          hanch_congr (cht T₂ h2) htM htEq.symm hbEq.symm
        have hgraph : seq[ct T₂ h2 + 1]'(hM_lt _ (cht T₂ h2)) = seq[t + 1]'ht1_lt := by
          congr 1; exact congrArg (· + 1) htEq.symm
        rw [hanch, hgraph] at h
        exact h
      have hpure₁ : IsPure seq[t].1 T₁ := hcpure T₁ h1
      have hpure₂ : IsPure seq[t].1 T₂ := by
        have h := hcpure T₂ h2
        have hseqEq : seq[ct T₂ h2]'(Nat.lt_of_succ_lt (hM_lt _ (cht T₂ h2))) = seq[t]'ht_lt := by
          congr 1; exact htEq.symm
        rwa [hseqEq] at h
      have hS₁ : cS T₁ h1 = (near t htM b).filter fun B ↦ (B ∩ A).Nonempty ∧ B ∩ A ⊆ T₁ :=
        hcS T₁ h1
      have hS₂ : cS T₁ h1 = (near t htM b).filter fun B ↦ (B ∩ A).Nonempty ∧ B ∩ A ⊆ T₂ := by
        rw [hSEq]
        have h := hcS T₂ h2
        have hnearEq : near (ct T₂ h2) (cht T₂ h2) (cb T₂ h2) = near t htM b :=
          hnear_congr (cht T₂ h2) htM htEq.symm hbEq.symm
        rwa [hnearEq] at h
      have hhom_t : IsHomogeneousMod G seq[t].1 seq[t + 1].2 :=
        (hall seq[t] (List.getElem_mem ht_lt)).2.mono_rel (htrans t ht1_lt).2
      ext u
      by_cases huA : u ∈ A
      · obtain ⟨B, hBP, huB⟩ := Finset.mem_biUnion.mp
          ((hall seq[t] (List.getElem_mem ht_lt)).1.2.2.symm ▸ Finset.mem_univ u)
        by_cases hBnear : B ∈ near t htM b
        · have huBA : u ∈ B ∩ A := Finset.mem_inter.mpr ⟨huB, huA⟩
          have hBAne : (B ∩ A).Nonempty := ⟨u, huBA⟩
          have hiff₁ : u ∈ T₁ ↔ B ∈ cS T₁ h1 := by
            rw [hS₁, Finset.mem_filter]
            constructor
            · intro huT₁
              refine ⟨hBnear, hBAne, ?_⟩
              rcases hpure₁ B hBP with hsub | hdisj
              · exact hsub
              · exact absurd huT₁ (Finset.disjoint_left.mp hdisj huBA)
            · intro hB; exact hB.2.2 huBA
          have hiff₂ : u ∈ T₂ ↔ B ∈ cS T₁ h1 := by
            rw [hS₂, Finset.mem_filter]
            constructor
            · intro huT₂
              refine ⟨hBnear, hBAne, ?_⟩
              rcases hpure₂ B hBP with hsub | hdisj
              · exact hsub
              · exact absurd huT₂ (Finset.disjoint_left.mp hdisj huBA)
            · intro hB; exact hB.2.2 huBA
          exact hiff₁.trans hiff₂.symm
        · have hu_not_ball : u ∉ metricBallFinset seq[t + 1].2 (anchor t htM b) 2 := by
            intro hmem
            exact hBnear (Finset.mem_filter.mpr ⟨hBP, ⟨u, Finset.mem_inter.mpr ⟨huB, hmem⟩⟩⟩)
          have hnotR₁ : ¬ seq[t + 1].2.Adj v₁ u := by
            intro hadj
            apply hu_not_ball
            rw [mem_metricBallFinset]
            calc seq[t + 1].2.edist (anchor t htM b) u
                ≤ seq[t + 1].2.edist (anchor t htM b) v₁ + seq[t + 1].2.edist v₁ u :=
                  seq[t + 1].2.edist_triangle
              _ ≤ 1 + 1 := add_le_add
                  (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hv₁_b.symm))
                  (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj))
              _ = (2 : ℕ) := by norm_num
          have hnotR₂ : ¬ seq[t + 1].2.Adj v₂ u := by
            intro hadj
            apply hu_not_ball
            rw [mem_metricBallFinset]
            calc seq[t + 1].2.edist (anchor t htM b) u
                ≤ seq[t + 1].2.edist (anchor t htM b) v₂ + seq[t + 1].2.edist v₂ u :=
                  seq[t + 1].2.edist_triangle
              _ ≤ 1 + 1 := add_le_add
                  (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hv₂_b.symm))
                  (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj))
              _ = (2 : ℕ) := by norm_num
          have hne₁ : v₁ ≠ u := fun h ↦ hcvA T₁ h1 (by change v₁ ∈ A; rw [h]; exact huA)
          have hne₂ : v₂ ≠ u := fun h ↦ hcvA T₂ h2 (by change v₂ ∈ A; rw [h]; exact huA)
          have hGiff : G.Adj v₁ u ↔ G.Adj v₂ u :=
            hhom_t Pv hPv_mem B hBP v₁ hv₁_Pv u huB v₂ hv₂_Pv u huB hne₁ hne₂ hnotR₁ hnotR₂
          rw [hcTeq T₁ h1, hcTeq T₂ h2, Finset.mem_filter, Finset.mem_filter]
          exact ⟨fun ⟨h, hadj⟩ ↦ ⟨h, hGiff.mp hadj⟩, fun ⟨h, hadj⟩ ↦ ⟨h, hGiff.mpr hadj⟩⟩
      · exact ⟨fun h ↦ absurd (hTA₁ h) huA, fun h ↦ absurd (hTA₂ h) huA⟩
  have htriv_card : 𝒯_triv.card ≤ 2 := Finset.card_le_two
  have hint_card : 𝒯_int.card ≤ A.card := Finset.card_image_le
  have htotal : (openNeighborhoodTrace G A).card ≤
      2 + A.card + (A.card - 1) * (2 * k * 2 ^ k) := by
    calc (openNeighborhoodTrace G A).card
        ≤ (𝒯_triv ∪ (𝒯_int ∪ 𝒯_ext)).card := Finset.card_le_card hcov
      _ ≤ 𝒯_triv.card + (𝒯_int ∪ 𝒯_ext).card := Finset.card_union_le _ _
      _ ≤ 𝒯_triv.card + (𝒯_int.card + 𝒯_ext.card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ 2 + (A.card + (A.card - 1) * (2 * k * 2 ^ k)) :=
          Nat.add_le_add htriv_card (Nat.add_le_add hint_card (h𝒯_ext_card.trans hcod_card))
      _ = 2 + A.card + (A.card - 1) * (2 * k * 2 ^ k) := by omega
  have h2pow : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have h2k_ge : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  have hfinal_A : 2 + A.card + (A.card - 1) * (2 * k * 2 ^ k) ≤ k * 2 ^ (k + 2) * A.card := by
    rw [h2pow]
    have h4 : 4 ≤ 2 * k * 2 ^ k := by nlinarith
    have h1 : 2 + A.card ≤ 2 * k * 2 ^ k * A.card := by
      calc 2 + A.card ≤ 4 * A.card := by omega
        _ ≤ 2 * k * 2 ^ k * A.card := Nat.mul_le_mul_right _ h4
    have h2 : (A.card - 1) * (2 * k * 2 ^ k) ≤ 2 * k * 2 ^ k * A.card := by
      have : A.card - 1 ≤ A.card := Nat.sub_le _ _
      nlinarith
    linarith
  exact htotal.trans (hfinal_A.trans (Nat.mul_le_mul_left _ hAm))

/-- Equality-hypothesis corollary matching the literal phrasing of Theorem 2.3
(`main.tex:345-346`). -/
theorem neighborhoodComplexity_le_of_mergeWidth_two_eq [Fintype V] {G : SimpleGraph V} {k m : ℕ}
    (hm : 1 ≤ m) (hG : mergeWidth G 2 = k) :
    neighborhoodComplexity G m ≤ k * 2 ^ (k + 2) * m :=
  neighborhoodComplexity_le_of_mergeWidth_two hm hG.le

end NbdComplexity

/-! ### 3. Bounded Degeneracy Implies Bounded Radius-1 Merge-Width (Section 4, `main.tex:534`) -/

section DegeneracyBound

variable {V : Type*}

/-- Section 4 remark (`main.tex:534`): every finite graph `G` satisfies
`\mw_1(G) ≤ G.degeneracy + 2`, so graphs of bounded degeneracy have bounded radius-`1`
merge-width. -/
theorem mergeWidth_one_le_degeneracy_add_two [Finite V] (G : SimpleGraph V) :
    mergeWidth G 1 ≤ G.degeneracy + 2 := by
  have := Fintype.ofFinite V
  classical
  let d := G.degeneracy
  by_cases hV1 : Fintype.card V ≤ 1
  · exact (mergeWidth_le_iff.mpr (hasMergeWidthLe_card G 1)).trans (by omega)
  have hcard2 : 2 ≤ Fintype.card V := by omega
  obtain ⟨ord, hord⟩ := SimpleGraph.isDegenerate_degeneracy_of_finite G
  let n := Nat.card V
  have hn_eq : n = Fintype.card V := Nat.card_eq_fintype_card
  have hn2 : 2 ≤ n := by omega
  let bag (t : ℕ) : Finset V :=
    (Finset.univ.filter fun j : Fin n ↦ n - 1 - t ≤ j.val).image ord
  let part (t : ℕ) : Finset (Finset V) :=
    insert (bag t)
      (((Finset.univ : Finset (Fin n)).filter fun j ↦ j.val < n - 1 - t).image
        fun j ↦ ({ord j} : Finset V))
  let rel (t : ℕ) : SimpleGraph V :=
    if t = 0 then ⊥
    else
      { Adj := fun u v ↦ G.Adj u v ∧ (u ∈ bag t ∨ v ∈ bag t)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  let seq : List (Finset (Finset V) × SimpleGraph V) :=
    (List.range n).map fun t ↦ (part t, rel t)
  have hbag_ne : ∀ t, t < n → (bag t).Nonempty := fun t ht ↦
    ⟨ord ⟨n - 1, by omega⟩, Finset.mem_image.mpr
      ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩⟩
  have hbag_mono : ∀ t₁ t₂, t₁ ≤ t₂ → bag t₁ ⊆ bag t₂ := by
    intro t₁ t₂ hle v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; omega⟩, rfl⟩
  have hpart0 : part 0 = singletonPartition := by
    ext X
    simp only [part, bag, mem_singletonPartition, Finset.mem_insert, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero]
    constructor
    · rintro (rfl | ⟨j, _, rfl⟩)
      · refine ⟨ord ⟨n - 1, by omega⟩, ?_⟩
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨j, hj, rfl⟩; congr 1; ext; simp; omega
        · rintro rfl; exact ⟨⟨n - 1, by omega⟩, by simp, rfl⟩
      · exact ⟨ord j, rfl⟩
    · rintro ⟨v, rfl⟩
      let j := ord.symm v
      by_cases hj : j.val < n - 1
      · exact Or.inr ⟨j, hj, by simp [j]⟩
      · left; ext w
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro rfl; exact ⟨j, by omega, by simp [j]⟩
        · rintro ⟨k, hk, rfl⟩
          have hkj : k = j := by ext; omega
          rw [hkj]; simp [j]
  have hpart_valid : ∀ t, t < n → IsFinsetPartition (part t) := by
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hX'
      · exact hbag_ne t ht
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hX'
        exact Finset.singleton_nonempty _
    · intro X hX Y hY hne
      rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
      intro v hvX hvY
      rcases Finset.mem_insert.mp hX with rfl | hX' <;>
        rcases Finset.mem_insert.mp hY with rfl | hY'
      · exact hne rfl
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hY'
        have hvj : v = ord j := Finset.mem_singleton.mp hvY
        obtain ⟨k, hk, hkv⟩ := Finset.mem_image.mp hvX
        have hkj : k = j := ord.injective (hkv.trans hvj)
        have h1 := (Finset.mem_filter.mp hj).2
        have h2 := (Finset.mem_filter.mp hk).2
        subst hkj; omega
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hX'
        have hvj : v = ord j := Finset.mem_singleton.mp hvX
        obtain ⟨k, hk, hkv⟩ := Finset.mem_image.mp hvY
        have hkj : k = j := ord.injective (hkv.trans hvj)
        have h1 := (Finset.mem_filter.mp hj).2
        have h2 := (Finset.mem_filter.mp hk).2
        subst hkj; omega
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hX'
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hY'
        have hvj : v = ord j := Finset.mem_singleton.mp hvX
        have hvk : v = ord k := Finset.mem_singleton.mp hvY
        have hjk : j = k := ord.injective (hvj.symm.trans hvk)
        exact hne (congrArg (fun i ↦ ({ord i} : Finset V)) hjk)
    · ext v
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      let j := ord.symm v
      by_cases hj : j.val < n - 1 - t
      · refine ⟨{ord j}, Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩), ?_⟩
        simp [j]
      · refine ⟨bag t, Finset.mem_insert_self _ _, Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, by simp [j]⟩⟩
  have hhom : ∀ t, t < n → IsHomogeneousMod G (part t) (rel t) := by
    intro t _
    by_cases ht0 : t = 0
    · subst ht0
      rw [hpart0]
      simp only [rel, ↓reduceIte]
      exact isHomogeneousMod_singletonPartition G
    · intro A hA B hB a ha b hb a' ha' b' hb' _ _ hnab hna'b'
      rcases Finset.mem_insert.mp hA with rfl | hA' <;>
        rcases Finset.mem_insert.mp hB with rfl | hB'
      · have h1 : ¬ G.Adj a b := fun h ↦ hnab (by simp [rel, ht0, h, ha])
        have h2 : ¬ G.Adj a' b' := fun h ↦ hna'b' (by simp [rel, ht0, h, ha'])
        exact iff_of_false h1 h2
      · have h1 : ¬ G.Adj a b := fun h ↦ hnab (by simp [rel, ht0, h, ha])
        have h2 : ¬ G.Adj a' b' := fun h ↦ hna'b' (by simp [rel, ht0, h, ha'])
        exact iff_of_false h1 h2
      · have h1 : ¬ G.Adj a b := fun h ↦ hnab (by simp [rel, ht0, h, hb])
        have h2 : ¬ G.Adj a' b' := fun h ↦ hna'b' (by simp [rel, ht0, h, hb'])
        exact iff_of_false h1 h2
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA'
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB'
        rw [Finset.mem_singleton] at ha hb ha' hb'
        subst ha; subst hb; subst ha'; subst hb'; rfl
  rw [mergeWidth_le_iff, hasMergeWidthLe_iff]
  have hne : seq ≠ [] := by simp [seq]; omega
  refine ⟨seq, ⟨hne, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.head_eq_getElem_zero hne]
    have h0 : (seq[0]'(by simp [seq]; omega)).1 = part 0 := by simp [seq]
    rw [h0, hpart0]
  · rw [List.getLast_eq_getElem hne]
    have hl : (seq[seq.length - 1]'(by simp [seq]; omega)).1 = part (n - 1) := by simp [seq]
    rw [hl]
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hbag_all : bag (n - 1) = Finset.univ := by
      ext v
      simp only [bag, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.sub_self, Nat.zero_le, iff_true]
      exact ⟨ord.symm v, ord.apply_symm_apply v⟩
    simp [part, coarsePartition_eq_singleton, hbag_all]
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have htn : t < n := List.mem_range.mp ht
    exact ⟨hpart_valid t htn, hhom t htn⟩
  · intro t ht
    simp only [seq, List.length_map, List.length_range] at ht
    simp only [seq, List.getElem_map, List.getElem_range]
    refine ⟨?_, ?_⟩
    · intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hX'
      · exact ⟨bag (t + 1), Finset.mem_insert_self _ _, hbag_mono t (t + 1) (Nat.le_succ t)⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hX'
        have hjlt : j.val < n - 1 - t := (Finset.mem_filter.mp hj).2
        by_cases hj' : j.val < n - 1 - (t + 1)
        · exact ⟨{ord j}, Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩), Finset.Subset.rfl⟩
        · refine ⟨bag (t + 1), Finset.mem_insert_self _ _, ?_⟩
          rw [Finset.singleton_subset_iff]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by omega⟩, rfl⟩
    · intro u v huv
      by_cases ht0 : t = 0
      · subst ht0; simp [rel] at huv
      · simp only [rel, ht0, Nat.succ_ne_zero, ↓reduceIte] at huv ⊢
        refine ⟨huv.1, ?_⟩
        rcases huv.2 with hu | hv
        · exact Or.inl (hbag_mono t (t + 1) (Nat.le_succ t) hu)
        · exact Or.inr (hbag_mono t (t + 1) (Nat.le_succ t) hv)
  · have hlen2 : 2 ≤ seq.length := by simp [seq]; omega
    rw [mergeSeqRadiusWidth_le_iff_of_two_le hlen2]
    intro t ht
    simp only [seq, List.length_map, List.length_range] at ht
    simp only [seq, List.getElem_map, List.getElem_range]
    rw [pairRadiusWidth_le_iff]
    intro v
    rw [card_partitionRestriction_eq_card_filter (hpart_valid t (by omega)).2.1]
    let i := ord.symm v
    have hvi : ord i = v := ord.apply_symm_apply v
    by_cases hd0 : d = 0
    · have hGbot : G = ⊥ := (SimpleGraph.degeneracy_eq_zero_iff_of_finite (G := G)).mp hd0
      have hRbot : rel (t + 1) = ⊥ := by ext a b; simp [rel, hGbot]
      have hball : metricBallFinset (rel (t + 1)) v 1 = {v} := by
        ext w
        rw [mem_metricBallFinset, Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
        simp [hRbot, eq_comm]
      rw [hball]
      obtain ⟨Pv, hPv, hvPv⟩ := Finset.mem_biUnion.mp
        ((hpart_valid t (by omega)).2.2.symm ▸ Finset.mem_univ v)
      have hsub : ((part t).filter fun B ↦ (B ∩ {v}).Nonempty) ⊆ {Pv} := by
        intro B hB
        obtain ⟨hBP, ⟨w, hw⟩⟩ := Finset.mem_filter.mp hB
        rw [Finset.mem_inter, Finset.mem_singleton] at hw
        rw [Finset.mem_singleton]
        by_contra hneB
        exact Finset.disjoint_left.mp ((hpart_valid t (by omega)).2.1 hBP hPv hneB)
          (hw.2 ▸ hw.1) hvPv
      calc ((part t).filter fun B ↦ (B ∩ {v}).Nonempty).card
          ≤ ({Pv} : Finset (Finset V)).card := Finset.card_le_card hsub
        _ = 1 := by simp
        _ ≤ d + 2 := by omega
    have hd1 : 1 ≤ d := by omega
    let jNew : Fin n := ⟨n - 1 - (t + 1), by omega⟩
    by_cases hi : i.val < n - 1 - (t + 1)
    · have hsub : ((part t).filter fun B ↦ (B ∩ metricBallFinset (rel (t + 1)) v 1).Nonempty) ⊆
          {bag t, {ord jNew}, {v}} := by
        intro B hB
        obtain ⟨hBP, ⟨w, hw⟩⟩ := Finset.mem_filter.mp hB
        obtain ⟨hwB, hwball⟩ := Finset.mem_inter.mp hw
        rw [mem_metricBallFinset, Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq] at hwball
        rcases Finset.mem_insert.mp hBP with rfl | hB'
        · simp
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB'
          have hwj : w = ord j := Finset.mem_singleton.mp hwB
          rcases hwball with hadj | hvw
          · simp only [rel, Nat.succ_ne_zero, ↓reduceIte] at hadj
            have hv_not : v ∉ bag (t + 1) := by
              intro hmem
              obtain ⟨k, hk, hkv⟩ := Finset.mem_image.mp hmem
              have hki : k = i := ord.injective (hkv.trans hvi.symm)
              have := (Finset.mem_filter.mp hk).2
              subst hki; omega
            have hw_bag : w ∈ bag (t + 1) := hadj.2.resolve_left hv_not
            obtain ⟨k, hk, hkw⟩ := Finset.mem_image.mp hw_bag
            have hkj : k = j := ord.injective (hkw.trans hwj)
            have hk_ge := (Finset.mem_filter.mp hk).2
            have hj_lt := (Finset.mem_filter.mp hj).2
            have hj_eq : j = jNew := by ext; simp [jNew]; omega
            simp [hj_eq]
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_singleton.mpr (by rw [← hwj, ← hvw])))
      calc ((part t).filter fun B ↦ (B ∩ metricBallFinset (rel (t + 1)) v 1).Nonempty).card
          ≤ ({bag t, {ord jNew}, {v}} : Finset (Finset V)).card := Finset.card_le_card hsub
        _ ≤ 3 := Finset.card_le_three
        _ ≤ d + 2 := by omega
    · let early : Finset (Finset V) :=
        (G.earlierNeighborFinset ord i).image fun j ↦ ({ord j} : Finset V)
      have hsub : ((part t).filter fun B ↦ (B ∩ metricBallFinset (rel (t + 1)) v 1).Nonempty) ⊆
          insert (bag t) (insert {ord jNew} early) := by
        intro B hB
        obtain ⟨hBP, ⟨w, hw⟩⟩ := Finset.mem_filter.mp hB
        obtain ⟨hwB, hwball⟩ := Finset.mem_inter.mp hw
        rw [mem_metricBallFinset, Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq] at hwball
        rcases Finset.mem_insert.mp hBP with rfl | hB'
        · exact Finset.mem_insert_self _ _
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB'
          have hwj : w = ord j := Finset.mem_singleton.mp hwB
          have hjlt : j.val < n - 1 - t := (Finset.mem_filter.mp hj).2
          by_cases hjnew : j = jNew
          · exact Finset.mem_insert_of_mem (hjnew ▸ Finset.mem_insert_self _ _)
          · have hjlt2 : j.val < n - 1 - (t + 1) := by
              have : j.val ≠ n - 1 - (t + 1) := fun h ↦ hjnew (Fin.ext h)
              omega
            refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨j, ?_, rfl⟩))
            rw [SimpleGraph.mem_earlierNeighborFinset]
            refine ⟨by change j.val < i.val; omega, ?_⟩
            rcases hwball with hadj | hvw
            · simp only [rel, Nat.succ_ne_zero, ↓reduceIte] at hadj
              rw [← hwj, hvi]
              exact hadj.1.symm
            · have hji : j = i := ord.injective (hwj.symm.trans (hvw.symm.trans hvi.symm))
              omega
      have hearly_card : early.card ≤ d :=
        Finset.card_image_le.trans
          ((SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp hord) i)
      calc ((part t).filter fun B ↦ (B ∩ metricBallFinset (rel (t + 1)) v 1).Nonempty).card
          ≤ (insert (bag t) (insert {ord jNew} early)).card := Finset.card_le_card hsub
        _ ≤ (insert {ord jNew} early).card + 1 := Finset.card_insert_le _ _
        _ ≤ early.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ d + 2 := by omega

end DegeneracyBound

end Papers.arxiv_2606_31369
