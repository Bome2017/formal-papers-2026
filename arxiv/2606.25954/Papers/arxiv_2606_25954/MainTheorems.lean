module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence S. Moss, Arthur Paul Pedersen,
   "Measurable Majorities Are Not Finitely Axiomatizable", arXiv:2606.25954 (v1),
   https://arxiv.org/abs/2606.25954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25954.BoundedCoherence
public import Papers.arxiv_2606_25954.HyperplaneAvoidance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximal Frames of Arbitrary Incoherence Index and Non-Finite Axiomatizability

Formalizes Section 7 of Lawrence S. Moss and Arthur Paul Pedersen,
*Measurable Majorities Are Not Finitely Axiomatizable* (`arXiv:2606.25954v1`), constructing for
every $k \ge 1$ a maximal standard social decision frame $\mathscr{M}_k$ whose incoherence index
is exactly $2k + 2$, resolving Conjectures 5.7 and B.25 of Moss and Pedersen (2026) along the
sequence $2n_k = \binom{2k+2}{k+1}$, and proving unconditionally that measurable social decision
frames are not finitely axiomatizable in the Moss–Pedersen strict-majority term language.

## Main declarations

* `Papers.arxiv_2606_25954.tieBreakingBipolar`: Tie-breaking bipolar family
  $\mathcal{F}_k \subset X_k$.
* `Papers.arxiv_2606_25954.tieBreakingSubsets`: Complement-free middle-layer subset family
  $\mathcal{F}^{\mathrm{set}}_k$.
* `Papers.arxiv_2606_25954.maximalFrame`: Maximal standard frame
  $\mathscr{M}_k = (W_k, \mathcal{M}_k)$.
* `Papers.arxiv_2606_25954.exists_maximalFrame_incoherenceIndex_eq`: Main theorem establishing
  that for every $k \ge 1$ there is a maximal standard frame of incoherence index $2k + 2$.
* `Papers.arxiv_2606_25954.not_exists_uniform_bound_incoherenceIndex`: Unboundedness of the
  incoherence index across maximal standard social decision frames (Conjecture 5.7).
* `Papers.arxiv_2606_25954.middleLayerFamily_b25_properties`: Exact cardinality and balance
  properties of $\mathcal{F}^{\mathrm{set}}_k$ on universe size $\binom{2k+2}{k+1}$
  (Conjecture B.25).
* `Papers.arxiv_2606_25954.exists_maximal_coherentUpTo_not_measurable`: Unconditional existence
  of non-measurable maximal frames satisfying coherence up to any bound $M$.
* `Papers.arxiv_2606_25954.not_finitely_axiomatizable_measurable_nonempty`: Unconditional
  non-finite axiomatizability over finite nonempty frames.
* `Papers.arxiv_2606_25954.not_finitely_axiomatizable_measurable`: Unconditional non-finite
  axiomatizability of measurable social decision frames in the Moss–Pedersen majority language.

## Source correspondence

* Section 7, `\label{thm:main}`: `tieBreakingBipolar`, `tieBreakingSubsets`, `maximalFrame`,
  `maximalFrame_isMaximal`, `maximalFrame_isIncoherenceIndex`,
  `exists_maximalFrame_incoherenceIndex_eq`
* Section 7, `\label{cor:main}`: `not_exists_uniform_bound_incoherenceIndex`,
  `middleLayerFamily_b25_properties`
* Section 7, `\label{cor:no_finite_axiomatization}`: `exists_maximal_coherentUpTo_not_measurable`,
  `not_finitely_axiomatizable_measurable_nonempty`, `not_finitely_axiomatizable_measurable`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25954

section MainConstruction

/-- The tie-breaking family of bipolar vectors
$\mathcal{F}_k = \{\mathbf{x} \in X_k \setminus L_k : \mathbf{u}^*_k \cdot \mathbf{x} > 0\}
\cup \mathcal{C}_k$. -/
@[expose] noncomputable def tieBreakingBipolar (k : ℕ) (uStar : Voter k → ℚ) :
    Set (Voter k → ℚ) :=
  {x : Voter k → ℚ | x ∈ middleLayerBipolar (Voter k) ∧ x ∉ coreSpan k ∧ 0 < dotProd uStar x} ∪
    coreSet k

/-- The middle-layer subset family
$\mathcal{F}^{\mathrm{set}}_k = \{A \subseteq W_k : |A| = n_k \text{ and } \mathbf{x}_A \in
\mathcal{F}_k\}$. -/
@[expose] noncomputable def tieBreakingSubsets (k : ℕ) (uStar : Voter k → ℚ) :
    Finset (Finset (Voter k)) := by
  classical
  exact Finset.univ.filter fun A : Finset (Voter k) ↦
    A.card = halfCardVoter k ∧ bipolarVec A ∈ tieBreakingBipolar k uStar

@[simp]
theorem mem_tieBreakingSubsets_iff (k : ℕ) (uStar : Voter k → ℚ) (A : Finset (Voter k)) :
    A ∈ tieBreakingSubsets k uStar ↔
      A.card = halfCardVoter k ∧ bipolarVec A ∈ tieBreakingBipolar k uStar := by
  classical
  simp [tieBreakingSubsets]

theorem tieBreakingBipolar_antipodal {k : ℕ} (hk : 1 ≤ k) {uStar : Voter k → ℚ}
    (hAvoid : ∀ x ∈ middleLayerBipolar (Voter k) \ (coreSpan k : Set (Voter k → ℚ)),
      dotProd uStar x ≠ 0)
    {x : Voter k → ℚ} (hx : x ∈ middleLayerBipolar (Voter k)) :
    Xor (x ∈ tieBreakingBipolar k uStar) (-x ∈ tieBreakingBipolar k uStar) := by
  by_cases hxSpan : x ∈ coreSpan k
  · have hInter : x ∈ ((coreSpan k : Submodule ℚ (Voter k → ℚ)) : Set (Voter k → ℚ)) ∩
        middleLayerBipolar (Voter k) := ⟨hxSpan, hx⟩
    rw [coe_coreSpan, coreSpan_inter_middleLayerBipolar hk] at hInter
    rcases hInter with ⟨j, rfl⟩ | ⟨y, ⟨j, rfl⟩, hyx⟩
    · left
      refine ⟨Or.inr ⟨j, rfl⟩, ?_⟩
      rintro (⟨_, hNotSpan, _⟩ | ⟨j', hj'⟩)
      · exact hNotSpan (Submodule.neg_mem _ (Submodule.subset_span ⟨j, rfl⟩))
      · exact coreVec_ne_neg_coreVec hk j' j hj'
    · subst hyx
      right
      refine ⟨Or.inr ⟨j, (neg_neg (coreVec k j)).symm⟩, ?_⟩
      rintro (⟨_, hNotSpan, _⟩ | ⟨j', hj'⟩)
      · exact hNotSpan (Submodule.neg_mem _ (Submodule.subset_span ⟨j, rfl⟩))
      · exact coreVec_ne_neg_coreVec hk j' j hj'
  · have hNegSpan : -x ∉ coreSpan k := fun hNeg ↦ by
      have hBack : -(-x) ∈ coreSpan k := Submodule.neg_mem _ hNeg
      rw [neg_neg] at hBack
      exact hxSpan hBack
    have hNegMid : -x ∈ middleLayerBipolar (Voter k) := by
      refine ⟨fun v ↦ ?_, ?_⟩
      · rcases hx.1 v with h1 | h2
        · right; simp [h1]
        · left; simp [h2]
      · simp [hx.2]
    have hNeZero : dotProd uStar x ≠ 0 := hAvoid x ⟨hx, hxSpan⟩
    rcases lt_or_gt_of_ne hNeZero with hNeg | hPos
    · right
      refine ⟨Or.inl ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq]
        exact ⟨hNegMid, hNegSpan, by rw [dotProd_neg_right]; linarith⟩
      · rintro (⟨_, _, hPos'⟩ | ⟨j, rfl⟩)
        · linarith
        · exact hxSpan (Submodule.subset_span ⟨j, rfl⟩)
    · left
      refine ⟨Or.inl ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq]
        exact ⟨hx, hxSpan, hPos⟩
      · rintro (⟨_, _, hNeg'⟩ | ⟨j, hj⟩)
        · rw [dotProd_neg_right] at hNeg'
          linarith
        · exact hNegSpan (hj ▸ Submodule.subset_span ⟨j, rfl⟩)

theorem tieBreakingSubsets_compl_xor {k : ℕ} (hk : 1 ≤ k) {uStar : Voter k → ℚ}
    (hAvoid : ∀ x ∈ middleLayerBipolar (Voter k) \ (coreSpan k : Set (Voter k → ℚ)),
      dotProd uStar x ≠ 0)
    (A : Finset (Voter k)) (hA : A.card = halfCardVoter k) :
    Xor (A ∈ tieBreakingSubsets k uStar) (Aᶜ ∈ tieBreakingSubsets k uStar) := by
  have hDouble : 2 * A.card = Fintype.card (Voter k) := by
    rw [hA, two_mul_halfCardVoter]
  have hComplCard : (Aᶜ).card = halfCardVoter k := by
    have hSum := Finset.card_add_card_compl A
    have hTot := two_mul_halfCardVoter k
    omega
  have hxMid : bipolarVec A ∈ middleLayerBipolar (Voter k) :=
    (bipolarVec_mem_middleLayerBipolar_iff A).2 hDouble
  have hXor := tieBreakingBipolar_antipodal hk hAvoid hxMid
  rw [← bipolarVec_compl A] at hXor
  simp only [mem_tieBreakingSubsets_iff, hA, hComplCard, true_and]
  exact hXor

/-- The maximal standard social decision frame $\mathscr{M}_k = (W_k, \mathcal{M}_k)$ induced by
$\mathbf{u}^*_k$, where $\mathcal{M}_k = \{A \subseteq W_k : |A| > n_k\} \cup
\mathcal{F}^{\mathrm{set}}_k$. -/
@[expose] noncomputable def maximalFrame (k : ℕ) (uStar : Voter k → ℚ) :
    SocialDecisionFrame (Voter k) where
  majority := {A : Finset (Voter k) | halfCardVoter k < A.card ∨ A ∈ tieBreakingSubsets k uStar}

theorem maximalFrame_isMaximal {k : ℕ} (hk : 1 ≤ k) {uStar : Voter k → ℚ}
    (hAvoid : ∀ x ∈ middleLayerBipolar (Voter k) \ (coreSpan k : Set (Voter k → ℚ)),
      dotProd uStar x ≠ 0) :
    (maximalFrame k uStar).IsMaximal := by
  have hHalfDiv : Fintype.card (Voter k) / 2 = halfCardVoter k := by
    have h := two_mul_halfCardVoter k
    omega
  refine ⟨⟨even_card_voter k, fun A hGt ↦ Or.inl (by omega), fun A hMem ↦ ?_⟩, fun A hEq ↦ ?_⟩
  · rcases hMem with hGt | hTie
    · omega
    · rw [mem_tieBreakingSubsets_iff] at hTie
      omega
  · have hA : A.card = halfCardVoter k := by omega
    have hAc : (Aᶜ).card = halfCardVoter k := by
      have hSum := Finset.card_add_card_compl A
      have hTot := two_mul_halfCardVoter k
      omega
    have hXor := tieBreakingSubsets_compl_xor hk hAvoid A hA
    simp only [maximalFrame, Set.mem_ofPred_eq, hA, hAc, lt_self_iff_false, false_or]
    exact hXor

theorem dictatorBloc_mem_tieBreakingSubsets (k : ℕ) (uStar : Voter k → ℚ)
    (j : Fin (2 * k + 2)) :
    dictatorBloc k j ∈ tieBreakingSubsets k uStar := by
  rw [mem_tieBreakingSubsets_iff]
  exact ⟨card_dictatorBloc k j, Or.inr ⟨j, rfl⟩⟩

theorem dictatorBloc_mem_maximalFrame (k : ℕ) (uStar : Voter k → ℚ) (j : Fin (2 * k + 2)) :
    dictatorBloc k j ∈ (maximalFrame k uStar).majority :=
  Or.inr (dictatorBloc_mem_tieBreakingSubsets k uStar j)

theorem dictatorBloc_injective (k : ℕ) : Function.Injective (dictatorBloc k) :=
  fun _ _ h ↦ coreVec_injective k (congrArg bipolarVec h)

theorem balanced_in_maximalFrame_mem_core {k : ℕ} {uStar : Voter k → ℚ}
    (hOrth : ∀ j : Fin (2 * k + 2), dotProd uStar (coreVec k j) = 0)
    {m : ℕ} (A : Fin m → Finset (Voter k))
    (hMaj : ∀ i : Fin m, A i ∈ (maximalFrame k uStar).majority)
    (hBal : IsPerfectlyBalanced A) :
    ∀ i : Fin m, A i ∈ Set.range (dictatorBloc k) := by
  have hCardGe : ∀ i : Fin m, (halfCardVoter k : ℚ) ≤ ((A i).card : ℚ) := by
    intro i
    rcases hMaj i with hGt | hTie
    · exact_mod_cast Nat.le_of_lt hGt
    · rw [mem_tieBreakingSubsets_iff] at hTie
      exact_mod_cast le_of_eq hTie.1.symm
  have hCardSum : ∑ i : Fin m, ((A i).card : ℚ) = (m : ℚ) * (halfCardVoter k : ℚ) := by
    have h1 : ∑ i : Fin m, ((A i).card : ℚ) =
        ∑ v : Voter k, ∑ i : Fin m, binaryIndicator (A i) v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ (sum_binaryIndicator (A i)).symm
    have hBalApply := (isPerfectlyBalanced_iff_apply A).1 hBal
    rw [h1]
    calc ∑ v : Voter k, ∑ i : Fin m, binaryIndicator (A i) v
        = ∑ _v : Voter k, ((m : ℚ) / 2) := Finset.sum_congr rfl fun v _ ↦ hBalApply v
      _ = (Fintype.card (Voter k) : ℚ) * ((m : ℚ) / 2) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (m : ℚ) * (halfCardVoter k : ℚ) := by
          have hTot : (Fintype.card (Voter k) : ℚ) = 2 * (halfCardVoter k : ℚ) := by
            exact_mod_cast (two_mul_halfCardVoter k).symm
          rw [hTot]
          ring
  have hCardEq : ∀ i : Fin m, (A i).card = halfCardVoter k := by
    intro i
    have hAll : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        (halfCardVoter k : ℚ) = ((A j).card : ℚ) := by
      rw [← Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hCardGe j)]
      rw [hCardSum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast (hAll i (Finset.mem_univ i)).symm
  have hInTie : ∀ i : Fin m, bipolarVec (A i) ∈ tieBreakingBipolar k uStar := by
    intro i
    rcases hMaj i with hGt | hTie
    · have hEq := hCardEq i
      omega
    · exact ((mem_tieBreakingSubsets_iff k uStar (A i)).1 hTie).2
  have hSumZero : ∑ i : Fin m, bipolarVec (A i) = 0 :=
    (isPerfectlyBalanced_iff_sum_bipolarVec_eq_zero A).1 hBal
  have hDotSumZero : ∑ i : Fin m, dotProd uStar (bipolarVec (A i)) = 0 := by
    rw [← dotProd_sum_right, hSumZero, dotProd_zero_right]
  have hNonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ dotProd uStar (bipolarVec (A i)) := by
    intro i _
    rcases hInTie i with ⟨_, _, hPos⟩ | ⟨j, hj⟩
    · exact le_of_lt hPos
    · rw [← hj, hOrth j]
  have hDotEachZero : ∀ i : Fin m, dotProd uStar (bipolarVec (A i)) = 0 :=
    fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hDotSumZero i (Finset.mem_univ i)
  intro i
  rcases hInTie i with ⟨_, _, hPos⟩ | ⟨j, hj⟩
  · exfalso
    linarith [hDotEachZero i]
  · refine ⟨j, ?_⟩
    exact bipolarVec_injective hj

/-- **Main Theorem**: For $k \ge 1$ and any generic hyperplane-avoiding
vector $\mathbf{u}^*_k$, the maximal standard frame $\mathscr{M}_k$ has incoherence index
$2k + 2$, witnessed by the core sequence $M_{k,0}, \dots, M_{k,2k+1}$. -/
theorem maximalFrame_isIncoherenceIndex {k : ℕ} (hk : 1 ≤ k) {uStar : Voter k → ℚ}
    (hOrth : ∀ j : Fin (2 * k + 2), dotProd uStar (coreVec k j) = 0)
    (hAvoid : ∀ x ∈ middleLayerBipolar (Voter k) \ (coreSpan k : Set (Voter k → ℚ)),
      dotProd uStar x ≠ 0) :
    (maximalFrame k uStar).IsIncoherenceIndex (2 * k + 2) := by
  have hMax := maximalFrame_isMaximal hk hAvoid
  refine ⟨by omega, ⟨dictatorBloc k, ?_⟩, fun m' hm' hLt A' hViol ↦ ?_⟩
  · rw [hMax.violatesCoherence_iff_balanced (by omega)]
    exact ⟨dictatorBloc_mem_maximalFrame k uStar, dictatorBloc_isPerfectlyBalanced k⟩
  · rw [hMax.violatesCoherence_iff_balanced hm'] at hViol
    have hCore := balanced_in_maximalFrame_mem_core hOrth A' hViol.1 hViol.2
    have hGe := core_balanced_length_ge hk hm' A' (fun i ↦ by
      obtain ⟨j, hj⟩ := hCore i
      exact ⟨j, hj.symm⟩) hViol.2
    omega

/-- **Theorem 7.1**: For every integer $k \ge 1$, there exists a maximal
standard social decision frame $\mathscr{M}_k = (W_k, \mathcal{M}_k)$ whose incoherence index is
exactly $2k + 2$, witnessed by a perfectly balanced sequence of $2k + 2$ distinct majority sets. -/
theorem exists_maximalFrame_incoherenceIndex_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (F : SocialDecisionFrame W),
      F.IsMaximal ∧ F.IsIncoherenceIndex (2 * k + 2) ∧
      ∃ A : Fin (2 * k + 2) → Finset W, Function.Injective A ∧
        (∀ i : Fin (2 * k + 2), A i ∈ F.majority) ∧ IsPerfectlyBalanced A := by
  obtain ⟨uStar, _, hOrth, hAvoid⟩ := exists_generic_hyperplane_avoiding_vec hk
  refine ⟨Voter k, inferInstance, inferInstance, maximalFrame k uStar,
    maximalFrame_isMaximal hk hAvoid, maximalFrame_isIncoherenceIndex hk hOrth hAvoid,
    dictatorBloc k, dictatorBloc_injective k, dictatorBloc_mem_maximalFrame k uStar,
    dictatorBloc_isPerfectlyBalanced k⟩

end MainConstruction

section Corollaries

/-- **Corollary 7.2(a) — Resolution of Conjecture 5.7**: There is no uniform
finite upper bound on the incoherence index of maximal standard social decision frames. -/
theorem not_exists_uniform_bound_incoherenceIndex :
    ¬ ∃ M : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SocialDecisionFrame W)
      (m : ℕ), F.IsMaximal → F.IsIncoherenceIndex m → m ≤ M := by
  rintro ⟨M, hBound⟩
  let k : ℕ := M + 1
  obtain ⟨W, _, _, F, hMax, hIdx, _⟩ := exists_maximalFrame_incoherenceIndex_eq (k := k) (by omega)
  have hLe := hBound W F (2 * k + 2) hMax hIdx
  omega

/-- Exact cardinality of the complement-free middle-layer family:
$2 |\mathcal{F}^{\mathrm{set}}_k| = \binom{2n_k}{n_k}$. -/
theorem two_mul_card_tieBreakingSubsets {k : ℕ} (hk : 1 ≤ k) {uStar : Voter k → ℚ}
    (hAvoid : ∀ x ∈ middleLayerBipolar (Voter k) \ (coreSpan k : Set (Voter k → ℚ)),
      dotProd uStar x ≠ 0) :
    2 * (tieBreakingSubsets k uStar).card =
      (2 * halfCardVoter k).choose (halfCardVoter k) := by
  let M : Finset (Finset (Voter k)) := Finset.univ.powersetCard (halfCardVoter k)
  have hSub : tieBreakingSubsets k uStar ⊆ M := by
    intro A hA
    rw [mem_tieBreakingSubsets_iff] at hA
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA.1⟩
  have hComplCardEq :
      (M \ tieBreakingSubsets k uStar).card = (tieBreakingSubsets k uStar).card := by
    refine Finset.card_bij (fun A _ ↦ Aᶜ) ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_sdiff, Finset.mem_powersetCard] at hA
      have hAcCard : (Aᶜ).card = halfCardVoter k := by
        have hSum := Finset.card_add_card_compl A
        have hTot := two_mul_halfCardVoter k
        omega
      have hAcMem : Aᶜ ∈ tieBreakingSubsets k uStar := by
        rcases tieBreakingSubsets_compl_xor hk hAvoid A hA.1.2 with ⟨hIn, _⟩ | ⟨hAcIn, _⟩
        · exact (hA.2 hIn).elim
        · exact hAcIn
      exact hAcMem
    · intro A₁ _ A₂ _ hEq
      exact compl_inj_iff.mp hEq
    · intro B hB
      have hB' := (mem_tieBreakingSubsets_iff k uStar B).mp hB
      have hBcCard : (Bᶜ).card = halfCardVoter k := by
        have hSum := Finset.card_add_card_compl B
        have hTot := two_mul_halfCardVoter k
        omega
      have hNotMem : Bᶜ ∉ tieBreakingSubsets k uStar := by
        rcases tieBreakingSubsets_compl_xor hk hAvoid B hB'.1 with ⟨_, hNot⟩ | ⟨_, hNot⟩
        · exact hNot
        · exact (hNot hB).elim
      exact ⟨Bᶜ, Finset.mem_sdiff.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBcCard⟩, hNotMem⟩, compl_compl B⟩
  have hSplit := Finset.card_sdiff_add_card_eq_card hSub
  have hMCard : M.card = (2 * halfCardVoter k).choose (halfCardVoter k) := by
    rw [Finset.card_powersetCard, Finset.card_univ, two_mul_halfCardVoter]
  omega

/-- **Corollary 7.2(b) — Explicit B.25-Type Middle-Layer Construction**:
For every $k \ge 1$, over the electorate $W_k$ of size $2n_k = \binom{2k+2}{k+1}$, there exists a
family $\mathcal{F}^{\mathrm{set}}_k$ of $n_k$-element subsets of $W_k$ that:
(1) admits no non-empty perfectly balanced sequence of length at most $2k$;
(2) contains a perfectly balanced subfamily of $2k + 2$ distinct sets; and
(3) is complement-free and has size $\frac{1}{2}\binom{2n_k}{n_k}$. -/
theorem middleLayerFamily_b25_properties {k : ℕ} (hk : 1 ≤ k) :
    ∃ Fset : Finset (Finset (Voter k)),
      (∀ A ∈ Fset, A.card = halfCardVoter k) ∧
      (∀ (m : ℕ), 0 < m → m ≤ 2 * k → ∀ A : Fin m → Finset (Voter k),
        (∀ i : Fin m, A i ∈ Fset) → ¬ IsPerfectlyBalanced A) ∧
      (∃ A : Fin (2 * k + 2) → Finset (Voter k), Function.Injective A ∧
        (∀ i : Fin (2 * k + 2), A i ∈ Fset) ∧ IsPerfectlyBalanced A) ∧
      (∀ A ∈ Fset, Aᶜ ∉ Fset) ∧
      2 * Fset.card = (2 * halfCardVoter k).choose (halfCardVoter k) := by
  obtain ⟨uStar, _, hOrth, hAvoid⟩ := exists_generic_hyperplane_avoiding_vec hk
  refine ⟨tieBreakingSubsets k uStar,
    fun A hA ↦ ((mem_tieBreakingSubsets_iff k uStar A).mp hA).1,
    fun m hm hLe A hIn hBal ↦ ?_,
    ⟨dictatorBloc k, dictatorBloc_injective k, dictatorBloc_mem_tieBreakingSubsets k uStar,
      dictatorBloc_isPerfectlyBalanced k⟩,
    fun A hA hAc ↦ ?_,
    two_mul_card_tieBreakingSubsets hk hAvoid⟩
  · have hMaj : ∀ i : Fin m, A i ∈ (maximalFrame k uStar).majority :=
      fun i ↦ Or.inr (hIn i)
    have hCore := balanced_in_maximalFrame_mem_core hOrth A hMaj hBal
    have hGe := core_balanced_length_ge hk hm A (fun i ↦ by
      obtain ⟨j, hj⟩ := hCore i
      exact ⟨j, hj.symm⟩) hBal
    omega
  · have hA' := (mem_tieBreakingSubsets_iff k uStar A).mp hA
    rcases tieBreakingSubsets_compl_xor hk hAvoid A hA'.1 with ⟨_, hNot⟩ | ⟨_, hNot⟩
    · exact hNot hAc
    · exact hNot hA

/-- **Bounded Coherence Does Not Imply Measurability** (frame-theoretic core of
`\label{cor:no_finite_axiomatization}`): For every integer bound $M \in \mathbb{N}$, there exists a
finite maximal standard social decision frame that satisfies every coherence instance of sequence
length at most $M$, yet is neither coherent nor measurable. -/
theorem exists_maximal_coherentUpTo_not_measurable (M : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (F : SocialDecisionFrame W),
      F.IsMaximal ∧ F.IsCoherentUpTo M ∧ ¬ F.IsCoherent ∧ ¬ F.IsMeasurable := by
  let k : ℕ := M + 1
  obtain ⟨W, _, _, F, hMax, hIdx, A, _, hMaj, hBal⟩ :=
    exists_maximalFrame_incoherenceIndex_eq (k := k) (by omega)
  obtain ⟨hm, ⟨_, _⟩, hMinimal⟩ := hIdx
  refine ⟨W, inferInstance, inferInstance, F, hMax,
    fun m' hm' hLe A' hViol ↦ hMinimal m' hm' (by omega) A' hViol, ?_, ?_⟩
  · intro hCoh
    have hViol : F.ViolatesCoherence (by omega) A :=
      (hMax.violatesCoherence_iff_balanced (by omega) A).2 ⟨hMaj, hBal⟩
    exact hCoh (2 * k + 2) (by omega) A hViol
  · intro hMeas
    exact hMeas.not_exists_balanced_in_majority (by omega) A hMaj hBal

/-- **Corollary 7.3 — Non-Finite Axiomatizability on Nonempty Frames**: No finite set $\Gamma$
of sentences in the
Moss–Pedersen strict-majority term language axiomatizes the class of finite nonempty measurable
social decision frames. -/
theorem not_finitely_axiomatizable_measurable_nonempty :
    ¬ ∃ Γ : Finset MajoritySentence,
      ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W] (F : SocialDecisionFrame W),
        (∀ γ ∈ Γ, ValidInFrame F γ) ↔ F.IsMeasurable := by
  classical
  rintro ⟨Γ, hAx⟩
  have hValidMeas : ∀ γ ∈ Γ, ValidOnMeasurable γ := by
    intro γ hγ W _ _ F hMeas
    have hNonempty : Nonempty W := by
      by_contra hEmpty
      have : IsEmpty W := not_nonempty_iff.mp hEmpty
      obtain ⟨_, _, hProb, _⟩ := hMeas
      simp at hProb
    exact ((hAx W F).2 hMeas) γ hγ
  choose bound hBound using fun γ (hγ : γ ∈ Γ) ↦
    validOnMeasurable_bounded_coherence γ (hValidMeas γ hγ)
  let M : ℕ := Γ.attach.sup fun x ↦ bound x.1 x.2
  let k : ℕ := M + 1
  obtain ⟨uStar, _, hOrth, hAvoid⟩ := exists_generic_hyperplane_avoiding_vec (k := k) (by omega)
  let F : SocialDecisionFrame (Voter k) := maximalFrame k uStar
  have : Nonempty (Voter k) :=
    Fintype.card_pos_iff.mp (by have h := six_le_card_voter (k := k) (by omega); omega)
  obtain ⟨_, _, hMinimal⟩ := maximalFrame_isIncoherenceIndex (by omega) hOrth hAvoid
  have hCohUpTo : F.IsCoherentUpTo M :=
    fun m' hm' hLe A' hViol ↦ hMinimal m' hm' (by omega) A' hViol
  have hNotMeas : ¬ F.IsMeasurable := fun hMeas ↦
    hMeas.not_exists_balanced_in_majority (by omega) (dictatorBloc k)
      (dictatorBloc_mem_maximalFrame k uStar) (dictatorBloc_isPerfectlyBalanced k)
  have hSatGamma : ∀ γ ∈ Γ, ValidInFrame F γ := by
    intro γ hγ
    have hLe : bound γ hγ ≤ M :=
      Finset.le_sup (f := fun x : {g // g ∈ Γ} ↦ bound x.1 x.2) (Finset.mem_attach Γ ⟨γ, hγ⟩)
    exact hBound γ hγ (Voter k) F fun m' hm' hLe' A' hViol ↦
      hCohUpTo m' hm' (le_trans hLe' hLe) A' hViol
  exact hNotMeas ((hAx (Voter k) F).1 hSatGamma)

/-- **Corollary 7.3 — Non-Finite Axiomatizability**:
No finite set $\Gamma$ of sentences in the Moss–Pedersen strict-majority term language
axiomatizes the class of finite measurable social decision frames. -/
theorem not_finitely_axiomatizable_measurable :
    ¬ ∃ Γ : Finset MajoritySentence,
      ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SocialDecisionFrame W),
        (∀ γ ∈ Γ, ValidInFrame F γ) ↔ F.IsMeasurable := by
  rintro ⟨Γ, hAx⟩
  exact not_finitely_axiomatizable_measurable_nonempty ⟨Γ, fun W _ _ _ F ↦ hAx W F⟩

/-- Concrete $k = 1$ intended-domain non-vacuity check: over the $6$-voter electorate $W_1$
(half-size $n_1 = 3$), there exists a maximal standard frame with incoherence index $4$ that is
not measurable. -/
theorem nonvacuity_k_one :
    Fintype.card (Voter 1) = 6 ∧ halfCardVoter 1 = 3 ∧
      ∃ (F : SocialDecisionFrame (Voter 1)),
        F.IsMaximal ∧ F.IsIncoherenceIndex 4 ∧ ¬ F.IsMeasurable := by
  refine ⟨by rw [card_voter]; decide, by rw [halfCardVoter_eq_choose]; decide, ?_⟩
  obtain ⟨uStar, _, hOrth, hAvoid⟩ := exists_generic_hyperplane_avoiding_vec (k := 1) le_rfl
  refine ⟨maximalFrame 1 uStar, maximalFrame_isMaximal le_rfl hAvoid,
    maximalFrame_isIncoherenceIndex le_rfl hOrth hAvoid, fun hMeas ↦ ?_⟩
  exact hMeas.not_exists_balanced_in_majority (by omega) (dictatorBloc 1)
    (dictatorBloc_mem_maximalFrame 1 uStar) (dictatorBloc_isPerfectlyBalanced 1)

end Corollaries

end Papers.arxiv_2606_25954
