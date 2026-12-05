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

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.LinearAlgebra.Span.Basic
public import Papers.arxiv_2606_25954.SocialDecisionFrames
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Symmetric Dictator Core and Linear Intersection Lemma

Formalizes Sections 4 and 5 of Lawrence S. Moss and Arthur Paul Pedersen,
*Measurable Majorities Are Not Finitely Axiomatizable* (`arXiv:2606.25954v1`).

## Main declarations

* `Papers.arxiv_2606_25954.Voter`: Universe $W_k$ of $(k+1)$-element subsets of
  $V_k = \{0, \dots, 2k+1\}$.
* `Papers.arxiv_2606_25954.dictatorBloc`: Dictator bloc $M_{k,j} = \{v \in W_k : j \in v\}$.
* `Papers.arxiv_2606_25954.coreVec`: Core bipolar indicator vector $\mathbf{y}_{k,j}$.
* `Papers.arxiv_2606_25954.coreSet`: The core set $\mathcal{C}_k$ of $2k+2$ balanced vectors.
* `Papers.arxiv_2606_25954.core_balanced_length_dvd`: Minimality lemma showing any non-empty
  perfectly balanced sequence drawn from $\{M_{k,j}\}$ has length divisible by $2k+2$.
* `Papers.arxiv_2606_25954.core_balanced_length_ge`: Lower bound $r \ge 2k+2$ on the length of
  any non-empty perfectly balanced sequence drawn from $\{M_{k,j}\}$.
* `Papers.arxiv_2606_25954.coreSpan_inter_middleLayerBipolar`: Linear Intersection Lemma
  $L_k \cap X_k = \{\pm \mathbf{y}_{k,j}\}$.

## Source correspondence

* Section 4, Definition 4.1: `Voter`, `card_voter`, `voterCompl`, `dictatorBloc`,
  `card_dictatorBloc`, `dictatorBloc_isPerfectlyBalanced`
* Section 4, Definition 4.2: `coreVec`, `coreSet`, `sum_coreVec_eq_zero`,
  `coreVec_ne_neg_coreVec`
* Section 5, `\label{lem:minimality}`: `core_balanced_length_dvd`, `core_balanced_length_ge`
* Section 5, `\label{lem:span}`: `coreSpan_inter_middleLayerBipolar`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_25954

section CoreConstruction

/-- The universe $W_k = \{v \subseteq V_k : |v| = k+1\}$ of voters over the $(2k+2)$-element
base set $V_k = \mathrm{Fin}(2k+2)$. -/
abbrev Voter (k : ℕ) :=
  {v : Finset (Fin (2 * k + 2)) // v.card = k + 1}

/-- Equivalence between `Voter k` and `(Finset.univ.powersetCard (k + 1))`. -/
def voterEquivPowersetCard (k : ℕ) :
    Voter k ≃ (Finset.univ.powersetCard (k + 1) : Finset (Finset (Fin (2 * k + 2)))) where
  toFun v := ⟨v.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, v.2⟩⟩
  invFun v := ⟨v.1, (Finset.mem_powersetCard.mp v.2).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem card_voter (k : ℕ) :
    Fintype.card (Voter k) = (2 * k + 2).choose (k + 1) := by
  rw [Fintype.card_congr (voterEquivPowersetCard k), Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Complement involution $v \mapsto V_k \setminus v$ on `Voter k`. -/
def voterCompl (k : ℕ) (v : Voter k) : Voter k :=
  ⟨Finset.univ \ v.1, by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ v.1), Finset.card_univ, Fintype.card_fin,
      v.2]
    omega⟩

theorem voterCompl_involutive (k : ℕ) : Function.Involutive (voterCompl k) := by
  intro v
  ext x
  simp [voterCompl]

theorem voterCompl_ne_self (k : ℕ) (v : Voter k) : voterCompl k v ≠ v := by
  intro h
  have hCard : 0 < v.1.card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hCard
  have hx' : x ∈ (voterCompl k v).1 := by
    rw [h]
    exact hx
  simp [voterCompl, hx] at hx'

/-- Half the electorate size, $n_k = \frac{1}{2} \binom{2k+2}{k+1}$. -/
def halfCardVoter (k : ℕ) : ℕ :=
  (2 * k + 2).choose (k + 1) / 2

theorem halfCardVoter_eq_choose (k : ℕ) :
    halfCardVoter k = (2 * k + 1).choose k := by
  have h := Nat.add_one_mul_choose_eq (2 * k + 1) k
  have h1 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
  rw [h1] at h
  have hMul : (2 * (2 * k + 1).choose k) * (k + 1) = (2 * k + 2).choose (k + 1) * (k + 1) := by
    calc (2 * (2 * k + 1).choose k) * (k + 1)
        = (2 * k + 2) * (2 * k + 1).choose k := by ring
      _ = (2 * k + 2).choose (k + 1) * (k + 1) := h
  have hEq : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k :=
    (Nat.mul_right_cancel (Nat.succ_pos k) hMul).symm
  simp [halfCardVoter, hEq]

theorem two_mul_halfCardVoter (k : ℕ) :
    2 * halfCardVoter k = Fintype.card (Voter k) := by
  rw [card_voter, halfCardVoter_eq_choose]
  have h := Nat.add_one_mul_choose_eq (2 * k + 1) k
  have h1 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
  rw [h1] at h
  have hMul : (2 * (2 * k + 1).choose k) * (k + 1) = (2 * k + 2).choose (k + 1) * (k + 1) := by
    calc (2 * (2 * k + 1).choose k) * (k + 1)
        = (2 * k + 2) * (2 * k + 1).choose k := by ring
      _ = (2 * k + 2).choose (k + 1) * (k + 1) := h
  exact Nat.mul_right_cancel (Nat.succ_pos k) hMul

theorem even_card_voter (k : ℕ) : Even (Fintype.card (Voter k)) :=
  ⟨halfCardVoter k, by have h := two_mul_halfCardVoter k; omega⟩

theorem six_le_card_voter {k : ℕ} (hk : 1 ≤ k) :
    6 ≤ Fintype.card (Voter k) := by
  rw [card_voter]
  have h2 : (2 * 2).choose 2 = 6 := by decide
  have hMono : (2 * 2).choose 2 ≤ (2 * (k + 1)).choose (k + 1) := by
    rw [← Nat.centralBinom_eq_two_mul_choose, ← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.centralBinom_strictMono.monotone (by omega)
  have hEq : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [hEq] at hMono
  omega

/-- The dictator bloc $M_{k,j} = \{v \in W_k : j \in v\}$ for $j \in V_k$. -/
def dictatorBloc (k : ℕ) (j : Fin (2 * k + 2)) : Finset (Voter k) :=
  Finset.univ.filter fun v : Voter k ↦ j ∈ v.1

@[simp]
theorem mem_dictatorBloc_iff (k : ℕ) (j : Fin (2 * k + 2)) (v : Voter k) :
    v ∈ dictatorBloc k j ↔ j ∈ v.1 := by
  simp [dictatorBloc]

/-- Each dictator bloc $M_{k,j}$ has size $\binom{2k+1}{k} = n_k$. -/
theorem card_dictatorBloc (k : ℕ) (j : Fin (2 * k + 2)) :
    (dictatorBloc k j).card = halfCardVoter k := by
  rw [halfCardVoter_eq_choose]
  let e : {v : Voter k // v ∈ dictatorBloc k j} ≃
      ((Finset.univ.erase j).powersetCard k : Finset (Finset (Fin (2 * k + 2)))) :=
    { toFun := fun v ↦
        ⟨v.1.1.erase j, by
          rw [Finset.mem_powersetCard]
          have hj : j ∈ v.1.1 := (mem_dictatorBloc_iff k j v.1).mp v.2
          refine ⟨fun x hx ↦ ?_, ?_⟩
          · rw [Finset.mem_erase] at hx ⊢
            exact ⟨hx.1, Finset.mem_univ x⟩
          · rw [Finset.card_erase_of_mem hj, v.1.2]
            omega⟩
      invFun := fun s ↦
        ⟨⟨insert j s.1, by
          have hs := Finset.mem_powersetCard.mp s.2
          have hj : j ∉ s.1 := fun hmem ↦ (Finset.mem_erase.mp (hs.1 hmem)).1 rfl
          rw [Finset.card_insert_of_notMem hj, hs.2]⟩,
          by simp⟩
      left_inv := fun v ↦ by
        ext x
        have hj : j ∈ v.1.1 := (mem_dictatorBloc_iff k j v.1).mp v.2
        simp [Finset.insert_erase hj]
      right_inv := fun s ↦ by
        ext x
        have hs := Finset.mem_powersetCard.mp s.2
        have hj : j ∉ s.1 := fun hmem ↦ (Finset.mem_erase.mp (hs.1 hmem)).1 rfl
        simp [Finset.erase_insert hj] }
  have hCard : (dictatorBloc k j).card =
      ((Finset.univ.erase j).powersetCard k).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  rw [hCard, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]
  have h1 : 2 * k + 2 - 1 = 2 * k + 1 := by omega
  rw [h1]

/-- The sequence of dictator blocs $M_{k,0}, \dots, M_{k,2k+1}$ is perfectly balanced. -/
theorem dictatorBloc_isPerfectlyBalanced (k : ℕ) :
    IsPerfectlyBalanced (dictatorBloc k) := by
  rw [isPerfectlyBalanced_iff_apply]
  intro v
  have hSum :
      ∑ j : Fin (2 * k + 2), binaryIndicator (dictatorBloc k j) v = (v.1.card : ℚ) := by
    rw [← Finset.sum_subset (Finset.subset_univ v.1)]
    · calc ∑ j ∈ v.1, binaryIndicator (dictatorBloc k j) v
          = ∑ _j ∈ v.1, (1 : ℚ) :=
              Finset.sum_congr rfl fun j hj ↦
                binaryIndicator_apply_of_mem ((mem_dictatorBloc_iff k j v).2 hj)
        _ = (v.1.card : ℚ) := by simp
    · intro j _ hj
      exact binaryIndicator_apply_of_notMem (fun hmem ↦ hj ((mem_dictatorBloc_iff k j v).1 hmem))
  rw [hSum, v.2]
  push_cast
  ring

/-- The core bipolar vector $\mathbf{y}_{k,j} = \mathbf{x}_{M_{k,j}} \in X_k$. -/
noncomputable def coreVec (k : ℕ) (j : Fin (2 * k + 2)) : Voter k → ℚ :=
  bipolarVec (dictatorBloc k j)

/-- The core set $\mathcal{C}_k = \{\mathbf{y}_{k,0}, \dots, \mathbf{y}_{k,2k+1}\}$. -/
noncomputable def coreSet (k : ℕ) : Set (Voter k → ℚ) :=
  Set.range (coreVec k)

theorem coreVec_mem_middleLayerBipolar (k : ℕ) (j : Fin (2 * k + 2)) :
    coreVec k j ∈ middleLayerBipolar (Voter k) := by
  rw [coreVec, bipolarVec_mem_middleLayerBipolar_iff, card_dictatorBloc, two_mul_halfCardVoter]

theorem sum_coreVec_eq_zero (k : ℕ) :
    ∑ j : Fin (2 * k + 2), coreVec k j = 0 :=
  (isPerfectlyBalanced_iff_sum_bipolarVec_eq_zero (dictatorBloc k)).1
    (dictatorBloc_isPerfectlyBalanced k)

theorem coreVec_injective (k : ℕ) : Function.Injective (coreVec k) := by
  intro a b hab
  by_contra hne
  have hSub : k + 1 ≤ ((Finset.univ : Finset (Fin (2 * k + 2))).erase b).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨s, hsSub, hsCard⟩ := Finset.exists_subset_card_eq hSub
  have hbNot : b ∉ s := fun hb ↦ (Finset.mem_erase.mp (hsSub hb)).1 rfl
  let v : Voter k := ⟨s, hsCard⟩
  have hVal := congr_fun hab v
  by_cases ha : a ∈ s
  · have h1 : v ∈ dictatorBloc k a := (mem_dictatorBloc_iff k a v).2 ha
    have h2 : v ∉ dictatorBloc k b := fun h ↦ hbNot ((mem_dictatorBloc_iff k b v).1 h)
    rw [coreVec, coreVec, bipolarVec_apply_of_mem h1, bipolarVec_apply_of_notMem h2] at hVal
    norm_num at hVal
  · obtain ⟨t, htSub, htCard⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ {a, b}) (n := k)
      (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hne]
        omega)
    have haNotT : a ∉ t := fun h ↦ by
      have := Finset.mem_sdiff.mp (htSub h)
      simp at this
    have hbNotT : b ∉ t := fun h ↦ by
      have := Finset.mem_sdiff.mp (htSub h)
      simp at this
    let va : Voter k := ⟨insert a t, by rw [Finset.card_insert_of_notMem haNotT, htCard]⟩
    have hVal' := congr_fun hab va
    have h1 : va ∈ dictatorBloc k a := (mem_dictatorBloc_iff k a va).2 (Finset.mem_insert_self a t)
    have h2 : va ∉ dictatorBloc k b := by
      rw [mem_dictatorBloc_iff]
      simp [va, hbNotT, Ne.symm hne]
    rw [coreVec, coreVec, bipolarVec_apply_of_mem h1, bipolarVec_apply_of_notMem h2] at hVal'
    norm_num at hVal'

theorem coreVec_ne_neg_coreVec {k : ℕ} (hk : 1 ≤ k) (a b : Fin (2 * k + 2)) :
    coreVec k a ≠ -coreVec k b := by
  intro hab
  by_cases hEq : a = b
  · subst hEq
    have hNonempty : (Finset.univ.powersetCard (k + 1) :
        Finset (Finset (Fin (2 * k + 2)))).Nonempty := by
      rw [Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨s, hs⟩ := hNonempty
    let v : Voter k := ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
    have hVal := congr_fun hab v
    simp only [Pi.neg_apply] at hVal
    by_cases ha : a ∈ s
    · have h1 : v ∈ dictatorBloc k a := (mem_dictatorBloc_iff k a v).2 ha
      rw [coreVec, bipolarVec_apply_of_mem h1] at hVal
      norm_num at hVal
    · have h1 : v ∉ dictatorBloc k a := fun h ↦ ha ((mem_dictatorBloc_iff k a v).1 h)
      rw [coreVec, bipolarVec_apply_of_notMem h1] at hVal
      norm_num at hVal
  · obtain ⟨t, htSub, htCard⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ {a, b})
      (n := k - 1) (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hEq]
        omega)
    have haNotT : a ∉ t := fun h ↦ by
      have := Finset.mem_sdiff.mp (htSub h)
      simp at this
    have hbNotT : b ∉ t := fun h ↦ by
      have := Finset.mem_sdiff.mp (htSub h)
      simp at this
    let v : Voter k :=
      ⟨insert a (insert b t), by
        rw [Finset.card_insert_of_notMem (by simp [hEq, haNotT]),
          Finset.card_insert_of_notMem hbNotT, htCard]
        omega⟩
    have hVal := congr_fun hab v
    simp only [Pi.neg_apply] at hVal
    have h1 : v ∈ dictatorBloc k a :=
      (mem_dictatorBloc_iff k a v).2 (Finset.mem_insert_self a _)
    have h2 : v ∈ dictatorBloc k b :=
      (mem_dictatorBloc_iff k b v).2 (Finset.mem_insert_of_mem (Finset.mem_insert_self b t))
    rw [coreVec, coreVec, bipolarVec_apply_of_mem h1, bipolarVec_apply_of_mem h2] at hVal
    norm_num at hVal

end CoreConstruction

section AlgebraicProperties

private lemma exists_adjacent_voters {k : ℕ} (hk : 1 ≤ k) {a b : Fin (2 * k + 2)} (hab : a ≠ b) :
    ∃ S₀ : Finset (Fin (2 * k + 2)),
      a ∉ S₀ ∧ b ∉ S₀ ∧ S₀.card = k ∧
        (insert a S₀).card = k + 1 ∧ (insert b S₀).card = k + 1 := by
  obtain ⟨S₀, hSub, hCard⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ {a, b}) (n := k)
    (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hab]
      omega)
  have ha : a ∉ S₀ := fun h ↦ by
    have := Finset.mem_sdiff.mp (hSub h)
    simp at this
  have hb : b ∉ S₀ := fun h ↦ by
    have := Finset.mem_sdiff.mp (hSub h)
    simp at this
  exact ⟨S₀, ha, hb, hCard, by rw [Finset.card_insert_of_notMem ha, hCard],
    by rw [Finset.card_insert_of_notMem hb, hCard]⟩

/-- **Minimality Lemma**: Any non-empty perfectly balanced sequence formed exclusively from the
dictator blocs $M_{k,0}, \dots, M_{k,2k+1}$ has length divisible by $2k+2$. -/
theorem core_balanced_length_dvd {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (_hm : 0 < m)
    (A : Fin m → Finset (Voter k))
    (hCore : ∀ i : Fin m, A i ∈ Set.range (dictatorBloc k))
    (hBal : IsPerfectlyBalanced A) :
    (2 * k + 2) ∣ m := by
  let mult : Fin (2 * k + 2) → ℕ :=
    fun j ↦ (Finset.univ.filter fun i : Fin m ↦ A i = dictatorBloc k j).card
  have hBipInj : Function.Injective (dictatorBloc k) := by
    intro a b hab
    exact coreVec_injective k (by simp [coreVec, hab])
  have hPartition : ∑ j : Fin (2 * k + 2), mult j = m := by
    have hDisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 * k + 2)))
        (fun j ↦ Finset.univ.filter fun i : Fin m ↦ A i = dictatorBloc k j) := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_filter] at hi1 hi2
      exact hab (hBipInj (hi1.2.symm.trans hi2.2))
    have hUnion :
        (Finset.univ : Finset (Fin (2 * k + 2))).biUnion
            (fun j ↦ Finset.univ.filter fun i : Fin m ↦ A i = dictatorBloc k j) =
          Finset.univ := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      obtain ⟨j, hj⟩ := hCore i
      exact ⟨j, hj.symm⟩
    calc ∑ j : Fin (2 * k + 2), mult j
        = ((Finset.univ : Finset (Fin (2 * k + 2))).biUnion
            (fun j ↦ Finset.univ.filter fun i : Fin m ↦ A i = dictatorBloc k j)).card :=
            (Finset.card_biUnion hDisj).symm
      _ = (Finset.univ : Finset (Fin m)).card := by rw [hUnion]
      _ = m := by simp
  have hVoterSum : ∀ v : Voter k,
      ∑ j ∈ v.1, (mult j : ℚ) = (m : ℚ) / 2 := by
    intro v
    have hApply := (isPerfectlyBalanced_iff_apply A).1 hBal v
    have hGroup :
        ∑ i : Fin m, binaryIndicator (A i) v =
          ∑ j : Fin (2 * k + 2), (mult j : ℚ) * binaryIndicator (dictatorBloc k j) v := by
      have hFiber : ∀ j : Fin (2 * k + 2),
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i = dictatorBloc k j),
              binaryIndicator (A i) v =
            (mult j : ℚ) * binaryIndicator (dictatorBloc k j) v := by
        intro j
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i = dictatorBloc k j),
                binaryIndicator (A i) v
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin m ↦ A i = dictatorBloc k j),
                binaryIndicator (dictatorBloc k j) v := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                rw [(Finset.mem_filter.mp hi).2]
          _ = (mult j : ℚ) * binaryIndicator (dictatorBloc k j) v := by
                simp [mult]
      simp_rw [← hFiber]
      rw [← Finset.sum_biUnion]
      · congr 1
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
        obtain ⟨j, hj⟩ := hCore i
        exact ⟨j, hj.symm⟩
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro i hi1 hi2
        rw [Finset.mem_filter] at hi1 hi2
        exact hab (hBipInj (hi1.2.symm.trans hi2.2))
    rw [hGroup] at hApply
    have hSub :
        ∑ j : Fin (2 * k + 2), (mult j : ℚ) * binaryIndicator (dictatorBloc k j) v =
          ∑ j ∈ v.1, (mult j : ℚ) := by
      rw [← Finset.sum_subset (Finset.subset_univ v.1)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [binaryIndicator_apply_of_mem ((mem_dictatorBloc_iff k j v).2 hj), mul_one]
      · intro j _ hj
        exact mul_eq_zero_of_right _
          (binaryIndicator_apply_of_notMem (fun hmem ↦ hj ((mem_dictatorBloc_iff k j v).1 hmem)))
    linarith
  have hConst : ∀ a b : Fin (2 * k + 2), mult a = mult b := by
    intro a b
    by_cases hab : a = b
    · rw [hab]
    · obtain ⟨S₀, ha, hb, _, hCardA, hCardB⟩ := exists_adjacent_voters hk hab
      let va : Voter k := ⟨insert a S₀, hCardA⟩
      let vb : Voter k := ⟨insert b S₀, hCardB⟩
      have hVa := hVoterSum va
      have hVb := hVoterSum vb
      simp only [va, vb, Finset.sum_insert ha, Finset.sum_insert hb] at hVa hVb
      have hEqQ : (mult a : ℚ) = (mult b : ℚ) := by linarith
      exact_mod_cast hEqQ
  let j₀ : Fin (2 * k + 2) := ⟨0, by omega⟩
  have hTot : m = mult j₀ * (2 * k + 2) := by
    calc m = ∑ j : Fin (2 * k + 2), mult j := hPartition.symm
      _ = ∑ _j : Fin (2 * k + 2), mult j₀ :=
          Finset.sum_congr rfl fun j _ ↦ hConst j j₀
      _ = (2 * k + 2) * mult j₀ := by simp
      _ = mult j₀ * (2 * k + 2) := Nat.mul_comm _ _
  exact dvd_of_mul_left_eq (mult j₀) hTot.symm

/-- Alternative length lower bound: any non-empty perfectly balanced sequence formed from the
dictator blocs $M_{k,0}, \dots, M_{k,2k+1}$ has length $r \ge 2k+2$. -/
theorem core_balanced_length_ge {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : 0 < r)
    (S : Fin r → Finset (Voter k))
    (hCore : ∀ i : Fin r, ∃ j : Fin (2 * k + 2), S i = dictatorBloc k j)
    (hBal : IsPerfectlyBalanced S) :
    2 * k + 2 ≤ r :=
  Nat.le_of_dvd hr (core_balanced_length_dvd hk hr S (fun i ↦ by
    obtain ⟨j, hj⟩ := hCore i
    exact ⟨j, hj.symm⟩) hBal)

/-- **Linear Intersection Lemma**: The intersection of
$L_k = \mathrm{span}_{\mathbb{Q}}(\mathcal{C}_k)$ with the middle-layer bipolar vectors $X_k$
consists precisely of the core vectors and their antipodes
$\{\pm \mathbf{y}_{k,0}, \dots, \pm \mathbf{y}_{k,2k+1}\}$. -/
theorem coreSpan_inter_middleLayerBipolar {k : ℕ} (hk : 1 ≤ k) :
    ((Submodule.span ℚ (coreSet k) : Submodule ℚ (Voter k → ℚ)) : Set (Voter k → ℚ)) ∩
        middleLayerBipolar (Voter k) =
      coreSet k ∪ Neg.neg '' coreSet k := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨hxSpan, hxMid⟩
    rw [coreSet, Submodule.mem_span_range_iff_exists_fun] at hxSpan
    obtain ⟨α, rfl⟩ := hxSpan
    let β : Fin (2 * k + 2) → ℚ := fun j ↦ 2 * α j
    let S : ℚ := ∑ j : Fin (2 * k + 2), α j
    have hEval : ∀ v : Voter k,
        (∑ j : Fin (2 * k + 2), α j • coreVec k j) v = ∑ j ∈ v.1, β j - S := by
      intro v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coreVec,
        bipolarVec_eq_two_mul_sub_one, Pi.sub_apply, Pi.one_apply, β, S]
      have hTerm : ∀ j : Fin (2 * k + 2),
          α j * (2 * binaryIndicator (dictatorBloc k j) v - 1) =
            (2 * α j) * binaryIndicator (dictatorBloc k j) v - α j := by
        intro j
        ring
      simp_rw [hTerm, Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ v.1)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [binaryIndicator_apply_of_mem ((mem_dictatorBloc_iff k j v).2 hj), mul_one]
      · intro j _ hj
        exact mul_eq_zero_of_right _
          (binaryIndicator_apply_of_notMem (fun hmem ↦ hj ((mem_dictatorBloc_iff k j v).1 hmem)))
    have hTwoVal : ∀ v : Voter k,
        ∑ j ∈ v.1, β j = S + 1 ∨ ∑ j ∈ v.1, β j = S - 1 := by
      intro v
      rcases hxMid.1 v with h1 | h2
      · rw [hEval v] at h1
        left
        linarith
      · rw [hEval v] at h2
        right
        linarith
    have hDiff : ∀ a b : Fin (2 * k + 2),
        β a - β b = 2 ∨ β a - β b = 0 ∨ β a - β b = -2 := by
      intro a b
      by_cases hab : a = b
      · rw [hab, sub_self]
        exact Or.inr (Or.inl rfl)
      · obtain ⟨S₀, ha, hb, _, hCardA, hCardB⟩ := exists_adjacent_voters hk hab
        let va : Voter k := ⟨insert a S₀, hCardA⟩
        let vb : Voter k := ⟨insert b S₀, hCardB⟩
        have hVa := hTwoVal va
        have hVb := hTwoVal vb
        simp only [va, vb, Finset.sum_insert ha, Finset.sum_insert hb] at hVa hVb
        rcases hVa with hA1 | hA2 <;> rcases hVb with hB1 | hB2
        · right; left; linarith
        · left; linarith
        · right; right; linarith
        · right; left; linarith
    have hNotConst : ¬ (∀ a b : Fin (2 * k + 2), β a = β b) := by
      intro hAll
      let j₀ : Fin (2 * k + 2) := ⟨0, by omega⟩
      have hConstVec : ∀ v : Voter k,
          (∑ j : Fin (2 * k + 2), α j • coreVec k j) v = (k + 1 : ℚ) * β j₀ - S := by
        intro v
        rw [hEval v]
        have hSub : ∑ j ∈ v.1, β j = (k + 1 : ℚ) * β j₀ := by
          calc ∑ j ∈ v.1, β j
              = ∑ _j ∈ v.1, β j₀ := Finset.sum_congr rfl fun j _ ↦ hAll j j₀
            _ = (v.1.card : ℚ) * β j₀ := by simp
            _ = (k + 1 : ℚ) * β j₀ := by rw [v.2]; push_cast; ring
        rw [hSub]
      have hSumZero := hxMid.2
      simp_rw [hConstVec] at hSumZero
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hSumZero
      have hCardPos : (0 : ℚ) < (Fintype.card (Voter k) : ℚ) := by
        exact_mod_cast Nat.lt_of_lt_of_le (by omega : 0 < 6) (six_le_card_voter hk)
      have hValZero : (k + 1 : ℚ) * β j₀ - S = 0 :=
        (mul_eq_zero.mp hSumZero).resolve_left (ne_of_gt hCardPos)
      have hNonempty : (Finset.univ.powersetCard (k + 1) :
          Finset (Finset (Fin (2 * k + 2)))).Nonempty := by
        rw [Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨s, hs⟩ := hNonempty
      let v₀ : Voter k := ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
      have hv₀ := hxMid.1 v₀
      rw [hConstVec v₀, hValZero] at hv₀
      rcases hv₀ with h1 | h2
      · norm_num at h1
      · norm_num at h2
    have hExistsPair : ∃ a b : Fin (2 * k + 2), β a - β b = 2 := by
      by_contra hNo
      push Not at hNo
      apply hNotConst
      intro a b
      rcases hDiff a b with h1 | h2 | h3
      · exact absurd h1 (hNo a b)
      · exact sub_eq_zero.mp h2
      · exact absurd (by linarith : β b - β a = 2) (hNo b a)
    obtain ⟨a₀, b₀, hGap⟩ := hExistsPair
    set lam : ℚ := β a₀
    have hTwoValsAll : ∀ j : Fin (2 * k + 2), β j = lam ∨ β j = lam - 2 := by
      intro j
      rcases hDiff a₀ j with h1 | h2 | h3
      · right; linarith
      · left; linarith
      · rcases hDiff j b₀ with g1 | g2 | g3
        · exfalso; linarith
        · exfalso; linarith
        · exfalso; linarith
    let A : Finset (Fin (2 * k + 2)) := Finset.univ.filter fun j ↦ β j = lam
    let B : Finset (Fin (2 * k + 2)) := Finset.univ \ A
    have hA_mem : a₀ ∈ A := by simp [A, lam]
    have hB_mem : b₀ ∈ B := by
      simp only [B, A, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
      linarith
    have hACardPos : 1 ≤ A.card := Finset.card_pos.mpr ⟨a₀, hA_mem⟩
    have hBCardPos : 1 ≤ B.card := Finset.card_pos.mpr ⟨b₀, hB_mem⟩
    have hABSum : A.card + B.card = 2 * k + 2 := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      have h' : (Finset.univ \ A).card + A.card = 2 * k + 2 := by
        simpa [Finset.card_univ, Fintype.card_fin] using h
      dsimp only [B]
      omega
    have hFormula : ∀ v : Voter k,
        ∑ j ∈ v.1, β j = (k + 1 : ℚ) * lam - 2 * ((v.1 ∩ B).card : ℚ) := by
      intro v
      have hSplit : v.1 = (v.1 ∩ A) ∪ (v.1 ∩ B) := by
        ext j
        simp only [B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        tauto
      have hDisj : Disjoint (v.1 ∩ A) (v.1 ∩ B) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [B, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hj1 hj2
        exact hj2.2 hj1.2
      have hCardSplit : (v.1 ∩ A).card + (v.1 ∩ B).card = k + 1 := by
        calc (v.1 ∩ A).card + (v.1 ∩ B).card
            = ((v.1 ∩ A) ∪ (v.1 ∩ B)).card := (Finset.card_union_of_disjoint hDisj).symm
          _ = v.1.card := by rw [← hSplit]
          _ = k + 1 := v.2
      conv_lhs => rw [hSplit]
      rw [Finset.sum_union hDisj]
      have hSumA : ∑ j ∈ v.1 ∩ A, β j = ((v.1 ∩ A).card : ℚ) * lam := by
        calc ∑ j ∈ v.1 ∩ A, β j
            = ∑ _j ∈ v.1 ∩ A, lam :=
                Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
          _ = ((v.1 ∩ A).card : ℚ) * lam := by simp only [Finset.sum_const, nsmul_eq_mul]
      have hSumB : ∑ j ∈ v.1 ∩ B, β j = ((v.1 ∩ B).card : ℚ) * (lam - 2) := by
        calc ∑ j ∈ v.1 ∩ B, β j
            = ∑ _j ∈ v.1 ∩ B, (lam - 2) := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hNotA : j ∉ A := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hj).2).2
                have hNe : β j ≠ lam := fun h ↦ hNotA (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
                exact (hTwoValsAll j).resolve_left hNe
          _ = ((v.1 ∩ B).card : ℚ) * (lam - 2) := by simp only [Finset.sum_const, nsmul_eq_mul]
      rw [hSumA, hSumB]
      have hCardQ : ((v.1 ∩ A).card : ℚ) + ((v.1 ∩ B).card : ℚ) = (k + 1 : ℚ) := by
        exact_mod_cast hCardSplit
      calc ((v.1 ∩ A).card : ℚ) * lam + ((v.1 ∩ B).card : ℚ) * (lam - 2)
          = (((v.1 ∩ A).card : ℚ) + ((v.1 ∩ B).card : ℚ)) * lam -
              2 * ((v.1 ∩ B).card : ℚ) := by ring
        _ = (k + 1 : ℚ) * lam - 2 * ((v.1 ∩ B).card : ℚ) := by rw [hCardQ]
    have hInterBound : ∀ v₁ v₂ : Voter k,
        (v₁.1 ∩ B).card ≤ (v₂.1 ∩ B).card →
          (v₂.1 ∩ B).card - (v₁.1 ∩ B).card ≤ 1 := by
      intro v₁ v₂ hLe
      have h1 := hTwoVal v₁
      have h2 := hTwoVal v₂
      rw [hFormula v₁] at h1
      rw [hFormula v₂] at h2
      have hDiffLe : ((v₂.1 ∩ B).card : ℚ) - ((v₁.1 ∩ B).card : ℚ) ≤ 1 := by
        rcases h1 with g1 | g2 <;> rcases h2 with f1 | f2 <;> linarith
      exact_mod_cast hDiffLe
    set p : ℕ := A.card
    have hMinInter : ∃ v₁ : Voter k, (v₁.1 ∩ B).card = max 0 (k + 1 - p) := by
      by_cases hp : p ≤ k + 1
      · obtain ⟨t, htSub, htCard⟩ := Finset.exists_subset_card_eq (s := B) (n := k + 1 - p)
          (by omega)
        have hDisjAt : Disjoint A t := by
          rw [Finset.disjoint_left]
          intro j hjA hjT
          exact (Finset.mem_sdiff.mp (htSub hjT)).2 hjA
        refine ⟨⟨A ∪ t, by rw [Finset.card_union_of_disjoint hDisjAt, htCard]; omega⟩, ?_⟩
        have hInterEq : (A ∪ t) ∩ B = t := by
          ext j
          simp only [B, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨hjA | hjT, hNotA⟩
            · exact absurd hjA hNotA
            · exact hjT
          · intro hjT
            have hB := Finset.mem_sdiff.mp (htSub hjT)
            exact ⟨Or.inr hjT, hB.2⟩
        rw [hInterEq, htCard]
        omega
      · obtain ⟨t, htSub, htCard⟩ := Finset.exists_subset_card_eq (s := A) (n := k + 1)
          (by omega)
        refine ⟨⟨t, htCard⟩, ?_⟩
        have hInterEq : t ∩ B = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          have h1 := Finset.mem_inter.mp hj
          exact (Finset.mem_sdiff.mp h1.2).2 (htSub h1.1)
        rw [hInterEq, Finset.card_empty]
        omega
    have hMaxInter : ∃ v₂ : Voter k, (v₂.1 ∩ B).card = min (k + 1) (2 * k + 2 - p) := by
      by_cases hB : 2 * k + 2 - p ≤ k + 1
      · obtain ⟨t, htSub, htCard⟩ := Finset.exists_subset_card_eq (s := A)
          (n := (k + 1) - (2 * k + 2 - p)) (by omega)
        have hDisjBt : Disjoint B t := by
          rw [Finset.disjoint_left]
          intro j hjB hjT
          exact (Finset.mem_sdiff.mp hjB).2 (htSub hjT)
        refine ⟨⟨B ∪ t, by rw [Finset.card_union_of_disjoint hDisjBt, htCard]; omega⟩, ?_⟩
        have hInterEq : (B ∪ t) ∩ B = B := by
          ext j
          simp only [Finset.mem_inter, Finset.mem_union]
          tauto
        rw [hInterEq]
        omega
      · obtain ⟨t, htSub, htCard⟩ := Finset.exists_subset_card_eq (s := B) (n := k + 1)
          (by omega)
        refine ⟨⟨t, htCard⟩, ?_⟩
        have hInterEq : t ∩ B = t := Finset.inter_eq_left.mpr htSub
        rw [hInterEq, htCard]
        omega
    obtain ⟨v₁, hv₁⟩ := hMinInter
    obtain ⟨v₂, hv₂⟩ := hMaxInter
    have hMinLeMax : (v₁.1 ∩ B).card ≤ (v₂.1 ∩ B).card := by omega
    have hGapInter := hInterBound v₁ v₂ hMinLeMax
    have hPcases : p = 1 ∨ p = 2 * k + 1 := by omega
    rcases hPcases with hp1 | hp2
    · obtain ⟨j₀, hA_eq⟩ := Finset.card_eq_one.mp hp1
      have hS_eq : S = (k + 1 : ℚ) * lam - (2 * k + 1 : ℚ) := by
        have hSumBeta : ∑ j : Fin (2 * k + 2), β j = 2 * S := by
          simp [β, S, Finset.mul_sum]
        have hSplitUniv : (Finset.univ : Finset (Fin (2 * k + 2))) = A ∪ B := by
          ext j
          simp [B]
        have hDisjAB : Disjoint A B := Finset.disjoint_sdiff
        have hSumAB : ∑ j : Fin (2 * k + 2), β j =
            lam + (2 * k + 1 : ℚ) * (lam - 2) := by
          rw [hSplitUniv, Finset.sum_union hDisjAB, hA_eq, Finset.sum_singleton]
          have hj₀Mem : j₀ ∈ A := hA_eq ▸ Finset.mem_singleton_self j₀
          have hj₀ : β j₀ = lam := (Finset.mem_filter.mp hj₀Mem).2
          have hSumB : ∑ j ∈ B, β j = (2 * k + 1 : ℚ) * (lam - 2) := by
            calc ∑ j ∈ B, β j
                = ∑ _j ∈ B, (lam - 2) := by
                    refine Finset.sum_congr rfl fun j hj ↦ ?_
                    have hNotA : j ∉ A := (Finset.mem_sdiff.mp hj).2
                    have hNe : β j ≠ lam := fun h ↦
                      hNotA (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
                    exact (hTwoValsAll j).resolve_left hNe
              _ = (B.card : ℚ) * (lam - 2) := by simp only [Finset.sum_const, nsmul_eq_mul]
              _ = (2 * k + 1 : ℚ) * (lam - 2) := by
                    have hBCard : B.card = 2 * k + 1 := by omega
                    rw [hBCard]
                    push_cast
                    ring
          rw [hj₀, hSumB]
        linarith
      left
      refine ⟨j₀, ?_⟩
      ext v
      rw [hEval v, hFormula v, hS_eq]
      by_cases hj₀ : j₀ ∈ v.1
      · have hInterV : (v.1 ∩ B).card = k := by
          have hSub : v.1 ∩ A = {j₀} := by
            ext x
            simp only [Finset.mem_inter, hA_eq, Finset.mem_singleton]
            exact ⟨fun hx ↦ hx.2, fun hx ↦ by subst hx; exact ⟨hj₀, rfl⟩⟩
          have hSplit : v.1 = (v.1 ∩ A) ∪ (v.1 ∩ B) := by
            ext x; simp [B]; tauto
          have hDisj : Disjoint (v.1 ∩ A) (v.1 ∩ B) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [B, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx1 hx2
            exact hx2.2 hx1.2
          have hCard : (v.1 ∩ A).card + (v.1 ∩ B).card = k + 1 := by
            rw [← Finset.card_union_of_disjoint hDisj, ← hSplit, v.2]
          rw [hSub, Finset.card_singleton] at hCard
          omega
        rw [hInterV]
        simp only [coreVec, bipolarVec_apply_of_mem ((mem_dictatorBloc_iff k j₀ v).2 hj₀)]
        ring
      · have hInterV : (v.1 ∩ B).card = k + 1 := by
          have hEmpty : v.1 ∩ A = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro j hj
            have h1 := Finset.mem_inter.mp hj
            rw [hA_eq, Finset.mem_singleton] at h1
            exact hj₀ (h1.2 ▸ h1.1)
          have hSplit : v.1 = (v.1 ∩ A) ∪ (v.1 ∩ B) := by
            ext x; simp [B]; tauto
          have hDisj : Disjoint (v.1 ∩ A) (v.1 ∩ B) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [B, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx1 hx2
            exact hx2.2 hx1.2
          have hCard : (v.1 ∩ A).card + (v.1 ∩ B).card = k + 1 := by
            rw [← Finset.card_union_of_disjoint hDisj, ← hSplit, v.2]
          rw [hEmpty, Finset.card_empty] at hCard
          omega
        rw [hInterV]
        simp only [Nat.cast_add, Nat.cast_one, coreVec,
          bipolarVec_apply_of_notMem (fun hmem ↦ hj₀ ((mem_dictatorBloc_iff k j₀ v).1 hmem))]
        ring
    · obtain ⟨j₀, hB_eq⟩ := Finset.card_eq_one.mp (by omega : B.card = 1)
      have hS_eq : S = (k + 1 : ℚ) * lam - 1 := by
        have hSumBeta : ∑ j : Fin (2 * k + 2), β j = 2 * S := by
          simp [β, S, Finset.mul_sum]
        have hSplitUniv : (Finset.univ : Finset (Fin (2 * k + 2))) = A ∪ B := by
          ext j; simp [B]
        have hDisjAB : Disjoint A B := Finset.disjoint_sdiff
        have hSumAB : ∑ j : Fin (2 * k + 2), β j =
            (2 * k + 1 : ℚ) * lam + (lam - 2) := by
          rw [hSplitUniv, Finset.sum_union hDisjAB, hB_eq, Finset.sum_singleton]
          have hj₀B : j₀ ∈ B := hB_eq ▸ Finset.mem_singleton_self j₀
          have hNotA : j₀ ∉ A := (Finset.mem_sdiff.mp hj₀B).2
          have hNe : β j₀ ≠ lam := fun h ↦
            hNotA (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, h⟩)
          have hj₀ : β j₀ = lam - 2 := (hTwoValsAll j₀).resolve_left hNe
          have hSumA : ∑ j ∈ A, β j = (2 * k + 1 : ℚ) * lam := by
            calc ∑ j ∈ A, β j
                = ∑ _j ∈ A, lam :=
                    Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
              _ = (A.card : ℚ) * lam := by simp only [Finset.sum_const, nsmul_eq_mul]
              _ = (2 * k + 1 : ℚ) * lam := by
                    have hACard : A.card = 2 * k + 1 := hp2
                    rw [hACard]
                    push_cast
                    ring
          rw [hj₀, hSumA]
        linarith
      right
      refine ⟨coreVec k j₀, ⟨j₀, rfl⟩, ?_⟩
      ext v
      rw [hEval v, hFormula v, hS_eq]
      simp only [Pi.neg_apply]
      by_cases hj₀ : j₀ ∈ v.1
      · have hInterV : v.1 ∩ B = {j₀} := by
          ext x
          simp only [Finset.mem_inter, hB_eq, Finset.mem_singleton]
          exact ⟨fun hx ↦ hx.2, fun hx ↦ by subst hx; exact ⟨hj₀, rfl⟩⟩
        rw [hInterV, Finset.card_singleton]
        simp only [Nat.cast_one, mul_one, coreVec,
          bipolarVec_apply_of_mem ((mem_dictatorBloc_iff k j₀ v).2 hj₀)]
        ring
      · have hInterV : v.1 ∩ B = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          have h1 := Finset.mem_inter.mp hj
          rw [hB_eq, Finset.mem_singleton] at h1
          exact hj₀ (h1.2 ▸ h1.1)
        rw [hInterV, Finset.card_empty]
        simp only [Nat.cast_zero, mul_zero, sub_zero, coreVec,
          bipolarVec_apply_of_notMem (fun hmem ↦ hj₀ ((mem_dictatorBloc_iff k j₀ v).1 hmem))]
        ring
  · rintro (⟨j, rfl⟩ | ⟨y, ⟨j, rfl⟩, rfl⟩)
    · exact ⟨Submodule.subset_span ⟨j, rfl⟩, coreVec_mem_middleLayerBipolar k j⟩
    · refine ⟨Submodule.neg_mem _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
      have hMem := coreVec_mem_middleLayerBipolar k j
      refine ⟨fun v ↦ ?_, ?_⟩
      · rcases hMem.1 v with h1 | h2
        · right; simp [h1]
        · left; simp [h2]
      · simp [hMem.2]

end AlgebraicProperties

end Papers.arxiv_2606_25954
