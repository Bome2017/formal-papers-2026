module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxian Dong, Jianxi Mao, "Proof of
   Fishburn's latent-subset conjecture", arXiv:2609.35920, https://arxiv.org/abs/2609.35920.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_35920/README.md.
-/

public import Papers.arxiv_2609_35920.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Normalized Weighted Star Inequality for Intersecting Upsets

This module proves the normalized intersection-star bound for nonempty intersecting upper sets
and downward-closed families by embedding into one higher dimension and applying the
Chang–Liu–Liu Walsh–Fourier weighted star inequality (`prop_CLL_of_bound`) to the antipodal
extension $\mathcal{K} = \mathcal{H} \cup \{T \cup \{n\} : T \in \mathcal{H}^\dagger\}$.

All proofs in this module use only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). For general dimension $n$, `lem_normalized` and `lem_normalized_on` take the
explicit hypothesis `(hCLL : Finset.ChangLiuLiuWeightedStarHypothesis)`; for $n \le 2$,
`lem_normalized_of_le_two` establishes the same bound unconditionally via
`Finset.hasFourierWeightedStarBoundOn_of_card_le_three`.

## Main declarations

- `Papers.arxiv_2609_35920.lem_normalized_of_bound`: bound-parameterized proof on `Fin n`
  using any `Finset.HasFourierWeightedStarBoundOn (Fin (n + 1))`.
- `Papers.arxiv_2609_35920.lem_normalized`: for $n \ge 1$, any nonempty intersecting upper set
  $\mathcal{H} \subseteq 2^{[n]}$, and any lower set $\mathcal{E} \subseteq 2^{[n]}$,
  $|\mathcal{H} \cap \mathcal{E}| \le \frac{|\mathcal{H}|}{2^{n - 1}} \max_{i \in [n]}
  |\mathcal{E}(i)|$, conditional on `Finset.ChangLiuLiuWeightedStarHypothesis`.
- `Papers.arxiv_2609_35920.lem_normalized_on`: universe-polymorphic form of `lem_normalized`
  over any nonempty finite ground type $\alpha$.
- `Papers.arxiv_2609_35920.lem_normalized_of_le_two`: unconditional proof of the normalized
  weighted star inequality for $1 \le n \le 2$.

## Source correspondence

From `fishburn_latent_subsets_proof_.tex` (`arXiv:2609.35920`):

- `\label{lem:normalized}`:
  `lem_normalized_of_bound`, `lem_normalized`, `lem_normalized_on`, `lem_normalized_of_le_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35920

open PaperLib
open scoped BigOperators BooleanFunction

private noncomputable def projFin {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  S.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn

private lemma mem_projFin {n : ℕ} {S : Finset (Fin (n + 1))} {i : Fin n} :
    i ∈ projFin S ↔ Fin.castSucc i ∈ S :=
  Finset.mem_preimage

private lemma projFin_mono {n : ℕ} {A B : Finset (Fin (n + 1))} (h : A ⊆ B) :
    projFin A ⊆ projFin B :=
  fun _ hi ↦ mem_projFin.mpr (h (mem_projFin.mp hi))

private lemma projFin_compl {n : ℕ} (S : Finset (Fin (n + 1))) :
    projFin (Sᶜ) = (projFin S)ᶜ := by
  ext i
  simp [projFin]

private lemma projFin_map_castSucc {n : ℕ} (T : Finset (Fin n)) :
    projFin (T.map Fin.castSuccEmb) = T := by
  ext i
  simp [projFin]

private lemma projFin_insert_last_map_castSucc {n : ℕ} (T : Finset (Fin n)) :
    projFin (insert (Fin.last n) (T.map Fin.castSuccEmb)) = T := by
  ext i
  simp [projFin, Fin.castSucc_ne_last]

private lemma eq_insert_last_map_projFin {n : ℕ} {S : Finset (Fin (n + 1))}
    (hx : Fin.last n ∈ S) :
    insert (Fin.last n) ((projFin S).map Fin.castSuccEmb) = S := by
  ext x
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · simp [hx]
  · simp [projFin, Fin.castSucc_ne_last]

private lemma eq_map_projFin {n : ℕ} {S : Finset (Fin (n + 1))} (hx : Fin.last n ∉ S) :
    (projFin S).map Fin.castSuccEmb = S := by
  ext x
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · simp [hx]
  · simp [projFin]

/-- **Normalized weighted star inequality for intersecting upsets** on `Fin n` ($n \ge 1$) from
a local weighted star bound `Finset.HasFourierWeightedStarBoundOn (Fin (n + 1))`. -/
theorem lem_normalized_of_bound {n : ℕ} (hn : 1 ≤ n)
    (hBound : Finset.HasFourierWeightedStarBoundOn (Fin (n + 1)))
    {ℋ ℰ : Finset (Finset (Fin n))} (hℋne : ℋ.Nonempty)
    (hℋint : (ℋ : Set (Finset (Fin n))).Intersecting)
    (hℋup : IsUpperSet (ℋ : Set (Finset (Fin n))))
    (hℰdown : IsLowerSet (ℰ : Set (Finset (Fin n)))) :
    ((ℋ ∩ ℰ).card : ℝ) ≤
      ((ℋ.card : ℝ) / (2 : ℝ) ^ (n - 1)) *
        (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i : Fin n ↦ ((star ℰ i).card : ℝ))) := by
  classical
  let 𝒦 : Finset (Finset (Fin (n + 1))) :=
    Finset.univ.filter fun S ↦
      if Fin.last n ∈ S then projFin S ∈ ℋ.booleanDual else projFin S ∈ ℋ
  have h𝒦mem : ∀ S : Finset (Fin (n + 1)),
      S ∈ 𝒦 ↔ if Fin.last n ∈ S then projFin S ∈ ℋ.booleanDual else projFin S ∈ ℋ := by
    intro S
    simp [𝒦]
  have h𝒦up : IsUpperSet (𝒦 : Set (Finset (Fin (n + 1)))) := by
    intro A B hAB hA
    rw [Finset.mem_coe, h𝒦mem] at hA ⊢
    have hproj : projFin A ⊆ projFin B := projFin_mono hAB
    have hdual_up := (basiclemma ℋ).1 hℋup
    have hsub_dual := (basiclemma ℋ).2 hℋint
    by_cases hA_last : Fin.last n ∈ A
    · have hB_last : Fin.last n ∈ B := hAB hA_last
      rw [ite_eq_left hA_last] at hA
      rw [ite_eq_left hB_last]
      exact hdual_up hproj hA
    · rw [ite_eq_right hA_last] at hA
      by_cases hB_last : Fin.last n ∈ B
      · rw [ite_eq_left hB_last]
        exact hdual_up hproj (hsub_dual hA)
      · rw [ite_eq_right hB_last]
        exact hℋup hproj hA
  have h𝒦anti : 𝒦.IsAntipodalFamily := by
    rw [Finset.isAntipodalFamily_iff_mem_iff_notMem_compl]
    intro S
    rw [h𝒦mem S, h𝒦mem (Sᶜ), projFin_compl S]
    by_cases hlast : Fin.last n ∈ S
    · have hnot : Fin.last n ∉ Sᶜ := Finset.notMem_compl.mpr hlast
      rw [ite_eq_left hlast, ite_eq_right hnot, Finset.mem_booleanDual_iff]
    · have hin : Fin.last n ∈ Sᶜ := Finset.mem_compl.mpr hlast
      rw [ite_eq_right hlast, ite_eq_left hin, Finset.mem_booleanDual_iff, compl_compl, not_not]
  have h𝒦max : 𝒦.IsMaxIntersectingFamily :=
    (lem_maximal (by omega : 1 ≤ n + 1) 𝒦).1.mpr ⟨h𝒦up, h𝒦anti⟩
  have hdual_card : ℋ.booleanDual.card = 2 ^ n - ℋ.card := by
    simpa [Fintype.card_fin] using Finset.card_booleanDual ℋ
  have h𝒦star_card : (𝒦.starAt {Fin.last n}).card = 2 ^ n - ℋ.card := by
    rw [← hdual_card]
    symm
    refine Finset.card_nbij' (fun T ↦ insert (Fin.last n) (T.map Fin.castSuccEmb)) projFin
      (fun T hT ↦ ?_) (fun S hS ↦ ?_) (fun T _ ↦ projFin_insert_last_map_castSucc T)
      (fun S hS ↦ ?_)
    · rw [Finset.mem_coe] at hT ⊢
      dsimp only
      rw [Finset.mem_starAt, Finset.singleton_subset_iff, h𝒦mem,
        ite_eq_left (Finset.mem_insert_self _ _), projFin_insert_last_map_castSucc]
      exact ⟨hT, Finset.mem_insert_self _ _⟩
    · rw [Finset.mem_coe, Finset.mem_starAt, Finset.singleton_subset_iff, h𝒦mem] at hS
      rw [ite_eq_left hS.2] at hS
      exact hS.1
    · rw [Finset.mem_coe, Finset.mem_starAt, Finset.singleton_subset_iff] at hS
      exact eq_insert_last_map_projFin hS.2
  have hweight_last :
      𝒦.fourierMaxWeight (Fin.last n) = 1 - (ℋ.card : ℝ) / (2 : ℝ) ^ (n - 1) := by
    rw [eq_last_coefficient 𝒦 Fin.le_last,
      BooleanFunction.fourCoordInf_ofFinset_eq_of_two_le_card
        (by simp [Fintype.card_fin]; omega) h𝒦max (Fin.last n),
      h𝒦star_card]
    simp only [Fintype.card_fin]
    obtain ⟨A₀, hA₀⟩ := hℋne
    have hunivℋ : Finset.univ ∈ ℋ := hℋup (Finset.subset_univ A₀) hA₀
    have hbotℋ : (∅ : Finset (Fin n)) ∉ ℋ :=
      fun h0 ↦ hℋint hunivℋ h0 (Finset.disjoint_empty_right _)
    have hsub_erase : ℋ ⊆ Finset.univ.erase (∅ : Finset (Fin n)) :=
      Finset.subset_erase.mpr ⟨Finset.subset_univ _, hbotℋ⟩
    have hcard_le : ℋ.card ≤ 2 ^ n := by
      calc
        ℋ.card ≤ (Finset.univ.erase (∅ : Finset (Fin n))).card := Finset.card_le_card hsub_erase
        _ ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
        _ = 2 ^ n := by simp
    have hexp : n + 1 - 2 = n - 1 := by omega
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have hne0 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    rw [hexp, Nat.cast_sub hcard_le, Nat.cast_pow, Nat.cast_ofNat, hpow]
    field_simp [hne0]
    ring
  let ω : Finset (Fin (n + 1)) → ℝ :=
    fun S ↦ if Fin.last n ∉ S ∧ projFin S ∈ ℰ then 1 else 0
  have hω0 : ∀ S, 0 ≤ ω S := fun S ↦ by
    dsimp only [ω]
    split_ifs <;> norm_num
  have hω_anti : ∀ ⦃A B : Finset (Fin (n + 1))⦄, A ⊆ B → ω B ≤ ω A := by
    intro A B hAB
    dsimp only [ω]
    split_ifs with hB hA
    · exact le_rfl
    · exact absurd ⟨fun hA_last ↦ hB.1 (hAB hA_last), hℰdown (projFin_mono hAB) hB.2⟩ hA
    · norm_num
    · exact le_rfl
  have hCLL := prop_CLL_of_bound hBound h𝒦max hω0 hω_anti
  have hsum_castSucc :
      ∑ i : Fin n, 𝒦.fourierMaxWeight (Fin.castSucc i) = (ℋ.card : ℝ) / (2 : ℝ) ^ (n - 1) := by
    have htot := hCLL.2.1
    rw [Fin.sum_univ_castSucc, hweight_last] at htot
    linarith
  have hlhs : ∑ S ∈ 𝒦, ω S = ((ℋ ∩ ℰ).card : ℝ) := by
    rw [Finset.sum_boole]
    congr 1
    refine Finset.card_nbij' projFin (fun T ↦ T.map Fin.castSuccEmb)
      (fun S hS ↦ ?_) (fun T hT ↦ ?_) (fun S hS ↦ ?_) (fun T _ ↦ projFin_map_castSucc T)
    · rw [Finset.mem_coe, Finset.mem_filter, h𝒦mem] at hS
      rw [ite_eq_right hS.2.1] at hS
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hS.1, hS.2.2⟩)
    · rw [Finset.mem_coe, Finset.mem_inter] at hT
      have hnot : Fin.last n ∉ T.map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      rw [Finset.mem_coe, Finset.mem_filter, h𝒦mem, ite_eq_right hnot, projFin_map_castSucc]
      exact ⟨hT.1, hnot, hT.2⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at hS
      exact eq_map_projFin hS.2.1
  have hstar_castSucc : ∀ i : Fin n,
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ Fin.castSucc i ∈ S), ω S) =
        ((star ℰ i).card : ℝ) := by
    intro i
    rw [Finset.sum_boole]
    congr 1
    refine Finset.card_nbij' projFin (fun T ↦ T.map Fin.castSuccEmb)
      (fun S hS ↦ ?_) (fun T hT ↦ ?_) (fun S hS ↦ ?_) (fun T _ ↦ projFin_map_castSucc T)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [Finset.mem_coe, mem_star, mem_projFin]
      exact ⟨hS.2.2, hS.1⟩
    · rw [Finset.mem_coe, mem_star] at hT
      have hnot : Fin.last n ∉ T.map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        projFin_map_castSucc]
      exact ⟨Finset.mem_map.mpr ⟨i, hT.2, rfl⟩, hnot, hT.1⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact eq_map_projFin hS.2.1
  have hstar_last :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ Fin.last n ∈ S), ω S) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    dsimp only [ω]
    rw [ite_eq_right (fun h ↦ h.1 hS)]
  let M : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun i : Fin n ↦ ((star ℰ i).card : ℝ))
  have hineq := hCLL.2.2.1
  rw [hlhs, Fin.sum_univ_castSucc, hstar_last, mul_zero, add_zero] at hineq
  simp_rw [hstar_castSucc] at hineq
  calc
    ((ℋ ∩ ℰ).card : ℝ)
        ≤ ∑ i : Fin n, 𝒦.fourierMaxWeight (Fin.castSucc i) * ((star ℰ i).card : ℝ) := hineq
    _ ≤ ∑ i : Fin n, 𝒦.fourierMaxWeight (Fin.castSucc i) * M := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j : Fin n ↦ ((star ℰ j).card : ℝ)) hi)
          (hCLL.1 (Fin.castSucc i))
    _ = (∑ i : Fin n, 𝒦.fourierMaxWeight (Fin.castSucc i)) * M :=
        (Finset.sum_mul _ _ _).symm
    _ = ((ℋ.card : ℝ) / (2 : ℝ) ^ (n - 1)) * M := by rw [hsum_castSucc]

/-- **Normalized weighted star inequality for intersecting upsets** on `Fin n` ($n \ge 1$): for
every nonempty intersecting upper set $\mathcal{H} \subseteq 2^{[n]}$ and every lower set
$\mathcal{E} \subseteq 2^{[n]}$,
$|\mathcal{H} \cap \mathcal{E}| \le \frac{|\mathcal{H}|}{2^{n - 1}} \max_{i \in [n]}
|\mathcal{E}(i)|$, conditional on `Finset.ChangLiuLiuWeightedStarHypothesis`. -/
theorem lem_normalized (hCLL : Finset.ChangLiuLiuWeightedStarHypothesis) {n : ℕ} (hn : 1 ≤ n)
    {ℋ ℰ : Finset (Finset (Fin n))} (hℋne : ℋ.Nonempty)
    (hℋint : (ℋ : Set (Finset (Fin n))).Intersecting)
    (hℋup : IsUpperSet (ℋ : Set (Finset (Fin n))))
    (hℰdown : IsLowerSet (ℰ : Set (Finset (Fin n)))) :
    ((ℋ ∩ ℰ).card : ℝ) ≤
      ((ℋ.card : ℝ) / (2 : ℝ) ^ (n - 1)) *
        (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i : Fin n ↦ ((star ℰ i).card : ℝ))) :=
  lem_normalized_of_bound hn (hCLL.hasFourierWeightedStarBoundOn (Fin (n + 1)))
    hℋne hℋint hℋup hℰdown

/-- **Unconditional small-dimension normalized weighted star inequality**: on `Fin n` with
$1 \le n \le 2$, the normalized weighted star inequality holds in Lean with standard axioms
without assuming `Finset.ChangLiuLiuWeightedStarHypothesis`. -/
theorem lem_normalized_of_le_two {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 2)
    {ℋ ℰ : Finset (Finset (Fin n))} (hℋne : ℋ.Nonempty)
    (hℋint : (ℋ : Set (Finset (Fin n))).Intersecting)
    (hℋup : IsUpperSet (ℋ : Set (Finset (Fin n))))
    (hℰdown : IsLowerSet (ℰ : Set (Finset (Fin n)))) :
    ((ℋ ∩ ℰ).card : ℝ) ≤
      ((ℋ.card : ℝ) / (2 : ℝ) ^ (n - 1)) *
        (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i : Fin n ↦ ((star ℰ i).card : ℝ))) :=
  lem_normalized_of_bound hn
    (Finset.hasFourierWeightedStarBoundOn_of_card_le_three (Fin (n + 1))
      (by simp [Fintype.card_fin]; omega))
    hℋne hℋint hℋup hℰdown

/-- **Normalized weighted star inequality for intersecting upsets** on any nonempty finite ground
type $\alpha$, conditional on `Finset.ChangLiuLiuWeightedStarHypothesis`. -/
theorem lem_normalized_on (hCLL : Finset.ChangLiuLiuWeightedStarHypothesis)
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ℋ ℰ : Finset (Finset α)} (hℋne : ℋ.Nonempty)
    (hℋint : (ℋ : Set (Finset α)).Intersecting)
    (hℋup : IsUpperSet (ℋ : Set (Finset α)))
    (hℰdown : IsLowerSet (ℰ : Set (Finset α))) :
    ((ℋ ∩ ℰ).card : ℝ) ≤
      ((ℋ.card : ℝ) / (2 : ℝ) ^ (Fintype.card α - 1)) *
        (Finset.univ.sup' Finset.univ_nonempty
          (fun i : α ↦ ((star ℰ i).card : ℝ))) := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin α
  let n : ℕ := Fintype.card α
  have hn : 1 ≤ n := Fintype.card_pos
  let ℋ' : Finset (Finset (Fin n)) := ℋ.image (Finset.map e.toEmbedding)
  let ℰ' : Finset (Finset (Fin n)) := ℰ.image (Finset.map e.toEmbedding)
  have hℋ'ne : ℋ'.Nonempty := hℋne.image _
  have hℋ'int : (ℋ' : Set (Finset (Fin n))).Intersecting := by
    intro A' hA' B' hB' hdisj
    rw [Finset.mem_coe, Finset.mem_image] at hA' hB'
    rcases hA' with ⟨A, hA, rfl⟩
    rcases hB' with ⟨B, hB, rfl⟩
    exact hℋint hA hB ((Finset.disjoint_map e.toEmbedding).mp hdisj)
  have hℋ'up : IsUpperSet (ℋ' : Set (Finset (Fin n))) := by
    intro A' B' hAB hA'
    rw [Finset.mem_coe, Finset.mem_image] at hA' ⊢
    rcases hA' with ⟨A, hA, rfl⟩
    refine ⟨B'.map e.symm.toEmbedding, hℋup ?_ hA, by ext y; simp⟩
    intro x hx
    rw [Finset.mem_map]
    exact ⟨e x, hAB (Finset.mem_map.mpr ⟨x, hx, rfl⟩), e.symm_apply_apply x⟩
  have hℰ'down : IsLowerSet (ℰ' : Set (Finset (Fin n))) := by
    intro A' B' hBA hA'
    rw [Finset.mem_coe, Finset.mem_image] at hA' ⊢
    rcases hA' with ⟨A, hA, rfl⟩
    refine ⟨B'.map e.symm.toEmbedding, hℰdown ?_ hA, by ext y; simp⟩
    intro x hx
    rw [Finset.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hyA : y ∈ A.map e.toEmbedding := hBA hy
    simpa using hyA
  have hineq := lem_normalized hCLL hn hℋ'ne hℋ'int hℋ'up hℰ'down
  have hinter_card : (ℋ' ∩ ℰ').card = (ℋ ∩ ℰ).card := by
    refine Finset.card_nbij' (fun T ↦ T.map e.symm.toEmbedding)
      (fun S ↦ S.map e.toEmbedding) (fun T hT ↦ ?_) (fun S hS ↦ ?_)
      (fun T _ ↦ by ext y; simp) (fun S _ ↦ by ext x; simp)
    · rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hT
      rcases hT with ⟨⟨A, hA, rfl⟩, ⟨B, hB, hEq⟩⟩
      have hAB : A = B := (Finset.map_injective e.toEmbedding hEq).symm
      have hback : (A.map e.toEmbedding).map e.symm.toEmbedding = A := by ext x; simp
      dsimp only
      rw [Finset.mem_coe, Finset.mem_inter, hback]
      exact ⟨hA, hAB ▸ hB⟩
    · rw [Finset.mem_coe, Finset.mem_inter] at hS
      rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_image, Finset.mem_image]
      exact ⟨⟨S, hS.1, rfl⟩, ⟨S, hS.2, rfl⟩⟩
  have hℋcard : ℋ'.card = ℋ.card :=
    Finset.card_image_of_injective ℋ (Finset.map_injective e.toEmbedding)
  have hstar_card : ∀ j : Fin n, (star ℰ' j).card = (star ℰ (e.symm j)).card := by
    intro j
    refine Finset.card_nbij' (fun T ↦ T.map e.symm.toEmbedding)
      (fun S ↦ S.map e.toEmbedding) (fun T hT ↦ ?_) (fun S hS ↦ ?_)
      (fun T _ ↦ by ext y; simp) (fun S _ ↦ by ext x; simp)
    · rw [Finset.mem_coe, mem_star, Finset.mem_image] at hT
      rcases hT with ⟨⟨A, hA, rfl⟩, hj⟩
      have hback : (A.map e.toEmbedding).map e.symm.toEmbedding = A := by ext x; simp
      dsimp only
      rw [Finset.mem_coe, mem_star, hback]
      exact ⟨hA, by simpa using hj⟩
    · rw [Finset.mem_coe, mem_star] at hS
      rw [Finset.mem_coe, mem_star, Finset.mem_image]
      exact ⟨⟨S, hS.1, rfl⟩, Finset.mem_map.mpr ⟨e.symm j, hS.2, e.apply_symm_apply j⟩⟩
  have hsup_eq :
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun j : Fin n ↦ ((star ℰ' j).card : ℝ))) =
        Finset.univ.sup' Finset.univ_nonempty (fun i : α ↦ ((star ℰ i).card : ℝ)) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [hstar_card j]
      exact Finset.le_sup' (fun i : α ↦ ((star ℰ i).card : ℝ)) (Finset.mem_univ (e.symm j))
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hi : i = e.symm (e i) := (e.symm_apply_apply i).symm
      rw [hi, ← hstar_card (e i)]
      exact Finset.le_sup' (fun j : Fin n ↦ ((star ℰ' j).card : ℝ)) (Finset.mem_univ (e i))
  rwa [hinter_card, hℋcard, hsup_eq] at hineq

end Papers.arxiv_2609_35920

end
