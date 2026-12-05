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

public import Papers.arxiv_2609_35920.NormalizedStar

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Minimum-Influence Witness Inequality and Fishburn's Latent-Subset Theorem

This module proves the minimum-influence witness inequality for downward-closed families avoiding
full-ground pairwise unions and deduces Fishburn's latent-subset theorem: for every $n \ge 1$
and every dual intersecting family $\mathcal{F} \subseteq 2^{[n]}$, there exists $i \in [n]$
with $|\mathcal{F}^L(i)| \ge |\mathcal{F}(i)|$.

All proofs use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). For
general ground size, `thm_witness`, `thm_witness_on`, `thm_fishburn`, and `thm_fishburn_on`
assume `(hCLL : Finset.ChangLiuLiuWeightedStarHypothesis)` (`arXiv:2609.19123v1`, Proposition 5.3);
for ground cardinality at most `3`, `thm_witness_of_card_le_three` and
`thm_fishburn_of_card_le_three` prove the exact same conclusions unconditionally without `hCLL`.

## Main declarations

- `Papers.arxiv_2609_35920.thm_witness_of_bound`: bound-parameterized minimum-influence witness
  inequality from `Finset.HasFourierWeightedStarBoundOn (Fin (Fintype.card α))`.
- `Papers.arxiv_2609_35920.thm_witness`: for $n \ge 2$, any downset $\mathcal{D} \subseteq
  2^{[n]}$ with $A \cup A' \ne [n]$ for all $A, A' \in \mathcal{D}$, any maximal intersecting
  family $\mathcal{B} \subseteq 2^{[n]}$, and any $i \in [n]$ minimizing
  $\mathrm{Inf}_i(\mathbf{1}_{\mathcal{B}})$, one has $2 |\mathcal{B} \cap \mathcal{D}(i)| \le
  |\mathcal{D}(i)|$, conditional on `Finset.ChangLiuLiuWeightedStarHypothesis`.
- `Papers.arxiv_2609_35920.thm_witness_on`: universe-polymorphic form of `thm_witness` over
  any finite ground type $\alpha$ with $|\alpha| \ge 2$.
- `Papers.arxiv_2609_35920.thm_witness_of_card_le_three`: unconditional proof of the
  minimum-influence witness inequality when $2 \le |\alpha| \le 3$.
- `Papers.arxiv_2609_35920.thm_fishburn`, `Papers.arxiv_2609_35920.thm_fishburn_on`:
  Fishburn's latent-subset theorem on `Fin n` ($n \ge 1$) and on any nonempty finite ground type
  $\alpha$, conditional on `Finset.ChangLiuLiuWeightedStarHypothesis`.
- `Papers.arxiv_2609_35920.thm_fishburn_of_card_le_three`: unconditional proof of Fishburn's
  latent-subset theorem when $|\alpha| \le 3$.
- `Papers.arxiv_2609_35920.exists_fano_dualIntersecting_witness`: non-degenerate intended-domain
  check on the 7-point Fano plane (`Fin 7`).
- `Papers.arxiv_2609_35920.exists_nonStar_witness_fin_seven`: joint non-vacuity witness on
  `Fin 7` for `thm_witness` with a non-star maximal intersecting family.
- `Papers.arxiv_2609_35920.exists_not_dualIntersecting_counterexample`: sharpness check on
  `Fin 3` showing that dropping $A \cup A' \ne [n]$ violates $|\mathcal{F}^L(i)| \ge
  |\mathcal{F}(i)|$ at every coordinate.

## Source correspondence

From `fishburn_latent_subsets_proof_.tex` (`arXiv:2609.35920v1`):

- Theorem 3.3 (Eqs. (6)–(8), (10), (11)):
  `thm_witness_of_bound`, `thm_witness`, `thm_witness_on`, `thm_witness_of_card_le_three`.
- Theorem 1.1: `thm_fishburn`, `thm_fishburn_on`, `thm_fishburn_of_card_le_three`.
-/

public section

namespace Papers.arxiv_2609_35920

open PaperLib
open scoped BigOperators BooleanFunction

private noncomputable def projLast {m : ℕ} (S : Finset (Fin (m + 1))) : Finset (Fin m) :=
  S.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn

private def liftLast {m : ℕ} (T : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  insert (Fin.last m) (T.map Fin.castSuccEmb)

private lemma mem_liftLast_last {m : ℕ} (T : Finset (Fin m)) :
    Fin.last m ∈ liftLast T :=
  Finset.mem_insert_self _ _

private lemma mem_liftLast_castSucc {m : ℕ} (T : Finset (Fin m)) (j : Fin m) :
    Fin.castSucc j ∈ liftLast T ↔ j ∈ T := by
  simp [liftLast, Fin.castSucc_ne_last]

private lemma projLast_liftLast {m : ℕ} (T : Finset (Fin m)) :
    projLast (liftLast T) = T := by
  ext j
  simp [projLast, liftLast, Fin.castSucc_ne_last]

private lemma liftLast_projLast {m : ℕ} {S : Finset (Fin (m + 1))} (hx : Fin.last m ∈ S) :
    liftLast (projLast S) = S := by
  ext x
  refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · simp [liftLast, hx]
  · simp [liftLast, projLast, Fin.castSucc_ne_last]

private lemma compl_map_castSucc {m : ℕ} (T : Finset (Fin m)) :
    (T.map Fin.castSuccEmb)ᶜ = liftLast (Tᶜ) := by
  ext x
  refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · simp [liftLast, Fin.castSucc_ne_last]
  · simp [liftLast, Fin.castSucc_ne_last]

private lemma projLast_map_castSucc {m : ℕ} (T : Finset (Fin m)) :
    projLast (T.map Fin.castSuccEmb) = T := by
  ext j
  simp [projLast]

private lemma map_castSucc_projLast {m : ℕ} {S : Finset (Fin (m + 1))} (hx : Fin.last m ∉ S) :
    (projLast S).map Fin.castSuccEmb = S := by
  ext x
  refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · simp [hx]
  · simp [projLast]

private lemma card_star_image_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (𝒜 : Finset (Finset α)) (x : α) :
    (star (𝒜.image (Finset.map e.toEmbedding)) (e x)).card = (star 𝒜 x).card := by
  refine Finset.card_nbij' (fun T ↦ T.map e.symm.toEmbedding) (fun S ↦ S.map e.toEmbedding)
    (fun T hT ↦ ?_) (fun S hS ↦ ?_) (fun T _ ↦ by ext y; simp) (fun S _ ↦ by ext a; simp)
  · rw [Finset.mem_coe, mem_star, Finset.mem_image] at hT
    rcases hT with ⟨⟨A, hA, rfl⟩, hx⟩
    have hback : (A.map e.toEmbedding).map e.symm.toEmbedding = A := by ext a; simp
    dsimp only
    rw [Finset.mem_coe, mem_star, hback]
    exact ⟨hA, by simpa using hx⟩
  · rw [Finset.mem_coe, mem_star] at hS
    rw [Finset.mem_coe, mem_star, Finset.mem_image]
    exact ⟨⟨S, hS.1, rfl⟩, Finset.mem_map.mpr ⟨x, hS.2, rfl⟩⟩

private lemma witness_last {m : ℕ} (hm : 1 ≤ m)
    (hBound : Finset.HasFourierWeightedStarBoundOn (Fin (m + 1)))
    {𝒟 ℬ : Finset (Finset (Fin (m + 1)))}
    (h𝒟down : IsLowerSet (𝒟 : Set (Finset (Fin (m + 1)))))
    (h𝒟union : ∀ A ∈ 𝒟, ∀ A' ∈ 𝒟, A ∪ A' ≠ Finset.univ)
    (hℬmax : ℬ.IsMaxIntersectingFamily)
    (hmin : ∀ j : Fin m,
      BooleanFunction.fourCoordInf (Fin.last m) (BooleanFunction.ofFinset ℬ) ≤
        BooleanFunction.fourCoordInf (Fin.castSucc j) (BooleanFunction.ofFinset ℬ)) :
    2 * (ℬ ∩ star 𝒟 (Fin.last m)).card ≤ (star 𝒟 (Fin.last m)).card := by
  classical
  have hℬpair := (lem_maximal (by omega : 1 ≤ m + 1) ℬ).1.mp hℬmax
  have hℬup : IsUpperSet (ℬ : Set (Finset (Fin (m + 1)))) := hℬpair.1
  have hℬanti := Finset.isAntipodalFamily_iff_mem_iff_notMem_compl.mp hℬpair.2
  let ℰ : Finset (Finset (Fin m)) := Finset.univ.filter fun T ↦ liftLast T ∈ 𝒟
  let ℋ : Finset (Finset (Fin m)) := Finset.univ.filter fun T ↦ T.map Fin.castSuccEmb ∈ ℬ
  let 𝒞 : Finset (Finset (Fin m)) := Finset.univ \ ℋ
  let ℰc : Finset (Finset (Fin m)) := ℰ.complFamily
  have hℰmem : ∀ T : Finset (Fin m), T ∈ ℰ ↔ liftLast T ∈ 𝒟 := fun T ↦ by simp [ℰ]
  have hℋmem : ∀ T : Finset (Fin m), T ∈ ℋ ↔ T.map Fin.castSuccEmb ∈ ℬ := fun T ↦ by simp [ℋ]
  have h𝒞mem : ∀ T : Finset (Fin m), T ∈ 𝒞 ↔ T ∉ ℋ := fun T ↦ by simp [𝒞]
  have h𝒞compl : ∀ T : Finset (Fin m), Tᶜ ∈ 𝒞 ↔ liftLast T ∈ ℬ := by
    intro T
    rw [h𝒞mem, hℋmem, hℬanti, compl_map_castSucc, compl_compl, not_not]
  let φ : Finset (Fin m) → Finset (Fin (m + 1)) := fun T ↦ liftLast (Tᶜ)
  let ψ : Finset (Fin (m + 1)) → Finset (Fin m) := fun S ↦ (projLast S)ᶜ
  have hψφ : ∀ T : Finset (Fin m), ψ (φ T) = T := fun T ↦ by
    simp [φ, ψ, projLast_liftLast]
  have hφψ : ∀ S : Finset (Fin (m + 1)), Fin.last m ∈ S → φ (ψ S) = S := fun S hS ↦ by
    simp only [φ, ψ, compl_compl]
    exact liftLast_projLast hS
  have hcard_star : (star 𝒟 (Fin.last m)).card = ℰc.card := by
    symm
    refine Finset.card_nbij' φ ψ (fun T hT ↦ ?_) (fun S hS ↦ ?_)
      (fun T _ ↦ hψφ T) (fun S hS ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_complFamily_iff, hℰmem] at hT
      exact Finset.mem_coe.mpr (mem_star.mpr ⟨hT, mem_liftLast_last _⟩)
    · rw [Finset.mem_coe, mem_star] at hS
      rw [Finset.mem_coe, Finset.mem_complFamily_iff, hℰmem, compl_compl, liftLast_projLast hS.2]
      exact hS.1
    · rw [Finset.mem_coe, mem_star] at hS
      exact hφψ S hS.2
  have hcard_inter : (ℬ ∩ star 𝒟 (Fin.last m)).card = (ℰc ∩ 𝒞).card := by
    symm
    refine Finset.card_nbij' φ ψ (fun T hT ↦ ?_) (fun S hS ↦ ?_)
      (fun T _ ↦ hψφ T) (fun S hS ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_complFamily_iff, hℰmem] at hT
      have hB : φ T ∈ ℬ := (h𝒞compl (Tᶜ)).mp (by simpa using hT.2)
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hB, mem_star.mpr ⟨hT.1, mem_liftLast_last _⟩⟩)
    · rw [Finset.mem_coe, Finset.mem_inter, mem_star] at hS
      rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_complFamily_iff, hℰmem, compl_compl,
        liftLast_projLast hS.2.2]
      refine ⟨hS.2.1, ?_⟩
      exact (h𝒞compl (projLast S)).mpr ((liftLast_projLast hS.2.2).symm ▸ hS.1)
    · rw [Finset.mem_coe, Finset.mem_inter, mem_star] at hS
      exact hφψ S hS.2.2
  by_cases hℰempty : ℰ = ∅
  · have hℰc_empty : ℰc = ∅ := by
      simp [ℰc, hℰempty]
    rw [hcard_inter, hcard_star, hℰc_empty]
    simp
  · have hℰne : ℰ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hℰempty
    have hℰc_ne : ℰc.Nonempty := by
      obtain ⟨T, hT⟩ := hℰne
      exact ⟨Tᶜ, Finset.mem_complFamily_iff.mpr (by simpa using hT)⟩
    have hℰc_up : IsUpperSet (ℰc : Set (Finset (Fin m))) := by
      intro U V hUV hU
      rw [Finset.mem_coe, Finset.mem_complFamily_iff, hℰmem] at hU ⊢
      have hsub : liftLast (Vᶜ) ⊆ liftLast (Uᶜ) :=
        Finset.insert_subset_insert _
          (Finset.map_subset_map.mpr (Finset.compl_subset_compl.mpr hUV))
      exact h𝒟down hsub hU
    have hℰc_int : (ℰc : Set (Finset (Fin m))).Intersecting := by
      intro U hU V hV hdisj
      rw [Finset.mem_coe, Finset.mem_complFamily_iff, hℰmem] at hU hV
      have huniv := h𝒟union (liftLast (Uᶜ)) hU (liftLast (Vᶜ)) hV
      have hex : ∃ x : Fin (m + 1), x ∉ liftLast (Uᶜ) ∪ liftLast (Vᶜ) := by
        by_contra hnone
        push Not at hnone
        exact huniv (Finset.eq_univ_iff_forall.mpr hnone)
      obtain ⟨x, hx⟩ := hex
      rw [Finset.mem_union, not_or] at hx
      refine Fin.lastCases ?_ (fun j ↦ ?_) x hx
      · rintro ⟨h1, _⟩
        exact h1 (mem_liftLast_last _)
      · rintro ⟨h1, h2⟩
        rw [mem_liftLast_castSucc, Finset.mem_compl, not_not] at h1 h2
        exact Finset.disjoint_left.mp hdisj h1 h2
    have h𝒞down : IsLowerSet (𝒞 : Set (Finset (Fin m))) := by
      intro A B hAB hB
      rw [Finset.mem_coe, h𝒞mem, hℋmem] at hB ⊢
      intro hA
      exact hB (hℬup (Finset.map_subset_map.mpr hAB) hA)
    have hnorm := lem_normalized_of_bound hm hBound hℰc_ne hℰc_int hℰc_up h𝒞down
    have hℬstar_last : (star ℬ (Fin.last m)).card = 𝒞.card := by
      symm
      refine Finset.card_nbij' φ ψ (fun T hT ↦ ?_) (fun S hS ↦ ?_)
        (fun T _ ↦ hψφ T) (fun S hS ↦ ?_)
      · rw [Finset.mem_coe] at hT
        have hB : φ T ∈ ℬ := (h𝒞compl (Tᶜ)).mp (by simpa using hT)
        exact Finset.mem_coe.mpr (mem_star.mpr ⟨hB, mem_liftLast_last _⟩)
      · rw [Finset.mem_coe, mem_star] at hS
        exact Finset.mem_coe.mpr ((h𝒞compl (projLast S)).mpr ((liftLast_projLast hS.2).symm ▸ hS.1))
      · rw [Finset.mem_coe, mem_star] at hS
        exact hφψ S hS.2
    have h𝒞star_le : ∀ j : Fin m, 2 * (star 𝒞 j).card ≤ 2 ^ (m - 1) := by
      intro j
      have hpartℬ : (star ℬ (Fin.castSucc j)).card =
          ((star ℬ (Fin.castSucc j)).filter (fun S ↦ Fin.last m ∈ S)).card +
          ((star ℬ (Fin.castSucc j)).filter (fun S ↦ Fin.last m ∉ S)).card :=
        (Finset.card_filter_add_card_filter_not
          (fun S ↦ Fin.last m ∈ S) (s := star ℬ (Fin.castSucc j))).symm
      have hpart1 : ((star ℬ (Fin.castSucc j)).filter (fun S ↦ Fin.last m ∉ S)).card =
          (star ℋ j).card := by
        symm
        refine Finset.card_nbij' (fun T ↦ T.map Fin.castSuccEmb) projLast
          (fun T hT ↦ ?_) (fun S hS ↦ ?_)
          (fun T _ ↦ projLast_map_castSucc T) (fun S hS ↦ ?_)
        · rw [Finset.mem_coe, mem_star, hℋmem] at hT
          have hnot : Fin.last m ∉ T.map Fin.castSuccEmb := by
            simp [Fin.castSucc_ne_last]
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨mem_star.mpr ⟨hT.1, Finset.mem_map.mpr ⟨j, hT.2, rfl⟩⟩, hnot⟩)
        · rw [Finset.mem_coe, Finset.mem_filter, mem_star] at hS
          rw [Finset.mem_coe, mem_star, hℋmem, map_castSucc_projLast hS.2]
          exact ⟨hS.1.1, Finset.mem_preimage.mpr hS.1.2⟩
        · rw [Finset.mem_coe, Finset.mem_filter] at hS
          exact map_castSucc_projLast hS.2
      have hpart2 : ((star ℬ (Fin.castSucc j)).filter (fun S ↦ Fin.last m ∈ S)).card =
          (𝒞.filter (fun T ↦ j ∉ T)).card := by
        symm
        refine Finset.card_nbij' φ ψ (fun T hT ↦ ?_) (fun S hS ↦ ?_)
          (fun T _ ↦ hψφ T) (fun S hS ↦ ?_)
        · rw [Finset.mem_coe, Finset.mem_filter] at hT
          have hB : φ T ∈ ℬ := (h𝒞compl (Tᶜ)).mp (by simpa using hT.1)
          have hj : Fin.castSucc j ∈ φ T :=
            (mem_liftLast_castSucc (Tᶜ) j).mpr (Finset.mem_compl.mpr hT.2)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨mem_star.mpr ⟨hB, hj⟩, mem_liftLast_last _⟩)
        · rw [Finset.mem_coe, Finset.mem_filter, mem_star] at hS
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨(h𝒞compl (projLast S)).mpr ((liftLast_projLast hS.2).symm ▸ hS.1.1), ?_⟩
          simp [ψ, projLast, hS.1.2]
        · rw [Finset.mem_coe, Finset.mem_filter] at hS
          exact hφψ S hS.2
      have h𝒞part : (star 𝒞 j).card + (𝒞.filter (fun T ↦ j ∉ T)).card = 𝒞.card := by
        rw [star_def]
        exact Finset.card_filter_add_card_filter_not (fun T ↦ j ∈ T) (s := 𝒞)
      have hℋ𝒞sum : (star ℋ j).card + (star 𝒞 j).card = 2 ^ (m - 1) := by
        have hunion : star ℋ j ∪ star 𝒞 j =
            Finset.univ.filter (fun T : Finset (Fin m) ↦ j ∈ T) := by
          ext T
          simp only [Finset.mem_union, mem_star, h𝒞mem, Finset.mem_filter, Finset.mem_univ,
            true_and]
          tauto
        have hdisj : Disjoint (star ℋ j) (star 𝒞 j) := by
          rw [Finset.disjoint_left]
          intro T hT1 hT2
          rw [mem_star] at hT1
          rw [mem_star, h𝒞mem] at hT2
          exact hT2.1 hT1.1
        have hpcard : (Finset.univ.filter (fun T : Finset (Fin m) ↦ j ∈ T)).card =
            2 ^ (m - 1) := by
          let hne : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
          simpa [Fintype.card_fin] using
            (Finset.isMaxIntersectingFamily_principalStar j).card_eq_two_pow_pred
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hpcard]
      have hinf_j := hmin j
      rw [BooleanFunction.fourCoordInf_ofFinset_eq_of_two_le_card
          (by simp [Fintype.card_fin]; omega) hℬmax (Fin.last m),
        BooleanFunction.fourCoordInf_ofFinset_eq_of_two_le_card
          (by simp [Fintype.card_fin]; omega) hℬmax (Fin.castSucc j),
        ← star_eq_starAt, ← star_eq_starAt] at hinf_j
      simp only [Fintype.card_fin] at hinf_j
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1 - 2) := by positivity
      have hcard_le_real : ((star ℬ (Fin.last m)).card : ℝ) ≤
          ((star ℬ (Fin.castSucc j)).card : ℝ) := by
        have hdiv : ((star ℬ (Fin.last m)).card : ℝ) / (2 : ℝ) ^ (m + 1 - 2) ≤
            ((star ℬ (Fin.castSucc j)).card : ℝ) / (2 : ℝ) ^ (m + 1 - 2) := by linarith
        exact (div_le_div_iff_of_pos_right hpow_pos).mp hdiv
      have hcard_le : (star ℬ (Fin.last m)).card ≤ (star ℬ (Fin.castSucc j)).card := by
        exact_mod_cast hcard_le_real
      omega
    have hsup_le : (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        (fun j : Fin m ↦ ((star 𝒞 j).card : ℝ))) ≤ (2 : ℝ) ^ (m - 1) / 2 := by
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have hj_real : 2 * ((star 𝒞 j).card : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
        exact_mod_cast h𝒞star_le j
      linarith
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
    have hpow_ne : (2 : ℝ) ^ (m - 1) ≠ 0 := ne_of_gt hpow_pos
    have hmul_div :
        2 * (((ℰc.card : ℝ) / (2 : ℝ) ^ (m - 1)) * ((2 : ℝ) ^ (m - 1) / 2)) = (ℰc.card : ℝ) := by
      rw [div_mul_div_cancel₀ hpow_ne, mul_div_cancel₀ _ (by norm_num)]
    have hreal_bound : 2 * ((ℰc ∩ 𝒞).card : ℝ) ≤ (ℰc.card : ℝ) := by
      calc
        2 * ((ℰc ∩ 𝒞).card : ℝ)
            ≤ 2 * (((ℰc.card : ℝ) / (2 : ℝ) ^ (m - 1)) *
                (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
                  (fun j : Fin m ↦ ((star 𝒞 j).card : ℝ)))) := by linarith
        _ ≤ 2 * (((ℰc.card : ℝ) / (2 : ℝ) ^ (m - 1)) * ((2 : ℝ) ^ (m - 1) / 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsup_le
                (div_nonneg (Nat.cast_nonneg _) (le_of_lt hpow_pos)))
              (by norm_num)
        _ = (ℰc.card : ℝ) := hmul_div
    have hnat_bound : 2 * (ℰc ∩ 𝒞).card ≤ ℰc.card := by
      exact_mod_cast hreal_bound
    rw [hcard_inter, hcard_star]
    exact hnat_bound

/-- **Minimum-influence witness inequality** on any finite ground type $\alpha$ with
$|\alpha| \ge 2$ from a local weighted star bound `Finset.HasFourierWeightedStarBoundOn (Fin
(Fintype.card α))`. -/
theorem thm_witness_of_bound {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α)
    (hBound : Finset.HasFourierWeightedStarBoundOn (Fin (Fintype.card α)))
    {𝒟 ℬ : Finset (Finset α)} (h𝒟down : IsLowerSet (𝒟 : Set (Finset α)))
    (h𝒟union : ∀ A ∈ 𝒟, ∀ A' ∈ 𝒟, A ∪ A' ≠ Finset.univ)
    (hℬmax : ℬ.IsMaxIntersectingFamily) (i : α)
    (hmin : ∀ j : α,
      BooleanFunction.fourCoordInf i (BooleanFunction.ofFinset ℬ) ≤
        BooleanFunction.fourCoordInf j (BooleanFunction.ofFinset ℬ)) :
    2 * (ℬ ∩ star 𝒟 i).card ≤ (star 𝒟 i).card := by
  classical
  let m : ℕ := Fintype.card α - 1
  have hm : 1 ≤ m := by omega
  have hcard_eq : Fintype.card α = m + 1 := by omega
  have hBound_m : Finset.HasFourierWeightedStarBoundOn (Fin (m + 1)) := by
    rw [← hcard_eq]
    exact hBound
  obtain ⟨e₀⟩ := Fintype.truncEquivFin α
  let e₁ : α ≃ Fin (m + 1) := e₀.trans (finCongr hcard_eq)
  let e : α ≃ Fin (m + 1) := e₁.trans (Equiv.swap (e₁ i) (Fin.last m))
  have hei : e i = Fin.last m := by
    simp [e]
  let 𝒟' : Finset (Finset (Fin (m + 1))) := 𝒟.image (Finset.map e.toEmbedding)
  let ℬ' : Finset (Finset (Fin (m + 1))) := ℬ.image (Finset.map e.toEmbedding)
  have h𝒟'down : IsLowerSet (𝒟' : Set (Finset (Fin (m + 1)))) := by
    intro A' B' hBA hA'
    rw [Finset.mem_coe, Finset.mem_image] at hA' ⊢
    rcases hA' with ⟨A, hA, rfl⟩
    refine ⟨B'.map e.symm.toEmbedding, h𝒟down ?_ hA, by ext y; simp⟩
    intro x hx
    rw [Finset.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hyA : y ∈ A.map e.toEmbedding := hBA hy
    simpa using hyA
  have h𝒟'union : ∀ A' ∈ 𝒟', ∀ B' ∈ 𝒟', A' ∪ B' ≠ Finset.univ := by
    intro A' hA' B' hB' huniv
    rw [Finset.mem_image] at hA' hB'
    rcases hA' with ⟨A, hA, rfl⟩
    rcases hB' with ⟨B, hB, rfl⟩
    apply h𝒟union A hA B hB
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have hxU : e x ∈ A.map e.toEmbedding ∪ B.map e.toEmbedding := huniv.symm ▸ Finset.mem_univ (e x)
    rcases Finset.mem_union.mp hxU with h1 | h2
    · exact Or.inl (by simpa using h1)
    · exact Or.inr (by simpa using h2)
  have hℬ'max : ℬ'.IsMaxIntersectingFamily :=
    (Finset.isMaxIntersectingFamily_map_equiv e ℬ).mpr hℬmax
  have hℬstar_card : ∀ x : α, (star ℬ' (e x)).card = (star ℬ x).card :=
    card_star_image_equiv e ℬ
  have hmin' : ∀ j : Fin m,
      BooleanFunction.fourCoordInf (Fin.last m) (BooleanFunction.ofFinset ℬ') ≤
        BooleanFunction.fourCoordInf (Fin.castSucc j) (BooleanFunction.ofFinset ℬ') := by
    intro j
    let x : α := e.symm (Fin.castSucc j)
    have hx : e x = Fin.castSucc j := e.apply_symm_apply (Fin.castSucc j)
    rw [← hei, ← hx,
      BooleanFunction.fourCoordInf_ofFinset_eq_of_two_le_card
        (by simp [Fintype.card_fin]; omega) hℬ'max (e i),
      BooleanFunction.fourCoordInf_ofFinset_eq_of_two_le_card
        (by simp [Fintype.card_fin]; omega) hℬ'max (e x),
      ← star_eq_starAt, ← star_eq_starAt, hℬstar_card i, hℬstar_card x]
    simp only [Fintype.card_fin]
    have hix := hmin x
    rw [BooleanFunction.fourCoordInf_ofFinset_eq_of_two_le_card hcard hℬmax i,
      BooleanFunction.fourCoordInf_ofFinset_eq_of_two_le_card hcard hℬmax x,
      ← star_eq_starAt, ← star_eq_starAt, hcard_eq] at hix
    exact hix
  have hwit := witness_last hm hBound_m h𝒟'down h𝒟'union hℬ'max hmin'
  rw [← hei] at hwit
  have h𝒟star_card : (star 𝒟' (e i)).card = (star 𝒟 i).card :=
    card_star_image_equiv e 𝒟 i
  have hinter_card : (ℬ' ∩ star 𝒟' (e i)).card = (ℬ ∩ star 𝒟 i).card := by
    refine Finset.card_nbij' (fun T ↦ T.map e.symm.toEmbedding) (fun S ↦ S.map e.toEmbedding)
      (fun T hT ↦ ?_) (fun S hS ↦ ?_) (fun T _ ↦ by ext y; simp) (fun S _ ↦ by ext a; simp)
    · rw [Finset.mem_coe, Finset.mem_inter, mem_star, Finset.mem_image, Finset.mem_image] at hT
      rcases hT with ⟨⟨A, hA, rfl⟩, ⟨B, hB, hEq⟩, hi⟩
      have hAB : A = B := (Finset.map_injective e.toEmbedding hEq).symm
      have hback : (A.map e.toEmbedding).map e.symm.toEmbedding = A := by ext a; simp
      dsimp only
      rw [Finset.mem_coe, Finset.mem_inter, mem_star, hback]
      exact ⟨hA, hAB ▸ hB, by simpa using hi⟩
    · rw [Finset.mem_coe, Finset.mem_inter, mem_star] at hS
      rw [Finset.mem_coe, Finset.mem_inter, mem_star, Finset.mem_image, Finset.mem_image]
      exact ⟨⟨S, hS.1, rfl⟩, ⟨S, hS.2.1, rfl⟩, Finset.mem_map.mpr ⟨i, hS.2.2, rfl⟩⟩
  rwa [hinter_card, h𝒟star_card] at hwit

/-- **Minimum-influence witness inequality** on any finite ground type $\alpha$ with
$|\alpha| \ge 2$, conditional on `Finset.ChangLiuLiuWeightedStarHypothesis`: for every downset
$\mathcal{D} \subseteq 2^\alpha$ with $A \cup A' \ne \alpha$ for all $A, A' \in \mathcal{D}$,
every maximal intersecting family $\mathcal{B} \subseteq 2^\alpha$, and every $i \in \alpha$
minimizing $\mathrm{Inf}_i(\mathbf{1}_{\mathcal{B}})$, one has
$2 |\mathcal{B} \cap \mathcal{D}(i)| \le |\mathcal{D}(i)|$. -/
theorem thm_witness_on (hCLL : Finset.ChangLiuLiuWeightedStarHypothesis)
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : 2 ≤ Fintype.card α)
    {𝒟 ℬ : Finset (Finset α)} (h𝒟down : IsLowerSet (𝒟 : Set (Finset α)))
    (h𝒟union : ∀ A ∈ 𝒟, ∀ A' ∈ 𝒟, A ∪ A' ≠ Finset.univ)
    (hℬmax : ℬ.IsMaxIntersectingFamily) (i : α)
    (hmin : ∀ j : α,
      BooleanFunction.fourCoordInf i (BooleanFunction.ofFinset ℬ) ≤
        BooleanFunction.fourCoordInf j (BooleanFunction.ofFinset ℬ)) :
    2 * (ℬ ∩ star 𝒟 i).card ≤ (star 𝒟 i).card :=
  thm_witness_of_bound hcard (hCLL.hasFourierWeightedStarBoundOn (Fin (Fintype.card α)))
    h𝒟down h𝒟union hℬmax i hmin

/-- **Minimum-influence witness inequality** on `Fin n` ($n \ge 2$), conditional on
`Finset.ChangLiuLiuWeightedStarHypothesis`. -/
theorem thm_witness (hCLL : Finset.ChangLiuLiuWeightedStarHypothesis)
    {n : ℕ} (hn : 2 ≤ n) {𝒟 ℬ : Finset (Finset (Fin n))}
    (h𝒟down : IsLowerSet (𝒟 : Set (Finset (Fin n))))
    (h𝒟union : ∀ A ∈ 𝒟, ∀ A' ∈ 𝒟, A ∪ A' ≠ Finset.univ)
    (hℬmax : ℬ.IsMaxIntersectingFamily) (i : Fin n)
    (hmin : ∀ j : Fin n,
      BooleanFunction.fourCoordInf i (BooleanFunction.ofFinset ℬ) ≤
        BooleanFunction.fourCoordInf j (BooleanFunction.ofFinset ℬ)) :
    2 * (ℬ ∩ star 𝒟 i).card ≤ (star 𝒟 i).card :=
  thm_witness_on hCLL (by simpa [Fintype.card_fin] using hn) h𝒟down h𝒟union hℬmax i hmin

/-- **Unconditional small-dimension witness inequality**: on any finite ground type $\alpha$ with
$2 \le |\alpha| \le 3$, the minimum-influence witness inequality holds in Lean with standard axioms
without assuming `Finset.ChangLiuLiuWeightedStarHypothesis`. -/
theorem thm_witness_of_card_le_three {α : Type*} [Fintype α] [DecidableEq α]
    (hcard2 : 2 ≤ Fintype.card α) (hcard3 : Fintype.card α ≤ 3)
    {𝒟 ℬ : Finset (Finset α)} (h𝒟down : IsLowerSet (𝒟 : Set (Finset α)))
    (h𝒟union : ∀ A ∈ 𝒟, ∀ A' ∈ 𝒟, A ∪ A' ≠ Finset.univ)
    (hℬmax : ℬ.IsMaxIntersectingFamily) (i : α)
    (hmin : ∀ j : α,
      BooleanFunction.fourCoordInf i (BooleanFunction.ofFinset ℬ) ≤
        BooleanFunction.fourCoordInf j (BooleanFunction.ofFinset ℬ)) :
    2 * (ℬ ∩ star 𝒟 i).card ≤ (star 𝒟 i).card :=
  thm_witness_of_bound hcard2
    (Finset.hasFourierWeightedStarBoundOn_of_card_le_three (Fin (Fintype.card α))
      (by simp only [Fintype.card_fin]; exact hcard3))
    h𝒟down h𝒟union hℬmax i hmin

private lemma fishburn_of_bound {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (hBound : Finset.HasFourierWeightedStarBoundOn (Fin (Fintype.card α)))
    {ℱ : Finset (Finset α)} (hℱ : IsDualIntersecting ℱ) :
    ∃ i : α, (star ℱ i).card ≤ (latentStar ℱ i).card := by
  classical
  by_cases hℱempty : ℱ = ∅
  · obtain ⟨i⟩ := ‹Nonempty α›
    exact ⟨i, by simp [hℱempty, star_def]⟩
  · have hℱne : ℱ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hℱempty
    obtain ⟨A, hA⟩ := hℱne
    obtain ⟨x, hxA, _⟩ := Finset.not_disjoint_iff.mp (hℱ.intersecting hA hA)
    have hAne : A ≠ Finset.univ := fun huniv ↦
      hℱ.union_ne_univ hA hA (by rw [huniv, Finset.union_self])
    have hy_ex : ∃ y : α, y ∉ A := by
      by_contra hnone
      push Not at hnone
      exact hAne (Finset.eq_univ_iff_forall.mpr hnone)
    obtain ⟨y, hyA⟩ := hy_ex
    have hxy : x ≠ y := fun hEq ↦ hyA (hEq ▸ hxA)
    have hcard2 : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨x, y, hxy⟩
    let 𝒟 : Finset (Finset α) := ℱ.biUnion Finset.powerset
    have h𝒟down : IsLowerSet (𝒟 : Set (Finset α)) := by
      intro X Y hXY hY
      rw [Finset.mem_coe, Finset.mem_biUnion] at hY ⊢
      rcases hY with ⟨B, hB, hYB⟩
      exact ⟨B, hB, Finset.mem_powerset.mpr (hXY.trans (Finset.mem_powerset.mp hYB))⟩
    have h𝒟union : ∀ X ∈ 𝒟, ∀ Y ∈ 𝒟, X ∪ Y ≠ Finset.univ := by
      intro X hX Y hY huniv
      rw [Finset.mem_biUnion] at hX hY
      rcases hX with ⟨A₁, hA₁, hXA₁⟩
      rcases hY with ⟨A₂, hA₂, hYA₂⟩
      have hsub : Finset.univ ⊆ A₁ ∪ A₂ := by
        rw [← huniv]
        exact Finset.union_subset_union
          (Finset.mem_powerset.mp hXA₁) (Finset.mem_powerset.mp hYA₂)
      exact hℱ.union_ne_univ hA₁ hA₂
        (Finset.eq_univ_iff_forall.mpr fun z ↦ hsub (Finset.mem_univ z))
    obtain ⟨ℬ, hℱℬ, hℬmax⟩ := hℱ.intersecting.exists_isMaxIntersectingFamily
    obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ
      (fun j : α ↦ BooleanFunction.fourCoordInf j (BooleanFunction.ofFinset ℬ))
      Finset.univ_nonempty
    have hwit := thm_witness_of_bound hcard2 hBound h𝒟down h𝒟union hℬmax i
      (fun j ↦ hmin j (Finset.mem_univ j))
    have hsub : star ℱ i ⊆ ℬ ∩ star 𝒟 i := by
      intro B hB
      rw [mem_star] at hB
      refine Finset.mem_inter.mpr ⟨hℱℬ hB.1, mem_star.mpr ⟨?_, hB.2⟩⟩
      exact Finset.mem_biUnion.mpr ⟨B, hB.1, Finset.mem_powerset.mpr Finset.Subset.rfl⟩
    have hsub_card : (star ℱ i).card ≤ (ℬ ∩ star 𝒟 i).card :=
      Finset.card_le_card hsub
    have hpart : (star 𝒟 i).card = (star ℱ i).card + (latentStar ℱ i).card := by
      rw [star_eq_starAt]
      exact (card_star_add_card_latentStar ℱ i).symm
    exact ⟨i, by omega⟩

/-- **Fishburn's latent-subset theorem** on any nonempty finite ground type $\alpha$, conditional on
`Finset.ChangLiuLiuWeightedStarHypothesis`: for every dual intersecting family
$\mathcal{F} \subseteq 2^\alpha$, there exists $i \in \alpha$ such that
$|\mathcal{F}^L(i)| \ge |\mathcal{F}(i)|$. -/
theorem thm_fishburn_on (hCLL : Finset.ChangLiuLiuWeightedStarHypothesis)
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ℱ : Finset (Finset α)} (hℱ : IsDualIntersecting ℱ) :
    ∃ i : α, (star ℱ i).card ≤ (latentStar ℱ i).card :=
  fishburn_of_bound (hCLL.hasFourierWeightedStarBoundOn (Fin (Fintype.card α))) hℱ

/-- **Fishburn's latent-subset theorem**, conditional on `Finset.ChangLiuLiuWeightedStarHypothesis`:
for every $n \ge 1$ and every dual intersecting family $\mathcal{F} \subseteq 2^{[n]}$, there
exists $i \in [n]$ such that $|\mathcal{F}^L(i)| \ge |\mathcal{F}(i)|$. -/
theorem thm_fishburn (hCLL : Finset.ChangLiuLiuWeightedStarHypothesis)
    {n : ℕ} (hn : 1 ≤ n) {ℱ : Finset (Finset (Fin n))} (hℱ : IsDualIntersecting ℱ) :
    ∃ i : Fin n, (star ℱ i).card ≤ (latentStar ℱ i).card := by
  let hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact thm_fishburn_on hCLL hℱ

/-- **Unconditional small-dimension Fishburn theorem**: on any nonempty finite ground type $\alpha$
with $|\alpha| \le 3$, Fishburn's latent-subset inequality holds in Lean with standard axioms
without assuming `Finset.ChangLiuLiuWeightedStarHypothesis`. -/
theorem thm_fishburn_of_card_le_three {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (hcard : Fintype.card α ≤ 3) {ℱ : Finset (Finset α)} (hℱ : IsDualIntersecting ℱ) :
    ∃ i : α, (star ℱ i).card ≤ (latentStar ℱ i).card :=
  fishburn_of_bound
    (Finset.hasFourierWeightedStarBoundOn_of_card_le_three (Fin (Fintype.card α))
      (by simp only [Fintype.card_fin]; exact hcard))
    hℱ

private def fanoPlaneFinSeven : Finset (Finset (Fin 7)) :=
  {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}}

/-- **Non-degenerate intended-domain sanity check on `Fin 7`**: the 7-line Fano plane is a
non-star dual intersecting family on `Fin 7` in which every coordinate $i \in [7]$ satisfies
$|\mathcal{F}(i)| = 3 < 7 = |\mathcal{F}^L(i)|$. -/
theorem exists_fano_dualIntersecting_witness :
    ∃ ℱ : Finset (Finset (Fin 7)),
      IsDualIntersecting ℱ ∧
      (∀ x : Fin 7, ∃ A ∈ ℱ, x ∉ A) ∧
      (∀ i : Fin 7, (star ℱ i).card = 3 ∧ (latentStar ℱ i).card = 7) := by
  refine ⟨fanoPlaneFinSeven, isDualIntersecting_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro A hA A' hA'
    fin_cases hA <;> fin_cases hA' <;> decide
  · intro A hA A' hA'
    fin_cases hA <;> fin_cases hA' <;> decide
  · intro x
    fin_cases x
    · exact ⟨{1, 2, 4}, by decide, by decide⟩
    · exact ⟨{2, 3, 5}, by decide, by decide⟩
    · exact ⟨{3, 4, 6}, by decide, by decide⟩
    · exact ⟨{4, 5, 0}, by decide, by decide⟩
    · exact ⟨{5, 6, 1}, by decide, by decide⟩
    · exact ⟨{6, 0, 2}, by decide, by decide⟩
    · exact ⟨{0, 1, 3}, by decide, by decide⟩
  · intro i
    simp only [star_def, latentStar_def, lowerLatent_def]
    fin_cases i <;> decide

/-- **Joint non-vacuity check for `thm_witness` on `Fin 7`**: the Fano downset `𝒟` and the
non-star majority family `ℬ = {S : Finset (Fin 7) | 2 ≤ (S ∩ {0, 1, 2}).card}` with
minimum-influence coordinate `i = 3` jointly satisfy all hypotheses of `thm_witness` and the
conclusion `2 * (ℬ ∩ star 𝒟 3).card ≤ (star 𝒟 3).card` (`2 ≤ 10`). -/
theorem exists_nonStar_witness_fin_seven :
    ∃ (𝒟 ℬ : Finset (Finset (Fin 7))) (i : Fin 7),
      IsLowerSet (𝒟 : Set (Finset (Fin 7))) ∧
      (∀ A ∈ 𝒟, ∀ A' ∈ 𝒟, A ∪ A' ≠ Finset.univ) ∧
      ℬ.IsMaxIntersectingFamily ∧
      (∀ x : Fin 7, ∃ B ∈ ℬ, x ∉ B) ∧
      (∀ j : Fin 7,
        BooleanFunction.fourCoordInf i (BooleanFunction.ofFinset ℬ) ≤
          BooleanFunction.fourCoordInf j (BooleanFunction.ofFinset ℬ)) ∧
      2 * (ℬ ∩ star 𝒟 i).card ≤ (star 𝒟 i).card := by
  let T : Finset (Fin 7) := {0, 1, 2}
  let 𝒟 : Finset (Finset (Fin 7)) := fanoPlaneFinSeven.biUnion Finset.powerset
  let ℬ : Finset (Finset (Fin 7)) := Finset.univ.filter fun S : Finset (Fin 7) ↦ 2 ≤ (S ∩ T).card
  have hℬmem : ∀ S : Finset (Fin 7), S ∈ ℬ ↔ 2 ≤ (S ∩ T).card := fun S ↦ by simp [ℬ]
  have h𝒟down : IsLowerSet (𝒟 : Set (Finset (Fin 7))) := by
    intro X Y hXY hY
    rw [Finset.mem_coe, Finset.mem_biUnion] at hY ⊢
    rcases hY with ⟨L, hL, hYL⟩
    exact ⟨L, hL, Finset.mem_powerset.mpr (hXY.trans (Finset.mem_powerset.mp hYL))⟩
  have hLcard : ∀ L ∈ fanoPlaneFinSeven, L.card = 3 := by
    intro L hL
    simp only [fanoPlaneFinSeven, Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have h𝒟union : ∀ X ∈ 𝒟, ∀ Y ∈ 𝒟, X ∪ Y ≠ Finset.univ := by
    intro X hX Y hY huniv
    rw [Finset.mem_biUnion] at hX hY
    rcases hX with ⟨L₁, hL₁, hXL₁⟩
    rcases hY with ⟨L₂, hL₂, hYL₂⟩
    have hsub : X ∪ Y ⊆ L₁ ∪ L₂ :=
      Finset.union_subset_union (Finset.mem_powerset.mp hXL₁) (Finset.mem_powerset.mp hYL₂)
    have hcard : (X ∪ Y).card ≤ 6 := calc
      (X ∪ Y).card ≤ (L₁ ∪ L₂).card := Finset.card_le_card hsub
      _ ≤ L₁.card + L₂.card := Finset.card_union_le L₁ L₂
      _ = 6 := by rw [hLcard L₁ hL₁, hLcard L₂ hL₂]
    have h7 : (Finset.univ : Finset (Fin 7)).card = 7 := by simp [Fintype.card_fin]
    rw [huniv, h7] at hcard
    omega
  have hℬup : IsUpperSet (ℬ : Set (Finset (Fin 7))) := by
    intro A B hAB hA
    rw [Finset.mem_coe, hℬmem] at hA ⊢
    exact hA.trans (Finset.card_le_card (Finset.inter_subset_inter_right hAB))
  have hℬanti : ℬ.IsAntipodalFamily := by
    rw [Finset.isAntipodalFamily_iff_mem_iff_notMem_compl]
    intro S
    rw [hℬmem, hℬmem]
    have hpart : (S ∩ T).card + (Sᶜ ∩ T).card = T.card := by
      have hdisj : Disjoint (S ∩ T) (Sᶜ ∩ T) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_compl.mp (Finset.mem_inter.mp hx2).1) (Finset.mem_inter.mp hx1).1
      have hunion : (S ∩ T) ∪ (Sᶜ ∩ T) = T := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        by_cases hx : x ∈ S <;> simp [hx]
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hT3 : T.card = 3 := by
      dsimp only [T]
      rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
    omega
  have hℬmax : ℬ.IsMaxIntersectingFamily :=
    (lem_maximal (by decide : 1 ≤ 7) ℬ).1.mpr ⟨hℬup, hℬanti⟩
  have h12mem : ({1, 2} : Finset (Fin 7)) ∈ ℬ := by
    rw [hℬmem]
    have heq : ({1, 2} : Finset (Fin 7)) ∩ T = {1, 2} :=
      Finset.inter_eq_left.mpr (by dsimp only [T]; intro x hx; fin_cases hx <;> decide)
    rw [heq, Finset.card_pair (by decide)]
  have h02mem : ({0, 2} : Finset (Fin 7)) ∈ ℬ := by
    rw [hℬmem]
    have heq : ({0, 2} : Finset (Fin 7)) ∩ T = {0, 2} :=
      Finset.inter_eq_left.mpr (by dsimp only [T]; intro x hx; fin_cases hx <;> decide)
    rw [heq, Finset.card_pair (by decide)]
  have h01mem : ({0, 1} : Finset (Fin 7)) ∈ ℬ := by
    rw [hℬmem]
    have heq : ({0, 1} : Finset (Fin 7)) ∩ T = {0, 1} :=
      Finset.inter_eq_left.mpr (by dsimp only [T]; intro x hx; fin_cases hx <;> decide)
    rw [heq, Finset.card_pair (by decide)]
  have hnonstar : ∀ x : Fin 7, ∃ B ∈ ℬ, x ∉ B := fun x ↦ by
    by_cases hx0 : x = 0
    · subst hx0
      exact ⟨{1, 2}, h12mem, by decide⟩
    · by_cases hx1 : x = 1
      · subst hx1
        exact ⟨{0, 2}, h02mem, by decide⟩
      · exact ⟨{0, 1}, h01mem, by simp [hx0, hx1]⟩
  have hinf3 : BooleanFunction.fourCoordInf (3 : Fin 7) (BooleanFunction.ofFinset ℬ) = 0 := by
    rw [BooleanFunction.fourCoordInf_eq_sum_abs_sub 3 (BooleanFunction.ofFinset_zero_or_one ℬ)]
    suffices hsum :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 7) ↦ (3 : Fin 7) ∉ S),
          |BooleanFunction.ofFinset ℬ ((BooleanFunction.boolSupportOrderIso (Fin 7)).symm
              (insert 3 S)) -
            BooleanFunction.ofFinset ℬ ((BooleanFunction.boolSupportOrderIso (Fin 7)).symm S)|) =
          0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    simp only [BooleanFunction.ofFinset_boolSupportOrderIso_symm, hℬmem]
    have h3T : (3 : Fin 7) ∉ T := by decide
    have hinter_eq : insert (3 : Fin 7) S ∩ T = S ∩ T := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxS, hxT⟩
        · exact absurd hxT h3T
        · exact ⟨hxS, hxT⟩
      · rintro ⟨hxS, hxT⟩
        exact ⟨Or.inr hxS, hxT⟩
    rw [hinter_eq]
    split_ifs <;> norm_num
  have hmin3 : ∀ j : Fin 7,
      BooleanFunction.fourCoordInf (3 : Fin 7) (BooleanFunction.ofFinset ℬ) ≤
        BooleanFunction.fourCoordInf j (BooleanFunction.ofFinset ℬ) := fun j ↦ by
    rw [hinf3]
    exact BooleanFunction.fourCoordInf_nonneg j _
  have hsub_single : ℬ ∩ star 𝒟 3 ⊆ ({({0, 1, 3} : Finset (Fin 7))} : Finset (Finset (Fin 7))) := by
    intro S hS
    rw [Finset.mem_inter, mem_star, hℬmem, Finset.mem_biUnion] at hS
    rcases hS with ⟨hST, ⟨L, hL, hSL⟩, h3S⟩
    have hSL' : S ⊆ L := Finset.mem_powerset.mp hSL
    have h3L : (3 : Fin 7) ∈ L := hSL' h3S
    have h2L : 2 ≤ (L ∩ T).card :=
      hST.trans (Finset.card_le_card (Finset.inter_subset_inter_right hSL'))
    have hL013 : L = {0, 1, 3} := by
      simp only [fanoPlaneFinSeven, Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact absurd h3L (by decide)
      · have hle1 : (({2, 3, 5} : Finset (Fin 7)) ∩ T).card ≤ 1 := by
          have hs : ({2, 3, 5} : Finset (Fin 7)) ∩ T ⊆ {2} := fun x hx ↦ by
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, T] at hx ⊢
            rcases hx with ⟨rfl | rfl | rfl, h2⟩ <;> first | rfl | exact absurd h2 (by decide)
          exact (Finset.card_le_card hs).trans (by simp)
        omega
      · have hle1 : (({3, 4, 6} : Finset (Fin 7)) ∩ T).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro x hx
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, T] at hx
          rcases hx with ⟨rfl | rfl | rfl, h2⟩ <;> exact absurd h2 (by decide)
        omega
      · exact absurd h3L (by decide)
      · exact absurd h3L (by decide)
      · exact absurd h3L (by decide)
    subst hL013
    have hsub01 : ({0, 1} : Finset (Fin 7)) ⊆ S := by
      have hinter_sub : S ∩ T ⊆ ({0, 1} : Finset (Fin 7)) := fun x hx ↦ by
        have hxL := hSL' (Finset.mem_inter.mp hx).1
        have hxT := (Finset.mem_inter.mp hx).2
        simp only [Finset.mem_insert, Finset.mem_singleton, T] at hxL hxT ⊢
        rcases hxL with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hxT (by decide)
      have hcard_eq : (S ∩ T).card = ({0, 1} : Finset (Fin 7)).card := by
        have h2 : ({0, 1} : Finset (Fin 7)).card = 2 := Finset.card_pair (by decide)
        have hle := Finset.card_le_card hinter_sub
        omega
      have heq : S ∩ T = {0, 1} :=
        Finset.eq_of_subset_of_card_le hinter_sub (le_of_eq hcard_eq.symm)
      rw [← heq]
      exact Finset.inter_subset_left
    have h013_sub : ({0, 1, 3} : Finset (Fin 7)) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hsub01 (by decide)
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact hsub01 (by decide)
        · rw [Finset.mem_singleton.mp hx'']
          exact h3S
    exact Finset.mem_singleton.mpr (Finset.Subset.antisymm hSL' h013_sub)
  have hle1 : (ℬ ∩ star 𝒟 3).card ≤ 1 :=
    (Finset.card_le_card hsub_single).trans (by simp)
  have hm013 : ({0, 1, 3} : Finset (Fin 7)) ∈ star 𝒟 3 := by
    rw [mem_star]
    exact ⟨Finset.mem_biUnion.mpr ⟨{0, 1, 3}, by decide, Finset.mem_powerset.mpr Finset.Subset.rfl⟩,
      by decide⟩
  have hm235 : ({2, 3, 5} : Finset (Fin 7)) ∈ star 𝒟 3 := by
    rw [mem_star]
    exact ⟨Finset.mem_biUnion.mpr ⟨{2, 3, 5}, by decide, Finset.mem_powerset.mpr Finset.Subset.rfl⟩,
      by decide⟩
  have hsub2 : ({{0, 1, 3}, {2, 3, 5}} : Finset (Finset (Fin 7))) ⊆ star 𝒟 3 := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl <;> assumption
  have h2ne : ({0, 1, 3} : Finset (Fin 7)) ≠ {2, 3, 5} := by decide
  have h2eq : ({{0, 1, 3}, {2, 3, 5}} : Finset (Finset (Fin 7))).card = 2 := Finset.card_pair h2ne
  have hge2 : 2 ≤ (star 𝒟 3).card := h2eq ▸ Finset.card_le_card hsub2
  exact ⟨𝒟, ℬ, 3, h𝒟down, h𝒟union, hℬmax, hnonstar, hmin3, by omega⟩

/-- **Sharpness of the dual-union condition on `Fin 3`**: the maximal intersecting triangle family
$\mathcal{F} = \{\{0, 1\}, \{0, 2\}, \{1, 2\}, \{0, 1, 2\}\}$ is intersecting, fails to be dual
intersecting, and satisfies $|\mathcal{F}^L(i)| = 1 < 3 = |\mathcal{F}(i)|$ for every
$i \in [3]$. -/
theorem exists_not_dualIntersecting_counterexample :
    ∃ ℱ : Finset (Finset (Fin 3)),
      (ℱ : Set (Finset (Fin 3))).Intersecting ∧
      ¬ IsDualIntersecting ℱ ∧
      (∀ i : Fin 3, (latentStar ℱ i).card < (star ℱ i).card) := by
  let ℱ : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}
  refine ⟨ℱ, ?_, ?_, ?_⟩
  · intro A hA A' hA'
    revert A hA A' hA'
    decide
  · intro hdual
    exact hdual.union_ne_univ (by decide : ({0, 1} : Finset (Fin 3)) ∈ ℱ)
      (by decide : ({1, 2} : Finset (Fin 3)) ∈ ℱ) (by decide)
  · simp only [star_def, latentStar_def, lowerLatent_def]
    decide

end Papers.arxiv_2609_35920

end
