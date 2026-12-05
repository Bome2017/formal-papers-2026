module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, "Exact Dominion of the
   Prism Graph: Enumeration by Congruence Class via Cyclic Words", arXiv:2601.03488,
   https://arxiv.org/abs/2601.03488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2601_03488.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Normalized Flexibility and Composite Robustness Invariants

Formalizes the normalized dominion-based flexibility parameters (`eta`, `flexibilityBase`,
`dominionDensity`) and composite structural robustness indices (`dominatingSetDensity`, `cri`,
`sfi`, `minDomOverlap`, `rri`, `maxDomLoad`, `ldi`) on finite `SimpleGraph`s from Section 4 of
Julian Allagan, *"Exact Dominion of the Prism Graph: Enumeration by Congruence Class via Cyclic
Words"* (`arXiv:2601.03488`), together with nonnegativity bounds and graph-isomorphism invariance.

## Main declarations

- **Normalized flexibility parameters**: `eta`, `flexibilityBase`, `dominionDensity`,
  `eta_nonneg`, `one_le_flexibilityBase`, `dominionDensity_nonneg`,
  `eta_eq_zero_of_dominion_eq_one`, `flexibilityBase_eq_one_of_dominion_eq_one`,
  `iso_eta_eq`, `iso_flexibilityBase_eq`, `iso_dominionDensity_eq`.
- **Composite robustness indices**: `dominatingSetDensity`, `cri`, `sfi`, `minDomOverlap`,
  `minDomOverlap_eq_one_of_dominion_eq_one`, `minDomOverlap_nonneg`, `minDomOverlap_le_one`,
  `rri`, `rri_nonneg`, `rri_eq_zero_of_dominion_eq_one`, `maxDomLoad`, `one_le_maxDomLoad`,
  `maxDomLoad_le_dominion`, `ldi`, `one_le_ldi`, `iso_dominatingSetDensity_eq`, `iso_cri_eq`,
  `iso_sfi_eq`, `iso_minDomOverlap_eq`, `iso_rri_eq`, `iso_maxDomLoad_eq`, `iso_ldi_eq`.

## Source correspondence

- `eta`, `flexibilityBase`, `dominionDensity`: Definition `\label{def:flex-params}` (Section 4.1).
- `dominatingSetDensity`, `cri`, `sfi`, `minDomOverlap`, `rri`, `maxDomLoad`, `ldi`:
  Section 4.2 and Appendix A.3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_03488

open SimpleGraph

/-! ### 1. Normalized Flexibility Parameters -/

section NormalizedFlexibility

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Logarithmic dominion growth per dominator $\eta(G) = \log_2 \zeta(G) / \gamma(G)$. -/
noncomputable def eta (G : SimpleGraph V) : ℝ :=
  Real.logb 2 (dominion G) / (G.dominationNumber : ℝ)

lemma eta_def (G : SimpleGraph V) :
    eta G = Real.logb 2 (dominion G) / (G.dominationNumber : ℝ) := rfl

/-- Multiplicative dominion growth per dominator $\mathcal{E}(G) = \zeta(G)^{1/\gamma(G)}$. -/
noncomputable def flexibilityBase (G : SimpleGraph V) : ℝ :=
  (dominion G : ℝ) ^ ((1 : ℝ) / (G.dominationNumber : ℝ))

lemma flexibilityBase_def (G : SimpleGraph V) :
    flexibilityBase G = (dominion G : ℝ) ^ ((1 : ℝ) / (G.dominationNumber : ℝ)) := rfl

/-- Dominion density per vertex $\rho(G) = \zeta(G) / |V(G)|$. -/
noncomputable def dominionDensity (G : SimpleGraph V) : ℝ :=
  (dominion G : ℝ) / (Fintype.card V : ℝ)

lemma dominionDensity_def (G : SimpleGraph V) :
    dominionDensity G = (dominion G : ℝ) / (Fintype.card V : ℝ) := rfl

lemma eta_nonneg (G : SimpleGraph V) : 0 ≤ eta G := by
  rw [eta_def]
  have h1 : (1 : ℝ) ≤ (dominion G : ℝ) := by exact_mod_cast one_le_dominion G
  exact div_nonneg (Real.logb_nonneg (by norm_num) h1) (Nat.cast_nonneg _)

lemma one_le_flexibilityBase (G : SimpleGraph V) : 1 ≤ flexibilityBase G := by
  rw [flexibilityBase_def]
  have h1 : (1 : ℝ) ≤ (dominion G : ℝ) := by exact_mod_cast one_le_dominion G
  exact Real.one_le_rpow h1 (div_nonneg zero_le_one (Nat.cast_nonneg _))

lemma dominionDensity_nonneg (G : SimpleGraph V) : 0 ≤ dominionDensity G := by
  rw [dominionDensity_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma eta_eq_zero_of_dominion_eq_one {G : SimpleGraph V} (h : dominion G = 1) : eta G = 0 := by
  simp [eta_def, h]

lemma flexibilityBase_eq_one_of_dominion_eq_one {G : SimpleGraph V} (h : dominion G = 1) :
    flexibilityBase G = 1 := by
  simp [flexibilityBase_def, h]

lemma iso_eta_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : eta G = eta H := by
  rw [eta_def, eta_def, Iso.dominion_eq e, e.dominationNumber_eq]

lemma iso_flexibilityBase_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    flexibilityBase G = flexibilityBase H := by
  rw [flexibilityBase_def, flexibilityBase_def, Iso.dominion_eq e, e.dominationNumber_eq]

lemma iso_dominionDensity_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    dominionDensity G = dominionDensity H := by
  rw [dominionDensity_def, dominionDensity_def, Iso.dominion_eq e, e.card_eq]

end NormalizedFlexibility

/-! ### 2. Composite Robustness Indices -/

section CompositeRobustness

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Dominating-set density $p_\gamma(G) = \zeta(G) / \binom{|V(G)|}{\gamma(G)}$. -/
noncomputable def dominatingSetDensity (G : SimpleGraph V) : ℝ :=
  (dominion G : ℝ) / (Nat.choose (Fintype.card V) G.dominationNumber : ℝ)

lemma dominatingSetDensity_def (G : SimpleGraph V) :
    dominatingSetDensity G =
      (dominion G : ℝ) / (Nat.choose (Fintype.card V) G.dominationNumber : ℝ) := rfl

lemma dominatingSetDensity_nonneg (G : SimpleGraph V) : 0 ≤ dominatingSetDensity G := by
  rw [dominatingSetDensity_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma iso_dominatingSetDensity_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    dominatingSetDensity G = dominatingSetDensity H := by
  rw [dominatingSetDensity_def, dominatingSetDensity_def, Iso.dominion_eq e,
    e.card_eq, e.dominationNumber_eq]

/-- Connectivity-weighted redundancy index $\mathrm{CRI}(G) = \kappa_v(G)\, p_\gamma(G)$. -/
noncomputable def cri (G : SimpleGraph V) : ℝ :=
  (G.vertexConnectivity.toNat : ℝ) * dominatingSetDensity G

lemma cri_def (G : SimpleGraph V) :
    cri G = (G.vertexConnectivity.toNat : ℝ) * dominatingSetDensity G := rfl

lemma cri_nonneg (G : SimpleGraph V) : 0 ≤ cri G :=
  mul_nonneg (Nat.cast_nonneg _) (dominatingSetDensity_nonneg G)

lemma iso_cri_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : cri G = cri H := by
  rw [cri_def, cri_def, e.vertexConnectivity_eq, iso_dominatingSetDensity_eq e]

/-- Spectral flexibility index $\mathrm{SFI}(G) = \lambda_2(G)\, \eta(G)$. -/
noncomputable def sfi (G : SimpleGraph V) : ℝ :=
  G.algebraicConnectivity * eta G

lemma sfi_def (G : SimpleGraph V) :
    sfi G = G.algebraicConnectivity * eta G := rfl

lemma sfi_nonneg (G : SimpleGraph V) : 0 ≤ sfi G :=
  mul_nonneg (G.algebraicConnectivity_nonneg) (eta_nonneg G)

lemma iso_sfi_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : sfi G = sfi H := by
  rw [sfi_def, sfi_def, e.algebraicConnectivity_eq, iso_eta_eq e]

/-- Distinct pairs of minimum dominating finsets of `G`. -/
noncomputable def distinctMinDomPairs (G : SimpleGraph V) :
    Finset (Finset V × Finset V) := by
  classical
  let M := G.dominatingSetsOfCard G.dominationNumber
  exact (M ×ˢ M).filter fun p ↦ p.1 ≠ p.2

lemma distinctMinDomPairs_nonempty_iff (G : SimpleGraph V) :
    (distinctMinDomPairs G).Nonempty ↔ 2 ≤ dominion G := by
  classical
  rw [dominion_def, SimpleGraph.dominationCount_def]
  set M := G.dominatingSetsOfCard G.dominationNumber
  constructor
  · rintro ⟨⟨S, T⟩, hp⟩
    rw [distinctMinDomPairs, Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.one_lt_card.mpr ⟨S, hp.1.1, T, hp.1.2, hp.2⟩
  · intro hcard
    obtain ⟨S, hS, T, hT, hST⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
    refine ⟨(S, T), ?_⟩
    simp [distinctMinDomPairs, M, hS, hT, hST]

/-- Minimum normalized intersection overlap $\omega(G)$ between distinct minimum dominating sets,
set to `1` when $\zeta(G) = 1$. -/
noncomputable def minDomOverlap (G : SimpleGraph V) : ℝ := by
  classical
  exact if h : (distinctMinDomPairs G).Nonempty then
    (((distinctMinDomPairs G).inf' h fun p ↦ (p.1 ∩ p.2).card : ℕ) : ℝ) / (G.dominationNumber : ℝ)
  else
    1

lemma minDomOverlap_eq_one_of_dominion_eq_one {G : SimpleGraph V} (h : dominion G = 1) :
    minDomOverlap G = 1 := by
  classical
  have hnot : ¬ (distinctMinDomPairs G).Nonempty := by
    rw [distinctMinDomPairs_nonempty_iff]
    omega
  simp [minDomOverlap, hnot]

lemma minDomOverlap_nonneg (G : SimpleGraph V) : 0 ≤ minDomOverlap G := by
  classical
  simp only [minDomOverlap]
  split_ifs with h
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact zero_le_one

lemma minDomOverlap_le_one (G : SimpleGraph V) : minDomOverlap G ≤ 1 := by
  classical
  simp only [minDomOverlap]
  by_cases h : (distinctMinDomPairs G).Nonempty
  · simp only [h, ↓reduceDIte]
    have hp₀ := h.choose_spec
    have hp₀' := hp₀
    dsimp only [distinctMinDomPairs] at hp₀'
    rw [Finset.mem_filter, Finset.mem_product] at hp₀'
    have hS : h.choose.1.card = G.dominationNumber :=
      ((G.mem_dominatingSetsOfCard _ h.choose.1).mp hp₀'.1.1).2
    have hinf : (distinctMinDomPairs G).inf' h (fun p ↦ (p.1 ∩ p.2).card) ≤ G.dominationNumber := by
      calc
        (distinctMinDomPairs G).inf' h (fun p ↦ (p.1 ∩ p.2).card) ≤
            (h.choose.1 ∩ h.choose.2).card :=
          Finset.inf'_le (fun p ↦ (p.1 ∩ p.2).card) hp₀
        _ ≤ h.choose.1.card := Finset.card_le_card Finset.inter_subset_left
        _ = G.dominationNumber := hS
    by_cases hγ : G.dominationNumber = 0
    · simp [hγ]
    · have hγ_pos : (0 : ℝ) < (G.dominationNumber : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hγ)
      exact (div_le_one hγ_pos).mpr (Nat.cast_le.mpr hinf)
  · simp [h]

lemma iso_minDomOverlap_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    minDomOverlap G = minDomOverlap H := by
  classical
  simp only [minDomOverlap]
  have hiff : (distinctMinDomPairs G).Nonempty ↔ (distinctMinDomPairs H).Nonempty := by
    rw [distinctMinDomPairs_nonempty_iff, distinctMinDomPairs_nonempty_iff, Iso.dominion_eq e]
  by_cases hG : (distinctMinDomPairs G).Nonempty
  · have hH : (distinctMinDomPairs H).Nonempty := hiff.mp hG
    simp only [hG, hH, ↓reduceDIte, e.dominationNumber_eq]
    congr 2
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro q hq
      rw [distinctMinDomPairs, Finset.mem_filter, Finset.mem_product] at hq
      let S : G.dominatingSetsOfCard H.dominationNumber :=
        (e.dominatingSetsOfCardEquiv H.dominationNumber).symm ⟨q.1, hq.1.1⟩
      let T : G.dominatingSetsOfCard H.dominationNumber :=
        (e.dominatingSetsOfCardEquiv H.dominationNumber).symm ⟨q.2, hq.1.2⟩
      have hST : S.1 ≠ T.1 := fun heq ↦ hq.2 <| by
        have hsub : S = T := Subtype.ext heq
        have happ := congrArg (e.dominatingSetsOfCardEquiv H.dominationNumber) hsub
        simpa [S, T] using congrArg Subtype.val happ
      have hpG : (S.1, T.1) ∈ distinctMinDomPairs G := by
        have hS2 : S.1 ∈ G.dominatingSetsOfCard G.dominationNumber := by
          rw [e.dominationNumber_eq]; exact S.2
        have hT2 : T.1 ∈ G.dominatingSetsOfCard G.dominationNumber := by
          rw [e.dominationNumber_eq]; exact T.2
        simp [distinctMinDomPairs, hS2, hT2, hST]
      have hcard_eq : (S.1 ∩ T.1).card = (q.1 ∩ q.2).card := by
        have hS1 : S.1 = q.1.map e.symm.toEquiv.toEmbedding := rfl
        have hT1 : T.1 = q.2.map e.symm.toEquiv.toEmbedding := rfl
        rw [hS1, hT1, ← Finset.map_inter, Finset.card_map]
      exact hcard_eq ▸ Finset.inf'_le (fun p ↦ (p.1 ∩ p.2).card) hpG
    · rw [Finset.le_inf'_iff]
      intro p hp
      rw [distinctMinDomPairs, Finset.mem_filter, Finset.mem_product] at hp
      let S : H.dominatingSetsOfCard G.dominationNumber :=
        e.dominatingSetsOfCardEquiv G.dominationNumber ⟨p.1, hp.1.1⟩
      let T : H.dominatingSetsOfCard G.dominationNumber :=
        e.dominatingSetsOfCardEquiv G.dominationNumber ⟨p.2, hp.1.2⟩
      have hST : S.1 ≠ T.1 := fun heq ↦ hp.2 <| by
        have hsub : S = T := Subtype.ext heq
        have happ := congrArg (e.dominatingSetsOfCardEquiv G.dominationNumber).symm hsub
        simpa [S, T] using congrArg Subtype.val happ
      have hpH : (S.1, T.1) ∈ distinctMinDomPairs H := by
        have hS2 : S.1 ∈ H.dominatingSetsOfCard H.dominationNumber := by
          rw [← e.dominationNumber_eq]; exact S.2
        have hT2 : T.1 ∈ H.dominatingSetsOfCard H.dominationNumber := by
          rw [← e.dominationNumber_eq]; exact T.2
        simp [distinctMinDomPairs, hS2, hT2, hST]
      have hcard_eq : (S.1 ∩ T.1).card = (p.1 ∩ p.2).card := by
        have hS1 : S.1 = p.1.map e.toEquiv.toEmbedding := rfl
        have hT1 : T.1 = p.2.map e.toEquiv.toEmbedding := rfl
        rw [hS1, hT1, ← Finset.map_inter, Finset.card_map]
      exact hcard_eq ▸ Finset.inf'_le (fun q ↦ (q.1 ∩ q.2).card) hpH
  · have hH : ¬ (distinctMinDomPairs H).Nonempty := fun hH ↦ hG (hiff.mpr hH)
    simp [hG, hH]

/-- Reconfiguration resilience index $\mathrm{RRI}(G) = (1 - \omega(G))\, \mathcal{E}(G)$. -/
noncomputable def rri (G : SimpleGraph V) : ℝ :=
  (1 - minDomOverlap G) * flexibilityBase G

lemma rri_def (G : SimpleGraph V) :
    rri G = (1 - minDomOverlap G) * flexibilityBase G := rfl

lemma rri_nonneg (G : SimpleGraph V) : 0 ≤ rri G :=
  mul_nonneg (sub_nonneg.mpr (minDomOverlap_le_one G))
    (le_trans zero_le_one (one_le_flexibilityBase G))

lemma rri_eq_zero_of_dominion_eq_one {G : SimpleGraph V} (h : dominion G = 1) : rri G = 0 := by
  simp [rri_def, minDomOverlap_eq_one_of_dominion_eq_one h]

lemma iso_rri_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : rri G = rri H := by
  rw [rri_def, rri_def, iso_minDomOverlap_eq e, iso_flexibilityBase_eq e]

/-- Maximum dominion load $\tau(G) = \max_{v \in V(G)} \#\{S \in \mathcal{M}(G) : v \in S\}$. -/
noncomputable def maxDomLoad (G : SimpleGraph V) : ℕ := by
  classical
  exact Finset.univ.sup fun v : V ↦
    ((G.dominatingSetsOfCard G.dominationNumber).filter fun S ↦ v ∈ S).card

lemma maxDomLoad_le_dominion (G : SimpleGraph V) : maxDomLoad G ≤ dominion G := by
  classical
  rw [maxDomLoad, dominion_def, SimpleGraph.dominationCount_def]
  refine Finset.sup_le fun v _ ↦ Finset.card_le_card (Finset.filter_subset _ _)

lemma one_le_maxDomLoad [Nonempty V] (G : SimpleGraph V) : 1 ≤ maxDomLoad G := by
  classical
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have hpos : 0 < S.card := by
    rw [hcard]
    exact G.one_le_dominationNumber_of_nonempty
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  have hSmem : S ∈ (G.dominatingSetsOfCard G.dominationNumber).filter fun T ↦ v ∈ T := by
    rw [Finset.mem_filter, G.mem_dominatingSetsOfCard]
    exact ⟨⟨hS, hcard⟩, hv⟩
  calc
    1 ≤ ((G.dominatingSetsOfCard G.dominationNumber).filter fun T ↦ v ∈ T).card :=
      Finset.card_pos.mpr ⟨S, hSmem⟩
    _ ≤ maxDomLoad G :=
      Finset.le_sup (f := fun u : V ↦
        ((G.dominatingSetsOfCard G.dominationNumber).filter fun T ↦ u ∈ T).card)
        (Finset.mem_univ v)

lemma iso_maxDomLoad_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxDomLoad G = maxDomLoad H := by
  classical
  simp only [maxDomLoad]
  refine le_antisymm (Finset.sup_le fun v _ ↦ ?_) (Finset.sup_le fun w _ ↦ ?_)
  · have hcard : ((G.dominatingSetsOfCard G.dominationNumber).filter fun S ↦ v ∈ S).card ≤
        ((H.dominatingSetsOfCard H.dominationNumber).filter fun T ↦ e v ∈ T).card := by
      refine Finset.card_le_card_of_injOn (fun S ↦ S.map e.toEquiv.toEmbedding) ?_ ?_
      · intro S hS
        rw [Finset.mem_coe, Finset.mem_filter, G.mem_dominatingSetsOfCard] at hS
        rw [Finset.mem_coe, Finset.mem_filter, H.mem_dominatingSetsOfCard]
        refine ⟨⟨?_, by simpa [e.dominationNumber_eq] using hS.1.2⟩,
          Finset.mem_map_of_mem _ hS.2⟩
        simpa [Finset.coe_map] using (e.isDominatingSet_image_iff (S : Set V)).mpr hS.1.1
      · intro S₁ _ S₂ _ hmap
        exact Finset.map_injective e.toEquiv.toEmbedding hmap
    exact hcard.trans (Finset.le_sup
      (f := fun u : W ↦ ((H.dominatingSetsOfCard H.dominationNumber).filter fun T ↦ u ∈ T).card)
      (Finset.mem_univ (e v)))
  · have hcard : ((H.dominatingSetsOfCard H.dominationNumber).filter fun T ↦ w ∈ T).card ≤
        ((G.dominatingSetsOfCard G.dominationNumber).filter fun S ↦ e.symm w ∈ S).card := by
      refine Finset.card_le_card_of_injOn (fun T ↦ T.map e.symm.toEquiv.toEmbedding) ?_ ?_
      · intro T hT
        rw [Finset.mem_coe, Finset.mem_filter, H.mem_dominatingSetsOfCard] at hT
        rw [Finset.mem_coe, Finset.mem_filter, G.mem_dominatingSetsOfCard]
        refine ⟨⟨?_, by simpa [e.dominationNumber_eq] using hT.1.2⟩,
          Finset.mem_map_of_mem _ hT.2⟩
        simpa [Finset.coe_map] using (e.symm.isDominatingSet_image_iff (T : Set W)).mpr hT.1.1
      · intro T₁ _ T₂ _ hmap
        exact Finset.map_injective e.symm.toEquiv.toEmbedding hmap
    exact hcard.trans (Finset.le_sup
      (f := fun u : V ↦ ((G.dominatingSetsOfCard G.dominationNumber).filter fun S ↦ u ∈ S).card)
      (Finset.mem_univ (e.symm w)))

/-- Load-distributed dominion index $\mathrm{LDI}(G) = \zeta(G) / \tau(G)$. -/
noncomputable def ldi (G : SimpleGraph V) : ℝ :=
  (dominion G : ℝ) / (maxDomLoad G : ℝ)

lemma ldi_def (G : SimpleGraph V) :
    ldi G = (dominion G : ℝ) / (maxDomLoad G : ℝ) := rfl

lemma one_le_ldi [Nonempty V] (G : SimpleGraph V) : 1 ≤ ldi G := by
  rw [ldi_def]
  have hpos : (0 : ℝ) < (maxDomLoad G : ℝ) := Nat.cast_pos.mpr (one_le_maxDomLoad G)
  exact (one_le_div hpos).mpr (Nat.cast_le.mpr (maxDomLoad_le_dominion G))

lemma iso_ldi_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : ldi G = ldi H := by
  rw [ldi_def, ldi_def, Iso.dominion_eq e, iso_maxDomLoad_eq e]

end CompositeRobustness

end Papers.arxiv_2601_03488
