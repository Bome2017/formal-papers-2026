module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeow Meng Chee, "A $G$-Invariant
   Erdős--Hanani Theorem with Applications to Optical Orthogonal and Constant-Weight Codes",
   arXiv:2610.10973, https://arxiv.org/abs/2610.10973. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10973.SeparationParameters

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# Semiregular Separation and Codegree Bounds

Formalizes the directed cycle/path decomposition and upper bounds on the separation parameter
`packingAlpha` and the conditional codegree parameter `packingBeta` for semiregular (`IsCancelSMul`)
finite group actions for `arXiv:2610.10973` under standard Lean axioms, together with concrete
realizations on `ZMod 7` under cyclic translation.

## Main declarations

- `Papers.arxiv_2610_10973.packingBeta_le_of_isCancelSMul`: explicit `O(1 / v)` upper bound on
  `packingBeta` for semiregular actions when `2 ≤ t < k`.
- `Papers.arxiv_2610_10973.packingAlpha_le_of_isCancelSMul`: explicit upper bound on
  `packingAlpha` in terms of `1 / v + nonFreeSubsetCount G V t / v.choose t` for semiregular
  actions when `2 ≤ t < k`.
- `Papers.arxiv_2610_10973.exists_semiregular_alpha_beta_bound`: unified constant
  `c₁ = c₁(k, t) ≥ 1` bounding both `packingAlpha` and `packingBeta` across all semiregular
  actions.
- `Papers.arxiv_2610_10973.nonFreeSubsetCount_zmod_seven_two`,
  `Papers.arxiv_2610_10973.packingBeta_zmod_seven_le`,
  `Papers.arxiv_2610_10973.packingAlpha_zmod_seven_le`,
  `Papers.arxiv_2610_10973.semiregular_alpha_beta_bound_zmod_seven`: concrete bounds on
  `G = Multiplicative (ZMod 7)`, `V = ZMod 7`, `k = 3`, `t = 2`.

## Source correspondence

- `G-invariant.tex` (`arXiv:2610.10973`), Section 3:
  `lem:semireg`, `\eqref{eq:prob}`, `\eqref{eq:condprob}`, `\eqref{eq:alpha-sum}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_10973

open Finset MulAction
open scoped Finset Pointwise Multiplicative

section CyclePathDecomposition

private lemma mem_smul_finset_iff_inv {G V : Type*} [Group G] [DecidableEq V] [MulAction G V]
    {g : G} {T : Finset V} {x : V} : x ∈ g • T ↔ g⁻¹ • x ∈ T := by
  rw [Finset.mem_smul_finset]
  exact ⟨fun ⟨y, hy, heq⟩ ↦ by simpa [← heq] using hy,
    fun h ↦ ⟨g⁻¹ • x, h, smul_inv_smul g x⟩⟩

private noncomputable def cycOrbit {G V : Type*} [Group G] [DecidableEq V] [MulAction G V]
    (g : G) (x : V) : Finset V :=
  (Finset.range (orderOf g)).image (fun j ↦ (g ^ j) • x)

private lemma mem_cycOrbit_self {G V : Type*} [Group G] [Finite G] [DecidableEq V]
    [MulAction G V] (g : G) (x : V) : x ∈ cycOrbit g x :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (orderOf_pos g), by simp⟩

private lemma inv_smul_mem_cycOrbit {G V : Type*} [Group G] [Finite G] [DecidableEq V]
    [MulAction G V] {g : G} {x y : V} (hy : y ∈ cycOrbit g x) : g⁻¹ • y ∈ cycOrbit g x := by
  rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
  rw [Finset.mem_range] at hj
  have hm : 0 < orderOf g := orderOf_pos g
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · refine Finset.mem_image.mpr ⟨orderOf g - 1, Finset.mem_range.mpr (by omega), ?_⟩
    have hstep : g⁻¹ * g ^ orderOf g = g ^ (orderOf g - 1) := by
      conv_lhs => rw [show orderOf g = 1 + (orderOf g - 1) by omega, pow_add, pow_one,
        ← mul_assoc, inv_mul_cancel, one_mul]
    rw [pow_zero, one_smul, ← mul_one g⁻¹, ← pow_orderOf_eq_one g, hstep]
  · refine Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), ?_⟩
    have hstep : g⁻¹ * g ^ j = g ^ (j - 1) := by
      conv_lhs => rw [show j = 1 + (j - 1) by omega, pow_add, pow_one,
        ← mul_assoc, inv_mul_cancel, one_mul]
    rw [← mul_smul, hstep]

private lemma card_cycOrbit {G V : Type*} [Group G] [DecidableEq V] [MulAction G V]
    [IsCancelSMul G V] (g : G) (x : V) : #(cycOrbit g x) = orderOf g := by
  rw [cycOrbit, Finset.card_image_of_injOn (fun j₁ hj₁ j₂ hj₂ h ↦ by
    rw [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
    exact pow_injOn_Iio_orderOf hj₁ hj₂ (IsCancelSMul.right_cancel (g ^ j₁) (g ^ j₂) x h))]
  exact Finset.card_range _

private lemma cycOrbit_eq_of_mem {G V : Type*} [Group G] [Finite G] [DecidableEq V]
    [MulAction G V] [IsCancelSMul G V] {g : G} {x y : V} (hy : y ∈ cycOrbit g x) :
    cycOrbit g y = cycOrbit g x := by
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_cycOrbit, card_cycOrbit])
  rcases Finset.mem_image.mp hy with ⟨k, -, rfl⟩
  intro z hz; rcases Finset.mem_image.mp hz with ⟨j, -, rfl⟩
  rw [← mul_smul, ← pow_add, ← pow_mod_orderOf]
  exact Finset.mem_image.mpr ⟨(j + k) % orderOf g,
    Finset.mem_range.mpr (Nat.mod_lt _ (orderOf_pos g)), rfl⟩

private noncomputable def cycPart {G V : Type*} [Group G] [DecidableEq V] [MulAction G V]
    (g : G) (T : Finset V) : Finset V :=
  T.filter (fun x ↦ cycOrbit g x ⊆ T)

private noncomputable def cycOrbits {G V : Type*} [Group G] [DecidableEq V] [MulAction G V]
    (g : G) (T : Finset V) : Finset (Finset V) :=
  (cycPart g T).image (cycOrbit g)

private noncomputable def headSet {G V : Type*} [Group G] [DecidableEq V] [MulAction G V]
    (g : G) (T : Finset V) : Finset V :=
  T.filter (fun x ↦ g⁻¹ • x ∉ T)

private lemma card_headSet_le {G V : Type*} [Group G] [DecidableEq V] [MulAction G V]
    (g : G) (T : Finset V) : #(headSet g T) ≤ #T :=
  Finset.card_le_card (Finset.filter_subset _ _)

private lemma sdiff_headSet_eq_inter_smul {G V : Type*} [Group G] [DecidableEq V] [MulAction G V]
    (g : G) (T : Finset V) : T \ headSet g T = T ∩ g • T := by
  ext x; simp only [mem_sdiff, headSet, mem_filter, mem_inter, mem_smul_finset_iff_inv]; tauto

private lemma card_union_smul_eq {G V : Type*} [Group G] [DecidableEq V] [MulAction G V]
    (g : G) {T : Finset V} {t : ℕ} (hT : #T = t) :
    #(T ∪ g • T) = t + #(headSet g T) := by
  have hinter : #(T ∩ g • T) = t - #(headSet g T) := by
    have hsub : headSet g T ⊆ T := Finset.filter_subset _ _
    rw [← sdiff_headSet_eq_inter_smul, card_sdiff_of_subset hsub, hT]
  have hsum := card_union_add_card_inter T (g • T)
  rw [card_smul_finset, hT, hinter] at hsum
  have hle : #(headSet g T) ≤ t := hT ▸ card_headSet_le g T
  omega

private lemma cycOrbits_biUnion_eq {G V : Type*} [Group G] [Finite G] [DecidableEq V]
    [MulAction G V] [IsCancelSMul G V] (g : G) (T : Finset V) :
    (cycOrbits g T).biUnion id = cycPart g T := by
  ext z; simp only [cycOrbits, cycPart, mem_biUnion, id_eq, mem_image, mem_filter]
  refine ⟨?_, fun ⟨hzT, hsub⟩ ↦ ⟨cycOrbit g z, ⟨z, ⟨hzT, hsub⟩, rfl⟩, mem_cycOrbit_self g z⟩⟩
  rintro ⟨_, ⟨x, ⟨-, hxsub⟩, rfl⟩, hz⟩
  exact ⟨hxsub hz, (cycOrbit_eq_of_mem hz).symm ▸ hxsub⟩

private lemma cycOrbits_pairwiseDisjoint {G V : Type*} [Group G] [Finite G] [DecidableEq V]
    [MulAction G V] [IsCancelSMul G V] (g : G) (T : Finset V) :
    ((cycOrbits g T) : Set (Finset V)).PairwiseDisjoint id := by
  intro O₁ hO₁ O₂ hO₂ hne
  change Disjoint O₁ O₂; rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rcases Finset.mem_image.mp hO₁ with ⟨x₁, -, rfl⟩
  rcases Finset.mem_image.mp hO₂ with ⟨x₂, -, rfl⟩
  exact hne ((cycOrbit_eq_of_mem hz₁).symm.trans (cycOrbit_eq_of_mem hz₂))

private lemma card_cycPart_eq {G V : Type*} [Group G] [Finite G] [DecidableEq V]
    [MulAction G V] [IsCancelSMul G V] (g : G) (T : Finset V) :
    #(cycPart g T) = #(cycOrbits g T) * orderOf g := by
  calc #(cycPart g T) = #((cycOrbits g T).biUnion id) := by rw [cycOrbits_biUnion_eq]
    _ = ∑ O ∈ cycOrbits g T, #(id O) := Finset.card_biUnion (cycOrbits_pairwiseDisjoint g T)
    _ = ∑ _O ∈ cycOrbits g T, orderOf g := Finset.sum_congr rfl fun O hO ↦ by
        rcases Finset.mem_image.mp hO with ⟨x, -, rfl⟩; exact card_cycOrbit g x
    _ = #(cycOrbits g T) * orderOf g := by simp

private lemma two_mul_card_cycOrbits_le {G V : Type*} [Group G] [Finite G] [DecidableEq V]
    [MulAction G V] [IsCancelSMul G V] {g : G} (hg1 : g ≠ 1) (T : Finset V) :
    2 * #(cycOrbits g T) ≤ #T := by
  have hord : 2 ≤ orderOf g := by
    have hpos := orderOf_pos g
    have hne1 : orderOf g ≠ 1 := fun h1 ↦ hg1 (orderOf_eq_one_iff.mp h1)
    omega
  calc 2 * #(cycOrbits g T) ≤ #(cycOrbits g T) * orderOf g := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hord
    _ = #(cycPart g T) := (card_cycPart_eq g T).symm
    _ ≤ #T := Finset.card_le_card (Finset.filter_subset _ _)

private lemma exists_headSet_pow_smul_eq {G V : Type*} [Group G] [DecidableEq V]
    [MulAction G V] {g : G} {T : Finset V} {x : V} (hxT : x ∈ T) (hxnot : x ∉ cycPart g T) :
    ∃ h ∈ headSet g T, ∃ d : ℕ, (∀ j ≤ d, (g ^ j) • h ∈ T) ∧ (g ^ d) • h = x := by
  classical
  have hnot_sub : ¬ cycOrbit g x ⊆ T := fun hsub ↦ hxnot (mem_filter.mpr ⟨hxT, hsub⟩)
  obtain ⟨m, hm_lt, hm_out⟩ : ∃ m < orderOf g, (g ^ m) • x ∉ T := by
    by_contra! hall; apply hnot_sub; intro y hy
    rcases mem_image.mp hy with ⟨m, hm, rfl⟩; exact hall m (mem_range.mp hm)
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exfalso; apply hm_out; simpa using hxT
    · exact hpos
  let k₁ : ℕ := orderOf g - m
  have hk₁_out : (g⁻¹ ^ k₁) • x ∉ T := by
    have hpow : g⁻¹ ^ k₁ = g ^ m := by
      rw [inv_pow]; refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_add, show k₁ + m = orderOf g by omega, pow_orderOf_eq_one]
    rwa [hpow]
  have hex : ∃ k : ℕ, (g⁻¹ ^ k) • x ∉ T := ⟨k₁, hk₁_out⟩
  let k₀ : ℕ := Nat.find hex
  have hk₀_out : (g⁻¹ ^ k₀) • x ∉ T := Nat.find_spec hex
  have hk₀_pos : 0 < k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with h0 | hpos
    · exfalso; apply hk₀_out; simp [h0, hxT]
    · exact hpos
  let d : ℕ := k₀ - 1
  have hk₀_eq : k₀ = d + 1 := by omega
  let h : V := (g⁻¹ ^ d) • x
  have hhT : h ∈ T := not_not.mp (Nat.find_min hex (by omega : d < k₀))
  have hh_inv : g⁻¹ • h ∉ T := by dsimp only [h]; rwa [← mul_smul, ← pow_succ', ← hk₀_eq]
  refine ⟨h, mem_filter.mpr ⟨hhT, hh_inv⟩, d, fun j hj ↦ ?_, ?_⟩
  · dsimp only [h]; rw [← mul_smul]
    have hpow : g ^ j * g⁻¹ ^ d = g⁻¹ ^ (d - j) := by
      conv_lhs => rw [show d = j + (d - j) by omega, pow_add, ← mul_assoc, inv_pow,
        mul_inv_cancel, one_mul]
    rw [hpow]; exact not_not.mp (Nat.find_min hex (by omega : d - j < k₀))
  · dsimp only [h]; rw [← mul_smul, inv_pow, mul_inv_cancel, one_smul]

private lemma exists_runLength_headSet {G V : Type*} [Group G] [Finite G] [DecidableEq V]
    [MulAction G V] [IsCancelSMul G V] {g : G} {T : Finset V} {t : ℕ} (hT : #T = t)
    {h : V} (hh : h ∈ headSet g T) :
    ∃ l < t, (∀ j ≤ l, (g ^ j) • h ∈ T) ∧ ∀ d, (∀ j ≤ d, (g ^ j) • h ∈ T) → d ≤ l := by
  classical
  have hhT : h ∈ T := (mem_filter.mp hh).1
  have hh_inv : g⁻¹ • h ∉ T := (mem_filter.mp hh).2
  have hex : ∃ m ≤ t, (g ^ m) • h ∉ T := by
    by_contra! hall
    by_cases hord : t + 1 ≤ orderOf g
    · have hsub : (Finset.range (t + 1)).image (fun j ↦ (g ^ j) • h) ⊆ T := by
        intro y hy; rcases mem_image.mp hy with ⟨j, hj, rfl⟩
        exact hall j (by rw [mem_range] at hj; omega)
      have hinj : Set.InjOn (fun j ↦ (g ^ j) • h) (Finset.range (t + 1) : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
        exact pow_injOn_Iio_orderOf (hj₁.trans_le hord) (hj₂.trans_le hord)
          (IsCancelSMul.right_cancel (g ^ j₁) (g ^ j₂) h heq)
      have hcard : t + 1 ≤ #T := by
        calc t + 1 = #(Finset.range (t + 1)) := (card_range _).symm
          _ = #((Finset.range (t + 1)).image (fun j ↦ (g ^ j) • h)) :=
              (card_image_of_injOn hinj).symm
          _ ≤ #T := card_le_card hsub
      omega
    · have hsub : cycOrbit g h ⊆ T := by
        intro y hy; rcases mem_image.mp hy with ⟨j, hj, rfl⟩
        rw [mem_range] at hj; exact hall j (by omega)
      exact hh_inv (hsub (inv_smul_mem_cycOrbit (mem_cycOrbit_self g h)))
  let m₀ : ℕ := Nat.find hex
  have hm₀_spec : m₀ ≤ t ∧ (g ^ m₀) • h ∉ T := Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := by
    rcases Nat.eq_zero_or_pos m₀ with h0 | hpos
    · exfalso; apply hm₀_spec.2; simp [h0, hhT]
    · exact hpos
  refine ⟨m₀ - 1, by omega, fun j hj ↦ ?_, fun d hd ↦ ?_⟩
  · by_contra hnot; exact absurd (Nat.find_min' hex ⟨by omega, hnot⟩) (by omega)
  · by_contra! hgt; exact hm₀_spec.2 (hd m₀ (by omega))

private noncomputable def decodeSubset {G V : Type*} [Group G] [DecidableEq V] [MulAction G V]
    (g : G) {q r t : ℕ} (p : (Fin q → V) × (Fin r → V) × (Fin r → Fin t)) : Finset V :=
  (Finset.univ.biUnion (fun i ↦ cycOrbit g (p.1 i))) ∪
    (Finset.univ.biUnion (fun i ↦
      (Finset.range ((p.2.2 i).1 + 1)).image (fun j ↦ (g ^ j) • p.2.1 i)))

private lemma card_filter_powersetCard_cycOrbits_headSet_le {G V : Type*} [Group G] [Finite G]
    [Fintype V] [DecidableEq V] [MulAction G V] [IsCancelSMul G V]
    (g : G) (q r t : ℕ) (hrt : r ≤ t) (htpos : 0 < t) :
    #(((univ : Finset V).powersetCard t).filter
        (fun T ↦ #(cycOrbits g T) = q ∧ #(headSet g T) = r)) ≤
      t ^ t * (Fintype.card V) ^ (q + r) := by
  classical
  let S := ((univ : Finset V).powersetCard t).filter
    (fun T ↦ #(cycOrbits g T) = q ∧ #(headSet g T) = r)
  have hsub : S ⊆ (univ : Finset ((Fin q → V) × (Fin r → V) × (Fin r → Fin t))).image
      (decodeSubset g) := by
    intro T hT; rw [mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨_, hTcard⟩, hq, hr⟩ := hT
    let eC : Fin #(cycOrbits g T) ≃ cycOrbits g T := (cycOrbits g T).equivFin.symm
    have hC_mem : ∀ i : Fin q, ∃ x ∈ cycPart g T,
        cycOrbit g x = (eC (Fin.cast hq.symm i)).1 := fun i ↦
      mem_image.mp (eC (Fin.cast hq.symm i)).2
    let c : Fin q → V := fun i ↦ (hC_mem i).choose
    have hc_spec : ∀ i : Fin q, cycOrbit g (c i) = (eC (Fin.cast hq.symm i)).1 := fun i ↦
      (hC_mem i).choose_spec.2
    let eH : Fin #(headSet g T) ≃ headSet g T := (headSet g T).equivFin.symm
    let h : Fin r → V := fun i ↦ (eH (Fin.cast hr.symm i)).1
    have hL_ex : ∀ i : Fin r, ∃ l < t,
        (∀ j ≤ l, (g ^ j) • h i ∈ T) ∧ ∀ d, (∀ j ≤ d, (g ^ j) • h i ∈ T) → d ≤ l :=
      fun i ↦ exists_runLength_headSet hTcard (eH (Fin.cast hr.symm i)).2
    let L : Fin r → Fin t := fun i ↦ ⟨(hL_ex i).choose, (hL_ex i).choose_spec.1⟩
    have hcyc_eq : Finset.univ.biUnion (fun i ↦ cycOrbit g (c i)) = cycPart g T := by
      rw [← cycOrbits_biUnion_eq]; ext z
      simp only [mem_biUnion, mem_univ, true_and, id_eq]
      refine ⟨fun ⟨i, hz⟩ ↦ ⟨(eC (Fin.cast hq.symm i)).1, (eC (Fin.cast hq.symm i)).2,
        hc_spec i ▸ hz⟩, ?_⟩
      rintro ⟨O, hO, hz⟩
      let j : Fin #(cycOrbits g T) := (cycOrbits g T).equivFin ⟨O, hO⟩
      refine ⟨Fin.cast hq j, ?_⟩
      have heqO : (eC (Fin.cast hq.symm (Fin.cast hq j))).1 = O := by
        have hcast : Fin.cast hq.symm (Fin.cast hq j) = j := by ext; rfl
        rw [hcast]
        exact congrArg Subtype.val ((cycOrbits g T).equivFin.symm_apply_apply ⟨O, hO⟩)
      rwa [hc_spec, heqO]
    refine mem_image.mpr ⟨(c, h, L), mem_univ _, ?_⟩
    dsimp only [decodeSubset]; rw [hcyc_eq]; ext z
    simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_image, mem_range]
    constructor
    · rintro (hz | ⟨i, j, hj, rfl⟩)
      · exact (Finset.filter_subset _ _) hz
      · have hj' : j ≤ (hL_ex i).choose := by dsimp only [L] at hj; omega
        exact (hL_ex i).choose_spec.2.1 j hj'
    · intro hzT
      by_cases hzcyc : z ∈ cycPart g T
      · exact Or.inl hzcyc
      · right
        obtain ⟨h₀, hh₀, d, hd_in, hd_eq⟩ := exists_headSet_pow_smul_eq hzT hzcyc
        let j : Fin #(headSet g T) := (headSet g T).equivFin ⟨h₀, hh₀⟩
        let i : Fin r := Fin.cast hr j
        have hhi : h i = h₀ := by
          dsimp only [h, i]
          have hcast : Fin.cast hr.symm (Fin.cast hr j) = j := by ext; rfl
          rw [hcast]
          exact congrArg Subtype.val ((headSet g T).equivFin.symm_apply_apply ⟨h₀, hh₀⟩)
        refine ⟨i, d, ?_, by rw [hhi, hd_eq]⟩
        have hd_le := (hL_ex i).choose_spec.2.2 d (fun k hk ↦ by rw [hhi]; exact hd_in k hk)
        dsimp only [L]; omega
  calc #S ≤ #((univ : Finset ((Fin q → V) × (Fin r → V) × (Fin r → Fin t))).image
        (decodeSubset g)) := card_le_card hsub
    _ ≤ #(univ : Finset ((Fin q → V) × (Fin r → V) × (Fin r → Fin t))) := card_image_le
    _ = (Fintype.card V) ^ q * ((Fintype.card V) ^ r * t ^ r) := by
        rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    _ = t ^ r * (Fintype.card V) ^ (q + r) := by rw [pow_add]; ring
    _ ≤ t ^ t * (Fintype.card V) ^ (q + r) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right htpos hrt)

end CyclePathDecomposition

section MainBounds

private lemma involutionCount_div_le_nonFree_div (G V : Type*) [Group G] [Fintype V]
    [DecidableEq V] [MulAction G V] [IsCancelSMul G V] (hv : 2 ≤ Fintype.card V) :
    (Group.involutionCount G : ℝ) / (Fintype.card V : ℝ) ≤
      (nonFreeSubsetCount G V 2 : ℝ) / ((Fintype.card V).choose 2 : ℝ) := by
  have hv_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < ((Fintype.card V).choose 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hv)
  have h2_eq : (2 : ℝ) * (nonFreeSubsetCount G V 2 : ℝ) =
      (Group.involutionCount G : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast two_mul_nonFreeSubsetCount_two_eq G V
  have hdiv_eq : (Group.involutionCount G : ℝ) / (Fintype.card V : ℝ) =
      (2 : ℝ) * (nonFreeSubsetCount G V 2 : ℝ) / (Fintype.card V : ℝ) ^ 2 := by
    field_simp; linarith
  have hnat_ch : 2 * (Fintype.card V).choose 2 ≤ (Fintype.card V) ^ 2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have hch_le : (2 : ℝ) * ((Fintype.card V).choose 2 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast hnat_ch
  rw [hdiv_eq, div_le_div_iff₀ (pow_pos hv_pos 2) hch_pos]
  nlinarith [show (0 : ℝ) ≤ nonFreeSubsetCount G V 2 from Nat.cast_nonneg _]

private lemma alpha_slice_sum_le (G V : Type*) [Group G] [Fintype G] [DecidableEq G] [Fintype V]
    [DecidableEq V] [MulAction G V] [IsCancelSMul G V] {k t q r : ℕ}
    (ht : 2 ≤ t) (htk : t < k) (hkv : k ≤ Fintype.card V) (hq : q ≤ t / 2) (hr : r ≤ t) :
    ∑ g ∈ (univ : Finset G).erase 1,
        (#(((univ : Finset V).powersetCard t).filter
          (fun T ↦ #(cycOrbits g T) = q ∧ #(headSet g T) = r)) : ℝ) *
          ((k : ℝ) / (Fintype.card V : ℝ)) ^ (t + r) ≤
      (t : ℝ) ^ t * (k : ℝ) ^ (2 * t) *
        (1 / (Fintype.card V : ℝ) +
          (nonFreeSubsetCount G V t : ℝ) / ((Fintype.card V).choose t : ℝ)) := by
  have hv_pos : 0 < Fintype.card V := by omega
  have hv1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hv_pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hqt : q ≤ t := hq.trans (Nat.div_le_self t 2)
  have hcardG : Fintype.card G ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using
      natCard_le_card_of_isCancelSMul G V (Fintype.card_pos_iff.mp hv_pos)
  let slice := fun g : G ↦
    ((univ : Finset V).powersetCard t).filter
      (fun T ↦ #(cycOrbits g T) = q ∧ #(headSet g T) = r)
  let term := fun g : G ↦ (#(slice g) : ℝ) * ((k : ℝ) / (Fintype.card V : ℝ)) ^ (t + r)
  have hterm_le : ∀ g : G,
      term g ≤ (t : ℝ) ^ t * (k : ℝ) ^ (2 * t) / (Fintype.card V : ℝ) ^ (t - q) := fun g ↦ by
    have hcard_real : (#(slice g) : ℝ) ≤ (t : ℝ) ^ t * (Fintype.card V : ℝ) ^ (q + r) := by
      exact_mod_cast card_filter_powersetCard_cycOrbits_headSet_le g q r t hr (by omega)
    have hmul := mul_le_mul_of_nonneg_right hcard_real
      (by positivity : 0 ≤ ((k : ℝ) / (Fintype.card V : ℝ)) ^ (t + r))
    have heq : (t : ℝ) ^ t * (Fintype.card V : ℝ) ^ (q + r) *
        ((k : ℝ) / (Fintype.card V : ℝ)) ^ (t + r) =
        (t : ℝ) ^ t * (k : ℝ) ^ (t + r) / (Fintype.card V : ℝ) ^ (t - q) := by
      rw [div_pow, show t + r = (q + r) + (t - q) by omega,
        pow_add (Fintype.card V : ℝ) (q + r) (t - q)]
      field_simp
    have hk_pow : (k : ℝ) ^ (t + r) ≤ (k : ℝ) ^ (2 * t) := pow_le_pow_right₀ hk1 (by omega)
    calc term g ≤ (t : ℝ) ^ t * (k : ℝ) ^ (t + r) / (Fintype.card V : ℝ) ^ (t - q) :=
          heq ▸ hmul
      _ ≤ (t : ℝ) ^ t * (k : ℝ) ^ (2 * t) / (Fintype.card V : ℝ) ^ (t - q) := by gcongr
  have hnonfree_nonneg : 0 ≤ (nonFreeSubsetCount G V t : ℝ) / ((Fintype.card V).choose t : ℝ) := by
    positivity
  by_cases hcase : q = 0 ∨ 3 ≤ t
  · have hv_pow : (Fintype.card V : ℝ) ^ 2 ≤ (Fintype.card V : ℝ) ^ (t - q) :=
      pow_le_pow_right₀ hv1 (by omega)
    have hsingle : ∀ g : G,
        term g ≤ (t : ℝ) ^ t * (k : ℝ) ^ (2 * t) / (Fintype.card V : ℝ) ^ 2 := fun g ↦
      (hterm_le g).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hv_pow)
    have hsum_erase : (#((univ : Finset G).erase 1) : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (card_erase_le.trans_eq card_univ).trans hcardG
    calc ∑ g ∈ (univ : Finset G).erase 1, term g
        ≤ ∑ _g ∈ (univ : Finset G).erase 1,
            (t : ℝ) ^ t * (k : ℝ) ^ (2 * t) / (Fintype.card V : ℝ) ^ 2 :=
          Finset.sum_le_sum fun g _ ↦ hsingle g
      _ = (#((univ : Finset G).erase 1) : ℝ) *
            ((t : ℝ) ^ t * (k : ℝ) ^ (2 * t) / (Fintype.card V : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ) *
            ((t : ℝ) ^ t * (k : ℝ) ^ (2 * t) / (Fintype.card V : ℝ) ^ 2) := by gcongr
      _ = (t : ℝ) ^ t * (k : ℝ) ^ (2 * t) * (1 / (Fintype.card V : ℝ)) := by field_simp
      _ ≤ (t : ℝ) ^ t * (k : ℝ) ^ (2 * t) *
            (1 / (Fintype.card V : ℝ) +
              (nonFreeSubsetCount G V t : ℝ) / ((Fintype.card V).choose t : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnonfree_nonneg) (by positivity)
  · have ht2 : t = 2 := by omega
    have hq1 : q = 1 := by omega
    subst ht2 hq1
    have hord_ne : ∀ g ∈ (univ : Finset G).erase 1, orderOf g ≠ 2 → slice g = ∅ := by
      intro g hg hord2; rw [eq_empty_iff_forall_notMem]
      intro T hT; rw [mem_filter, mem_powersetCard] at hT
      have hg1 : g ≠ 1 := (mem_erase.mp hg).1
      have hpos : 0 < orderOf g := orderOf_pos g
      have hne1 : orderOf g ≠ 1 := fun h1 ↦ hg1 (orderOf_eq_one_iff.mp h1)
      have hle2 : #(cycOrbits g T) * orderOf g ≤ #T :=
        (card_cycPart_eq g T).symm ▸ card_le_card (filter_subset _ _)
      rw [hT.2.1, one_mul, hT.1.2] at hle2; omega
    have hsum_filt :
        ∑ g ∈ (univ : Finset G).erase 1, term g =
          ∑ g ∈ ((univ : Finset G).erase 1).filter (fun g ↦ orderOf g = 2), term g := by
      rw [← sum_filter_add_sum_filter_not ((univ : Finset G).erase 1) (fun g ↦ orderOf g = 2)]
      have hzero : ∑ g ∈ ((univ : Finset G).erase 1).filter (fun g ↦ ¬ orderOf g = 2),
          term g = 0 := sum_eq_zero fun g hg ↦ by
        rw [mem_filter] at hg; dsimp only [term]
        rw [hord_ne g hg.1 hg.2, card_empty, Nat.cast_zero, zero_mul]
      rw [hzero, add_zero]
    have hinv_card : #(((univ : Finset G).erase 1).filter (fun g ↦ orderOf g = 2)) =
        Group.involutionCount G := by
      rw [Group.involutionCount_eq_card_filter]; congr 1; ext g
      simp only [mem_filter, mem_erase, mem_univ, and_true, Group.orderOf_eq_two_iff_mul_self]
      tauto
    have hinv_le := involutionCount_div_le_nonFree_div G V (by omega : 2 ≤ Fintype.card V)
    calc ∑ g ∈ (univ : Finset G).erase 1, term g
        = ∑ g ∈ ((univ : Finset G).erase 1).filter (fun g ↦ orderOf g = 2), term g := hsum_filt
      _ ≤ ∑ _g ∈ ((univ : Finset G).erase 1).filter (fun g ↦ orderOf g = 2),
            (2 : ℝ) ^ 2 * (k : ℝ) ^ (2 * 2) / (Fintype.card V : ℝ) ^ (2 - 1) :=
          Finset.sum_le_sum fun g _ ↦ hterm_le g
      _ = (Group.involutionCount G : ℝ) *
            ((2 : ℝ) ^ 2 * (k : ℝ) ^ (2 * 2) / (Fintype.card V : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hinv_card, show (2 - 1 : ℕ) = 1 by decide, pow_one]
      _ = (2 : ℝ) ^ 2 * (k : ℝ) ^ (2 * 2) *
            ((Group.involutionCount G : ℝ) / (Fintype.card V : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ 2 * (k : ℝ) ^ (2 * 2) *
            ((nonFreeSubsetCount G V 2 : ℝ) / ((Fintype.card V).choose 2 : ℝ)) := by gcongr
      _ ≤ (2 : ℝ) ^ 2 * (k : ℝ) ^ (2 * 2) *
            (1 / (Fintype.card V : ℝ) +
              (nonFreeSubsetCount G V 2 : ℝ) / ((Fintype.card V).choose 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- Codegree bound for semiregular (`IsCancelSMul`) actions when `2 ≤ t < k`:
`packingBeta G V k t ≤ (t ^ 2 * k + k ^ t) / Fintype.card V`. -/
theorem packingBeta_le_of_isCancelSMul (G V : Type*) [Group G] [Fintype G] [Fintype V]
    [DecidableEq V] [MulAction G V] [IsCancelSMul G V] {k t : ℕ} (ht : 2 ≤ t) (htk : t < k) :
    packingBeta G V k t ≤ ((t : ℝ) ^ 2 * (k : ℝ) + (k : ℝ) ^ t) / (Fintype.card V : ℝ) := by
  classical
  rw [packingBeta_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro r ⟨T, hT, S, hS, rfl⟩
  rw [mem_powersetCard] at hT hS
  rw [condPairOverlapExp_eq_sum]
  by_cases hkv : k ≤ Fintype.card V
  · have hv_pos : 0 < Fintype.card V := by omega
    have hv1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hv_pos
    have hv_real_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hv_pos
    have hkr_nonneg : 0 ≤ (k : ℝ) / (Fintype.card V : ℝ) := by positivity
    have hkr_le_one : (k : ℝ) / (Fintype.card V : ℝ) ≤ 1 := by
      rw [div_le_one hv_real_pos]; exact_mod_cast hkv
    let A := (univ : Finset G).filter (fun g ↦ g • S ≠ T)
    let A₁ := A.filter (fun g ↦ ¬ Disjoint (g • S) T)
    let A₂ := A.filter (fun g ↦ Disjoint (g • S) T)
    let term := fun g : G ↦
      ((((univ : Finset V).powersetCard k).filter (fun B ↦ T ∪ g • S ⊆ B)).card : ℝ) /
        (((Fintype.card V - #T).choose (k - #T) : ℝ))
    have hcard_A₁ : #A₁ ≤ t ^ 2 := by
      have hx₀ : Nonempty V := Fintype.card_pos_iff.mp hv_pos
      let pick : G → V × V := fun g ↦
        if h : ∃ x : V, x ∈ g • S ∧ x ∈ T then (h.choose, g⁻¹ • h.choose)
        else (hx₀.some, hx₀.some)
      have hmaps : ∀ g ∈ A₁, pick g ∈ T ×ˢ S := fun g hg ↦ by
        have hex : ∃ x : V, x ∈ g • S ∧ x ∈ T :=
          Finset.not_disjoint_iff.mp (mem_filter.mp hg).2
        dsimp only [pick]; split_ifs
        exact mem_product.mpr ⟨hex.choose_spec.2,
          mem_smul_finset_iff_inv.mp hex.choose_spec.1⟩
      have hinj : Set.InjOn pick A₁ := fun g₁ hg₁ g₂ hg₂ heq ↦ by
        have hex₁ : ∃ x : V, x ∈ g₁ • S ∧ x ∈ T :=
          Finset.not_disjoint_iff.mp (mem_filter.mp hg₁).2
        have hex₂ : ∃ x : V, x ∈ g₂ • S ∧ x ∈ T :=
          Finset.not_disjoint_iff.mp (mem_filter.mp hg₂).2
        dsimp only [pick] at heq; split_ifs at heq; rw [Prod.mk.injEq] at heq
        have hsmul : g₁⁻¹ • hex₁.choose = g₂⁻¹ • hex₁.choose := by
          calc g₁⁻¹ • hex₁.choose = g₂⁻¹ • hex₂.choose := heq.2
            _ = g₂⁻¹ • hex₁.choose := by rw [heq.1]
        exact inv_inj.mp (IsCancelSMul.right_cancel g₁⁻¹ g₂⁻¹ hex₁.choose hsmul)
      calc #A₁ ≤ #(T ×ˢ S) := Finset.card_le_card_of_injOn pick hmaps hinj
        _ = t ^ 2 := by rw [card_product, hT.2, hS.2, pow_two]
    have hcard_A₂ : #A₂ ≤ Fintype.card V := by
      have hcardG : Fintype.card G ≤ Fintype.card V := by
        simpa only [Nat.card_eq_fintype_card] using natCard_le_card_of_isCancelSMul G V
          (Fintype.card_pos_iff.mp hv_pos)
      exact (card_filter_le _ _).trans (((card_filter_le _ _).trans_eq card_univ).trans hcardG)
    have hterm_le : ∀ g ∈ A, term g ≤ ((k : ℝ) / (Fintype.card V : ℝ)) ^ (#(T ∪ g • S) - t) :=
      fun g _ ↦ by
        dsimp only [term]; rw [hT.2]
        exact card_filter_powersetCard_subset_cond_div_le (V := V)
          subset_union_left hT.2 hkv hv_pos
    have hsum_A₁ : ∑ g ∈ A₁, term g ≤ (t : ℝ) ^ 2 * (k : ℝ) / (Fintype.card V : ℝ) := by
      have hterm₁ : ∀ g ∈ A₁, term g ≤ (k : ℝ) / (Fintype.card V : ℝ) := fun g hg ↦ by
        have hgA : g ∈ A := (mem_filter.mp hg).1
        have hne : g • S ≠ T := (mem_filter.mp hgA).2
        have hge : t + 1 ≤ #(T ∪ g • S) := by
          by_contra! hle
          have hTsub : T ∪ g • S = T :=
            (eq_of_subset_of_card_le subset_union_left (by rw [hT.2]; omega)).symm
          have hgSsub : g • S ⊆ T := hTsub ▸ subset_union_right
          exact hne (eq_of_subset_of_card_le hgSsub (by rw [card_smul_finset, hT.2, hS.2]))
        exact (hterm_le g hgA).trans (pow_le_of_le_one hkr_nonneg hkr_le_one (by omega))
      calc ∑ g ∈ A₁, term g ≤ ∑ _g ∈ A₁, (k : ℝ) / (Fintype.card V : ℝ) :=
            Finset.sum_le_sum hterm₁
        _ = (#A₁ : ℝ) * ((k : ℝ) / (Fintype.card V : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((t ^ 2 : ℕ) : ℝ) * ((k : ℝ) / (Fintype.card V : ℝ)) := by gcongr
        _ = (t : ℝ) ^ 2 * (k : ℝ) / (Fintype.card V : ℝ) := by push_cast; ring
    have hsum_A₂ : ∑ g ∈ A₂, term g ≤ (k : ℝ) ^ t / (Fintype.card V : ℝ) := by
      have hterm₂ : ∀ g ∈ A₂, term g ≤ ((k : ℝ) / (Fintype.card V : ℝ)) ^ t := fun g hg ↦ by
        have hdisj : Disjoint T (g • S) := (mem_filter.mp hg).2.symm
        have hcard : #(T ∪ g • S) = t + t := by
          rw [card_union_of_disjoint hdisj, card_smul_finset, hT.2, hS.2]
        have h := hterm_le g (mem_filter.mp hg).1
        rwa [hcard, Nat.add_sub_cancel] at h
      have hv_pow : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) ^ (t - 1) :=
        le_self_pow₀ hv1 (by omega)
      calc ∑ g ∈ A₂, term g ≤ ∑ _g ∈ A₂, ((k : ℝ) / (Fintype.card V : ℝ)) ^ t :=
            Finset.sum_le_sum hterm₂
        _ = (#A₂ : ℝ) * ((k : ℝ) / (Fintype.card V : ℝ)) ^ t := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card V : ℝ) * ((k : ℝ) / (Fintype.card V : ℝ)) ^ t := by gcongr
        _ = (k : ℝ) ^ t / (Fintype.card V : ℝ) ^ (t - 1) := by
            rw [div_pow, show (Fintype.card V : ℝ) ^ t =
                (Fintype.card V : ℝ) ^ (t - 1) * (Fintype.card V : ℝ) by
              conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]]
            field_simp
        _ ≤ (k : ℝ) ^ t / (Fintype.card V : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hv_real_pos hv_pow
    rw [Finset.sum_div, ← Finset.sum_filter_add_sum_filter_not A (fun g ↦ Disjoint (g • S) T),
      add_comm]
    calc (∑ g ∈ A₁, term g) + (∑ g ∈ A₂, term g)
        ≤ (t : ℝ) ^ 2 * (k : ℝ) / (Fintype.card V : ℝ) + (k : ℝ) ^ t / (Fintype.card V : ℝ) :=
          add_le_add hsum_A₁ hsum_A₂
      _ = ((t : ℝ) ^ 2 * (k : ℝ) + (k : ℝ) ^ t) / (Fintype.card V : ℝ) := by ring
  · rw [powersetCard_eq_empty.mpr (by rw [card_univ]; omega)]
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, Finset.sum_const_zero,
      zero_div]
    positivity

/-- Upper bound on the separation parameter `packingAlpha` for semiregular (`IsCancelSMul`) actions
when `2 ≤ t < k`. -/
theorem packingAlpha_le_of_isCancelSMul (G V : Type*) [Group G] [Fintype G] [Fintype V]
    [DecidableEq V] [MulAction G V] [IsCancelSMul G V] {k t : ℕ} (ht : 2 ≤ t) (htk : t < k) :
    packingAlpha G V k t ≤
      (((t / 2 + 1) * (t + 1) : ℕ) : ℝ) * (t : ℝ) ^ t * (k : ℝ) ^ (2 * t) *
        (1 / (Fintype.card V : ℝ) +
          (nonFreeSubsetCount G V t : ℝ) / ((Fintype.card V).choose t : ℝ)) := by
  classical
  by_cases hkv : k ≤ Fintype.card V
  · have hv_pos : 0 < Fintype.card V := by omega
    have hprob :
        ∑ g ∈ (univ : Finset G).erase 1,
          (∑ T ∈ (univ : Finset V).powersetCard t,
            ((((univ : Finset V).powersetCard k).filter (fun B ↦ T ∪ g • T ⊆ B)).card : ℝ)) /
            ((Fintype.card V).choose k : ℝ) ≤
        ∑ g ∈ (univ : Finset G).erase 1,
          ∑ T ∈ (univ : Finset V).powersetCard t,
            ((k : ℝ) / (Fintype.card V : ℝ)) ^ (t + #(headSet g T)) := by
      refine Finset.sum_le_sum fun g _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun T hT ↦ ?_
      rw [← card_union_smul_eq g (mem_powersetCard.mp hT).2]
      exact card_filter_powersetCard_subset_div_le (T ∪ g • T) hkv hv_pos
    let P := Finset.range (t / 2 + 1) ×ˢ Finset.range (t + 1)
    let f : G → Finset V → ℕ × ℕ := fun g T ↦ (#(cycOrbits g T), #(headSet g T))
    have hfiber :
        ∑ g ∈ (univ : Finset G).erase 1,
          ∑ T ∈ (univ : Finset V).powersetCard t,
            ((k : ℝ) / (Fintype.card V : ℝ)) ^ (t + #(headSet g T)) =
        ∑ p ∈ P, ∑ g ∈ (univ : Finset G).erase 1,
          (#(((univ : Finset V).powersetCard t).filter
            (fun T ↦ #(cycOrbits g T) = p.1 ∧ #(headSet g T) = p.2)) : ℝ) *
            ((k : ℝ) / (Fintype.card V : ℝ)) ^ (t + p.2) := by
      have hinner : ∀ g ∈ (univ : Finset G).erase 1,
          ∑ T ∈ (univ : Finset V).powersetCard t,
            ((k : ℝ) / (Fintype.card V : ℝ)) ^ (t + #(headSet g T)) =
          ∑ p ∈ P,
            (#(((univ : Finset V).powersetCard t).filter
              (fun T ↦ #(cycOrbits g T) = p.1 ∧ #(headSet g T) = p.2)) : ℝ) *
              ((k : ℝ) / (Fintype.card V : ℝ)) ^ (t + p.2) := fun g hg ↦ by
        have hmaps : ∀ T ∈ (univ : Finset V).powersetCard t, f g T ∈ P := fun T hT ↦ by
          have hg1 : g ≠ 1 := (mem_erase.mp hg).1
          have hcardT : #T = t := (mem_powersetCard.mp hT).2
          have hq : #(cycOrbits g T) < t / 2 + 1 := by
            have h2 := two_mul_card_cycOrbits_le hg1 T; omega
          have hr : #(headSet g T) < t + 1 := by
            have hle := card_headSet_le g T; omega
          exact mem_product.mpr ⟨mem_range.mpr hq, mem_range.mpr hr⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hcongr : ∑ T ∈ ((univ : Finset V).powersetCard t).filter (fun T ↦ f g T = p),
              ((k : ℝ) / (Fintype.card V : ℝ)) ^ (t + #(headSet g T)) =
            ∑ _T ∈ ((univ : Finset V).powersetCard t).filter
              (fun T ↦ #(cycOrbits g T) = p.1 ∧ #(headSet g T) = p.2),
              ((k : ℝ) / (Fintype.card V : ℝ)) ^ (t + p.2) := by
          have hfilt : ((univ : Finset V).powersetCard t).filter (fun T ↦ f g T = p) =
              ((univ : Finset V).powersetCard t).filter
                (fun T ↦ #(cycOrbits g T) = p.1 ∧ #(headSet g T) = p.2) := by
            ext T; simp only [mem_filter, f, Prod.ext_iff]
          rw [hfilt]; exact Finset.sum_congr rfl fun T hT ↦ by rw [(mem_filter.mp hT).2.2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    have hP_card : (#P : ℝ) = (((t / 2 + 1) * (t + 1) : ℕ) : ℝ) := by
      simp [P, card_product, card_range]
    have hslice : ∀ p ∈ P,
        ∑ g ∈ (univ : Finset G).erase 1,
          (#(((univ : Finset V).powersetCard t).filter
            (fun T ↦ #(cycOrbits g T) = p.1 ∧ #(headSet g T) = p.2)) : ℝ) *
            ((k : ℝ) / (Fintype.card V : ℝ)) ^ (t + p.2) ≤
          (t : ℝ) ^ t * (k : ℝ) ^ (2 * t) *
            (1 / (Fintype.card V : ℝ) +
              (nonFreeSubsetCount G V t : ℝ) / ((Fintype.card V).choose t : ℝ)) := by
      intro p hp; rw [mem_product, mem_range, mem_range] at hp
      exact alpha_slice_sum_le G V ht htk hkv (by omega) (by omega)
    calc packingAlpha G V k t
        = ∑ g ∈ (univ : Finset G).erase 1,
            (∑ T ∈ (univ : Finset V).powersetCard t,
              ((((univ : Finset V).powersetCard k).filter (fun B ↦ T ∪ g • T ⊆ B)).card : ℝ)) /
              ((Fintype.card V).choose k : ℝ) := by rw [packingAlpha_eq_sum, Finset.sum_div]
      _ ≤ ∑ p ∈ P, ∑ g ∈ (univ : Finset G).erase 1,
            (#(((univ : Finset V).powersetCard t).filter
              (fun T ↦ #(cycOrbits g T) = p.1 ∧ #(headSet g T) = p.2)) : ℝ) *
              ((k : ℝ) / (Fintype.card V : ℝ)) ^ (t + p.2) := hprob.trans_eq hfiber
      _ ≤ ∑ _p ∈ P, (t : ℝ) ^ t * (k : ℝ) ^ (2 * t) *
            (1 / (Fintype.card V : ℝ) +
              (nonFreeSubsetCount G V t : ℝ) / ((Fintype.card V).choose t : ℝ)) :=
          Finset.sum_le_sum hslice
      _ = (((t / 2 + 1) * (t + 1) : ℕ) : ℝ) * (t : ℝ) ^ t * (k : ℝ) ^ (2 * t) *
            (1 / (Fintype.card V : ℝ) +
              (nonFreeSubsetCount G V t : ℝ) / ((Fintype.card V).choose t : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hP_card]; ring
  · rw [packingAlpha_def, powersetCard_eq_empty.mpr (by rw [card_univ]; omega), sum_empty,
      zero_div]
    positivity

/-- Semiregular separation and codegree bounds: for `2 ≤ t < k`, there exists `c₁ ≥ 1`
depending only on `k` and `t` such that every semiregular (`IsCancelSMul`) action satisfies
`packingAlpha G V k t ≤ c₁ * (1 / #V + nonFreeSubsetCount G V t / (#V).choose t)` and
`packingBeta G V k t ≤ c₁ / #V`. -/
theorem exists_semiregular_alpha_beta_bound (k t : ℕ) (ht : 2 ≤ t) (htk : t < k) :
    ∃ c₁ : ℝ, 1 ≤ c₁ ∧
      ∀ {G V : Type*} [Group G] [Fintype G] [Fintype V] [DecidableEq V] [MulAction G V]
        [IsCancelSMul G V],
        packingAlpha G V k t ≤
          c₁ * (1 / (Fintype.card V : ℝ) +
            (nonFreeSubsetCount G V t : ℝ) / ((Fintype.card V).choose t : ℝ)) ∧
        packingBeta G V k t ≤ c₁ / (Fintype.card V : ℝ) := by
  let cAlpha : ℝ := (((t / 2 + 1) * (t + 1) : ℕ) : ℝ) * (t : ℝ) ^ t * (k : ℝ) ^ (2 * t)
  let cBeta : ℝ := (t : ℝ) ^ 2 * (k : ℝ) + (k : ℝ) ^ t
  let c₁ : ℝ := max cAlpha cBeta
  have hc_one : 1 ≤ c₁ := by
    have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
    have hkt : (1 : ℝ) ≤ (k : ℝ) ^ t := one_le_pow₀ (by linarith)
    have hcb : 1 ≤ cBeta := by dsimp only [cBeta]; nlinarith
    exact hcb.trans (le_max_right cAlpha cBeta)
  refine ⟨c₁, hc_one, fun {G V} _ _ _ _ _ _ ↦ ⟨?_, ?_⟩⟩
  · have halpha := packingAlpha_le_of_isCancelSMul G V ht htk
    have hnonneg : 0 ≤ 1 / (Fintype.card V : ℝ) +
        (nonFreeSubsetCount G V t : ℝ) / ((Fintype.card V).choose t : ℝ) := by positivity
    exact halpha.trans (mul_le_mul_of_nonneg_right (le_max_left cAlpha cBeta) hnonneg)
  · have hbeta := packingBeta_le_of_isCancelSMul G V ht htk
    exact hbeta.trans (div_le_div_of_nonneg_right (le_max_right cAlpha cBeta) (Nat.cast_nonneg _))

end MainBounds

section ConcreteBounds

/-- On `ZMod 7` under translation by `Multiplicative (ZMod 7)`, `involutionCount = 0` and
`nonFreeSubsetCount = 0` for `t = 2`. -/
theorem nonFreeSubsetCount_zmod_seven_two :
    Group.involutionCount (Multiplicative (ZMod 7)) = 0 ∧
      nonFreeSubsetCount (Multiplicative (ZMod 7)) (ZMod 7) 2 = 0 := by
  have hi : Group.involutionCount (Multiplicative (ZMod 7)) = 0 := by
    rw [Group.involutionCount_eq_card_filter, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro g hg; rw [Finset.mem_filter] at hg
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective g
    have hx : x ≠ 0 ∧ x + x = 0 := by
      refine ⟨fun h0 ↦ hg.2.1 (by rw [h0]; rfl), ?_⟩
      simpa using congrArg Multiplicative.toAdd hg.2.2
    revert x hx; decide
  exact ⟨hi, by rw [nonFreeSubsetCount_two_eq, hi, zero_mul, Nat.zero_div]⟩

/-- On `ZMod 7` under translation by `Multiplicative (ZMod 7)`,
`packingBeta (Multiplicative (ZMod 7)) (ZMod 7) 3 2 ≤ 3`. -/
theorem packingBeta_zmod_seven_le :
    packingBeta (Multiplicative (ZMod 7)) (ZMod 7) 3 2 ≤ 3 := by
  have h := packingBeta_le_of_isCancelSMul (Multiplicative (ZMod 7)) (ZMod 7)
    (k := 3) (t := 2) (by decide) (by decide)
  rw [ZMod.card] at h; norm_num at h; exact h

/-- On `ZMod 7` under translation by `Multiplicative (ZMod 7)`,
`packingAlpha (Multiplicative (ZMod 7)) (ZMod 7) 3 2 ≤ 1944 / 7`. -/
theorem packingAlpha_zmod_seven_le :
    packingAlpha (Multiplicative (ZMod 7)) (ZMod 7) 3 2 ≤ 1944 / 7 := by
  have h := packingAlpha_le_of_isCancelSMul (Multiplicative (ZMod 7)) (ZMod 7)
    (k := 3) (t := 2) (by decide) (by decide)
  rw [nonFreeSubsetCount_zmod_seven_two.2, ZMod.card] at h; norm_num at h; exact h

/-- Concrete semiregular separation and codegree bound on `G = Multiplicative (ZMod 7)` acting by
translation on `V = ZMod 7` for `k = 3`, `t = 2`. -/
theorem semiregular_alpha_beta_bound_zmod_seven :
    ∃ c₁ : ℝ, 1 ≤ c₁ ∧
      packingAlpha (Multiplicative (ZMod 7)) (ZMod 7) 3 2 ≤
        c₁ * (1 / (Fintype.card (ZMod 7) : ℝ) +
          (nonFreeSubsetCount (Multiplicative (ZMod 7)) (ZMod 7) 2 : ℝ) /
            ((Fintype.card (ZMod 7)).choose 2 : ℝ)) ∧
      packingBeta (Multiplicative (ZMod 7)) (ZMod 7) 3 2 ≤
        c₁ / (Fintype.card (ZMod 7) : ℝ) := by
  obtain ⟨c₁, hc₁, hbound⟩ := exists_semiregular_alpha_beta_bound 3 2 (by decide) (by decide)
  exact ⟨c₁, hc₁, hbound (G := Multiplicative (ZMod 7)) (V := ZMod 7)⟩

end ConcreteBounds

end Papers.arxiv_2610_10973
