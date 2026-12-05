module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Asymmetric Stream Allocation and Linear Decodability in MIMO Coded
   Caching", arXiv:2603.06534 (v3), https://arxiv.org/abs/2603.06534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Count
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Papers.arxiv_2603_06534.AsymmetricScheduling
public import Papers.arxiv_2603_06534.DecodabilityModel
public import Papers.arxiv_2603_06534.SystemModel

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_06534.LinearDecodability

/-!
# Achievable DoF Scaling Regimes (`Fig. 3(a)`, `L = 11, G = 8`)

This module formalizes the achievable DoF comparison in Fig. 3(a) for `(L, G) = (11, 8)`
and `K = 20` across the three v3 scenarios `(t, Ω) ∈ {(1, 4), (2, 5), (3, 5)}`, verifying the
exact symmetric feasible stream sets `\mathcal{B}_\Omega` (`DoF_ref`), the symmetric threshold
ratios `\eta_{\mathrm{Tx}}, \eta_{\mathrm{Rx}}`, and explicit linearly decodable asymmetric
schedules with `1 ≤ β_k ≤ 8` for every plotted DoF value under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2603.06534».feasibleSymBetaSet_11_8_1_4`, `feasibleSymBetaSet_11_8_2_5`,
  `feasibleSymBetaSet_11_8_3_5`: exact symmetric feasible sets `\mathcal{B}_4 = {1, 2, 3, 4}` at
  `(t, Ω) = (1, 4)`, `\mathcal{B}_5 = {3}` at `(t, Ω) = (2, 5)`, and `\mathcal{B}_5 = {4, 8}`
  at `(t, Ω) = (3, 5)`.
- `Papers.«arxiv-2603.06534».fig3a_sym_params`, `sim_fig3a_sym_dof_eq`: exact symmetric base
  parameters (`symBetaHat`, `symBHat`, `symSHat`, `symEtaTx`, `symEtaRx`, `symEtaTxFloor`) and
  baseline `DoF_ref` bar sets `{4, 8, 12, 16}`, `{15}`, and `{20, 40}`.
- `Papers.«arxiv-2603.06534».sim_fig3a_sp1_dof_achievable`: linearly decodable schedules for
  `(K, L, G, t, Ω) = (20, 11, 8, 1, 4)` achieving `DoF_sch ∈ {4, 6, 8, 10, 12, 14, 16, 18}` with
  every target user receiving `1 ≤ β_k ≤ 8` streams.
- `Papers.«arxiv-2603.06534».sim_fig3a_sp2_dof_achievable`: linearly decodable schedules for
  `(K, L, G, t, Ω) = (20, 11, 8, 2, 5)` achieving `DoF_sch ∈ {15, 18, 21, 24}` with
  `1 ≤ β_k ≤ 8` (realized via `exmp2BaseCol 0` augmented with subsets of
  `{{0, 1, 4}, {0, 2, 3}, {1, 2, 3}} ⊆ exmp2BaseCol 1`).
- `Papers.«arxiv-2603.06534».sim_fig3a_sp3_dof_achievable`: linearly decodable schedules for
  `(K, L, G, t, Ω) = (20, 11, 8, 3, 5)` achieving `DoF_sch ∈ {20, 24, 28, 32, 36, 40}` with
  `1 ≤ β_k ≤ 8` via multiplicity vectors `(c₀, c₁, c₂, c₃, c₄)` over the five `4`-subsets
  `Finset.univ.erase j` of `Fin 5`.

## Source correspondence

Corresponds to `Revised_and_Submit_1/SimulationResults.tex`
(caption of `Fig. 3` at line 21, and lines 36–54) and
`Figs/Plot_scal_cc_gain_single.tex` (lines 208–269,
Fig. 3(a), `arXiv:2603.06534v3`).

## Formalization notes

None in `Fig. 3(a)`.
-/

public section

namespace Papers.arxiv_2603_06534

/-! ### Generic helpers for `Fin 20` embeddings and `Multiset` schedules -/

private lemma userStreamCount_fin20_of_embed {m : ℕ} (hm : m ≤ 20)
    (s : Multiset (Finset (Fin m))) (k : Fin 20) (hk : k.1 < m) :
    userStreamCount (s.map (Finset.map (Fin.castLEEmb hm))) k =
      userStreamCount s ⟨k.1, hk⟩ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons T s ih =>
      simp only [Multiset.map_cons, userStreamCount_cons, ih]
      congr 1
      have hk_eq : (⟨k.1, hk⟩ : Fin m) ∈ T ↔ k ∈ T.map (Fin.castLEEmb hm) := by
        simp only [Finset.mem_map, Fin.castLEEmb_apply, Fin.ext_iff]
        exact ⟨fun hx ↦ ⟨⟨k.1, hk⟩, hx, rfl⟩,
          fun ⟨x, hx, hxk⟩ ↦ (Fin.ext hxk : x = ⟨k.1, hk⟩) ▸ hx⟩
      by_cases h : (⟨k.1, hk⟩ : Fin m) ∈ T
      · simp [h, hk_eq.mp h]
      · simp [h, mt hk_eq.mpr h]

private lemma validGroupSet_fin20_of_embed {t m : ℕ} (hm : m ≤ 20)
    {s : Multiset (Finset (Fin m))} (hval : ValidGroupSet t Finset.univ s) :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < m
    ValidGroupSet t 𝒦 (s.map (Finset.map (Fin.castLEEmb hm))) := by
  intro 𝒦
  rw [validGroupSet_iff]
  rintro T hT
  rcases Multiset.mem_map.mp hT with ⟨T₀, hT₀, rfl⟩
  have hT₀' := (validGroupSet_iff t Finset.univ s).mp hval T₀ hT₀
  refine ⟨fun k hk ↦ ?_, by rw [Finset.card_map, hT₀'.2]⟩
  rcases Finset.mem_map.mp hk with ⟨x, _, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩

private lemma condC1_condC2_fin20_of_embed {L G m : ℕ} (hm : m ≤ 20)
    {s : Multiset (Finset (Fin m))}
    (hC1 : CondC1 L Finset.univ s) (hC2 : CondC2 G Finset.univ s) :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < m
    CondC1 L 𝒦 (s.map (Finset.map (Fin.castLEEmb hm))) ∧
      CondC2 G 𝒦 (s.map (Finset.map (Fin.castLEEmb hm))) := by
  intro 𝒦
  refine ⟨?_, ?_⟩
  · rw [condC1_iff]
    rintro T hT
    rcases Multiset.mem_map.mp hT with ⟨T₀, hT₀, rfl⟩
    have hmul : groupMultiplicity (s.map (Finset.map (Fin.castLEEmb hm)))
          (T₀.map (Fin.castLEEmb hm)) = groupMultiplicity s T₀ := by
      rw [groupMultiplicity_def, groupMultiplicity_def,
        Multiset.count_map_eq_count' _ _ (Finset.map_injective (Fin.castLEEmb hm))]
    have hsum : ∑ k' ∈ 𝒦 \ T₀.map (Fin.castLEEmb hm),
          userStreamCount (s.map (Finset.map (Fin.castLEEmb hm))) k' =
        ∑ k' ∈ Finset.univ \ T₀, userStreamCount s k' := by
      refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp
        (Finset.mem_sdiff.mp hk).1).2⟩) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨hk𝒦, hknT⟩ := Finset.mem_sdiff.mp hk
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hx ↦ hknT
          (Finset.mem_map.mpr ⟨⟨k.1, (Finset.mem_filter.mp hk𝒦).2⟩, hx, Fin.ext rfl⟩)⟩
      · intro _ _ _ _ heq; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
      · intro x hx
        refine ⟨⟨x.1, Nat.lt_of_lt_of_le x.2 hm⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, x.2⟩, fun hxm' ↦ ?_⟩, Fin.ext rfl⟩
        rcases Finset.mem_map.mp hxm' with ⟨y, hy, hyx⟩
        exact (Finset.mem_sdiff.mp hx).2 ((Fin.ext (by simpa using congrArg Fin.val hyx) : y =
          x) ▸ hy)
      · intro k hk
        exact userStreamCount_fin20_of_embed hm s k
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2
    rw [hmul, hsum]
    exact (condC1_iff L Finset.univ s).mp hC1 T₀ hT₀
  · rw [condC2_iff]
    intro k hk
    have hkm : k.1 < m := (Finset.mem_filter.mp hk).2
    rw [userStreamCount_fin20_of_embed hm s k hkm]
    exact (condC2_iff G Finset.univ s).mp hC2 ⟨k.1, hkm⟩ (Finset.mem_univ _)

private lemma asymDoF_fin20_of_embed {m : ℕ} (hm : m ≤ 20) (s : Multiset (Finset (Fin m))) :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < m
    asymDoF 𝒦 (s.map (Finset.map (Fin.castLEEmb hm))) = asymDoF Finset.univ s := by
  intro 𝒦
  rw [asymDoF_def, asymDoF_def]
  refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq))
    (fun x _ ↦ ⟨⟨x.1, Nat.lt_of_lt_of_le x.2 hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Fin.ext rfl⟩)
    (fun k hk ↦ userStreamCount_fin20_of_embed hm s k (Finset.mem_filter.mp hk).2)

private lemma userStreamCount_replicate {K : ℕ} (T : Finset (Fin K)) (k : Fin K) (n : ℕ) :
    userStreamCount (Multiset.replicate n T) k = if k ∈ T then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Multiset.replicate_succ, userStreamCount_cons, ih]
      split_ifs <;> omega

private lemma groupMultiplicity_replicate {K : ℕ} (T₁ T₂ : Finset (Fin K)) (n : ℕ) :
    groupMultiplicity (Multiset.replicate n T₁) T₂ = if T₁ = T₂ then n else 0 := by
  rw [groupMultiplicity_def, Multiset.count_replicate]

private lemma userStreamCount_finset_val {K : ℕ} (s : Finset (Finset (Fin K))) (k : Fin K) :
    userStreamCount s.val k = (s.filter fun T ↦ k ∈ T).card := by
  rw [userStreamCount_def, ← Finset.filter_val]
  rfl

private lemma groupMultiplicity_finset_val {K : ℕ} (s : Finset (Finset (Fin K)))
    (T : Finset (Fin K)) :
    groupMultiplicity s.val T = if T ∈ s then 1 else 0 := by
  rw [groupMultiplicity_def]
  by_cases hT : T ∈ s
  · simp [hT, Multiset.count_eq_one_of_mem s.nodup hT]
  · simp [hT]

private lemma userStreamCount_sum {K : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Multiset (Finset (Fin K))) (k : Fin K) :
    userStreamCount (∑ j ∈ s, f j) k = ∑ j ∈ s, userStreamCount (f j) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, userStreamCount_add, ih]

private lemma groupMultiplicity_sum {K : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Multiset (Finset (Fin K))) (T : Finset (Fin K)) :
    groupMultiplicity (∑ j ∈ s, f j) T = ∑ j ∈ s, groupMultiplicity (f j) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, groupMultiplicity_add, ih]

private lemma mem_sum_multiset_iff {α ι : Type*} (s : Finset ι)
    (f : ι → Multiset α) (x : α) :
    x ∈ ∑ j ∈ s, f j ↔ ∃ j ∈ s, x ∈ f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.mem_add, ih]
      exact ⟨by rintro (hx | ⟨j, hj, hxj⟩); exacts [⟨a, Finset.mem_insert_self a s, hx⟩,
          ⟨j, Finset.mem_insert_of_mem hj, hxj⟩],
        by rintro ⟨j, hj, hxj⟩
           rcases Finset.mem_insert.mp hj with rfl | hj'
           · exact Or.inl hxj
           · exact Or.inr ⟨j, hj', hxj⟩⟩

private lemma card_sum_multiset {α ι : Type*} (s : Finset ι)
    (f : ι → Multiset α) :
    (∑ j ∈ s, f j).card = ∑ j ∈ s, (f j).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, ih]

private lemma fin20_embed_witness {t L G m : ℕ} (hm : m ≤ 20)
    (s : Multiset (Finset (Fin m))) (hval : ValidGroupSet t Finset.univ s)
    (hC1 : CondC1 L Finset.univ s) (hC2 : CondC2 G Finset.univ s)
    (P : ℕ → Prop) (hP : ∀ i : Fin m, P (userStreamCount s i))
    {d : ℕ} (hd : asymDoF Finset.univ s = d) :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < m
    ∃ 𝒮 : Multiset (Finset (Fin 20)),
      ValidGroupSet t 𝒦 𝒮 ∧ CondC1 L 𝒦 𝒮 ∧ CondC2 G 𝒦 𝒮 ∧
      (∀ k ∈ 𝒦, P (userStreamCount 𝒮 k)) ∧ asymDoF 𝒦 𝒮 = d ∧
      ∃ H : Fin 20 → Matrix (Fin G) (Fin L) ℂ, IsLinearlyDecodable L G 𝒦 𝒮 H := by
  intro 𝒦
  let 𝒮 := s.map (Finset.map (Fin.castLEEmb hm))
  have hval' := validGroupSet_fin20_of_embed hm hval
  obtain ⟨hC1', hC2'⟩ := condC1_condC2_fin20_of_embed hm hC1 hC2
  refine ⟨𝒮, hval', hC1', hC2', fun k hk ↦ ?_, ?_,
    linear_decodability_exists_channel 𝒦 𝒮 hval' hC1' hC2'⟩
  · rw [userStreamCount_fin20_of_embed hm s k (Finset.mem_filter.mp hk).2]; exact hP _
  · rw [asymDoF_fin20_of_embed hm, hd]

private lemma fin20_finset_fig3a_witness {t m : ℕ} (hm : m ≤ 20)
    (S0 : Finset (Finset (Fin m))) (hcard : ∀ T ∈ S0, T.card = t + 1)
    (hC1 : ∀ T ∈ S0, 1 + ∑ k' ∈ Finset.univ \ T, (S0.filter fun U ↦ k' ∈ U).card ≤ 11)
    (hlo : ∀ k : Fin m, 1 ≤ (S0.filter fun U ↦ k ∈ U).card)
    (hhi : ∀ k : Fin m, (S0.filter fun U ↦ k ∈ U).card ≤ 8)
    {d : ℕ} (hd : S0.card * (t + 1) = d) :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < m
    ∃ 𝒮 : Multiset (Finset (Fin 20)), ValidGroupSet t 𝒦 𝒮 ∧ CondC1 11 𝒦 𝒮 ∧ CondC2 8 𝒦 𝒮 ∧
      (∀ k ∈ 𝒦, 1 ≤ userStreamCount 𝒮 k ∧ userStreamCount 𝒮 k ≤ 8) ∧ asymDoF 𝒦 𝒮 = d ∧
      ∃ H : Fin 20 → Matrix (Fin 8) (Fin 11) ℂ, IsLinearlyDecodable 11 8 𝒦 𝒮 H := by
  have hval : ValidGroupSet t Finset.univ S0.val := by
    rw [validGroupSet_iff]; exact fun T hT ↦ ⟨Finset.subset_univ T, hcard T hT⟩
  have hC1' : CondC1 11 Finset.univ S0.val := by
    rw [condC1_iff]
    intro T hT
    have hT' : T ∈ S0 := hT
    simp only [userStreamCount_finset_val, groupMultiplicity_finset_val, hT', ↓reduceIte]
    rw [add_comm]; exact hC1 T hT'
  have hC2' : CondC2 8 Finset.univ S0.val := by
    rw [condC2_iff]; exact fun k _ ↦ by rw [userStreamCount_finset_val]; exact hhi k
  refine fin20_embed_witness hm S0.val hval hC1' hC2' (fun n ↦ 1 ≤ n ∧ n ≤ 8)
    (fun i ↦ by rw [userStreamCount_finset_val]; exact ⟨hlo i, hhi i⟩)
    (by rw [asymDoF_eq_card_mul Finset.univ hval, Finset.card_val]; exact hd)

/-! ### Symmetric baseline feasible sets for `Fig. 3(a)` (`L = 11, G = 8`) -/

/-- Exact symmetric feasible stream set `\mathcal{B}_{\Omega=4} = \{1, 2, 3, 4\}` for
`(L, G, t) = (11, 8, 1)`, yielding `DoF_ref ∈ {4, 8, 12, 16}` in `Fig. 3(a)`. -/
theorem feasibleSymBetaSet_11_8_1_4 : feasibleSymBetaSet 11 8 1 4 = {1, 2, 3, 4} := by
  ext b
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_feasibleSymBetaSet_iff]
  have hB : symBetaHat 1 4 = 1 := by rw [symBetaHat_def]; decide
  have hS : symSHat 1 4 = 3 := by rw [symSHat_def, symBHat_def]; decide
  rw [hB, hS]
  constructor
  · rintro ⟨η, hη, rfl, hL, _⟩
    have hη14 : η = 1 ∨ η = 2 ∨ η = 3 ∨ η = 4 := by omega
    rcases hη14 with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;>
      [exact ⟨1, by omega, by omega, by omega, by omega⟩;
        exact ⟨2, by omega, by omega, by omega, by omega⟩;
        exact ⟨3, by omega, by omega, by omega, by omega⟩;
        exact ⟨4, by omega, by omega, by omega, by omega⟩]

/-- Exact symmetric feasible stream set `\mathcal{B}_{\Omega=5} = \{3\}` for
`(L, G, t) = (11, 8, 2)` (`\eta_{\mathrm{Tx}} = 22/13 < 2`, `\eta_{\mathrm{Rx}} = 8/3 < 3`),
yielding `DoF_ref = {15}` in `Fig. 3(a)`. -/
theorem feasibleSymBetaSet_11_8_2_5 : feasibleSymBetaSet 11 8 2 5 = {3} := by
  ext b
  simp only [Set.mem_singleton_iff, mem_feasibleSymBetaSet_iff]
  have hB : symBetaHat 2 5 = 3 := by rw [symBetaHat_def]; decide
  have hS : symSHat 2 5 = 2 := by rw [symSHat_def, symBHat_def]; decide
  rw [hB, hS]
  constructor
  · rintro ⟨η, hη, rfl, hL, _⟩
    have hη1 : η = 1 := by omega
    subst hη1; decide
  · rintro rfl; exact ⟨1, by omega, by omega, by omega, by omega⟩

/-- Exact symmetric feasible stream set `\mathcal{B}_{\Omega=5} = \{4, 8\}` for
`(L, G, t) = (11, 8, 3)` (`\eta_{\mathrm{Tx}} = 11/5`, `\eta_{\mathrm{Rx}} = 2`), yielding
`DoF_ref ∈ {20, 40}` in `Fig. 3(a)`. -/
theorem feasibleSymBetaSet_11_8_3_5 : feasibleSymBetaSet 11 8 3 5 = {4, 8} := by
  ext b
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_feasibleSymBetaSet_iff]
  have hB : symBetaHat 3 5 = 4 := by rw [symBetaHat_def]; decide
  have hS : symSHat 3 5 = 1 := by rw [symSHat_def, symBHat_def]; decide
  rw [hB, hS]
  constructor
  · rintro ⟨η, hη, rfl, hL, hG⟩
    have hη12 : η = 1 ∨ η = 2 := by omega
    rcases hη12 with rfl | rfl <;> [left; right] <;> rfl
  · rintro (rfl | rfl) <;> [exact ⟨1, by omega, by omega, by omega, by omega⟩;
      exact ⟨2, by omega, by omega, by omega, by omega⟩]

/-- Exact symmetric baseline parameters (`\hat{\beta}`, `\hat{B}`, `\hat{S}`, `\eta_{\mathrm{Tx}}`,
`\eta_{\mathrm{Rx}}`, and `\lfloor \eta_{\mathrm{Tx}} \rfloor`) for the three scenarios in
`Fig. 3(a)` at `(L, G) = (11, 8)`. -/
theorem fig3a_sym_params :
    (symBetaHat 1 4 = 1 ∧ symBHat 1 4 = 2 ∧ symSHat 1 4 = 3 ∧
      symEtaTx 11 1 4 = (33 : ℝ) / 7 ∧ symEtaRx 8 1 4 = 8 ∧
      symEtaTxFloor 11 1 4 = 4 ∧ symSatRxAntennas 11 1 4 = 4) ∧
    (symBetaHat 2 5 = 3 ∧ symBHat 2 5 = 5 ∧ symSHat 2 5 = 2 ∧
      symEtaTx 11 2 5 = (22 : ℝ) / 13 ∧ symEtaRx 8 2 5 = (8 : ℝ) / 3 ∧
      symEtaTxFloor 11 2 5 = 1) ∧
    (symBetaHat 3 5 = 4 ∧ symBHat 3 5 = 5 ∧ symSHat 3 5 = 1 ∧
      symEtaTx 11 3 5 = (11 : ℝ) / 5 ∧ symEtaRx 8 3 5 = 2 ∧
      symEtaTxFloor 11 3 5 = 2) := by
  have h1 : symBetaHat 1 4 = 1 ∧ symBHat 1 4 = 2 ∧ symSHat 1 4 = 3 := by
    rw [symBetaHat_def, symBHat_def, symSHat_def, symBHat_def]; decide
  have h2 : symBetaHat 2 5 = 3 ∧ symBHat 2 5 = 5 ∧ symSHat 2 5 = 2 := by
    rw [symBetaHat_def, symBHat_def, symSHat_def, symBHat_def]; decide
  have h3 : symBetaHat 3 5 = 4 ∧ symBHat 3 5 = 5 ∧ symSHat 3 5 = 1 := by
    rw [symBetaHat_def, symBHat_def, symSHat_def, symBHat_def]; decide
  refine ⟨⟨h1.1, h1.2.1, h1.2.2, ?_, ?_, ?_, ?_⟩, ⟨h2.1, h2.2.1, h2.2.2, ?_, ?_, ?_⟩,
    ⟨h3.1, h3.2.1, h3.2.2, ?_, ?_, ?_⟩⟩
  · rw [symEtaTx_def, h1.1, h1.2.2]; norm_num
  · rw [symEtaRx_def, h1.1]; norm_num
  · rw [symEtaTxFloor_def, h1.1, h1.2.2]
  · rw [symSatRxAntennas_def, symEtaTxFloor_def, h1.1, h1.2.2]
  · rw [symEtaTx_def, h2.1, h2.2.2]; norm_num
  · rw [symEtaRx_def, h2.1]; norm_num
  · rw [symEtaTxFloor_def, h2.1, h2.2.2]
  · rw [symEtaTx_def, h3.1, h3.2.2]; norm_num
  · rw [symEtaRx_def, h3.1]; norm_num
  · rw [symEtaTxFloor_def, h3.1, h3.2.2]

/-- Exact symmetric baseline `DoF_ref` bar sets for the three `(t, Ω)` scenarios
`(1, 4)`, `(2, 5)`, and `(3, 5)` at `(L, G) = (11, 8)`:
`{4, 8, 12, 16}`, `{15}`, and `{20, 40}`. -/
theorem sim_fig3a_sym_dof_eq :
    {d : ℕ | ∃ β ∈ feasibleSymBetaSet 11 8 1 4, d = 4 * β} = {4, 8, 12, 16} ∧
      {d : ℕ | ∃ β ∈ feasibleSymBetaSet 11 8 2 5, d = 5 * β} = {15} ∧
      {d : ℕ | ∃ β ∈ feasibleSymBetaSet 11 8 3 5, d = 5 * β} = {20, 40} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [feasibleSymBetaSet_11_8_1_4]
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨β, rfl | rfl | rfl | rfl, rfl⟩ <;> simp,
      by rintro (rfl | rfl | rfl | rfl) <;>
        [exact ⟨1, by simp⟩; exact ⟨2, by simp⟩; exact ⟨3, by simp⟩; exact ⟨4, by simp⟩]⟩
  · rw [feasibleSymBetaSet_11_8_2_5]
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨β, rfl, rfl⟩; simp, by rintro rfl; exact ⟨3, by simp⟩⟩
  · rw [feasibleSymBetaSet_11_8_3_5]
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨β, rfl | rfl, rfl⟩ <;> simp,
      by rintro (rfl | rfl) <;> [exact ⟨4, by simp⟩; exact ⟨8, by simp⟩]⟩

/-! ### Scenario `sp1`: `(K, L, G, t, Ω) = (20, 11, 8, 1, 4)` -/

private def sp1Tail : Finset (Finset (Fin 4)) :=
  {{0, 2}, {0, 3}, {1, 2}, {1, 3}}

private def sp1HighSched (r : ℕ) : Multiset (Finset (Fin 4)) :=
  Multiset.replicate r {0, 1} + sp1Tail.val

private lemma sp1HighSched_props {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) :
    ValidGroupSet 1 Finset.univ (sp1HighSched r) ∧ CondC1 11 Finset.univ (sp1HighSched r) ∧
      CondC2 8 Finset.univ (sp1HighSched r) ∧
      (∀ k : Fin 4, 1 ≤ userStreamCount (sp1HighSched r) k ∧
        userStreamCount (sp1HighSched r) k ≤ 8) ∧
      asymDoF Finset.univ (sp1HighSched r) = 2 * r + 8 := by
  have hval : ValidGroupSet 1 Finset.univ (sp1HighSched r) := by
    rw [validGroupSet_iff]
    intro T hT
    simp only [sp1HighSched, sp1Tail, Multiset.mem_add, Multiset.mem_replicate, Finset.mem_val,
      Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with ⟨_, rfl⟩ | (rfl | rfl | rfl | rfl) <;> decide
  have hc : ∀ k : Fin 4, userStreamCount (sp1HighSched r) k =
      (if k ∈ ({0, 1} : Finset (Fin 4)) then r else 0) + 2 := by
    intro k
    have htail : ∀ u : Fin 4, (sp1Tail.filter fun T ↦ u ∈ T).card = 2 := by
      rw [sp1Tail]; decide
    simp only [sp1HighSched, userStreamCount_add, userStreamCount_replicate,
      userStreamCount_finset_val, htail k]
  have hC1 : CondC1 11 Finset.univ (sp1HighSched r) := by
    rw [condC1_iff]
    intro T hT
    have hm : ∀ X : Finset (Fin 4), groupMultiplicity (sp1HighSched r) X =
        (if ({0, 1} : Finset (Fin 4)) = X then r else 0) + if X ∈ sp1Tail then 1 else 0 := by
      intro X
      rw [sp1HighSched, groupMultiplicity_add, groupMultiplicity_replicate,
        groupMultiplicity_finset_val]
    simp only [sp1HighSched, Multiset.mem_add, Multiset.mem_replicate, Finset.mem_val] at hT
    rcases hT with ⟨_, rfl⟩ | hTtail
    · have hs : (Finset.univ : Finset (Fin 4)) \ {0, 1} = {2, 3} := by decide
      have hni : ({0, 1} : Finset (Fin 4)) ∉ sp1Tail := by rw [sp1Tail]; decide
      have h23 : (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) ∧
          (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
      rw [hs, Finset.sum_pair (by decide), hc 2, hc 3, hm]
      simp [h23.1, h23.2, hni]; omega
    · have hprop : ∀ U ∈ sp1Tail, ({0, 1} : Finset (Fin 4)) ≠ U ∧ (Finset.univ \ U).card = 2 ∧
          ((Finset.univ \ U).filter fun k' ↦ k' ∈ ({0, 1} : Finset (Fin 4))).card = 1 := by
        rw [sp1Tail]; decide
      obtain ⟨hne, hcard, hinter⟩ := hprop T hTtail
      have hsum : ∑ k' ∈ Finset.univ \ T, userStreamCount (sp1HighSched r) k' = r + 4 := by
        simp_rw [hc, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        rw [hinter, hcard]; ring
      rw [hsum, hm T]
      simp only [hne, hTtail, ↓reduceIte, Nat.zero_add]; omega
  have hpos : ∀ k : Fin 4, 1 ≤ userStreamCount (sp1HighSched r) k ∧
      userStreamCount (sp1HighSched r) k ≤ 8 := fun k ↦ by rw [hc k]; split_ifs <;> omega
  have hC2 : CondC2 8 Finset.univ (sp1HighSched r) := by
    rw [condC2_iff]; exact fun k _ ↦ (hpos k).2
  have hdof : asymDoF Finset.univ (sp1HighSched r) = 2 * r + 8 := by
    rw [asymDoF_eq_card_mul Finset.univ hval, sp1HighSched, Multiset.card_add,
      Multiset.card_replicate, Finset.card_val, show sp1Tail.card = 4 by rw [sp1Tail]; decide]
    ring
  exact ⟨hval, hC1, hC2, hpos, hdof⟩

private lemma sp1_high_witness (r : ℕ) (hr1 : 1 ≤ r) (hr5 : r ≤ 5) {d : ℕ} (hd : 2 * r + 8 = d) :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < 4
    ∃ 𝒮 : Multiset (Finset (Fin 20)), ValidGroupSet 1 𝒦 𝒮 ∧ CondC1 11 𝒦 𝒮 ∧ CondC2 8 𝒦 𝒮 ∧
      (∀ k ∈ 𝒦, 1 ≤ userStreamCount 𝒮 k ∧ userStreamCount 𝒮 k ≤ 8) ∧ asymDoF 𝒦 𝒮 = d ∧
      ∃ H : Fin 20 → Matrix (Fin 8) (Fin 11) ℂ, IsLinearlyDecodable 11 8 𝒦 𝒮 H := by
  obtain ⟨hval, hC1, hC2, hpos, hdof⟩ := sp1HighSched_props hr1 hr5
  exact fin20_embed_witness (by decide : 4 ≤ 20) (sp1HighSched r) hval hC1 hC2
    (fun n ↦ 1 ≤ n ∧ n ≤ 8) hpos (hdof.trans hd)

/-- `Fig. 3(a)` (`sp1`): For `(K, L, G, t, Ω) = (20, 11, 8, 1, 4)`, every plotted asymmetric DoF
`d ∈ {4, 6, 8, 10, 12, 14, 16, 18}` is linearly decodable with all `4` target users receiving
`1 ≤ β_k ≤ 8` streams. -/
theorem sim_fig3a_sp1_dof_achievable :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < 4
    𝒦.card = 4 ∧
    ∀ d ∈ ({4, 6, 8, 10, 12, 14, 16, 18} : Finset ℕ),
      ∃ 𝒮 : Multiset (Finset (Fin 20)),
        ValidGroupSet 1 𝒦 𝒮 ∧ CondC1 11 𝒦 𝒮 ∧ CondC2 8 𝒦 𝒮 ∧
        (∀ k ∈ 𝒦, 1 ≤ userStreamCount 𝒮 k ∧ userStreamCount 𝒮 k ≤ 8) ∧ asymDoF 𝒦 𝒮 = d ∧
        ∃ H : Fin 20 → Matrix (Fin 8) (Fin 11) ℂ, IsLinearlyDecodable 11 8 𝒦 𝒮 H := by
  refine ⟨by decide, fun d hd ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fin20_finset_fig3a_witness (by decide : 4 ≤ 20)
      ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4)))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fin20_finset_fig3a_witness (by decide : 4 ≤ 20)
      ({{0, 1}, {0, 2}, {1, 3}} : Finset (Finset (Fin 4)))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fin20_finset_fig3a_witness (by decide : 4 ≤ 20)
      ({{0, 1}, {0, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4)))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact sp1_high_witness 1 (by omega) (by omega) rfl
  · exact sp1_high_witness 2 (by omega) (by omega) rfl
  · exact sp1_high_witness 3 (by omega) (by omega) rfl
  · exact sp1_high_witness 4 (by omega) (by omega) rfl
  · exact sp1_high_witness 5 (by omega) (by omega) rfl

/-! ### Scenario `sp2`: `(K, L, G, t, Ω) = (20, 11, 8, 2, 5)` -/

private def sp2AddPool : Finset (Finset (Fin 5)) :=
  {{0, 1, 4}, {0, 2, 3}, {1, 2, 3}}

private lemma sp2Subset_witness (A : Finset (Finset (Fin 5))) (hA : A ⊆ sp2AddPool)
    {d : ℕ} (hd : 15 + 3 * A.card = d) :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < 5
    ∃ 𝒮 : Multiset (Finset (Fin 20)), ValidGroupSet 2 𝒦 𝒮 ∧ CondC1 11 𝒦 𝒮 ∧ CondC2 8 𝒦 𝒮 ∧
      (∀ k ∈ 𝒦, 1 ≤ userStreamCount 𝒮 k ∧ userStreamCount 𝒮 k ≤ 8) ∧ asymDoF 𝒦 𝒮 = d ∧
      ∃ H : Fin 20 → Matrix (Fin 8) (Fin 11) ℂ, IsLinearlyDecodable 11 8 𝒦 𝒮 H := by
  let S0 : Finset (Finset (Fin 5)) := exmp2BaseCol 0 ∪ A
  have hsub_all : S0 ⊆ exmp2BaseCol 0 ∪ sp2AddPool := Finset.union_subset_union_right hA
  have hdisj : Disjoint (exmp2BaseCol 0) sp2AddPool := by
    rw [exmp2BaseCol_zero, sp2AddPool]; decide
  have hcard : ∀ T ∈ S0, T.card = 3 := fun T hT ↦
    (by rw [exmp2BaseCol_zero, sp2AddPool]; decide :
      ∀ U ∈ exmp2BaseCol 0 ∪ sp2AddPool, U.card = 3) T (hsub_all hT)
  have h35 : ∀ k : Fin 5,
      3 ≤ (S0.filter fun U ↦ k ∈ U).card ∧ (S0.filter fun U ↦ k ∈ U).card ≤ 5 := by
    intro k
    have hbase3 : ∀ u : Fin 5, ((exmp2BaseCol 0).filter fun U ↦ u ∈ U).card = 3 := by
      rw [exmp2BaseCol_zero]; decide
    have htop5 : ∀ u : Fin 5,
        ((exmp2BaseCol 0 ∪ sp2AddPool).filter fun U ↦ u ∈ U).card ≤ 5 := by
      rw [exmp2BaseCol_zero, sp2AddPool]; decide
    refine ⟨?_, ?_⟩
    · rw [← hbase3 k]
      exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
    · exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub_all)).trans (htop5 k)
  have hC1 : ∀ T ∈ S0, 1 + ∑ k' ∈ Finset.univ \ T, (S0.filter fun U ↦ k' ∈ U).card ≤ 11 := by
    intro T hT
    have hdiff : (Finset.univ \ T).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
        hcard T hT]
    have hsum : ∑ k' ∈ Finset.univ \ T, (S0.filter fun U ↦ k' ∈ U).card ≤ 10 :=
      (Finset.sum_le_card_nsmul _ _ 5 fun k' _ ↦ (h35 k').2).trans_eq (by rw [hdiff]; rfl)
    omega
  have hd_eq : S0.card * 3 = d := by
    have h0card : (exmp2BaseCol 0).card = 5 := by rw [exmp2BaseCol_zero]; decide
    rw [Finset.card_union_of_disjoint (hdisj.mono_right hA), h0card]; omega
  exact fin20_finset_fig3a_witness (by decide : 5 ≤ 20) S0 hcard hC1
    (fun k ↦ by have hk := h35 k; omega) (fun k ↦ by have hk := h35 k; omega) hd_eq

private lemma sp2_dof_witness (d : ℕ) (hd : d ∈ ({15, 18, 21, 24} : Finset ℕ)) :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < 5
    ∃ 𝒮 : Multiset (Finset (Fin 20)), ValidGroupSet 2 𝒦 𝒮 ∧ CondC1 11 𝒦 𝒮 ∧ CondC2 8 𝒦 𝒮 ∧
      (∀ k ∈ 𝒦, 1 ≤ userStreamCount 𝒮 k ∧ userStreamCount 𝒮 k ≤ 8) ∧ asymDoF 𝒦 𝒮 = d ∧
      ∃ H : Fin 20 → Matrix (Fin 8) (Fin 11) ℂ, IsLinearlyDecodable 11 8 𝒦 𝒮 H := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact sp2Subset_witness ∅ (by decide) (by decide)
  · exact sp2Subset_witness {{0, 1, 4}} (by rw [sp2AddPool]; decide) (by decide)
  · exact sp2Subset_witness {{0, 1, 4}, {0, 2, 3}} (by rw [sp2AddPool]; decide) (by decide)
  · exact sp2Subset_witness sp2AddPool Finset.Subset.rfl (by rw [sp2AddPool]; decide)

/-- `Fig. 3(a)` (`sp2`): For `(K, L, G, t, Ω) = (20, 11, 8, 2, 5)`, every plotted asymmetric DoF
`d ∈ {15, 18, 21, 24}` is linearly decodable with `1 ≤ β_k ≤ 8` across all `5` target users. -/
theorem sim_fig3a_sp2_dof_achievable :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < 5
    𝒦.card = 5 ∧
    ∀ d ∈ ({15, 18, 21, 24} : Finset ℕ),
      ∃ 𝒮 : Multiset (Finset (Fin 20)),
        ValidGroupSet 2 𝒦 𝒮 ∧ CondC1 11 𝒦 𝒮 ∧ CondC2 8 𝒦 𝒮 ∧
        (∀ k ∈ 𝒦, 1 ≤ userStreamCount 𝒮 k ∧ userStreamCount 𝒮 k ≤ 8) ∧ asymDoF 𝒦 𝒮 = d ∧
        ∃ H : Fin 20 → Matrix (Fin 8) (Fin 11) ℂ, IsLinearlyDecodable 11 8 𝒦 𝒮 H :=
  ⟨by decide, sp2_dof_witness⟩

/-! ### Scenario `sp3`: `(K, L, G, t, Ω) = (20, 11, 8, 3, 5)` -/

private lemma finset_univ_erase_eq_iff {α : Type*} [Fintype α] [DecidableEq α] (i j : α) :
    (Finset.univ.erase j : Finset α) = Finset.univ.erase i ↔ j = i := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
  by_contra hne
  have hj : j ∈ (Finset.univ.erase i : Finset α) := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩
  rw [← heq] at hj
  exact Finset.notMem_erase j Finset.univ hj

private def sp3Sched (c : Fin 5 → ℕ) : Multiset (Finset (Fin 5)) :=
  ∑ j : Fin 5, Multiset.replicate (c j) (Finset.univ.erase j)

private lemma sp3Sched_props (c : Fin 5 → ℕ) (hsum : ∑ j : Fin 5, c j ≤ 11)
    (hlo : ∀ k : Fin 5, 1 ≤ ∑ j ∈ Finset.univ.erase k, c j)
    (hhi : ∀ k : Fin 5, ∑ j ∈ Finset.univ.erase k, c j ≤ 8) :
    ValidGroupSet 3 Finset.univ (sp3Sched c) ∧ CondC1 11 Finset.univ (sp3Sched c) ∧
      CondC2 8 Finset.univ (sp3Sched c) ∧
      (∀ k : Fin 5, 1 ≤ userStreamCount (sp3Sched c) k ∧ userStreamCount (sp3Sched c) k ≤ 8) ∧
      asymDoF Finset.univ (sp3Sched c) = (∑ j : Fin 5, c j) * 4 := by
  have hval : ValidGroupSet 3 Finset.univ (sp3Sched c) := by
    rw [validGroupSet_iff]
    rintro T hT
    rcases (mem_sum_multiset_iff Finset.univ _ T).mp hT with ⟨j, _, hTj⟩
    obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hTj
    exact ⟨Finset.subset_univ _, by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]⟩
  have hc_eq : ∀ k : Fin 5, userStreamCount (sp3Sched c) k = ∑ j ∈ Finset.univ.erase k, c j := by
    intro k
    rw [sp3Sched, userStreamCount_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hself : userStreamCount (Multiset.replicate (c k) (Finset.univ.erase k)) k = 0 := by
      simp [userStreamCount_replicate]
    have hrest : ∑ j ∈ Finset.univ.erase k,
          userStreamCount (Multiset.replicate (c j) (Finset.univ.erase j)) k =
        ∑ j ∈ Finset.univ.erase k, c j := Finset.sum_congr rfl fun j hj ↦ by
      simp [userStreamCount_replicate,
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm, Finset.mem_univ k⟩]
    rw [hself, Nat.zero_add, hrest]
  have hm_eq : ∀ i : Fin 5, groupMultiplicity (sp3Sched c) (Finset.univ.erase i) = c i := by
    intro i
    rw [sp3Sched, groupMultiplicity_sum]
    have hcongr : ∑ j : Fin 5, groupMultiplicity (Multiset.replicate (c j) (Finset.univ.erase j))
          (Finset.univ.erase i) = ∑ j : Fin 5, if j = i then c j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [groupMultiplicity_replicate]
      by_cases hji : j = i
      · simp [hji]
      · simp [hji, mt (finset_univ_erase_eq_iff i j).mp hji]
    rw [hcongr, Finset.sum_ite_eq' Finset.univ i c]; simp
  have hC1 : CondC1 11 Finset.univ (sp3Sched c) := by
    rw [condC1_iff]
    rintro T hT
    rcases (mem_sum_multiset_iff Finset.univ _ T).mp hT with ⟨i, _, hTi⟩
    obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hTi
    have hsdiff : Finset.univ \ (Finset.univ.erase i : Finset (Fin 5)) = {i} := by
      ext x; simp [eq_comm]
    rw [hsdiff, Finset.sum_singleton, hc_eq i, hm_eq i,
      Finset.sum_erase_add Finset.univ c (Finset.mem_univ i)]
    exact hsum
  have hpos : ∀ k : Fin 5, 1 ≤ userStreamCount (sp3Sched c) k ∧
      userStreamCount (sp3Sched c) k ≤ 8 := fun k ↦ by rw [hc_eq k]; exact ⟨hlo k, hhi k⟩
  have hC2 : CondC2 8 Finset.univ (sp3Sched c) := by
    rw [condC2_iff]; exact fun k _ ↦ (hpos k).2
  have hdof : asymDoF Finset.univ (sp3Sched c) = (∑ j : Fin 5, c j) * 4 := by
    rw [asymDoF_eq_card_mul Finset.univ hval, sp3Sched, card_sum_multiset]
    simp only [Multiset.card_replicate]
  exact ⟨hval, hC1, hC2, hpos, hdof⟩

private def sp3Count (r : ℕ) (j : Fin 5) : ℕ :=
  if j.1 < r then 2 else 1

private lemma sp3_dof_witness (d : ℕ) (hd : d ∈ ({20, 24, 28, 32, 36, 40} : Finset ℕ)) :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < 5
    ∃ 𝒮 : Multiset (Finset (Fin 20)), ValidGroupSet 3 𝒦 𝒮 ∧ CondC1 11 𝒦 𝒮 ∧ CondC2 8 𝒦 𝒮 ∧
      (∀ k ∈ 𝒦, 1 ≤ userStreamCount 𝒮 k ∧ userStreamCount 𝒮 k ≤ 8) ∧ asymDoF 𝒦 𝒮 = d ∧
      ∃ H : Fin 20 → Matrix (Fin 8) (Fin 11) ℂ, IsLinearlyDecodable 11 8 𝒦 𝒮 H := by
  obtain ⟨r, hr, hdr⟩ : ∃ r ≤ 5, 20 + 4 * r = d := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      [exact ⟨0, by omega, rfl⟩; exact ⟨1, by omega, rfl⟩; exact ⟨2, by omega, rfl⟩;
        exact ⟨3, by omega, rfl⟩; exact ⟨4, by omega, rfl⟩; exact ⟨5, by omega, rfl⟩]
  have hsum_eq : ∑ j : Fin 5, sp3Count r j = 5 + r := by
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hbounds : ∀ j : Fin 5, 1 ≤ sp3Count r j ∧ sp3Count r j ≤ 2 := fun j ↦ by
    rw [sp3Count]; split_ifs <;> omega
  have hcard4 : ∀ k : Fin 5, (Finset.univ.erase k : Finset (Fin 5)).card = 4 := fun k ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  have hlo : ∀ k : Fin 5, 1 ≤ ∑ j ∈ Finset.univ.erase k, sp3Count r j := fun k ↦ by
    have h4 : (Finset.univ.erase k : Finset (Fin 5)).card • 1 ≤
        ∑ j ∈ Finset.univ.erase k, sp3Count r j :=
      Finset.card_nsmul_le_sum _ _ _ fun j _ ↦ (hbounds j).1
    rw [hcard4 k, smul_eq_mul] at h4; omega
  have hhi : ∀ k : Fin 5, ∑ j ∈ Finset.univ.erase k, sp3Count r j ≤ 8 := fun k ↦
    (Finset.sum_le_card_nsmul _ _ 2 fun j _ ↦ (hbounds j).2).trans_eq (by rw [hcard4 k]; rfl)
  obtain ⟨hval, hC1, hC2, hpos, hdof⟩ :=
    sp3Sched_props (sp3Count r) (by rw [hsum_eq]; omega) hlo hhi
  exact fin20_embed_witness (by decide : 5 ≤ 20) (sp3Sched (sp3Count r)) hval hC1 hC2
    (fun n ↦ 1 ≤ n ∧ n ≤ 8) hpos (by rw [hdof, hsum_eq]; omega)

/-- `Fig. 3(a)` (`sp3`): For `(K, L, G, t, Ω) = (20, 11, 8, 3, 5)`, every plotted asymmetric DoF
`d ∈ {20, 24, 28, 32, 36, 40}` is linearly decodable with `1 ≤ β_k ≤ 8` across all `5` target
users. -/
theorem sim_fig3a_sp3_dof_achievable :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < 5
    𝒦.card = 5 ∧
    ∀ d ∈ ({20, 24, 28, 32, 36, 40} : Finset ℕ),
      ∃ 𝒮 : Multiset (Finset (Fin 20)),
        ValidGroupSet 3 𝒦 𝒮 ∧ CondC1 11 𝒦 𝒮 ∧ CondC2 8 𝒦 𝒮 ∧
        (∀ k ∈ 𝒦, 1 ≤ userStreamCount 𝒮 k ∧ userStreamCount 𝒮 k ≤ 8) ∧ asymDoF 𝒦 𝒮 = d ∧
        ∃ H : Fin 20 → Matrix (Fin 8) (Fin 11) ℂ, IsLinearlyDecodable 11 8 𝒦 𝒮 H :=
  ⟨by decide, sp3_dof_witness⟩

end Papers.arxiv_2603_06534
