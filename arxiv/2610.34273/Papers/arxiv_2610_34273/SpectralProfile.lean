module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyi Zhou, "Asymptotic Rank of Weighted
   Graph Tensors via Completely Positive Bounds", arXiv:2610.34273,
   https://arxiv.org/abs/2610.34273. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2610_34273.Separation

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1–4.2 (Part 1): Symmetric Spectral Profile and Binary Splitting

This module formalizes Definition 4.1 (`def:profile`), Lemma 4.2 (`lem:profile-basic`), and
Lemma 4.3 (`lem:binary-splitting`) of Huanyi Zhou, *Asymptotic Rank of Weighted Graph Tensors via
Completely Positive Bounds* (`arXiv:2610.34273`).
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib Matrix

local instance instFactTwoOfThree {n : ℕ} [Fact (3 ≤ n)] : Fact (2 ≤ n) :=
  ⟨by have : 3 ≤ n := Fact.out; omega⟩

/-! ### Section 4.1: Symmetric Spectral Profile (`def:profile`, `lem:profile-basic`) -/

/-- **Definition 4.1 (`def:profile`)**: average spectral edge weight
`t_φ = (1 / binom(n, 2)) ∑_{1 ≤ i < j ≤ n} P_{i,j}^{(φ)}`. -/
@[expose] noncomputable def avgSpectralEdgeWeight {n : ℕ} {F : Type*} [Field F]
    (φ : TensorSpectrum n F) : ℝ :=
  (∑ p ∈ upperPairs n, spectralEdgeWeight φ p.1 p.2) / (Nat.choose n 2 : ℝ)

theorem avgSpectralEdgeWeight_eq {n : ℕ} {F : Type*} [Field F] (φ : TensorSpectrum n F) :
    avgSpectralEdgeWeight φ =
      (∑ p ∈ upperPairs n, spectralEdgeWeight φ p.1 p.2) / (Nat.choose n 2 : ℝ) := rfl

theorem avgSpectralEdgeWeight_pos {n : ℕ} {F : Type*} [Field F]
    (φ : TensorSpectrum n F) [Fact (3 ≤ n)] : 0 < avgSpectralEdgeWeight φ := by
  have hn3 : 3 ≤ n := Fact.out
  have hm_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  dsimp [avgSpectralEdgeWeight]
  refine div_pos ?_ hm_pos
  have hstar := (lem_edge_weights φ).2.2.2 ⟨0, by omega⟩
  -- Embed Finset.univ.erase 0 into upperPairs n via j ↦ (0, j)!
  let emb0 : Fin n ↪ Fin n × Fin n := ⟨fun j ↦ (⟨0, by omega⟩, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hsub : (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).map emb0 ⊆ upperPairs n := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hp
    have hj_ne : j ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hj
    exact mem_upperPairs.mpr (Nat.pos_of_ne_zero fun h0 ↦ hj_ne (Fin.ext h0))
  have hle_sum : ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, spectralEdgeWeight φ ⟨0, by omega⟩ j ≤
      ∑ p ∈ upperPairs n, spectralEdgeWeight φ p.1 p.2 := by
    calc ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, spectralEdgeWeight φ ⟨0, by omega⟩ j
        = ∑ p ∈ (Finset.univ.erase ⟨0, by omega⟩).map emb0, spectralEdgeWeight φ p.1 p.2 := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ p ∈ upperPairs n, spectralEdgeWeight φ p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
            ((lem_edge_weights φ).1 (mem_upperPairs.mp hp).ne).1
  linarith

/-- **Definition 4.1 (`def:profile`)**: leg-permuted spectral point `φ_π(T) = φ(π T)`. -/
@[expose] noncomputable def permuteSpectralPoint {n : ℕ} [Fact (2 ≤ n)] {F : Type*} [Field F]
    (φ : TensorSpectrum n F) (π : Equiv.Perm (Fin n)) : TensorSpectrum n F where
  toFun T := φ (permuteLegs π T)
  nonneg' _ := φ.apply_nonneg _
  map_zero' := by simp
  map_one' := by
    have hn2 : 2 ≤ n := Fact.out
    have : NeZero n := ⟨by omega⟩
    simp
  map_add' S T := by
    have hn2 : 2 ≤ n := Fact.out
    have : NeZero n := ⟨by omega⟩
    exact (congrArg φ (PaperLib.TensorSemiring.permuteLegs_add π S T)).trans (φ.map_add _ _)
  map_mul' S T :=
    (congrArg φ (PaperLib.TensorSemiring.permuteLegs_mul π S T)).trans (φ.map_mul _ _)
  monotone' _ _ h := φ.apply_mono (PaperLib.TensorSemiring.permuteLegs_mono π h)

@[simp]
theorem permuteSpectralPoint_apply {n : ℕ} [Fact (2 ≤ n)] {F : Type*} [Field F]
    (φ : TensorSpectrum n F) (π : Equiv.Perm (Fin n)) (T : TensorSemiring n F) :
    permuteSpectralPoint φ π T = φ (permuteLegs π T) := rfl

private theorem permuteLegs_array_entry {k : ℕ} {R : Type*} (π : Equiv.Perm (Fin k))
    (T : TensorArray k R) (j : ∀ d, Fin ((T.permuteLegs π).dims d)) :
    (T.permuteLegs π).entry j =
      T.entry fun d ↦ Fin.cast (by simp) (j (π d)) := rfl

theorem permuteLegs_edgeTensor (F : Type*) [Field F] {n : ℕ}
    (π : Equiv.Perm (Fin n)) (u v : Fin n) (q : ℕ) :
    permuteLegs π (edgeTensor F n u v q) = edgeTensor F n (π u) (π v) q := by
  by_cases hq : 0 < q
  · rw [edgeTensor_pos F n u v hq, edgeTensor_pos F n (π u) (π v) hq]
    refine (PaperLib.TensorSemiring.permuteLegs_ofArray π _).trans ?_
    refine PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv ?_
    have hmem : ∀ d : Fin n, (π.symm d ∈ ({u, v} : Finset (Fin n))) ↔
        (d ∈ ({π u, π v} : Finset (Fin n))) := fun d ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (h | h) <;> [left; right] <;> simp [← h],
        by rintro (h | h) <;> [left; right] <;> simp [h]⟩
    let σ_d : ∀ d : Fin n,
        Fin ((subsetGhzArray (F := F) n {π u, π v} q hq).dims d) ≃
          Fin (((subsetGhzArray (F := F) n {u, v} q hq).permuteLegs π).dims d) :=
      fun d ↦ finCongr (by simp [hmem d])
    have hσ_val : ∀ (d : Fin n) x, (σ_d d x).1 = x.1 := fun _ _ ↦ rfl
    refine ⟨σ_d, fun idx ↦ ?_⟩
    rw [permuteLegs_array_entry,
      subsetGhzArray_entry_eq_ite (Finset.mem_insert_self u {v}) hq,
      subsetGhzArray_entry_eq_ite (Finset.mem_insert_self (π u) {π v}) hq]
    simp_rw [Fin.val_cast, hσ_val]
    have hcond : (∀ d ∈ ({π u, π v} : Finset (Fin n)), (idx d).1 = (idx (π u)).1) ↔
        (∀ d ∈ ({u, v} : Finset (Fin n)), (idx (π d)).1 = (idx (π u)).1) := by
      simp
    exact if_congr hcond rfl rfl
  · have hq0 : q = 0 := by omega
    subst hq0
    exact PaperLib.TensorSemiring.permuteLegs_zero π

theorem spectralEdgeWeight_permuteSpectralPoint {n : ℕ} [Fact (2 ≤ n)] {F : Type*} [Field F]
    (φ : TensorSpectrum n F) (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    spectralEdgeWeight (permuteSpectralPoint φ π) u v = spectralEdgeWeight φ (π u) (π v) := by
  rw [spectralEdgeWeight_apply, spectralEdgeWeight_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have hpuv : π u ≠ π v := π.injective.ne huv
    rw [ifNeg huv, ifNeg hpuv, permuteSpectralPoint_apply, permuteLegs_edgeTensor]

/-- Permutation-average identity (`eq:edge-average`): for any distinct `u ≠ v`,
`∑_{π ∈ S_n} P_{u, v}^{(φ_π)} = n! * t_φ`. -/
theorem sum_perm_spectralEdgeWeight {n : ℕ} {F : Type*} [Field F]
    (φ : TensorSpectrum n F) [Fact (3 ≤ n)] {u v : Fin n} (huv : u ≠ v) :
    ∑ π : Equiv.Perm (Fin n), spectralEdgeWeight (permuteSpectralPoint φ π) u v =
      (Nat.factorial n : ℝ) * avgSpectralEdgeWeight φ := by
  have hn3 : 3 ≤ n := Fact.out
  simp_rw [spectralEdgeWeight_permuteSpectralPoint]
  set S : Fin n → Fin n → ℝ :=
    fun a b ↦ ∑ π : Equiv.Perm (Fin n), spectralEdgeWeight φ (π a) (π b)
  -- Step 1: S a b is constant across all ordered distinct pairs (a, b) with a ≠ b!
  have hS_const : ∀ {a b : Fin n}, a ≠ b → S a b = S u v := by
    intro a b hab
    -- Construct τ : Perm (Fin n) with τ a = u and τ b = v!
    have hex_τ : ∃ τ : Equiv.Perm (Fin n), τ a = u ∧ τ b = v := by
      let τ₁ := Equiv.swap a u
      have hb₁_ne : τ₁ b ≠ u := by
        intro h; exact hab (τ₁.injective ((Equiv.swap_apply_left a u).trans h.symm))
      let τ₂ := Equiv.swap (τ₁ b) v
      refine ⟨τ₂ * τ₁, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, τ₁, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne hb₁_ne.symm huv
      · simp only [Equiv.Perm.mul_apply, τ₂, Equiv.swap_apply_left]
    obtain ⟨τ, hτa, hτb⟩ := hex_τ
    dsimp [S]
    exact (Fintype.sum_equiv (Equiv.mulRight τ)
      (fun π ↦ spectralEdgeWeight φ (π u) (π v))
      (fun π ↦ spectralEdgeWeight φ (π a) (π b))
      fun π ↦ by simp [Equiv.Perm.mul_apply, hτa, hτb]).symm
  -- Step 2: Double-count over distPairs = {p : Fin n × Fin n | p.1 ≠ p.2}!
  let distPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hcard_dist : distPairs.card = 2 * Nat.choose n 2 := by
    -- Partition distPairs into upperPairs n and its swap image!
    let swapEmb : Fin n × Fin n ↪ Fin n × Fin n :=
      ⟨Prod.swap, Prod.swap_injective⟩
    have hunion : distPairs = upperPairs n ∪ (upperPairs n).map swapEmb := by
      ext ⟨a, b⟩
      simp only [distPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        mem_upperPairs, Finset.mem_map, swapEmb, Function.Embedding.coeFn_mk, Prod.exists,
        Prod.swap_prod_mk, Prod.mk.injEq]
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · simp [hlt.ne, hlt]
      · simp
      · refine ⟨fun _ ↦ .inr ⟨b, a, hgt, rfl, rfl⟩, fun _ ↦ hgt.ne'⟩
    have hdisj : Disjoint (upperPairs n) ((upperPairs n).map swapEmb) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      obtain ⟨⟨c, d⟩, hcd, hswap⟩ := Finset.mem_map.mp h2
      dsimp [swapEmb] at hswap
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hswap
      exact lt_asymm (mem_upperPairs.mp h1) (mem_upperPairs.mp hcd)
    have hup_card : (upperPairs n).card = Nat.choose n 2 := by
      -- Standard bijection between upperPairs n and powersetCard 2 Finset.univ!
      have hord_pair : ∀ {a b : Fin n} (hlt : a < b) (hs2 : ({a, b} : Finset (Fin n)).card = 2),
          ((({a, b} : Finset (Fin n)).orderIsoOfFin hs2 0).1 = a) ∧
          ((({a, b} : Finset (Fin n)).orderIsoOfFin hs2 1).1 = b) := by
        intro a b hlt hs2
        set e := ({a, b} : Finset (Fin n)).orderIsoOfFin hs2
        have he0 : (e 0).1 ∈ ({a, b} : Finset (Fin n)) := (e 0).2
        have he1 : (e 1).1 ∈ ({a, b} : Finset (Fin n)) := (e 1).2
        have h01 : (e 0).1 < (e 1).1 := e.strictMono (by decide)
        rcases Finset.mem_insert.mp he0 with h0 | h0 <;>
          rcases Finset.mem_insert.mp he1 with h1 | h1
        · rw [h0, h1] at h01; exact absurd h01 (lt_irrefl _)
        · exact ⟨h0, Finset.mem_singleton.mp h1⟩
        · rw [Finset.mem_singleton.mp h0, h1] at h01; exact absurd h01 (lt_asymm hlt)
        · rw [Finset.mem_singleton.mp h0, Finset.mem_singleton.mp h1] at h01
          exact absurd h01 (lt_irrefl _)
      let pairToSet : {p : Fin n × Fin n // p ∈ upperPairs n} ≃
          {s : Finset (Fin n) // s ∈ Finset.powersetCard 2 Finset.univ} :=
        { toFun := fun p ↦ ⟨{p.1.1, p.1.2}, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, Finset.card_pair (mem_upperPairs.mp p.2).ne⟩⟩
          invFun := fun s ↦
            have hs2 : s.1.card = 2 := (Finset.mem_powersetCard.mp s.2).2
            let e := s.1.orderIsoOfFin hs2
            ⟨((e 0).1, (e 1).1), mem_upperPairs.mpr (e.strictMono (by decide : (0 : Fin 2) < 1))⟩
          left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
            have hs2 : ({a, b} : Finset (Fin n)).card = 2 :=
              Finset.card_pair (mem_upperPairs.mp hab).ne
            exact Subtype.ext (Prod.ext (hord_pair (mem_upperPairs.mp hab) hs2).1
              (hord_pair (mem_upperPairs.mp hab) hs2).2)
          right_inv := fun ⟨s, hs⟩ ↦ by
            have hs2 : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
            let e := s.orderIsoOfFin hs2
            apply Subtype.ext; dsimp
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact (e 0).2
              · rw [Finset.mem_singleton.mp hx']; exact (e 1).2
            · refine le_trans (le_of_eq hs2) (le_of_eq ?_)
              exact (Finset.card_pair (Subtype.val_injective.ne
                ((s.orderIsoOfFin hs2).strictMono (by decide : (0 : Fin 2) < 1)).ne)).symm }
      have hcard := Fintype.card_congr pairToSet
      rwa [Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin] at hcard
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, hup_card, two_mul]
  have hsum_dist_eq : ∑ p ∈ distPairs, S p.1 p.2 =
      ((2 * Nat.choose n 2 : ℕ) : ℝ) * S u v := by
    have : ∑ p ∈ distPairs, S p.1 p.2 = ∑ _p ∈ distPairs, S u v :=
      Finset.sum_congr rfl fun p hp ↦ hS_const (Finset.mem_filter.mp hp).2
    rw [this, Finset.sum_const, hcard_dist, nsmul_eq_mul]
  have hsum_dist_swap : ∑ p ∈ distPairs, S p.1 p.2 =
      (Nat.factorial n : ℝ) * (2 * ∑ p ∈ upperPairs n, spectralEdgeWeight φ p.1 p.2) := by
    dsimp [S]
    rw [Finset.sum_comm]
    have hper_π : ∀ π : Equiv.Perm (Fin n),
        ∑ p ∈ distPairs, spectralEdgeWeight φ (π p.1) (π p.2) =
          2 * ∑ p ∈ upperPairs n, spectralEdgeWeight φ p.1 p.2 := by
      intro π
      let permPair : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodCongr π π
      have hmap_dist : distPairs.map permPair.toEmbedding = distPairs := by
        ext ⟨a, b⟩
        simp only [distPairs, Finset.mem_map, Equiv.toEmbedding_apply, permPair,
          Equiv.prodCongr_apply, Prod.map_apply, Finset.mem_filter, Finset.mem_univ, true_and,
          Prod.exists, Prod.mk.injEq]
        exact ⟨by rintro ⟨x, y, hxy, rfl, rfl⟩; exact π.injective.ne hxy,
          fun hab ↦ ⟨π.symm a, π.symm b, π.symm.injective.ne hab, by simp, by simp⟩⟩
      have h1 : ∑ p ∈ distPairs, spectralEdgeWeight φ (π p.1) (π p.2) =
          ∑ q ∈ distPairs, spectralEdgeWeight φ q.1 q.2 := by
        conv_rhs => rw [← hmap_dist, Finset.sum_map]
        rfl
      rw [h1]
      -- Split distPairs into upperPairs n and swap(upperPairs n), using symmetry of
      -- spectralEdgeWeight!
      let swapEmb : Fin n × Fin n ↪ Fin n × Fin n := ⟨Prod.swap, Prod.swap_injective⟩
      have hunion : distPairs = upperPairs n ∪ (upperPairs n).map swapEmb := by
        ext ⟨a, b⟩
        simp only [distPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          mem_upperPairs, Finset.mem_map, swapEmb, Function.Embedding.coeFn_mk, Prod.exists,
          Prod.swap_prod_mk, Prod.mk.injEq]
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · simp [hlt.ne, hlt]
        · simp
        · refine ⟨fun _ ↦ .inr ⟨b, a, hgt, rfl, rfl⟩, fun _ ↦ hgt.ne'⟩
      have hdisj : Disjoint (upperPairs n) ((upperPairs n).map swapEmb) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1' h2'
        obtain ⟨⟨c, d⟩, hcd, hswap⟩ := Finset.mem_map.mp h2'
        dsimp [swapEmb] at hswap
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hswap
        exact lt_asymm (mem_upperPairs.mp h1') (mem_upperPairs.mp hcd)
      rw [hunion, Finset.sum_union hdisj, Finset.sum_map]
      have hsym_sum : ∑ p ∈ upperPairs n, spectralEdgeWeight φ (swapEmb p).1 (swapEmb p).2 =
          ∑ p ∈ upperPairs n, spectralEdgeWeight φ p.1 p.2 :=
        Finset.sum_congr rfl fun p _ ↦
          Matrix.IsSymm.ext_iff.mp (spectralEdgeWeight_symm φ) p.1 p.2
      rw [hsym_sum, two_mul]
    simp_rw [hper_π, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  have heq := hsum_dist_eq.symm.trans hsum_dist_swap
  dsimp [avgSpectralEdgeWeight]
  push_cast at heq
  field_simp [hm_pos.ne']
  linarith

/-- **Definition 4.1 (`def:profile`)**: the *symmetric spectral profile*
`P_φ(a_1, ..., a_{n-1}) = (∏_{π ∈ S_n} φ_π(𝒞_n(a_1, ..., a_{n-1}))) ^ (1 / (n! t_φ))`. -/
@[expose] noncomputable def symmetricSpectralProfile {n : ℕ} {F : Type*} [Field F]
    (φ : TensorSpectrum n F) [Fact (3 ≤ n)] (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) : ℝ :=
  (∏ π : Equiv.Perm (Fin n), permuteSpectralPoint φ π (polyMulTensor F a ha)) ^
    (1 / ((Nat.factorial n : ℝ) * avgSpectralEdgeWeight φ))

theorem symmetricSpectralProfile_eq {n : ℕ} {F : Type*} [Field F]
    (φ : TensorSpectrum n F) [Fact (3 ≤ n)] (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) :
    symmetricSpectralProfile φ a ha =
      (∏ π : Equiv.Perm (Fin n), permuteSpectralPoint φ π (polyMulTensor F a ha)) ^
        (1 / ((Nat.factorial n : ℝ) * avgSpectralEdgeWeight φ)) := rfl

/-- **Lemma 4.2 (`lem:profile-basic`)**: positivity, symmetry, single-edge normalization, and
interpolation upper bound of the symmetric spectral profile `P_φ`. -/
theorem lem_profile_basic {n : ℕ} {F : Type*} [Field F]
    (φ : TensorSpectrum n F) [Fact (3 ≤ n)] :
    (∀ (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j), 0 < symmetricSpectralProfile φ a ha) ∧
    (∀ (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) (σ : Equiv.Perm (Fin (n - 1))),
      symmetricSpectralProfile φ (a ∘ σ) (fun j ↦ ha (σ j)) =
        symmetricSpectralProfile φ a ha) ∧
    (∀ {b : ℕ} (hb : 0 < b),
      symmetricSpectralProfile φ (fun j : Fin (n - 1) ↦ if j.1 = n - 2 then b else 1)
        (fun j ↦ by split_ifs <;> omega) = (b : ℝ)) ∧
    (∀ (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j),
      symmetricSpectralProfile φ a ha ≤
        (polyMulOutDim a : ℝ) ^ (1 / avgSpectralEdgeWeight φ)) := by
  have hn3 : 3 ≤ n := Fact.out
  have : NeZero n := ⟨by omega⟩
  have ht_pos : 0 < avgSpectralEdgeWeight φ := avgSpectralEdgeWeight_pos φ
  have hnf_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac_ge1 : ∀ (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) (π : Equiv.Perm (Fin n)),
      1 ≤ permuteSpectralPoint φ π (polyMulTensor F a ha) := fun a ha π ↦ by
    simpa using (permuteSpectralPoint φ π).apply_mono
      (PaperLib.TensorSemiring.one_le_of_ne_zero (polyMulTensor_ne_zero F a ha))
  refine ⟨fun a ha ↦ ?_, fun a ha σ ↦ ?_, fun {b} hb ↦ ?_, fun a ha ↦ ?_⟩
  · dsimp [symmetricSpectralProfile]
    exact Real.rpow_pos_of_pos
      (Finset.prod_pos fun π _ ↦ lt_of_lt_of_le zero_lt_one (hfac_ge1 a ha π)) _
  · -- Symmetry: extend σ.symm to τ : Perm (Fin n) fixing ⟨n - 1, _⟩!
    let τ : Equiv.Perm (Fin n) :=
      { toFun := fun d ↦ if hd : d.1 < n - 1 then ⟨(σ.symm ⟨d.1, hd⟩).1, by omega⟩ else d
        invFun := fun d ↦ if hd : d.1 < n - 1 then ⟨(σ ⟨d.1, hd⟩).1, by omega⟩ else d
        left_inv := fun d ↦ by
          by_cases hd : d.1 < n - 1
          · have hlt2 : (σ.symm ⟨d.1, hd⟩).1 < n - 1 := (σ.symm ⟨d.1, hd⟩).2
            simp [hd, hlt2]
          · simp [hd]
        right_inv := fun d ↦ by
          by_cases hd : d.1 < n - 1
          · have hlt2 : (σ ⟨d.1, hd⟩).1 < n - 1 := (σ ⟨d.1, hd⟩).2
            simp [hd, hlt2]
          · simp [hd] }
    have hperm_poly : permuteLegs τ (polyMulTensor F a ha) =
        polyMulTensor F (a ∘ σ) (fun j ↦ ha (σ j)) := by
      rw [polyMulTensor_eq_ofArray, polyMulTensor_eq_ofArray]
      refine (PaperLib.TensorSemiring.permuteLegs_ofArray τ _).trans ?_
      refine PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv ?_
      have hout_eq : polyMulOutDim (a ∘ σ) = polyMulOutDim a :=
        congrArg (1 + ·) (Fintype.sum_equiv σ (fun j ↦ a (σ j) - 1) (fun j ↦ a j - 1) fun _ ↦ rfl)
      let σ_d : ∀ d : Fin n,
          Fin ((polyMulArray F (a ∘ σ) (fun j ↦ ha (σ j))).dims d) ≃
            Fin (((polyMulArray F a ha).permuteLegs τ).dims d) :=
        fun d ↦ finCongr (by
          rw [PaperLib.TensorArray.permuteLegs_dims, polyMulArray_dims, polyMulArray_dims]
          dsimp [τ]
          by_cases hd : d.1 < n - 1
          · have hlt2 : (σ ⟨d.1, hd⟩).1 < n - 1 := (σ ⟨d.1, hd⟩).2
            simp [hd, hlt2]
          · simp [hd, hout_eq])
      have hσ_val : ∀ (d : Fin n) x, (σ_d d x).1 = x.1 := fun _ _ ↦ rfl
      refine ⟨σ_d, fun idx ↦ ?_⟩
      rw [permuteLegs_array_entry, polyMulArray_entry, polyMulArray_entry]
      simp_rw [Fin.val_cast, hσ_val]
      have hout_idx : (idx (τ ⟨n - 1, by omega⟩)).1 = (idx ⟨n - 1, by omega⟩).1 :=
        congrArg (fun d ↦ (idx d).1) (by dsimp [τ]; exact difNeg (lt_irrefl _))
      have hin_idx : (∑ j : Fin (n - 1), (idx (τ ⟨j.1, by omega⟩)).1) =
          ∑ j : Fin (n - 1), (idx ⟨j.1, by omega⟩).1 := by
        have h1 : ∀ j : Fin (n - 1),
            (idx (τ ⟨j.1, by omega⟩)).1 = (idx ⟨(σ.symm j).1, by omega⟩).1 :=
          fun j ↦ congrArg (fun d ↦ (idx d).1) (by dsimp [τ]; exact difPos j.2)
        simp_rw [h1]
        exact Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl
      rw [hout_idx, hin_idx]
    dsimp only [symmetricSpectralProfile]
    congr 1
    rw [← hperm_poly]
    exact Fintype.prod_equiv (Equiv.mulRight τ)
      (fun π ↦ permuteSpectralPoint φ π (permuteLegs τ (polyMulTensor F a ha)))
      (fun π ↦ permuteSpectralPoint φ π (polyMulTensor F a ha))
      fun π ↦ by
        simp only [permuteSpectralPoint_apply]
        exact congrArg φ (PaperLib.TensorSemiring.permuteLegs_comp π τ (polyMulTensor F a ha))
  · -- Normalization P_φ(1, ..., 1, b) = b!
    set a_b : Fin (n - 1) → ℕ := fun j ↦ if j.1 = n - 2 then b else 1
    have ha_b : ∀ j, 0 < a_b j := fun j ↦ by dsimp [a_b]; split_ifs <;> omega
    let u₀ : Fin n := ⟨n - 2, by omega⟩
    let v₀ : Fin n := ⟨n - 1, by omega⟩
    have huv₀ : u₀ ≠ v₀ := by intro h; have := congrArg Fin.val h; dsimp [u₀, v₀] at this; omega
    have hout_b : polyMulOutDim a_b = b := by
      rw [polyMulOutDim_eq]
      dsimp [a_b]
      rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]
      · simp; omega
      · intro j _ hj
        have hne : j.1 ≠ n - 2 := Fin.val_ne_of_ne hj
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpoly_edge : polyMulTensor F a_b ha_b = edgeTensor F n u₀ v₀ b := by
      rw [polyMulTensor_eq_ofArray, edgeTensor_pos F n u₀ v₀ hb]
      refine PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv ?_
      let σ_d : ∀ d : Fin n,
          Fin ((subsetGhzArray (F := F) n {u₀, v₀} b hb).dims d) ≃
            Fin ((polyMulArray F a_b ha_b).dims d) :=
        fun d ↦ finCongr (by
          rw [polyMulArray_dims, subsetGhzArray_dims]
          dsimp only [a_b]
          by_cases hd : d.1 < n - 1
          · rw [difPos hd]
            by_cases hd2 : d.1 = n - 2
            · have hmem : d ∈ ({u₀, v₀} : Finset (Fin n)) :=
                Finset.mem_insert.mpr (.inl (Fin.ext hd2))
              rw [ifPos hmem, ifPos hd2]
            · have hne1 : d.1 ≠ n - 1 := by omega
              have hnot : d ∉ ({u₀, v₀} : Finset (Fin n)) := by
                simp [u₀, v₀, Fin.ext_iff, hd2, hne1]
              rw [ifNeg hnot, ifNeg hd2]
          · rw [difNeg hd, hout_b]
            have h1 : ¬ d.1 < n - 1 := hd
            have h2 : d.1 < n := d.2
            have hd_eq : d = v₀ := Fin.ext (by dsimp [v₀]; omega)
            have hmem1 : d ∈ ({u₀, v₀} : Finset (Fin n)) :=
              Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr hd_eq))
            rw [ifPos hmem1])
      have hσ_val : ∀ (d : Fin n) x, (σ_d d x).1 = x.1 := fun _ _ ↦ rfl
      refine ⟨σ_d, fun idx ↦ ?_⟩
      rw [subsetGhzArray_entry_eq_ite (Finset.mem_insert_self u₀ {v₀}) hb, polyMulArray_entry]
      simp_rw [hσ_val]
      have hsum_single : (∑ j : Fin (n - 1), (idx ⟨j.1, by omega⟩).1) = (idx u₀).1 := by
        rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]
        · intro j _ hj
          have hne : j.1 ≠ n - 2 := Fin.val_ne_of_ne hj
          have hne1 : j.1 ≠ n - 1 := by omega
          have hdim1 : (subsetGhzArray (F := F) n {u₀, v₀} b hb).dims ⟨j.1, by omega⟩ = 1 := by
            simp [u₀, v₀, Fin.ext_iff, hne, hne1]
          have hlt1 : (idx ⟨j.1, by omega⟩).1 < 1 := (idx ⟨j.1, by omega⟩).2.trans_eq hdim1
          omega
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_single]
      have hiff : (∀ d ∈ ({u₀, v₀} : Finset (Fin n)), (idx d).1 = (idx u₀).1) ↔
          ((idx v₀).1 = (idx u₀).1) := by
        simp
      exact if_congr hiff rfl rfl
    change symmetricSpectralProfile φ a_b ha_b = (b : ℝ)
    dsimp only [symmetricSpectralProfile]
    rw [hpoly_edge]
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hprod_eq : (∏ π : Equiv.Perm (Fin n),
        permuteSpectralPoint φ π (edgeTensor F n u₀ v₀ b)) =
        (b : ℝ) ^ ((Nat.factorial n : ℝ) * avgSpectralEdgeWeight φ) := by
      have h1 : ∀ π : Equiv.Perm (Fin n),
          permuteSpectralPoint φ π (edgeTensor F n u₀ v₀ b) =
            (b : ℝ) ^ (spectralEdgeWeight (permuteSpectralPoint φ π) u₀ v₀) :=
        fun π ↦ ((lem_edge_weights (permuteSpectralPoint φ π)).1 huv₀).2.2 hb
      simp_rw [h1, ← Real.rpow_sum_of_pos hb_pos, sum_perm_spectralEdgeWeight φ huv₀]
    rw [hprod_eq, ← Real.rpow_mul hb_pos.le,
      mul_one_div_cancel (mul_pos hnf_pos ht_pos).ne', Real.rpow_one]
  · -- Upper bound P_φ(a) ≤ D^(1 / t_φ)!
    set D := polyMulOutDim a
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast polyMulOutDim_pos a
    have hle_D : ∀ π : Equiv.Perm (Fin n),
        permuteSpectralPoint φ π (polyMulTensor F a ha) ≤ (D : ℝ) := by
      intro π
      obtain ⟨_, hmax⟩ :=
        PaperLib.TensorSemiring.isGreatest_spectralPoint_eval (polyMulTensor F a ha)
      exact (hmax ⟨permuteSpectralPoint φ π, rfl⟩).trans_eq (lem_polynomial_rank F a ha).1
    have hprod_le : (∏ π : Equiv.Perm (Fin n),
        permuteSpectralPoint φ π (polyMulTensor F a ha)) ≤ (D : ℝ) ^ (Nat.factorial n) := by
      have hs_le : ∀ s : Finset (Equiv.Perm (Fin n)),
          (∏ π ∈ s, permuteSpectralPoint φ π (polyMulTensor F a ha)) ≤ (D : ℝ) ^ s.card := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert π s hπ ih =>
          rw [Finset.prod_insert hπ, Finset.card_insert_of_notMem hπ, pow_succ']
          exact mul_le_mul (hle_D π) ih
            (Finset.prod_nonneg fun q _ ↦ (permuteSpectralPoint φ q).apply_nonneg _) hD_pos.le
      simpa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using hs_le Finset.univ
    dsimp [symmetricSpectralProfile]
    calc (∏ π : Equiv.Perm (Fin n), permuteSpectralPoint φ π (polyMulTensor F a ha)) ^
          (1 / ((Nat.factorial n : ℝ) * avgSpectralEdgeWeight φ))
        ≤ ((D : ℝ) ^ (Nat.factorial n)) ^
            (1 / ((Nat.factorial n : ℝ) * avgSpectralEdgeWeight φ)) :=
          Real.rpow_le_rpow
            (Finset.prod_nonneg fun π _ ↦ (permuteSpectralPoint φ π).apply_nonneg _)
            hprod_le (by positivity)
      _ = (D : ℝ) ^ (1 / avgSpectralEdgeWeight φ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
          congr 1
          field_simp [hnf_pos.ne', ht_pos.ne']

/-! ### Section 4.2: Binary Splitting (`lem:binary-splitting`) -/

/-- The quotient-plus-kernel basis matrix `B_d` on `U_d ≃ Fin ((d + 1) * 2) → F` (`d ≥ 1`,
`lem:binary-splitting`): columns `0, ..., d + 1` are `q_{d, i}` and columns `d + 2, ..., 2d + 1`
are `k_{d, j} = e_{(j, 1)} - e_{(j + 1, 0)}`. -/
@[expose] def binarySplitMatrix (R : Type*) [CommRing R] (d : ℕ) :
    Matrix (Fin ((d + 1) * 2)) (Fin ((d + 2) + d)) R :=
  Matrix.of fun row col ↦
    let p := finProdFinEquiv.symm row
    match finSumFinEquiv.symm col with
    | .inl r =>
      if r.1 ≤ d then
        if p.2.1 = 0 ∧ p.1.1 = r.1 then 1 else 0
      else
        if p.2.1 = 1 ∧ p.1.1 = d then 1 else 0
    | .inr j =>
      if p.2.1 = 1 ∧ p.1.1 = j.1 then 1
      else if p.2.1 = 0 ∧ p.1.1 = j.1 + 1 then -1
      else 0

/-- Explicit inverse `C_d = B_d⁻¹` of `binarySplitMatrix R d` (`lem:binary-splitting`):
`e_{(i, 0)} = q_{d, i}`, `e_{(d, 1)} = q_{d, d+1}`, and `e_{(j, 1)} = q_{d, j+1} + k_{d, j}` for
`0 ≤ j < d`. -/
@[expose] def binarySplitInvMatrix (R : Type*) [CommRing R] (d : ℕ) :
    Matrix (Fin ((d + 2) + d)) (Fin ((d + 1) * 2)) R :=
  Matrix.of fun row col ↦
    let p := finProdFinEquiv.symm col
    match finSumFinEquiv.symm row with
    | .inl r =>
      if p.2.1 = 0 then
        if r.1 = p.1.1 then 1 else 0
      else
        if r.1 = p.1.1 + 1 then 1 else 0
    | .inr j =>
      if p.2.1 = 1 ∧ j.1 = p.1.1 then 1 else 0

/-- Linear map `ρ_d : U_d →ₗ[R] V_{d+1}` (`(F_s, F_w) ↦ u F_s + v F_w`, `lem:binary-splitting`). -/
@[expose] def binarySplitRho (R : Type*) [CommRing R] (d : ℕ) :
    (Fin ((d + 1) * 2) → R) →ₗ[R] (Fin (d + 2) → R) where
  toFun u r :=
    (if hr0 : r.1 ≤ d then u (finProdFinEquiv (⟨r.1, by omega⟩, ⟨0, by decide⟩)) else 0) +
    (if hr1 : 1 ≤ r.1 then u (finProdFinEquiv (⟨r.1 - 1, by omega⟩, ⟨1, by decide⟩)) else 0)
  map_add' u₁ u₂ := by
    ext r; dsimp; split_ifs <;> ring
  map_smul' c u := by
    ext r; dsimp; split_ifs <;> ring

theorem binarySplitMatrix_inl (R : Type*) [CommRing R] (d : ℕ)
    (row : Fin ((d + 1) * 2)) (r : Fin (d + 2)) :
    binarySplitMatrix R d row (finSumFinEquiv (.inl r)) =
      let p := finProdFinEquiv.symm row
      if r.1 ≤ d then (if p.2.1 = 0 ∧ p.1.1 = r.1 then 1 else 0)
      else (if p.2.1 = 1 ∧ p.1.1 = d then 1 else 0) := by
  rw [binarySplitMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

theorem binarySplitMatrix_inr (R : Type*) [CommRing R] (d : ℕ)
    (row : Fin ((d + 1) * 2)) (j : Fin d) :
    binarySplitMatrix R d row (finSumFinEquiv (.inr j)) =
      let p := finProdFinEquiv.symm row
      if p.2.1 = 1 ∧ p.1.1 = j.1 then 1
      else if p.2.1 = 0 ∧ p.1.1 = j.1 + 1 then -1
      else 0 := by
  rw [binarySplitMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

theorem binarySplitInvMatrix_inl (R : Type*) [CommRing R] (d : ℕ)
    (r : Fin (d + 2)) (col : Fin ((d + 1) * 2)) :
    binarySplitInvMatrix R d (finSumFinEquiv (.inl r)) col =
      let p := finProdFinEquiv.symm col
      if p.2.1 = 0 then (if r.1 = p.1.1 then 1 else 0)
      else (if r.1 = p.1.1 + 1 then 1 else 0) := by
  rw [binarySplitInvMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

theorem binarySplitInvMatrix_inr (R : Type*) [CommRing R] (d : ℕ)
    (j : Fin d) (col : Fin ((d + 1) * 2)) :
    binarySplitInvMatrix R d (finSumFinEquiv (.inr j)) col =
      let p := finProdFinEquiv.symm col
      if p.2.1 = 1 ∧ j.1 = p.1.1 then 1 else 0 := by
  rw [binarySplitInvMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

/-- **Lemma 4.3 (`lem:binary-splitting`)**: invertibility of the `(q, k)` basis matrix `B_d`,
action of `ρ_d` sending `q_{d, r}` to the `r`-th standard basis vector of `V_{d+1}` and killing
`k_{d, j}`, and exact kernel characterization. -/
theorem lem_binary_splitting (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d) :
    binarySplitMatrix R d * binarySplitInvMatrix R d = 1 ∧
    binarySplitInvMatrix R d * binarySplitMatrix R d = 1 ∧
    (∀ r : Fin (d + 2),
      binarySplitRho R d (fun row ↦ binarySplitMatrix R d row (finSumFinEquiv (.inl r))) =
        Pi.single r 1) ∧
    (∀ j : Fin d,
      binarySplitRho R d (fun row ↦ binarySplitMatrix R d row (finSumFinEquiv (.inr j))) = 0) ∧
    (∀ u : Fin ((d + 1) * 2) → R,
      u ∈ LinearMap.ker (binarySplitRho R d) ↔
        ∀ r : Fin (d + 2),
          (binarySplitInvMatrix R d *ᵥ u) (finSumFinEquiv (.inl r)) = 0) := by
  have _ := hd
  have hBC : binarySplitMatrix R d * binarySplitInvMatrix R d = 1 := by
    ext row col
    rw [Matrix.mul_apply, Matrix.one_apply, ← finSumFinEquiv.sum_comp,
      Fintype.sum_sum_type]
    set pr := finProdFinEquiv.symm row with hpr_def
    set pc := finProdFinEquiv.symm col with hpc_def
    have hrow_iff : row = col ↔ pr = pc :=
      ⟨fun h ↦ hpr_def.trans ((congrArg finProdFinEquiv.symm h).trans hpc_def.symm),
       fun h ↦ finProdFinEquiv.symm.injective (hpr_def.symm.trans (h.trans hpc_def))⟩
    rw [if_congr hrow_iff rfl rfl]
    have hp2_cases : ∀ x : Fin 2, x.1 = 0 ∨ x.1 = 1 := fun x ↦ by have := x.2; omega
    rcases hp2_cases pc.2 with hpc0 | hpc1
    · -- pc.2 = 0: C_d has a single 1 at inl ⟨pc.1, _⟩ and 0 on all inr!
      have hsum_r : ∑ j : Fin d,
          binarySplitMatrix R d row (finSumFinEquiv (.inr j)) *
            binarySplitInvMatrix R d (finSumFinEquiv (.inr j)) col = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [binarySplitInvMatrix_inr]; dsimp only; rw [← hpc_def]; simp [hpc0]
      rw [hsum_r, add_zero, Finset.sum_eq_single ⟨pc.1.1, by have := pc.1.2; omega⟩]
      · rw [binarySplitMatrix_inl, binarySplitInvMatrix_inl]
        dsimp only
        rw [← hpr_def, ← hpc_def]
        have hle : pc.1.1 ≤ d := by have := pc.1.2; omega
        simp only [hle, hpc0, ↓reduceIte, mul_one]
        by_cases heq : pr = pc
        · rw [ifPos heq, ifPos ⟨by rw [heq]; exact hpc0, by rw [heq]⟩]
        · rw [ifNeg heq, ifNeg]
          rintro ⟨h1, h2⟩
          exact heq (Prod.ext (Fin.ext h2) (Fin.ext (h1.trans hpc0.symm)))
      · intro r _ hr_ne
        rw [binarySplitInvMatrix_inl]; dsimp only; rw [← hpc_def]
        have hne : r.1 ≠ pc.1.1 := Fin.val_ne_of_ne hr_ne
        simp [hpc0, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- pc.2 = 1: split on pc.1.1 = d vs pc.1.1 < d!
      have hnot_pc0 : pc.2.1 ≠ 0 := by omega
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ pc.1.2) with hpcd | hpclt
      · -- pc.1.1 = d: C_d has 1 at inl ⟨d + 1, _⟩ and 0 on all inr!
        have hsum_r : ∑ j : Fin d,
            binarySplitMatrix R d row (finSumFinEquiv (.inr j)) *
              binarySplitInvMatrix R d (finSumFinEquiv (.inr j)) col = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            rw [binarySplitInvMatrix_inr]; dsimp only; rw [← hpc_def]
            have hne : j.1 ≠ pc.1.1 := by have := j.2; omega
            simp [hne]
        rw [hsum_r, add_zero, Finset.sum_eq_single ⟨d + 1, by omega⟩]
        · rw [binarySplitMatrix_inl, binarySplitInvMatrix_inl]
          dsimp only; rw [← hpr_def, ← hpc_def]
          have hnot_le : ¬ d + 1 ≤ d := by omega
          simp only [hnot_le, ifNeg hnot_pc0, hpcd, ↓reduceIte, mul_one]
          by_cases heq : pr = pc
          · rw [ifPos heq, ifPos ⟨by rw [heq]; exact hpc1, by rw [heq]; exact hpcd⟩]
          · rw [ifNeg heq, ifNeg]
            rintro ⟨h1, h2⟩
            exact heq (Prod.ext (Fin.ext (h2.trans hpcd.symm)) (Fin.ext (h1.trans hpc1.symm)))
        · intro r _ hr_ne
          rw [binarySplitInvMatrix_inl]; dsimp only; rw [← hpc_def]
          have hne : r.1 ≠ d + 1 := Fin.val_ne_of_ne hr_ne
          simp [hnot_pc0, hpcd, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · -- pc.1.1 < d: C_d has 1 at inl ⟨pc.1 + 1, _⟩ and 1 at inr ⟨pc.1, hpclt⟩!
        have hsum_l : ∑ r : Fin (d + 2),
            binarySplitMatrix R d row (finSumFinEquiv (.inl r)) *
              binarySplitInvMatrix R d (finSumFinEquiv (.inl r)) col =
            if pr.2.1 = 0 ∧ pr.1.1 = pc.1.1 + 1 then 1 else 0 := by
          rw [Finset.sum_eq_single ⟨pc.1.1 + 1, by omega⟩]
          · rw [binarySplitMatrix_inl, binarySplitInvMatrix_inl]
            dsimp only; rw [← hpr_def, ← hpc_def]
            have hle : pc.1.1 + 1 ≤ d := by omega
            simp [hnot_pc0, hle]
          · intro r _ hr_ne
            rw [binarySplitInvMatrix_inl]; dsimp only; rw [← hpc_def]
            have hne : r.1 ≠ pc.1.1 + 1 := Fin.val_ne_of_ne hr_ne
            simp [hnot_pc0, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsum_r : ∑ j : Fin d,
            binarySplitMatrix R d row (finSumFinEquiv (.inr j)) *
              binarySplitInvMatrix R d (finSumFinEquiv (.inr j)) col =
            if pr.2.1 = 1 ∧ pr.1.1 = pc.1.1 then 1
            else if pr.2.1 = 0 ∧ pr.1.1 = pc.1.1 + 1 then -1
            else 0 := by
          rw [Finset.sum_eq_single ⟨pc.1.1, hpclt⟩]
          · rw [binarySplitMatrix_inr, binarySplitInvMatrix_inr]
            dsimp only; rw [← hpr_def, ← hpc_def]
            simp [hpc1]
          · intro j _ hj_ne
            rw [binarySplitInvMatrix_inr]; dsimp only; rw [← hpc_def]
            have hne : j.1 ≠ pc.1.1 := Fin.val_ne_of_ne hj_ne
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_l, hsum_r]
        by_cases h1 : pr.2.1 = 1 ∧ pr.1.1 = pc.1.1
        · have hnot0 : ¬ (pr.2.1 = 0 ∧ pr.1.1 = pc.1.1 + 1) := by omega
          have heq : pr = pc := Prod.ext (Fin.ext h1.2) (Fin.ext (h1.1.trans hpc1.symm))
          rw [ifNeg hnot0, ifPos h1, ifPos heq, zero_add]
        · rw [ifNeg h1]
          have hnot_eq : pr ≠ pc := fun heq ↦ h1 ⟨by rw [heq]; exact hpc1, by rw [heq]⟩
          rw [ifNeg hnot_eq]
          by_cases h2 : pr.2.1 = 0 ∧ pr.1.1 = pc.1.1 + 1
          · rw [ifPos h2, ifPos h2]; ring
          · rw [ifNeg h2, ifNeg h2, add_zero]
  have hCB : binarySplitInvMatrix R d * binarySplitMatrix R d = 1 := by
    ext row col
    rw [Matrix.mul_apply, Matrix.one_apply, ← finProdFinEquiv.sum_comp,
      Fintype.sum_prod_type]
    have hrow_iff : row = col ↔ finSumFinEquiv.symm row = finSumFinEquiv.symm col :=
      ⟨fun h ↦ h ▸ rfl, fun h ↦ finSumFinEquiv.symm.injective h⟩
    rw [if_congr hrow_iff rfl rfl]
    rcases finSumFinEquiv.surjective row with ⟨r_row | j_row, rfl⟩ <;>
      rcases finSumFinEquiv.surjective col with ⟨r_col | j_col, rfl⟩ <;>
      simp only [Equiv.symm_apply_apply]
    · -- inl r_row, inl r_col:
      by_cases hrc_le : r_col.1 ≤ d
      · rw [Finset.sum_eq_single ⟨r_col.1, by omega⟩]
        · rw [Fin.sum_univ_two, binarySplitInvMatrix_inl, binarySplitMatrix_inl,
            binarySplitInvMatrix_inl, binarySplitMatrix_inl]
          dsimp only
          simp only [Equiv.symm_apply_apply, hrc_le, ↓reduceIte, Fin.val_zero,
            Fin.val_one, one_ne_zero, false_and, mul_zero, add_zero]
          by_cases heq : r_row = r_col
          · subst heq; simp
          · simp [Fin.val_ne_of_ne heq, heq]
        · intro i _ hi_ne
          rw [Fin.sum_univ_two, binarySplitMatrix_inl, binarySplitMatrix_inl]
          dsimp only
          have hne : i.1 ≠ r_col.1 := Fin.val_ne_of_ne hi_ne
          simp [hrc_le, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hr_col_eq : r_col.1 = d + 1 := by have := r_col.2; omega
        rw [Finset.sum_eq_single ⟨d, by omega⟩]
        · rw [Fin.sum_univ_two, binarySplitInvMatrix_inl, binarySplitMatrix_inl,
            binarySplitInvMatrix_inl, binarySplitMatrix_inl]
          dsimp only
          simp only [Equiv.symm_apply_apply, ifNeg hrc_le, Fin.val_zero, Fin.val_one,
            zero_ne_one, false_and, ↓reduceIte, true_and, mul_zero, mul_one, zero_add]
          by_cases heq : r_row = r_col
          · subst heq; simp [hr_col_eq]
          · have hne : r_row.1 ≠ d + 1 := fun h' ↦ heq (Fin.ext (h'.trans hr_col_eq.symm))
            simp [hne, heq]
        · intro i _ hi_ne
          rw [Fin.sum_univ_two, binarySplitMatrix_inl, binarySplitMatrix_inl]
          dsimp only
          have hne : i.1 ≠ d := Fin.val_ne_of_ne hi_ne
          simp [hrc_le, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    · -- inl r_row, inr j_col:
      simp only [reduceCtorEq, ↓reduceIte]
      have hsplit : ∀ i : Fin (d + 1),
          ∑ α : Fin 2, binarySplitInvMatrix R d (finSumFinEquiv (.inl r_row))
              (finProdFinEquiv (i, α)) *
            binarySplitMatrix R d (finProdFinEquiv (i, α)) (finSumFinEquiv (.inr j_col)) =
          (if r_row.1 = i.1 ∧ i.1 = j_col.1 + 1 then (-1 : R) else 0) +
          (if r_row.1 = i.1 + 1 ∧ i.1 = j_col.1 then (1 : R) else 0) := by
        intro i
        rw [Fin.sum_univ_two, binarySplitInvMatrix_inl, binarySplitMatrix_inr,
          binarySplitInvMatrix_inl, binarySplitMatrix_inr]
        dsimp only
        simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
          zero_ne_one, false_and, one_ne_zero, true_and]
        by_cases h1 : r_row.1 = i.1 <;> by_cases h2 : i.1 = j_col.1 + 1 <;>
          by_cases h3 : r_row.1 = i.1 + 1 <;> by_cases h4 : i.1 = j_col.1 <;>
          simp [h1, h2, h3, h4] <;> split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hs1 : ∑ i : Fin (d + 1), (if r_row.1 = i.1 ∧ i.1 = j_col.1 + 1 then (-1 : R) else 0) =
          if r_row.1 = j_col.1 + 1 then -1 else 0 := by
        rw [Finset.sum_eq_single ⟨j_col.1 + 1, by have := j_col.2; omega⟩]
        · simp
        · intro i _ hi
          have hne : i.1 ≠ j_col.1 + 1 := Fin.val_ne_of_ne hi
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs2 : ∑ i : Fin (d + 1), (if r_row.1 = i.1 + 1 ∧ i.1 = j_col.1 then (1 : R) else 0) =
          if r_row.1 = j_col.1 + 1 then 1 else 0 := by
        rw [Finset.sum_eq_single ⟨j_col.1, by have := j_col.2; omega⟩]
        · simp
        · intro i _ hi
          have hne : i.1 ≠ j_col.1 := Fin.val_ne_of_ne hi
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs1, hs2]
      split_ifs <;> ring
    · -- inr j_row, inl r_col:
      simp only [reduceCtorEq, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Fin.sum_univ_two, binarySplitInvMatrix_inr, binarySplitMatrix_inl,
        binarySplitInvMatrix_inr, binarySplitMatrix_inl]
      dsimp only
      simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, zero_ne_one,
        false_and, ↓reduceIte, zero_mul, zero_add, true_and]
      by_cases hj : j_row.1 = i.1
      · have hi_ne_d : i.1 ≠ d := by have := j_row.2; omega
        by_cases hrc : r_col.1 ≤ d
        · simp [hrc]
        · simp [hrc, hi_ne_d]
      · simp [hj]
    · -- inr j_row, inr j_col:
      rw [Finset.sum_eq_single ⟨j_row.1, by have := j_row.2; omega⟩]
      · rw [Fin.sum_univ_two, binarySplitInvMatrix_inr, binarySplitMatrix_inr,
          binarySplitInvMatrix_inr, binarySplitMatrix_inr]
        dsimp only
        simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, zero_ne_one,
          false_and, ↓reduceIte, zero_mul, zero_add, and_self, true_and, one_mul]
        by_cases heq : j_row = j_col
        · subst heq; simp
        · simp [Fin.val_ne_of_ne heq, heq]
      · intro i _ hi_ne
        rw [Fin.sum_univ_two, binarySplitInvMatrix_inr, binarySplitInvMatrix_inr]
        dsimp only
        have hne : j_row.1 ≠ i.1 := (Fin.val_ne_of_ne hi_ne).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Check ρ_d on q_{d, r} and k_{d, j}, hence kernel characterization!
  have hrho_q : ∀ r : Fin (d + 2),
      binarySplitRho R d (fun row ↦ binarySplitMatrix R d row (finSumFinEquiv (.inl r))) =
        Pi.single r 1 := by
    intro r
    ext s
    simp_rw [binarySplitMatrix_inl]
    dsimp only [binarySplitRho, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hr_le : r.1 ≤ d
    · by_cases hs_le : s.1 ≤ d
      · rw [difPos hs_le]
        by_cases hs1 : 1 ≤ s.1
        · rw [difPos hs1, ifPos hr_le, ifPos hr_le]
          simp only [Equiv.symm_apply_apply, true_and, one_ne_zero, false_and, ↓reduceIte, add_zero]
          by_cases hsr : s = r
          · subst hsr; simp
          · rw [ifNeg (Fin.val_ne_of_ne hsr), Pi.single_eq_of_ne hsr]
        · rw [difNeg hs1, ifPos hr_le, add_zero]
          simp only [Equiv.symm_apply_apply, true_and]
          by_cases hsr : s = r
          · subst hsr; simp
          · rw [ifNeg (Fin.val_ne_of_ne hsr), Pi.single_eq_of_ne hsr]
      · have hs_eq : s.1 = d + 1 := by have := s.2; omega
        have hs1 : 1 ≤ s.1 := by omega
        have hsr : s ≠ r := fun h ↦ hs_le (h ▸ hr_le)
        rw [difNeg hs_le, difPos hs1, ifPos hr_le]
        simp only [Equiv.symm_apply_apply, one_ne_zero, false_and, ↓reduceIte,
          zero_add, Pi.single_eq_of_ne hsr]
    · have hr_eq : r.1 = d + 1 := by have := r.2; omega
      by_cases hs_le : s.1 ≤ d
      · rw [difPos hs_le]
        by_cases hs1 : 1 ≤ s.1
        · rw [difPos hs1, ifNeg hr_le, ifNeg hr_le]
          simp only [Equiv.symm_apply_apply, zero_ne_one, false_and, ↓reduceIte,
            zero_add, true_and]
          have hne : s.1 - 1 ≠ d := by omega
          have hsr : s ≠ r := by intro h; rw [h, hr_eq] at hs_le; omega
          rw [ifNeg hne, Pi.single_eq_of_ne hsr]
        · have hsr : s ≠ r := by intro h; rw [h, hr_eq] at hs_le; omega
          rw [difNeg hs1, ifNeg hr_le]
          simp only [Equiv.symm_apply_apply, zero_ne_one, false_and, ↓reduceIte,
            add_zero, Pi.single_eq_of_ne hsr]
      · have hs_eq : s.1 = d + 1 := by have := s.2; omega
        have hsr : s = r := Fin.ext (hs_eq.trans hr_eq.symm)
        subst hsr
        have hs1 : 1 ≤ s.1 := by omega
        rw [difNeg hs_le, difPos hs1, ifNeg hr_le]
        simp only [Equiv.symm_apply_apply, true_and, zero_add]
        rw [ifPos (by omega), Pi.single_eq_same]
  have hrho_k : ∀ j : Fin d,
      binarySplitRho R d (fun row ↦ binarySplitMatrix R d row (finSumFinEquiv (.inr j))) = 0 := by
    intro j
    ext s
    simp_rw [binarySplitMatrix_inr]
    dsimp only [binarySplitRho, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    by_cases hs_le : s.1 ≤ d
    · rw [difPos hs_le]
      by_cases hs1 : 1 ≤ s.1
      · rw [difPos hs1]
        simp only [Equiv.symm_apply_apply, zero_ne_one, false_and, ↓reduceIte, true_and]
        by_cases h1 : s.1 = j.1 + 1
        · rw [ifPos h1, ifPos (by omega)]; ring
        · rw [ifNeg h1, zero_add]; simp; omega
      · rw [difNeg hs1]
        simp only [Equiv.symm_apply_apply, zero_ne_one, false_and, ↓reduceIte, true_and]
        rw [ifNeg (by omega), add_zero]
    · have hs_eq : s.1 = d + 1 := by have := s.2; omega
      have hs1 : 1 ≤ s.1 := by omega
      rw [difNeg hs_le, difPos hs1, zero_add]
      simp only [Equiv.symm_apply_apply, true_and]
      exact ifNeg (by have := j.2; omega)
  refine ⟨hBC, hCB, hrho_q, hrho_k, fun u ↦ ?_⟩
  -- Write u = B_d *ᵥ (C_d *ᵥ u) using B_d * C_d = 1!
  have hu_expand : u = ∑ col : Fin ((d + 2) + d),
      (binarySplitInvMatrix R d *ᵥ u) col • fun row ↦ binarySplitMatrix R d row col := by
    have hmul : (binarySplitMatrix R d * binarySplitInvMatrix R d) *ᵥ u = u := by
      rw [hBC, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec] at hmul
    ext row
    conv_lhs => rw [← hmul]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun col _ ↦ mul_comm _ _
  have hrho_u : binarySplitRho R d u =
      fun r : Fin (d + 2) ↦ (binarySplitInvMatrix R d *ᵥ u) (finSumFinEquiv (.inl r)) := by
    conv_lhs => rw [hu_expand]
    rw [map_sum, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have hsum_k : ∑ j : Fin d,
        binarySplitRho R d ((binarySplitInvMatrix R d *ᵥ u) (finSumFinEquiv (.inr j)) •
          fun row ↦ binarySplitMatrix R d row (finSumFinEquiv (.inr j))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, hrho_k j, smul_zero]
    rw [hsum_k, add_zero]
    ext s
    simp only [Finset.sum_apply, map_smul, hrho_q, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [LinearMap.mem_ker, hrho_u]
  exact ⟨fun h0 r ↦ congrFun h0 r, fun hall ↦ funext hall⟩


end Papers.arxiv_2610_34273
