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
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Multiset.Count
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2603_06534.SystemModel

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Multiset.Filter
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear Decodability Conditions, Equivalent Interference Channel, and Nullspace Bounds

This module formalizes the scheduling multiplicities `\theta_{\mathcal{T}}`, per-user stream
allocations `\beta_k`, linear decodability conditions `C_1` and `C_2`, the equivalent interference
channel `\bar{\mathbf{H}}_{\mathcal{T}}`, its rank-nullity dimension bounds, and linear
zero-forcing decodability with exact symbol recovery.

## Main declarations

- `Papers.«arxiv-2603.06534».ValidGroupSet`, `groupMultiplicity`, `userStreamCount`: valid
  `(t+1)`-subset scheduling multisets, group multiplicities `\theta_{\mathcal{T}}`, and per-user
  stream counts `\beta_k`.
- `Papers.«arxiv-2603.06534».CondC1`, `CondC2`, `sum_userStreamCount_eq`,
  `card_schedule_le_of_condC1`, `symSchedule_condC1_condC2_of_mem_feasibleSymBetaSet`,
  `symSchedule_condC1_condC2_of_multiplicity_le_one`, `condC1_sym_avg_bound`,
  `condC1_sym_avg_bound_real`: linear decodability constraints `C_1` and `C_2`, total stream-count
  conservation, total codeword bound `|\mathcal{S}| \le L`, sufficient `C_1`/`C_2` conditions for
  regular schedules in `\mathcal{B}_\Omega`, and the symmetric `C_1` reduction.
- `Papers.«arxiv-2603.06534».StreamIdx`, `UserStreamIdx`, `IntfRowIdx`, `equivIntfChan`,
  `equivIntfChan_nullity_eq`, `equivIntfChan_nullity_ge`,
  `equivIntfChan_nullity_ge_multiplicity_uncond`: stream indexing, equivalent interference channel
  `\bar{\mathbf{H}}_{\mathcal{T}} = [\mathbf{H}_{k'}^H \mathbf{U}_{k'}]^H`, and both full-row-rank
  and unconditional nullspace dimension bounds via rank-nullity.
- `Papers.«arxiv-2603.06534».userPrecoderMat`, `IsLinearlyDecodable`, `linear_zf_recovery`,
  `linear_zf_recovery_rxSignal`, `linear_zf_subfile_recovery`: zero-forcing linear decodability
  predicate, exact interference-free symbol recovery, noisy received-signal recovery, and
  end-to-end cached XOR subfile recovery.

## Source correspondence

Corresponds to
`Revised_and_Submit_1/Linear_Achievable_Transmission_Schemes.tex`
(Section III, Lemma 1, Eqs. (5)–(6), `arXiv:2603.06534v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_06534

open scoped Matrix

/-! ### Schedule multiplicities, per-user stream counts, and conditions `C₁` and `C₂` -/

/-- A scheduling multiset `𝒮` consists of valid multicast groups of size `t + 1` inside the
target user set `𝒦`. -/
def ValidGroupSet {K : ℕ} (t : ℕ) (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) : Prop :=
  ∀ T ∈ 𝒮, T ⊆ 𝒦 ∧ T.card = t + 1

lemma validGroupSet_iff {K : ℕ} (t : ℕ) (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) :
    ValidGroupSet t 𝒦 𝒮 ↔ ∀ T ∈ 𝒮, T ⊆ 𝒦 ∧ T.card = t + 1 := by
  rw [ValidGroupSet]

@[simp]
lemma validGroupSet_zero {K : ℕ} (t : ℕ) (𝒦 : Finset (Fin K)) :
    ValidGroupSet t 𝒦 0 := by
  intro T hT
  exact False.elim (Multiset.notMem_zero T hT)

@[simp]
lemma validGroupSet_add {K : ℕ} (t : ℕ) (𝒦 : Finset (Fin K))
    (𝒮₁ 𝒮₂ : Multiset (Finset (Fin K))) :
    ValidGroupSet t 𝒦 (𝒮₁ + 𝒮₂) ↔ ValidGroupSet t 𝒦 𝒮₁ ∧ ValidGroupSet t 𝒦 𝒮₂ := by
  simp only [validGroupSet_iff, Multiset.mem_add]
  exact ⟨fun h ↦ ⟨fun T hT ↦ h T (Or.inl hT), fun T hT ↦ h T (Or.inr hT)⟩,
    fun ⟨h₁, h₂⟩ T hT ↦ hT.elim (h₁ T) (h₂ T)⟩

/-- Number of substreams `\theta_{\mathcal{T}}` sharing multicast index `T` in `𝒮`. -/
@[expose]
def groupMultiplicity {K : ℕ} (𝒮 : Multiset (Finset (Fin K))) (T : Finset (Fin K)) : ℕ :=
  𝒮.count T

lemma groupMultiplicity_def {K : ℕ} (𝒮 : Multiset (Finset (Fin K))) (T : Finset (Fin K)) :
    groupMultiplicity 𝒮 T = 𝒮.count T := by
  rw [groupMultiplicity]

@[simp]
lemma groupMultiplicity_zero {K : ℕ} (T : Finset (Fin K)) :
    groupMultiplicity 0 T = 0 := by
  simp [groupMultiplicity]

@[simp]
lemma groupMultiplicity_add {K : ℕ} (𝒮₁ 𝒮₂ : Multiset (Finset (Fin K)))
    (T : Finset (Fin K)) :
    groupMultiplicity (𝒮₁ + 𝒮₂) T = groupMultiplicity 𝒮₁ T + groupMultiplicity 𝒮₂ T := by
  simp [groupMultiplicity]

@[simp]
lemma groupMultiplicity_cons {K : ℕ} (T₀ : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (T : Finset (Fin K)) :
    groupMultiplicity (T₀ ::ₘ 𝒮) T = groupMultiplicity 𝒮 T + if T = T₀ then 1 else 0 := by
  simp [groupMultiplicity, Multiset.count_cons]

theorem groupMultiplicity_pos_iff {K : ℕ} {𝒮 : Multiset (Finset (Fin K))}
    {T : Finset (Fin K)} :
    0 < groupMultiplicity 𝒮 T ↔ T ∈ 𝒮 := by
  rw [groupMultiplicity, Multiset.count_pos]

/-- Number of parallel streams `\beta_k` delivered to user `k` by schedule `𝒮`. -/
@[expose]
def userStreamCount {K : ℕ} (𝒮 : Multiset (Finset (Fin K))) (k : Fin K) : ℕ :=
  (𝒮.filter fun T ↦ k ∈ T).card

lemma userStreamCount_def {K : ℕ} (𝒮 : Multiset (Finset (Fin K))) (k : Fin K) :
    userStreamCount 𝒮 k = (𝒮.filter fun T ↦ k ∈ T).card := by
  rw [userStreamCount]

@[simp]
lemma userStreamCount_zero {K : ℕ} (k : Fin K) :
    userStreamCount (0 : Multiset (Finset (Fin K))) k = 0 := by
  simp [userStreamCount]

@[simp]
lemma userStreamCount_add {K : ℕ} (𝒮₁ 𝒮₂ : Multiset (Finset (Fin K))) (k : Fin K) :
    userStreamCount (𝒮₁ + 𝒮₂) k = userStreamCount 𝒮₁ k + userStreamCount 𝒮₂ k := by
  simp [userStreamCount, Multiset.filter_add]

@[simp]
lemma userStreamCount_cons {K : ℕ} (T₀ : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (k : Fin K) :
    userStreamCount (T₀ ::ₘ 𝒮) k = userStreamCount 𝒮 k + if k ∈ T₀ then 1 else 0 := by
  rw [← Multiset.singleton_add, userStreamCount_add, add_comm]
  congr 1
  by_cases hk : k ∈ T₀ <;> simp [userStreamCount, Multiset.filter_singleton, hk]

theorem userStreamCount_eq_sum {K : ℕ} (𝒮 : Multiset (Finset (Fin K))) (k : Fin K) :
    userStreamCount 𝒮 k = ∑ T ∈ 𝒮.toFinset, if k ∈ T then 𝒮.count T else 0 := by
  induction 𝒮 using Multiset.induction_on with
  | empty => simp
  | @cons T₀ 𝒮 ih =>
      rw [userStreamCount_cons, ih]
      by_cases hmem : T₀ ∈ 𝒮
      · have hto : (T₀ ::ₘ 𝒮).toFinset = 𝒮.toFinset := by
          ext T
          simp [Multiset.mem_toFinset, hmem]
        rw [hto]
        have hT₀ : T₀ ∈ 𝒮.toFinset := Multiset.mem_toFinset.mpr hmem
        rw [← Finset.add_sum_erase _ _ hT₀, ← Finset.add_sum_erase _ _ hT₀]
        have hrest :
            ∑ T ∈ 𝒮.toFinset.erase T₀, (if k ∈ T then (T₀ ::ₘ 𝒮).count T else 0) =
              ∑ T ∈ 𝒮.toFinset.erase T₀, (if k ∈ T then 𝒮.count T else 0) := by
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hne : T ≠ T₀ := Finset.ne_of_mem_erase hT
          rw [Multiset.count_cons_of_ne hne]
        rw [hrest, Multiset.count_cons_self]
        split_ifs <;> ring
      · have hnt : T₀ ∉ 𝒮.toFinset := by simpa [Multiset.mem_toFinset] using hmem
        have hto : (T₀ ::ₘ 𝒮).toFinset = insert T₀ 𝒮.toFinset := Multiset.toFinset_cons T₀ 𝒮
        rw [hto, Finset.sum_insert hnt]
        have hrest :
            ∑ T ∈ 𝒮.toFinset, (if k ∈ T then (T₀ ::ₘ 𝒮).count T else 0) =
              ∑ T ∈ 𝒮.toFinset, (if k ∈ T then 𝒮.count T else 0) := by
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hne : T ≠ T₀ := fun h ↦ hnt (h ▸ hT)
          rw [Multiset.count_cons_of_ne hne]
        rw [hrest, Multiset.count_cons_self, Multiset.count_eq_zero.mpr hmem]
        split_ifs <;> ring

/-- Double counting: the total number of streams decoded across `𝒦` equals `|\mathcal{S}| (t + 1)`
whenever every group in `𝒮` is a `(t + 1)`-subset of `𝒦`. -/
theorem sum_userStreamCount_eq {K t : ℕ} (𝒦 : Finset (Fin K))
    {𝒮 : Multiset (Finset (Fin K))} (hvalid : ValidGroupSet t 𝒦 𝒮) :
    ∑ k ∈ 𝒦, userStreamCount 𝒮 k = 𝒮.card * (t + 1) := by
  induction 𝒮 using Multiset.induction_on with
  | empty => simp
  | @cons T₀ 𝒮 ih =>
      have hT₀ : T₀ ⊆ 𝒦 ∧ T₀.card = t + 1 := hvalid T₀ (Multiset.mem_cons_self T₀ 𝒮)
      have hvalid' : ValidGroupSet t 𝒦 𝒮 :=
        fun T hT ↦ hvalid T (Multiset.mem_cons_of_mem hT)
      simp only [userStreamCount_cons, Finset.sum_add_distrib, ih hvalid', Multiset.card_cons]
      have hinter : 𝒦 ∩ T₀ = T₀ := Finset.inter_eq_right.mpr hT₀.1
      have hsum : (∑ k ∈ 𝒦, if k ∈ T₀ then 1 else 0) = T₀.card := by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, hinter]
      rw [hsum, hT₀.2, Nat.add_one_mul]

/-- Linear decodability condition `C₁`: for every multicast group `T ∈ 𝒮`, the transmitter spatial
multiplexing gain `L` bounds the sum of interfering stream counts across `𝒦 \ T` plus the
multiplicity `\theta_T`. -/
def CondC1 {K : ℕ} (L : ℕ) (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) : Prop :=
  ∀ T ∈ 𝒮, (∑ k' ∈ 𝒦 \ T, userStreamCount 𝒮 k') + groupMultiplicity 𝒮 T ≤ L

lemma condC1_iff {K : ℕ} (L : ℕ) (𝒦 : Finset (Fin K)) (𝒮 : Multiset (Finset (Fin K))) :
    CondC1 L 𝒦 𝒮 ↔ ∀ T ∈ 𝒮, (∑ k' ∈ 𝒦 \ T, userStreamCount 𝒮 k') + groupMultiplicity 𝒮 T ≤ L := by
  rw [CondC1]

/-- Linear decodability condition `C₂`: for every user `k ∈ 𝒦`, the number of decoded streams
`\beta_k` does not exceed the number of receive antennas `G`. -/
def CondC2 {K : ℕ} (G : ℕ) (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) : Prop :=
  ∀ k ∈ 𝒦, userStreamCount 𝒮 k ≤ G

lemma condC2_iff {K : ℕ} (G : ℕ) (𝒦 : Finset (Fin K)) (𝒮 : Multiset (Finset (Fin K))) :
    CondC2 G 𝒦 𝒮 ↔ ∀ k ∈ 𝒦, userStreamCount 𝒮 k ≤ G := by
  rw [CondC2]

private lemma sum_map_filter_le_sum_map {α : Type*} (s : Multiset α) (p : α → Prop)
    [DecidablePred p] (f : α → ℕ) :
    ((s.filter p).map f).sum ≤ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      by_cases ha : p a
      · rw [Multiset.filter_cons_of_pos s ha]
        simp [ih]
      · rw [Multiset.filter_cons_of_neg s ha]
        simp only [Multiset.map_cons, Multiset.sum_cons]
        omega

private lemma sum_map_card_indicator_eq {K : ℕ} (s : Multiset (Finset (Fin K)))
    (A : Finset (Fin K)) :
    (s.map fun T ↦ ∑ k' ∈ A, if k' ∈ T then 1 else 0).sum = ∑ k' ∈ A, userStreamCount s k' := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons T₀ s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih, userStreamCount_cons,
        Finset.sum_add_distrib]
      ring

/-- Any schedule `𝒮` of subsets of `𝒦` satisfying condition `C₁` has total stream count
`|\mathcal{S}| ≤ L`. -/
theorem card_schedule_le_of_condC1 {K L : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} (hsub : ∀ T ∈ 𝒮, T ⊆ 𝒦) (hC1 : CondC1 L 𝒦 𝒮) :
    𝒮.card ≤ L := by
  by_cases h0 : 𝒮.toFinset.Nonempty
  · obtain ⟨T₀, hT₀_mem, hT₀_min⟩ := 𝒮.toFinset.exists_min_image Finset.card h0
    have hT₀ : T₀ ∈ 𝒮 := Multiset.mem_toFinset.mp hT₀_mem
    have hsum_ge : (𝒮.filter fun T ↦ T ≠ T₀).card ≤
        ∑ k' ∈ 𝒦 \ T₀, userStreamCount 𝒮 k' := by
      have hstep1 : (𝒮.filter fun T ↦ T ≠ T₀).card ≤
          ((𝒮.filter fun T ↦ T ≠ T₀).map fun T ↦
            ∑ k' ∈ 𝒦 \ T₀, if k' ∈ T then 1 else 0).sum := by
        have hones : ((𝒮.filter fun T ↦ T ≠ T₀).map fun _ ↦ (1 : ℕ)).sum =
            (𝒮.filter fun T ↦ T ≠ T₀).card := by
          simp
        rw [← hones]
        refine Multiset.sum_map_le_sum_map _ _ fun T hTf ↦ ?_
        obtain ⟨hTS, hTne⟩ := Multiset.mem_filter.mp hTf
        have hTcard : T₀.card ≤ T.card := hT₀_min T (Multiset.mem_toFinset.mpr hTS)
        have hnss : ¬ T ⊆ T₀ := fun hss ↦ hTne (Finset.eq_of_subset_of_card_le hss hTcard)
        obtain ⟨k', hk'T, hk'T₀⟩ := Finset.not_subset.mp hnss
        have hk'mem : k' ∈ 𝒦 \ T₀ := Finset.mem_sdiff.mpr ⟨hsub T hTS hk'T, hk'T₀⟩
        calc
          1 = (if k' ∈ T then 1 else 0) := by simp [hk'T]
          _ ≤ ∑ x ∈ 𝒦 \ T₀, if x ∈ T then 1 else 0 :=
              Finset.single_le_sum (f := fun x ↦ if x ∈ T then 1 else 0)
                (fun _ _ ↦ Nat.zero_le _) hk'mem
      have hstep2 := sum_map_filter_le_sum_map 𝒮 (fun T ↦ T ≠ T₀)
        (fun T ↦ ∑ k' ∈ 𝒦 \ T₀, if k' ∈ T then 1 else 0)
      exact hstep1.trans (hstep2.trans_eq (sum_map_card_indicator_eq 𝒮 (𝒦 \ T₀)))
    have hsplit : 𝒮.card = (𝒮.filter fun T ↦ T ≠ T₀).card + groupMultiplicity 𝒮 T₀ := by
      have hpart := Multiset.filter_add_not (fun T : Finset (Fin K) ↦ T ≠ T₀) 𝒮
      have hcard := congrArg Multiset.card hpart
      simp only [Multiset.card_add] at hcard
      rw [← hcard]
      congr 1
      have heq : (𝒮.filter fun T ↦ ¬ T ≠ T₀) = 𝒮.filter fun T ↦ T₀ = T := by
        ext T
        simp [eq_comm]
      rw [heq, ← Multiset.count_eq_card_filter_eq, groupMultiplicity_def]
    calc
      𝒮.card = (𝒮.filter fun T ↦ T ≠ T₀).card + groupMultiplicity 𝒮 T₀ := hsplit
      _ ≤ (∑ k' ∈ 𝒦 \ T₀, userStreamCount 𝒮 k') + groupMultiplicity 𝒮 T₀ :=
          Nat.add_le_add_right hsum_ge _
      _ ≤ L := (condC1_iff L 𝒦 𝒮).mp hC1 T₀ hT₀
  · rw [Finset.not_nonempty_iff_eq_empty, Multiset.toFinset_eq_empty] at h0
    simp [h0]

/-! ### Stream indexing, equivalent interference channel, and nullspace bound -/

/-- Canonical finite index type for all multicast substreams `(T, q)` in schedule `𝒮`. -/
abbrev StreamIdx {K : ℕ} (𝒮 : Multiset (Finset (Fin K))) : Type :=
  Σ T : ↥𝒮.toFinset, Fin (𝒮.count T.1)

/-- Subtype of multicast substreams in `𝒮` intended for user `k`. -/
abbrev UserStreamIdx {K : ℕ} (𝒮 : Multiset (Finset (Fin K))) (k : Fin K) : Type :=
  {s : StreamIdx 𝒮 // k ∈ s.1.1}

/-- The cardinality of `StreamIdx 𝒮` equals `𝒮.card`. -/
theorem card_streamIdx_eq {K : ℕ} (𝒮 : Multiset (Finset (Fin K))) :
    Fintype.card (StreamIdx 𝒮) = 𝒮.card := by
  simp only [StreamIdx, Fintype.card_sigma, Fintype.card_fin]
  rw [Finset.univ_eq_attach, Finset.sum_attach (s := 𝒮.toFinset) (f := fun T ↦ 𝒮.count T)]
  exact Multiset.toFinset_sum_count_eq 𝒮

/-- The cardinality of `UserStreamIdx 𝒮 k` equals `userStreamCount 𝒮 k`. -/
theorem card_userStreamIdx_eq {K : ℕ} (𝒮 : Multiset (Finset (Fin K))) (k : Fin K) :
    Fintype.card (UserStreamIdx 𝒮 k) = userStreamCount 𝒮 k := by
  classical
  have h1 : Fintype.card (UserStreamIdx 𝒮 k) =
      (Finset.univ.filter fun s : StreamIdx 𝒮 ↦ k ∈ s.1.1).card :=
    Fintype.card_subtype _
  have hfilt : (Finset.univ.filter fun s : StreamIdx 𝒮 ↦ k ∈ s.1.1) =
      (𝒮.toFinset.attach.filter fun T ↦ k ∈ T.1).sigma fun T ↦ Finset.univ := by
    ext ⟨T, q⟩
    simp
  rw [h1, hfilt, Finset.card_sigma]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_filter, Finset.sum_attach (s := 𝒮.toFinset)
    (f := fun T ↦ if k ∈ T then 𝒮.count T else 0)]
  exact (userStreamCount_eq_sum 𝒮 k).symm

/-- Canonical bijection between `Fin (userStreamCount 𝒮 k)` and `UserStreamIdx 𝒮 k`. -/
noncomputable def streamOfUserRow {K : ℕ} (𝒮 : Multiset (Finset (Fin K))) (k : Fin K) :
    Fin (userStreamCount 𝒮 k) ≃ UserStreamIdx 𝒮 k :=
  (Fintype.equivFinOfCardEq (card_userStreamIdx_eq 𝒮 k)).symm

/-- Index type for rows of the equivalent interference channel `\bar{\mathbf{H}}_{\mathcal{T}}`,
pairing each non-member user `k' ∈ 𝒦 \ T` with its `\beta_{k'}` received streams. -/
abbrev IntfRowIdx {K : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (T : Finset (Fin K)) : Type :=
  Σ k' : ↥(𝒦 \ T), Fin (userStreamCount 𝒮 k'.1)

/-- The row dimension of `equivIntfChan` is
`\sum_{k' \in \mathcal{K} \setminus \mathcal{T}} \beta_{k'}`. -/
theorem card_intfRowIdx_eq {K : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (T : Finset (Fin K)) :
    Fintype.card (IntfRowIdx 𝒦 𝒮 T) = ∑ k' ∈ 𝒦 \ T, userStreamCount 𝒮 k' := by
  simp only [IntfRowIdx, Fintype.card_sigma, Fintype.card_fin]
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach (s := 𝒦 \ T) (f := userStreamCount 𝒮)

/-- Equivalent interference channel matrix `\bar{\mathbf{H}}_{\mathcal{T}} = [\mathbf{H}_{k'}^H
\mathbf{U}_{k'}]^H` vertically stacking `\mathbf{U}_{k'}^H \mathbf{H}_{k'}` across all
interfered users `k' ∈ 𝒦 \ T`. -/
noncomputable def equivIntfChan {K L G : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U : ∀ k : ↥𝒦, Matrix (Fin G) (Fin (userStreamCount 𝒮 k.1)) ℂ)
    (T : Finset (Fin K)) :
    Matrix (IntfRowIdx 𝒦 𝒮 T) (Fin L) ℂ :=
  Matrix.of (m := IntfRowIdx 𝒦 𝒮 T) (n := Fin L)
    fun r c ↦ ((U ⟨r.1.1, (Finset.mem_sdiff.mp r.1.2).1⟩)ᴴ * H r.1.1) r.2 c

@[simp]
lemma equivIntfChan_apply {K L G : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U : ∀ k : ↥𝒦, Matrix (Fin G) (Fin (userStreamCount 𝒮 k.1)) ℂ)
    (T : Finset (Fin K)) (k' : ↥(𝒦 \ T)) (j : Fin (userStreamCount 𝒮 k'.1)) (c : Fin L) :
    equivIntfChan 𝒦 𝒮 H U T ⟨k', j⟩ c =
      ((U ⟨k'.1, (Finset.mem_sdiff.mp k'.2).1⟩)ᴴ * H k'.1) j c := by
  rw [equivIntfChan, Matrix.of_apply]

/-- Entrywise identity matching the conjugate-transpose representation
`\bar{\mathbf{H}}_{\mathcal{T}} = [\mathbf{H}_{k'}^H \mathbf{U}_{k'}]^H`. -/
theorem equivIntfChan_eq_conjTranspose {K L G : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U : ∀ k : ↥𝒦, Matrix (Fin G) (Fin (userStreamCount 𝒮 k.1)) ℂ)
    (T : Finset (Fin K)) (k' : ↥(𝒦 \ T)) (j : Fin (userStreamCount 𝒮 k'.1)) (c : Fin L) :
    equivIntfChan 𝒦 𝒮 H U T ⟨k', j⟩ c =
      ((H k'.1)ᴴ * U ⟨k'.1, (Finset.mem_sdiff.mp k'.2).1⟩)ᴴ j c := by
  rw [equivIntfChan_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Nullspace criterion: `w` lies in `ker (equivIntfChan ...)` if and only if user `k'`'s receive
filter annihilates `H_{k'} w` for every `k' ∈ 𝒦 \ T`. -/
theorem mem_ker_equivIntfChan_iff {K L G : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U : ∀ k : ↥𝒦, Matrix (Fin G) (Fin (userStreamCount 𝒮 k.1)) ℂ)
    (T : Finset (Fin K)) (w : Fin L → ℂ) :
    w ∈ LinearMap.ker (equivIntfChan 𝒦 𝒮 H U T).mulVecLin ↔
      ∀ k' : ↥(𝒦 \ T),
        (U ⟨k'.1, (Finset.mem_sdiff.mp k'.2).1⟩)ᴴ.mulVec ((H k'.1).mulVec w) = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hw k'
    ext j
    have hj := congrFun hw ⟨k', j⟩
    rw [Matrix.mulVec_mulVec]
    simpa [Matrix.mulVec, equivIntfChan_apply] using hj
  · intro hw
    ext ⟨k', j⟩
    have hj := congrFun (hw k') j
    rw [Matrix.mulVec_mulVec] at hj
    simpa [Matrix.mulVec, equivIntfChan_apply] using hj

/-- Rank-nullity dimension of `\mathrm{Null}(\bar{\mathbf{H}}_{\mathcal{T}})` when the rows of
`\bar{\mathbf{H}}_{\mathcal{T}}` are linearly independent. -/
theorem equivIntfChan_nullity_eq {K L G : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U : ∀ k : ↥𝒦, Matrix (Fin G) (Fin (userStreamCount 𝒮 k.1)) ℂ)
    (T : Finset (Fin K))
    (hrow : LinearIndependent ℂ (equivIntfChan 𝒦 𝒮 H U T).row) :
    Module.finrank ℂ (LinearMap.ker (equivIntfChan 𝒦 𝒮 H U T).mulVecLin) =
      L - ∑ k' ∈ 𝒦 \ T, userStreamCount 𝒮 k' := by
  rw [Matrix.finrank_ker_mulVecLin_of_linearIndependent_rows hrow,
    Fintype.card_fin, card_intfRowIdx_eq]

/-- Under condition `C₁`, the nullspace of `\bar{\mathbf{H}}_{\mathcal{T}}` has dimension at
least `\theta_{\mathcal{T}}` whenever `\bar{\mathbf{H}}_{\mathcal{T}}` has full row rank. -/
theorem equivIntfChan_nullity_ge_multiplicity {K L G : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U : ∀ k : ↥𝒦, Matrix (Fin G) (Fin (userStreamCount 𝒮 k.1)) ℂ)
    {T : Finset (Fin K)} (hT : T ∈ 𝒮) (hC1 : CondC1 L 𝒦 𝒮)
    (hrow : LinearIndependent ℂ (equivIntfChan 𝒦 𝒮 H U T).row) :
    groupMultiplicity 𝒮 T ≤
      Module.finrank ℂ (LinearMap.ker (equivIntfChan 𝒦 𝒮 H U T).mulVecLin) := by
  rw [equivIntfChan_nullity_eq 𝒦 𝒮 H U T hrow]
  have hle := (condC1_iff L 𝒦 𝒮).mp hC1 T hT
  omega

/-- Unconditional rank-nullity lower bound (`Linear_Achievable_Transmission_Schemes.tex`,
Section III): `\mathrm{nullity}(\bar{\mathbf{H}}_{\mathcal{T}}) \ge L - \sum_{k' \in
\mathcal{K} \setminus \mathcal{T}} \beta_{k'}` without requiring full row rank. -/
theorem equivIntfChan_nullity_ge {K L G : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U : ∀ k : ↥𝒦, Matrix (Fin G) (Fin (userStreamCount 𝒮 k.1)) ℂ)
    (T : Finset (Fin K)) :
    L - ∑ k' ∈ 𝒦 \ T, userStreamCount 𝒮 k' ≤
      Module.finrank ℂ (LinearMap.ker (equivIntfChan 𝒦 𝒮 H U T).mulVecLin) := by
  let f := (equivIntfChan 𝒦 𝒮 H U T).mulVecLin
  have hrk : Module.finrank ℂ (LinearMap.range f) + Module.finrank ℂ (LinearMap.ker f) =
      Module.finrank ℂ (Fin L → ℂ) :=
    LinearMap.finrank_range_add_finrank_ker f
  have hdom : Module.finrank ℂ (Fin L → ℂ) = L := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hrange : Module.finrank ℂ (LinearMap.range f) ≤
      ∑ k' ∈ 𝒦 \ T, userStreamCount 𝒮 k' := by
    refine (Submodule.finrank_le (LinearMap.range f)).trans_eq ?_
    rw [Module.finrank_fintype_fun_eq_card, card_intfRowIdx_eq]
  change _ ≤ Module.finrank ℂ (LinearMap.ker f)
  omega

/-- Under condition `C₁`, the nullspace of `\bar{\mathbf{H}}_{\mathcal{T}}` unconditionally has
dimension at least `\theta_{\mathcal{T}}`, without assuming full row rank. -/
theorem equivIntfChan_nullity_ge_multiplicity_uncond {K L G : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U : ∀ k : ↥𝒦, Matrix (Fin G) (Fin (userStreamCount 𝒮 k.1)) ℂ)
    {T : Finset (Fin K)} (hT : T ∈ 𝒮) (hC1 : CondC1 L 𝒦 𝒮) :
    groupMultiplicity 𝒮 T ≤
      Module.finrank ℂ (LinearMap.ker (equivIntfChan 𝒦 𝒮 H U T).mulVecLin) := by
  have hle := (condC1_iff L 𝒦 𝒮).mp hC1 T hT
  have hnull := equivIntfChan_nullity_ge 𝒦 𝒮 H U T
  omega

/-! ### Linear decodability and exact zero-forcing symbol recovery -/

/-- Matrix `W_k ∈ \mathbb{C}^{L \times \beta_k}` assembling the transmit precoder columns `w_s`
for all streams `s` intended for user `k`. -/
noncomputable def userPrecoderMat {K L : ℕ} (𝒮 : Multiset (Finset (Fin K)))
    (w : StreamIdx 𝒮 → Fin L → ℂ) (k : Fin K) :
    Matrix (Fin L) (Fin (userStreamCount 𝒮 k)) ℂ :=
  fun l j ↦ w (streamOfUserRow 𝒮 k j).1 l

@[simp]
lemma userPrecoderMat_apply {K L : ℕ} (𝒮 : Multiset (Finset (Fin K)))
    (w : StreamIdx 𝒮 → Fin L → ℂ) (k : Fin K) (l : Fin L)
    (j : Fin (userStreamCount 𝒮 k)) :
    userPrecoderMat 𝒮 w k l j = w (streamOfUserRow 𝒮 k j).1 l := by
  rw [userPrecoderMat]

/-- Channel realization `H` supports interference-free linear decoding of
`(\beta_k)_{k \in \mathcal{K}}` parallel streams under schedule `𝒮` if there exist receive
matrices `U_k ∈ \mathbb{C}^{G \times \beta_k}` and transmit beamformers
`w_s ∈ \mathrm{Null}(\bar{\mathbf{H}}_{T_s})` so that each user's effective
`\beta_k \times \beta_k` channel `U_k^H H_k W_k` is invertible. -/
def IsLinearlyDecodable {K : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (H : Fin K → Matrix (Fin G) (Fin L) ℂ) : Prop :=
  ∃ (U : ∀ k : ↥𝒦, Matrix (Fin G) (Fin (userStreamCount 𝒮 k.1)) ℂ)
    (w : StreamIdx 𝒮 → Fin L → ℂ),
    (∀ s : StreamIdx 𝒮,
      w s ∈ LinearMap.ker (equivIntfChan 𝒦 𝒮 H U s.1.1).mulVecLin) ∧
    (∀ k : ↥𝒦, IsUnit ((U k)ᴴ * H k.1 * userPrecoderMat 𝒮 w k.1))

lemma isLinearlyDecodable_iff {K L G : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (H : Fin K → Matrix (Fin G) (Fin L) ℂ) :
    IsLinearlyDecodable L G 𝒦 𝒮 H ↔
      ∃ (U : ∀ k : ↥𝒦, Matrix (Fin G) (Fin (userStreamCount 𝒮 k.1)) ℂ)
        (w : StreamIdx 𝒮 → Fin L → ℂ),
        (∀ s : StreamIdx 𝒮,
          w s ∈ LinearMap.ker (equivIntfChan 𝒦 𝒮 H U s.1.1).mulVecLin) ∧
        (∀ k : ↥𝒦, IsUnit ((U k)ᴴ * H k.1 * userPrecoderMat 𝒮 w k.1)) := by
  rw [IsLinearlyDecodable]

/-- Exact linear zero-forcing recovery: whenever `IsLinearlyDecodable L G 𝒦 𝒮 H` holds, there
exists a transmit beamformer assignment `w` and per-user linear decoder matrices
`D_k = (U_k^H H_k W_k)^{-1} U_k^H` that simultaneously recover all `\beta_k` desired multicast
symbols at every user `k ∈ 𝒦` from `H_k x` with zero inter-stream interference. -/
theorem linear_zf_recovery {K L G : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} {H : Fin K → Matrix (Fin G) (Fin L) ℂ}
    (hdec : IsLinearlyDecodable L G 𝒦 𝒮 H) :
    ∃ w : StreamIdx 𝒮 → Fin L → ℂ,
      ∀ k : ↥𝒦, ∃ D : Matrix (Fin (userStreamCount 𝒮 k.1)) (Fin G) ℂ,
        ∀ sym : StreamIdx 𝒮 → ℂ,
          D.mulVec ((H k.1).mulVec (txVector w sym)) =
            fun j ↦ sym (streamOfUserRow 𝒮 k.1 j).1 := by
  rcases (isLinearlyDecodable_iff 𝒦 𝒮 H).mp hdec with ⟨U, w, hnull, hunit⟩
  refine ⟨w, fun k ↦ ?_⟩
  let eff := (U k)ᴴ * H k.1 * userPrecoderMat 𝒮 w k.1
  refine ⟨eff⁻¹ * (U k)ᴴ, fun sym ↦ ?_⟩
  have hinv : eff⁻¹ * eff = 1 :=
    Matrix.nonsing_inv_mul eff ((Matrix.isUnit_iff_isUnit_det eff).mp (hunit k))
  have hzf : ∀ s : StreamIdx 𝒮, k.1 ∉ s.1.1 → (U k)ᴴ.mulVec ((H k.1).mulVec (w s)) = 0 := by
    intro s hnk
    have hkmem : k.1 ∈ 𝒦 \ s.1.1 := Finset.mem_sdiff.mpr ⟨k.2, hnk⟩
    exact (mem_ker_equivIntfChan_iff 𝒦 𝒮 H U s.1.1 (w s)).mp (hnull s) ⟨k.1, hkmem⟩
  have hsig : (U k)ᴴ.mulVec ((H k.1).mulVec (txVector w sym)) =
      eff.mulVec (fun j ↦ sym (streamOfUserRow 𝒮 k.1 j).1) := by
    rw [txVector_def, Matrix.mulVec_sum, Matrix.mulVec_sum]
    have hterm : ∀ s : StreamIdx 𝒮,
        (U k)ᴴ.mulVec ((H k.1).mulVec (sym s • w s)) =
          sym s • (U k)ᴴ.mulVec ((H k.1).mulVec (w s)) := fun s ↦ by
      simp [Matrix.mulVec_smul]
    simp_rw [hterm]
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun s : StreamIdx 𝒮 ↦ k.1 ∈ s.1.1)
      (fun s ↦ sym s • (U k)ᴴ.mulVec ((H k.1).mulVec (w s)))
    rw [← hsplit]
    have hzero : (∑ s : {x : StreamIdx 𝒮 // ¬k.1 ∈ x.1.1},
        sym s.1 • (U k)ᴴ.mulVec ((H k.1).mulVec (w s.1))) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [hzf s.1 s.2, smul_zero]
    rw [hzero, add_zero]
    have hprec : (userPrecoderMat 𝒮 w k.1).mulVec (fun j ↦ sym (streamOfUserRow 𝒮 k.1 j).1) =
        ∑ s : UserStreamIdx 𝒮 k.1, sym s.1 • w s.1 := by
      rw [← Equiv.sum_comp (streamOfUserRow 𝒮 k.1)]
      ext l
      simp [Matrix.mulVec, dotProduct, mul_comm]
    symm
    dsimp only [eff]
    calc
      (((U k)ᴴ * H k.1 * userPrecoderMat 𝒮 w k.1).mulVec
          (fun j ↦ sym (streamOfUserRow 𝒮 k.1 j).1))
          = ((U k)ᴴ * H k.1).mulVec
              ((userPrecoderMat 𝒮 w k.1).mulVec
                (fun j ↦ sym (streamOfUserRow 𝒮 k.1 j).1)) := by
              rw [← Matrix.mulVec_mulVec]
      _ = (U k)ᴴ.mulVec ((H k.1).mulVec (∑ s : UserStreamIdx 𝒮 k.1, sym s.1 • w s.1)) := by
              rw [hprec, ← Matrix.mulVec_mulVec]
      _ = ∑ i : UserStreamIdx 𝒮 k.1, sym i.1 • (U k)ᴴ.mulVec ((H k.1).mulVec (w i.1)) := by
              rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              simp [Matrix.mulVec_smul]
  have hsig' : ((U k)ᴴ * H k.1).mulVec (txVector w sym) =
      eff.mulVec (fun j ↦ sym (streamOfUserRow 𝒮 k.1 j).1) := by
    rw [← Matrix.mulVec_mulVec]
    exact hsig
  calc
    (eff⁻¹ * (U k)ᴴ).mulVec ((H k.1).mulVec (txVector w sym))
        = ((eff⁻¹ * (U k)ᴴ) * H k.1).mulVec (txVector w sym) := by rw [Matrix.mulVec_mulVec]
    _ = (eff⁻¹ * ((U k)ᴴ * H k.1)).mulVec (txVector w sym) := by rw [Matrix.mul_assoc]
    _ = eff⁻¹.mulVec (((U k)ᴴ * H k.1).mulVec (txVector w sym)) := by rw [← Matrix.mulVec_mulVec]
    _ = eff⁻¹.mulVec (eff.mulVec (fun j ↦ sym (streamOfUserRow 𝒮 k.1 j).1)) := by rw [hsig']
    _ = (eff⁻¹ * eff).mulVec (fun j ↦ sym (streamOfUserRow 𝒮 k.1 j).1) := by
            rw [Matrix.mulVec_mulVec]
    _ = fun j ↦ sym (streamOfUserRow 𝒮 k.1 j).1 := by rw [hinv, Matrix.one_mulVec]

/-- Noisy received-signal zero-forcing recovery: under `IsLinearlyDecodable L G 𝒦 𝒮 H`,
applying user `k`'s linear decoder `D` to `rxSignal (H k.1) (txVector w sym) z` recovers the
`\beta_k` desired symbols plus the filtered noise `D.mulVec z`. -/
theorem linear_zf_recovery_rxSignal {K L G : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} {H : Fin K → Matrix (Fin G) (Fin L) ℂ}
    (hdec : IsLinearlyDecodable L G 𝒦 𝒮 H) :
    ∃ w : StreamIdx 𝒮 → Fin L → ℂ,
      ∀ k : ↥𝒦, ∃ D : Matrix (Fin (userStreamCount 𝒮 k.1)) (Fin G) ℂ,
        ∀ (sym : StreamIdx 𝒮 → ℂ) (z : Fin G → ℂ),
          D.mulVec (rxSignal (H k.1) (txVector w sym) z) =
            (fun j ↦ sym (streamOfUserRow 𝒮 k.1 j).1) + D.mulVec z := by
  obtain ⟨w, hw⟩ := linear_zf_recovery hdec
  refine ⟨w, fun k ↦ ?_⟩
  obtain ⟨D, hD⟩ := hw k
  exact ⟨D, fun sym z ↦ by rw [rxSignal_def, Matrix.mulVec_add, hD sym]⟩

/-- End-to-end subfile recovery under linear zero-forcing: when each stream `s` carries bit `b` of
its XOR codeword `xorCodeword req subfile s.1.1 b`, user `k`'s zero-forcing decoder recovers the
encoded codeword bit for each desired group `T`, XORing with `cachedComponent` yields the missing
requested subfile `subfile (req k.1) (T.erase k.1)`, and every cached term lies in `k`'s cache. -/
theorem linear_zf_subfile_recovery {K N F t L G : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} {H : Fin K → Matrix (Fin G) (Fin L) ℂ}
    (hvalid : ValidGroupSet t 𝒦 𝒮) (hdec : IsLinearlyDecodable L G 𝒦 𝒮 H)
    (req : Fin K → Fin N) (subfile : Fin N → Finset (Fin K) → Fin F → ZMod 2)
    (encodeBit : ZMod 2 → ℂ) (sym : StreamIdx 𝒮 → ℂ) (b : Fin F)
    (hsym : ∀ s : StreamIdx 𝒮, sym s = encodeBit (xorCodeword req subfile s.1.1 b)) :
    ∃ w : StreamIdx 𝒮 → Fin L → ℂ,
      ∀ k : ↥𝒦, ∃ D : Matrix (Fin (userStreamCount 𝒮 k.1)) (Fin G) ℂ,
        ∀ j : Fin (userStreamCount 𝒮 k.1),
          let T := (streamOfUserRow 𝒮 k.1 j).1.1.1
          D.mulVec ((H k.1).mulVec (txVector w sym)) j =
            encodeBit (xorCodeword req subfile T b) ∧
          xorCodeword req subfile T + cachedComponent req subfile T k.1 =
            subfile (req k.1) (T.erase k.1) ∧
          ∀ u ∈ T.erase k.1, cachedSubfileMask k.1 t (T.erase u) := by
  obtain ⟨w, hw⟩ := linear_zf_recovery hdec
  refine ⟨w, fun k ↦ ?_⟩
  obtain ⟨D, hD⟩ := hw k
  refine ⟨D, fun j ↦ ?_⟩
  have hkT : k.1 ∈ (streamOfUserRow 𝒮 k.1 j).1.1.1 := (streamOfUserRow 𝒮 k.1 j).2
  have hTS : (streamOfUserRow 𝒮 k.1 j).1.1.1 ∈ 𝒮 :=
    Multiset.mem_toFinset.mp (streamOfUserRow 𝒮 k.1 j).1.1.2
  have hTcard : (streamOfUserRow 𝒮 k.1 j).1.1.1.card = t + 1 :=
    ((validGroupSet_iff t 𝒦 𝒮).mp hvalid _ hTS).2
  refine ⟨?_, recover_subfile_from_xorCodeword req subfile hkT,
    fun u hu ↦ cachedComponent_all_in_cache hTcard hkT hu⟩
  exact (congrFun (hD sym) j).trans (hsym (streamOfUserRow 𝒮 k.1 j).1)

/-- Sufficient linear decodability conditions `C₁` and `C₂` for any `b`-regular valid schedule
with `b ∈ feasibleSymBetaSet L G t Ω` whenever group multiplicities are bounded by
`⌈η / symSHat t Ω⌉₊`. -/
theorem symSchedule_condC1_condC2_of_mem_feasibleSymBetaSet {K L G t Ω b : ℕ}
    {𝒦 : Finset (Fin K)} {𝒮 : Multiset (Finset (Fin K))}
    (hΩ : 𝒦.card = Ω) (htΩ : t + 1 ≤ Ω) (hb : b ∈ feasibleSymBetaSet L G t Ω)
    (hvalid : ValidGroupSet t 𝒦 𝒮) (hreg : ∀ k ∈ 𝒦, userStreamCount 𝒮 k = b) :
    ∃ η : ℕ, 0 < η ∧ b = η * symBetaHat t Ω ∧
      ((∀ T ∈ 𝒮, groupMultiplicity 𝒮 T ≤ Nat.ceil ((η : ℚ) / (symSHat t Ω : ℚ))) →
        CondC1 L 𝒦 𝒮 ∧ CondC2 G 𝒦 𝒮) := by
  obtain ⟨η, hη, hbη, hL, hG⟩ := ceil_div_symSHat_add_le_of_mem_feasibleSymBetaSet htΩ hb
  refine ⟨η, hη, hbη, fun hmult ↦ ⟨?_, ?_⟩⟩
  · rw [condC1_iff]
    intro T hT
    obtain ⟨hTsub, hTcard⟩ := (validGroupSet_iff t 𝒦 𝒮).mp hvalid T hT
    have hsum : ∑ k' ∈ 𝒦 \ T, userStreamCount 𝒮 k' = (Ω - t - 1) * b := by
      have hcongr : ∑ k' ∈ 𝒦 \ T, userStreamCount 𝒮 k' = ∑ _k' ∈ 𝒦 \ T, b :=
        Finset.sum_congr rfl fun k' hk' ↦ hreg k' (Finset.mem_sdiff.mp hk').1
      rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hTsub, hΩ, hTcard,
        Nat.sub_add_eq]
    have hm : groupMultiplicity 𝒮 T ≤ Nat.ceil ((η : ℚ) / (symSHat t Ω : ℚ)) := hmult T hT
    omega
  · rw [condC2_iff]
    intro k hk
    rw [hreg k hk]
    exact hG

/-- Any `b`-regular valid schedule with `b ∈ feasibleSymBetaSet L G t Ω` and group
multiplicities at most `1` satisfies linear decodability conditions `C₁` and `C₂`. -/
theorem symSchedule_condC1_condC2_of_multiplicity_le_one {K L G t Ω b : ℕ}
    {𝒦 : Finset (Fin K)} {𝒮 : Multiset (Finset (Fin K))}
    (hΩ : 𝒦.card = Ω) (htΩ : t + 1 ≤ Ω) (hb : b ∈ feasibleSymBetaSet L G t Ω)
    (hvalid : ValidGroupSet t 𝒦 𝒮) (hreg : ∀ k ∈ 𝒦, userStreamCount 𝒮 k = b)
    (hmult : ∀ T ∈ 𝒮, groupMultiplicity 𝒮 T ≤ 1) :
    CondC1 L 𝒦 𝒮 ∧ CondC2 G 𝒦 𝒮 := by
  obtain ⟨η, hη, _, hC⟩ :=
    symSchedule_condC1_condC2_of_mem_feasibleSymBetaSet hΩ htΩ hb hvalid hreg
  refine hC fun T hT ↦ ?_
  have hSpos : (0 : ℚ) < (symSHat t Ω : ℚ) := Nat.cast_pos.mpr (symSHat_pos htΩ)
  have hηpos : (0 : ℚ) < (η : ℚ) := Nat.cast_pos.mpr hη
  have hceil : 1 ≤ Nat.ceil ((η : ℚ) / (symSHat t Ω : ℚ)) :=
    Nat.ceil_pos.mpr (div_pos hηpos hSpos)
  exact (hmult T hT).trans hceil

/-- Symmetric `C₁` reduction (`Linear_Achievable_Transmission_Schemes.tex`, Section III):
when every user in `\mathcal{K}` receives `\beta` streams, `C₁` implies
`(\Omega - t - 1)\beta \binom{\Omega - 1}{t} + \beta \le L \binom{\Omega - 1}{t}`. -/
theorem condC1_sym_avg_bound {K L t Ω β : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} (hΩ : 𝒦.card = Ω) (htΩ : t + 1 ≤ Ω)
    (hvalid : ValidGroupSet t 𝒦 𝒮) (hreg : ∀ k ∈ 𝒦, userStreamCount 𝒮 k = β)
    (hC1 : CondC1 L 𝒦 𝒮) :
    (Ω - t - 1) * β * Nat.choose (Ω - 1) t + β ≤ L * Nat.choose (Ω - 1) t := by
  by_cases hβ : β = 0
  · subst hβ
    simp
  · have hβpos : 0 < β := Nat.pos_of_ne_zero hβ
    have hΩpos : 0 < Ω := Nat.lt_of_lt_of_le (Nat.succ_pos t) htΩ
    have hsum_users : ∑ k ∈ 𝒦, userStreamCount 𝒮 k = Ω * β := by
      calc
        ∑ k ∈ 𝒦, userStreamCount 𝒮 k = ∑ _k ∈ 𝒦, β := Finset.sum_congr rfl hreg
        _ = 𝒦.card * β := by rw [Finset.sum_const, smul_eq_mul]
        _ = Ω * β := by rw [hΩ]
    have hcard_eq : 𝒮.card * (t + 1) = Ω * β :=
      (sum_userStreamCount_eq 𝒦 hvalid).symm.trans hsum_users
    have hSpos : 0 < 𝒮.card := by
      by_contra hS0
      have hz : 𝒮.card = 0 := Nat.eq_zero_of_not_pos hS0
      rw [hz, zero_mul] at hcard_eq
      exact (Nat.mul_pos hΩpos hβpos).ne' hcard_eq.symm
    have hne : 𝒮.toFinset.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Multiset.toFinset_eq_empty,
        ← Multiset.card_eq_zero]
      exact hSpos.ne'
    obtain ⟨T, hT_mem, hT_max⟩ := 𝒮.toFinset.exists_max_image (groupMultiplicity 𝒮) hne
    have hT : T ∈ 𝒮 := Multiset.mem_toFinset.mp hT_mem
    have htoSub : 𝒮.toFinset ⊆ 𝒦.powersetCard (t + 1) := by
      intro T' hT'
      obtain ⟨hsub, hcard⟩ :=
        (validGroupSet_iff t 𝒦 𝒮).mp hvalid T' (Multiset.mem_toFinset.mp hT')
      exact Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩
    have htoCard : 𝒮.toFinset.card ≤ Nat.choose Ω (t + 1) := by
      calc
        𝒮.toFinset.card ≤ (𝒦.powersetCard (t + 1)).card := Finset.card_le_card htoSub
        _ = Nat.choose Ω (t + 1) := by rw [Finset.card_powersetCard, hΩ]
    have hScard_le : 𝒮.card ≤ groupMultiplicity 𝒮 T * Nat.choose Ω (t + 1) := by
      calc
        𝒮.card = ∑ T' ∈ 𝒮.toFinset, groupMultiplicity 𝒮 T' := by
            simp only [groupMultiplicity_def]
            exact (Multiset.toFinset_sum_count_eq 𝒮).symm
        _ ≤ ∑ _T' ∈ 𝒮.toFinset, groupMultiplicity 𝒮 T :=
            Finset.sum_le_sum fun T' hT' ↦ hT_max T' hT'
        _ = 𝒮.toFinset.card * groupMultiplicity 𝒮 T := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Nat.choose Ω (t + 1) * groupMultiplicity 𝒮 T := Nat.mul_le_mul_right _ htoCard
        _ = groupMultiplicity 𝒮 T * Nat.choose Ω (t + 1) := Nat.mul_comm _ _
    have hchoose_id : (t + 1) * Nat.choose Ω (t + 1) = Ω * Nat.choose (Ω - 1) t := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hΩpos.ne'
      simp only [Nat.succ_sub_one]
      rw [Nat.mul_comm (t + 1), ← Nat.add_one_mul_choose_eq m t]
    have hβ_le : β ≤ groupMultiplicity 𝒮 T * Nat.choose (Ω - 1) t := by
      refine Nat.le_of_mul_le_mul_left ?_ hΩpos
      calc
        Ω * β = 𝒮.card * (t + 1) := hcard_eq.symm
        _ ≤ (groupMultiplicity 𝒮 T * Nat.choose Ω (t + 1)) * (t + 1) :=
            Nat.mul_le_mul_right _ hScard_le
        _ = groupMultiplicity 𝒮 T * ((t + 1) * Nat.choose Ω (t + 1)) := by ring
        _ = groupMultiplicity 𝒮 T * (Ω * Nat.choose (Ω - 1) t) := by rw [hchoose_id]
        _ = Ω * (groupMultiplicity 𝒮 T * Nat.choose (Ω - 1) t) := by ring
    obtain ⟨hTsub, hTcard⟩ := (validGroupSet_iff t 𝒦 𝒮).mp hvalid T hT
    have hsum_sdiff : ∑ k' ∈ 𝒦 \ T, userStreamCount 𝒮 k' = (Ω - t - 1) * β := by
      have hcongr : ∑ k' ∈ 𝒦 \ T, userStreamCount 𝒮 k' = ∑ _k' ∈ 𝒦 \ T, β :=
        Finset.sum_congr rfl fun k' hk' ↦ hreg k' (Finset.mem_sdiff.mp hk').1
      rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hTsub, hΩ, hTcard,
        Nat.sub_add_eq]
    have hC1T : (Ω - t - 1) * β + groupMultiplicity 𝒮 T ≤ L := by
      have h := (condC1_iff L 𝒦 𝒮).mp hC1 T hT
      rwa [hsum_sdiff] at h
    calc
      (Ω - t - 1) * β * Nat.choose (Ω - 1) t + β
          ≤ (Ω - t - 1) * β * Nat.choose (Ω - 1) t +
              groupMultiplicity 𝒮 T * Nat.choose (Ω - 1) t := Nat.add_le_add_left hβ_le _
      _ = ((Ω - t - 1) * β + groupMultiplicity 𝒮 T) * Nat.choose (Ω - 1) t := by ring
      _ ≤ L * Nat.choose (Ω - 1) t := Nat.mul_le_mul_right _ hC1T

/-- Real-valued symmetric `C₁` reduction:
`(\Omega - t - 1)\beta + \beta / \binom{\Omega - 1}{t} \le L`. -/
theorem condC1_sym_avg_bound_real {K L t Ω β : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} (hΩ : 𝒦.card = Ω) (htΩ : t + 1 ≤ Ω)
    (hvalid : ValidGroupSet t 𝒦 𝒮) (hreg : ∀ k ∈ 𝒦, userStreamCount 𝒮 k = β)
    (hC1 : CondC1 L 𝒦 𝒮) :
    ((Ω - t - 1 : ℕ) : ℝ) * (β : ℝ) + (β : ℝ) / (Nat.choose (Ω - 1) t : ℝ) ≤ (L : ℝ) := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose (Ω - 1) t : ℝ) := by
    have ht : t ≤ Ω - 1 := by omega
    exact Nat.cast_pos.mpr (Nat.choose_pos ht)
  have hnat := condC1_sym_avg_bound hΩ htΩ hvalid hreg hC1
  have hreal : ((Ω - t - 1 : ℕ) : ℝ) * (β : ℝ) * (Nat.choose (Ω - 1) t : ℝ) + (β : ℝ) ≤
      (L : ℝ) * (Nat.choose (Ω - 1) t : ℝ) := by
    exact_mod_cast hnat
  have hdiv :
      (((Ω - t - 1 : ℕ) : ℝ) * (β : ℝ) * (Nat.choose (Ω - 1) t : ℝ) + (β : ℝ)) /
          (Nat.choose (Ω - 1) t : ℝ) ≤ (L : ℝ) :=
    (div_le_iff₀ hchoose_pos).mpr hreal
  have hne : (Nat.choose (Ω - 1) t : ℝ) ≠ 0 := hchoose_pos.ne'
  calc
    ((Ω - t - 1 : ℕ) : ℝ) * (β : ℝ) + (β : ℝ) / (Nat.choose (Ω - 1) t : ℝ)
        = (((Ω - t - 1 : ℕ) : ℝ) * (β : ℝ) * (Nat.choose (Ω - 1) t : ℝ) + (β : ℝ)) /
            (Nat.choose (Ω - 1) t : ℝ) := by
          rw [add_div, mul_div_cancel_right₀ _ hne]
    _ ≤ (L : ℝ) := hdiv

end Papers.arxiv_2603_06534
