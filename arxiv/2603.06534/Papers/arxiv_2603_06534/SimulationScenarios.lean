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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_06534.LinearDecodability

/-!
# Simulation Regimes: Rx/Tx Scaling, Saturation, Finite-SNR Operating Points, and Table I

This module formalizes the four numerical simulation parameter regimes with `(K, Ω, t) = (20, 4, 2)`
from `Revised_and_Submit_1/SimulationResults.tex` (`arXiv:2603.06534v3`): receive-antenna scaling
and saturation (`Fig. 3(b)`, `(L, t, Ω) = (11, 2, 4)`, `G ∈ {5, 8, 11}`), asymmetric stream
expansion and DoF granularity (`Fig. 3(c)`, `(L, G, t, Ω) = (11, 8, 2, 4)`), regular greedy table
parameters and multiset conservation (`Table I`, `(L, G, Ω, t) = (14, 11, 4, 2)`), and
transmit-antenna scaling (`(G, Ω, t) = (11, 4, 2)`, `L ∈ {8, 11, 14}`).

## Main declarations

- `Papers.«arxiv-2603.06534».sim_fig3b_sat_point`, `feasibleSymBetaSet_11_5_2_4`,
  `feasibleSymBetaSet_11_8_2_4`, `feasibleSymBetaSet_11_11_2_4`, `sim_fig3b_sym_dof_eq`,
  `sim_fig3b_dof_achievable`: receive-side saturation threshold `G_{\mathrm{sat}} = 6`, exact
  symmetric feasible sets `\mathcal{B}_4`, baseline `DoF_ref` sets, and linearly decodable
  asymmetric schedules for `G ∈ {5, 8, 11}` (`Fig. 3(b)`).
- `Papers.«arxiv-2603.06534».sim_11_8_2_4_sym_dof_eq`, `sim_11_8_2_4_dof_achievable`: baseline
  `DoF_ref ∈ {12, 24}` and asymmetric schedules at `(L, G, t, Ω) = (11, 8, 2, 4)` achieving
  `DoF_sch ∈ {15, 18, 21, 27, 30}` while expanding `β_k ∈ {3, 4, 5, 6, 7, 8}` and witnessing
  every newly unlocked value `b ∈ {4, 5, 7, 8}` (`Fig. 3(c)`).
- `Papers.«arxiv-2603.06534».feasibleSymBetaSet_14_11_2_4`, `table1_params_and_feasibility`:
  symmetric baseline set `\mathcal{B}_4 = {3, 6, 9}`, exact minimal-regularity parameters,
  column replication identity, multiset `(B, m, σ)`-regularity (`IsRegularDonorCollection`) and
  conservation, linear decodability of every retained column across all five rows of `Table I`,
  and the nonmonotonicity comparison `δ(12, 2) = 7 < 13 = δ(12, 1)` at `DoF_sch = 42 > 39`.
- `Papers.«arxiv-2603.06534».tx_scaling_dof_achievable`: transmit-side scaling at
  `(K, G, Ω, t) = (20, 11, 4, 2)` achieving `DoF_sch ∈ {24, 33, 42}` for `L ∈ {8, 11, 14}`.

## Source correspondence

Corresponds to `Revised_and_Submit_1/SimulationResults.tex`
(Fig. 3(b) at lines 72–77, Table I at lines 80–101 and 213–236,
Tx-side scaling at lines 279–283, and Fig. 3(c) at lines 342–349),
`Figs/Plot_scal_RX_SM.tex` (lines 205–267), and
`Figs/Plot_1J_Letter_L11_G_8.tex` (`arXiv:2603.06534v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_06534

/-! ### `Fin 20` embedding helpers and generalized `(t, Ω) = (2, 4)` schedule family -/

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
        simp only [Finset.mem_map, Fin.castLEEmb_apply]
        constructor
        · intro hx
          exact ⟨⟨k.1, hk⟩, hx, Fin.ext rfl⟩
        · rintro ⟨x, hx, hxk⟩
          have hval : x = ⟨k.1, hk⟩ := Fin.ext (by simpa using congrArg Fin.val hxk)
          exact hval ▸ hx
      by_cases h : (⟨k.1, hk⟩ : Fin m) ∈ T
      · simp [h, hk_eq.mp h]
      · simp [h, mt hk_eq.mpr h]

private lemma validGroupSet_fin20_of_embed {t m : ℕ} (hm : m ≤ 20)
    {s : Multiset (Finset (Fin m))} (hval : ValidGroupSet t Finset.univ s) :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < m
    ValidGroupSet t 𝒦 (s.map (Finset.map (Fin.castLEEmb hm))) := by
  intro 𝒦
  rw [validGroupSet_iff]
  intro T hT
  rw [Multiset.mem_map] at hT
  rcases hT with ⟨T₀, hT₀, rfl⟩
  have hT₀' := (validGroupSet_iff t Finset.univ s).mp hval T₀ hT₀
  refine ⟨fun k hk ↦ ?_, by rw [Finset.card_map, hT₀'.2]⟩
  rw [Finset.mem_map] at hk
  rcases hk with ⟨x, _, rfl⟩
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
    intro T hT
    rw [Multiset.mem_map] at hT
    rcases hT with ⟨T₀, hT₀, rfl⟩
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
        have hkm : k.1 < m := (Finset.mem_filter.mp hk𝒦).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hx ↦ hknT ?_⟩
        exact Finset.mem_map.mpr ⟨⟨k.1, hkm⟩, hx, Fin.ext rfl⟩
      · intro k₁ _ k₂ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
      · intro x hx
        have hxm : x.1 < 20 := Nat.lt_of_lt_of_le x.2 hm
        refine ⟨⟨x.1, hxm⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, x.2⟩, fun hxm' ↦ ?_⟩, Fin.ext rfl⟩
        rcases Finset.mem_map.mp hxm' with ⟨y, hy, hyx⟩
        have hyx' : y = x := Fin.ext (by simpa using congrArg Fin.val hyx)
        exact (Finset.mem_sdiff.mp hx).2 (hyx' ▸ hy)
      · intro k hk
        have hkm : k.1 < m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2
        exact userStreamCount_fin20_of_embed hm s k hkm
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
  refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k₁ _ k₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
  · intro x _
    exact ⟨⟨x.1, Nat.lt_of_lt_of_le x.2 hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Fin.ext rfl⟩
  · intro k hk
    exact userStreamCount_fin20_of_embed hm s k (Finset.mem_filter.mp hk).2

private def sim4Sched (c₀ c₁ c₂ c₃ : ℕ) : Multiset (Finset (Fin 4)) :=
  Multiset.replicate c₀ {1, 2, 3} + Multiset.replicate c₁ {0, 2, 3} +
    Multiset.replicate c₂ {0, 1, 3} + Multiset.replicate c₃ {0, 1, 2}

private lemma sim4Sched_add (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℕ) :
    sim4Sched a₀ a₁ a₂ a₃ + sim4Sched b₀ b₁ b₂ b₃ =
      sim4Sched (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) := by
  calc
    sim4Sched a₀ a₁ a₂ a₃ + sim4Sched b₀ b₁ b₂ b₃
        = (Multiset.replicate a₀ {1, 2, 3} + Multiset.replicate b₀ {1, 2, 3}) +
            (Multiset.replicate a₁ {0, 2, 3} + Multiset.replicate b₁ {0, 2, 3}) +
            (Multiset.replicate a₂ {0, 1, 3} + Multiset.replicate b₂ {0, 1, 3}) +
            (Multiset.replicate a₃ {0, 1, 2} + Multiset.replicate b₃ {0, 1, 2}) := by
              dsimp only [sim4Sched]
              ac_rfl
    _ = sim4Sched (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) := by
          simp only [← Multiset.replicate_add]
          rfl

private lemma sim4Sched_nsmul (n c₀ c₁ c₂ c₃ : ℕ) :
    n • sim4Sched c₀ c₁ c₂ c₃ = sim4Sched (n * c₀) (n * c₁) (n * c₂) (n * c₃) := by
  induction n with
  | zero => simp [sim4Sched]
  | succ n ih =>
      rw [succ_nsmul, ih, sim4Sched_add, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]

private lemma sim4Sched_card (c₀ c₁ c₂ c₃ : ℕ) :
    (sim4Sched c₀ c₁ c₂ c₃).card = c₀ + c₁ + c₂ + c₃ := by
  simp only [sim4Sched, Multiset.card_add, Multiset.card_replicate]

private lemma sim4Sched_le {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℕ}
    (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) :
    sim4Sched a₀ a₁ a₂ a₃ ≤ sim4Sched b₀ b₁ b₂ b₃ := by
  refine Multiset.le_iff_exists_add.mpr ⟨sim4Sched (b₀ - a₀) (b₁ - a₁) (b₂ - a₂) (b₃ - a₃), ?_⟩
  rw [sim4Sched_add, Nat.add_sub_of_le h₀, Nat.add_sub_of_le h₁, Nat.add_sub_of_le h₂,
    Nat.add_sub_of_le h₃]

private lemma sim4Sched_valid (c₀ c₁ c₂ c₃ : ℕ) :
    ValidGroupSet 2 Finset.univ (sim4Sched c₀ c₁ c₂ c₃) := by
  rw [validGroupSet_iff]
  intro T hT
  simp only [sim4Sched, Multiset.mem_add, Multiset.mem_replicate] at hT
  rcases hT with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> decide

private lemma sim4Sched_counts (c₀ c₁ c₂ c₃ : ℕ) :
    userStreamCount (sim4Sched c₀ c₁ c₂ c₃) 0 = c₁ + c₂ + c₃ ∧
    userStreamCount (sim4Sched c₀ c₁ c₂ c₃) 1 = c₀ + c₂ + c₃ ∧
    userStreamCount (sim4Sched c₀ c₁ c₂ c₃) 2 = c₀ + c₁ + c₃ ∧
    userStreamCount (sim4Sched c₀ c₁ c₂ c₃) 3 = c₀ + c₁ + c₂ ∧
    groupMultiplicity (sim4Sched c₀ c₁ c₂ c₃) {1, 2, 3} = c₀ ∧
    groupMultiplicity (sim4Sched c₀ c₁ c₂ c₃) {0, 2, 3} = c₁ ∧
    groupMultiplicity (sim4Sched c₀ c₁ c₂ c₃) {0, 1, 3} = c₂ ∧
    groupMultiplicity (sim4Sched c₀ c₁ c₂ c₃) {0, 1, 2} = c₃ := by
  have hc : ∀ (T : Finset (Fin 4)) (k : Fin 4) (n : ℕ),
      userStreamCount (Multiset.replicate n T) k = if k ∈ T then n else 0 := by
    intro T k n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Multiset.replicate_succ, userStreamCount_cons, ih]
        split_ifs <;> omega
  have hm : ∀ (T₁ T₂ : Finset (Fin 4)) (n : ℕ),
      groupMultiplicity (Multiset.replicate n T₁) T₂ = if T₁ = T₂ then n else 0 := by
    intro T₁ T₂ n
    rw [groupMultiplicity_def, Multiset.count_replicate]
  simp only [sim4Sched, userStreamCount_add, groupMultiplicity_add, hc, hm]
  have hn00 : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)) := by decide
  have hm01 : (0 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) := by decide
  have hm02 : (0 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) := by decide
  have hm03 : (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) := by decide
  have hm10 : (1 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
  have hn11 : (1 : Fin 4) ∉ ({0, 2, 3} : Finset (Fin 4)) := by decide
  have hm12 : (1 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) := by decide
  have hm13 : (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) := by decide
  have hm20 : (2 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
  have hm21 : (2 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) := by decide
  have hn22 : (2 : Fin 4) ∉ ({0, 1, 3} : Finset (Fin 4)) := by decide
  have hm23 : (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) := by decide
  have hm30 : (3 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
  have hm31 : (3 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) := by decide
  have hm32 : (3 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) := by decide
  have hn33 : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) := by decide
  have h01 : ({1, 2, 3} : Finset (Fin 4)) ≠ {0, 2, 3} := by decide
  have h02 : ({1, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 3} := by decide
  have h03 : ({1, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2} := by decide
  have h12 : ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 3} := by decide
  have h13 : ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2} := by decide
  have h23 : ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 1, 2} := by decide
  simp only [hn00, hm01, hm02, hm03, hm10, hn11, hm12, hm13, hm20, hm21, hn22, hm23,
    hm30, hm31, hm32, hn33, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
    h12.symm, h13.symm, h23.symm, ↓reduceIte]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma sim4Sched_nodup {a₀ a₁ a₂ a₃ : ℕ}
    (h₀ : a₀ ≤ 1) (h₁ : a₁ ≤ 1) (h₂ : a₂ ≤ 1) (h₃ : a₃ ≤ 1) :
    (sim4Sched a₀ a₁ a₂ a₃).Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro T
  by_cases hT : T ∈ sim4Sched a₀ a₁ a₂ a₃
  · obtain ⟨_, _, _, _, m0, m1, m2, m3⟩ := sim4Sched_counts a₀ a₁ a₂ a₃
    rw [groupMultiplicity_def] at m0 m1 m2 m3
    simp only [sim4Sched, Multiset.mem_add, Multiset.mem_replicate] at hT
    rcases hT with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩)
    · rw [m0]; exact h₀
    · rw [m1]; exact h₁
    · rw [m2]; exact h₂
    · rw [m3]; exact h₃
  · simp [Multiset.count_eq_zero.mpr hT]

private lemma fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

private lemma sim4Sched_linear_conds {L G c₀ c₁ c₂ c₃ : ℕ}
    (hcard : c₀ + c₁ + c₂ + c₃ ≤ L)
    (hc0 : c₁ + c₂ + c₃ ≤ G) (hc1 : c₀ + c₂ + c₃ ≤ G)
    (hc2 : c₀ + c₁ + c₃ ≤ G) (hc3 : c₀ + c₁ + c₂ ≤ G) :
    CondC1 L Finset.univ (sim4Sched c₀ c₁ c₂ c₃) ∧
      CondC2 G Finset.univ (sim4Sched c₀ c₁ c₂ c₃) := by
  obtain ⟨u0, u1, u2, u3, m0, m1, m2, m3⟩ := sim4Sched_counts c₀ c₁ c₂ c₃
  refine ⟨?_, ?_⟩
  · rw [condC1_iff]
    intro T hT
    simp only [sim4Sched, Multiset.mem_add, Multiset.mem_replicate] at hT
    rcases hT with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩)
    · have hs : (Finset.univ : Finset (Fin 4)) \ {1, 2, 3} = {0} := by decide
      rw [hs, Finset.sum_singleton, u0, m0]; omega
    · have hs : (Finset.univ : Finset (Fin 4)) \ {0, 2, 3} = {1} := by decide
      rw [hs, Finset.sum_singleton, u1, m1]; omega
    · have hs : (Finset.univ : Finset (Fin 4)) \ {0, 1, 3} = {2} := by decide
      rw [hs, Finset.sum_singleton, u2, m2]; omega
    · have hs : (Finset.univ : Finset (Fin 4)) \ {0, 1, 2} = {3} := by decide
      rw [hs, Finset.sum_singleton, u3, m3]; omega
  · rw [condC2_iff]
    intro k _
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      [rw [u0]; rw [u1]; rw [u2]; rw [u3]] <;> omega

private lemma sim4Sched_asymDoF (c₀ c₁ c₂ c₃ : ℕ) :
    asymDoF Finset.univ (sim4Sched c₀ c₁ c₂ c₃) = 3 * (c₀ + c₁ + c₂ + c₃) := by
  rw [asymDoF_eq_card_mul Finset.univ (sim4Sched_valid c₀ c₁ c₂ c₃), sim4Sched_card]
  ring

private lemma sim4Sched_embed_props (L G c₀ c₁ c₂ c₃ : ℕ)
    (hcard : c₀ + c₁ + c₂ + c₃ ≤ L)
    (hc0 : c₁ + c₂ + c₃ ≤ G) (hc1 : c₀ + c₂ + c₃ ≤ G)
    (hc2 : c₀ + c₁ + c₃ ≤ G) (hc3 : c₀ + c₁ + c₂ ≤ G) :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < 4
    let 𝒮 := (sim4Sched c₀ c₁ c₂ c₃).map (Finset.map (Fin.castLEEmb (by decide : 4 ≤ 20)))
    ValidGroupSet 2 𝒦 𝒮 ∧ CondC1 L 𝒦 𝒮 ∧ CondC2 G 𝒦 𝒮 ∧
      (∀ k ∈ 𝒦,
        (k = 0 ∧ userStreamCount 𝒮 k = c₁ + c₂ + c₃) ∨
        (k = 1 ∧ userStreamCount 𝒮 k = c₀ + c₂ + c₃) ∨
        (k = 2 ∧ userStreamCount 𝒮 k = c₀ + c₁ + c₃) ∨
        (k = 3 ∧ userStreamCount 𝒮 k = c₀ + c₁ + c₂)) ∧
      userStreamCount 𝒮 0 = c₁ + c₂ + c₃ ∧
      userStreamCount 𝒮 1 = c₀ + c₂ + c₃ ∧
      userStreamCount 𝒮 2 = c₀ + c₁ + c₃ ∧
      userStreamCount 𝒮 3 = c₀ + c₁ + c₂ ∧
      asymDoF 𝒦 𝒮 = 3 * (c₀ + c₁ + c₂ + c₃) ∧
      ∃ H : Fin 20 → Matrix (Fin G) (Fin L) ℂ, IsLinearlyDecodable L G 𝒦 𝒮 H := by
  intro 𝒦 𝒮
  let s := sim4Sched c₀ c₁ c₂ c₃
  have hval4 := sim4Sched_valid c₀ c₁ c₂ c₃
  obtain ⟨hC1_4, hC2_4⟩ := sim4Sched_linear_conds hcard hc0 hc1 hc2 hc3
  have hval := validGroupSet_fin20_of_embed (by decide : 4 ≤ 20) hval4
  obtain ⟨hC1, hC2⟩ := condC1_condC2_fin20_of_embed (by decide : 4 ≤ 20) hC1_4 hC2_4
  obtain ⟨u0, u1, u2, u3, _⟩ := sim4Sched_counts c₀ c₁ c₂ c₃
  have hu0 : userStreamCount 𝒮 0 = c₁ + c₂ + c₃ := by
    rw [userStreamCount_fin20_of_embed (by decide : 4 ≤ 20) s 0 (by decide)]
    exact u0
  have hu1 : userStreamCount 𝒮 1 = c₀ + c₂ + c₃ := by
    rw [userStreamCount_fin20_of_embed (by decide : 4 ≤ 20) s 1 (by decide)]
    exact u1
  have hu2 : userStreamCount 𝒮 2 = c₀ + c₁ + c₃ := by
    rw [userStreamCount_fin20_of_embed (by decide : 4 ≤ 20) s 2 (by decide)]
    exact u2
  have hu3 : userStreamCount 𝒮 3 = c₀ + c₁ + c₂ := by
    rw [userStreamCount_fin20_of_embed (by decide : 4 ≤ 20) s 3 (by decide)]
    exact u3
  refine ⟨hval, hC1, hC2, ?_, hu0, hu1, hu2, hu3, ?_,
    linear_decodability_exists_channel 𝒦 𝒮 hval hC1 hC2⟩
  · intro k hk
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
      have hk4 : k.1 < 4 := (Finset.mem_filter.mp hk).2
      fin_cases k <;> simp at hk4 ⊢
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, hu0⟩
    · exact Or.inr (Or.inl ⟨rfl, hu1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hu2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hu3⟩))
  · rw [asymDoF_fin20_of_embed (by decide : 4 ≤ 20), sim4Sched_asymDoF]

private lemma sim4Sched_lift (L G c₀ c₁ c₂ c₃ : ℕ) (S : Finset ℕ)
    (hcard : c₀ + c₁ + c₂ + c₃ ≤ L)
    (hc0 : c₁ + c₂ + c₃ ≤ G) (hc1 : c₀ + c₂ + c₃ ≤ G)
    (hc2 : c₀ + c₁ + c₃ ≤ G) (hc3 : c₀ + c₁ + c₂ ≤ G)
    (hm0 : c₁ + c₂ + c₃ ∈ S) (hm1 : c₀ + c₂ + c₃ ∈ S)
    (hm2 : c₀ + c₁ + c₃ ∈ S) (hm3 : c₀ + c₁ + c₂ ∈ S)
    {d : ℕ} (hd : 3 * (c₀ + c₁ + c₂ + c₃) = d) :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < 4
    ∃ 𝒮 : Multiset (Finset (Fin 20)),
      ValidGroupSet 2 𝒦 𝒮 ∧ CondC1 L 𝒦 𝒮 ∧ CondC2 G 𝒦 𝒮 ∧
      (∀ k ∈ 𝒦, userStreamCount 𝒮 k ∈ S) ∧
      asymDoF 𝒦 𝒮 = d ∧
      ∃ H : Fin 20 → Matrix (Fin G) (Fin L) ℂ, IsLinearlyDecodable L G 𝒦 𝒮 H := by
  intro 𝒦
  obtain ⟨hval, hC1, hC2, hcases, _, _, _, _, hdof, hlin⟩ :=
    sim4Sched_embed_props L G c₀ c₁ c₂ c₃ hcard hc0 hc1 hc2 hc3
  refine ⟨_, hval, hC1, hC2, ?_, hdof.trans hd, hlin⟩
  intro k hk
  rcases hcases k hk with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption

private lemma sim4Sched_lift_bounds (L G c₀ c₁ c₂ c₃ : ℕ)
    (hbounds :
      c₀ + c₁ + c₂ + c₃ ≤ L ∧
      1 ≤ c₁ + c₂ + c₃ ∧ c₁ + c₂ + c₃ ≤ G ∧
      1 ≤ c₀ + c₂ + c₃ ∧ c₀ + c₂ + c₃ ≤ G ∧
      1 ≤ c₀ + c₁ + c₃ ∧ c₀ + c₁ + c₃ ≤ G ∧
      1 ≤ c₀ + c₁ + c₂ ∧ c₀ + c₁ + c₂ ≤ G)
    {d : ℕ} (hd : 3 * (c₀ + c₁ + c₂ + c₃) = d) :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < 4
    ∃ 𝒮 : Multiset (Finset (Fin 20)),
      ValidGroupSet 2 𝒦 𝒮 ∧ CondC1 L 𝒦 𝒮 ∧ CondC2 G 𝒦 𝒮 ∧
      (∀ k ∈ 𝒦, 1 ≤ userStreamCount 𝒮 k ∧ userStreamCount 𝒮 k ≤ G) ∧
      asymDoF 𝒦 𝒮 = d ∧
      ∃ H : Fin 20 → Matrix (Fin G) (Fin L) ℂ, IsLinearlyDecodable L G 𝒦 𝒮 H := by
  intro 𝒦
  rcases hbounds with ⟨hcard, hl0, hc0, hl1, hc1, hl2, hc2, hl3, hc3⟩
  obtain ⟨hval, hC1, hC2, hcases, _, _, _, _, hdof, hlin⟩ :=
    sim4Sched_embed_props L G c₀ c₁ c₂ c₃ hcard hc0 hc1 hc2 hc3
  refine ⟨_, hval, hC1, hC2, ?_, hdof.trans hd, hlin⟩
  intro k hk
  rcases hcases k hk with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega

/-! ### Fig. 3(b): Rx-antenna scaling and saturation (`(L, t, Ω) = (11, 2, 4)`) -/

private lemma feasibleSymBetaSet_11_6_2_4 : feasibleSymBetaSet 11 6 2 4 = {3, 6} := by
  ext b
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, mem_feasibleSymBetaSet_iff]
  have hB : symBetaHat 2 4 = 3 := by rw [symBetaHat_def]; decide
  have hS : symSHat 2 4 = 1 := by rw [symSHat_def, symBHat_def]; decide
  rw [hB, hS]
  constructor
  · rintro ⟨η, hη, rfl, hL, hG⟩
    have hη12 : η = 1 ∨ η = 2 := by omega
    rcases hη12 with rfl | rfl <;> [left; right] <;> rfl
  · rintro (rfl | rfl)
    · exact ⟨1, by omega, by omega, by omega, by omega⟩
    · exact ⟨2, by omega, by omega, by omega, by omega⟩

/-- Saturation point for `(L, t, Ω) = (11, 2, 4)` (`SimulationResults.tex:72–77`):
`\hat{\beta} = 3`, `\lfloor \eta_{\mathrm{Tx}} \rfloor = 2`, and `G_{\mathrm{sat}} = 6`, beyond
which `\mathcal{B}_{\Omega=4}` stabilizes at `{3, 6}` for every `G ≥ 6`. -/
theorem sim_fig3b_sat_point :
    symBetaHat 2 4 = 3 ∧ symEtaTxFloor 11 2 4 = 2 ∧ symSatRxAntennas 11 2 4 = 6 ∧
      ∀ G : ℕ, 6 ≤ G → feasibleSymBetaSet 11 G 2 4 = {3, 6} := by
  have hBeta : symBetaHat 2 4 = 3 := by rw [symBetaHat_def]; decide
  have hS : symSHat 2 4 = 1 := by rw [symSHat_def, symBHat_def]; decide
  have hEta : symEtaTxFloor 11 2 4 = 2 := by
    rw [symEtaTxFloor_def, hBeta, hS]
  have hSat : symSatRxAntennas 11 2 4 = 6 := by
    rw [symSatRxAntennas_def, hBeta, hEta]
  refine ⟨hBeta, hEta, hSat, fun G hG ↦ ?_⟩
  have hGsat : symSatRxAntennas 11 2 4 ≤ G := hSat.symm ▸ hG
  rw [feasibleSymBetaSet_eq_of_ge_sat hGsat, hSat, feasibleSymBetaSet_11_6_2_4]

/-- Exact symmetric feasible stream set `\mathcal{B}_{\Omega=4} = \{3\}` for
`(L, G, t) = (11, 5, 2)` (`Fig. 3(b)`). -/
theorem feasibleSymBetaSet_11_5_2_4 : feasibleSymBetaSet 11 5 2 4 = {3} := by
  ext b
  rw [Set.mem_singleton_iff, mem_feasibleSymBetaSet_iff]
  have hB : symBetaHat 2 4 = 3 := by rw [symBetaHat_def]; decide
  have hS : symSHat 2 4 = 1 := by rw [symSHat_def, symBHat_def]; decide
  rw [hB, hS]
  constructor
  · rintro ⟨η, hη, rfl, _, hG⟩
    have : η = 1 := by omega
    subst this
    rfl
  · rintro rfl
    exact ⟨1, by omega, by omega, by omega, by omega⟩

/-- Exact symmetric feasible stream set `\mathcal{B}_{\Omega=4} = \{3, 6\}` for
`(L, G, t) = (11, 8, 2)` (`Fig. 3(b)` and `Fig. 3(c)`). -/
theorem feasibleSymBetaSet_11_8_2_4 : feasibleSymBetaSet 11 8 2 4 = {3, 6} :=
  sim_fig3b_sat_point.2.2.2 8 (by omega)

/-- Exact symmetric feasible stream set `\mathcal{B}_{\Omega=4} = \{3, 6\}` for
`(L, G, t) = (11, 11, 2)` (`Fig. 3(b)`). -/
theorem feasibleSymBetaSet_11_11_2_4 : feasibleSymBetaSet 11 11 2 4 = {3, 6} :=
  sim_fig3b_sat_point.2.2.2 11 (by omega)

/-- Exact symmetric baseline `DoF_ref` sets `{12}`, `{12, 24}`, and `{12, 24}` across
`G ∈ {5, 8, 11}` for `(L, t, Ω) = (11, 2, 4)` (`Fig. 3(b)`, `Figs/Plot_scal_RX_SM.tex:231–256`). -/
theorem sim_fig3b_sym_dof_eq :
    {d : ℕ | ∃ β ∈ feasibleSymBetaSet 11 5 2 4, d = 4 * β} = {12} ∧
      {d : ℕ | ∃ β ∈ feasibleSymBetaSet 11 8 2 4, d = 4 * β} = {12, 24} ∧
      {d : ℕ | ∃ β ∈ feasibleSymBetaSet 11 11 2 4, d = 4 * β} = {12, 24} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [feasibleSymBetaSet_11_5_2_4]
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨β, rfl, rfl⟩; simp
    · rintro rfl; exact ⟨3, rfl, rfl⟩
  · rw [feasibleSymBetaSet_11_8_2_4]
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨β, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl) <;> [exact ⟨3, by simp⟩; exact ⟨6, by simp⟩]
  · rw [feasibleSymBetaSet_11_11_2_4]
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨β, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl) <;> [exact ⟨3, by simp⟩; exact ⟨6, by simp⟩]

/-- `Fig. 3(b)` (`Figs/Plot_scal_RX_SM.tex:205–267`): For `(K, L, t, Ω) = (20, 11, 2, 4)`,
asymmetric scheduling achieves linearly decodable operating points with `1 ≤ β_k ≤ G` across
`DoF_sch ∈ {12, 15, 18}` at `G = 5`, `{12, 15, 18, 21, 24, 27, 30}` at `G = 8`, and
`{12, 15, 18, 21, 24, 27, 30, 33}` at `G = 11`. -/
theorem sim_fig3b_dof_achievable :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < 4
    𝒦.card = 4 ∧
    (∀ d ∈ ({12, 15, 18} : Finset ℕ),
      ∃ 𝒮 : Multiset (Finset (Fin 20)),
        ValidGroupSet 2 𝒦 𝒮 ∧ CondC1 11 𝒦 𝒮 ∧ CondC2 5 𝒦 𝒮 ∧
        (∀ k ∈ 𝒦, 1 ≤ userStreamCount 𝒮 k ∧ userStreamCount 𝒮 k ≤ 5) ∧
        asymDoF 𝒦 𝒮 = d ∧
        ∃ H : Fin 20 → Matrix (Fin 5) (Fin 11) ℂ, IsLinearlyDecodable 11 5 𝒦 𝒮 H) ∧
    (∀ d ∈ ({12, 15, 18, 21, 24, 27, 30} : Finset ℕ),
      ∃ 𝒮 : Multiset (Finset (Fin 20)),
        ValidGroupSet 2 𝒦 𝒮 ∧ CondC1 11 𝒦 𝒮 ∧ CondC2 8 𝒦 𝒮 ∧
        (∀ k ∈ 𝒦, 1 ≤ userStreamCount 𝒮 k ∧ userStreamCount 𝒮 k ≤ 8) ∧
        asymDoF 𝒦 𝒮 = d ∧
        ∃ H : Fin 20 → Matrix (Fin 8) (Fin 11) ℂ, IsLinearlyDecodable 11 8 𝒦 𝒮 H) ∧
    (∀ d ∈ ({12, 15, 18, 21, 24, 27, 30, 33} : Finset ℕ),
      ∃ 𝒮 : Multiset (Finset (Fin 20)),
        ValidGroupSet 2 𝒦 𝒮 ∧ CondC1 11 𝒦 𝒮 ∧ CondC2 11 𝒦 𝒮 ∧
        (∀ k ∈ 𝒦, 1 ≤ userStreamCount 𝒮 k ∧ userStreamCount 𝒮 k ≤ 11) ∧
        asymDoF 𝒦 𝒮 = d ∧
        ∃ H : Fin 20 → Matrix (Fin 11) (Fin 11) ℂ, IsLinearlyDecodable 11 11 𝒦 𝒮 H) := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact sim4Sched_lift_bounds 11 5 1 1 1 1 (by decide) rfl
    · exact sim4Sched_lift_bounds 11 5 2 1 1 1 (by decide) rfl
    · exact sim4Sched_lift_bounds 11 5 2 2 1 1 (by decide) rfl
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sim4Sched_lift_bounds 11 8 1 1 1 1 (by decide) rfl
    · exact sim4Sched_lift_bounds 11 8 2 1 1 1 (by decide) rfl
    · exact sim4Sched_lift_bounds 11 8 2 2 1 1 (by decide) rfl
    · exact sim4Sched_lift_bounds 11 8 2 2 2 1 (by decide) rfl
    · exact sim4Sched_lift_bounds 11 8 2 2 2 2 (by decide) rfl
    · exact sim4Sched_lift_bounds 11 8 3 2 2 2 (by decide) rfl
    · exact sim4Sched_lift_bounds 11 8 3 3 2 2 (by decide) rfl
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sim4Sched_lift_bounds 11 11 1 1 1 1 (by decide) rfl
    · exact sim4Sched_lift_bounds 11 11 2 1 1 1 (by decide) rfl
    · exact sim4Sched_lift_bounds 11 11 2 2 1 1 (by decide) rfl
    · exact sim4Sched_lift_bounds 11 11 2 2 2 1 (by decide) rfl
    · exact sim4Sched_lift_bounds 11 11 2 2 2 2 (by decide) rfl
    · exact sim4Sched_lift_bounds 11 11 3 2 2 2 (by decide) rfl
    · exact sim4Sched_lift_bounds 11 11 3 3 2 2 (by decide) rfl
    · exact sim4Sched_lift_bounds 11 11 3 3 3 2 (by decide) rfl

/-! ### Fig. 3(c): `(L, G, t) = (11, 8, 2)`, `Ω = 4` (`SimulationResults.tex:342–349`) -/

/-- Exact symmetric baseline `DoF_ref` set `{12, 24}` at `Ω = 4` for
`(L, G, t) = (11, 8, 2)` (`Fig. 3(c)`, `SimulationResults.tex:342–346`). -/
theorem sim_11_8_2_4_sym_dof_eq :
    {d : ℕ | ∃ β ∈ feasibleSymBetaSet 11 8 2 4, d = 4 * β} = {12, 24} :=
  sim_fig3b_sym_dof_eq.2.1

/-- `Fig. 3(c)` (`SimulationResults.tex:342–349`, `Figs/Plot_1J_Letter_L11_G_8.tex`):
For `(K, L, G, t, Ω) = (20, 11, 8, 2, 4)`, asymmetric scheduling achieves every plotted
`DoF_sch ∈ {15, 18, 21, 27, 30}` with per-user stream counts in `{3, 4, 5, 6, 7, 8}` (expanding
`\mathcal{B}_4 = {3, 6}` by `{4, 5, 7, 8}`), and every newly unlocked stream count
`b ∈ {4, 5, 7, 8}` is attained by some user across these schedules. -/
theorem sim_11_8_2_4_dof_achievable :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < 4
    𝒦.card = 4 ∧
    (∀ d ∈ ({15, 18, 21, 27, 30} : Finset ℕ),
      ∃ 𝒮 : Multiset (Finset (Fin 20)),
        ValidGroupSet 2 𝒦 𝒮 ∧ CondC1 11 𝒦 𝒮 ∧ CondC2 8 𝒦 𝒮 ∧
        (∀ k ∈ 𝒦, userStreamCount 𝒮 k ∈ ({3, 4, 5, 6, 7, 8} : Finset ℕ)) ∧
        asymDoF 𝒦 𝒮 = d ∧
        ∃ H : Fin 20 → Matrix (Fin 8) (Fin 11) ℂ, IsLinearlyDecodable 11 8 𝒦 𝒮 H) ∧
    (∀ b ∈ ({4, 5, 7, 8} : Finset ℕ),
      ∃ d ∈ ({15, 18, 21, 27, 30} : Finset ℕ),
      ∃ 𝒮 : Multiset (Finset (Fin 20)),
        ValidGroupSet 2 𝒦 𝒮 ∧ CondC1 11 𝒦 𝒮 ∧ CondC2 8 𝒦 𝒮 ∧
        (∀ k ∈ 𝒦, userStreamCount 𝒮 k ∈ ({3, 4, 5, 6, 7, 8} : Finset ℕ)) ∧
        asymDoF 𝒦 𝒮 = d ∧
        (∃ k ∈ 𝒦, userStreamCount 𝒮 k = b) ∧
        ∃ H : Fin 20 → Matrix (Fin 8) (Fin 11) ℂ, IsLinearlyDecodable 11 8 𝒦 𝒮 H) := by
  dsimp only
  refine ⟨by decide, ?_, ?_⟩
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact sim4Sched_lift 11 8 2 1 1 1 ({3, 4, 5, 6, 7, 8} : Finset ℕ) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl
    · exact sim4Sched_lift 11 8 2 2 1 1 ({3, 4, 5, 6, 7, 8} : Finset ℕ) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl
    · exact sim4Sched_lift 11 8 2 2 2 1 ({3, 4, 5, 6, 7, 8} : Finset ℕ) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl
    · exact sim4Sched_lift 11 8 3 2 2 2 ({3, 4, 5, 6, 7, 8} : Finset ℕ) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl
    · exact sim4Sched_lift 11 8 3 3 2 2 ({3, 4, 5, 6, 7, 8} : Finset ℕ) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · obtain ⟨hval, hC1, hC2, hcases, _, hu1, _, _, hdof, hlin⟩ :=
        sim4Sched_embed_props 11 8 2 1 1 1 (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨15, by decide, _, hval, hC1, hC2, ?_, hdof, ⟨1, by decide, hu1⟩, hlin⟩
      intro k hk
      rcases hcases k hk with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide
    · obtain ⟨hval, hC1, hC2, hcases, _, _, hu2, _, hdof, hlin⟩ :=
        sim4Sched_embed_props 11 8 2 2 1 1 (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨18, by decide, _, hval, hC1, hC2, ?_, hdof, ⟨2, by decide, hu2⟩, hlin⟩
      intro k hk
      rcases hcases k hk with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide
    · obtain ⟨hval, hC1, hC2, hcases, _, hu1, _, _, hdof, hlin⟩ :=
        sim4Sched_embed_props 11 8 3 2 2 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨27, by decide, _, hval, hC1, hC2, ?_, hdof, ⟨1, by decide, hu1⟩, hlin⟩
      intro k hk
      rcases hcases k hk with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide
    · obtain ⟨hval, hC1, hC2, hcases, _, _, hu2, _, hdof, hlin⟩ :=
        sim4Sched_embed_props 11 8 3 3 2 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨30, by decide, _, hval, hC1, hC2, ?_, hdof, ⟨2, by decide, hu2⟩, hlin⟩
      intro k hk
      rcases hcases k hk with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide

/-! ### Table I: Greedy construction parameters and feasibility (`(L, G, Ω, t) = (14, 11, 4, 2)`) -/

/-- Exact symmetric feasible stream set `\mathcal{B}_{\Omega=4} = \{3, 6, 9\}` (`η ∈ {1, 2, 3}`)
for `(L, G, t) = (14, 11, 2)` (`Table I`). -/
theorem feasibleSymBetaSet_14_11_2_4 : feasibleSymBetaSet 14 11 2 4 = {3, 6, 9} := by
  ext b
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_feasibleSymBetaSet_iff]
  have hB : symBetaHat 2 4 = 3 := by rw [symBetaHat_def]; decide
  have hS : symSHat 2 4 = 1 := by rw [symSHat_def, symBHat_def]; decide
  rw [hB, hS]
  constructor
  · rintro ⟨η, hη, rfl, hL, hG⟩
    have hη13 : η = 1 ∨ η = 2 ∨ η = 3 := by omega
    rcases hη13 with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by omega, by omega, by omega, by omega⟩
    · exact ⟨2, by omega, by omega, by omega, by omega⟩
    · exact ⟨3, by omega, by omega, by omega, by omega⟩

private lemma list_sum_map_add_const {α : Type*} [AddCommMonoid α] (b : α) (l : List α) :
    (l.map fun x ↦ b + x).sum = l.length • b + l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, add_smul, one_smul]
      ac_rfl

private lemma list_sum_map_sim4Sched (qs : List (ℕ × ℕ × ℕ × ℕ)) :
    (qs.map fun p ↦ sim4Sched p.1 p.2.1 p.2.2.1 p.2.2.2).sum =
      sim4Sched (qs.map fun p ↦ p.1).sum (qs.map fun p ↦ p.2.1).sum
        (qs.map fun p ↦ p.2.2.1).sum (qs.map fun p ↦ p.2.2.2).sum := by
  induction qs with
  | nil => simp [sim4Sched]
  | cons p qs ih =>
      simp only [List.map_cons, List.sum_cons, ih, sim4Sched_add]

private lemma multiset_map_sum {α β : Type*} (f : α → β) (l : List (Multiset α)) :
    (l.map (Multiset.map f)).sum = (l.sum).map f := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Multiset.map_add]

private lemma multiset_map_le_map {α β : Type*} (f : α → β) {s₁ s₂ : Multiset α}
    (h : s₁ ≤ s₂) : s₁.map f ≤ s₂.map f := by
  obtain ⟨r, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.map_add]
  exact Multiset.le_iff_exists_add.mpr ⟨r.map f, rfl⟩

private lemma list_adds_isRegularDonorCollection {K B m σ : ℕ}
    {base : Multiset (Finset (Fin K))} {adds : List (Multiset (Finset (Fin K)))}
    (hbase_card : base.card = B)
    (hadds_ok : ∀ add ∈ adds, add.card = m ∧ add.Nodup ∧ add ≤ base)
    (hadds_sum : adds.sum = σ • base) :
    IsRegularDonorCollection B m σ base (adds.map Multiset.toFinset : Multiset _) := by
  rw [isRegularDonorCollection_iff]
  refine ⟨hbase_card, ?_, ?_⟩
  · intro A hA
    rw [Multiset.mem_coe, List.mem_map] at hA
    rcases hA with ⟨add, hadd, rfl⟩
    obtain ⟨hcard, hnodup, hle⟩ := hadds_ok add hadd
    refine ⟨fun T hT ↦ Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hT), ?_⟩
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
  · intro T _
    have hcount_filter : ∀ l : List (Multiset (Finset (Fin K))),
        (∀ add ∈ l, add.Nodup) →
        ((Multiset.ofList (l.map Multiset.toFinset)).filter fun A ↦ T ∈ A).card =
          l.sum.count T := by
      intro l hl
      induction l with
      | nil => simp
      | cons add rest ih =>
          have hnodup : add.Nodup := hl add (by simp)
          have hrest : ∀ x ∈ rest, x.Nodup := fun x hx ↦ hl x (by simp [hx])
          change ((add.toFinset ::ₘ Multiset.ofList (rest.map Multiset.toFinset)).filter
            fun A ↦ T ∈ A).card = (add + rest.sum).count T
          rw [Multiset.count_add, ← ih hrest]
          by_cases hT : T ∈ add
          · have hTf : T ∈ add.toFinset := Multiset.mem_toFinset.mpr hT
            rw [Multiset.filter_cons_of_pos (s := Multiset.ofList (rest.map Multiset.toFinset)) hTf,
              Multiset.card_cons, Multiset.count_eq_one_of_mem hnodup hT, add_comm]
          · have hTf : T ∉ add.toFinset := by rwa [Multiset.mem_toFinset]
            rw [Multiset.filter_cons_of_neg (s := Multiset.ofList (rest.map Multiset.toFinset)) hTf,
              Multiset.count_eq_zero.mpr hT, zero_add]
    exact (hcount_filter adds fun add hadd ↦ (hadds_ok add hadd).2.1).trans
      (by rw [hadds_sum, Multiset.count_nsmul])

private lemma sim4_table1_row_lift (η m d σ δ dof : ℕ) (ps : List (ℕ × ℕ × ℕ × ℕ))
    (hlen : ps.length = d) (hδ : d + σ = δ)
    (h4 : 4 * η + m ≤ 14) (h3 : 3 * η + m ≤ 11) (hdof : 3 * (4 * η + m) = dof)
    (hp_ok : ∀ p ∈ ps,
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = m ∧
      p.1 ≤ 1 ∧ p.2.1 ≤ 1 ∧ p.2.2.1 ≤ 1 ∧ p.2.2.2 ≤ 1 ∧
      p.1 ≤ η ∧ p.2.1 ≤ η ∧ p.2.2.1 ≤ η ∧ p.2.2.2 ≤ η)
    (hsum_eq :
      (ps.map fun p ↦ p.1).sum = σ * η ∧ (ps.map fun p ↦ p.2.1).sum = σ * η ∧
      (ps.map fun p ↦ p.2.2.1).sum = σ * η ∧ (ps.map fun p ↦ p.2.2.2).sum = σ * η) :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < 4
    let B := η * symBHat 2 4
    ∃ (base : Multiset (Finset (Fin 20))) (adds : List (Multiset (Finset (Fin 20)))),
      ValidGroupSet 2 𝒦 base ∧ base.card = B ∧
      (∀ k ∈ 𝒦, userStreamCount base k = η * symBetaHat 2 4) ∧
      CondC1 14 𝒦 base ∧ CondC2 11 𝒦 base ∧
      adds.length = d ∧
      (∀ add ∈ adds, ValidGroupSet 2 𝒦 add ∧ add.card = m ∧ add.Nodup ∧ add ≤ base) ∧
      adds.sum = σ • base ∧
      (adds.map fun add ↦ base + add).sum = δ • base ∧
      IsRegularDonorCollection B m σ base (adds.map Multiset.toFinset : Multiset _) ∧
      ∀ add ∈ adds,
        ValidGroupSet 2 𝒦 (base + add) ∧
        (base + add).card = B + m ∧
        CondC1 14 𝒦 (base + add) ∧ CondC2 11 𝒦 (base + add) ∧
        asymDoF 𝒦 (base + add) = dof ∧
        ∃ H : Fin 20 → Matrix (Fin 11) (Fin 14) ℂ,
          IsLinearlyDecodable 14 11 𝒦 (base + add) H := by
  intro 𝒦 B
  have hBH : symBHat 2 4 = 4 := by rw [symBHat_def]; decide
  have hBeta : symBetaHat 2 4 = 3 := by rw [symBetaHat_def]; decide
  let emb := Finset.map (Fin.castLEEmb (by decide : 4 ≤ 20))
  have hemb_inj : Function.Injective emb :=
    Finset.map_injective (Fin.castLEEmb (by decide : 4 ≤ 20))
  let base4 := sim4Sched η η η η
  let adds4 := ps.map fun p ↦ sim4Sched p.1 p.2.1 p.2.2.1 p.2.2.2
  let base := base4.map emb
  let adds := adds4.map (Multiset.map emb)
  obtain ⟨hval_b, hC1_b, hC2_b, hcases_b, _, _, _, _, _, _⟩ :=
    sim4Sched_embed_props 14 11 η η η η (by omega) (by omega) (by omega) (by omega) (by omega)
  have hadds_len : adds.length = d := by simp [adds, adds4, hlen]
  have hsum4 : adds4.sum = σ • base4 := by
    dsimp only [adds4, base4]
    rw [list_sum_map_sim4Sched, hsum_eq.1, hsum_eq.2.1, hsum_eq.2.2.1, hsum_eq.2.2.2,
      ← sim4Sched_nsmul]
  have hadds_sum : adds.sum = σ • base := by
    dsimp only [adds, base]
    rw [multiset_map_sum, hsum4, Multiset.map_nsmul]
  have htot_sum : (adds.map fun add ↦ base + add).sum = δ • base := by
    rw [list_sum_map_add_const, hadds_len, hadds_sum, ← add_smul, hδ]
  have hbase_card : base.card = B := by
    dsimp only [base, base4, B]
    rw [Multiset.card_map, sim4Sched_card, hBH]
    ring
  have hadds_ok :
      ∀ add ∈ adds, ValidGroupSet 2 𝒦 add ∧ add.card = m ∧ add.Nodup ∧ add ≤ base := by
    intro add hadd
    rw [List.mem_map] at hadd
    rcases hadd with ⟨add4, hadd4, rfl⟩
    rw [List.mem_map] at hadd4
    rcases hadd4 with ⟨p, hp_mem, rfl⟩
    obtain ⟨hm_p, h01, h11, h21, h31, h0η, h1η, h2η, h3η⟩ := hp_ok p hp_mem
    have hval_a :
        ValidGroupSet 2 𝒦 ((sim4Sched p.1 p.2.1 p.2.2.1 p.2.2.2).map emb) :=
      validGroupSet_fin20_of_embed (by decide : 4 ≤ 20) (sim4Sched_valid p.1 p.2.1 p.2.2.1 p.2.2.2)
    refine ⟨hval_a, ?_, ?_, multiset_map_le_map emb (sim4Sched_le h0η h1η h2η h3η)⟩
    · rw [Multiset.card_map, sim4Sched_card, hm_p]
    · exact (sim4Sched_nodup h01 h11 h21 h31).map hemb_inj
  have hreg : IsRegularDonorCollection B m σ base (adds.map Multiset.toFinset : Multiset _) :=
    list_adds_isRegularDonorCollection hbase_card (fun add hadd ↦ (hadds_ok add hadd).2) hadds_sum
  refine ⟨base, adds, hval_b, hbase_card, ?_, hC1_b, hC2_b, hadds_len, hadds_ok, hadds_sum,
    htot_sum, hreg, ?_⟩
  · intro k hk
    rw [hBeta]
    rcases hcases_b k hk with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> ring
  · intro add hadd
    rw [List.mem_map] at hadd
    rcases hadd with ⟨add4, hadd4, rfl⟩
    rw [List.mem_map] at hadd4
    rcases hadd4 with ⟨p, hp_mem, rfl⟩
    obtain ⟨hm_p, _, _, _, _, _, _, _, _⟩ := hp_ok p hp_mem
    have hadd_eq : base + (sim4Sched p.1 p.2.1 p.2.2.1 p.2.2.2).map emb =
        (sim4Sched (η + p.1) (η + p.2.1) (η + p.2.2.1) (η + p.2.2.2)).map emb := by
      dsimp only [base, base4]
      rw [← Multiset.map_add, sim4Sched_add]
    rw [hadd_eq]
    obtain ⟨hval_c, hC1_c, hC2_c, _, _, _, _, _, hdof_c, hlin_c⟩ :=
      sim4Sched_embed_props 14 11 (η + p.1) (η + p.2.1) (η + p.2.2.1) (η + p.2.2.2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨hval_c, ?_, hC1_c, hC2_c, ?_, hlin_c⟩
    · dsimp only [B]
      rw [Multiset.card_map, sim4Sched_card, hBH]
      omega
    · rw [hdof_c]
      omega

/-- Table I (`SimulationResults.tex:80–101, 213–236`):
For `(L, G, Ω, t) = (14, 11, 4, 2)` (`\hat{B} = 4, \hat{\beta} = 3, \hat{S} = 1`), all five
rows `(η, m, d, σ, δ, DoF_sch)` satisfy the exact minimal-regularity formulas, the column
replication identity, multiset `(B, m, σ)`-regularity (`IsRegularDonorCollection`) and
conservation across all `d` retained columns, and `C₁(14)`–`C₂(11)` linear decodability on every
retained column, while illustrating subpacketization nonmonotonicity `δ(12, 2) = 7 < 13 = δ(12, 1)`
at `DoF_sch = 42 > 39`. -/
theorem table1_params_and_feasibility :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < 4
    𝒦.card = 4 ∧
    symBHat 2 4 = 4 ∧ symBetaHat 2 4 = 3 ∧ symSHat 2 4 = 1 ∧
    (∀ row ∈ ([(1, 4, 1, 1, 2, 24), (2, 2, 4, 1, 5, 30), (2, 3, 8, 3, 11, 33),
        (3, 1, 12, 1, 13, 39), (3, 2, 6, 1, 7, 42)] :
          List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
      let (η, m, d, σ, δ, dof) := row
      let B := η * symBHat 2 4
      let S := symSHat 2 4
      minRegularD B m = d ∧ minRegularSigma B m = σ ∧ minRegularDelta B m = δ ∧
      colReplicationRel m δ (d * S) B S ∧
      ∃ (base : Multiset (Finset (Fin 20))) (adds : List (Multiset (Finset (Fin 20)))),
        ValidGroupSet 2 𝒦 base ∧ base.card = B ∧
        (∀ k ∈ 𝒦, userStreamCount base k = η * symBetaHat 2 4) ∧
        CondC1 14 𝒦 base ∧ CondC2 11 𝒦 base ∧
        adds.length = d ∧
        (∀ add ∈ adds, ValidGroupSet 2 𝒦 add ∧ add.card = m ∧ add.Nodup ∧ add ≤ base) ∧
        adds.sum = σ • base ∧
        (adds.map fun add ↦ base + add).sum = δ • base ∧
        IsRegularDonorCollection B m σ base (adds.map Multiset.toFinset : Multiset _) ∧
        ∀ add ∈ adds,
          ValidGroupSet 2 𝒦 (base + add) ∧
          (base + add).card = B + m ∧
          CondC1 14 𝒦 (base + add) ∧ CondC2 11 𝒦 (base + add) ∧
          asymDoF 𝒦 (base + add) = dof ∧
          ∃ H : Fin 20 → Matrix (Fin 11) (Fin 14) ℂ,
            IsLinearlyDecodable 14 11 𝒦 (base + add) H) ∧
    minRegularDelta 12 2 = 7 ∧ minRegularDelta 12 1 = 13 ∧
    minRegularDelta 12 2 < minRegularDelta 12 1 ∧
    12 * 3 + 1 * 3 = 39 ∧ 12 * 3 + 2 * 3 = 42 ∧ (39 : ℕ) < 42 := by
  dsimp only
  have hBH : symBHat 2 4 = 4 := by rw [symBHat_def]; decide
  have hBeta : symBetaHat 2 4 = 3 := by rw [symBetaHat_def]; decide
  have hSH : symSHat 2 4 = 1 := by rw [symSHat_def, hBH]; decide
  refine ⟨by decide, hBH, hBeta, hSH, ?_, by rw [minRegularDelta_def]; decide,
    by rw [minRegularDelta_def]; decide, ?_, by omega, by omega, by omega⟩
  · intro row hrow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl
    · dsimp only
      rw [hBH, hSH]
      refine ⟨by rw [minRegularD_def]; decide, by rw [minRegularSigma_def]; decide,
        by rw [minRegularDelta_def]; decide,
        by rw [colReplicationRel_iff]; exact ⟨by decide, by decide⟩, ?_⟩
      simpa only [hBH] using sim4_table1_row_lift 1 4 1 1 2 24 [(1, 1, 1, 1)]
        (by decide) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
    · dsimp only
      rw [hBH, hSH]
      refine ⟨by rw [minRegularD_def]; decide, by rw [minRegularSigma_def]; decide,
        by rw [minRegularDelta_def]; decide,
        by rw [colReplicationRel_iff]; exact ⟨by decide, by decide⟩, ?_⟩
      simpa only [hBH] using sim4_table1_row_lift 2 2 4 1 5 30
        [(1, 1, 0, 0), (0, 1, 1, 0), (0, 0, 1, 1), (1, 0, 0, 1)]
        (by decide) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
    · dsimp only
      rw [hBH, hSH]
      refine ⟨by rw [minRegularD_def]; decide, by rw [minRegularSigma_def]; decide,
        by rw [minRegularDelta_def]; decide,
        by rw [colReplicationRel_iff]; exact ⟨by decide, by decide⟩, ?_⟩
      simpa only [hBH] using sim4_table1_row_lift 2 3 8 3 11 33
        [(1, 1, 1, 0), (1, 1, 1, 0), (1, 1, 0, 1), (1, 1, 0, 1),
         (1, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (0, 1, 1, 1)]
        (by decide) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
    · dsimp only
      rw [hBH, hSH]
      refine ⟨by rw [minRegularD_def]; decide, by rw [minRegularSigma_def]; decide,
        by rw [minRegularDelta_def]; decide,
        by rw [colReplicationRel_iff]; exact ⟨by decide, by decide⟩, ?_⟩
      simpa only [hBH] using sim4_table1_row_lift 3 1 12 1 13 39
        [(1, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0),
         (0, 1, 0, 0), (0, 1, 0, 0), (0, 1, 0, 0),
         (0, 0, 1, 0), (0, 0, 1, 0), (0, 0, 1, 0),
         (0, 0, 0, 1), (0, 0, 0, 1), (0, 0, 0, 1)]
        (by decide) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
    · dsimp only
      rw [hBH, hSH]
      refine ⟨by rw [minRegularD_def]; decide, by rw [minRegularSigma_def]; decide,
        by rw [minRegularDelta_def]; decide,
        by rw [colReplicationRel_iff]; exact ⟨by decide, by decide⟩, ?_⟩
      simpa only [hBH] using sim4_table1_row_lift 3 2 6 1 7 42
        [(1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1),
         (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1)]
        (by decide) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
  · rw [minRegularDelta_def, minRegularDelta_def]
    decide

/-! ### Tx-side scaling (`(K, G, Ω, t) = (20, 11, 4, 2)`, `L ∈ {8, 11, 14}`) -/

/-- Tx-side scaling (`SimulationResults.tex:279–283`): For `(K, G, Ω, t) = (20, 11, 4, 2)`,
varying `L` across `{8, 11, 14}` admits valid `C₁(L)`–`C₂(11)` linearly decodable schedules with
`asymDoF 𝒦 𝒮 ∈ {24, 33, 42}`. -/
theorem tx_scaling_dof_achievable :
    let 𝒦 : Finset (Fin 20) := Finset.univ.filter fun k : Fin 20 ↦ k.1 < 4
    𝒦.card = 4 ∧
    ∀ p ∈ ([(8, 24), (11, 33), (14, 42)] : List (ℕ × ℕ)),
      ∃ 𝒮 : Multiset (Finset (Fin 20)),
        ValidGroupSet 2 𝒦 𝒮 ∧ CondC1 p.1 𝒦 𝒮 ∧ CondC2 11 𝒦 𝒮 ∧
        (∀ k ∈ 𝒦, 1 ≤ userStreamCount 𝒮 k ∧ userStreamCount 𝒮 k ≤ 11) ∧
        asymDoF 𝒦 𝒮 = p.2 ∧
        ∃ H : Fin 20 → Matrix (Fin 11) (Fin p.1) ℂ, IsLinearlyDecodable p.1 11 𝒦 𝒮 H := by
  dsimp only
  refine ⟨by decide, fun p hp ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact sim4Sched_lift_bounds 8 11 2 2 2 2 (by decide) rfl
  · exact sim4Sched_lift_bounds 11 11 3 3 3 2 (by decide) rfl
  · exact sim4Sched_lift_bounds 14 11 4 4 3 3 (by decide) rfl

end Papers.arxiv_2603_06534
