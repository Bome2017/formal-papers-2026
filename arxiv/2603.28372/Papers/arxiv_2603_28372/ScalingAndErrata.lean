module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kagan Akcay, MohammadJavad Salehi, Giuseppe
   Caire, "Fairness Scheduling for Coded Caching in Multi-AP Wireless Local Area Networks",
   arXiv:2603.28372 (v1), https://arxiv.org/abs/2603.28372v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28372.Defs
public import Papers.arxiv_2603_28372.CodedCaching
public import Papers.arxiv_2603_28372.FairnessScheduling
public import Papers.arxiv_2603_28372.DynamicScheduling

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Example 6 (Table II), Complexity Scaling, and Section IV-B Erratum Counterexample

Formalizes Example 6 / Table II (`main.tex:1295-1323`), the 4-AP `3^16` vs `12` candidate-count
scaling example (`main.tex:828, 1353`), and the hard-fairness counterexample refuting the
unconditional equal-probability claim for equivalent users in Section IV-B (`main.tex:883`).

## Main declarations

- `Papers.arxiv_2603_28372.ex6Net`, `Papers.arxiv_2603_28372.ex6_rates_and_wsrm`: Example 6 /
  Table II rates (`5/3, 10/9, 1, 1`), dominance, and exact WSRM reduction.
- `Papers.arxiv_2603_28372.exComplexNet`, `Papers.arxiv_2603_28372.exComplexNet_scaling`:
  exact `3^16` vs `12` decision count reduction for `H = 4, L = 4, t = 1`.
- `Papers.arxiv_2603_28372.hfCounterexampleNet`,
  `Papers.arxiv_2603_28372.equiv_equal_prob_counterexample_hf`: counterexample to the literal
  equal-probability statement in `main.tex:883` under hard fairness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.28372v1`):
- Complexity calculation (`main.tex:820-829, 1345-1356`).
- Section IV-B (`main.tex:883`).
- Example 6 & Table II (`\label{ex:dynmalgorithm}`, `main.tex:1295-1323`).

## Formalization Notes

Documents `equiv_equal_prob_counterexample_hf` (`main.tex:883`); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_28372

/-- Example 6 / Table II network (`main.tex:1295-1323`): single AP with `L = 5, t = 2`, `4` users
in profiles `0, 1, 2, 3` (`emptyProfileCount = 1`, `z_i = 3`). -/
noncomputable def ex6Net : MultiAPNetwork 1 4 5 where
  apPos := ![!₂[0, 0]]
  userPos := ![!₂[0, 0], !₂[0, 0], !₂[0, 0], !₂[0, 0]]
  rTrans := 1
  rInter := 1
  cacheAssign := ![0, 1, 2, 3]
  rTrans_nonneg := zero_le_one
  rTrans_le_rInter := le_rfl

/-- Verifies the exact Table II instantaneous rates `5/3`, `10/9`, `1`, `1`, the prefix dominance
`(1,1,1,0) ≤ (1,1,1,1)`, and `wsrm_per_ap_exact` on `ex6Net`. -/
theorem ex6_rates_and_wsrm (Q : Fin 4 → ℝ) (hQ : ∀ k, 0 ≤ Q k) :
    instantRate 5 2 1 = 5 / 3 ∧
    instantRate 5 2 2 = 10 / 9 ∧
    instantRate 5 2 3 = 1 ∧
    instantRate 5 2 4 = 1 ∧
    (Q 0 + Q 1 + Q 2) * instantRate 5 2 3 ≤ (Q 0 + Q 1 + Q 2 + Q 3) * instantRate 5 2 4 ∧
    (∀ p, ex6Net.emptyProfileCount p 0 = if p 0 = true then 1 else 5) ∧
    sSup { w : ℝ | ∃ V : Finset (Fin 4), ex6Net.IsFeasibleSubset (fun _ ↦ true) 0 V ∧
      w = ∑ k ∈ V, Q k * instantRate 5 2 V.card } =
    sSup { w : ℝ | ∃ g ∈ Finset.Icc 1 3,
      w = ∑ k ∈ prefixSubset ex6Net (fun _ ↦ true) 0 Q 2 g,
        Q k * instantRate 5 2 (prefixSubset ex6Net (fun _ ↦ true) 0 Q 2 g).card } := by
  have hr1 : instantRate 5 2 1 = 5 / 3 := by
    rw [instantRate_def, transmissionSlots_def]; norm_num [Nat.choose]
  have hr2 : instantRate 5 2 2 = 10 / 9 := by
    rw [instantRate_def, transmissionSlots_def]; norm_num [Nat.choose]
  have hr3 : instantRate 5 2 3 = 1 := by
    rw [instantRate_def, transmissionSlots_def]; norm_num [Nat.choose]
  have hr4 : instantRate 5 2 4 = 1 := by
    rw [instantRate_def, transmissionSlots_def]; norm_num [Nat.choose]
  have hemp : ∀ p : Fin 1 → Bool, ex6Net.emptyProfileCount p 0 = if p 0 = true then 1 else 5 := by
    intro p
    rw [MultiAPNetwork.emptyProfileCount_def]
    cases hp : p 0
    · simp only [Bool.false_eq_true, ite_false]
      have hsub : ∀ l : Fin 5, ex6Net.servableUsersByProfile p 0 l = ∅ := fun l ↦ by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk
        rw [MultiAPNetwork.mem_servableUsersByProfile_iff, MultiAPNetwork.mem_servableUsers_iff,
          MultiAPNetwork.canServe_iff] at hk
        exact Bool.false_ne_true (hp ▸ hk.1.1)
      simp_rw [hsub]
      decide
    · simp only [ite_true]
      have hcan6 : ∀ k : Fin 4, ex6Net.canServe p 0 k := fun k ↦
        (MultiAPNetwork.canServe_iff ..).mpr ⟨hp, by fin_cases k <;> simp [ex6Net],
          fun i' hne _ ↦ by fin_cases i'; exact absurd rfl hne⟩
      have hsub : ∀ l : Fin 5, ex6Net.servableUsersByProfile p 0 l = ∅ ↔ l = 4 := fun l ↦ by
        rw [Finset.eq_empty_iff_forall_notMem]
        constructor
        · intro hl
          fin_cases l
          · exact False.elim (hl 0 ((ex6Net.mem_servableUsersByProfile_iff ..).mpr
              ⟨(ex6Net.mem_servableUsers_iff ..).mpr (hcan6 0), rfl⟩))
          · exact False.elim (hl 1 ((ex6Net.mem_servableUsersByProfile_iff ..).mpr
              ⟨(ex6Net.mem_servableUsers_iff ..).mpr (hcan6 1), rfl⟩))
          · exact False.elim (hl 2 ((ex6Net.mem_servableUsersByProfile_iff ..).mpr
              ⟨(ex6Net.mem_servableUsers_iff ..).mpr (hcan6 2), rfl⟩))
          · exact False.elim (hl 3 ((ex6Net.mem_servableUsersByProfile_iff ..).mpr
              ⟨(ex6Net.mem_servableUsers_iff ..).mpr (hcan6 3), rfl⟩))
          · rfl
        · rintro rfl k hk
          rw [MultiAPNetwork.mem_servableUsersByProfile_iff] at hk
          have hca := hk.2
          fin_cases k <;> simp [ex6Net] at hca
      simp_rw [hsub]
      decide
  have hne : (ex6Net.servableUsers (fun _ ↦ true) 0).Nonempty :=
    ⟨0, (ex6Net.mem_servableUsers_iff ..).mpr <| (ex6Net.canServe_iff ..).mpr
      ⟨rfl, by simp [ex6Net], fun i' hne _ ↦ by fin_cases i'; exact absurd rfl hne⟩⟩
  have hwsrm := wsrm_per_ap_exact ex6Net (fun _ ↦ true) 0 Q 2 (by decide) hne hQ
  have hmin : min (5 - ex6Net.emptyProfileCount (fun _ ↦ true) 0) (5 - 2) = 3 := by
    rw [hemp]; decide
  rw [hmin] at hwsrm
  refine ⟨hr1, hr2, hr3, hr4, ?_, hemp, hwsrm⟩
  rw [hr3, hr4]
  linarith [hQ 3]

/-- Separated 4-AP network (`main.tex:828, 1353`) with `L = 4`, `t = 1`, and `2` dedicated users
per profile at each AP (`K = 32`), contrasting `3^16` vs `12` candidate decisions for `(1,1,1,1)`.
-/
noncomputable def exComplexNet : MultiAPNetwork 4 32 4 where
  apPos i := !₂[(10 : ℝ) * i.1, 0]
  userPos k := !₂[(10 : ℝ) * (k.1 / 8 : ℕ), 0]
  rTrans := 1
  rInter := 2
  cacheAssign k := ⟨k.1 % 4, Nat.mod_lt _ (by decide)⟩
  rTrans_nonneg := zero_le_one
  rTrans_le_rInter := by norm_num

/-- Verifies the `main.tex:828` and `main.tex:1353` complexity counts on `exComplexNet` under the
all-active pattern `![true, true, true, true]`. -/
theorem exComplexNet_scaling :
    let pAll : ActivationPattern 4 := ⟨fun _ ↦ true, ⟨0, rfl⟩⟩
    (∀ i : Fin 4, ∀ l : Fin 4, (exComplexNet.servableUsersByProfile pAll.isActive i l).card = 2) ∧
    (∏ i : { i : Fin 4 // pAll.isActive i = true }, ∏ l : Fin 4,
      ((exComplexNet.servableUsersByProfile pAll.isActive i.1 l).card + 1)) = 3 ^ 16 ∧
    (∑ i : { i : Fin 4 // pAll.isActive i = true },
      min (4 - exComplexNet.emptyProfileCount pAll.isActive i.1) (4 - 1)) = 12 := by
  intro pAll
  have hdist : ∀ (i : Fin 4) (k : Fin 32),
      dist (exComplexNet.apPos i) (exComplexNet.userPos k) =
        |((i.1 : ℝ) - (k.1 / 8 : ℕ)) * 10| := by
    intro i k
    have hsq : dist (exComplexNet.apPos i) (exComplexNet.userPos k) ^ 2 =
        (((i.1 : ℝ) - (k.1 / 8 : ℕ)) * 10) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp [exComplexNet, Real.dist_eq, sq_abs]
      ring
    rw [← sq_abs (((i.1 : ℝ) - (k.1 / 8 : ℕ)) * 10)] at hsq
    exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp hsq
  have habs_ge : ∀ a b : ℕ, a ≠ b → (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := fun a b hne ↦ by
    rcases lt_or_gt_of_ne hne with h | h
    · have hlt : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
      rw [abs_sub_comm]
      exact (by linarith : (1 : ℝ) ≤ (b : ℝ) - a).trans (le_abs_self _)
    · have hlt : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
      exact (by linarith : (1 : ℝ) ≤ (a : ℝ) - b).trans (le_abs_self _)
  have hcan : ∀ i k, exComplexNet.canServe pAll.isActive i k ↔ k.1 / 8 = i.1 := by
    intro i k
    rw [MultiAPNetwork.canServe_iff]
    constructor
    · rintro ⟨_, hle, _⟩
      rw [hdist] at hle
      simp only [exComplexNet] at hle
      rcases eq_or_ne (k.1 / 8) i.1 with heq | hne
      · exact heq
      · have hge := habs_ge i.1 (k.1 / 8) (Ne.symm hne)
        have h10 : (10 : ℝ) ≤ |((i.1 : ℝ) - (k.1 / 8 : ℕ)) * 10| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
          nlinarith
        linarith
    · intro hdiv
      refine ⟨rfl, ?_, fun i' hne _ ↦ ?_⟩
      · rw [hdist, hdiv]; norm_num [exComplexNet]
      · rw [hdist, hdiv]
        have hge := habs_ge i'.1 i.1 (Fin.val_ne_of_ne hne)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        norm_num [exComplexNet]; nlinarith
  have hcard : ∀ i l : Fin 4,
      (exComplexNet.servableUsersByProfile pAll.isActive i l).card = 2 := by
    intro i l
    have heq : exComplexNet.servableUsersByProfile pAll.isActive i l =
        Finset.univ.filter fun k : Fin 32 ↦ k.1 / 8 = i.1 ∧ k.1 % 4 = l.1 := by
      ext k
      simp only [MultiAPNetwork.mem_servableUsersByProfile_iff,
        MultiAPNetwork.mem_servableUsers_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hcan, Fin.ext_iff]
      rfl
    rw [heq]
    fin_cases i <;> fin_cases l <;> decide
  have hemp : ∀ i : Fin 4, exComplexNet.emptyProfileCount pAll.isActive i = 0 := fun i ↦ by
    rw [MultiAPNetwork.emptyProfileCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _ h0
    have := congrArg Finset.card h0
    rw [hcard i l, Finset.card_empty] at this
    exact absurd this (by decide)
  have hact : Fintype.card { i : Fin 4 // pAll.isActive i = true } = 4 := by decide
  refine ⟨hcard, ?_, ?_⟩
  · simp_rw [hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hact]
    norm_num
  · simp_rw [hemp, Nat.sub_zero, Finset.sum_const, Finset.card_univ, hact]
    norm_num

/-- Minimal 1-AP, 5-user, 2-profile network refuting the literal equal-probability claim in
`main.tex:883` for hard fairness (`t = 1`): users `0, 1` are equivalent non-bottleneck users
(`cacheAssign = 0`), while `2, 3, 4` form the bottleneck class (`cacheAssign = 1`). -/
noncomputable def hfCounterexampleNet : MultiAPNetwork 1 5 2 where
  apPos := ![!₂[0, 0]]
  userPos := fun _ ↦ !₂[0, 0]
  rTrans := 1
  rInter := 1
  cacheAssign := ![0, 0, 1, 1, 1]
  rTrans_nonneg := zero_le_one
  rTrans_le_rInter := le_rfl

/-- **Case-1 counterexample to `main.tex:883` (`arXiv:2603.28372v1`)**: users `0` and `1` are
equivalent, `sched₁` and `swapSchedule hEq sched₁` yield distinct rate vectors `r ≠ r̃`, and
there exists an HF-optimal stationary policy `π` maximizing `hfUtility` over `goodputRegion`
with `π.weight p₀ sched₁ ≠ π.weight p₀ (swapSchedule hEq sched₁)` (and unequal user goodputs
`4/3 ≠ 2/3`). -/
theorem equiv_equal_prob_counterexample_hf :
    ∃ (hEq : hfCounterexampleNet.EquivalentUsers 0 1) (p₀ : ActivationPattern 1)
      (sched₁ : PatternSchedule hfCounterexampleNet p₀) (π : StationaryPolicy hfCounterexampleNet),
      scheduleRateVector hfCounterexampleNet 1 p₀ sched₁ ≠
        scheduleRateVector hfCounterexampleNet 1 p₀ (swapSchedule hEq sched₁) ∧
      IsMaxOn (hfUtility (by norm_num : 0 < 5)) (goodputRegion hfCounterexampleNet 1)
        (stationaryGoodput hfCounterexampleNet 1 π) ∧
      π.weight p₀ sched₁ ≠ π.weight p₀ (swapSchedule hEq sched₁) := by
  classical
  have hEq : hfCounterexampleNet.EquivalentUsers 0 1 := by
    rw [MultiAPNetwork.equivalentUsers_iff]
    exact ⟨rfl, fun i ↦ by fin_cases i; exact ⟨Iff.rfl, Iff.rfl⟩⟩
  let p₀ : ActivationPattern 1 := ⟨fun _ ↦ true, ⟨0, rfl⟩⟩
  have hserv : ∀ k : Fin 5, hfCounterexampleNet.canServe p₀.isActive 0 k := fun k ↦
    (hfCounterexampleNet.canServe_iff ..).mpr ⟨rfl, by simp [hfCounterexampleNet], fun i' hne _ ↦
      by fin_cases i'; exact absurd rfl hne⟩
  let mkS : (V : Finset (Fin 5)) → V.Nonempty → Set.InjOn hfCounterexampleNet.cacheAssign V →
      PatternSchedule hfCounterexampleNet p₀ := fun V hne hinj ↦
    ⟨fun _ ↦ V, fun i ↦ by
      have hi : i.1 = 0 := Fin.eq_zero i.1
      exact hi ▸ (hfCounterexampleNet.isFeasibleSubset_iff ..).mpr ⟨hne,
        fun k _ ↦ (hfCounterexampleNet.mem_servableUsers_iff ..).mpr (hserv k), hinj⟩⟩
  have hinj02 : Set.InjOn hfCounterexampleNet.cacheAssign ({0, 2} : Finset (Fin 5)) :=
    fun x _ y _ _ ↦ by fin_cases x <;> fin_cases y <;> simp_all [hfCounterexampleNet]
  have hinj03 : Set.InjOn hfCounterexampleNet.cacheAssign ({0, 3} : Finset (Fin 5)) :=
    fun x _ y _ _ ↦ by fin_cases x <;> fin_cases y <;> simp_all [hfCounterexampleNet]
  have hinj14 : Set.InjOn hfCounterexampleNet.cacheAssign ({1, 4} : Finset (Fin 5)) :=
    fun x _ y _ _ ↦ by fin_cases x <;> fin_cases y <;> simp_all [hfCounterexampleNet]
  let s02 := mkS {0, 2} (by simp) hinj02
  let s03 := mkS {0, 3} (by simp) hinj03
  let s14 := mkS {1, 4} (by simp) hinj14
  have hr_eq : instantRate 2 1 2 = 2 := by
    rw [instantRate_def, transmissionSlots_def]; norm_num [Nat.choose]
  have hrate_s (V : Finset (Fin 5)) (hne : V.Nonempty)
      (hinj : Set.InjOn hfCounterexampleNet.cacheAssign V) (hcard2 : V.card = 2) :
      scheduleRateVector hfCounterexampleNet 1 p₀ (mkS V hne hinj) =
        fun k ↦ if k ∈ V then 2 else 0 := funext fun k ↦ by
    split_ifs with hk
    · rw [scheduleRateVector_apply_of_mem (i := ⟨0, rfl⟩) hk]
      simp [mkS, hcard2, hr_eq]
    · exact scheduleRateVector_apply_of_notMem fun i ↦ by
        have hi : i = ⟨0, rfl⟩ := Subtype.ext (Fin.eq_zero i.1)
        exact hi ▸ hk
  have hs02_vec : scheduleRateVector hfCounterexampleNet 1 p₀ s02 = ![2, 0, 2, 0, 0] := by
    ext k; rw [hrate_s {0, 2} (by simp) hinj02 (Finset.card_pair (by decide))]
    fin_cases k <;> simp
  have hs03_vec : scheduleRateVector hfCounterexampleNet 1 p₀ s03 = ![2, 0, 0, 2, 0] := by
    ext k; rw [hrate_s {0, 3} (by simp) hinj03 (Finset.card_pair (by decide))]
    fin_cases k <;> simp
  have hs14_vec : scheduleRateVector hfCounterexampleNet 1 p₀ s14 = ![0, 2, 0, 0, 2] := by
    ext k; rw [hrate_s {1, 4} (by simp) hinj14 (Finset.card_pair (by decide))]
    fin_cases k <;> simp
  have hswap_vec :
      scheduleRateVector hfCounterexampleNet 1 p₀ (swapSchedule hEq s02) = ![0, 2, 2, 0, 0] := by
    rw [scheduleRateVector_swapSchedule]
    ext k; simp only [Function.comp_apply, hs02_vec]
    fin_cases k <;> simp [Equiv.swap_apply_def]
  have hs_ne : scheduleRateVector hfCounterexampleNet 1 p₀ s02 ≠
      scheduleRateVector hfCounterexampleNet 1 p₀ (swapSchedule hEq s02) := by
    intro h
    have h0 := congrFun h 0
    rw [hs02_vec, hswap_vec] at h0
    norm_num at h0
  have h14_ne_02 : s14 ≠ s02 := fun h ↦ by
    have := congrArg (fun s ↦ scheduleRateVector hfCounterexampleNet 1 p₀ s 0) h
    rw [hs14_vec, hs02_vec] at this; norm_num at this
  have h03_ne_02 : s03 ≠ s02 := fun h ↦ by
    have := congrArg (fun s ↦ scheduleRateVector hfCounterexampleNet 1 p₀ s 2) h
    rw [hs03_vec, hs02_vec] at this; norm_num at this
  have h14_ne_03 : s14 ≠ s03 := fun h ↦ by
    have := congrArg (fun s ↦ scheduleRateVector hfCounterexampleNet 1 p₀ s 0) h
    rw [hs14_vec, hs03_vec] at this; norm_num at this
  have hswap_ne_s02 : swapSchedule hEq s02 ≠ s02 := fun h ↦ hs_ne (congrArg _ h).symm
  have hswap_ne_s03 : swapSchedule hEq s02 ≠ s03 := fun h ↦ by
    have := congrArg (fun s ↦ scheduleRateVector hfCounterexampleNet 1 p₀ s 0) h
    rw [hswap_vec, hs03_vec] at this; norm_num at this
  have hswap_ne_s14 : swapSchedule hEq s02 ≠ s14 := fun h ↦ by
    have := congrArg (fun s ↦ scheduleRateVector hfCounterexampleNet 1 p₀ s 2) h
    rw [hswap_vec, hs14_vec] at this; norm_num at this
  let wt (p : ActivationPattern 1) (s : PatternSchedule hfCounterexampleNet p) : ℝ :=
    if h : p = p₀ then
      let s' : PatternSchedule hfCounterexampleNet p₀ := h ▸ s
      if s' = s02 ∨ s' = s03 ∨ s' = s14 then 1 / 3 else 0
    else 0
  have hwt_val : ∀ s : PatternSchedule hfCounterexampleNet p₀,
      wt p₀ s = if s = s02 ∨ s = s03 ∨ s = s14 then 1 / 3 else 0 := fun s ↦ by
    dsimp only [wt]; split_ifs <;> first | rfl | contradiction
  have hwt_off : ∀ s : PatternSchedule hfCounterexampleNet p₀,
      s ∉ ({s02, s03, s14} : Finset _) → wt p₀ s = 0 := fun s hs ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rw [hwt_val]
    split_ifs with h
    · rcases h with rfl | rfl | rfl
      · exact absurd rfl hs.1
      · exact absurd rfl hs.2.1
      · exact absurd rfl hs.2.2
    · rfl
  have hwt_s02 : wt p₀ s02 = 1 / 3 := by
    rw [hwt_val]; split_ifs with h; · rfl
    exact absurd (.inl rfl) h
  have hwt_s03 : wt p₀ s03 = 1 / 3 := by
    rw [hwt_val]; split_ifs with h; · rfl
    exact absurd (.inr (.inl rfl)) h
  have hwt_s14 : wt p₀ s14 = 1 / 3 := by
    rw [hwt_val]; split_ifs with h; · rfl
    exact absurd (.inr (.inr rfl)) h
  have hp_uniq : ∀ p : ActivationPattern 1, p = p₀ := fun p ↦ by
    ext i
    have hi : i = p.exists_active.choose := (Fin.eq_zero i).trans (Fin.eq_zero _).symm
    simpa [p₀, hi] using p.exists_active.choose_spec
  let π : StationaryPolicy hfCounterexampleNet :=
    { weight := wt
      nonneg := fun p s ↦ by
        dsimp only [wt]
        split_ifs
        · norm_num
        · exact le_rfl
        · exact le_rfl
      sum_eq_one := by
        rw [Finset.sum_eq_single p₀ (fun p _ hp ↦ absurd (hp_uniq p) hp)
          (fun hp₀ ↦ absurd (Finset.mem_univ p₀) hp₀)]
        let T : Finset (PatternSchedule hfCounterexampleNet p₀) := {s02, s03, s14}
        rw [← Finset.sum_subset (Finset.subset_univ T) fun s _ hs ↦ hwt_off s hs]
        rw [Finset.sum_insert (by simp [h03_ne_02.symm, h14_ne_02.symm]),
          Finset.sum_insert (by simp [h14_ne_03.symm]), Finset.sum_singleton,
          hwt_s02, hwt_s03, hwt_s14]
        norm_num }
  have hπ_rate :
      stationaryGoodput hfCounterexampleNet 1 π = ![4 / 3, 2 / 3, 2 / 3, 2 / 3, 2 / 3] := by
    rw [stationaryGoodput_def, Finset.sum_eq_single p₀
      (fun p _ hp ↦ absurd (hp_uniq p) hp) (fun hp₀ ↦ absurd (Finset.mem_univ p₀) hp₀)]
    let T : Finset (PatternSchedule hfCounterexampleNet p₀) := {s02, s03, s14}
    have hsum : ∑ s : PatternSchedule hfCounterexampleNet p₀,
        π.weight p₀ s • scheduleRateVector hfCounterexampleNet 1 p₀ s =
        (1 / 3 : ℝ) • scheduleRateVector hfCounterexampleNet 1 p₀ s02 +
        (1 / 3 : ℝ) • scheduleRateVector hfCounterexampleNet 1 p₀ s03 +
        (1 / 3 : ℝ) • scheduleRateVector hfCounterexampleNet 1 p₀ s14 := by
      rw [← Finset.sum_subset (Finset.subset_univ T) fun s _ hs ↦ by
        dsimp only [π]; rw [hwt_off s hs, zero_smul]]
      rw [Finset.sum_insert (by simp [h03_ne_02.symm, h14_ne_02.symm]),
        Finset.sum_insert (by simp [h14_ne_03.symm]), Finset.sum_singleton]
      dsimp only [π]
      rw [hwt_s02, hwt_s03, hwt_s14, add_assoc]
    rw [hsum]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs02_vec, hs03_vec, hs14_vec]
    fin_cases k <;> simp <;> norm_num
  have hmax : IsMaxOn (hfUtility (by norm_num : 0 < 5)) (goodputRegion hfCounterexampleNet 1)
      (stationaryGoodput hfCounterexampleNet 1 π) := by
    intro r hr_hull
    have hval : hfUtility (by norm_num : 0 < 5)
        (stationaryGoodput hfCounterexampleNet 1 π) = 2 / 3 := by
      rw [hπ_rate]
      refine le_antisymm ((hfUtility_le _ _ 1).trans_eq (by simp)) ?_
      exact (le_hfUtility_iff _).mpr fun k ↦ by fin_cases k <;> norm_num
    have hsum_le : r 2 + r 3 + r 4 ≤ 2 := by
      rw [goodputRegion_def] at hr_hull
      refine convexHull_min (t := { v : Fin 5 → ℝ | v 2 + v 3 + v 4 ≤ 2 }) ?_
        (fun x hx y hy a b ha hb hab ↦ ?_) hr_hull
      · rintro _ hr_mem
        obtain ⟨p, sched, rfl⟩ := mem_allInstantRateVectors_iff.mp hr_mem
        have hzero : ∀ (a b : Fin 5), a ∈ ({2, 3, 4} : Finset (Fin 5)) →
            b ∈ ({2, 3, 4} : Finset (Fin 5)) → a ≠ b →
            scheduleRateVector hfCounterexampleNet 1 p sched a = 0 ∨
            scheduleRateVector hfCounterexampleNet 1 p sched b = 0 := by
          intro a b ha hb hne
          by_contra! h
          obtain ⟨i₁, hi₁⟩ := not_forall_not.mp fun h1 ↦ h.1 (scheduleRateVector_apply_of_notMem h1)
          obtain ⟨i₂, hi₂⟩ := not_forall_not.mp fun h2 ↦ h.2 (scheduleRateVector_apply_of_notMem h2)
          have heqi : i₁ = i₂ :=
            Subtype.ext ((Fin.eq_zero i₁.1).trans (Fin.eq_zero i₂.1).symm)
          subst heqi
          have hca : hfCounterexampleNet.cacheAssign a = hfCounterexampleNet.cacheAssign b := by
            fin_cases a <;> fin_cases b <;> simp_all [hfCounterexampleNet]
          exact hne (((hfCounterexampleNet.isFeasibleSubset_iff ..).mp (sched.feasible i₁)).2.2
            hi₁ hi₂ hca)
        have hle2 : ∀ k : Fin 5,
            scheduleRateVector hfCounterexampleNet 1 p sched k ≤ 2 := fun k ↦ by
          have h := scheduleRateVector_le_choose hfCounterexampleNet (by decide : 1 < 2) p sched k
          simpa [Nat.choose] using h
        change scheduleRateVector hfCounterexampleNet 1 p sched 2 +
          scheduleRateVector hfCounterexampleNet 1 p sched 3 +
          scheduleRateVector hfCounterexampleNet 1 p sched 4 ≤ 2
        rcases hzero 2 3 (by simp) (by simp) (by decide) with h2 | h3
        · rcases hzero 3 4 (by simp) (by simp) (by decide) with h3 | h4
          · linarith [h2, h3, hle2 4]
          · linarith [h2, h4, hle2 3]
        · rcases hzero 2 4 (by simp) (by simp) (by decide) with h2 | h4
          · linarith [h2, h3, hle2 4]
          · linarith [h3, h4, hle2 2]
      · change x 2 + x 3 + x 4 ≤ 2 at hx
        change y 2 + y 3 + y 4 ≤ 2 at hy
        change (a • x + b • y) 2 + (a • x + b • y) 3 + (a • x + b • y) 4 ≤ 2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [hx, hy, ha, hb, hab]
    have hmin_le : hfUtility (by norm_num : 0 < 5) r ≤ 2 / 3 := by
      linarith [hfUtility_le (by norm_num : 0 < 5) r 2, hfUtility_le (by norm_num : 0 < 5) r 3,
        hfUtility_le (by norm_num : 0 < 5) r 4, hsum_le]
    exact hmin_le.trans_eq hval.symm
  have hwt_ne : π.weight p₀ s02 ≠ π.weight p₀ (swapSchedule hEq s02) := by
    dsimp only [π]
    rw [hwt_s02, hwt_off (swapSchedule hEq s02) (by
      simp [Finset.mem_insert, Finset.mem_singleton, hswap_ne_s02, hswap_ne_s03, hswap_ne_s14])]
    norm_num
  exact ⟨hEq, p₀, s02, π, hs_ne, hmax, hwt_ne⟩

end Papers.arxiv_2603_28372
