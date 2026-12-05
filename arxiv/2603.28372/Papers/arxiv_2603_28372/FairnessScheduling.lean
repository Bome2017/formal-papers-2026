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

public import Papers.arxiv_2603_28372.CodedCaching
public import Papers.arxiv_2603_28372.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import TauCeti.Analysis.Convex.Caratheodory

/-! # Fairness Scheduling, Goodput Polytope, and Equivalent-User Reduction
Section IV of `arXiv:2603.28372v1` (`main.tex:741-900, 1178`): goodput polytope, stationary
policies, complexity bounds, PF/HF concavity and uniqueness, and equivalent-user reduction. -/

public section
namespace Papers.arxiv_2603_28372
open Set
variable {H K L : ℕ}

private lemma feas_nonempty {net : MultiAPNetwork H K L} {p i V} (h : net.IsFeasibleSubset p i V) :
    V.Nonempty := ((net.isFeasibleSubset_iff p i V).mp h).1
private lemma feas_sub {net : MultiAPNetwork H K L} {p i V} (h : net.IsFeasibleSubset p i V) :
    V ⊆ net.servableUsers p i := ((net.isFeasibleSubset_iff p i V).mp h).2.1
private lemma feas_inj {net : MultiAPNetwork H K L} {p i V} (h : net.IsFeasibleSubset p i V) :
    Set.InjOn net.cacheAssign (V : Set (Fin K)) := ((net.isFeasibleSubset_iff p i V).mp h).2.2
private lemma isFeasible_image {K₁ K₂ : ℕ} {net₁ : MultiAPNetwork H K₁ L}
    {net₂ : MultiAPNetwork H K₂ L} {p i} {f : Fin K₁ → Fin K₂} {V : Finset (Fin K₁)}
    (hV : net₁.IsFeasibleSubset p i V) (hserv : ∀ k ∈ V, net₂.canServe p i (f k))
    (hca : ∀ k ∈ V, net₂.cacheAssign (f k) = net₁.cacheAssign k) :
    net₂.IsFeasibleSubset p i (V.image f) := by
  refine (net₂.isFeasibleSubset_iff ..).mpr ⟨(feas_nonempty hV).image _,
    fun _ hx ↦ let ⟨k, hk, e⟩ := Finset.mem_image.mp hx
      e ▸ (net₂.mem_servableUsers_iff ..).mpr (hserv k hk), fun _ h₁ _ h₂ h ↦ ?_⟩
  obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp h₂
  rw [feas_inj hV hk₁ hk₂ ((hca k₁ hk₁).symm.trans (h.trans (hca k₂ hk₂)))]
/-! ### Goodput Region and Stationary Policy Equivalence -/
/-- Set of all instantaneous delivery rate vectors of `net` for parameter `t`. -/
noncomputable def allInstantRateVectors (net : MultiAPNetwork H K L) (t : ℕ) : Set (Fin K → ℝ) :=
  Set.range fun d : (p : ActivationPattern H) × PatternSchedule net p ↦
    scheduleRateVector net t d.1 d.2
/-- Definitional unfolding of `allInstantRateVectors`. -/
theorem allInstantRateVectors_def (net : MultiAPNetwork H K L) (t : ℕ) :
    allInstantRateVectors net t = Set.range fun d : (p : ActivationPattern H) ×
      PatternSchedule net p ↦ scheduleRateVector net t d.1 d.2 := by rfl
/-- Membership characterization for `allInstantRateVectors`. -/
@[simp] theorem mem_allInstantRateVectors_iff {net : MultiAPNetwork H K L} {t : ℕ}
    {r : Fin K → ℝ} : r ∈ allInstantRateVectors net t ↔ ∃ (p : ActivationPattern H)
      (sched : PatternSchedule net p), scheduleRateVector net t p sched = r :=
  allInstantRateVectors_def net t ▸ mem_range.trans Sigma.exists
/-- The set of all instantaneous delivery rate vectors is finite. -/
theorem finite_allInstantRateVectors (net : MultiAPNetwork H K L) (t : ℕ) :
    (allInstantRateVectors net t).Finite := Set.finite_range _
/-- Achievable goodput region, the convex hull of instantaneous rate vectors. -/
noncomputable def goodputRegion (net : MultiAPNetwork H K L) (t : ℕ) : Set (Fin K → ℝ) :=
  convexHull ℝ (allInstantRateVectors net t)
/-- Definitional unfolding of `goodputRegion`. -/
theorem goodputRegion_def (net : MultiAPNetwork H K L) (t : ℕ) :
    goodputRegion net t = convexHull ℝ (allInstantRateVectors net t) := by rfl
/-- The goodput region is convex. -/
theorem convex_goodputRegion (net : MultiAPNetwork H K L) (t : ℕ) :
    Convex ℝ (goodputRegion net t) := convex_convexHull ℝ _
/-- The goodput region is compact in `Fin K → ℝ`. -/
theorem isCompact_goodputRegion (net : MultiAPNetwork H K L) (t : ℕ) :
    IsCompact (goodputRegion net t) := (finite_allInstantRateVectors net t).isCompact.convexHull
/-- Every goodput vector is componentwise nonnegative. -/
theorem mem_goodputRegion_nonneg {net : MultiAPNetwork H K L} {t : ℕ} {r : Fin K → ℝ}
    (hr : r ∈ goodputRegion net t) (k : Fin K) : 0 ≤ r k := by
  refine convexHull_min (t := {v : Fin K → ℝ | ∀ j, 0 ≤ v j}) ?_ (fun _ hx _ hy _ _ ha hb _ j ↦
    add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))) hr k
  rintro _ ⟨⟨p, s⟩, rfl⟩ j; exact scheduleRateVector_nonneg net t p s j
private lemma mem_goodputRegion_le_of {net : MultiAPNetwork H K L} {t : ℕ} {r : Fin K → ℝ}
    (hr : r ∈ goodputRegion net t) (k : Fin K) (hinst : ∀ (p : ActivationPattern H)
      (s : PatternSchedule net p) (i), instantRate L t (s.subset i).card ≤ (L.choose t : ℝ)) :
    r k ≤ (L.choose t : ℝ) := by
  refine convexHull_min (t := {v : Fin K → ℝ | ∀ j, v j ≤ (L.choose t : ℝ)}) ?_
    (fun _ hx _ hy _ _ ha hb hab j ↦ (add_le_add (mul_le_mul_of_nonneg_left (hx j) ha)
      (mul_le_mul_of_nonneg_left (hy j) hb)).trans_eq (by rw [← add_mul, hab, one_mul])) hr k
  rintro _ ⟨⟨p, s⟩, rfl⟩ j; dsimp only; by_cases hj : ∃ i, j ∈ s.subset i
  · obtain ⟨i, hij⟩ := hj; rw [scheduleRateVector_apply_of_mem hij]; exact hinst p s i
  · rw [scheduleRateVector_apply_of_notMem (not_exists.mp hj)]; exact Nat.cast_nonneg _
private lemma mem_goodputRegion_le_choose {net : MultiAPNetwork H K L} {t : ℕ} {r : Fin K → ℝ}
    (hr : r ∈ goodputRegion net t) (k : Fin K) : r k ≤ (L.choose t : ℝ) :=
  mem_goodputRegion_le_of hr k fun _ s i ↦ by
    rw [instantRate_def]; by_cases h0 : transmissionSlots L t (s.subset i).card = 0; · simp [h0]
    · exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast Nat.pos_of_ne_zero h0)
/-- When `t < L`, every goodput vector lies in `[0, L.choose t]^K`. -/
theorem mem_goodputRegion_nonneg_and_le {net : MultiAPNetwork H K L} {t : ℕ} (ht : t < L)
    {r : Fin K → ℝ} (hr : r ∈ goodputRegion net t) (k : Fin K) : 0 ≤ r k ∧ r k ≤ (L.choose t : ℝ) :=
  ⟨mem_goodputRegion_nonneg hr k, mem_goodputRegion_le_of hr k fun _ s i ↦
    instantRate_le_choose ht (feas_nonempty (s.feasible i)).card_pos⟩
/-- Randomized stationary scheduling policy assigning probabilities to `(p, sched)`. -/
@[ext] structure StationaryPolicy (net : MultiAPNetwork H K L) where
  /-- Probability weight assigned to activation pattern `p` and schedule `sched`. -/
  weight : (p : ActivationPattern H) → PatternSchedule net p → ℝ
  /-- Probability weights are nonnegative. -/
  nonneg : ∀ p sched, 0 ≤ weight p sched
  /-- Probability weights sum to `1` over all scheduling decisions. -/
  sum_eq_one : ∑ p : ActivationPattern H, ∑ sched : PatternSchedule net p, weight p sched = 1
/-- Long-term goodput vector achieved by a stationary scheduling policy `π`. -/
noncomputable def stationaryGoodput (net : MultiAPNetwork H K L) (t : ℕ) (π : StationaryPolicy net)
    : Fin K → ℝ := ∑ p, ∑ s, π.weight p s • scheduleRateVector net t p s
/-- Definitional unfolding of `stationaryGoodput`. -/
theorem stationaryGoodput_def (net : MultiAPNetwork H K L) (t : ℕ) (π : StationaryPolicy net) :
    stationaryGoodput net t π = ∑ p : ActivationPattern H, ∑ sched : PatternSchedule net p,
      π.weight p sched • scheduleRateVector net t p sched := by rfl
/-- A vector belongs to `goodputRegion net t` iff it is achieved by some `StationaryPolicy`. -/
theorem mem_goodputRegion_iff_stationary {net : MultiAPNetwork H K L} {t : ℕ} {r : Fin K → ℝ} :
    r ∈ goodputRegion net t ↔ ∃ π : StationaryPolicy net, stationaryGoodput net t π = r := by
  classical
  let D := (p : ActivationPattern H) × PatternSchedule net p; constructor
  · refine fun hr ↦ convexHull_min (t := {v | ∃ π : StationaryPolicy net,
      stationaryGoodput net t π = v}) ?_ ?_ hr
    · rintro _ ⟨⟨p₀, sched₀⟩, rfl⟩; exact ⟨⟨fun p s ↦ if (⟨p, s⟩ : D) = ⟨p₀, sched₀⟩ then 1
        else 0, fun _ _ ↦ by split_ifs <;> norm_num, by rw [← Fintype.sum_sigma']; simp⟩,
        by rw [stationaryGoodput_def, ← Fintype.sum_sigma']; simp⟩
    · rintro _ ⟨π₁, rfl⟩ _ ⟨π₂, rfl⟩ a b ha hb hab; exact ⟨⟨fun p s ↦ a * π₁.weight p s +
        b * π₂.weight p s, fun p s ↦ add_nonneg (mul_nonneg ha (π₁.nonneg p s)) (mul_nonneg hb
        (π₂.nonneg p s)), by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, π₁.sum_eq_one, π₂.sum_eq_one,
            mul_one, hab]⟩, by
        simp_rw [stationaryGoodput_def, add_smul, mul_smul, Finset.sum_add_distrib,
          ← Finset.smul_sum]⟩
  · rintro ⟨π, rfl⟩; rw [goodputRegion_def, stationaryGoodput_def, ← Fintype.sum_sigma']
    exact mem_convexHull_of_exists_fintype (fun d : D ↦ π.weight d.1 d.2)
      (fun d ↦ scheduleRateVector net t d.1 d.2) (fun d ↦ π.nonneg d.1 d.2)
      ((Fintype.sum_sigma' (f := π.weight)).trans π.sum_eq_one)
      (fun d ↦ mem_allInstantRateVectors_iff.mpr ⟨d.1, d.2, rfl⟩) rfl
/-! ### Scheduling Decision Complexity and Dominance Remarks -/
/-- Total number of joint scheduling decisions `(p, sched)` in the static formulation. -/
noncomputable def totalSchedulingDecisions (net : MultiAPNetwork H K L) : ℕ :=
  Fintype.card ((p : ActivationPattern H) × PatternSchedule net p)
/-- Definitional unfolding of `totalSchedulingDecisions`. -/
theorem totalSchedulingDecisions_def (net : MultiAPNetwork H K L) : totalSchedulingDecisions net =
    Fintype.card ((p : ActivationPattern H) × PatternSchedule net p) := by rfl
/-- Exact combinatorial formula for `totalSchedulingDecisions`. -/
theorem totalSchedulingDecisions_eq (net : MultiAPNetwork H K L) :
    totalSchedulingDecisions net = ∑ p : ActivationPattern H, ∏ i : { i // p.isActive i = true },
      ((∏ l : Fin L, ((net.servableUsersByProfile p.isActive i.1 l).card + 1)) - 1) := by
  classical
  rw [totalSchedulingDecisions_def, Fintype.card_sigma]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.card_congr (⟨fun s i ↦ ⟨s.1 i, s.2 i⟩, fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ : _ ≃ ∀ i : { i // p.isActive i = true }, { V //
    net.IsFeasibleSubset p.isActive i.1 V }), Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let B (l : Fin L) := { k : Fin K // k ∈ net.servableUsersByProfile p.isActive i.1 l }
  let toSub (c : ∀ l, Option (B l)) := Finset.univ.filter fun x ↦ ∃ l k, c l = some k ∧ k.1 = x
  have hp {l} (k : B l) := (net.mem_servableUsersByProfile_iff ..).mp k.2
  let mkB {V} hV {l} (h : ∃ k ∈ V, net.cacheAssign k = l) : B l := ⟨Classical.choose h,
    (net.mem_servableUsersByProfile_iff ..).mpr
      ⟨feas_sub hV (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩⟩
  rw [Fintype.card_congr (α := { V // net.IsFeasibleSubset p.isActive i.1 V })
      (β := { c : ∀ l, Option (B l) // c ≠ fun _ ↦ none }) {
      toFun V := ⟨fun l ↦ if h : ∃ k ∈ V.1, net.cacheAssign k = l then some (mkB V.2 h) else
        none, fun hn ↦ let ⟨k, hk⟩ := feas_nonempty V.2; absurd (congrFun hn (net.cacheAssign k))
        (by simp [show ∃ k' ∈ V.1, net.cacheAssign k' = net.cacheAssign k from ⟨k, hk, rfl⟩])⟩
      invFun c := ⟨toSub c.1, (net.isFeasibleSubset_iff ..).mpr
        ⟨let ⟨l, hl⟩ := Function.ne_iff.mp c.2; let ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hl
         ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, k, hk, rfl⟩⟩,
         fun _ hx ↦ let ⟨_, k, _, e⟩ := (Finset.mem_filter.mp hx).2; e ▸ (hp k).1,
         fun _ hx₁ _ hx₂ hca ↦ by
          obtain ⟨_, k₁, hc₁, rfl⟩ := (Finset.mem_filter.mp hx₁).2; obtain ⟨_, k₂, hc₂, rfl⟩ :=
            (Finset.mem_filter.mp hx₂).2; obtain rfl := (hp k₁).2.symm.trans (hca.trans (hp k₂).2)
          exact congrArg Subtype.val (Option.some.inj (hc₁.symm.trans hc₂))⟩⟩
      left_inv := fun ⟨V, hV⟩ ↦ Subtype.ext <| Finset.ext fun x ↦ by
        simp only [toSub, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, _, hc, hkx⟩ ↦ by
          split_ifs at hc with h; exact (Option.some.inj hc ▸ hkx) ▸ (Classical.choose_spec h).1,
          fun hx ↦ let h := ⟨x, hx, rfl⟩; ⟨_, mkB hV h, by split_ifs; rfl, feas_inj hV
            (Classical.choose_spec h).1 hx (Classical.choose_spec h).2⟩⟩
      right_inv := fun ⟨c, _⟩ ↦ Subtype.ext <| funext fun l ↦ by
        dsimp only; split_ifs with h
        · obtain ⟨_, k, hck, hkx⟩ := (Finset.mem_filter.mp (Classical.choose_spec h).1).2
          obtain rfl := (hp k).2.symm.trans (hkx ▸ (Classical.choose_spec h).2)
          exact hck ▸ congrArg some (Subtype.ext hkx.symm)
        · cases hcl : c l with | none => rfl | some k => exact absurd ⟨k.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, l, k, hcl, rfl⟩, (hp k).2⟩ h },
    Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_pi]
  congr 1; exact Finset.prod_congr rfl fun l _ ↦ by rw [Fintype.card_option, Fintype.card_coe]
/-- Upper bound on `totalSchedulingDecisions` matching `eq:complexity_calc_opt`. -/
theorem totalSchedulingDecisions_le (net : MultiAPNetwork H K L) : totalSchedulingDecisions net ≤
    ∑ p : ActivationPattern H, ∏ i : { i // p.isActive i = true }, ∏ l : Fin L,
      ((net.servableUsersByProfile p.isActive i.1 l).card + 1) := totalSchedulingDecisions_eq
  net ▸ Finset.sum_le_sum fun _ _ ↦ Finset.prod_le_prod fun _ _ ↦ Nat.sub_le _ 1
/-- For `L - t ≤ m`, the instantaneous rate `instantRate L t m` is independent of `m`. -/
theorem instantRate_eq_of_sub_le {t m : ℕ} (hle : L - t ≤ m) :
    instantRate L t m = (L.choose t : ℝ) / (L.choose (t + 1) : ℝ) := by
  rw [instantRate_def, transmissionSlots_def, Nat.choose_eq_zero_of_lt (show L - m < t + 1 by
    omega), Nat.sub_zero]
/-- Remark 4 (subset dominance): enlarging feasible `V` (`L - t ≤ V.card`) dominates rates. -/
theorem rem_complexity_subset_dominates {net : MultiAPNetwork H K L} {t : ℕ} (ht : t < L)
    {p : ActivationPattern H} (sched : PatternSchedule net p)
    {i : { i : Fin H // p.isActive i = true }} {V' : Finset (Fin K)}
    (hlen : L - t ≤ (sched.subset i).card) (hsub : sched.subset i ⊆ V')
    (hV' : net.IsFeasibleSubset p.isActive i.1 V') :
    let sched' : PatternSchedule net p := ⟨fun j ↦ if j = i then V' else sched.subset j,
      fun j ↦ by
        split_ifs with h
        · exact h ▸ hV'
        · exact sched.feasible j⟩
    (∀ k, scheduleRateVector net t p sched k ≤ scheduleRateVector net t p sched' k) ∧
      (∀ k ∈ sched.subset i,
        scheduleRateVector net t p sched' k = scheduleRateVector net t p sched k) ∧
      (∀ k ∈ V' \ sched.subset i,
        scheduleRateVector net t p sched k = 0 ∧ 0 < scheduleRateVector net t p sched' k) := by
  classical
  intro sched'
  have heq : ∀ k ∈ sched.subset i, scheduleRateVector net t p sched' k =
      scheduleRateVector net t p sched k := fun k hk ↦ by
    rw [scheduleRateVector_apply_of_mem hk, scheduleRateVector_apply_of_mem (i := i)
      (by simp [sched', hsub hk])]; simp [sched', (instantRate_eq_of_sub_le (hlen.trans
        (Finset.card_le_card hsub))).trans (instantRate_eq_of_sub_le hlen).symm]
  refine ⟨fun k ↦ (em (∃ j, k ∈ sched.subset j)).elim (fun ⟨j, hkj⟩ ↦ (eq_or_ne j i).elim
    (fun hji ↦ by subst hji; exact (heq k hkj).ge) fun hji ↦ by
      rw [scheduleRateVector_apply_of_mem hkj, scheduleRateVector_apply_of_mem (i := j)
        (by simp [sched', hji, hkj])]; simp [sched', hji]) fun hk ↦
    (scheduleRateVector_apply_of_notMem (not_exists.mp hk)).trans_le
      (scheduleRateVector_nonneg net t p sched' k), heq, fun k hk ↦ ?_⟩
  rw [Finset.mem_sdiff] at hk; refine ⟨scheduleRateVector_apply_of_notMem fun j hkj ↦
    if hji : j = i then hk.2 (hji ▸ hkj) else Finset.disjoint_left.mp
      (net.servableUsers_disjoint p.isActive (fun h ↦ hji (Subtype.ext h)))
      (feas_sub (sched.feasible j) hkj) (feas_sub hV' hk.1), ?_⟩
  rw [scheduleRateVector_apply_of_mem (i := i) (by simp [sched', hk.1]), instantRate_def]
  simp only [sched']; exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos ht.le))
    (Nat.cast_pos.mpr (transmissionSlots_pos ht (feas_nonempty hV').card_pos))
/-- Remark 4 (non-interfering AP activation): extending `sched₁` to `p₂` dominates rates. -/
theorem rem_complexity_noninterfering_dominates {net : MultiAPNetwork H K L} {t : ℕ}
    {p₁ p₂ : ActivationPattern H} (hle : ∀ i, p₁.isActive i = true → p₂.isActive i = true)
    (sched₁ : PatternSchedule net p₁)
    (hno_inter : ∀ i : { i // p₁.isActive i = true }, ∀ k ∈ sched₁.subset i, ∀ i' : Fin H,
      p₁.isActive i' = false → p₂.isActive i' = true →
        net.rInter < dist (net.apPos i') (net.userPos k))
    (hnew_serv : ∀ i' : Fin H, p₁.isActive i' = false → p₂.isActive i' = true →
      (net.servableUsers p₂.isActive i').Nonempty) : ∃ sched₂ : PatternSchedule net p₂,
      (∀ i : { i // p₁.isActive i = true }, sched₂.subset ⟨i.1, hle i.1 i.2⟩ = sched₁.subset i) ∧
      ∀ k, scheduleRateVector net t p₁ sched₁ k ≤ scheduleRateVector net t p₂ sched₂ k := by
  classical
  let sub₂ (j : { j // p₂.isActive j = true }) : Finset (Fin K) := if h1 : p₁.isActive j.1 = true
    then sched₁.subset ⟨j.1, h1⟩ else {Classical.choose (hnew_serv j.1 (Bool.eq_false_iff.mpr h1)
      j.2)}
  let sched₂ : PatternSchedule net p₂ := ⟨sub₂, fun j ↦ (net.isFeasibleSubset_iff ..).mpr <| by
    dsimp only [sub₂]; split_ifs with h1
    · have hf := sched₁.feasible ⟨j.1, h1⟩; refine ⟨feas_nonempty hf, fun k hk ↦ ?_, feas_inj hf⟩
      have hcs := (net.canServe_iff ..).mp ((net.mem_servableUsers_iff ..).mp (feas_sub hf hk))
      exact (net.mem_servableUsers_iff ..).mpr <| (net.canServe_iff ..).mpr ⟨j.2, hcs.2.1,
        fun i' hne hi'₂ ↦ if hp1 : p₁.isActive i' = true then hcs.2.2 i' hne hp1
        else hno_inter ⟨j.1, h1⟩ k hk i' (Bool.eq_false_iff.mpr hp1) hi'₂⟩
    · exact ⟨Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr (Classical.choose_spec
        (hnew_serv j.1 (Bool.eq_false_iff.mpr h1) j.2)),
        (Finset.coe_singleton _).symm ▸ Set.injOn_singleton ..⟩⟩
  refine ⟨sched₂, fun i ↦ by simp [sched₂, sub₂, i.2], fun k ↦ ?_⟩
  by_cases hk : ∃ i, k ∈ sched₁.subset i
  · obtain ⟨i, hki⟩ := hk; rw [scheduleRateVector_apply_of_mem hki, scheduleRateVector_apply_of_mem
      (i := ⟨i.1, hle i.1 i.2⟩) (by simp [sched₂, sub₂, i.2, hki])]; simp [sched₂, sub₂, i.2]
  · exact (scheduleRateVector_apply_of_notMem (not_exists.mp hk)).trans_le
      (scheduleRateVector_nonneg net t p₂ sched₂ k)
/-! ### Proportional Fairness (PF) and Hard Fairness (HF) Utilities -/
/-- Proportional fairness (PF) network utility $\sum_k \log(\bar{\mathbf{r}}[k])$. -/
noncomputable def pfUtility (r : Fin K → ℝ) : ℝ := ∑ k : Fin K, Real.log (r k)
/-- Definitional unfolding of `pfUtility`. -/
theorem pfUtility_def (r : Fin K → ℝ) : pfUtility r = ∑ k : Fin K, Real.log (r k) := by rfl
/-- `pfUtility` is invariant under coordinate permutations. -/
theorem pfUtility_comp_equiv (e : Fin K ≃ Fin K) (r : Fin K → ℝ) :
    pfUtility (r ∘ e) = pfUtility r := by
  simpa [pfUtility_def] using Fintype.sum_equiv e (fun k ↦ Real.log (r (e k))) _ fun _ ↦ rfl
/-- Remark 3: `(1 / K) * pfUtility r = Real.log ((∏ k, r k) ^ (1 / K))` for `0 < K`, `0 < r k`. -/
theorem pfUtility_eq_mul_log_geomMean (hK : 0 < K) {r : Fin K → ℝ} (hr : ∀ k, 0 < r k) :
    (1 / (K : ℝ)) * pfUtility r = Real.log ((∏ k : Fin K, r k) ^ ((1 : ℝ) / K)) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'; apply mul_left_cancel₀ hK0
  rw [← mul_assoc, mul_one_div_cancel hK0, one_mul, Real.log_rpow (Finset.prod_pos fun k _ ↦ hr k),
    ← mul_assoc, mul_one_div_cancel hK0, one_mul, Real.log_prod fun k _ ↦ (hr k).ne', pfUtility_def]
/-- Hard fairness (HF) network utility $\min_k \bar{\mathbf{r}}[k]$ for `0 < K`. -/
def hfUtility (hK : 0 < K) (r : Fin K → ℝ) : ℝ := Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ r
/-- Definitional unfolding of `hfUtility`. -/
theorem hfUtility_def (hK : 0 < K) (r : Fin K → ℝ) :
    hfUtility hK r = Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ r := by rfl
/-- Each user goodput is at least the hard fairness utility. -/
theorem hfUtility_le (hK : 0 < K) (r : Fin K → ℝ) (k : Fin K) : hfUtility hK r ≤ r k :=
  hfUtility_def hK r ▸ Finset.inf'_le r (Finset.mem_univ k)
/-- Universal lower bound characterization of `hfUtility`. -/
theorem le_hfUtility_iff (hK : 0 < K) {r : Fin K → ℝ} {c : ℝ} :
    c ≤ hfUtility hK r ↔ ∀ k : Fin K, c ≤ r k :=
  hfUtility_def hK r ▸ (Finset.le_inf'_iff _ r).trans (by simp)
/-- `hfUtility` is invariant under coordinate permutations. -/
theorem hfUtility_comp_equiv (hK : 0 < K) (e : Fin K ≃ Fin K) (r : Fin K → ℝ) :
    hfUtility hK (r ∘ e) = hfUtility hK r := le_antisymm
  ((le_hfUtility_iff hK).mpr fun k ↦ by simpa using hfUtility_le hK (r ∘ e) (e.symm k))
  ((le_hfUtility_iff hK).mpr fun k ↦ hfUtility_le hK r (e k))
private lemma convex_posOrthant (K : ℕ) : Convex ℝ {r : Fin K → ℝ | ∀ k, 0 < r k} :=
  fun _ hx _ hy _ _ ha hb hab k ↦ (eq_or_lt_of_le ha).elim
    (fun h ↦ by rw [← h, zero_add] at hab; simpa [← h, hab] using hy k)
    fun h ↦ add_pos_of_pos_of_nonneg (mul_pos h (hx k)) (mul_nonneg hb (hy k).le)
/-- `pfUtility` is strictly concave on the strictly positive orthant. -/
theorem strictConcaveOn_pfUtility (K : ℕ) :
    StrictConcaveOn ℝ {r : Fin K → ℝ | ∀ k, 0 < r k} pfUtility := by
  refine ⟨convex_posOrthant K, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin K, x k ≠ y k := by by_contra h; push Not at h; exact hxy (funext h)
  simp only [pfUtility_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun k _ ↦ strictConcaveOn_log_Ioi.concaveOn.2 (hx k) (hy k) ha.le hb.le
    hab) ⟨k₀, Finset.mem_univ k₀, strictConcaveOn_log_Ioi.2 (hx k₀) (hy k₀) hk₀ ha hb hab⟩
/-- `pfUtility` is concave on the strictly positive orthant. -/
theorem concaveOn_pfUtility (K : ℕ) : ConcaveOn ℝ {r : Fin K → ℝ | ∀ k, 0 < r k} pfUtility :=
  (strictConcaveOn_pfUtility K).concaveOn
/-- `hfUtility` is concave on `ℝ^K`. -/
theorem concaveOn_hfUtility (hK : 0 < K) : ConcaveOn ℝ Set.univ (hfUtility hK) :=
  ⟨convex_univ, fun x _ y _ _ _ ha hb _ ↦ (le_hfUtility_iff hK).mpr fun k ↦ add_le_add
    (mul_le_mul_of_nonneg_left (hfUtility_le hK x k) ha)
    (mul_le_mul_of_nonneg_left (hfUtility_le hK y k) hb)⟩
/-- `hfUtility` attains its maximum on nonempty `goodputRegion net t` when `0 < K`. -/
theorem exists_isMaxOn_hf (net : MultiAPNetwork H K L) (t : ℕ)
    (hne : (allInstantRateVectors net t).Nonempty) (hK : 0 < K) :
    ∃ rStar ∈ goodputRegion net t, IsMaxOn (hfUtility hK) (goodputRegion net t) rStar :=
  (isCompact_goodputRegion net t).exists_isMaxOn hne.convexHull (show Continuous (hfUtility hK) from
    (funext (hfUtility_def hK)).symm ▸ Continuous.finset_inf'_apply ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      fun _ _ ↦ continuous_apply _).continuousOn
/-- `pfUtility` attains its maximum on `goodputRegion net t ∩ {r | ∀ k, 0 < r k}`. -/
theorem exists_isMaxOn_pf (net : MultiAPNetwork H K L) (t : ℕ)
    (hpos : ∃ r₀ ∈ goodputRegion net t, ∀ k, 0 < r₀ k) :
    ∃ rStar ∈ goodputRegion net t ∩ {r | ∀ k, 0 < r k},
      IsMaxOn pfUtility (goodputRegion net t ∩ {r | ∀ k, 0 < r k}) rStar := by
  obtain ⟨r₀, hr₀R, hr₀pos⟩ := hpos; by_cases hK : K = 0
  · subst hK; exact ⟨r₀, ⟨hr₀R, hr₀pos⟩, fun r _ ↦ by simp [pfUtility_def]⟩
  · have hKpos : 0 < K := Nat.pos_of_ne_zero hK; let M : ℝ := (L.choose t : ℝ) + 1
    let eps := min (hfUtility hKpos r₀) (Real.exp (pfUtility r₀ - (K : ℝ) * Real.log M - 1))
    have heps : 0 < eps := lt_min (hfUtility_def hKpos r₀ ▸
      (Finset.lt_inf'_iff (s := Finset.univ) _).mpr fun k _ ↦ hr₀pos k) (Real.exp_pos _)
    have hr₀S : r₀ ∈ goodputRegion net t ∩ {r | ∀ k, eps ≤ r k} :=
      ⟨hr₀R, fun k ↦ (min_le_left _ _).trans (hfUtility_le hKpos r₀ k)⟩
    obtain ⟨rStar, hrStarS, hrStarMax⟩ := ((isCompact_goodputRegion net t).inter_right
      (Set.ofPred_forall (p := fun k (r : Fin K → ℝ) ↦ eps ≤ r k) ▸ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_apply _))).exists_isMaxOn ⟨r₀, hr₀S⟩
      (continuousOn_finsetSum Finset.univ fun k _ ↦ Real.continuousOn_log.comp
      (continuous_apply k).continuousOn fun _ hr ↦ (heps.trans_le (hr.2 k)).ne')
    refine ⟨rStar, ⟨hrStarS.1, fun k ↦ heps.trans_le (hrStarS.2 k)⟩, fun r hr ↦ ?_⟩
    by_cases hrS : r ∈ goodputRegion net t ∩ {r | ∀ k, eps ≤ r k}; · exact hrStarMax hrS
    obtain ⟨k₀, hk₀⟩ := not_forall.mp fun h ↦ hrS ⟨hr.1, h⟩
    have hlog := (Real.log_lt_iff_lt_exp (hr.2 k₀)).mpr
      ((lt_of_not_ge hk₀).trans_le (min_le_right _ _))
    have hsum : (∑ j ∈ Finset.univ.erase k₀, Real.log (r j)) ≤ (K : ℝ) * Real.log M :=
      (Finset.sum_le_sum fun j _ ↦ Real.log_le_log (hr.2 j) ((mem_goodputRegion_le_choose hr.1
        j).trans (le_add_of_nonneg_right zero_le_one))).trans <| (Finset.sum_const ..).trans_le <|
        (nsmul_eq_mul ..).trans_le <| mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          (Finset.card_erase_le.trans_eq (Finset.card_univ.trans (Fintype.card_fin K))))
          (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    exact (show pfUtility r < pfUtility r₀ by rw [pfUtility_def, ← Finset.add_sum_erase
      Finset.univ (fun j ↦ Real.log (r j)) (Finset.mem_univ k₀)]; linarith).le.trans
      (hrStarMax hr₀S)
/-- The PF maximizer on `goodputRegion net t ∩ {r | ∀ k, 0 < r k}` is unique. -/
theorem unique_isMaxOn_pf {net : MultiAPNetwork H K L} {t : ℕ} {r₁ r₂ : Fin K → ℝ}
    (hr₁ : r₁ ∈ goodputRegion net t ∩ {r | ∀ k, 0 < r k})
    (hr₂ : r₂ ∈ goodputRegion net t ∩ {r | ∀ k, 0 < r k})
    (hmax₁ : IsMaxOn pfUtility (goodputRegion net t ∩ {r | ∀ k, 0 < r k}) r₁)
    (hmax₂ : IsMaxOn pfUtility (goodputRegion net t ∩ {r | ∀ k, 0 < r k}) r₂) : r₁ = r₂ :=
  ((strictConcaveOn_pfUtility K).subset Set.inter_subset_right
    ((convex_goodputRegion net t).inter (convex_posOrthant K))).eq_of_isMaxOn hmax₁ hmax₂ hr₁ hr₂
/-! ### Equivalent Users, Symmetry, and Quotient Reduction -/
namespace MultiAPNetwork
/-- Two users are equivalent if they share cache profile and AP trans/inter memberships. -/
def EquivalentUsers (net : MultiAPNetwork H K L) (k₁ k₂ : Fin K) : Prop :=
  net.cacheAssign k₁ = net.cacheAssign k₂ ∧ ∀ i : Fin H, (dist (net.apPos i) (net.userPos k₁) ≤
    net.rTrans ↔ dist (net.apPos i) (net.userPos k₂) ≤ net.rTrans) ∧ (dist (net.apPos i)
    (net.userPos k₁) ≤ net.rInter ↔ dist (net.apPos i) (net.userPos k₂) ≤ net.rInter)
/-- Definitional unfolding of `MultiAPNetwork.EquivalentUsers`. -/
theorem equivalentUsers_def (net : MultiAPNetwork H K L) (k₁ k₂ : Fin K) :
    net.EquivalentUsers k₁ k₂ = (net.cacheAssign k₁ = net.cacheAssign k₂ ∧ ∀ i : Fin H,
      (dist (net.apPos i) (net.userPos k₁) ≤ net.rTrans ↔ dist (net.apPos i) (net.userPos k₂) ≤
        net.rTrans) ∧ (dist (net.apPos i) (net.userPos k₁) ≤ net.rInter ↔ dist (net.apPos i)
        (net.userPos k₂) ≤ net.rInter)) := by rfl
/-- Characterization of `MultiAPNetwork.EquivalentUsers`. -/
@[simp] theorem equivalentUsers_iff (net : MultiAPNetwork H K L) (k₁ k₂ : Fin K) :
    net.EquivalentUsers k₁ k₂ ↔ net.cacheAssign k₁ = net.cacheAssign k₂ ∧ ∀ i : Fin H,
      (dist (net.apPos i) (net.userPos k₁) ≤ net.rTrans ↔ dist (net.apPos i) (net.userPos k₂) ≤
        net.rTrans) ∧ (dist (net.apPos i) (net.userPos k₁) ≤ net.rInter ↔ dist (net.apPos i)
        (net.userPos k₂) ≤ net.rInter) := by rw [equivalentUsers_def]
/-- `EquivalentUsers` is an equivalence relation on `Fin K`. -/
theorem equivalence_equivalentUsers (net : MultiAPNetwork H K L) :
    Equivalence net.EquivalentUsers := ⟨fun _ ↦ ⟨rfl, fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩⟩,
  fun h ↦ ⟨h.1.symm, fun i ↦ ⟨(h.2 i).1.symm, (h.2 i).2.symm⟩⟩, fun h₁ h₂ ↦
  ⟨h₁.1.trans h₂.1, fun i ↦ ⟨(h₁.2 i).1.trans (h₂.2 i).1, (h₁.2 i).2.trans (h₂.2 i).2⟩⟩⟩
/-- Canonical `Setoid` induced by `MultiAPNetwork.EquivalentUsers`. -/
def userSetoid (net : MultiAPNetwork H K L) : Setoid (Fin K) :=
  ⟨net.EquivalentUsers, net.equivalence_equivalentUsers⟩
/-- Definitional unfolding of `MultiAPNetwork.userSetoid`. -/
theorem userSetoid_def (net : MultiAPNetwork H K L) :
    net.userSetoid = ⟨net.EquivalentUsers, net.equivalence_equivalentUsers⟩ := by rfl
/-- Equivalence characterization for `MultiAPNetwork.userSetoid`. -/
@[simp] theorem userSetoid_equiv_iff (net : MultiAPNetwork H K L) (k₁ k₂ : Fin K) :
    @HasEquiv.Equiv (Fin K) (@instHasEquivOfSetoid _ net.userSetoid) k₁ k₂ ↔
      net.EquivalentUsers k₁ k₂ := Iff.rfl
/-- Equivalent users have identical `canServe` status under every pattern and AP. -/
theorem canServe_of_equivalent {net : MultiAPNetwork H K L} {p : Fin H → Bool} {i : Fin H}
    {k₁ k₂ : Fin K} (hEq : net.EquivalentUsers k₁ k₂) :
    net.canServe p i k₁ ↔ net.canServe p i k₂ := by
  simp only [canServe_iff]; exact and_congr_right fun _ ↦ and_congr (hEq.2 i).1 (forall_congr'
    fun i' ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ by rw [← not_le, ← not_le, (hEq.2 i').2])
end MultiAPNetwork
/-- Subgroup of user permutations preserving `MultiAPNetwork.EquivalentUsers`. -/
def equivPermSubgroup (net : MultiAPNetwork H K L) : Subgroup (Equiv.Perm (Fin K)) where
  carrier := { σ | ∀ k : Fin K, net.EquivalentUsers k (σ k) }
  mul_mem' h₁ h₂ k := (net.equivalence_equivalentUsers).trans (h₂ k) (h₁ _)
  one_mem' _ := (net.equivalence_equivalentUsers).refl _
  inv_mem' {σ} h k := by simpa using (net.equivalence_equivalentUsers).symm (h (σ⁻¹ k))
private lemma swap_mem_equivPermSubgroup {net : MultiAPNetwork H K L} {k₁ k₂ : Fin K}
    (hEq : net.EquivalentUsers k₁ k₂) : Equiv.swap k₁ k₂ ∈ equivPermSubgroup net := fun k ↦ by
  rcases eq_or_ne k k₁ with rfl | h1; · simpa using hEq
  rcases eq_or_ne k k₂ with rfl | h2; · simpa using (net.equivalence_equivalentUsers).symm hEq
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact (net.equivalence_equivalentUsers).refl k
private lemma permSubset_isFeasible {net : MultiAPNetwork H K L} {p i} {σ : Equiv.Perm (Fin K)}
    (hσ : σ ∈ equivPermSubgroup net) {V : Finset (Fin K)} (hV : net.IsFeasibleSubset p i V) :
    net.IsFeasibleSubset p i (V.map σ.toEmbedding) := by
  rw [Finset.map_eq_image]; exact isFeasible_image hV (fun k hk ↦ (net.canServe_of_equivalent
    (hσ k)).mp ((net.mem_servableUsers_iff ..).mp (feas_sub hV hk))) fun k _ ↦ (hσ k).1.symm
/-- Applying an equivalence-preserving user permutation `σ` to every chosen subset of `sched`. -/
def permSchedule {net : MultiAPNetwork H K L} {p : ActivationPattern H} {σ : Equiv.Perm (Fin K)}
    (hσ : σ ∈ equivPermSubgroup net) (sched : PatternSchedule net p) : PatternSchedule net p where
  subset i := (sched.subset i).map σ.toEmbedding
  feasible i := permSubset_isFeasible hσ (sched.feasible i)
/-- Swapping two equivalent users `k₁` and `k₂` in a pattern schedule. -/
def swapSchedule {net : MultiAPNetwork H K L} {p : ActivationPattern H} {k₁ k₂ : Fin K}
    (hEq : net.EquivalentUsers k₁ k₂) (sched : PatternSchedule net p) : PatternSchedule net p :=
  permSchedule (swap_mem_equivPermSubgroup hEq) sched
/-- Swapping two equivalent users `k₁` and `k₂` preserves `IsFeasibleSubset`. -/
theorem canServe_swap_of_equivalent {net : MultiAPNetwork H K L} {p : Fin H → Bool} {i : Fin H}
    {k₁ k₂ : Fin K} (hEq : net.EquivalentUsers k₁ k₂) {V : Finset (Fin K)}
    (hV : net.IsFeasibleSubset p i V) :
    net.IsFeasibleSubset p i (V.map (Equiv.swap k₁ k₂).toEmbedding) :=
  permSubset_isFeasible (swap_mem_equivPermSubgroup hEq) hV
/-- Bijection on `PatternSchedule net p` induced by an equivalence-preserving permutation `σ`. -/
def permScheduleEquiv {net : MultiAPNetwork H K L} {p : ActivationPattern H}
    {σ : Equiv.Perm (Fin K)} (hσ : σ ∈ equivPermSubgroup net) :
    PatternSchedule net p ≃ PatternSchedule net p where
  toFun := permSchedule hσ; invFun := permSchedule ((equivPermSubgroup net).inv_mem hσ)
  left_inv s := by ext i x; simp [permSchedule, Finset.mem_map_equiv, Equiv.Perm.inv_def]
  right_inv s := by ext i x; simp [permSchedule, Finset.mem_map_equiv, Equiv.Perm.inv_def]
/-- Permuting a schedule acts on `scheduleRateVector` by precomposing with `σ⁻¹`. -/
theorem scheduleRateVector_permSchedule {net : MultiAPNetwork H K L} (t : ℕ)
    (p : ActivationPattern H) {σ : Equiv.Perm (Fin K)} (hσ : σ ∈ equivPermSubgroup net)
    (sched : PatternSchedule net p) : scheduleRateVector net t p (permSchedule hσ sched) =
      scheduleRateVector net t p sched ∘ ⇑σ⁻¹ := funext fun k ↦ by
  by_cases hk : ∃ i, (σ⁻¹ k) ∈ sched.subset i
  · obtain ⟨i, hki⟩ := hk; rw [scheduleRateVector_apply_of_mem (i := i) (by simpa [permSchedule,
      Finset.mem_map_equiv, Equiv.Perm.coe_inv] using hki), Function.comp_apply,
      scheduleRateVector_apply_of_mem hki]; simp [permSchedule]
  · rw [scheduleRateVector_apply_of_notMem fun i hm ↦ hk ⟨i, by simpa [permSchedule,
      Finset.mem_map_equiv, Equiv.Perm.coe_inv] using hm⟩, Function.comp_apply,
      scheduleRateVector_apply_of_notMem (not_exists.mp hk)]
/-- Swapping two equivalent users in a schedule swaps the corresponding rate-vector entries. -/
theorem scheduleRateVector_swapSchedule {net : MultiAPNetwork H K L} (t : ℕ)
    (p : ActivationPattern H) {k₁ k₂ : Fin K} (hEq : net.EquivalentUsers k₁ k₂)
    (sched : PatternSchedule net p) : scheduleRateVector net t p (swapSchedule hEq sched) =
      scheduleRateVector net t p sched ∘ Equiv.swap k₁ k₂ := by
  simpa [swapSchedule, Equiv.Perm.inv_def] using
    scheduleRateVector_permSchedule t p (swap_mem_equivPermSubgroup hEq) sched
private lemma subset_mem_disjoint_of_equivalent {net : MultiAPNetwork H K L}
    {p : ActivationPattern H} (sched : PatternSchedule net p) {k₁ k₂ : Fin K}
    (hEq : net.EquivalentUsers k₁ k₂) {i₁ i₂} (hk₁ : k₁ ∈ sched.subset i₁)
    (hk₂ : k₂ ∈ sched.subset i₂) : k₁ = k₂ := by
  obtain rfl : i₁ = i₂ := Subtype.ext (net.eq_of_canServe ((net.canServe_of_equivalent hEq).mp
    ((net.mem_servableUsers_iff ..).mp (feas_sub (sched.feasible i₁) hk₁)))
    ((net.mem_servableUsers_iff ..).mp (feas_sub (sched.feasible i₂) hk₂)))
  exact feas_inj (sched.feasible i₁) hk₁ hk₂ hEq.1
/-- Mutual exclusion: distinct equivalent users cannot both have nonzero instantaneous rate. -/
theorem equivalent_users_mutual_exclusion {net : MultiAPNetwork H K L} (t : ℕ)
    {p : ActivationPattern H} (sched : PatternSchedule net p) {k₁ k₂ : Fin K}
    (hEq : net.EquivalentUsers k₁ k₂) (hne : k₁ ≠ k₂) :
    scheduleRateVector net t p sched k₁ = 0 ∨ scheduleRateVector net t p sched k₂ = 0 := by
  by_contra! h; exact hne (subset_mem_disjoint_of_equivalent sched hEq
    (not_forall_not.mp fun h1 ↦ h.1 (scheduleRateVector_apply_of_notMem h1)).choose_spec
    (not_forall_not.mp fun h2 ↦ h.2 (scheduleRateVector_apply_of_notMem h2)).choose_spec)
/-- Goodput region is invariant under equivalence-preserving coordinate permutations. -/
theorem goodputRegion_perm_mem {net : MultiAPNetwork H K L} {t : ℕ} {σ : Equiv.Perm (Fin K)}
    (hσ : σ ∈ equivPermSubgroup net) {r : Fin K → ℝ} (hr : r ∈ goodputRegion net t) :
    r ∘ ⇑σ ∈ goodputRegion net t := by
  let Lmap : (Fin K → ℝ) →ₗ[ℝ] (Fin K → ℝ) := ⟨⟨fun v ↦ v ∘ ⇑σ, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  refine convexHull_mono (s := Lmap '' allInstantRateVectors net t) ?_
    (Lmap.image_convexHull _ ▸ Set.mem_image_of_mem Lmap hr); rintro _ ⟨_, ⟨⟨p, sched⟩, rfl⟩, rfl⟩
  refine ⟨⟨p, permSchedule ((equivPermSubgroup net).inv_mem hσ) sched⟩, ?_⟩; simpa [Lmap] using
    scheduleRateVector_permSchedule t p ((equivPermSubgroup net).inv_mem hσ) sched
/-- Goodput region is invariant under swapping two equivalent users. -/
theorem goodputRegion_swap_mem {net : MultiAPNetwork H K L} {t : ℕ} {k₁ k₂ : Fin K}
    (hEq : net.EquivalentUsers k₁ k₂) {r : Fin K → ℝ} (hr : r ∈ goodputRegion net t) :
    r ∘ Equiv.swap k₁ k₂ ∈ goodputRegion net t :=
  goodputRegion_perm_mem (swap_mem_equivPermSubgroup hEq) hr
/-- Any proportional-fairness maximizer assigns equal goodput to equivalent users. -/
theorem pf_optimal_eq_on_equivalent {net : MultiAPNetwork H K L} {t : ℕ} {rStar : Fin K → ℝ}
    (hr : rStar ∈ goodputRegion net t ∩ {r | ∀ k, 0 < r k})
    (hmax : IsMaxOn pfUtility (goodputRegion net t ∩ {r | ∀ k, 0 < r k}) rStar)
    {k₁ k₂ : Fin K} (hEq : net.EquivalentUsers k₁ k₂) : rStar k₁ = rStar k₂ := by
  have h := congrFun (unique_isMaxOn_pf ⟨goodputRegion_swap_mem hEq hr.1, fun _ ↦ hr.2 _⟩ hr
    (fun v hv ↦ (hmax hv).trans_eq (pfUtility_comp_equiv (Equiv.swap k₁ k₂) rStar).symm) hmax) k₁
  simpa using h.symm
/-- Averaging a maximizer over `equivPermSubgroup` yields a symmetric maximizer in `S`. -/
theorem exists_symmetric_isMaxOn {net : MultiAPNetwork H K L} {S : Set (Fin K → ℝ)}
    (hSconv : Convex ℝ S) (hSperm : ∀ σ ∈ equivPermSubgroup net, ∀ r ∈ S, r ∘ ⇑σ ∈ S)
    {f : (Fin K → ℝ) → ℝ} (hf : ConcaveOn ℝ S f)
    (hfinv : ∀ σ ∈ equivPermSubgroup net, ∀ r ∈ S, f (r ∘ ⇑σ) = f r)
    {rStar : Fin K → ℝ} (hrStar : rStar ∈ S) (hmax : IsMaxOn f S rStar) :
    ∃ rSym ∈ S, IsMaxOn f S rSym ∧ f rSym = f rStar ∧
      ∀ k₁ k₂, net.EquivalentUsers k₁ k₂ → rSym k₁ = rSym k₂ := by
  classical
  let G := equivPermSubgroup net; have : Nonempty G := ⟨1⟩; let w : ℝ := (Fintype.card G : ℝ)⁻¹
  have hw0 : 0 ≤ w := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw1 : ∑ _σ : G, w = 1 := by simp [w, Fintype.card_ne_zero]
  let rSym : Fin K → ℝ := ∑ σ : G, w • (rStar ∘ ⇑σ.1)
  have hrSymS : rSym ∈ S := hSconv.sum_mem (fun _ _ ↦ hw0) hw1 fun σ _ ↦ hSperm σ.1 σ.2 _ hrStar
  have hle : f rStar ≤ f rSym := (by simp [fun σ : G ↦ hfinv σ.1 σ.2 _ hrStar, w,
    Fintype.card_ne_zero] : ∑ σ : G, w • f (rStar ∘ ⇑σ.1) = f rStar).symm.trans_le
    (hf.le_map_sum (fun _ _ ↦ hw0) hw1 fun σ _ ↦ hSperm σ.1 σ.2 _ hrStar)
  refine ⟨rSym, hrSymS, fun r hr ↦ (hmax hr).trans hle, le_antisymm (hmax hrSymS) hle, fun k₁ k₂
    hEq ↦ ?_⟩; let τ : G := ⟨Equiv.swap k₁ k₂, swap_mem_equivPermSubgroup hEq⟩
  simpa [τ] using (congrFun (funext fun k ↦ by
    simp only [rSym, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ ↦ rfl : rSym ∘ ⇑τ.1 = rSym) k₁).symm
/-- Every symmetric goodput vector is realized by a swap-invariant `StationaryPolicy`. -/
theorem exists_equivInvariant_stationaryPolicy {net : MultiAPNetwork H K L} {t : ℕ}
    {rSym : Fin K → ℝ} (hr : rSym ∈ goodputRegion net t)
    (hsym : ∀ k₁ k₂, net.EquivalentUsers k₁ k₂ → rSym k₁ = rSym k₂) :
    ∃ π : StationaryPolicy net, stationaryGoodput net t π = rSym ∧
      ∀ (p : ActivationPattern H) (sched : PatternSchedule net p) {k₁ k₂ : Fin K}
        (hEq : net.EquivalentUsers k₁ k₂),
        π.weight p (swapSchedule hEq sched) = π.weight p sched := by
  classical
  obtain ⟨π₀, hπ₀⟩ := mem_goodputRegion_iff_stationary.mp hr
  let G := equivPermSubgroup net; have : Nonempty G := ⟨1⟩; let w : ℝ := (Fintype.card G : ℝ)⁻¹
  have hw : w * Fintype.card G = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let wt (p) (s : PatternSchedule net p) : ℝ := w * ∑ σ : G, π₀.weight p (permSchedule σ.2 s)
  have hsum1 (σ : G) : (∑ p, ∑ s, π₀.weight p (permSchedule σ.2 s)) = 1 := (Finset.sum_congr rfl
    fun p _ ↦ Fintype.sum_equiv (permScheduleEquiv σ.2) _ _ fun _ ↦ rfl).trans π₀.sum_eq_one
  refine ⟨⟨wt, fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg
    fun _ _ ↦ π₀.nonneg _ _), by simp only [wt, ← Finset.mul_sum]; rw [(Finset.sum_congr rfl fun _
      _ ↦ Finset.sum_comm).trans Finset.sum_comm]; simp [hsum1, hw]⟩, ?_, fun p s k₁ k₂ hEq ↦
    congrArg (w * ·) (Fintype.sum_equiv (Equiv.mulRight ⟨Equiv.swap k₁ k₂,
      swap_mem_equivPermSubgroup hEq⟩) _ _ fun _ ↦ congrArg _ (by
        ext i x; simp only [swapSchedule, permSchedule, Finset.mem_map_equiv]; rfl))⟩
  rw [stationaryGoodput_def]; funext k; simp only [wt, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
  rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
  have hσ (σ : G) : (∑ p, ∑ s, π₀.weight p (permSchedule σ.2 s) *
      scheduleRateVector net t p s k) = rSym k := by
    rw [← hsym (σ.1 k) k ((net.equivalence_equivalentUsers).symm (σ.2 k)), ← hπ₀,
      stationaryGoodput_def]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun p _ ↦ Fintype.sum_equiv (permScheduleEquiv σ.2) _ _ fun s ↦ ?_
    dsimp [permScheduleEquiv]; rw [scheduleRateVector_permSchedule t p σ.2 s]; simp
  simp_rw [hσ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hw, one_mul]
/-- Equivalence-symmetric HF maximizer existence. -/
theorem exists_symmetric_isMaxOn_hf (net : MultiAPNetwork H K L) (t : ℕ)
    (hne : (allInstantRateVectors net t).Nonempty) (hK : 0 < K) :
    ∃ rSym ∈ goodputRegion net t, IsMaxOn (hfUtility hK) (goodputRegion net t) rSym ∧
      ∀ k₁ k₂, net.EquivalentUsers k₁ k₂ → rSym k₁ = rSym k₂ :=
  let ⟨_, hrStar, hmax⟩ := exists_isMaxOn_hf net t hne hK
  let ⟨rSym, hrSym, hmaxSym, _, hsym⟩ := exists_symmetric_isMaxOn (convex_goodputRegion net t)
    (fun _ hσ _ hr ↦ goodputRegion_perm_mem hσ hr) ((concaveOn_hfUtility hK).subset
    (Set.subset_univ _) (convex_goodputRegion net t))
    (fun σ _ r _ ↦ hfUtility_comp_equiv hK σ r) hrStar hmax; ⟨rSym, hrSym, hmaxSym, hsym⟩
/-- Equivalence-symmetric PF maximizer existence. -/
theorem exists_symmetric_isMaxOn_pf (net : MultiAPNetwork H K L) (t : ℕ)
    (hpos : ∃ r₀ ∈ goodputRegion net t, ∀ k, 0 < r₀ k) :
    ∃ rSym ∈ goodputRegion net t ∩ {r | ∀ k, 0 < r k},
      IsMaxOn pfUtility (goodputRegion net t ∩ {r | ∀ k, 0 < r k}) rSym ∧
      ∀ k₁ k₂, net.EquivalentUsers k₁ k₂ → rSym k₁ = rSym k₂ :=
  let ⟨rStar, hrStar, hmax⟩ := exists_isMaxOn_pf net t hpos
  ⟨rStar, hrStar, hmax, fun _ _ hEq ↦ pf_optimal_eq_on_equivalent hrStar hmax hEq⟩
/-- Number of user equivalence classes in `net`. -/
noncomputable def userEquivClassCount (net : MultiAPNetwork H K L) : ℕ := by
  classical
  exact Fintype.card (Quotient net.userSetoid)
/-- Equivalence between user equivalence classes and `Fin (userEquivClassCount net)`. -/
noncomputable def reducedNetworkEquiv (net : MultiAPNetwork H K L) :
    Quotient net.userSetoid ≃ Fin (userEquivClassCount net) := by
  classical
  exact Fintype.equivFin (Quotient net.userSetoid)
/-- Map user `k : Fin K` to its equivalence-class index `Fin (userEquivClassCount net)`. -/
noncomputable def classOf (net : MultiAPNetwork H K L) (k : Fin K) :
    Fin (userEquivClassCount net) := reducedNetworkEquiv net (Quotient.mk net.userSetoid k)
/-- Canonical representative user in `Fin K` for equivalence class `q`. -/
noncomputable def repOf (net : MultiAPNetwork H K L) (q : Fin (userEquivClassCount net)) :
    Fin K := ((reducedNetworkEquiv net).symm q).out
private lemma classOf_repOf (net : MultiAPNetwork H K L) (q) : classOf net (repOf net q) = q := by
  rw [classOf, repOf, Quotient.out_eq, Equiv.apply_symm_apply]
private lemma classOf_eq_iff (net : MultiAPNetwork H K L) (k₁ k₂) :
    classOf net k₁ = classOf net k₂ ↔ net.EquivalentUsers k₁ k₂ := by
  rw [classOf, classOf, (reducedNetworkEquiv net).apply_eq_iff_eq, Quotient.eq]; rfl
private lemma equiv_repOf_classOf (net : MultiAPNetwork H K L) (k) :
    net.EquivalentUsers (repOf net (classOf net k)) k :=
  (classOf_eq_iff net _ k).mp (classOf_repOf net (classOf net k))
/-- Cardinality of equivalence class `q : Fin (userEquivClassCount net)`. -/
noncomputable def classCard (net : MultiAPNetwork H K L) (q : Fin (userEquivClassCount net)) :
    ℕ := (Finset.univ.filter fun k : Fin K ↦ classOf net k = q).card
private lemma classCard_pos (net : MultiAPNetwork H K L) (q) : 0 < classCard net q :=
  Finset.card_pos.mpr ⟨repOf net q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, classOf_repOf net q⟩⟩
/-- Reduced network retaining one representative user per equivalence class. -/
noncomputable def reducedNetwork (net : MultiAPNetwork H K L) :
    MultiAPNetwork H (userEquivClassCount net) L where
  apPos := net.apPos; userPos q := net.userPos (repOf net q); rTrans := net.rTrans
  rInter := net.rInter; cacheAssign q := net.cacheAssign (repOf net q)
  rTrans_nonneg := net.rTrans_nonneg; rTrans_le_rInter := net.rTrans_le_rInter
private lemma reduced_canServe_iff {net : MultiAPNetwork H K L} {p i q} :
    (reducedNetwork net).canServe p i q ↔ net.canServe p i (repOf net q) := by
  simp [reducedNetwork, MultiAPNetwork.canServe_iff]
/-- Linear expansion map spreading each class representative's rate equally across its class. -/
noncomputable def expandRateVector (net : MultiAPNetwork H K L) :
    (Fin (userEquivClassCount net) → ℝ) →ₗ[ℝ] (Fin K → ℝ) where
  toFun r_red k := r_red (classOf net k) / (classCard net (classOf net k) : ℝ)
  map_add' _ _ := funext fun _ ↦ add_div _ _ _; map_smul' _ _ := funext fun _ ↦ mul_div_assoc _ _ _
/-- Linear collapse map summing user rates within each equivalence class. -/
noncomputable def collapseRateVector (net : MultiAPNetwork H K L) :
    (Fin K → ℝ) →ₗ[ℝ] (Fin (userEquivClassCount net) → ℝ) where
  toFun r q := ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ classOf net k = q), r k
  map_add' _ _ := funext fun _ ↦ Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ ↦ by simp [Finset.mul_sum]
private lemma expand_collapse_of_sym (net : MultiAPNetwork H K L) {r : Fin K → ℝ}
    (hsym : ∀ k₁ k₂, net.EquivalentUsers k₁ k₂ → r k₁ = r k₂) :
    expandRateVector net (collapseRateVector net r) = r := by
  funext k; dsimp only [expandRateVector, collapseRateVector, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_congr rfl fun k' hk' ↦ hsym k' k ((classOf_eq_iff net k' k).mp
    (Finset.mem_filter.mp hk').2), Finset.sum_const, nsmul_eq_mul, ← classCard,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (classCard_pos net _).ne')]
private lemma collapse_expand (net : MultiAPNetwork H K L) (r_red) :
    collapseRateVector net (expandRateVector net r_red) = r_red := by
  funext q; dsimp only [collapseRateVector, expandRateVector, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2], Finset.sum_const,
    nsmul_eq_mul, ← classCard, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (classCard_pos net q).ne')]
/-- Every expanded reduced-network goodput vector belongs to `goodputRegion net t`. -/
theorem reduced_expanded_mem_goodputRegion {net : MultiAPNetwork H K L} {t : ℕ}
    {r_red : Fin (userEquivClassCount net) → ℝ}
    (hr : r_red ∈ goodputRegion (reducedNetwork net) t) :
    expandRateVector net r_red ∈ goodputRegion net t := by
  classical
  refine convexHull_min ?_ (convex_goodputRegion net t)
    ((expandRateVector net).image_convexHull _ ▸ Set.mem_image_of_mem _ hr)
  rintro _ ⟨_, ⟨⟨p, sched_red⟩, rfl⟩, rfl⟩
  let sched₀ : PatternSchedule net p := ⟨fun i ↦ (sched_red.subset i).image (repOf net), fun i ↦
    isFeasible_image (sched_red.feasible i) (fun q hq ↦ reduced_canServe_iff.mp
      ((reducedNetwork net).mem_servableUsers_iff .. |>.mp (feas_sub (sched_red.feasible i) hq)))
      fun _ _ ↦ rfl⟩; let r₀ := scheduleRateVector net t p sched₀
  have hrep_inj : Function.Injective (repOf net) := fun q₁ q₂ h ↦
    (classOf_repOf net q₁).symm.trans ((congrArg (classOf net) h).trans (classOf_repOf net q₂))
  have hcol : collapseRateVector net r₀ =
      scheduleRateVector (reducedNetwork net) t p sched_red := funext fun q ↦ by
    dsimp only [collapseRateVector, LinearMap.coe_mk, AddHom.coe_mk, r₀]
    rw [Finset.sum_eq_single (repOf net q)]
    · by_cases hq : ∃ i, q ∈ sched_red.subset i
      · obtain ⟨i, hqi⟩ := hq
        rw [scheduleRateVector_apply_of_mem (Finset.mem_image_of_mem _ hqi),
          scheduleRateVector_apply_of_mem hqi, Finset.card_image_of_injective _ hrep_inj]
      · push Not at hq; rw [scheduleRateVector_apply_of_notMem hq,
          scheduleRateVector_apply_of_notMem fun i hi ↦
            let ⟨q', hq', he⟩ := Finset.mem_image.mp hi; hq i (hrep_inj he ▸ hq')]
    · intro k hk hne; refine scheduleRateVector_apply_of_notMem fun i hi ↦ hne ?_
      obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp hi
      rw [(classOf_repOf net q').symm.trans (Finset.mem_filter.mp hk).2]
    · exact fun h ↦ False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, classOf_repOf net q⟩))
  let G := equivPermSubgroup net; have : Nonempty G := ⟨1⟩; let w : ℝ := (Fintype.card G : ℝ)⁻¹
  have hw1 : ∑ _ : G, w = 1 := by simp [w, Fintype.card_ne_zero]
  let rSym : Fin K → ℝ := ∑ σ : G, w • (r₀ ∘ ⇑σ.1)
  have hsym : ∀ k₁ k₂, net.EquivalentUsers k₁ k₂ → rSym k₁ = rSym k₂ := fun k₁ k₂ hEq ↦ by
    let τ : G := ⟨Equiv.swap k₁ k₂, swap_mem_equivPermSubgroup hEq⟩
    simpa [τ] using (congrFun (funext fun k ↦ by
      simp only [rSym, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ ↦ rfl : rSym ∘ ⇑τ.1 = rSym) k₁).symm
  have hcol_sym : collapseRateVector net rSym = collapseRateVector net r₀ := by
    have hperm (σ : G) : collapseRateVector net (r₀ ∘ ⇑σ.1) = collapseRateVector net r₀ :=
      funext fun q ↦ by
        dsimp only [collapseRateVector, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
        exact Finset.sum_equiv σ.1 (fun k ↦ by rw [Finset.mem_filter, Finset.mem_filter,
          (classOf_eq_iff net k (σ.1 k)).mpr (σ.2 k)]; simp) fun _ _ ↦ rfl
    simp only [rSym, map_sum, LinearMap.map_smul, hperm, ← Finset.sum_smul, hw1, one_smul]
  dsimp only; rw [← hcol, ← hcol_sym, expand_collapse_of_sym net hsym]
  exact (convex_goodputRegion net t).sum_mem (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hw1
    fun σ _ ↦ goodputRegion_perm_mem σ.2 (subset_convexHull ℝ _ ⟨⟨p, sched₀⟩, rfl⟩)
/-- Every symmetric goodput vector in `goodputRegion net t` expands its collapsed vector. -/
theorem sym_goodput_mem_expandedReduced {net : MultiAPNetwork H K L} {t : ℕ} {r : Fin K → ℝ}
    (hr : r ∈ goodputRegion net t) (hsym : ∀ k₁ k₂, net.EquivalentUsers k₁ k₂ → r k₁ = r k₂) :
    collapseRateVector net r ∈ goodputRegion (reducedNetwork net) t ∧
      expandRateVector net (collapseRateVector net r) = r := by
  refine ⟨convexHull_min ?_ (convex_goodputRegion (reducedNetwork net) t)
    ((collapseRateVector net).image_convexHull _ ▸ Set.mem_image_of_mem _ hr),
    expand_collapse_of_sym net hsym⟩; rintro _ ⟨_, ⟨⟨p, sched⟩, rfl⟩, rfl⟩
  let sched_red : PatternSchedule (reducedNetwork net) p := ⟨fun i ↦ (sched.subset i).image
    (classOf net), fun i ↦ isFeasible_image (sched.feasible i) (fun k hk ↦ reduced_canServe_iff.mpr
    ((net.canServe_of_equivalent (equiv_repOf_classOf net k)).mpr ((net.mem_servableUsers_iff ..).mp
    (feas_sub (sched.feasible i) hk)))) fun k _ ↦ (equiv_repOf_classOf net k).1⟩
  refine subset_convexHull ℝ _ (mem_allInstantRateVectors_iff.mpr ⟨p, sched_red, funext fun q ↦ ?_⟩)
  dsimp only [collapseRateVector, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hq : ∃ i, q ∈ sched_red.subset i
  · obtain ⟨i, hqi⟩ := hq; obtain ⟨k₀, hk₀, hkq₀⟩ := Finset.mem_image.mp hqi
    rw [scheduleRateVector_apply_of_mem hqi, Finset.card_image_of_injOn (fun k₁ hk₁ k₂ hk₂ heq ↦
      feas_inj (sched.feasible i) hk₁ hk₂ ((classOf_eq_iff net k₁ k₂).mp heq).1),
      ← scheduleRateVector_apply_of_mem hk₀]; symm; refine Finset.sum_eq_single k₀
      (fun k hk hne ↦ scheduleRateVector_apply_of_notMem fun j hkj ↦ hne
        (subset_mem_disjoint_of_equivalent sched ((classOf_eq_iff net k k₀).mp
          ((Finset.mem_filter.mp hk).2.trans hkq₀.symm)) hkj hk₀))
      fun hk0 ↦ False.elim (hk0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkq₀⟩))
  · push Not at hq; rw [scheduleRateVector_apply_of_notMem hq]; symm; exact Finset.sum_eq_zero
      fun k hk ↦ scheduleRateVector_apply_of_notMem fun j hkj ↦ hq j ((Finset.mem_filter.mp hk).2 ▸
        Finset.mem_image_of_mem _ hkj)
/-- Bijection between symmetric goodput vectors and reduced-network goodput vectors. -/
noncomputable def symGoodputEquiv (net : MultiAPNetwork H K L) (t : ℕ) :
    { r : Fin K → ℝ // r ∈ goodputRegion net t ∧ ∀ k₁ k₂, net.EquivalentUsers k₁ k₂ → r k₁ = r k₂ }
      ≃ goodputRegion (reducedNetwork net) t where
  toFun r := ⟨collapseRateVector net r.1, (sym_goodput_mem_expandedReduced r.2.1 r.2.2).1⟩
  invFun r_red := ⟨expandRateVector net r_red.1, reduced_expanded_mem_goodputRegion r_red.2,
    fun _ _ hEq ↦ by simp [expandRateVector, (classOf_eq_iff net _ _).mpr hEq]⟩
  left_inv r := Subtype.ext (expand_collapse_of_sym net r.2.2)
  right_inv r_red := Subtype.ext (collapse_expand net r_red.1)
private lemma sSup_image_subset_eq {α β : Type*} {f : α → β} {g : β → ℝ} {S : Set α} {T : Set β}
    (hsub : f '' S ⊆ T) {b₀ : β} (hb₀ : b₀ ∈ T) (hmax : IsMaxOn g T b₀) {a₀ : α} (ha₀ : a₀ ∈ S)
    (hfa₀ : f a₀ = b₀) : sSup ((g ∘ f) '' S) = sSup (g '' T) := by
  have hbdd : BddAbove (g '' T) := ⟨g b₀, fun _ ⟨_, hb, h⟩ ↦ h ▸ hmax hb⟩
  exact le_antisymm (csSup_le_csSup hbdd ⟨_, ⟨a₀, ha₀, rfl⟩⟩ (Set.image_comp g f S ▸ Set.image_mono
    hsub)) (csSup_le ⟨g b₀, ⟨b₀, hb₀, rfl⟩⟩ fun _ ⟨_, hb, h⟩ ↦ h ▸ (hmax hb).trans
    (hfa₀ ▸ le_csSup (hbdd.mono (Set.image_comp g f S ▸ Set.image_mono hsub)) ⟨a₀, ha₀, rfl⟩))
/-- Optimal HF utility over `reducedNetwork net` equals optimal HF utility over `net`. -/
theorem reduced_hf_sup_eq (net : MultiAPNetwork H K L) (t : ℕ)
    (hne : (allInstantRateVectors net t).Nonempty) (hK : 0 < K) :
    sSup ((hfUtility hK ∘ expandRateVector net) '' goodputRegion (reducedNetwork net) t) =
      sSup (hfUtility hK '' goodputRegion net t) :=
  let ⟨_, hrSym, hmax, hsym⟩ := exists_symmetric_isMaxOn_hf net t hne hK
  let ⟨hred_mem, hexp⟩ := sym_goodput_mem_expandedReduced hrSym hsym
  sSup_image_subset_eq (fun _ ⟨_, hr, h⟩ ↦ h ▸ reduced_expanded_mem_goodputRegion hr)
    hrSym hmax hred_mem hexp
/-- Optimal PF utility over `reducedNetwork net` equals optimal PF utility over `net`. -/
theorem reduced_pf_sup_eq (net : MultiAPNetwork H K L) (t : ℕ)
    (hpos : ∃ r₀ ∈ goodputRegion net t, ∀ k, 0 < r₀ k) : sSup ((pfUtility ∘ expandRateVector net) ''
      {r_red ∈ goodputRegion (reducedNetwork net) t | ∀ q, 0 < r_red q}) =
      sSup (pfUtility '' (goodputRegion net t ∩ {r | ∀ k, 0 < r k})) :=
  let ⟨_, hrSym, hmax, hsym⟩ := exists_symmetric_isMaxOn_pf net t hpos
  let ⟨hred_mem, hexp⟩ := sym_goodput_mem_expandedReduced hrSym.1 hsym
  sSup_image_subset_eq (fun _ ⟨_, ⟨hr, hp⟩, h⟩ ↦ h ▸ ⟨reduced_expanded_mem_goodputRegion hr,
    fun _ ↦ div_pos (hp _) (Nat.cast_pos.mpr (classCard_pos net _))⟩) hrSym hmax ⟨hred_mem,
    fun q ↦ Finset.sum_pos (fun k _ ↦ hrSym.2 k)
      ⟨repOf net q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, classOf_repOf net q⟩⟩⟩ hexp
end Papers.arxiv_2603_28372
