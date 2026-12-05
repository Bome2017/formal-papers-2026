module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamya Alif, Raian Tasnim Saoda, Sumaiya
   Afrin, Md. Rawha Siddiqi Riad, Md. Tanzeem Rahat, Md Manzurul Hasan, "Competitive Analysis of
   Online Facility Assignment Algorithms on Discrete Grid Graphs: Performance Bounds and
   Remediation Strategies", arXiv:2602.05953, https://arxiv.org/abs/2602.05953. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2602_05953.BMCF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Universal Constant Competitive-Ratio Upper Bound for BMCF on the Section 5.7 Three-Facility Setup

This module proves the core structural upper bound underlying our formal refutation of Lemma
`lem:bmcf-lb` (`main.tex:490-508`) in `arXiv:2602.05953`.

On the 3-facility grid setup `threeFacilityInstance f₀ f₁ f₂ C` (`main.tex:480-487`) with
`d(f₀, f₁) = 1`, `d(f₁, f₂) = Δ ≥ 3`, and uniform capacity `C`, we prove for **every** valid
BMCF execution `exec` (arbitrary batching parameters `(B, τ)`, timestamps, and tie-breaking):

- `bmcf_threeFacility_upper_bound`:
  `(Δ - 2) * exec.totalCost ≤ (5 * Δ + 6) * OPT(σ)` (hence competitive ratio `≤ 21` for all
  `Δ ≥ 3` and `< 8` for all `Δ ≥ 8`).
- `bmcf_threeFacility_eq_opt_of_large_delta`:
  whenever `2 * C + 3 ≤ Δ` and `OPT(σ) ≤ C`, `exec.totalCost = OPT(σ) ≤ C`.
-/

public section

namespace Papers.arxiv_2602_05953

/-! ### Three-Facility Instance Setup (`main.tex:480-487`) -/

/-- The 3-facility grid OFA instance of Section 5.7 (`main.tex:480-487`): facilities `f₀, f₁, f₂`
each with capacity `C`. -/
def threeFacilityInstance {r c : ℕ} (f₀ f₁ f₂ : Fin r × Fin c) (C : ℕ) : OFAInstance r c 3 where
  loc := ![f₀, f₁, f₂]
  cap := ![C, C, C]

/-- Facility locations of `threeFacilityInstance`. -/
theorem threeFacilityInstance_loc {r c : ℕ} (f₀ f₁ f₂ : Fin r × Fin c) (C : ℕ) :
    (threeFacilityInstance f₀ f₁ f₂ C).loc = ![f₀, f₁, f₂] := by rfl

/-- Facility capacities of `threeFacilityInstance`. -/
theorem threeFacilityInstance_cap {r c : ℕ} (f₀ f₁ f₂ : Fin r × Fin c) (C : ℕ) :
    (threeFacilityInstance f₀ f₁ f₂ C).cap = ![C, C, C] := by rfl

/-- Sum of capacities of `threeFacilityInstance f₀ f₁ f₂ C` equals `3 * C`. -/
theorem threeFacilityInstance_sum_cap {r c : ℕ} (f₀ f₁ f₂ : Fin r × Fin c) (C : ℕ) :
    ∑ f : Fin 3, (threeFacilityInstance f₀ f₁ f₂ C).cap f = 3 * C := by
  simp only [threeFacilityInstance, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  omega

/-- Every near facility (`a ∈ {0, 1}`) lies at Manhattan distance at least `Δ - 1` from `f₂`. -/
theorem threeFacility_near_to_far_ge {r c C Δ : ℕ} {f₀ f₁ f₂ : Fin r × Fin c}
    (h01 : manhattanDist f₀ f₁ = 1) (h12 : manhattanDist f₁ f₂ = Δ) {a : Fin 3} (ha : a ≠ 2) :
    Δ - 1 ≤ manhattanDist ((threeFacilityInstance f₀ f₁ f₂ C).loc a) f₂ := by
  fin_cases a
  · simp only [threeFacilityInstance, Fin.zero_eta, Matrix.cons_val_zero]
    have htri := manhattanDist_triangle f₁ f₀ f₂
    rw [manhattanDist_comm f₁ f₀, h01, h12] at htri
    omega
  · simp only [threeFacilityInstance, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, h12]
    omega
  · exact absurd rfl ha

/-! ### Single-Batch Perturbation Lemmas for Within-Batch Optimality -/

private theorem assignCount_update_eq {k len : ℕ} (φ : Fin len → Fin k)
    (i : Fin len) (f₀ g : Fin k) :
    OFAInstance.assignCount (Function.update φ i f₀) g =
      OFAInstance.assignCount φ g + (if f₀ = g then 1 else 0) - (if φ i = g then 1 else 0) := by
  classical
  rw [OFAInstance.assignCount_eq_card_filter, OFAInstance.assignCount_eq_card_filter,
    Finset.card_filter, Finset.card_filter]
  have h1 := Finset.add_sum_erase Finset.univ
    (fun t : Fin len => if Function.update φ i f₀ t = g then 1 else 0) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun t : Fin len => if φ t = g then 1 else 0) (Finset.mem_univ i)
  have hrest :
      ∑ t ∈ Finset.univ.erase i, (if Function.update φ i f₀ t = g then 1 else 0) =
        ∑ t ∈ Finset.univ.erase i, (if φ t = g then 1 else 0) :=
    Finset.sum_congr rfl fun t ht => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  rw [Function.update_self] at h1
  omega

private theorem batch_optimal_move_le {r c k len : ℕ} {inst : OFAInstance r c k}
    {rem : Fin k → ℕ} {U : Fin len → Fin r × Fin c} {φ : Fin len → Fin k}
    (hopt : inst.IsOptimalForCap rem U φ) (i : Fin len) {f : Fin k}
    (hspare : OFAInstance.assignCount φ f < rem f) :
    manhattanDist (U i) (inst.loc (φ i)) ≤ manhattanDist (U i) (inst.loc f) := by
  obtain ⟨hfeas, hmin⟩ := (inst.isOptimalForCap_iff).mp hopt
  let ψ : Fin len → Fin k := Function.update φ i f
  have hψ_feas : OFAInstance.IsFeasibleForCap rem ψ := by
    rw [OFAInstance.isFeasibleForCap_iff]
    intro g
    rw [assignCount_update_eq]
    have hg := (OFAInstance.isFeasibleForCap_iff).mp hfeas g
    by_cases hfg : f = g
    · subst hfg; simp only [↓reduceIte]; omega
    · simp only [hfg, ↓reduceIte, add_zero]; omega
  have hle := hmin ψ hψ_feas
  rw [OFAInstance.assignmentCost_eq_sum, OFAInstance.assignmentCost_eq_sum] at hle
  have h1 := Finset.add_sum_erase Finset.univ
    (fun t : Fin len => manhattanDist (U t) (inst.loc (φ t))) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun t : Fin len => manhattanDist (U t) (inst.loc (ψ t))) (Finset.mem_univ i)
  have hrest :
      ∑ t ∈ Finset.univ.erase i, manhattanDist (U t) (inst.loc (ψ t)) =
        ∑ t ∈ Finset.univ.erase i, manhattanDist (U t) (inst.loc (φ t)) :=
    Finset.sum_congr rfl fun t ht => by
      simp only [ψ, Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  have hψi : ψ i = f := Function.update_self i f φ
  rw [hψi] at h2
  omega

private theorem batch_optimal_swap_le {r c k len : ℕ} {inst : OFAInstance r c k}
    {rem : Fin k → ℕ} {U : Fin len → Fin r × Fin c} {φ : Fin len → Fin k}
    (hopt : inst.IsOptimalForCap rem U φ) (i₁ i₂ : Fin len) :
    manhattanDist (U i₁) (inst.loc (φ i₁)) + manhattanDist (U i₂) (inst.loc (φ i₂)) ≤
      manhattanDist (U i₁) (inst.loc (φ i₂)) + manhattanDist (U i₂) (inst.loc (φ i₁)) := by
  by_cases heq : i₁ = i₂
  · subst heq; exact le_rfl
  obtain ⟨hfeas, hmin⟩ := (inst.isOptimalForCap_iff).mp hopt
  let ψ : Fin len → Fin k := Function.update (Function.update φ i₁ (φ i₂)) i₂ (φ i₁)
  have hψ_count : ∀ g : Fin k, OFAInstance.assignCount ψ g = OFAInstance.assignCount φ g := by
    intro g
    rw [assignCount_update_eq, Function.update_of_ne (Ne.symm heq), assignCount_update_eq]
    have hcnt2 : (if φ i₁ = g then 1 else 0) + (if φ i₂ = g then 1 else 0) ≤
        OFAInstance.assignCount φ g := by
      rw [OFAInstance.assignCount_eq_card_filter, Finset.card_filter]
      have hle := Finset.sum_le_sum_of_subset (f := fun t : Fin len => if φ t = g then 1 else 0)
        (Finset.subset_univ ({i₁, i₂} : Finset (Fin len)))
      rw [Finset.sum_pair heq] at hle
      exact hle
    omega
  have hψ_feas : OFAInstance.IsFeasibleForCap rem ψ := by
    rw [OFAInstance.isFeasibleForCap_iff]
    intro g
    rw [hψ_count g]
    exact (OFAInstance.isFeasibleForCap_iff).mp hfeas g
  have hle := hmin ψ hψ_feas
  rw [OFAInstance.assignmentCost_eq_sum, OFAInstance.assignmentCost_eq_sum] at hle
  have h1a := Finset.add_sum_erase Finset.univ
    (fun t : Fin len => manhattanDist (U t) (inst.loc (φ t))) (Finset.mem_univ i₁)
  have h1b := Finset.add_sum_erase (Finset.univ.erase i₁)
    (fun t : Fin len => manhattanDist (U t) (inst.loc (φ t)))
    (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ i₂⟩)
  have h2a := Finset.add_sum_erase Finset.univ
    (fun t : Fin len => manhattanDist (U t) (inst.loc (ψ t))) (Finset.mem_univ i₁)
  have h2b := Finset.add_sum_erase (Finset.univ.erase i₁)
    (fun t : Fin len => manhattanDist (U t) (inst.loc (ψ t)))
    (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ i₂⟩)
  have hrest :
      ∑ t ∈ (Finset.univ.erase i₁).erase i₂, manhattanDist (U t) (inst.loc (ψ t)) =
        ∑ t ∈ (Finset.univ.erase i₁).erase i₂, manhattanDist (U t) (inst.loc (φ t)) :=
    Finset.sum_congr rfl fun t ht => by
      have ht2 : t ≠ i₂ := Finset.ne_of_mem_erase ht
      have ht1 : t ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
      simp only [ψ, Function.update_of_ne ht2, Function.update_of_ne ht1]
  have hψ1 : ψ i₁ = φ i₂ := by simp only [ψ, Function.update_of_ne heq, Function.update_self]
  have hψ2 : ψ i₂ = φ i₁ := by simp only [ψ, Function.update_self]
  rw [hψ1] at h2a
  rw [hψ2] at h2b
  omega

/-! ### Three-Facility Distance Geometry and Telescoping Helpers -/

private theorem threeFacility_near_dist_le_one {r c C : ℕ} {f₀ f₁ f₂ : Fin r × Fin c}
    (h01 : manhattanDist f₀ f₁ = 1) {a b : Fin 3} (ha : a ≠ 2) (hb : b ≠ 2) :
    manhattanDist ((threeFacilityInstance f₀ f₁ f₂ C).loc a)
      ((threeFacilityInstance f₀ f₁ f₂ C).loc b) ≤ 1 := by
  fin_cases a <;> fin_cases b <;>
    simp_all [threeFacilityInstance, manhattanDist_comm]

private theorem threeFacility_any_dist_le {r c C Δ : ℕ} {f₀ f₁ f₂ : Fin r × Fin c}
    (h01 : manhattanDist f₀ f₁ = 1) (h12 : manhattanDist f₁ f₂ = Δ) (a b : Fin 3) :
    manhattanDist ((threeFacilityInstance f₀ f₁ f₂ C).loc a)
      ((threeFacilityInstance f₀ f₁ f₂ C).loc b) ≤ Δ + 1 := by
  have h02 : manhattanDist f₀ f₂ ≤ Δ + 1 := by
    have htri := manhattanDist_triangle f₀ f₁ f₂
    omega
  fin_cases a <;> fin_cases b <;>
    simp [threeFacilityInstance, manhattanDist_comm, h01, h12, h02]

private theorem nat_sub_down_le_up (m : ℕ) (u : ℕ → ℕ) (hu0 : u 0 = 0) :
    ∑ j : Fin m, (u j.val - u (j.val + 1)) ≤ ∑ j : Fin m, (u (j.val + 1) - u j.val) := by
  have hinv : ∀ n : ℕ,
      u n + ∑ j : Fin n, (u j.val - u (j.val + 1)) =
        ∑ j : Fin n, (u (j.val + 1) - u j.val) := by
    intro n
    induction n with
    | zero => simp [hu0]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega
  have h := hinv m
  omega

private theorem int_abs_diff_sum_le (m : ℕ) (δ : ℕ → ℤ) (h0 : δ 0 = 0) :
    ∑ j : Fin m, (δ (j.val + 1) - δ j.val).natAbs ≤
      2 * (∑ j : Fin m, ((δ (j.val + 1)).toNat - (δ j.val).toNat) +
        ∑ j : Fin m, ((-δ (j.val + 1)).toNat - (-δ j.val).toNat)) := by
  let z : ℕ → ℕ := fun t => (δ t).toNat
  let w : ℕ → ℕ := fun t => (-δ t).toNat
  have hz0 : z 0 = 0 := by simp [z, h0]
  have hw0 : w 0 = 0 := by simp [w, h0]
  have hpt : ∀ j : Fin m,
      (δ (j.val + 1) - δ j.val).natAbs ≤
        (z (j.val + 1) - z j.val) + (z j.val - z (j.val + 1)) +
          ((w (j.val + 1) - w j.val) + (w j.val - w (j.val + 1))) := fun j => by
    simp only [z, w]; omega
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
  simp only [Finset.sum_add_distrib] at hsum
  have hz := nat_sub_down_le_up m z hz0
  have hw := nat_sub_down_le_up m w hw0
  change ∑ j : Fin m, (δ (j.val + 1) - δ j.val).natAbs ≤
    2 * ((∑ j : Fin m, (z (j.val + 1) - z j.val)) + ∑ j : Fin m, (w (j.val + 1) - w j.val))
  omega

private theorem pair_subset_charge {α : Type*}
    {A B : Finset α} {s : α → ℕ} {d : ℕ}
    (hle : B.card ≤ A.card) (hpair : ∀ a ∈ A, ∀ b ∈ B, 2 * d ≤ 2 * (s a + s b)) :
    ∃ A' ⊆ A, A'.card = B.card ∧
      2 * B.card * d ≤ 2 * ((∑ a ∈ A', s a) + ∑ b ∈ B, s b) := by
  classical
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hle
  refine ⟨A', hA'sub, hA'card, ?_⟩
  by_cases hB0 : B.card = 0
  · simp [hB0]
  have hdouble :
      ∑ a ∈ A', ∑ b ∈ B, (2 * d) ≤ ∑ a ∈ A', ∑ b ∈ B, (2 * (s a + s b)) :=
    Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpair a (hA'sub ha) b hb
  have hlhs : ∑ a ∈ A', ∑ b ∈ B, (2 * d) = B.card * (2 * B.card * d) := by
    simp only [Finset.sum_const, smul_eq_mul, hA'card]
    ring
  have hrhs :
      ∑ a ∈ A', ∑ b ∈ B, (2 * (s a + s b)) =
        B.card * (2 * ((∑ a ∈ A', s a) + ∑ b ∈ B, s b)) := by
    have h1 : ∀ a ∈ A', ∑ b ∈ B, (2 * (s a + s b)) =
        2 * B.card * s a + 2 * ∑ b ∈ B, s b := by
      intro a _
      have hmul : ∀ b ∈ B, 2 * (s a + s b) = 2 * s a + 2 * s b := fun b _ => by omega
      rw [Finset.sum_congr rfl hmul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      smul_eq_mul, hA'card]
    ring
  rw [hlhs, hrhs] at hdouble
  exact Nat.le_of_mul_le_mul_left hdouble (Nat.pos_of_ne_zero hB0)

/-- Parametric single-side near-cluster excess bound: if facility `a ∈ {0, 1}` is never skipped
in favor of the other near facility `b ∈ {0, 1}` by any request strictly preferring `a`, then the
number of requests strictly preferring `b` that BMCF routes to `a` exceeds the number that `φStar`
routes to `a` by at most `Y = |{R → {0, 1}}|`. -/
private theorem near_cluster_excess_side {r c C m : ℕ} {f₀ f₁ f₂ : Fin r × Fin c}
    (exec : BMCFExecution (threeFacilityInstance f₀ f₁ f₂ C) m)
    {φStar : Fin exec.totalReqs → Fin 3}
    (hφStar : (threeFacilityInstance f₀ f₁ f₂ C).IsFeasibleAssignment φStar)
    {a b : Fin 3} (ha : a ≠ 2) (hb : b ≠ 2) (hab : a ≠ b)
    (isVa isVb : Fin r × Fin c → Prop) [DecidablePred isVb]
    (hcover : ∀ u : Fin r × Fin c, isVa u ∨ isVb u)
    (hfull_b : ∀ (j : Fin m) (i : Fin (exec.batchLen j)),
      isVb (exec.batchReq j i) → exec.assign j i = a → exec.remCap j.succ b = 0)
    (hzero_a : ∀ (j : Fin m) (i : Fin (exec.batchLen j)),
      ¬ (φStar (exec.indexEquiv ⟨j, i⟩) ≠ 2 ∧ exec.assign j i ≠ 2 ∧
        isVa (exec.batchReq j i) ∧ exec.assign j i = b)) :
    let φs : ∀ j : Fin m, Fin (exec.batchLen j) → Fin 3 := fun j i => φStar (exec.indexEquiv ⟨j, i⟩)
    (∑ j : Fin m, (Finset.univ.filter fun i =>
      φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isVb (exec.batchReq j i) ∧ exec.assign j i = a).card) ≤
    (∑ j : Fin m, (Finset.univ.filter fun i =>
      φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isVb (exec.batchReq j i) ∧ φs j i = a).card) +
    (∑ j : Fin m, (Finset.univ.filter fun i => φs j i = 2 ∧ exec.assign j i ≠ 2).card) := by
  dsimp only
  let φs : ∀ j : Fin m, Fin (exec.batchLen j) → Fin 3 := fun j i => φStar (exec.indexEquiv ⟨j, i⟩)
  let eb : ℕ := ∑ j : Fin m, (Finset.univ.filter fun i =>
    φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isVb (exec.batchReq j i) ∧ exec.assign j i = a).card
  let ebs : ℕ := ∑ j : Fin m, (Finset.univ.filter fun i =>
    φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isVb (exec.batchReq j i) ∧ φs j i = a).card
  let Y : ℕ := ∑ j : Fin m, (Finset.univ.filter fun i => φs j i = 2 ∧ exec.assign j i ≠ 2).card
  change eb ≤ ebs + Y
  by_cases heb0 : eb = 0
  · omega
  have hexb : ∃ j₁ : Fin m, ∃ i₁ : Fin (exec.batchLen j₁),
      isVb (exec.batchReq j₁ i₁) ∧ exec.assign j₁ i₁ = a := by
    by_contra hno
    push Not at hno
    apply heb0
    refine Finset.sum_eq_zero fun j _ =>
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
    intro i _ hmem
    exact hno j i hmem.2.2.1 hmem.2.2.2
  obtain ⟨j₁, i₁, hvb, ha1⟩ := hexb
  have hbfull := hfull_b j₁ i₁ hvb ha1
  have hlastb : exec.remCap (Fin.last m) b = 0 := by
    have hant := exec.remCap_antitone (show j₁.succ ≤ Fin.last m by
      change j₁.val + 1 ≤ m; omega) b
    omega
  have hcapb : (threeFacilityInstance f₀ f₁ f₂ C).cap b = C := by
    fin_cases b <;> rfl
  have htotb : ∑ j : Fin m, OFAInstance.assignCount (exec.assign j) b = C := by
    have hc := exec.remCap_last_add_assignCount b
    rw [exec.assignCount_combinedAssign, hlastb, zero_add, hcapb] at hc
    exact hc
  have hsplit_exec :
      ∑ j : Fin m, OFAInstance.assignCount (exec.assign j) b ≤
        (∑ j : Fin m, (Finset.univ.filter fun i =>
          φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isVb (exec.batchReq j i) ∧
          exec.assign j i = b).card) + Y := by
    simp only [Y, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [OFAInstance.assignCount_eq_card_filter, Finset.card_filter, Finset.card_filter,
      Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hbi : exec.assign j i = b
    · by_cases hφ : φs j i = 2
      · simp [hbi, hφ, hb]
      · rcases hcover (exec.batchReq j i) with hva' | hvb'
        · exfalso
          exact hzero_a j i ⟨hφ, by rw [hbi]; exact hb, hva', hbi⟩
        · simp [hbi, hφ, hb, hvb']
    · simp [hbi]
  have hnear_eq : ∀ x : Fin 3, x ≠ 2 → x = a ∨ x = b := by
    intro x hx
    fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all
  have hcard_exec :
      ∑ j : Fin m, (Finset.univ.filter fun i =>
        φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isVb (exec.batchReq j i)).card =
      (∑ j : Fin m, (Finset.univ.filter fun i =>
        φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isVb (exec.batchReq j i) ∧
        exec.assign j i = b).card) + eb := by
    simp only [eb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hcond : φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isVb (exec.batchReq j i)
    · rcases hnear_eq (exec.assign j i) hcond.2.1 with hxa | hxb
      · simp [hcond, hxa, hab]
      · simp [hcond, hxb, hab.symm]
    · split_ifs <;> simp_all
  have hstar_b :
      ∑ j : Fin m, (Finset.univ.filter fun i =>
        φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isVb (exec.batchReq j i) ∧ φs j i = b).card ≤ C := by
    have hcntb := (OFAInstance.isFeasibleAssignment_iff _).mp hφStar b
    rw [hcapb] at hcntb
    refine le_trans ?_ hcntb
    rw [OFAInstance.assignCount_eq_card_filter, Finset.card_filter,
      ← Equiv.sum_comp exec.indexEquiv, Fintype.sum_sigma]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [φs]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd h1.2.2.2 h2
    · exact Nat.zero_le _
    · exact le_rfl
  have hcard_star :
      ∑ j : Fin m, (Finset.univ.filter fun i =>
        φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isVb (exec.batchReq j i)).card =
      (∑ j : Fin m, (Finset.univ.filter fun i =>
        φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isVb (exec.batchReq j i) ∧
        φs j i = b).card) + ebs := by
    simp only [ebs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hcond : φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isVb (exec.batchReq j i)
    · rcases hnear_eq (φs j i) hcond.1 with hxa | hxb
      · simp [hcond, hxa, hab]
      · simp [hcond, hxb, hab.symm]
    · split_ifs <;> simp_all
  omega

/-! ### Core Universal Upper Bound on the Three-Facility Grid Instance -/

private theorem bmcf_threeFacility_vs_feasible {r c C Δ m : ℕ}
    {f₀ f₁ f₂ : Fin r × Fin c}
    (h01 : manhattanDist f₀ f₁ = 1) (h12 : manhattanDist f₁ f₂ = Δ) (hΔ : 3 ≤ Δ)
    (exec : BMCFExecution (threeFacilityInstance f₀ f₁ f₂ C) m)
    {φStar : Fin exec.totalReqs → Fin 3}
    (hφStar : (threeFacilityInstance f₀ f₁ f₂ C).IsFeasibleAssignment φStar) :
    ∃ Q : ℕ,
      Q * (Δ - 2) ≤ 2 * (threeFacilityInstance f₀ f₁ f₂ C).assignmentCost exec.requestSeq φStar ∧
      exec.totalCost ≤
        (threeFacilityInstance f₀ f₁ f₂ C).assignmentCost exec.requestSeq φStar +
          (2 * Q) * (Δ + 2) := by
  classical
  let φs : ∀ j : Fin m, Fin (exec.batchLen j) → Fin 3 :=
    fun j i => φStar (exec.indexEquiv ⟨j, i⟩)
  let s : ∀ j : Fin m, Fin (exec.batchLen j) → ℕ :=
    fun j i => manhattanDist (exec.batchReq j i) ((threeFacilityInstance f₀ f₁ f₂ C).loc (φs j i))
  have hcost_star :
      (threeFacilityInstance f₀ f₁ f₂ C).assignmentCost exec.requestSeq φStar =
        ∑ j : Fin m, ∑ i : Fin (exec.batchLen j), s j i := by
    rw [OFAInstance.assignmentCost_eq_sum, ← Equiv.sum_comp exec.indexEquiv, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [s, φs, exec.requestSeq_indexEquiv]
  let A : ∀ j : Fin m, Finset (Fin (exec.batchLen j)) :=
    fun j => Finset.univ.filter fun i => φs j i ≠ 2 ∧ exec.assign j i = 2
  let B' : ∀ j : Fin m, Finset (Fin (exec.batchLen j)) :=
    fun j => Finset.univ.filter fun i => φs j i = 2 ∧ exec.assign j i ≠ 2
  let x : Fin m → ℕ := fun j => (A j).card
  let y : Fin m → ℕ := fun j => (B' j).card
  let Lbatch : Fin m → ℕ := fun j => (Finset.univ.filter fun i => φs j i ≠ 2).card
  let Rbatch : Fin m → ℕ := fun j => (Finset.univ.filter fun i => φs j i = 2).card
  have hR_le : ∑ j : Fin m, Rbatch j ≤ C := by
    have hcnt2 : OFAInstance.assignCount φStar 2 ≤ C :=
      (OFAInstance.isFeasibleAssignment_iff _).mp hφStar 2
    have hsumR : ∑ j : Fin m, Rbatch j = OFAInstance.assignCount φStar 2 := by
      rw [OFAInstance.assignCount_eq_card_filter, Finset.card_filter,
        ← Equiv.sum_comp exec.indexEquiv, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Rbatch, Finset.card_filter, φs]
    omega
  have hL_le : ∑ j : Fin m, Lbatch j ≤ 2 * C := by
    have hcnt0 : OFAInstance.assignCount φStar 0 ≤ C :=
      (OFAInstance.isFeasibleAssignment_iff _).mp hφStar 0
    have hcnt1 : OFAInstance.assignCount φStar 1 ≤ C :=
      (OFAInstance.isFeasibleAssignment_iff _).mp hφStar 1
    have hsumL : ∑ j : Fin m, Lbatch j =
        OFAInstance.assignCount φStar 0 + OFAInstance.assignCount φStar 1 := by
      rw [OFAInstance.assignCount_eq_card_filter, OFAInstance.assignCount_eq_card_filter,
        Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
        ← Equiv.sum_comp exec.indexEquiv, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Lbatch, Finset.card_filter, φs]
      refine Finset.sum_congr rfl fun i _ => ?_
      match φStar (exec.indexEquiv ⟨j, i⟩) with
      | 0 => simp
      | 1 => simp
      | 2 => simp
    omega
  have hbatch_near : ∀ j : Fin m,
      ((OFAInstance.assignCount (exec.assign j) 0 +
        OFAInstance.assignCount (exec.assign j) 1 : ℕ) : ℤ) =
        (Lbatch j : ℤ) - (x j : ℤ) + (y j : ℤ) := by
    intro j
    have hl : (OFAInstance.assignCount (exec.assign j) 0 +
        OFAInstance.assignCount (exec.assign j) 1 : ℕ) =
        ∑ i : Fin (exec.batchLen j), if exec.assign j i ≠ 2 then 1 else 0 := by
      rw [OFAInstance.assignCount_eq_card_filter, OFAInstance.assignCount_eq_card_filter,
        Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      match exec.assign j i with
      | 0 => simp
      | 1 => simp
      | 2 => simp
    rw [hl, Nat.cast_sum]
    have hsum_eq :
        (∑ i : Fin (exec.batchLen j), ((if exec.assign j i ≠ 2 then 1 else 0 : ℕ) : ℤ)) =
          ∑ i : Fin (exec.batchLen j),
            ((if φs j i ≠ 2 then (1 : ℤ) else 0) -
             (if φs j i ≠ 2 ∧ exec.assign j i = 2 then 1 else 0) +
             (if φs j i = 2 ∧ exec.assign j i ≠ 2 then 1 else 0)) :=
      Finset.sum_congr rfl fun i _ => by
        by_cases h1 : φs j i = 2 <;> by_cases h2 : exec.assign j i = 2 <;> simp [h1, h2]
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin (exec.batchLen j), if φs j i ≠ 2 then (1 : ℤ) else 0) =
        (Lbatch j : ℤ) := by
      simp only [Lbatch, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    have h2 : (∑ i : Fin (exec.batchLen j),
        if φs j i ≠ 2 ∧ exec.assign j i = 2 then (1 : ℤ) else 0) = (x j : ℤ) := by
      simp only [x, A, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    have h3 : (∑ i : Fin (exec.batchLen j),
        if φs j i = 2 ∧ exec.assign j i ≠ 2 then (1 : ℤ) else 0) = (y j : ℤ) := by
      simp only [y, B', Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    rw [h1, h2, h3]
  have hbatch_far : ∀ j : Fin m,
      (OFAInstance.assignCount (exec.assign j) 2 : ℤ) =
        (Rbatch j : ℤ) + (x j : ℤ) - (y j : ℤ) := by
    intro j
    rw [OFAInstance.assignCount_eq_card_filter, Finset.card_filter, Nat.cast_sum]
    have hsum_eq :
        (∑ i : Fin (exec.batchLen j), ((if exec.assign j i = 2 then 1 else 0 : ℕ) : ℤ)) =
          ∑ i : Fin (exec.batchLen j),
            ((if φs j i = 2 then (1 : ℤ) else 0) +
             (if φs j i ≠ 2 ∧ exec.assign j i = 2 then 1 else 0) -
             (if φs j i = 2 ∧ exec.assign j i ≠ 2 then 1 else 0)) :=
      Finset.sum_congr rfl fun i _ => by
        by_cases h1 : φs j i = 2 <;> by_cases h2 : exec.assign j i = 2 <;> simp [h1, h2]
    rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin (exec.batchLen j), if φs j i = 2 then (1 : ℤ) else 0) =
        (Rbatch j : ℤ) := by
      simp only [Rbatch, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    have h2 : (∑ i : Fin (exec.batchLen j),
        if φs j i ≠ 2 ∧ exec.assign j i = 2 then (1 : ℤ) else 0) = (x j : ℤ) := by
      simp only [x, A, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    have h3 : (∑ i : Fin (exec.batchLen j),
        if φs j i = 2 ∧ exec.assign j i ≠ 2 then (1 : ℤ) else 0) = (y j : ℤ) := by
      simp only [y, B', Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    rw [h1, h2, h3]
  let δ : ℕ → ℤ := fun t => ∑ j : Fin m, if j.val < t then (x j : ℤ) - (y j : ℤ) else 0
  have hδ0 : δ 0 = 0 := by simp [δ]
  have hδ_step : ∀ j : Fin m, δ (j.val + 1) = δ j.val + (x j : ℤ) - (y j : ℤ) := by
    intro j
    simp only [δ]
    have hpt : ∀ a : Fin m,
        (if a.val < j.val + 1 then (x a : ℤ) - (y a : ℤ) else 0) =
          (if a.val < j.val then (x a : ℤ) - (y a : ℤ) else 0) +
          (if a = j then (x j : ℤ) - (y j : ℤ) else 0) := by
      intro a
      by_cases haj : a = j
      · subst haj; simp
      · have hne : a.val ≠ j.val := fun h => haj (Fin.ext h)
        have hlt : (a.val < j.val + 1) ↔ (a.val < j.val) := by omega
        simp [haj, hlt]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp
    omega
  have hrem_near_ge : ∀ j : Fin m,
      δ (j.val + 1) ≤ (exec.remCap j.succ 0 : ℤ) + (exec.remCap j.succ 1 : ℤ) := by
    intro j
    have h0 := exec.remCap_add_prefix_assignCount (j.val + 1) (by omega) 0
    have h1 := exec.remCap_add_prefix_assignCount (j.val + 1) (by omega) 1
    have hsucc_eq : (⟨j.val + 1, by omega⟩ : Fin (m + 1)) = j.succ := rfl
    rw [hsucc_eq] at h0 h1
    have hsum_cast :
        ((∑ a : Fin m, if a.val < j.val + 1 then
            OFAInstance.assignCount (exec.assign a) 0 else 0 : ℕ) : ℤ) +
        ((∑ a : Fin m, if a.val < j.val + 1 then
            OFAInstance.assignCount (exec.assign a) 1 else 0 : ℕ) : ℤ) =
        (∑ a : Fin m, if a.val < j.val + 1 then (Lbatch a : ℤ) else 0) - δ (j.val + 1) := by
      simp only [Nat.cast_sum, ← Finset.sum_add_distrib, δ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs
      · have hbn := hbatch_near a
        push_cast at hbn ⊢
        omega
      · simp
    have hLpref : ∑ a : Fin m, (if a.val < j.val + 1 then (Lbatch a : ℤ) else 0) ≤
        2 * (C : ℤ) := by
      have hle1 : ∑ a : Fin m, (if a.val < j.val + 1 then Lbatch a else 0) ≤
          ∑ a : Fin m, Lbatch a :=
        Finset.sum_le_sum fun a _ => by split_ifs <;> omega
      have hle2 : ∑ a : Fin m, (if a.val < j.val + 1 then Lbatch a else 0) ≤ 2 * C :=
        le_trans hle1 hL_le
      have hcast :
          ∑ a : Fin m, (if a.val < j.val + 1 then (Lbatch a : ℤ) else 0) =
            ((∑ a : Fin m, if a.val < j.val + 1 then Lbatch a else 0 : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl
      rw [hcast]
      omega
    have hc0 : (threeFacilityInstance f₀ f₁ f₂ C).cap 0 = C := rfl
    have hc1 : (threeFacilityInstance f₀ f₁ f₂ C).cap 1 = C := rfl
    rw [hc0] at h0
    rw [hc1] at h1
    omega
  have hrem_far_ge : ∀ j : Fin m, -δ (j.val + 1) ≤ (exec.remCap j.succ 2 : ℤ) := by
    intro j
    have h2 := exec.remCap_add_prefix_assignCount (j.val + 1) (by omega) 2
    have hsucc_eq : (⟨j.val + 1, by omega⟩ : Fin (m + 1)) = j.succ := rfl
    rw [hsucc_eq] at h2
    have hsum_cast :
        ((∑ a : Fin m, if a.val < j.val + 1 then
            OFAInstance.assignCount (exec.assign a) 2 else 0 : ℕ) : ℤ) =
        (∑ a : Fin m, if a.val < j.val + 1 then (Rbatch a : ℤ) else 0) + δ (j.val + 1) := by
      simp only [Nat.cast_sum, δ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs
      · have hbf := hbatch_far a; omega
      · simp
    have hRpref : ∑ a : Fin m, (if a.val < j.val + 1 then (Rbatch a : ℤ) else 0) ≤ (C : ℤ) := by
      have hle1 : ∑ a : Fin m, (if a.val < j.val + 1 then Rbatch a else 0) ≤
          ∑ a : Fin m, Rbatch a :=
        Finset.sum_le_sum fun a _ => by split_ifs <;> omega
      have hle2 : ∑ a : Fin m, (if a.val < j.val + 1 then Rbatch a else 0) ≤ C :=
        le_trans hle1 hR_le
      have hcast :
          ∑ a : Fin m, (if a.val < j.val + 1 then (Rbatch a : ℤ) else 0) =
            ((∑ a : Fin m, if a.val < j.val + 1 then Rbatch a else 0 : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl
      rw [hcast]
      omega
    have hc2 : (threeFacilityInstance f₀ f₁ f₂ C).cap 2 = C := rfl
    rw [hc2] at h2
    omega
  let P : Fin m → ℕ := fun j => min (x j) (y j)
  let mPos : Fin m → ℕ := fun j => (δ (j.val + 1)).toNat - (δ j.val).toNat
  let nNeg : Fin m → ℕ := fun j => (-δ (j.val + 1)).toNat - (-δ j.val).toNat
  have hloc2 : (threeFacilityInstance f₀ f₁ f₂ C).loc 2 = f₂ := rfl
  have hbatch_charge : ∀ j : Fin m,
      (2 * P j + mPos j + nNeg j) * (Δ - 2) ≤
        2 * ∑ i : Fin (exec.batchLen j), s j i := by
    intro j
    have hdisj : Disjoint (A j) (B' j) := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      exact (Finset.mem_filter.mp hiA).2.1 (Finset.mem_filter.mp hiB).2.1
    have hAB_sum :
        (∑ a ∈ A j, s j a) + (∑ b ∈ B' j, s j b) ≤ ∑ i : Fin (exec.batchLen j), s j i := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hpair_ineq : ∀ a ∈ A j, ∀ b ∈ B' j, 2 * (Δ - 2) ≤ 2 * (s j a + s j b) := by
      intro a ha b hb
      obtain ⟨hφa_ne, hassa⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨hφb_eq, hassb_ne⟩ := (Finset.mem_filter.mp hb).2
      have hsw := batch_optimal_swap_le (exec.assign_optimal j) a b
      rw [hassa, hloc2] at hsw
      have hfar_a : Δ - 1 ≤ manhattanDist ((threeFacilityInstance f₀ f₁ f₂ C).loc (φs j a)) f₂ :=
        threeFacility_near_to_far_ge h01 h12 hφa_ne
      have htri_a := manhattanDist_triangle ((threeFacilityInstance f₀ f₁ f₂ C).loc (φs j a))
        (exec.batchReq j a) f₂
      rw [manhattanDist_comm ((threeFacilityInstance f₀ f₁ f₂ C).loc (φs j a))
        (exec.batchReq j a)] at htri_a
      have hfar_b : Δ - 1 ≤
          manhattanDist ((threeFacilityInstance f₀ f₁ f₂ C).loc (exec.assign j b)) f₂ :=
        threeFacility_near_to_far_ge h01 h12 hassb_ne
      have htri_b := manhattanDist_triangle
        ((threeFacilityInstance f₀ f₁ f₂ C).loc (exec.assign j b)) (exec.batchReq j b) f₂
      rw [manhattanDist_comm ((threeFacilityInstance f₀ f₁ f₂ C).loc (exec.assign j b))
        (exec.batchReq j b)] at htri_b
      have hnear_ab :
          manhattanDist ((threeFacilityInstance f₀ f₁ f₂ C).loc (φs j a))
            ((threeFacilityInstance f₀ f₁ f₂ C).loc (exec.assign j b)) ≤ 1 :=
        threeFacility_near_dist_le_one h01 hφa_ne hassb_ne
      have htri_ab := manhattanDist_triangle (exec.batchReq j a)
        ((threeFacilityInstance f₀ f₁ f₂ C).loc (φs j a))
        ((threeFacilityInstance f₀ f₁ f₂ C).loc (exec.assign j b))
      have hsb : s j b = manhattanDist (exec.batchReq j b) f₂ := by simp only [s, hφb_eq, hloc2]
      have hsa : s j a =
          manhattanDist (exec.batchReq j a) ((threeFacilityInstance f₀ f₁ f₂ C).loc (φs j a)) :=
        rfl
      omega
    have hmove_A : 0 < δ (j.val + 1) → ∀ a ∈ A j, Δ - 2 ≤ 2 * s j a := by
      intro hpos a ha
      obtain ⟨hφa_ne, hassa⟩ := (Finset.mem_filter.mp ha).2
      have hrem_pos := hrem_near_ge j
      have hspare : ∃ f : Fin 3, f ≠ 2 ∧
          OFAInstance.assignCount (exec.assign j) f < exec.remCap j.castSucc f := by
        have hs0 := exec.remCap_succ j 0
        have hs1 := exec.remCap_succ j 1
        by_cases h0p : 0 < exec.remCap j.succ 0
        · exact ⟨0, by decide, by omega⟩
        · exact ⟨1, by decide, by omega⟩
      obtain ⟨f, hf_ne, hf_spare⟩ := hspare
      have hmv := batch_optimal_move_le (exec.assign_optimal j) a hf_spare
      rw [hassa, hloc2] at hmv
      have hfar_a : Δ - 1 ≤ manhattanDist ((threeFacilityInstance f₀ f₁ f₂ C).loc (φs j a)) f₂ :=
        threeFacility_near_to_far_ge h01 h12 hφa_ne
      have htri_a := manhattanDist_triangle ((threeFacilityInstance f₀ f₁ f₂ C).loc (φs j a))
        (exec.batchReq j a) f₂
      rw [manhattanDist_comm ((threeFacilityInstance f₀ f₁ f₂ C).loc (φs j a))
        (exec.batchReq j a)] at htri_a
      have hnear_af :
          manhattanDist ((threeFacilityInstance f₀ f₁ f₂ C).loc (φs j a))
            ((threeFacilityInstance f₀ f₁ f₂ C).loc f) ≤ 1 :=
        threeFacility_near_dist_le_one h01 hφa_ne hf_ne
      have htri_af := manhattanDist_triangle (exec.batchReq j a)
        ((threeFacilityInstance f₀ f₁ f₂ C).loc (φs j a))
        ((threeFacilityInstance f₀ f₁ f₂ C).loc f)
      have hsa : s j a =
          manhattanDist (exec.batchReq j a) ((threeFacilityInstance f₀ f₁ f₂ C).loc (φs j a)) :=
        rfl
      omega
    have hmove_B : δ (j.val + 1) < 0 → ∀ b ∈ B' j, Δ - 2 ≤ 2 * s j b := by
      intro hneg b hb
      obtain ⟨hφb_eq, hassb_ne⟩ := (Finset.mem_filter.mp hb).2
      have hrem_pos := hrem_far_ge j
      have hs2 := exec.remCap_succ j 2
      have hf_spare : OFAInstance.assignCount (exec.assign j) 2 < exec.remCap j.castSucc 2 := by
        omega
      have hmv := batch_optimal_move_le (exec.assign_optimal j) b hf_spare
      rw [hloc2] at hmv
      have hfar_b : Δ - 1 ≤
          manhattanDist ((threeFacilityInstance f₀ f₁ f₂ C).loc (exec.assign j b)) f₂ :=
        threeFacility_near_to_far_ge h01 h12 hassb_ne
      have htri_b := manhattanDist_triangle
        ((threeFacilityInstance f₀ f₁ f₂ C).loc (exec.assign j b)) (exec.batchReq j b) f₂
      rw [manhattanDist_comm ((threeFacilityInstance f₀ f₁ f₂ C).loc (exec.assign j b))
        (exec.batchReq j b)] at htri_b
      have hsb : s j b = manhattanDist (exec.batchReq j b) f₂ := by simp only [s, hφb_eq, hloc2]
      omega
    by_cases hxy : y j ≤ x j
    · have hP : P j = y j := Nat.min_eq_right hxy
      have hstep := hδ_step j
      have hn0 : nNeg j = 0 := by simp only [nNeg]; omega
      have hm_le : mPos j ≤ x j - y j := by simp only [mPos]; omega
      obtain ⟨A', hA'sub, hA'card, hA'charge⟩ := pair_subset_charge hxy hpair_ineq
      have hrem_charge : mPos j * (Δ - 2) ≤ 2 * ∑ a ∈ A j \ A', s j a := by
        by_cases hm0 : mPos j = 0
        · simp [hm0]
        · have hpos : 0 < δ (j.val + 1) := by simp only [mPos] at hm0; omega
          have hcard_diff : (A j \ A').card = x j - y j := by
            rw [Finset.card_sdiff_of_subset hA'sub, hA'card]
          calc mPos j * (Δ - 2)
              ≤ (A j \ A').card * (Δ - 2) := Nat.mul_le_mul_right _ (by omega)
            _ = ∑ _a ∈ A j \ A', (Δ - 2) := by simp
            _ ≤ ∑ a ∈ A j \ A', (2 * s j a) :=
                Finset.sum_le_sum fun a ha => hmove_A hpos a (Finset.sdiff_subset ha)
            _ = 2 * ∑ a ∈ A j \ A', s j a := (Finset.mul_sum _ _ _).symm
      have hAsplit : (∑ a ∈ A j \ A', s j a) + (∑ a ∈ A', s j a) = ∑ a ∈ A j, s j a :=
        Finset.sum_sdiff hA'sub
      rw [hP, hn0, add_zero, Nat.add_mul]
      change 2 * (B' j).card * (Δ - 2) + mPos j * (Δ - 2) ≤ 2 * ∑ i : Fin (exec.batchLen j), s j i
      omega
    · have hyx : x j ≤ y j := by omega
      have hP : P j = x j := Nat.min_eq_left hyx
      have hstep := hδ_step j
      have hm0 : mPos j = 0 := by simp only [mPos]; omega
      have hn_le : nNeg j ≤ y j - x j := by simp only [nNeg]; omega
      have hpair_sym : ∀ b ∈ B' j, ∀ a ∈ A j, 2 * (Δ - 2) ≤ 2 * (s j b + s j a) := fun b hb a ha =>
        by have := hpair_ineq a ha b hb; omega
      obtain ⟨B'', hB''sub, hB''card, hB''charge⟩ := pair_subset_charge hyx hpair_sym
      have hrem_charge : nNeg j * (Δ - 2) ≤ 2 * ∑ b ∈ B' j \ B'', s j b := by
        by_cases hn0 : nNeg j = 0
        · simp [hn0]
        · have hneg : δ (j.val + 1) < 0 := by simp only [nNeg] at hn0; omega
          have hcard_diff : (B' j \ B'').card = y j - x j := by
            rw [Finset.card_sdiff_of_subset hB''sub, hB''card]
          calc nNeg j * (Δ - 2)
              ≤ (B' j \ B'').card * (Δ - 2) := Nat.mul_le_mul_right _ (by omega)
            _ = ∑ _b ∈ B' j \ B'', (Δ - 2) := by simp
            _ ≤ ∑ b ∈ B' j \ B'', (2 * s j b) :=
                Finset.sum_le_sum fun b hb => hmove_B hneg b (Finset.sdiff_subset hb)
            _ = 2 * ∑ b ∈ B' j \ B'', s j b := (Finset.mul_sum _ _ _).symm
      have hBsplit : (∑ b ∈ B' j \ B'', s j b) + (∑ b ∈ B'', s j b) = ∑ b ∈ B' j, s j b :=
        Finset.sum_sdiff hB''sub
      rw [hP, hm0, add_zero, Nat.add_mul]
      change 2 * (A j).card * (Δ - 2) + nNeg j * (Δ - 2) ≤ 2 * ∑ i : Fin (exec.batchLen j), s j i
      omega
  let Q : ℕ := ∑ j : Fin m, (2 * P j + mPos j + nNeg j)
  let X : ℕ := ∑ j : Fin m, x j
  let Y : ℕ := ∑ j : Fin m, y j
  have hQ_bound : Q * (Δ - 2) ≤
      2 * (threeFacilityInstance f₀ f₁ f₂ C).assignmentCost exec.requestSeq φStar := by
    rw [hcost_star, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hbatch_charge j
  have hXY_le : X + Y ≤ 2 * Q := by
    have htele := int_abs_diff_sum_le m δ hδ0
    have hstep_abs : ∀ j : Fin m, x j + y j = 2 * P j + (δ (j.val + 1) - δ j.val).natAbs := by
      intro j
      have hs := hδ_step j
      simp only [P]
      omega
    have hsum_xy : X + Y = (∑ j : Fin m, 2 * P j) +
        ∑ j : Fin m, (δ (j.val + 1) - δ j.val).natAbs := by
      simp only [X, Y, ← Finset.sum_add_distrib, hstep_abs]
    have hQ_split : Q = (∑ j : Fin m, 2 * P j) + (∑ j : Fin m, mPos j) + (∑ j : Fin m, nNeg j) := by
      simp only [Q, Finset.sum_add_distrib]
    dsimp only [mPos, nNeg] at hQ_split
    rw [hsum_xy, hQ_split]
    omega
  -- Bipartite near-cluster `{f₀, f₁}` excess bound: at most `Y`.
  let isV0 : Fin r × Fin c → Prop := fun u => manhattanDist u f₀ + 1 = manhattanDist u f₁
  let isV1 : Fin r × Fin c → Prop := fun u => manhattanDist u f₁ + 1 = manhattanDist u f₀
  let e0 : ℕ := ∑ j : Fin m, (Finset.univ.filter fun i =>
    φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isV0 (exec.batchReq j i) ∧ exec.assign j i = 1).card
  let e1 : ℕ := ∑ j : Fin m, (Finset.univ.filter fun i =>
    φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isV1 (exec.batchReq j i) ∧ exec.assign j i = 0).card
  let e0s : ℕ := ∑ j : Fin m, (Finset.univ.filter fun i =>
    φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isV0 (exec.batchReq j i) ∧ φs j i = 1).card
  let e1s : ℕ := ∑ j : Fin m, (Finset.univ.filter fun i =>
    φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isV1 (exec.batchReq j i) ∧ φs j i = 0).card
  have hfull_of_e0 : ∀ (j : Fin m) (i : Fin (exec.batchLen j)),
      isV0 (exec.batchReq j i) → exec.assign j i = 1 → exec.remCap j.succ 0 = 0 := by
    intro j i hv0 hass1
    by_contra hpos
    have hspare : OFAInstance.assignCount (exec.assign j) 0 < exec.remCap j.castSucc 0 := by
      have hsucc := exec.remCap_succ j 0; omega
    have hmv := batch_optimal_move_le (exec.assign_optimal j) i hspare
    rw [hass1] at hmv
    simp only [threeFacilityInstance, Matrix.cons_val_zero, Matrix.cons_val_one] at hmv
    simp only [isV0] at hv0
    omega
  have hfull_of_e1 : ∀ (j : Fin m) (i : Fin (exec.batchLen j)),
      isV1 (exec.batchReq j i) → exec.assign j i = 0 → exec.remCap j.succ 1 = 0 := by
    intro j i hv1 hass0
    by_contra hpos
    have hspare : OFAInstance.assignCount (exec.assign j) 1 < exec.remCap j.castSucc 1 := by
      have hsucc := exec.remCap_succ j 1; omega
    have hmv := batch_optimal_move_le (exec.assign_optimal j) i hspare
    rw [hass0] at hmv
    simp only [threeFacilityInstance, Matrix.cons_val_zero, Matrix.cons_val_one] at hmv
    simp only [isV1] at hv1
    omega
  have he0_or_e1 : e0 = 0 ∨ e1 = 0 := by
    by_contra hboth
    push Not at hboth
    have hex0 : ∃ j₀ : Fin m, ∃ i₀ : Fin (exec.batchLen j₀),
        isV0 (exec.batchReq j₀ i₀) ∧ exec.assign j₀ i₀ = 1 := by
      by_contra hno
      push Not at hno
      apply hboth.1
      refine Finset.sum_eq_zero fun j _ =>
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
      intro i _ hmem
      exact hno j i hmem.2.2.1 hmem.2.2.2
    have hex1 : ∃ j₁ : Fin m, ∃ i₁ : Fin (exec.batchLen j₁),
        isV1 (exec.batchReq j₁ i₁) ∧ exec.assign j₁ i₁ = 0 := by
      by_contra hno
      push Not at hno
      apply hboth.2
      refine Finset.sum_eq_zero fun j _ =>
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
      intro i _ hmem
      exact hno j i hmem.2.2.1 hmem.2.2.2
    obtain ⟨j₀, i₀, hv0, ha0⟩ := hex0
    obtain ⟨j₁, i₁, hv1, ha1⟩ := hex1
    rcases lt_trichotomy j₀.val j₁.val with hlt | heq | hgt
    · have h0full := hfull_of_e0 j₀ i₀ hv0 ha0
      have hant := exec.remCap_antitone (show j₀.succ ≤ j₁.castSucc by
        change j₀.val + 1 ≤ j₁.val; omega) 0
      have hfeas1 := (OFAInstance.isFeasibleForCap_iff).mp
        ((OFAInstance.isOptimalForCap_iff _).mp (exec.assign_optimal j₁)).1 0
      have hcnt1 : 1 ≤ OFAInstance.assignCount (exec.assign j₁) 0 := by
        rw [OFAInstance.assignCount_eq_card_filter]
        exact Finset.card_pos.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩⟩
      omega
    · have hjeq : j₀ = j₁ := Fin.ext heq
      subst hjeq
      have hsw := batch_optimal_swap_le (exec.assign_optimal j₀) i₀ i₁
      rw [ha0, ha1] at hsw
      simp only [threeFacilityInstance, Matrix.cons_val_zero, Matrix.cons_val_one] at hsw
      simp only [isV0, isV1] at hv0 hv1
      omega
    · have h1full := hfull_of_e1 j₁ i₁ hv1 ha1
      have hant := exec.remCap_antitone (show j₁.succ ≤ j₀.castSucc by
        change j₁.val + 1 ≤ j₀.val; omega) 1
      have hfeas0 := (OFAInstance.isFeasibleForCap_iff).mp
        ((OFAInstance.isOptimalForCap_iff _).mp (exec.assign_optimal j₀)).1 1
      have hcnt0 : 1 ≤ OFAInstance.assignCount (exec.assign j₀) 1 := by
        rw [OFAInstance.assignCount_eq_card_filter]
        exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩⟩
      omega
  have hnear_excess : e0 + e1 ≤ e0s + e1s + Y := by
    rcases he0_or_e1 with he0_zero | he1_zero
    · rw [he0_zero, zero_add]
      have hzero0 : ∀ (j : Fin m) (i : Fin (exec.batchLen j)),
          ¬ (φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isV0 (exec.batchReq j i) ∧
            exec.assign j i = 1) := by
        intro j i hmem
        have hpos : 0 < e0 := Finset.sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨j, Finset.mem_univ _,
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩⟩
        omega
      have hside := near_cluster_excess_side exec hφStar (a := 0) (b := 1)
        (by decide) (by decide) (by decide) isV0 isV1
        (fun u => manhattanDist_parity_diff_of_eq_one h01 u) hfull_of_e1 hzero0
      change e1 ≤ e1s + Y at hside
      omega
    · rw [he1_zero, add_zero]
      have hzero1 : ∀ (j : Fin m) (i : Fin (exec.batchLen j)),
          ¬ (φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isV1 (exec.batchReq j i) ∧
            exec.assign j i = 0) := by
        intro j i hmem
        have hpos : 0 < e1 := Finset.sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨j, Finset.mem_univ _,
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩⟩
        omega
      have hside := near_cluster_excess_side exec hφStar (a := 1) (b := 0)
        (by decide) (by decide) (by decide) isV1 isV0
        (fun u => (manhattanDist_parity_diff_of_eq_one h01 u).symm) hfull_of_e0 hzero1
      change e0 ≤ e0s + Y at hside
      omega
  -- Pointwise cost comparison summed over all requests.
  have hpointwise : ∀ (j : Fin m) (i : Fin (exec.batchLen j)),
      manhattanDist (exec.batchReq j i) ((threeFacilityInstance f₀ f₁ f₂ C).loc (exec.assign j i)) +
        (if φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isV0 (exec.batchReq j i) ∧ φs j i = 1
          then 1 else 0) +
        (if φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isV1 (exec.batchReq j i) ∧ φs j i = 0
          then 1 else 0) ≤
      s j i +
        (if φs j i ≠ 2 ∧ exec.assign j i = 2 then Δ + 1 else 0) +
        (if φs j i = 2 ∧ exec.assign j i ≠ 2 then Δ + 1 else 0) +
        (if φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isV0 (exec.batchReq j i) ∧ exec.assign j i = 1
          then 1 else 0) +
        (if φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isV1 (exec.batchReq j i) ∧ exec.assign j i = 0
          then 1 else 0) := by
    intro j i
    have htri := manhattanDist_triangle (exec.batchReq j i)
      ((threeFacilityInstance f₀ f₁ f₂ C).loc (φs j i))
      ((threeFacilityInstance f₀ f₁ f₂ C).loc (exec.assign j i))
    have hdiam := threeFacility_any_dist_le (C := C) h01 h12 (φs j i) (exec.assign j i)
    have hsi : s j i =
        manhattanDist (exec.batchReq j i) ((threeFacilityInstance f₀ f₁ f₂ C).loc (φs j i)) := rfl
    have hbound :
        manhattanDist (exec.batchReq j i)
          ((threeFacilityInstance f₀ f₁ f₂ C).loc (exec.assign j i)) ≤ s j i + (Δ + 1) :=
      le_trans htri (Nat.add_le_add_left hdiam _)
    by_cases hcross : (φs j i ≠ 2 ∧ exec.assign j i = 2) ∨ (φs j i = 2 ∧ exec.assign j i ≠ 2)
    · rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_self,
          ↓reduceIte, false_and, add_zero] at hbound ⊢
        exact hbound
      · simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_self,
          ↓reduceIte, false_and, add_zero] at hbound ⊢
        exact hbound
    · by_cases heq : φs j i = exec.assign j i
      · rw [hsi, heq]; omega
      · have hne1 : φs j i ≠ 2 := by
          intro h; exact hcross (Or.inr ⟨h, fun h2 => heq (h.trans h2.symm)⟩)
        have hne2 : exec.assign j i ≠ 2 := by intro h; exact hcross (Or.inl ⟨hne1, h⟩)
        have h01_pair : ∀ a b : Fin 3, a ≠ 2 → b ≠ 2 → a ≠ b →
            (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
        have hpar := manhattanDist_parity_diff_of_eq_one h01 (exec.batchReq j i)
        rcases hpar with hv0 | hv1
        · have hnv1 : ¬ isV1 (exec.batchReq j i) := by simp only [isV1]; omega
          rcases h01_pair (φs j i) (exec.assign j i) hne1 hne2 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp only [hsi, h1, h2, isV0, hv0, hnv1, threeFacilityInstance,
              Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, Fin.isValue, Fin.reduceEq,
              not_false_eq_true, and_self, ↓reduceIte, false_and, and_false, add_zero]
            omega
          · simp only [hsi, h1, h2, isV0, hv0, hnv1, threeFacilityInstance,
              Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, Fin.isValue, Fin.reduceEq,
              not_false_eq_true, and_self, ↓reduceIte, false_and, and_false, add_zero]
            omega
        · have hnv0 : ¬ isV0 (exec.batchReq j i) := by simp only [isV0]; omega
          rcases h01_pair (φs j i) (exec.assign j i) hne1 hne2 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp only [hsi, h1, h2, isV1, hv1, hnv0, threeFacilityInstance,
              Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, Fin.isValue, Fin.reduceEq,
              not_false_eq_true, and_self, ↓reduceIte, false_and, and_false, add_zero]
            omega
          · simp only [hsi, h1, h2, isV1, hv1, hnv0, threeFacilityInstance,
              Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, Fin.isValue, Fin.reduceEq,
              not_false_eq_true, and_self, ↓reduceIte, false_and, and_false, add_zero]
            omega
  have hsum_all := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpointwise j i
  simp only [Finset.sum_add_distrib] at hsum_all
  have htot_eq : exec.totalCost =
      ∑ j : Fin m, ∑ i : Fin (exec.batchLen j),
        manhattanDist (exec.batchReq j i)
          ((threeFacilityInstance f₀ f₁ f₂ C).loc (exec.assign j i)) := by
    rw [exec.totalCost_eq_sum]
    refine Finset.sum_congr rfl fun j _ => OFAInstance.assignmentCost_eq_sum _ _ _
  have hX_mul :
      ∑ j : Fin m, ∑ i : Fin (exec.batchLen j),
        (if φs j i ≠ 2 ∧ exec.assign j i = 2 then Δ + 1 else 0) = X * (Δ + 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [x, A, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero, add_zero]
  have hY_mul :
      ∑ j : Fin m, ∑ i : Fin (exec.batchLen j),
        (if φs j i = 2 ∧ exec.assign j i ≠ 2 then Δ + 1 else 0) = Y * (Δ + 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [y, B', Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero, add_zero]
  have he0_eq : e0 = ∑ j : Fin m, ∑ i : Fin (exec.batchLen j),
      if φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isV0 (exec.batchReq j i) ∧ exec.assign j i = 1
        then 1 else 0 := Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
  have he1_eq : e1 = ∑ j : Fin m, ∑ i : Fin (exec.batchLen j),
      if φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isV1 (exec.batchReq j i) ∧ exec.assign j i = 0
        then 1 else 0 := Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
  have he0s_eq : e0s = ∑ j : Fin m, ∑ i : Fin (exec.batchLen j),
      if φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isV0 (exec.batchReq j i) ∧ φs j i = 1
        then 1 else 0 := Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
  have he1s_eq : e1s = ∑ j : Fin m, ∑ i : Fin (exec.batchLen j),
      if φs j i ≠ 2 ∧ exec.assign j i ≠ 2 ∧ isV1 (exec.batchReq j i) ∧ φs j i = 0
        then 1 else 0 := Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
  rw [← htot_eq, ← he0s_eq, ← he1s_eq, ← hcost_star, hX_mul, hY_mul, ← he0_eq, ← he1_eq]
    at hsum_all
  refine ⟨Q, hQ_bound, ?_⟩
  have hXY_mul : (X + Y) * (Δ + 2) ≤ (2 * Q) * (Δ + 2) := Nat.mul_le_mul_right _ hXY_le
  have hmul_dist : X * (Δ + 1) + Y * (Δ + 1) + Y ≤ (X + Y) * (Δ + 2) := by
    have h1 : (X + Y) * (Δ + 2) = X * (Δ + 1) + Y * (Δ + 1) + X + Y := by ring
    omega
  omega

/-- **Universal Constant Competitive-Ratio Upper Bound on the 3-Facility Grid Instance**:
For any `r, c, C, Δ, m` with `3 ≤ Δ`, any three grid vertices `f₀, f₁, f₂` satisfying
`d(f₀, f₁) = 1` and `d(f₁, f₂) = Δ`, and **every** valid BMCF execution `exec` on
`threeFacilityInstance f₀ f₁ f₂ C` (regardless of batching parameters `(B, τ)`, arrival
timestamps, or tie-breaking),
`(Δ - 2) * exec.totalCost ≤ (5 * Δ + 6) * OPT(σ)`.
In particular, the competitive ratio is at most `21` for all `Δ ≥ 3` and strictly less than `8`
for all `Δ ≥ 8`, refuting any `Ω(Δ)` blow-up on this 3-facility instance. -/
theorem bmcf_threeFacility_upper_bound {r c C Δ m : ℕ} {f₀ f₁ f₂ : Fin r × Fin c}
    (h01 : manhattanDist f₀ f₁ = 1) (h12 : manhattanDist f₁ f₂ = Δ) (hΔ : 3 ≤ Δ)
    (exec : BMCFExecution (threeFacilityInstance f₀ f₁ f₂ C) m) :
    (Δ - 2) * exec.totalCost ≤
      (5 * Δ + 6) * (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq := by
  obtain ⟨φStar, hφStar_opt, hφStar_cost⟩ :=
    (threeFacilityInstance f₀ f₁ f₂ C).exists_isOfflineOptimal exec.requestSeq
      exec.totalReqs_le_sum_cap
  have hφStar_feas := ((threeFacilityInstance f₀ f₁ f₂ C).isOfflineOptimal_iff.mp hφStar_opt).1
  obtain ⟨Q, hQ, hcost⟩ := bmcf_threeFacility_vs_feasible h01 h12 hΔ exec hφStar_feas
  rw [hφStar_cost] at hQ hcost
  have hmul : (Δ - 2) * exec.totalCost ≤
      (Δ - 2) * (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq +
        2 * (Q * (Δ - 2)) * (Δ + 2) := by
    have h1 := Nat.mul_le_mul_left (Δ - 2) hcost
    have h2 : (Δ - 2) * ((threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq +
        (2 * Q) * (Δ + 2)) =
        (Δ - 2) * (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq +
          2 * (Q * (Δ - 2)) * (Δ + 2) := by ring
    omega
  have hQ2 : 2 * (Q * (Δ - 2)) * (Δ + 2) ≤
      4 * (Δ + 2) * (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq := by
    have h1 := Nat.mul_le_mul_right (Δ + 2) (Nat.mul_le_mul_left 2 hQ)
    have h2 : 2 * (2 * (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq) * (Δ + 2) =
        4 * (Δ + 2) * (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq := by ring
    omega
  have hcomb :
      (Δ - 2) * (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq +
        4 * (Δ + 2) * (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq =
      (5 * Δ + 6) * (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq := by
    have h3 : (Δ - 2) + 4 * (Δ + 2) = 5 * Δ + 6 := by omega
    rw [← Nat.add_mul, h3]
  omega

/-- **Exact Optimality Regime for Large `Δ`**: on `threeFacilityInstance f₀ f₁ f₂ C` with
`2 * C + 3 ≤ Δ`, every valid BMCF execution on a sequence with `OPT(σ) ≤ C` achieves the exact
offline optimum `exec.totalCost = OPT(σ)` (hence `exec.totalCost ≤ C`). -/
theorem bmcf_threeFacility_eq_opt_of_large_delta {r c C Δ m : ℕ} {f₀ f₁ f₂ : Fin r × Fin c}
    (h01 : manhattanDist f₀ f₁ = 1) (h12 : manhattanDist f₁ f₂ = Δ)
    (hΔ : 2 * C + 3 ≤ Δ)
    (exec : BMCFExecution (threeFacilityInstance f₀ f₁ f₂ C) m)
    (hopt : (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq ≤ C) :
    exec.totalCost = (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq := by
  obtain ⟨φStar, hφStar_opt, hφStar_cost⟩ :=
    (threeFacilityInstance f₀ f₁ f₂ C).exists_isOfflineOptimal exec.requestSeq
      exec.totalReqs_le_sum_cap
  have hφStar_feas := ((threeFacilityInstance f₀ f₁ f₂ C).isOfflineOptimal_iff.mp hφStar_opt).1
  obtain ⟨Q, hQ, hcost⟩ := bmcf_threeFacility_vs_feasible h01 h12 (by omega) exec hφStar_feas
  rw [hφStar_cost] at hQ hcost
  have hQ0 : Q = 0 := by
    by_contra hne
    have hge1 : 1 ≤ Q := Nat.pos_of_ne_zero hne
    have hmul : Δ - 2 ≤ Q * (Δ - 2) := by simpa using Nat.mul_le_mul_right (Δ - 2) hge1
    omega
  rw [hQ0] at hcost
  have hle : exec.totalCost ≤ (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq := by
    simpa using hcost
  have hge : (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq ≤ exec.totalCost := by
    rw [exec.totalCost_eq_assignmentCost]
    exact (threeFacilityInstance f₀ f₁ f₂ C).optCost_le_of_feasible exec.requestSeq
      exec.combinedAssign_feasible
  exact le_antisymm hle hge

end Papers.arxiv_2602_05953
