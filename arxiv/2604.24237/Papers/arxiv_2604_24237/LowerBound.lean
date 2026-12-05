module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Pawlowski, Vincent Froese,
   "Computational Complexity of the Interval Ordering Problem", arXiv:2604.24237,
   https://arxiv.org/abs/2604.24237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24237.ElementaryCells
public import Cslib.Algorithms.Lean.Query.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Oracle Lower Bound (Section 5.1)

This module formalizes Section 5.1 of Pawlowski and Froese (arXiv:2604.24237):

* **Lemma 9 (`lem:lower-bound`)**: For every `n ≥ 2`, there exists a set `ℐ` of `n` intervals with
  at least `2^(n - 1)` distinct non-empty exposed-part lengths such that for every `E ∈ ℰ_ℐ`, some
  ordering of `ℐ` produces no exposed part of length `|E|`.
* **Theorem 5 (`thm:lower-bound`)**: Every deterministic oracle algorithm computing an optimal
  interval ordering for arbitrary `f : ℝ → ℝ` with oracle access to `f` alone requires at least
  `2^(n - 1)` oracle queries in the worst case.

## Main definitions

* `Papers.arxiv_2604_24237.CostOracleQuery`: query functor for point evaluations `x ↦ f x`.
* `Papers.arxiv_2604_24237.CostOracleQuery.ofFun`: oracle handler backed by `f : ℝ → ℝ`.
* `Papers.arxiv_2604_24237.queriedPoints`: finite set of query points evaluated during a run.
* `Papers.arxiv_2604_24237.exposedLengthsFinset`: finite set `{|E| | E ∈ ℰ_ℐ}`.
* `Papers.arxiv_2604_24237.lowerBoundInstance`: the `n`-interval instance of Lemma 9.

## Main results

* `exists_lower_bound_instance` (Lemma 9, `lem:lower-bound`).
* `oracle_lower_bound`, `oracle_lower_bound_cslib` (Theorem 5, `thm:lower-bound`).
-/

public section

namespace Papers.arxiv_2604_24237

open scoped BigOperators
open Cslib (FreeM)

/-! ### Cost-function oracle queries via `Cslib.FreeM` -/

/-- Query functor representing point evaluations of an unknown cost function `f : ℝ → ℝ`. -/
inductive CostOracleQuery : Type → Type
  | eval (x : ℝ) : CostOracleQuery ℝ

/-- Interpret `CostOracleQuery` using a concrete cost function `f : ℝ → ℝ`. -/
@[expose] def CostOracleQuery.ofFun (f : ℝ → ℝ) : {ι : Type} → CostOracleQuery ι → ι
  | _, .eval x => f x

/-- Finite set of points queried during the execution of `p` against oracle `f`. -/
noncomputable def queriedPoints {α : Type} (f : ℝ → ℝ) : FreeM CostOracleQuery α → Finset ℝ
  | .pure _ => ∅
  | .liftBind (.eval x) cont => by
    classical
    exact insert x (queriedPoints f (cont (f x)))

theorem card_queriedPoints_le_countQueries {α : Type} (f : ℝ → ℝ) (p : FreeM CostOracleQuery α) :
    (queriedPoints f p).card ≤ p.countQueries (CostOracleQuery.ofFun f) := by
  classical
  induction p with
  | pure a =>
    change (∅ : Finset ℝ).card ≤ _
    simp [FreeM.countQueries_pure]
  | lift_bind op cont ih =>
    cases op with
    | eval x =>
      rw [← FreeM.liftBind_eq]
      change (insert x (queriedPoints f (cont (f x)))).card ≤
        (FreeM.liftBind (CostOracleQuery.eval x) cont).countQueries (CostOracleQuery.ofFun f)
      rw [FreeM.liftBind_eq, FreeM.bind_eq_bind, FreeM.countQueries_liftBind]
      have h1 := Finset.card_insert_le x (queriedPoints f (cont (f x)))
      have h2 := ih (f x)
      simp only [CostOracleQuery.ofFun] at h1 h2 ⊢
      omega

theorem eval_eq_of_agree_on_queriedPoints {α : Type} {f g : ℝ → ℝ}
    (p : FreeM CostOracleQuery α) (hagree : ∀ x ∈ queriedPoints f p, g x = f x) :
    p.eval (CostOracleQuery.ofFun g) = p.eval (CostOracleQuery.ofFun f) := by
  classical
  induction p with
  | pure a =>
    simp [FreeM.eval_pure]
  | lift_bind op cont ih =>
    cases op with
    | eval x =>
      rw [← FreeM.liftBind_eq] at hagree ⊢
      have hx : x ∈ queriedPoints f (.liftBind (.eval x) cont) := by
        change x ∈ insert x (queriedPoints f (cont (f x)))
        exact Finset.mem_insert_self _ _
      have hgx : g x = f x := hagree x hx
      rw [FreeM.liftBind_eq, FreeM.bind_eq_bind, FreeM.eval_liftBind, FreeM.eval_liftBind]
      simp only [CostOracleQuery.ofFun, hgx]
      refine ih (f x) fun y hy => hagree y ?_
      change y ∈ insert x (queriedPoints f (cont (f x)))
      exact Finset.mem_insert_of_mem hy

/-! ### Lemma 9 (`lem:lower-bound`): Exponentially many avoidable exposed lengths -/

/-- The finite set `{|E| | E ∈ ℰ_ℐ}` of distinct lengths of non-empty exposed parts. -/
noncomputable def exposedLengthsFinset (ℐ : Finset RealInterval) : Finset ℝ := by
  classical
  exact (exposedPartsFinset ℐ).image intervalSetLength

theorem mem_exposedLengthsFinset {ℐ : Finset RealInterval} {L : ℝ} :
    L ∈ exposedLengthsFinset ℐ ↔ ∃ E ∈ exposedParts ℐ, intervalSetLength E = L := by
  classical
  simp [exposedLengthsFinset, mem_exposedPartsFinset]

/-- The `i`-th disjoint subinterval `I_{i+1} = [2^{i+1}, 2^{i+2})` (`i : Fin (n - 1)`). -/
noncomputable def lowerBoundSub (i : ℕ) : RealInterval where
  startPt := (2 : ℝ) ^ (i + 1)
  endPt := (2 : ℝ) ^ (i + 2)
  lt := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
    have h2 : (2 : ℝ) ^ (i + 2) = 2 * (2 : ℝ) ^ (i + 1) := by ring
    linarith

/-- The containing interval `I_n = [0, 2^n)`. -/
noncomputable def lowerBoundTop (n : ℕ) : RealInterval where
  startPt := 0
  endPt := (2 : ℝ) ^ n
  lt := by positivity

/-- The `n`-interval instance `ℐ = {I_1, ..., I_{n-1}, I_n}` from Lemma 9 (`lem:lower-bound`). -/
noncomputable def lowerBoundInstance (n : ℕ) : Finset RealInterval := by
  classical
  exact insert (lowerBoundTop n) ((Finset.range (n - 1)).image lowerBoundSub)

private theorem lowerBoundSub_inj : Function.Injective lowerBoundSub := by
  intro i j hij
  have hs : ((2 : ℝ) ^ (i + 1)) = (2 : ℝ) ^ (j + 1) := congrArg RealInterval.startPt hij
  have hnat : (2 : ℕ) ^ (i + 1) = (2 : ℕ) ^ (j + 1) := by exact_mod_cast hs
  have := Nat.pow_right_injective (by omega : 2 ≤ 2) hnat
  omega

private theorem lowerBoundTop_not_mem_subs [DecidableEq RealInterval] (n : ℕ) :
    lowerBoundTop n ∉ (Finset.range (n - 1)).image lowerBoundSub := by
  simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
  intro i _ heq
  have hs : (2 : ℝ) ^ (i + 1) = 0 := congrArg RealInterval.startPt heq
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
  linarith

theorem card_lowerBoundInstance {n : ℕ} (hn : 2 ≤ n) :
    (lowerBoundInstance n).card = n := by
  classical
  unfold lowerBoundInstance
  rw [Finset.card_insert_of_notMem (lowerBoundTop_not_mem_subs n),
    Finset.card_image_of_injective _ lowerBoundSub_inj, Finset.card_range]
  omega

private theorem lowerBoundSub_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (lowerBoundSub i).toSet (lowerBoundSub j).toSet := by
  refine Set.disjoint_left.mpr fun x hxi hxj => ?_
  change (2 : ℝ) ^ (i + 1) ≤ x ∧ x < (2 : ℝ) ^ (i + 2) at hxi
  change (2 : ℝ) ^ (j + 1) ≤ x ∧ x < (2 : ℝ) ^ (j + 2) at hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : (2 : ℝ) ^ (i + 2) ≤ (2 : ℝ) ^ (j + 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : i + 2 ≤ j + 1)
    linarith
  · have hle : (2 : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ (i + 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : j + 2 ≤ i + 1)
    linarith

private theorem lowerBoundSub_subset_top {n i : ℕ} (hi : i < n - 1) :
    (lowerBoundSub i).toSet ⊆ (lowerBoundTop n).toSet := by
  intro x hx
  rw [RealInterval.mem_toSet_iff] at hx ⊢
  dsimp only [lowerBoundSub, lowerBoundTop] at hx ⊢
  refine ⟨le_trans (by positivity) hx.1, lt_of_lt_of_le hx.2 ?_⟩
  exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : i + 2 ≤ n)

private theorem lowerBoundSub_length (i : ℕ) :
    (lowerBoundSub i).length = (2 : ℝ) ^ (i + 1) := by
  rw [RealInterval.length_eq]
  dsimp only [lowerBoundSub]
  ring

private theorem sum_pow_two_inj {m : ℕ} {X Y : Finset ℕ}
    (hX : X ⊆ Finset.range m) (hY : Y ⊆ Finset.range m)
    (heq : ∑ i ∈ X, (2 : ℕ) ^ i = ∑ i ∈ Y, (2 : ℕ) ^ i) : X = Y := by
  induction m generalizing X Y with
  | zero =>
    simp only [Finset.range_zero, Finset.subset_empty] at hX hY
    rw [hX, hY]
  | succ m ih =>
    have hsum_lt : ∀ S : Finset ℕ, S ⊆ Finset.range m → ∑ i ∈ S, (2 : ℕ) ^ i < 2 ^ m := by
      intro S hS
      calc ∑ i ∈ S, (2 : ℕ) ^ i
          ≤ ∑ i ∈ Finset.range m, (2 : ℕ) ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)
        _ < 2 ^ m := by
            have hgeom : ∀ r : ℕ, ∑ i ∈ Finset.range r, (2 : ℕ) ^ i + 1 = 2 ^ r := by
              intro r; induction r with
              | zero => simp
              | succ k ihk =>
                rw [Finset.sum_range_succ]
                have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
                omega
            have := hgeom m
            omega
    have hsub_erase : ∀ S : Finset ℕ, S ⊆ Finset.range (m + 1) → S.erase m ⊆ Finset.range m := by
      intro S hS x hx
      have hx1 := hS (Finset.mem_of_mem_erase hx)
      have hx2 := Finset.ne_of_mem_erase hx
      simp only [Finset.mem_range] at hx1 ⊢
      omega
    have hmem_iff : m ∈ X ↔ m ∈ Y := by
      by_cases hmX : m ∈ X <;> by_cases hmY : m ∈ Y
      · exact iff_of_true hmX hmY
      · exfalso
        have h1 : 2 ^ m ≤ ∑ i ∈ X, (2 : ℕ) ^ i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmX
        have hY_sub : Y ⊆ Finset.range m := by
          intro x hx
          have hx1 := hY hx
          have hx2 : x ≠ m := fun h => hmY (h ▸ hx)
          simp only [Finset.mem_range] at hx1 ⊢; omega
        have h2 := hsum_lt Y hY_sub
        omega
      · exfalso
        have h1 : 2 ^ m ≤ ∑ i ∈ Y, (2 : ℕ) ^ i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmY
        have hX_sub : X ⊆ Finset.range m := by
          intro x hx
          have hx1 := hX hx
          have hx2 : x ≠ m := fun h => hmX (h ▸ hx)
          simp only [Finset.mem_range] at hx1 ⊢; omega
        have h2 := hsum_lt X hX_sub
        omega
      · exact iff_of_false hmX hmY
    by_cases hmX : m ∈ X
    · have hmY : m ∈ Y := hmem_iff.mp hmX
      have heq' : ∑ i ∈ X.erase m, (2 : ℕ) ^ i = ∑ i ∈ Y.erase m, (2 : ℕ) ^ i := by
        have h1 := Finset.add_sum_erase X (fun i => (2 : ℕ) ^ i) hmX
        have h2 := Finset.add_sum_erase Y (fun i => (2 : ℕ) ^ i) hmY
        omega
      have hE := ih (hsub_erase X hX) (hsub_erase Y hY) heq'
      rw [← Finset.insert_erase hmX, ← Finset.insert_erase hmY, hE]
    · have hmY : m ∉ Y := fun h => hmX (hmem_iff.mpr h)
      have hX' : X ⊆ Finset.range m := by
        intro x hx; have := hX hx; have : x ≠ m := fun h => hmX (h ▸ hx)
        simp only [Finset.mem_range] at *; omega
      have hY' : Y ⊆ Finset.range m := by
        intro x hx; have := hY hx; have : x ≠ m := fun h => hmY (h ▸ hx)
        simp only [Finset.mem_range] at *; omega
      exact ih hX' hY' heq

private theorem intervalSetLength_coveredArea_disjoint {ℐ S : Finset RealInterval}
    (hS : S ⊆ ℐ) (hdisj : ∀ I ∈ S, ∀ J ∈ S, I ≠ J → Disjoint I.toSet J.toSet) :
    intervalSetLength (coveredArea S) = ∑ I ∈ S, I.length := by
  classical
  let g := gridOf ℐ
  have hmask_disj : ∀ I ∈ S, ∀ J ∈ S, I ≠ J →
      Disjoint (intervalMask ℐ I) (intervalMask ℐ J) := by
    intro I hI J hJ hne
    rw [Finset.disjoint_left]
    intro k hkI hkJ
    have hxI : (g.cellInterval k).startPt ∈ I.toSet := by
      rw [← setOfMask_intervalMask_of_mem (hS hI)]
      exact g.mem_setOfMask.mpr ⟨k, hkI, RealInterval.startPt_mem _⟩
    have hxJ : (g.cellInterval k).startPt ∈ J.toSet := by
      rw [← setOfMask_intervalMask_of_mem (hS hJ)]
      exact g.mem_setOfMask.mpr ⟨k, hkJ, RealInterval.startPt_mem _⟩
    exact Set.disjoint_left.mp (hdisj I hI J hJ hne) hxI hxJ
  have hcov_eq : g.setOfMask (coveredMask ℐ S) = g.setOfMask (S.biUnion (intervalMask ℐ)) := by
    rw [setOfMask_coveredMask hS, g.setOfMask_biUnion]
    ext x
    simp only [mem_coveredArea, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨I, hI, hx⟩; exact ⟨I, hI, (setOfMask_intervalMask_of_mem (hS hI)).symm ▸ hx⟩
    · rintro ⟨I, hI, hx⟩; exact ⟨I, hI, setOfMask_intervalMask_of_mem (hS hI) ▸ hx⟩
  rw [← setOfMask_coveredMask hS, hcov_eq, g.intervalSetLength_setOfMask,
    EndpointGrid.maskLength_eq, Finset.sum_biUnion hmask_disj]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [← EndpointGrid.maskLength_eq, ← g.intervalSetLength_setOfMask,
    setOfMask_intervalMask_of_mem (hS hI), intervalSetLength_singleton]

private theorem intervalSetLength_top_sdiff_subs [DecidableEq RealInterval] {n : ℕ} {X : Finset ℕ}
    (hX : X ⊆ Finset.range (n - 1)) :
    intervalSetLength ((lowerBoundTop n).toSet \ coveredArea (X.image lowerBoundSub)) =
      (2 : ℝ) ^ n - ∑ i ∈ X, (2 : ℝ) ^ (i + 1) := by
  let ℐ := lowerBoundInstance n
  have htop_mem : lowerBoundTop n ∈ ℐ := by
    unfold ℐ lowerBoundInstance
    exact @Finset.mem_insert_self _ (Classical.decEq _) _ _
  have hsub_P : X.image lowerBoundSub ⊆ ℐ := by
    intro I hI
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
    unfold ℐ lowerBoundInstance
    exact @Finset.mem_insert_of_mem _ (Classical.decEq _) _ _ _
      (@Finset.mem_image_of_mem _ _ (Classical.decEq _) _ lowerBoundSub _ (hX hi))
  have hsub_area : coveredArea (X.image lowerBoundSub) ⊆ (lowerBoundTop n).toSet := by
    intro x hx
    obtain ⟨I, hI, hxI⟩ := mem_coveredArea.mp hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
    exact lowerBoundSub_subset_top (Finset.mem_range.mp (hX hi)) hxI
  have hadd : intervalSetLength ((lowerBoundTop n).toSet \ coveredArea (X.image lowerBoundSub)) +
      intervalSetLength ((lowerBoundTop n).toSet ∩ coveredArea (X.image lowerBoundSub)) =
      intervalSetLength (lowerBoundTop n).toSet := by
    have h := (gridOf ℐ).intervalSetLength_setOfMask_sdiff_add_inter
      (intervalMask ℐ (lowerBoundTop n)) (coveredMask ℐ (X.image lowerBoundSub))
    rwa [setOfMask_intervalMask_of_mem htop_mem, setOfMask_coveredMask hsub_P] at h
  have hinter : (lowerBoundTop n).toSet ∩ coveredArea (X.image lowerBoundSub) =
      coveredArea (X.image lowerBoundSub) := Set.inter_eq_right.mpr hsub_area
  rw [hinter, intervalSetLength_singleton] at hadd
  have hcov_len : intervalSetLength (coveredArea (X.image lowerBoundSub)) =
      ∑ i ∈ X, (2 : ℝ) ^ (i + 1) := by
    rw [intervalSetLength_coveredArea_disjoint hsub_P]
    · rw [Finset.sum_image (fun a _ b _ h => lowerBoundSub_inj h)]
      refine Finset.sum_congr rfl fun i _ => lowerBoundSub_length i
    · intro I hI J hJ hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hI
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hJ
      exact lowerBoundSub_disjoint (fun h => hne (congrArg lowerBoundSub h))
  have htop_len : (lowerBoundTop n).length = (2 : ℝ) ^ n := by
    rw [RealInterval.length_eq]; dsimp only [lowerBoundTop]; ring
  linarith

/-- Build an ordering of `lowerBoundInstance n` from any duplicate-free list `L` containing all
elements of `lowerBoundInstance n`. -/
private noncomputable def orderingOfList {ℐ : Finset RealInterval} (L : List RealInterval)
    (hnd : L.Nodup) (hmem : ∀ I, I ∈ L ↔ I ∈ ℐ) : Ordering ℐ := by
  classical
  have hto : L.toFinset = ℐ := by ext I; simp [hmem]
  have hlen : L.length = ℐ.card := by rw [← hto, List.toFinset_card_of_nodup hnd]
  exact Equiv.ofBijective
    (fun k : Fin ℐ.card => ⟨L[k.val]'(hlen.symm ▸ k.isLt), (hmem _).mp (List.getElem_mem _)⟩)
    ⟨fun a b hab => by
       have hinj := List.nodup_iff_injective_getElem.mp hnd
       have hval : (⟨a.val, hlen.symm ▸ a.isLt⟩ : Fin L.length) =
           ⟨b.val, hlen.symm ▸ b.isLt⟩ := hinj (congrArg Subtype.val hab)
       exact Fin.ext (congrArg (fun x : Fin L.length => x.val) hval),
     fun x => by
       obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((hmem x.1).mpr x.2)
       exact ⟨⟨i, hlen ▸ hi⟩, Subtype.ext hget⟩⟩

private theorem orderingOfList_exposedPart [DecidableEq RealInterval]
    {ℐ : Finset RealInterval} {L : List RealInterval}
    (hnd : L.Nodup) (hmem : ∀ I, I ∈ L ↔ I ∈ ℐ) (k : Fin ℐ.card)
    (hk : k.val < L.length) :
    let σ := orderingOfList L hnd hmem
    (σ k : RealInterval) = L[k.val]'hk ∧
    beforeSet σ k = (L.take k.val).toFinset := by
  classical
  have hto : L.toFinset = ℐ := by ext I; simp [hmem]
  have hlen : L.length = ℐ.card := by rw [← hto, List.toFinset_card_of_nodup hnd]
  refine ⟨rfl, ?_⟩
  ext I
  rw [mem_beforeSet, List.mem_toFinset]
  constructor
  · rintro ⟨j, hjk, rfl⟩
    have hj_take : j.val < (L.take k.val).length := by
      simp only [List.length_take]; have := Fin.lt_def.mp hjk; omega
    have hgt : (L.take k.val)[j.val]'hj_take = L[j.val]'(hlen.symm ▸ j.isLt) := List.getElem_take
    change L[j.val]'(hlen.symm ▸ j.isLt) ∈ L.take k.val
    rw [← hgt]
    exact List.getElem_mem hj_take
  · intro hI
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hI
    have hjk : j < k.val := by simp only [List.length_take] at hj; omega
    have hj_c : j < ℐ.card := lt_trans hjk k.isLt
    rw [List.getElem_take] at hget
    exact ⟨⟨j, hj_c⟩, Fin.lt_def.mpr hjk, hget⟩

/-- **Lemma 9 (`lem:lower-bound`)**: For every `n ≥ 2`, `lowerBoundInstance n` has `n` intervals,
at least `2^(n - 1)` distinct non-empty exposed-part lengths, and for every `E ∈ ℰ_ℐ`, there is an
ordering of `ℐ` in which no interval has an exposed part of length `|E|`. -/
theorem exists_lower_bound_instance {n : ℕ} (hn : 2 ≤ n) :
    let ℐ := lowerBoundInstance n
    ℐ.card = n ∧
    2 ^ (n - 1) ≤ (exposedLengthsFinset ℐ).card ∧
    ∀ E ∈ exposedParts ℐ, ∃ σ : Ordering ℐ,
      ∀ k : Fin ℐ.card, intervalSetLength (exposedPart σ k) ≠ intervalSetLength E := by
  classical
  set ℐ := lowerBoundInstance n
  refine ⟨card_lowerBoundInstance hn, ?_, ?_⟩
  · -- At least `2^(n - 1)` distinct exposed-part lengths via `X ⊆ range (n - 1)`
    have hcard_pow : (Finset.range (n - 1)).powerset.card = 2 ^ (n - 1) := by
      simp [Finset.card_powerset, Finset.card_range]
    rw [← hcard_pow]
    refine Finset.card_le_card_of_injOn
      (fun X : Finset ℕ => (2 : ℝ) ^ n - ∑ i ∈ X, (2 : ℝ) ^ (i + 1)) ?_ ?_
    · intro X hX
      have hX_sub : X ⊆ Finset.range (n - 1) := Finset.mem_powerset.mp hX
      refine Finset.mem_coe.mpr (mem_exposedLengthsFinset.mpr ?_)
      refine ⟨(lowerBoundTop n).toSet \ coveredArea (X.image lowerBoundSub), ?_,
        intervalSetLength_top_sdiff_subs hX_sub⟩
      refine mem_exposedParts_iff.mpr ⟨⟨0, ?_⟩, lowerBoundTop n, Finset.mem_insert_self _ _,
        X.image lowerBoundSub, ?_, ?_, rfl⟩
      · refine ⟨⟨le_refl _, show (0 : ℝ) < (2 : ℝ) ^ n by positivity⟩, fun hcov => ?_⟩
        obtain ⟨I, hI, h0I⟩ := mem_coveredArea.mp hcov
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hI
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
        change (2 : ℝ) ^ (i + 1) ≤ 0 ∧ _ at h0I
        linarith
      · intro I hI
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem lowerBoundSub (hX_sub hi))
      · intro hmem
        exact lowerBoundTop_not_mem_subs n (Finset.image_subset_image hX_sub hmem)
    · intro X hX Y hY heq
      have hX_sub : X ⊆ Finset.range (n - 1) := Finset.mem_powerset.mp hX
      have hY_sub : Y ⊆ Finset.range (n - 1) := Finset.mem_powerset.mp hY
      have hsum_real : ∑ i ∈ X, (2 : ℝ) ^ (i + 1) = ∑ i ∈ Y, (2 : ℝ) ^ (i + 1) := by linarith
      have hsum_nat : ∑ i ∈ X, 2 * (2 : ℕ) ^ i = ∑ i ∈ Y, 2 * (2 : ℕ) ^ i := by
        have hcast : ∀ S : Finset ℕ, ((∑ i ∈ S, 2 * (2 : ℕ) ^ i : ℕ) : ℝ) =
            ∑ i ∈ S, (2 : ℝ) ^ (i + 1) := fun S => by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => by push_cast; ring
        have : ((∑ i ∈ X, 2 * (2 : ℕ) ^ i : ℕ) : ℝ) = ((∑ i ∈ Y, 2 * (2 : ℕ) ^ i : ℕ) : ℝ) := by
          rw [hcast X, hcast Y, hsum_real]
        exact_mod_cast this
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_nat
      exact sum_pow_two_inj hX_sub hY_sub (by omega)
  · -- For every `E ∈ exposedParts ℐ`, construct an ordering avoiding `intervalSetLength E`
    intro E hE
    have hE_pos : 0 < intervalSetLength E := by
      obtain ⟨hEne, I, hI, P, hP, _, rfl⟩ := mem_exposedParts_iff.mp hE
      rw [← setOfMask_exposedDiffMask hI hP, (gridOf ℐ).intervalSetLength_setOfMask_pos_iff]
      obtain ⟨x, hx⟩ := hEne
      rw [← setOfMask_exposedDiffMask hI hP, (gridOf ℐ).mem_setOfMask] at hx
      obtain ⟨k, hk, _⟩ := hx
      exact ⟨k, hk⟩
    -- Either `|E| = 2^(i+1)` for some `i < n - 1`, or not.
    by_cases hpow : ∃ i < n - 1, intervalSetLength E = (2 : ℝ) ^ (i + 1)
    · -- Case 1: `|E| = 2^(i+1)` for some `i < n - 1`.
      -- Ordering: all `lowerBoundSub j` (`j ≠ i`), then `lowerBoundTop n`, then `lowerBoundSub i`.
      obtain ⟨i0, hi0, hE_eq⟩ := hpow
      let others := ((List.range (n - 1)).filter (· ≠ i0)).map lowerBoundSub
      let L : List RealInterval := others ++ [lowerBoundTop n, lowerBoundSub i0]
      have hothers_nd : others.Nodup :=
        ((List.nodup_range.filter _).map lowerBoundSub_inj)
      have hL_nd : L.Nodup := by
        rw [List.nodup_append]
        refine ⟨hothers_nd, ?_, ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            List.nodup_nil, and_true, not_false_eq_true]
          intro heq
          exact lowerBoundTop_not_mem_subs n
            (heq ▸ Finset.mem_image_of_mem lowerBoundSub (Finset.mem_range.mpr hi0))
        · intro a ha b hb heq
          subst heq
          simp only [others, List.mem_map, List.mem_filter, List.mem_range] at ha
          obtain ⟨j, ⟨hj, hji⟩, rfl⟩ := ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with htop | hsub
          · exact lowerBoundTop_not_mem_subs n
              (htop ▸ Finset.mem_image_of_mem lowerBoundSub (Finset.mem_range.mpr hj))
          · exact of_decide_eq_true hji (lowerBoundSub_inj hsub)
      have hL_mem : ∀ I, I ∈ L ↔ I ∈ ℐ := by
        intro I
        simp only [L, others, ℐ, lowerBoundInstance, List.mem_append, List.mem_map,
          List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
          Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro (⟨j, ⟨hj, _⟩, rfl⟩ | rfl | rfl)
          · exact Or.inr ⟨j, hj, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨i0, hi0, rfl⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact Or.inr (Or.inl rfl)
          · by_cases hji : j = i0
            · subst hji; exact Or.inr (Or.inr rfl)
            · exact Or.inl ⟨j, ⟨hj, decide_eq_true hji⟩, rfl⟩
      let σ := orderingOfList L hL_nd hL_mem
      refine ⟨σ, fun k => ?_⟩
      have hlen : L.length = ℐ.card := by
        have hto : L.toFinset = ℐ := by ext I; simp [hL_mem]
        rw [← hto, List.toFinset_card_of_nodup hL_nd]
      have hk_L : k.val < L.length := hlen.symm ▸ k.isLt
      obtain ⟨hσk, hbefk⟩ := orderingOfList_exposedPart hL_nd hL_mem k hk_L
      by_cases hk1 : k.val < others.length
      · -- `σ k = lowerBoundSub j` with `j ≠ i0`, disjoint from all earlier elements!
        have hget : L[k.val]'hk_L = others[k.val]'hk1 := List.getElem_append_left hk1
        have hmem_o : L[k.val]'hk_L ∈ others := hget ▸ List.getElem_mem hk1
        simp only [others, List.mem_map, List.mem_filter, List.mem_range] at hmem_o
        obtain ⟨j, ⟨_, hji⟩, hjeq⟩ := hmem_o
        have hdisj_bef : Disjoint (σ k : RealInterval).toSet (coveredArea (beforeSet σ k)) := by
          refine Set.disjoint_left.mpr fun x hxK hxC => ?_
          obtain ⟨J, hJ_bef, hxJ⟩ := mem_coveredArea.mp hxC
          rw [hbefk, List.mem_toFinset] at hJ_bef
          have hsub_take : L.take k.val = others.take k.val :=
            List.take_append_of_le_length (le_of_lt hk1)
          rw [hsub_take] at hJ_bef
          have hJ_o := List.mem_of_mem_take hJ_bef
          obtain ⟨a, ha, hgeta⟩ := List.getElem_of_mem hJ_bef
          have hak : a < k.val := by simp only [List.length_take] at ha; omega
          have hne_JK : J ≠ (σ k : RealInterval) := by
            intro heq
            rw [hσk, hget, ← hgeta, List.getElem_take] at heq
            have hinj := List.nodup_iff_injective_getElem.mp hothers_nd
            have hfin : (⟨a, lt_trans hak hk1⟩ : Fin others.length) = ⟨k.val, hk1⟩ := hinj heq
            have ha_eq : a = k.val := congrArg (fun x : Fin others.length => x.val) hfin
            omega
          simp only [others, List.mem_map, List.mem_filter, List.mem_range] at hJ_o
          obtain ⟨j', _, rfl⟩ := hJ_o
          rw [hσk, ← hjeq] at hxK hne_JK
          exact Set.disjoint_left.mp (lowerBoundSub_disjoint (fun h => hne_JK (by rw [h]))) hxJ hxK
        have hexp_eq : exposedPart σ k = (lowerBoundSub j).toSet := by
          rw [exposedPart_eq, hdisj_bef.sdiff_eq_left, hσk, ← hjeq]
        rw [hexp_eq, intervalSetLength_singleton, lowerBoundSub_length, hE_eq]
        intro heq
        have hnat : (2 : ℕ) ^ (j + 1) = (2 : ℕ) ^ (i0 + 1) := by exact_mod_cast heq
        have := Nat.pow_right_injective (by omega : 2 ≤ 2) hnat
        exact of_decide_eq_true hji (by omega)
      · by_cases hk2 : k.val = others.length
        · -- `σ k = lowerBoundTop n`; `beforeSet = others.toFinset`
          have hσ_top : (σ k : RealInterval) = lowerBoundTop n := by
            rw [hσk]; simp [L, hk2]
          have hbef_eq : beforeSet σ k = ((Finset.range (n - 1)).erase i0).image lowerBoundSub := by
            rw [hbefk, hk2]
            have htake : L.take others.length = others := List.take_left
            rw [htake]
            ext I
            simp only [others, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
              Finset.mem_image, Finset.mem_erase, Finset.mem_range, decide_eq_true_eq]
            tauto
          have hlen_top : intervalSetLength (exposedPart σ k) =
              (2 : ℝ) ^ n - ∑ j ∈ (Finset.range (n - 1)).erase i0, (2 : ℝ) ^ (j + 1) := by
            rw [exposedPart_eq, hσ_top, hbef_eq]
            exact intervalSetLength_top_sdiff_subs (Finset.erase_subset _ _)
          have hgeom_real : ∑ j ∈ Finset.range (n - 1), (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ n - 2 := by
            have hgeom_nat : ∑ j ∈ Finset.range (n - 1), (2 : ℕ) ^ (j + 1) + 2 = 2 ^ n := by
              have h1 : ∀ m : ℕ, ∑ j ∈ Finset.range m, (2 : ℕ) ^ (j + 1) + 2 = 2 ^ (m + 1) := by
                intro m; induction m with
                | zero => simp
                | succ k ihk =>
                  rw [Finset.sum_range_succ]
                  have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
                  omega
              have := h1 (n - 1)
              have hn1 : n - 1 + 1 = n := by omega
              rw [hn1] at this; exact this
            have hcast : ((∑ j ∈ Finset.range (n - 1), (2 : ℕ) ^ (j + 1) : ℕ) : ℝ) + 2 =
                (2 : ℝ) ^ n := by exact_mod_cast hgeom_nat
            rw [Nat.cast_sum] at hcast
            have hsum_cast : (∑ j ∈ Finset.range (n - 1), (((2 : ℕ) ^ (j + 1) : ℕ) : ℝ)) =
                ∑ j ∈ Finset.range (n - 1), (2 : ℝ) ^ (j + 1) :=
              Finset.sum_congr rfl fun _ _ => by push_cast; rfl
            rw [hsum_cast] at hcast
            linarith
          have herase := Finset.add_sum_erase (Finset.range (n - 1)) (fun j => (2 : ℝ) ^ (j + 1))
            (Finset.mem_range.mpr hi0)
          rw [hlen_top, hE_eq]
          linarith [hgeom_real, herase]
        · -- `k.val = others.length + 1`, so `σ k = lowerBoundSub i0`, completely covered by top!
          have hk3 : k.val = others.length + 1 := by
            have : L.length = others.length + 2 := by simp [L]
            omega
          have hσ_i0 : (σ k : RealInterval) = lowerBoundSub i0 := by
            rw [hσk]; simp [L, hk3]
          have htop_bef : lowerBoundTop n ∈ beforeSet σ k := by
            rw [hbefk, List.mem_toFinset, hk3]
            have htake : L.take (others.length + 1) = others ++ [lowerBoundTop n] := by
              simp [L, List.take_append]
            rw [htake]; simp
          have hemp : exposedPart σ k = ∅ := by
            rw [exposedPart_eq, hσ_i0, Set.sdiff_eq_empty]
            intro x hx
            exact mem_coveredArea.mpr ⟨lowerBoundTop n, htop_bef, lowerBoundSub_subset_top hi0 hx⟩
          rw [hemp, intervalSetLength_empty]
          linarith
    · -- Case 2: `|E|` is NOT of the form `2^(i+1)` for any `i < n - 1`.
      -- Ordering `(I_1, ..., I_{n-1}, I_n)` only has exposed lengths `2^1, ..., 2^(n-1)`!
      let subs := (List.range (n - 1)).map lowerBoundSub
      let L : List RealInterval := subs ++ [lowerBoundTop n]
      have hsubs_nd : subs.Nodup := List.nodup_range.map lowerBoundSub_inj
      have hL_nd : L.Nodup := by
        rw [List.nodup_append]
        refine ⟨hsubs_nd, List.nodup_singleton _, ?_⟩
        intro a ha b hb heq
        subst heq
        simp only [List.mem_singleton] at hb; subst hb
        simp only [subs, List.mem_map, List.mem_range] at ha
        obtain ⟨j, hj, hjeq⟩ := ha
        exact lowerBoundTop_not_mem_subs n
          (hjeq ▸ Finset.mem_image_of_mem lowerBoundSub (Finset.mem_range.mpr hj))
      have hL_mem : ∀ I, I ∈ L ↔ I ∈ ℐ := by
        intro I
        simp only [L, subs, ℐ, lowerBoundInstance, List.mem_append, List.mem_map, List.mem_range,
          List.mem_singleton, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro (⟨j, hj, rfl⟩ | rfl)
          · exact Or.inr ⟨j, hj, rfl⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact Or.inr rfl
          · exact Or.inl ⟨j, hj, rfl⟩
      let σ := orderingOfList L hL_nd hL_mem
      refine ⟨σ, fun k => ?_⟩
      have hlen : L.length = ℐ.card := by
        have hto : L.toFinset = ℐ := by ext I; simp [hL_mem]
        rw [← hto, List.toFinset_card_of_nodup hL_nd]
      have hk_L : k.val < L.length := hlen.symm ▸ k.isLt
      obtain ⟨hσk, hbefk⟩ := orderingOfList_exposedPart hL_nd hL_mem k hk_L
      by_cases hk1 : k.val < subs.length
      · have hget : L[k.val]'hk_L = subs[k.val]'hk1 := List.getElem_append_left hk1
        have hmem_s : L[k.val]'hk_L ∈ subs := hget ▸ List.getElem_mem hk1
        simp only [subs, List.mem_map, List.mem_range] at hmem_s
        obtain ⟨j, hj, hjeq⟩ := hmem_s
        have hdisj_bef : Disjoint (σ k : RealInterval).toSet (coveredArea (beforeSet σ k)) := by
          refine Set.disjoint_left.mpr fun x hxK hxC => ?_
          obtain ⟨J, hJ_bef, hxJ⟩ := mem_coveredArea.mp hxC
          rw [hbefk, List.mem_toFinset] at hJ_bef
          have hsub_take : L.take k.val = subs.take k.val :=
            List.take_append_of_le_length (le_of_lt hk1)
          rw [hsub_take] at hJ_bef
          have hJ_s := List.mem_of_mem_take hJ_bef
          obtain ⟨a, ha, hgeta⟩ := List.getElem_of_mem hJ_bef
          have hak : a < k.val := by simp only [List.length_take] at ha; omega
          have hne_JK : J ≠ (σ k : RealInterval) := by
            intro heq
            rw [hσk, hget, ← hgeta, List.getElem_take] at heq
            have hinj := List.nodup_iff_injective_getElem.mp hsubs_nd
            have hfin : (⟨a, lt_trans hak hk1⟩ : Fin subs.length) = ⟨k.val, hk1⟩ := hinj heq
            have ha_eq : a = k.val := congrArg (fun x : Fin subs.length => x.val) hfin
            omega
          simp only [subs, List.mem_map, List.mem_range] at hJ_s
          obtain ⟨j', _, rfl⟩ := hJ_s
          rw [hσk, ← hjeq] at hxK hne_JK
          exact Set.disjoint_left.mp (lowerBoundSub_disjoint (fun h => hne_JK (by rw [h]))) hxJ hxK
        have hexp_eq : exposedPart σ k = (lowerBoundSub j).toSet := by
          rw [exposedPart_eq, hdisj_bef.sdiff_eq_left, hσk, ← hjeq]
        rw [hexp_eq, intervalSetLength_singleton, lowerBoundSub_length]
        intro heq
        exact hpow ⟨j, hj, heq.symm⟩
      · -- `k.val = subs.length`, so `σ k = lowerBoundTop n` with exposed length `2 = 2^(0+1)`!
        have hk2 : k.val = subs.length := by
          have : L.length = subs.length + 1 := by simp [L]
          omega
        have hσ_top : (σ k : RealInterval) = lowerBoundTop n := by
          rw [hσk]; simp [L, hk2]
        have hbef_eq : beforeSet σ k = (Finset.range (n - 1)).image lowerBoundSub := by
          rw [hbefk, hk2, List.take_left]
          ext I; simp [subs]
        have hlen_top : intervalSetLength (exposedPart σ k) =
            (2 : ℝ) ^ n - ∑ j ∈ Finset.range (n - 1), (2 : ℝ) ^ (j + 1) := by
          rw [exposedPart_eq, hσ_top, hbef_eq]
          exact intervalSetLength_top_sdiff_subs (Finset.Subset.refl _)
        have hgeom_real : ∑ j ∈ Finset.range (n - 1), (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ n - 2 := by
          have hgeom_nat : ∑ j ∈ Finset.range (n - 1), (2 : ℕ) ^ (j + 1) + 2 = 2 ^ n := by
            have h1 : ∀ m : ℕ, ∑ j ∈ Finset.range m, (2 : ℕ) ^ (j + 1) + 2 = 2 ^ (m + 1) := by
              intro m; induction m with
              | zero => simp
              | succ k ihk =>
                rw [Finset.sum_range_succ]
                have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
                omega
            have := h1 (n - 1)
            have hn1 : n - 1 + 1 = n := by omega
            rw [hn1] at this; exact this
          have hcast : ((∑ j ∈ Finset.range (n - 1), (2 : ℕ) ^ (j + 1) : ℕ) : ℝ) + 2 =
              (2 : ℝ) ^ n := by exact_mod_cast hgeom_nat
          rw [Nat.cast_sum] at hcast
          have hsum_cast : (∑ j ∈ Finset.range (n - 1), (((2 : ℕ) ^ (j + 1) : ℕ) : ℝ)) =
              ∑ j ∈ Finset.range (n - 1), (2 : ℝ) ^ (j + 1) :=
            Finset.sum_congr rfl fun _ _ => by push_cast; rfl
          rw [hsum_cast] at hcast
          linarith
        rw [hlen_top]
        intro heq
        exact hpow ⟨0, by omega, by norm_num; linarith [hgeom_real, heq]⟩

/-! ### Theorem 5 (`thm:lower-bound`): Exponential query lower bound -/

/-- **Theorem 5 (`thm:lower-bound`)**: Any deterministic oracle algorithm `prog` that computes an
optimal interval ordering for every cost function `f : ℝ → ℝ` must make at least `2^(n - 1)`
oracle queries on `lowerBoundInstance n` (of size `n ≥ 2`) for every `f`. -/
theorem oracle_lower_bound
    (prog : (ℐ : Finset RealInterval) → FreeM CostOracleQuery (Ordering ℐ))
    (hcorrect : ∀ (f : ℝ → ℝ) (ℐ : Finset RealInterval),
      IsOptimalOrdering f ((prog ℐ).eval (CostOracleQuery.ofFun f)))
    {n : ℕ} (hn : 2 ≤ n) (f : ℝ → ℝ) :
    2 ^ (n - 1) ≤ (prog (lowerBoundInstance n)).countQueries (CostOracleQuery.ofFun f) := by
  classical
  set ℐ := lowerBoundInstance n
  obtain ⟨_, hcard_len, havoid⟩ := exists_lower_bound_instance hn
  by_contra hlt
  push Not at hlt
  have hcard_q : (queriedPoints f (prog ℐ)).card < (exposedLengthsFinset ℐ).card :=
    lt_of_le_of_lt (card_queriedPoints_le_countQueries f (prog ℐ)) (lt_of_lt_of_le hlt hcard_len)
  have hnot_sub : ¬ exposedLengthsFinset ℐ ⊆ queriedPoints f (prog ℐ) := fun hsub =>
    not_le.mpr hcard_q (Finset.card_le_card hsub)
  obtain ⟨L, hL_mem, hL_notq⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨E, hE_mem, hEL⟩ := mem_exposedLengthsFinset.mp hL_mem
  set σ := (prog ℐ).eval (CostOracleQuery.ofFun f)
  -- Split on whether `σ` uses exposed-part length `L`
  by_cases huses : ∃ k : Fin ℐ.card, intervalSetLength (exposedPart σ k) = L
  · -- `σ` uses length `L`: raise `f*(L)` so the avoiding ordering `τ` beats `σ`!
    obtain ⟨τ, hτ_avoid⟩ := havoid E hE_mem
    let M : ℝ := seqCost f τ - seqCost f σ + f L + 1
    let f' : ℝ → ℝ := fun x => if x = L then M else f x
    have hagree : ∀ x ∈ queriedPoints f (prog ℐ), f' x = f x := fun x hx => by
      have hne : x ≠ L := fun h => hL_notq (h ▸ hx)
      simp [f', hne]
    have heval' : (prog ℐ).eval (CostOracleQuery.ofFun f') = σ :=
      eval_eq_of_agree_on_queriedPoints (prog ℐ) hagree
    have hopt' : IsOptimalOrdering f' σ := heval' ▸ hcorrect f' ℐ
    have hcost_τ : seqCost f' τ = seqCost f τ := by
      rw [seqCost_eq, seqCost_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hne : intervalSetLength (exposedPart τ k) ≠ L := hEL ▸ hτ_avoid k
      simp [f', hne]
    let cntL : Finset (Fin ℐ.card) :=
      Finset.univ.filter fun k => intervalSetLength (exposedPart σ k) = L
    have hcntL_pos : 1 ≤ cntL.card := by
      obtain ⟨k0, hk0⟩ := huses
      exact Finset.card_pos.mpr ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0⟩⟩
    have hcost_σ : seqCost f' σ = seqCost f σ + (cntL.card : ℝ) * (M - f L) := by
      rw [seqCost_eq, seqCost_eq]
      have hdiff : ∑ k : Fin ℐ.card, f' (intervalSetLength (exposedPart σ k)) -
          ∑ k : Fin ℐ.card, f (intervalSetLength (exposedPart σ k)) =
          ∑ k : Fin ℐ.card, (f' (intervalSetLength (exposedPart σ k)) -
            f (intervalSetLength (exposedPart σ k))) := (Finset.sum_sub_distrib _ _).symm
      have hsum : ∑ k : Fin ℐ.card, (f' (intervalSetLength (exposedPart σ k)) -
            f (intervalSetLength (exposedPart σ k))) = (cntL.card : ℝ) * (M - f L) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k => intervalSetLength (exposedPart σ k) = L)]
        have h1 : ∑ k ∈ cntL, (f' (intervalSetLength (exposedPart σ k)) -
            f (intervalSetLength (exposedPart σ k))) = (cntL.card : ℝ) * (M - f L) := by
          calc ∑ k ∈ cntL, (f' (intervalSetLength (exposedPart σ k)) -
                f (intervalSetLength (exposedPart σ k)))
              = ∑ _k ∈ cntL, (M - f L) := Finset.sum_congr rfl fun k hk => by
                  have hkL := (Finset.mem_filter.mp hk).2
                  simp [f', hkL]
            _ = (cntL.card : ℝ) * (M - f L) := by simp; ring
        have h2 : ∑ k ∈ Finset.univ.filter (fun k => ¬intervalSetLength (exposedPart σ k) = L),
            (f' (intervalSetLength (exposedPart σ k)) -
              f (intervalSetLength (exposedPart σ k))) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hne := (Finset.mem_filter.mp hk).2
            simp [f', hne]
        change (∑ k ∈ cntL, _) + _ = _
        rw [h1, h2, add_zero]
      linarith
    have hle_opt : seqCost f' σ ≤ seqCost f' τ :=
      ((isOptimalOrdering_iff_eq_optCost f' σ).mp hopt') ▸ optCost_le f' τ
    have hM_ge : 1 ≤ M - f L := by
      have hσ_le_τ : seqCost f σ ≤ seqCost f τ :=
        ((isOptimalOrdering_iff_eq_optCost f σ).mp (hcorrect f ℐ)) ▸ optCost_le f τ
      dsimp only [M]; linarith
    have hcard_r : (1 : ℝ) ≤ (cntL.card : ℝ) := by exact_mod_cast hcntL_pos
    have hmul : M - f L ≤ (cntL.card : ℝ) * (M - f L) := by nlinarith
    dsimp only [M] at hmul hcost_σ
    linarith
  · -- `σ` does not use length `L`: lower `f*(L)` so an ordering `τ` using `E` beats `σ`!
    push Not at huses
    obtain ⟨_, τ, k0, hk0⟩ := mem_exposedParts.mp hE_mem
    have hτ_k0 : intervalSetLength (exposedPart τ k0) = L := hk0 ▸ hEL
    let M : ℝ := seqCost f σ - seqCost f τ + f L - 1
    let f' : ℝ → ℝ := fun x => if x = L then M else f x
    have hagree : ∀ x ∈ queriedPoints f (prog ℐ), f' x = f x := fun x hx => by
      have hne : x ≠ L := fun h => hL_notq (h ▸ hx)
      simp [f', hne]
    have heval' : (prog ℐ).eval (CostOracleQuery.ofFun f') = σ :=
      eval_eq_of_agree_on_queriedPoints (prog ℐ) hagree
    have hopt' : IsOptimalOrdering f' σ := heval' ▸ hcorrect f' ℐ
    have hcost_σ : seqCost f' σ = seqCost f σ := by
      rw [seqCost_eq, seqCost_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [f', huses k]
    let cntL : Finset (Fin ℐ.card) :=
      Finset.univ.filter fun k => intervalSetLength (exposedPart τ k) = L
    have hcntL_pos : 1 ≤ cntL.card :=
      Finset.card_pos.mpr ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_k0⟩⟩
    have hcost_τ : seqCost f' τ = seqCost f τ + (cntL.card : ℝ) * (M - f L) := by
      rw [seqCost_eq, seqCost_eq]
      have hdiff : ∑ k : Fin ℐ.card, f' (intervalSetLength (exposedPart τ k)) -
          ∑ k : Fin ℐ.card, f (intervalSetLength (exposedPart τ k)) =
          ∑ k : Fin ℐ.card, (f' (intervalSetLength (exposedPart τ k)) -
            f (intervalSetLength (exposedPart τ k))) := (Finset.sum_sub_distrib _ _).symm
      have hsum : ∑ k : Fin ℐ.card, (f' (intervalSetLength (exposedPart τ k)) -
            f (intervalSetLength (exposedPart τ k))) = (cntL.card : ℝ) * (M - f L) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k => intervalSetLength (exposedPart τ k) = L)]
        have h1 : ∑ k ∈ cntL, (f' (intervalSetLength (exposedPart τ k)) -
            f (intervalSetLength (exposedPart τ k))) = (cntL.card : ℝ) * (M - f L) := by
          calc ∑ k ∈ cntL, (f' (intervalSetLength (exposedPart τ k)) -
                f (intervalSetLength (exposedPart τ k)))
              = ∑ _k ∈ cntL, (M - f L) := Finset.sum_congr rfl fun k hk => by
                  have hkL := (Finset.mem_filter.mp hk).2
                  simp [f', hkL]
            _ = (cntL.card : ℝ) * (M - f L) := by simp; ring
        have h2 : ∑ k ∈ Finset.univ.filter (fun k => ¬intervalSetLength (exposedPart τ k) = L),
            (f' (intervalSetLength (exposedPart τ k)) -
              f (intervalSetLength (exposedPart τ k))) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hne := (Finset.mem_filter.mp hk).2
            simp [f', hne]
        change (∑ k ∈ cntL, _) + _ = _
        rw [h1, h2, add_zero]
      linarith
    have hle_opt : seqCost f' σ ≤ seqCost f' τ :=
      ((isOptimalOrdering_iff_eq_optCost f' σ).mp hopt') ▸ optCost_le f' τ
    have hM_le : M - f L ≤ -1 := by
      have hσ_le_τ : seqCost f σ ≤ seqCost f τ :=
        ((isOptimalOrdering_iff_eq_optCost f σ).mp (hcorrect f ℐ)) ▸ optCost_le f τ
      dsimp only [M]; linarith
    have hcard_r : (1 : ℝ) ≤ (cntL.card : ℝ) := by exact_mod_cast hcntL_pos
    have hmul : (cntL.card : ℝ) * (M - f L) ≤ M - f L := by nlinarith
    dsimp only [M] at hmul hcost_τ
    linarith

/-- **Theorem 5 (`thm:lower-bound`) in `Cslib.Query.LowerBound` form**: lifting a dependent
oracle solver `prog` to list-valued outputs yields a formal `Cslib.Query.LowerBound` of
`n ↦ if 2 ≤ n then 2 ^ (n - 1) else 0` with respect to input size `Finset.card`. -/
theorem oracle_lower_bound_cslib
    (prog : (ℐ : Finset RealInterval) → FreeM CostOracleQuery (Ordering ℐ))
    (hcorrect : ∀ (f : ℝ → ℝ) (ℐ : Finset RealInterval),
      IsOptimalOrdering f ((prog ℐ).eval (CostOracleQuery.ofFun f))) :
    Cslib.Query.LowerBound
      (fun ℐ : Finset RealInterval =>
        (fun σ : Ordering ℐ => (List.finRange ℐ.card).map fun k => (σ k : RealInterval)) <$>
          prog ℐ)
      Finset.card (fun n => if 2 ≤ n then 2 ^ (n - 1) else 0) := by
  intro n
  by_cases hn : 2 ≤ n
  · refine ⟨lowerBoundInstance n, (card_lowerBoundInstance hn).le,
      CostOracleQuery.ofFun (fun _ => 0), ?_⟩
    simp only [hn, ↓reduceIte, FreeM.countQueries_map]
    exact oracle_lower_bound prog hcorrect hn (fun _ => 0)
  · refine ⟨∅, Nat.zero_le n, CostOracleQuery.ofFun (fun _ => 0), ?_⟩
    simp [hn]

end Papers.arxiv_2604_24237
