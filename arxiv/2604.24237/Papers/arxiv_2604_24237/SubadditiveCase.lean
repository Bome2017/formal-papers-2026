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

public import Papers.arxiv_2604_24237.SubadditiveProperty
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Algorithm for Interval-Exposed and Subadditive Cases (Section 4.1)

This module formalizes Lemma 6 (`lem:interval-exposed-subset`), Theorem 2 (`thm:interval-exposed`),
and Corollary 1 (`cor:subadditive`) from Section 4.1 of Pawlowski and Froese (arXiv:2604.24237).

## Main definitions

* `Papers.arxiv_2604_24237.intervalExposedPartsFinset`: the subset `ℰ'_ℐ ⊆ ℰ_ℐ` of single-
  interval exposed parts.
* `Papers.arxiv_2604_24237.computeIntervalExposedM`: `O(n^3)` computation of `ℰ'_ℐ`.
* `Papers.arxiv_2604_24237.solveIntervalExposedM`: `O(n^5)` solver for Theorem 2 / Corollary 1.

## Main results

* `card_intervalExposedPartsFinset_le`, `computeIntervalExposedM_spec`,
  `computeIntervalExposedM_time_le` (Lemma 6, `lem:interval-exposed-subset`).
* `solveIntervalExposedM_correct_and_time` (Theorem 2, `thm:interval-exposed`).
* `solveSubadditiveM_correct_and_time` (Corollary 1, `cor:subadditive`).
-/

public section

namespace Papers.arxiv_2604_24237

open Cslib.Algorithms.Lean (TimeM)

/-! ### Lemma 6 (`lem:interval-exposed-subset`): `O(n^3)` enumeration of interval exposed parts -/

/-- If a single interval `J` equals `g.setOfMask M`, then both endpoints of `J` lie in `g.pts`. -/
private theorem endpoints_mem_pts_of_toSet_eq_setOfMask {g : EndpointGrid}
    {M : Finset (Fin g.numCells)} {J : RealInterval} (hJM : J.toSet = g.setOfMask M) :
    J.startPt ∈ g.pts ∧ J.endPt ∈ g.pts := by
  have hJs : J.startPt ∈ g.setOfMask M := hJM ▸ RealInterval.startPt_mem J
  obtain ⟨k0, hk0_M, hJs_k0⟩ := g.mem_setOfMask.mp hJs
  have hMne : M.Nonempty := ⟨k0, hk0_M⟩
  have hstart : J.startPt ∈ g.pts := by
    have hk0_sub : (g.cellInterval k0).toSet ⊆ J.toSet := fun x hx =>
      hJM.symm ▸ g.mem_setOfMask.mpr ⟨k0, hk0_M, hx⟩
    have hle1 : J.startPt ≤ (g.cellInterval k0).startPt :=
      ((RealInterval.toSet_subset_iff _ _).mp hk0_sub).1
    have heq : J.startPt = (g.cellInterval k0).startPt := le_antisymm hle1 hJs_k0.1
    rw [heq]
    exact List.getElem_mem _
  have hend : J.endPt ∈ g.pts := by
    let kmax := M.max' hMne
    have hkmax_M : kmax ∈ M := Finset.max'_mem M hMne
    have hkmax_sub : (g.cellInterval kmax).toSet ⊆ J.toSet := fun x hx =>
      hJM.symm ▸ g.mem_setOfMask.mpr ⟨kmax, hkmax_M, hx⟩
    have hle1 : (g.cellInterval kmax).endPt ≤ J.endPt :=
      ((RealInterval.toSet_subset_iff _ _).mp hkmax_sub).2
    have hle2 : J.endPt ≤ (g.cellInterval kmax).endPt := by
      by_contra hlt; push Not at hlt
      have hmem : (g.cellInterval kmax).endPt ∈ J.toSet :=
        ⟨le_trans ((RealInterval.toSet_subset_iff _ _).mp hkmax_sub).1
          (le_of_lt (g.cellInterval kmax).lt), hlt⟩
      rw [hJM, g.mem_setOfMask] at hmem
      obtain ⟨k, hkM, hxk⟩ := hmem
      have hkle : k.val ≤ kmax.val := Finset.le_max' M k hkM
      have hge : (g.cellInterval k).endPt ≤ (g.cellInterval kmax).endPt :=
        g.getElem_le_getElem (by have := lt_of_lt_of_eq k.isLt (EndpointGrid.numCells_eq _); omega)
          (by have := lt_of_lt_of_eq kmax.isLt (EndpointGrid.numCells_eq _); omega) (by omega)
      linarith [hxk.2]
    have heq : J.endPt = (g.cellInterval kmax).endPt := le_antisymm hle2 hle1
    rw [heq]
    exact List.getElem_mem _
  exact ⟨hstart, hend⟩

/-- The finite set `ℰ'_ℐ ⊆ ℰ_ℐ` of non-empty exposed parts that are single intervals. -/
noncomputable def intervalExposedPartsFinset (ℐ : Finset RealInterval) : Finset (Set ℝ) := by
  classical
  exact (exposedPartsFinset ℐ).filter fun E => ∃ J : RealInterval, E = J.toSet

theorem mem_intervalExposedPartsFinset {ℐ : Finset RealInterval} {E : Set ℝ} :
    E ∈ intervalExposedPartsFinset ℐ ↔
      E ∈ exposedParts ℐ ∧ ∃ J : RealInterval, E = J.toSet := by
  classical
  simp [intervalExposedPartsFinset, mem_exposedPartsFinset]

/-- Cardinality bound of **Lemma 6 (`lem:interval-exposed-subset`)**:
`|ℰ'_ℐ| ≤ 2 · |ℐ|^2` (`O(n^2)`). -/
theorem card_intervalExposedPartsFinset_le (ℐ : Finset RealInterval) :
    (intervalExposedPartsFinset ℐ).card ≤ 2 * ℐ.card ^ 2 := by
  classical
  let ep := endpointsFinset ℐ
  let pairs := (ep ×ˢ ep).filter fun p : ℝ × ℝ => p.1 < p.2
  have hcard_pairs : pairs.card ≤ 2 * ℐ.card ^ 2 := by
    have hdisj : Disjoint pairs ((ep ×ˢ ep).filter fun p : ℝ × ℝ => p.2 < p.1) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; linarith
    have hswap : ((ep ×ˢ ep).filter fun p : ℝ × ℝ => p.2 < p.1).card = pairs.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_p, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp_p
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
      · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        obtain ⟨hq_p, hlt⟩ := Finset.mem_filter.mp hq
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq_p
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
    have hsub : pairs ∪ ((ep ×ˢ ep).filter fun p : ℝ × ℝ => p.2 < p.1) ⊆ ep ×ˢ ep :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hswap, Finset.card_product] at hle
    have hep := card_endpointsFinset_le ℐ
    nlinarith
  refine le_trans ?_ hcard_pairs
  refine Finset.card_le_card_of_injOn
    (fun E => if h : ∃ J : RealInterval, E = J.toSet then (h.choose.startPt, h.choose.endPt)
      else (0, 0)) ?_ ?_
  · intro E hE
    obtain ⟨hE_exp, hJ⟩ := mem_intervalExposedPartsFinset.mp hE
    simp only [hJ, ↓reduceDIte]
    set J := hJ.choose
    have hJE : E = J.toSet := hJ.choose_spec
    have hJ_ep : J.startPt ∈ ep ∧ J.endPt ∈ ep := by
      obtain ⟨_, I, hI, P, hP, _, hIP⟩ := mem_exposedParts_iff.mp hE_exp
      have hJM : J.toSet = (gridOf ℐ).setOfMask (exposedDiffMask ℐ I P) := by
        rw [← hJE, ← hIP, setOfMask_exposedDiffMask hI hP]
      obtain ⟨hs, he⟩ := endpoints_mem_pts_of_toSet_eq_setOfMask hJM
      exact ⟨mem_gridOf_pts.mp hs, mem_gridOf_pts.mp he⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hJ_ep, J.lt⟩
  · intro E₁ hE₁ E₂ hE₂ heq
    obtain ⟨_, hJ₁⟩ := mem_intervalExposedPartsFinset.mp hE₁
    obtain ⟨_, hJ₂⟩ := mem_intervalExposedPartsFinset.mp hE₂
    simp only [hJ₁, hJ₂, ↓reduceDIte] at heq
    rw [hJ₁.choose_spec, hJ₂.choose_spec]
    congr 1
    exact RealInterval.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)

/-- Compute `minCovStart[a] = min ({a} ∪ {l < a | isCovered[l][a]})` in `O(m)` time. -/
@[expose] def scanMinCovStartM (isCovered : Array Bool) (m a : ℕ) :
    ℕ → ℕ → TimeM ℕ ℕ
  | 0, best => do
    TimeM.tick 1
    return best
  | l + 1, best => do
    TimeM.tick 1
    let best' := if gridTableGet isCovered m l a false then min best l else best
    scanMinCovStartM isCovered m a l best'

/-- Compute `maxCovEnd[b] = max ({b} ∪ {r > b | isCovered[b][r]})` in `O(m)` time. -/
@[expose] def scanMaxCovEndM (isCovered : Array Bool) (m b : ℕ) :
    ℕ → ℕ → TimeM ℕ ℕ
  | 0, best => do
    TimeM.tick 1
    return best
  | r + 1, best => do
    TimeM.tick 1
    let best' :=
      if b < r + 1 ∧ gridTableGet isCovered m b (r + 1) false then max best (r + 1) else best
    scanMaxCovEndM isCovered m b r best'

/-- Build arrays `minCovStart` and `maxCovEnd` of size `m` in `O(m^2)` time. -/
@[expose] def buildCovExtremesAuxM (isCovered : Array Bool) (m : ℕ) :
    ℕ → Array ℕ → Array ℕ → TimeM ℕ (Array ℕ × Array ℕ)
  | 0, minArr, maxArr => do
    TimeM.tick 1
    return (minArr, maxArr)
  | idx + 1, minArr, maxArr => do
    let lMin ← scanMinCovStartM isCovered m idx idx idx
    let rMax ← scanMaxCovEndM isCovered m idx (m - 1) idx
    TimeM.tick 1
    buildCovExtremesAuxM isCovered m idx (minArr.setIfInBounds idx lMin)
      (maxArr.setIfInBounds idx rMax)

/-- Check in `O(n)` time whether `[a, b)` is a single-interval exposed part using `minCovStart`
and `maxCovEnd`. -/
@[expose] def hasIntervalExposedWitnessM (intervals : List CompressedInterval)
    (a b lMin rMax : ℕ) : TimeM ℕ Bool :=
  match intervals with
  | [] => do
    TimeM.tick 1
    return false
  | cI :: rest => do
    TimeM.tick 1
    if decide (cI.l ≤ a ∧ b ≤ cI.r ∧ (cI.l = a ∨ lMin ≤ cI.l) ∧ (cI.r = b ∨ cI.r ≤ rMax)) then
      return true
    else
      hasIntervalExposedWitnessM rest a b lMin rMax

/-- Inner loop over `b` for `computeIntervalExposedM`. -/
@[expose] def intervalExposedInnerM (intervals : List CompressedInterval) (minArr maxArr : Array ℕ)
    (a : ℕ) : ℕ → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ)))
  | 0, acc => do
    TimeM.tick 1
    return acc
  | b + 1, acc =>
    if a < b + 1 then do
      let ok ← hasIntervalExposedWitnessM intervals a (b + 1) (minArr.getD a a)
        (maxArr.getD (b + 1) (b + 1))
      TimeM.tick 1
      let acc' := if ok then [(a, b + 1)] :: acc else acc
      intervalExposedInnerM intervals minArr maxArr a b acc'
    else do
      TimeM.tick 1
      return acc

/-- Outer loop over `a` for `computeIntervalExposedM`. -/
@[expose] def intervalExposedOuterM (intervals : List CompressedInterval) (minArr maxArr : Array ℕ)
    (m : ℕ) : ℕ → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ)))
  | 0, acc => do
    TimeM.tick 1
    return acc
  | a + 1, acc => do
    let acc' ← intervalExposedInnerM intervals minArr maxArr a (m - 1) acc
    intervalExposedOuterM intervals minArr maxArr m a acc'

/-- **Lemma 6 (`lem:interval-exposed-subset`)**: Compute `ℰ'_ℐ` (all non-empty single-interval
exposed parts of `ℐ`) in `O(n^3)` time. -/
@[expose] def computeIntervalExposedM (ci : CompressedInstance) (isCovered : Array Bool) :
    TimeM ℕ (List (List (ℕ × ℕ))) := do
  let m := ci.pts.size
  TimeM.tick m
  let extremes ← buildCovExtremesAuxM isCovered m m (Array.replicate m 0) (Array.replicate m 0)
  intervalExposedOuterM ci.intervals extremes.1 extremes.2 m m []

private theorem scanMinCovStartM_time (isCovered : Array Bool) (m a k best : ℕ) :
    (scanMinCovStartM isCovered m a k best).time = k + 1 := by
  induction k generalizing best with
  | zero => simp [scanMinCovStartM]
  | succ k ih => simp only [scanMinCovStartM, TimeM.time_bind, TimeM.time_tick, ih]; omega

private theorem scanMaxCovEndM_time (isCovered : Array Bool) (m b k best : ℕ) :
    (scanMaxCovEndM isCovered m b k best).time = k + 1 := by
  induction k generalizing best with
  | zero => simp [scanMaxCovEndM]
  | succ k ih => simp only [scanMaxCovEndM, TimeM.time_bind, TimeM.time_tick, ih]; omega

theorem buildCovExtremesAuxM_time (isCovered : Array Bool) (m k : ℕ)
    (minArr maxArr : Array ℕ) (hk : k ≤ m) :
    (buildCovExtremesAuxM isCovered m k minArr maxArr).time ≤ k * (2 * m + 3) + 1 := by
  induction k generalizing minArr maxArr with
  | zero => simp [buildCovExtremesAuxM]
  | succ k ih =>
    unfold buildCovExtremesAuxM
    simp only [TimeM.time_bind, TimeM.time_tick, scanMinCovStartM_time, scanMaxCovEndM_time]
    have hih := ih (minArr.setIfInBounds k (scanMinCovStartM isCovered m k k k).ret)
      (maxArr.setIfInBounds k (scanMaxCovEndM isCovered m k (m - 1) k).ret) (by omega)
    have hmul : (k + 1) * (2 * m + 3) = k * (2 * m + 3) + (2 * m + 3) := Nat.succ_mul _ _
    omega

theorem hasIntervalExposedWitnessM_time_le (intervals : List CompressedInterval)
    (a b lMin rMax : ℕ) :
    (hasIntervalExposedWitnessM intervals a b lMin rMax).time ≤ intervals.length + 1 := by
  induction intervals with
  | nil => simp [hasIntervalExposedWitnessM]
  | cons cI rest ih =>
    unfold hasIntervalExposedWitnessM
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp
    · omega

theorem hasIntervalExposedWitnessM_ret (intervals : List CompressedInterval)
    (a b lMin rMax : ℕ) :
    (hasIntervalExposedWitnessM intervals a b lMin rMax).ret = true ↔
      ∃ cI ∈ intervals, cI.l ≤ a ∧ b ≤ cI.r ∧ (cI.l = a ∨ lMin ≤ cI.l) ∧
        (cI.r = b ∨ cI.r ≤ rMax) := by
  induction intervals with
  | nil => simp [hasIntervalExposedWitnessM]
  | cons cI rest ih =>
    unfold hasIntervalExposedWitnessM
    simp only [TimeM.ret_bind, List.mem_cons]
    split_ifs with h
    · simp only [TimeM.ret_pure, true_iff]
      exact ⟨cI, Or.inl rfl, of_decide_eq_true h⟩
    · rw [ih]
      constructor
      · rintro ⟨J, hJ, hcond⟩; exact ⟨J, Or.inr hJ, hcond⟩
      · rintro ⟨J, rfl | hJ, hcond⟩
        · exact absurd (decide_eq_true hcond) h
        · exact ⟨J, hJ, hcond⟩

private theorem scanMinCovStartM_spec (isCovered : Array Bool) (m a k best : ℕ) :
    let res := (scanMinCovStartM isCovered m a k best).ret
    res ≤ best ∧
    (∀ l < k, gridTableGet isCovered m l a false = true → res ≤ l) ∧
    (res = best ∨ (res < k ∧ gridTableGet isCovered m res a false = true)) := by
  induction k generalizing best with
  | zero => simp [scanMinCovStartM]
  | succ k ih =>
    unfold scanMinCovStartM
    simp only [TimeM.ret_bind]
    set best' := if gridTableGet isCovered m k a false then min best k else best
    obtain ⟨h1, h2, h3⟩ := ih best'
    have hb'_le : best' ≤ best := by dsimp only [best']; split_ifs <;> omega
    refine ⟨le_trans h1 hb'_le, ?_, ?_⟩
    · intro l hl hcov
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | rfl
      · exact h2 l hlt hcov
      · have : best' = min best l := by simp [best', hcov]
        omega
    · rcases h3 with hEq | ⟨hlt, hcov⟩
      · dsimp only [best'] at hEq ⊢
        by_cases hc : gridTableGet isCovered m k a false = true
        · simp only [hc, ↓reduceIte] at hEq ⊢
          rcases le_total best k with hbk | hkb
          · left; rw [hEq, min_eq_left hbk]
          · right; rw [hEq, min_eq_right hkb]; exact ⟨Nat.lt_succ_self k, hc⟩
        · have hf : gridTableGet isCovered m k a false = false := Bool.eq_false_iff.mpr hc
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
          exact Or.inl hEq
      · exact Or.inr ⟨Nat.lt_succ_of_lt hlt, hcov⟩

private theorem scanMaxCovEndM_spec (isCovered : Array Bool) (m b k best : ℕ) :
    let res := (scanMaxCovEndM isCovered m b k best).ret
    best ≤ res ∧
    (∀ r, b < r → r ≤ k → gridTableGet isCovered m b r false = true → r ≤ res) ∧
    (res = best ∨ (b < res ∧ res ≤ k ∧ gridTableGet isCovered m b res false = true)) := by
  induction k generalizing best with
  | zero =>
    refine ⟨by simp [scanMaxCovEndM], fun r _ h => by omega, Or.inl (by simp [scanMaxCovEndM])⟩
  | succ k ih =>
    unfold scanMaxCovEndM
    simp only [TimeM.ret_bind]
    set best' := if b < k + 1 ∧ gridTableGet isCovered m b (k + 1) false then max best (k + 1)
      else best
    obtain ⟨h1, h2, h3⟩ := ih best'
    have hle_b' : best ≤ best' := by dsimp only [best']; split_ifs <;> omega
    refine ⟨le_trans hle_b' h1, ?_, ?_⟩
    · intro r hbr hrk hcov
      rcases eq_or_lt_of_le hrk with rfl | hlt
      · have : best' = max best (k + 1) := by simp [best', hbr, hcov]
        omega
      · exact h2 r hbr (by omega) hcov
    · rcases h3 with hEq | ⟨hlt, hle, hcov⟩
      · dsimp only [best'] at hEq ⊢
        by_cases hc : b < k + 1 ∧ gridTableGet isCovered m b (k + 1) false = true
        · simp only [hc, and_self, ↓reduceIte] at hEq ⊢
          rcases le_total best (k + 1) with hbk | hkb
          · right; rw [hEq, max_eq_right hbk]; exact ⟨hc.1, le_refl _, hc.2⟩
          · left; rw [hEq, max_eq_left hkb]
        · simp only [hc, ↓reduceIte] at hEq ⊢
          exact Or.inl hEq
      · exact Or.inr ⟨hlt, Nat.le_succ_of_le hle, hcov⟩

theorem buildCovExtremesAuxM_spec (isCovered : Array Bool) (m k : ℕ) (hk : k ≤ m)
    (minArr maxArr : Array ℕ) (hsz1 : minArr.size = m) (hsz2 : maxArr.size = m) :
    let res := (buildCovExtremesAuxM isCovered m k minArr maxArr).ret
    res.1.size = m ∧ res.2.size = m ∧
    (∀ a < k,
      res.1.getD a a ≤ a ∧
      (∀ l < a, gridTableGet isCovered m l a false = true → res.1.getD a a ≤ l) ∧
      (res.1.getD a a = a ∨
        (res.1.getD a a < a ∧ gridTableGet isCovered m (res.1.getD a a) a false = true))) ∧
    (∀ b < k,
      b ≤ res.2.getD b b ∧
      (∀ r, b < r → r < m → gridTableGet isCovered m b r false = true → r ≤ res.2.getD b b) ∧
      (res.2.getD b b = b ∨
        (b < res.2.getD b b ∧ res.2.getD b b < m ∧
          gridTableGet isCovered m b (res.2.getD b b) false = true))) ∧
    (∀ i, k ≤ i → i < m → res.1.getD i i = minArr.getD i i ∧ res.2.getD i i = maxArr.getD i i) := by
  induction k generalizing minArr maxArr with
  | zero => simp [buildCovExtremesAuxM, hsz1, hsz2]
  | succ k ih =>
    unfold buildCovExtremesAuxM
    simp only [TimeM.ret_bind]
    set lMin := (scanMinCovStartM isCovered m k k k).ret
    set rMax := (scanMaxCovEndM isCovered m k (m - 1) k).ret
    have hs1 := scanMinCovStartM_spec isCovered m k k k
    have hs2 := scanMaxCovEndM_spec isCovered m k (m - 1) k
    have hsz1' : (minArr.setIfInBounds k lMin).size = m := by simp [hsz1]
    have hsz2' : (maxArr.setIfInBounds k rMax).size = m := by simp [hsz2]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by omega) _ _ hsz1' hsz2'
    refine ⟨h1, h2, ?_, ?_, ?_⟩
    · intro a ha
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
      · exact h3 a hlt
      · have hget := (h5 a (le_refl a) (by omega)).1
        have hset : (minArr.setIfInBounds a lMin).getD a a = lMin := by
          unfold Array.getD; simp [hsz1, show a < m by omega]
        rw [hget, hset]
        exact hs1
    · intro b hb
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
      · exact h4 b hlt
      · have hget := (h5 b (le_refl b) (by omega)).2
        have hset : (maxArr.setIfInBounds b rMax).getD b b = rMax := by
          unfold Array.getD; simp [hsz2, show b < m by omega]
        rw [hget, hset]
        refine ⟨hs2.1, fun r hbr hrm hcov => hs2.2.1 r hbr (by omega) hcov, ?_⟩
        rcases hs2.2.2 with hEq | ⟨h1', h2', h3'⟩
        · exact Or.inl hEq
        · exact Or.inr ⟨h1', by omega, h3'⟩
    · intro i hki him
      have hne : k ≠ i := by omega
      have hprev := h5 i (by omega) him
      have hset1 : (minArr.setIfInBounds k lMin).getD i i = minArr.getD i i := by
        unfold Array.getD; simp [hsz1, him, hne]
      have hset2 : (maxArr.setIfInBounds k rMax).getD i i = maxArr.getD i i := by
        unfold Array.getD; simp [hsz2, him, hne]
      exact ⟨hprev.1.trans hset1, hprev.2.trans hset2⟩

/-- **Lemma 6 (`lem:interval-exposed-subset`) running time**: `computeIntervalExposedM` runs in
`O(n^3)` time. -/
theorem computeIntervalExposedM_time_le (ci : CompressedInstance) (isCovered : Array Bool)
    (hm : ci.pts.size ≤ 2 * ci.intervals.length) :
    let n := ci.intervals.length
    (computeIntervalExposedM ci isCovered).time ≤ 4 * n ^ 3 + 20 * n ^ 2 + 16 * n + 3 := by
  unfold computeIntervalExposedM
  simp only [TimeM.time_bind, TimeM.time_tick]
  set m := ci.pts.size
  set n := ci.intervals.length
  have h1 := buildCovExtremesAuxM_time isCovered m m (Array.replicate m 0) (Array.replicate m 0)
    (le_refl m)
  have hInner : ∀ (minArr maxArr : Array ℕ) (a k : ℕ) (acc : List (List (ℕ × ℕ))),
      (intervalExposedInnerM ci.intervals minArr maxArr a k acc).time ≤ k * (n + 2) + 1 := by
    intro minArr maxArr a k
    induction k with
    | zero => intro acc; simp [intervalExposedInnerM]
    | succ k ih =>
      intro acc
      unfold intervalExposedInnerM
      split_ifs
      · simp only [TimeM.time_bind, TimeM.time_tick]
        have hw := hasIntervalExposedWitnessM_time_le ci.intervals a (k + 1)
          (minArr.getD a a) (maxArr.getD (k + 1) (k + 1))
        have hih := ih (if (hasIntervalExposedWitnessM ci.intervals a (k + 1)
          (minArr.getD a a) (maxArr.getD (k + 1) (k + 1))).ret then [(a, k + 1)] :: acc else acc)
        have hmul : (k + 1) * (n + 2) = k * (n + 2) + (n + 2) := Nat.succ_mul _ _
        omega
      · simp
  have hOuter : ∀ (minArr maxArr : Array ℕ) (k : ℕ) (acc : List (List (ℕ × ℕ))),
      (intervalExposedOuterM ci.intervals minArr maxArr m k acc).time ≤
        k * (m * (n + 2) + 1) + 1 := by
    intro minArr maxArr k
    induction k with
    | zero => intro acc; simp [intervalExposedOuterM]
    | succ k ih =>
      intro acc
      unfold intervalExposedOuterM
      simp only [TimeM.time_bind]
      have hhi := hInner minArr maxArr k (m - 1) acc
      have hle_m : (m - 1) * (n + 2) ≤ m * (n + 2) := Nat.mul_le_mul_right _ (Nat.sub_le m 1)
      have hih := ih (intervalExposedInnerM ci.intervals minArr maxArr k (m - 1) acc).ret
      have hmul : (k + 1) * (m * (n + 2) + 1) = k * (m * (n + 2) + 1) + (m * (n + 2) + 1) :=
        Nat.succ_mul _ _
      omega
  have h2 := hOuter (buildCovExtremesAuxM isCovered m m (Array.replicate m 0)
      (Array.replicate m 0)).ret.1
    (buildCovExtremesAuxM isCovered m m (Array.replicate m 0)
      (Array.replicate m 0)).ret.2 m []
  have hm2 : m * (2 * m + 3) ≤ 8 * n ^ 2 + 6 * n := by nlinarith
  have hm3 : m * (m * (n + 2) + 1) ≤ 4 * n ^ 3 + 8 * n ^ 2 + 2 * n := by nlinarith
  omega

/-- **Lemma 6 (`lem:interval-exposed-subset`) correctness**: `computeIntervalExposedM` returns
exact compressed representations of `ℰ'_ℐ`, with length `≤ 2n^2` and every entry of length `1`. -/
theorem computeIntervalExposedM_spec {ℐ : Finset RealInterval} {ci : CompressedInstance}
    {coveredList : List (ℕ × ℕ)} {isCovered : Array Bool} {containedCount : Array ℕ}
    (hpre : ValidPreproc ℐ ci coveredList isCovered containedCount) :
    let out := (computeIntervalExposedM ci isCovered).ret
    out.Nodup ∧
    out.length ≤ 2 * ℐ.card ^ 2 ∧
    (∀ runs ∈ out, IsValidCompressedRuns ci.pts.size runs ∧ runs.length = 1) ∧
    (∀ E : Set ℝ, E ∈ intervalExposedPartsFinset ℐ ↔
      ∃ runs ∈ out, setOfRuns ci.pts runs = E) := by
  classical
  set m := ci.pts.size
  unfold computeIntervalExposedM
  simp only [TimeM.ret_bind]
  obtain ⟨hsz1, hsz2, hmin_spec, hmax_spec, _⟩ := buildCovExtremesAuxM_spec isCovered m m
    (le_refl m) (Array.replicate m 0) (Array.replicate m 0) (by simp) (by simp)
  set extremes :=
    (buildCovExtremesAuxM isCovered m m (Array.replicate m 0) (Array.replicate m 0)).ret
  set minArr := extremes.1
  set maxArr := extremes.2
  -- Characterize membership in `intervalExposedOuterM`
  have hInner_mem : ∀ (a k : ℕ) (hk : k < m) (acc : List (List (ℕ × ℕ))),
      (∀ x ∈ acc, x.length = 1 ∧ ∃ p, x = [p] ∧ (a < p.1 ∨ (p.1 = a ∧ k < p.2))) →
      acc.Nodup →
      let out := (intervalExposedInnerM ci.intervals minArr maxArr a k acc).ret
      out.Nodup ∧
      (∀ x ∈ out, x.length = 1 ∧ ∃ p, x = [p] ∧ (a < p.1 ∨ (p.1 = a ∧ p.2 ≤ k) ∨
        (p.1 = a ∧ k < p.2))) ∧
      (∀ x, x ∈ out ↔ x ∈ acc ∨
        ∃ b : ℕ, a < b ∧ b ≤ k ∧ x = [(a, b)] ∧
          (hasIntervalExposedWitnessM ci.intervals a b (minArr.getD a a)
            (maxArr.getD b b)).ret = true) := by
    intro a k
    induction k with
    | zero =>
      intro hk acc hacc hnd
      simp only [intervalExposedInnerM, TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨hnd, fun x hx => ?_, fun x => ?_⟩
      · obtain ⟨hl, p, rfl, hp⟩ := hacc x hx
        exact ⟨hl, p, rfl, hp.elim Or.inl (fun h => Or.inr (Or.inr h))⟩
      · constructor
        · exact Or.inl
        · rintro (h | ⟨b, h1, h2, _⟩)
          · exact h
          · omega
    | succ k ih =>
      intro hk acc hacc hnd
      unfold intervalExposedInnerM
      by_cases hlt : a < k + 1
      · simp only [hlt, ↓reduceIte, TimeM.ret_bind]
        set ok := (hasIntervalExposedWitnessM ci.intervals a (k + 1) (minArr.getD a a)
          (maxArr.getD (k + 1) (k + 1))).ret
        set acc' := if ok then [(a, k + 1)] :: acc else acc
        have hnot_in : [(a, k + 1)] ∉ acc := by
          intro hm
          obtain ⟨_, p, hpeq, hp⟩ := hacc _ hm
          have heq : p = (a, k + 1) := by simpa using hpeq.symm
          rw [heq] at hp; omega
        have hacc'_nd : acc'.Nodup := by
          dsimp only [acc']; split_ifs
          · exact List.nodup_cons.mpr ⟨hnot_in, hnd⟩
          · exact hnd
        have hacc'_inv : ∀ x ∈ acc', x.length = 1 ∧
            ∃ p, x = [p] ∧ (a < p.1 ∨ (p.1 = a ∧ k < p.2)) := by
          intro x hx
          dsimp only [acc'] at hx
          split_ifs at hx
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨rfl, (a, k + 1), rfl, Or.inr ⟨rfl, by omega⟩⟩
            · obtain ⟨hl, p, rfl, hp⟩ := hacc x hx'
              exact ⟨hl, p, rfl, hp.elim Or.inl (fun h => Or.inr ⟨h.1, by omega⟩)⟩
          · obtain ⟨hl, p, rfl, hp⟩ := hacc x hx
            exact ⟨hl, p, rfl, hp.elim Or.inl (fun h => Or.inr ⟨h.1, by omega⟩)⟩
        obtain ⟨hnd', hinv', hmem'⟩ := ih (by omega) acc' hacc'_inv hacc'_nd
        refine ⟨hnd', fun x hx => ?_, fun x => ?_⟩
        · obtain ⟨hl, p, rfl, hp⟩ := hinv' x hx
          exact ⟨hl, p, rfl, by omega⟩
        · rw [hmem' x]
          have hacc'_m : x ∈ acc' ↔ x ∈ acc ∨ (x = [(a, k + 1)] ∧ ok = true) := by
            dsimp only [acc']; by_cases hok : ok = true
            · simp [hok, or_comm]
            · have hf : ok = false := Bool.eq_false_iff.mpr hok; simp [hf]
          rw [hacc'_m]
          constructor
          · rintro ((h1 | ⟨rfl, hok⟩) | ⟨b, h1, h2, rfl, hok⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨k + 1, hlt, le_refl _, rfl, hok⟩
            · exact Or.inr ⟨b, h1, by omega, rfl, hok⟩
          · rintro (h1 | ⟨b, h1, h2, rfl, hok⟩)
            · exact Or.inl (Or.inl h1)
            · rcases eq_or_lt_of_le h2 with rfl | hlt'
              · exact Or.inl (Or.inr ⟨rfl, hok⟩)
              · exact Or.inr ⟨b, h1, by omega, rfl, hok⟩
      · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
        refine ⟨hnd, fun x hx => ?_, fun x => ?_⟩
        · obtain ⟨hl, p, rfl, hp⟩ := hacc x hx
          exact ⟨hl, p, rfl, hp.elim Or.inl (fun h => Or.inr (Or.inr h))⟩
        · constructor
          · exact Or.inl
          · rintro (h | ⟨b, h1, h2, _⟩)
            · exact h
            · omega
  have hOuter_mem : ∀ (k : ℕ) (hk : k ≤ m) (acc : List (List (ℕ × ℕ))),
      (∀ x ∈ acc, x.length = 1 ∧ ∃ p, x = [p] ∧ k ≤ p.1) →
      acc.Nodup →
      let out := (intervalExposedOuterM ci.intervals minArr maxArr m k acc).ret
      out.Nodup ∧
      (∀ x, x ∈ out ↔ x ∈ acc ∨
        ∃ a b : ℕ, a < k ∧ a < b ∧ b < m ∧ x = [(a, b)] ∧
          (hasIntervalExposedWitnessM ci.intervals a b (minArr.getD a a)
            (maxArr.getD b b)).ret = true) := by
    intro k
    induction k with
    | zero =>
      intro hk acc _ hnd
      simp only [intervalExposedOuterM, TimeM.ret_bind, TimeM.ret_pure]
      exact ⟨hnd, fun x => by simp⟩
    | succ k ih =>
      intro hk acc hacc hnd
      unfold intervalExposedOuterM
      simp only [TimeM.ret_bind]
      obtain ⟨hnd1, hinv1, hmem1⟩ := hInner_mem k (m - 1) (by omega) acc
        (fun x hx => by
          obtain ⟨hl, p, rfl, hp⟩ := hacc x hx
          exact ⟨hl, p, rfl, Or.inl (by omega)⟩) hnd
      have hacc1 : ∀ x ∈ (intervalExposedInnerM ci.intervals minArr maxArr k (m - 1) acc).ret,
          x.length = 1 ∧ ∃ p, x = [p] ∧ k ≤ p.1 := fun x hx => by
        obtain ⟨hl, p, rfl, hp⟩ := hinv1 x hx
        exact ⟨hl, p, rfl, by omega⟩
      obtain ⟨hnd2, hmem2⟩ := ih (by omega) _ hacc1 hnd1
      refine ⟨hnd2, fun x => ?_⟩
      rw [hmem2 x, hmem1 x]
      constructor
      · rintro ((h1 | ⟨b, h1, h2, rfl, hok⟩) | ⟨a, b, h1, h2, h3, rfl, hok⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨k, b, Nat.lt_succ_self k, h1, by omega, rfl, hok⟩
        · exact Or.inr ⟨a, b, Nat.lt_succ_of_lt h1, h2, h3, rfl, hok⟩
      · rintro (h1 | ⟨a, b, h1, h2, h3, rfl, hok⟩)
        · exact Or.inl (Or.inl h1)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | rfl
          · exact Or.inr ⟨a, b, hlt, h2, h3, rfl, hok⟩
          · exact Or.inl (Or.inr ⟨b, h2, by omega, rfl, hok⟩)
  obtain ⟨hout_nd, hout_mem⟩ := hOuter_mem m (le_refl m) [] (fun _ h => absurd h List.not_mem_nil)
    List.nodup_nil
  set out := (intervalExposedOuterM ci.intervals minArr maxArr m m []).ret
  have hmem_out : ∀ x, x ∈ out ↔
      ∃ a b : ℕ, a < b ∧ b < m ∧ x = [(a, b)] ∧
        ∃ cI ∈ ci.intervals, cI.l ≤ a ∧ b ≤ cI.r ∧
          (cI.l = a ∨ minArr.getD a a ≤ cI.l) ∧ (cI.r = b ∨ cI.r ≤ maxArr.getD b b) := by
    intro x
    rw [hout_mem x]
    simp only [List.not_mem_nil, false_or, hasIntervalExposedWitnessM_ret]
    constructor
    · rintro ⟨a, b, _, h1, h2, rfl, hc⟩; exact ⟨a, b, h1, h2, rfl, hc⟩
    · rintro ⟨a, b, h1, h2, rfl, hc⟩; exact ⟨a, b, lt_trans h1 h2, h1, h2, rfl, hc⟩
  have hout_val : ∀ runs ∈ out, IsValidCompressedRuns m runs ∧ runs.length = 1 := by
    intro runs hr
    obtain ⟨a, b, hab, hbm, rfl, _⟩ := (hmem_out runs).mp hr
    refine ⟨isValidCompressedRuns_iff.mpr ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _,
      fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨hab, hbm⟩⟩, rfl⟩
  -- Equivalence with `intervalExposedPartsFinset ℐ`
  have hout_ex : ∀ E : Set ℝ, E ∈ intervalExposedPartsFinset ℐ ↔
      ∃ runs ∈ out, setOfRuns ci.pts runs = E := by
    intro E
    rw [mem_intervalExposedPartsFinset]
    constructor
    · rintro ⟨hE_exp, J, rfl⟩
      obtain ⟨_, I, hI, P, hP, hI_not, hIP⟩ := mem_exposedParts_iff.mp hE_exp
      obtain ⟨cI, hcI, hcIr, hIs, hIe⟩ := (hpre.intervals_mem_iff I).mp hI
      -- Show `J.startPt` and `J.endPt` are in `ci.pts`
      have hJ_ep : J.startPt ∈ ci.pts.toList ∧ J.endPt ∈ ci.pts.toList := by
        have hJM : J.toSet = (gridOf ℐ).setOfMask (exposedDiffMask ℐ I P) := by
          rw [← hIP, setOfMask_exposedDiffMask hI hP]
        obtain ⟨hs, he⟩ := endpoints_mem_pts_of_toSet_eq_setOfMask hJM
        exact ⟨(hpre.pts_eq_endpoints _).mpr (mem_gridOf_pts.mp hs),
          (hpre.pts_eq_endpoints _).mpr (mem_gridOf_pts.mp he)⟩
      obtain ⟨a, ha, has⟩ := List.getElem_of_mem hJ_ep.1
      obtain ⟨b, hb, hbe⟩ := List.getElem_of_mem hJ_ep.2
      have ha_m : a < m := ha
      have hb_m : b < m := hb
      have hab : a < b := by
        by_contra hge; push Not at hge
        have h1 : hpre.toGrid.pts[b]'hb_m ≤ hpre.toGrid.pts[a]'ha_m :=
          hpre.toGrid.getElem_le_getElem hb_m ha_m hge
        change ci.pts.toList[b]'hb_m ≤ ci.pts.toList[a]'ha_m at h1
        rw [has, hbe] at h1
        linarith [J.lt]
      have hJ_sub_I : J.toSet ⊆ I.toSet := hIP ▸ Set.sdiff_subset
      obtain ⟨h1, h2⟩ := (RealInterval.toSet_subset_iff J I).mp hJ_sub_I
      have hI_l_le : cI.l ≤ a := by
        by_contra hlt; push Not at hlt
        have hlt' : hpre.toGrid.pts[a]'ha_m < hpre.toGrid.pts[cI.l]'(lt_trans cI.lt hcIr) :=
          hpre.toGrid.getElem_lt_getElem ha_m (lt_trans cI.lt hcIr) hlt
        change ci.pts.toList[a]'ha_m < ci.pts[cI.l]'(lt_trans cI.lt hcIr) at hlt'
        rw [has, ← hIs] at hlt'
        linarith
      have hb_le_Ir : b ≤ cI.r := by
        by_contra hlt; push Not at hlt
        have hlt' : hpre.toGrid.pts[cI.r]'hcIr < hpre.toGrid.pts[b]'hb_m :=
          hpre.toGrid.getElem_lt_getElem hcIr hb_m hlt
        change ci.pts[cI.r]'hcIr < ci.pts.toList[b]'hb_m at hlt'
        rw [← hIe, hbe] at hlt'
        linarith
      obtain ⟨ds, hds⟩ := exists_intervalDecomposition_coveredArea hP
      have hleft_cond : cI.l = a ∨ minArr.getD a a ≤ cI.l := by
        by_cases heq : cI.l = a
        · exact Or.inl heq
        · right
          have hlt : cI.l < a := by omega
          have hIs_in_P : I.startPt ∈ coveredArea P := by
            by_contra hnot
            have hin : I.startPt ∈ J.toSet := hIP ▸ ⟨RealInterval.startPt_mem I, hnot⟩
            have hlt' : hpre.toGrid.pts[cI.l]'(lt_trans cI.lt hcIr) < hpre.toGrid.pts[a]'ha_m :=
              hpre.toGrid.getElem_lt_getElem (lt_trans cI.lt hcIr) ha_m hlt
            change ci.pts[cI.l]'(lt_trans cI.lt hcIr) < ci.pts.toList[a]'ha_m at hlt'
            rw [← hIs, has] at hlt'
            linarith [hin.1]
          obtain ⟨D, hD_mem, hIs_D⟩ := hds.mem_iff.mp hIs_in_P
          have hD_cov : IsCoveredInterval ℐ D :=
            (component_of_coveredArea_isCoveredInterval hP hds hD_mem).1
          have hD_end : D.endPt = J.startPt := by
            apply le_antisymm
            · by_contra hgt; push Not at hgt
              have hJs_D : J.startPt ∈ D.toSet := ⟨le_trans hIs_D.1 h1, hgt⟩
              have hJs_P : J.startPt ∈ coveredArea P := hds.mem_iff.mpr ⟨D, hD_mem, hJs_D⟩
              have hJs_J : J.startPt ∈ I.toSet \ coveredArea P :=
                hIP.symm ▸ RealInterval.startPt_mem J
              exact hJs_J.2 hJs_P
            · by_contra hlt_e; push Not at hlt_e
              have hDe_in_I : D.endPt ∈ I.toSet := ⟨le_of_lt hIs_D.2,
                lt_trans hlt_e (lt_of_lt_of_le J.lt h2)⟩
              have hDe_not_J : D.endPt ∉ J.toSet := fun h => by linarith [h.1]
              have hDe_in_P : D.endPt ∈ coveredArea P := by
                by_contra hnot
                exact hDe_not_J (hIP ▸ ⟨hDe_in_I, hnot⟩)
              obtain ⟨D', hD'_mem, hDe_D'⟩ := hds.mem_iff.mp hDe_in_P
              obtain ⟨i1, hi1, hD1⟩ := List.getElem_of_mem hD_mem
              obtain ⟨i2, hi2, hD2⟩ := List.getElem_of_mem hD'_mem
              have hpw := List.pairwise_iff_getElem.mp hds.pairwise
              rcases lt_trichotomy i1 i2 with hlt12 | rfl | hgt12
              · have := hpw i1 i2 hi1 hi2 hlt12; rw [hD1, hD2] at this; linarith [hDe_D'.1]
              · rw [hD1] at hD2; rw [hD2] at hDe_D'; linarith [hDe_D'.2]
              · have := hpw i2 i1 hi2 hi1 hgt12; rw [hD1, hD2] at this
                linarith [hDe_D'.2, D.lt]
          have hDs_ep : D.startPt ∈ ci.pts.toList := by
            obtain ⟨K, hK, hKs⟩ := (endpoints_of_isCoveredInterval hD_cov).1
            rw [← hKs]
            exact (hpre.pts_eq_endpoints _).mpr (startPt_mem_endpointsFinset hK)
          obtain ⟨lD, hlD, hlDs⟩ := List.getElem_of_mem hDs_ep
          have hlD_m : lD < m := hlD
          have hlD_le_Il : lD ≤ cI.l := by
            by_contra hgt; push Not at hgt
            have hlt' := hpre.toGrid.getElem_lt_getElem (lt_trans cI.lt hcIr) hlD_m hgt
            change ci.pts[cI.l]'(lt_trans cI.lt hcIr) < ci.pts.toList[lD]'hlD_m at hlt'
            rw [← hIs, hlDs] at hlt'
            linarith [hIs_D.1]
          have hlD_lt_a : lD < a := lt_of_le_of_lt hlD_le_Il hlt
          have hD_eq : D = hpre.toGrid.intervalOfIdx lD a hlD_lt_a ha_m :=
            RealInterval.ext hlDs.symm (hD_end.trans has.symm)
          have hcov_bool : gridTableGet isCovered m lD a false = true :=
            (hpre.isCovered_spec lD a hlD_lt_a ha_m).mpr
              (by convert hD_cov using 1; exact hD_eq.symm)
          exact le_trans ((hmin_spec a ha_m).2.1 lD hlD_lt_a hcov_bool) hlD_le_Il
      have hright_cond : cI.r = b ∨ cI.r ≤ maxArr.getD b b := by
        by_cases heq : cI.r = b
        · exact Or.inl heq
        · right
          have hlt : b < cI.r := by omega
          have hJe_in_P : J.endPt ∈ coveredArea P := by
            by_contra hnot
            have hlt_Je : J.endPt < I.endPt := by
              have hlt' := hpre.toGrid.getElem_lt_getElem hb_m hcIr hlt
              change ci.pts.toList[b]'hb_m < ci.pts[cI.r]'hcIr at hlt'
              rwa [hbe, ← hIe] at hlt'
            have hin : J.endPt ∈ I.toSet := ⟨le_trans h1 (le_of_lt J.lt), hlt_Je⟩
            have hinJ : J.endPt ∈ J.toSet := hIP ▸ ⟨hin, hnot⟩
            exact lt_irrefl _ hinJ.2
          obtain ⟨D, hD_mem, hJe_D⟩ := hds.mem_iff.mp hJe_in_P
          have hD_cov : IsCoveredInterval ℐ D :=
            (component_of_coveredArea_isCoveredInterval hP hds hD_mem).1
          have hD_start : D.startPt = J.endPt := by
            apply le_antisymm hJe_D.1
            by_contra hlt_s; push Not at hlt_s
            let y := (max J.startPt D.startPt + J.endPt) / 2
            have hyJ : y ∈ J.toSet :=
              ⟨by dsimp only [y]; linarith [le_max_left J.startPt D.startPt, J.lt, hlt_s],
               by dsimp only [y]; linarith [max_lt J.lt hlt_s]⟩
            have hyD : y ∈ D.toSet :=
              ⟨by dsimp only [y]; linarith [le_max_right J.startPt D.startPt, J.lt, hlt_s],
               by dsimp only [y]; linarith [max_lt J.lt hlt_s, hJe_D.2]⟩
            have hyP : y ∈ coveredArea P := hds.mem_iff.mpr ⟨D, hD_mem, hyD⟩
            have hyJ' : y ∈ I.toSet \ coveredArea P := hIP.symm ▸ hyJ
            exact hyJ'.2 hyP
          have hD_end_ge : I.endPt ≤ D.endPt := by
            by_contra hlt_e; push Not at hlt_e
            have hDe_in_I : D.endPt ∈ I.toSet :=
              ⟨le_trans h1 (le_of_lt (lt_trans J.lt (hD_start ▸ D.lt))), hlt_e⟩
            have hDe_not_J : D.endPt ∉ J.toSet := fun h => by linarith [h.2, hD_start, D.lt]
            have hDe_in_P : D.endPt ∈ coveredArea P := by
              by_contra hnot; exact hDe_not_J (hIP ▸ ⟨hDe_in_I, hnot⟩)
            obtain ⟨D', hD'_mem, hDe_D'⟩ := hds.mem_iff.mp hDe_in_P
            obtain ⟨i1, hi1, hD1⟩ := List.getElem_of_mem hD_mem
            obtain ⟨i2, hi2, hD2⟩ := List.getElem_of_mem hD'_mem
            have hpw := List.pairwise_iff_getElem.mp hds.pairwise
            rcases lt_trichotomy i1 i2 with hlt12 | rfl | hgt12
            · have := hpw i1 i2 hi1 hi2 hlt12; rw [hD1, hD2] at this; linarith [hDe_D'.1]
            · rw [hD1] at hD2; rw [hD2] at hDe_D'; linarith [hDe_D'.2]
            · have := hpw i2 i1 hi2 hi1 hgt12; rw [hD1, hD2] at this; linarith [hDe_D'.2, D.lt]
          have hDe_ep : D.endPt ∈ ci.pts.toList := by
            obtain ⟨K, hK, hKe⟩ := (endpoints_of_isCoveredInterval hD_cov).2
            rw [← hKe]
            exact (hpre.pts_eq_endpoints _).mpr (endPt_mem_endpointsFinset hK)
          obtain ⟨rD, hrD, hrDe⟩ := List.getElem_of_mem hDe_ep
          have hrD_m : rD < m := hrD
          have hIr_le_rD : cI.r ≤ rD := by
            by_contra hlt'; push Not at hlt'
            have hlt'' := hpre.toGrid.getElem_lt_getElem hrD_m hcIr hlt'
            change ci.pts.toList[rD]'hrD_m < ci.pts[cI.r]'hcIr at hlt''
            rw [hrDe, ← hIe] at hlt''
            linarith
          have hb_lt_rD : b < rD := lt_of_lt_of_le hlt hIr_le_rD
          have hD_eq : D = hpre.toGrid.intervalOfIdx b rD hb_lt_rD hrD_m :=
            RealInterval.ext (hD_start.trans hbe.symm) hrDe.symm
          have hcov_bool : gridTableGet isCovered m b rD false = true :=
            (hpre.isCovered_spec b rD hb_lt_rD hrD_m).mpr
              (by convert hD_cov using 1; exact hD_eq.symm)
          exact le_trans hIr_le_rD ((hmax_spec b hb_m).2.1 rD hb_lt_rD hrD_m hcov_bool)
      refine ⟨[(a, b)], (hmem_out [(a, b)]).mpr
        ⟨a, b, hab, hb_m, rfl, cI, hcI, hI_l_le, hb_le_Ir, hleft_cond, hright_cond⟩, ?_⟩
      ext x
      rw [mem_setOfRuns]
      simp only [List.mem_singleton, exists_eq_left]
      rw [array_getD_eq_getElem ci.pts ha_m, array_getD_eq_getElem ci.pts hb_m]
      change (ci.pts[a]'ha_m ≤ x ∧ x < ci.pts[b]'hb_m) ↔ J.startPt ≤ x ∧ x < J.endPt
      rw [← has, ← hbe]; rfl
    · rintro ⟨runs, hruns, rfl⟩
      obtain ⟨a, b, hab, hbm, rfl, cI, hcI, hI1, hI2, hleft, hright⟩ := (hmem_out runs).mp hruns
      have ham : a < m := lt_trans hab hbm
      have hcIr := hpre.intervals_inBounds cI hcI
      set I := hpre.toGrid.intervalOfIdx cI.l cI.r cI.lt hcIr
      set J := hpre.toGrid.intervalOfIdx a b hab hbm
      have hset_eq : setOfRuns ci.pts [(a, b)] = J.toSet := by
        ext x
        rw [mem_setOfRuns]
        simp only [List.mem_singleton, exists_eq_left]
        rw [array_getD_eq_getElem ci.pts ham, array_getD_eq_getElem ci.pts hbm]
        rfl
      rw [hset_eq]
      refine ⟨?_, J, rfl⟩
      have hI_ℐ : I ∈ ℐ := (hpre.intervals_mem_iff I).mpr ⟨cI, hcI, hcIr, rfl, rfl⟩
      have hPL : ∃ PL : Finset RealInterval, PL ⊆ ℐ ∧ I ∉ PL ∧
          (∀ x ∈ I.toSet, x ∈ coveredArea PL ↔ x < J.startPt) := by
        rcases hleft with heq | hle
        · refine ⟨∅, Finset.empty_subset _, Finset.notMem_empty _, fun x hx => ?_⟩
          rw [coveredArea_empty]; simp only [Set.mem_empty_iff_false, false_iff, not_lt]
          have h1 : I.startPt = J.startPt := by
            change ci.pts[cI.l]'_ = ci.pts[a]'_; simp only [heq]; rfl
          rw [← h1]; exact hx.1
        · by_cases heq : cI.l = a
          · refine ⟨∅, Finset.empty_subset _, Finset.notMem_empty _, fun x hx => ?_⟩
            rw [coveredArea_empty]; simp only [Set.mem_empty_iff_false, false_iff, not_lt]
            have h1 : I.startPt = J.startPt := by
              change ci.pts[cI.l]'_ = ci.pts[a]'_; simp only [heq]; rfl
            rw [← h1]; exact hx.1
          · set l0 := minArr.getD a a
            have hl0_lt : l0 < a := lt_of_le_of_lt hle (by omega)
            have hcov0 : gridTableGet isCovered m l0 a false = true := by
              rcases (hmin_spec a ham).2.2 with heq0 | ⟨_, hc⟩
              · omega
              · exact hc
            have hD0_cov := (hpre.isCovered_spec l0 a hl0_lt ham).mp hcov0
            obtain ⟨PL, hPL_sub, hPL_cov⟩ := isCoveredInterval_iff.mp hD0_cov
            have hI_not_PL : I ∉ PL := by
              intro hmem_I
              have hJb_in : J.startPt ∈ I.toSet :=
                ⟨hpre.toGrid.getElem_le_getElem (lt_trans cI.lt hcIr) ham hI1,
                  hpre.toGrid.getElem_lt_getElem ham hcIr (lt_of_lt_of_le hab hI2)⟩
              have hJb_cov : J.startPt ∈ (hpre.toGrid.intervalOfIdx l0 a hl0_lt ham).toSet :=
                hPL_cov ▸ mem_coveredArea.mpr ⟨I, hmem_I, hJb_in⟩
              exact lt_irrefl _ hJb_cov.2
            refine ⟨PL, hPL_sub, hI_not_PL, fun x hx => ?_⟩
            rw [hPL_cov]
            change (hpre.toGrid.pts[l0]'(lt_trans hl0_lt ham) ≤ x ∧ x < hpre.toGrid.pts[a]'ham) ↔
              x < hpre.toGrid.pts[a]'ham
            exact ⟨fun h => h.2, fun h =>
              ⟨le_trans (hpre.toGrid.getElem_le_getElem (lt_trans hl0_lt ham)
                (lt_trans cI.lt hcIr) hle) hx.1, h⟩⟩
      have hPR : ∃ PR : Finset RealInterval, PR ⊆ ℐ ∧ I ∉ PR ∧
          (∀ x ∈ I.toSet, x ∈ coveredArea PR ↔ J.endPt ≤ x) := by
        rcases hright with heq | hle
        · refine ⟨∅, Finset.empty_subset _, Finset.notMem_empty _, fun x hx => ?_⟩
          rw [coveredArea_empty]; simp only [Set.mem_empty_iff_false, false_iff, not_le]
          have h1 : I.endPt = J.endPt := by
            change ci.pts[cI.r]'_ = ci.pts[b]'_; simp only [heq]
          rw [← h1]; exact hx.2
        · by_cases heq : cI.r = b
          · refine ⟨∅, Finset.empty_subset _, Finset.notMem_empty _, fun x hx => ?_⟩
            rw [coveredArea_empty]; simp only [Set.mem_empty_iff_false, false_iff, not_le]
            have h1 : I.endPt = J.endPt := by
              change ci.pts[cI.r]'_ = ci.pts[b]'_; simp only [heq]
            rw [← h1]; exact hx.2
          · set r0 := maxArr.getD b b
            have hr0_gt : b < r0 := lt_of_lt_of_le (by omega) hle
            have hr0_spec : r0 < m ∧ gridTableGet isCovered m b r0 false = true := by
              rcases (hmax_spec b hbm).2.2 with heq0 | ⟨_, hltm, hc⟩
              · omega
              · exact ⟨hltm, hc⟩
            have hD0_cov := (hpre.isCovered_spec b r0 hr0_gt hr0_spec.1).mp hr0_spec.2
            obtain ⟨PR, hPR_sub, hPR_cov⟩ := isCoveredInterval_iff.mp hD0_cov
            have hI_not_PR : I ∉ PR := by
              intro hmem_I
              have hJa_in : J.startPt ∈ I.toSet :=
                ⟨hpre.toGrid.getElem_le_getElem (lt_trans cI.lt hcIr) ham hI1,
                  hpre.toGrid.getElem_lt_getElem ham hcIr (lt_of_lt_of_le hab hI2)⟩
              have hJa_cov : J.startPt ∈ (hpre.toGrid.intervalOfIdx b r0 hr0_gt hr0_spec.1).toSet :=
                hPR_cov ▸ mem_coveredArea.mpr ⟨I, hmem_I, hJa_in⟩
              exact not_lt.mpr hJa_cov.1 J.lt
            refine ⟨PR, hPR_sub, hI_not_PR, fun x hx => ?_⟩
            rw [hPR_cov]
            change (hpre.toGrid.pts[b]'hbm ≤ x ∧ x < hpre.toGrid.pts[r0]'hr0_spec.1) ↔
              hpre.toGrid.pts[b]'hbm ≤ x
            exact ⟨fun h => h.1, fun h =>
              ⟨h, lt_of_lt_of_le hx.2 (hpre.toGrid.getElem_le_getElem hcIr hr0_spec.1 hle)⟩⟩
      obtain ⟨PL, hPL_sub, hI_not_L, hPL_cov⟩ := hPL
      obtain ⟨PR, hPR_sub, hI_not_R, hPR_cov⟩ := hPR
      refine mem_exposedParts_iff.mpr ⟨⟨J.startPt, J.startPt_mem⟩, I, hI_ℐ, PL ∪ PR,
        Finset.union_subset hPL_sub hPR_sub, by simp [hI_not_L, hI_not_R], ?_⟩
      rw [coveredArea_union]
      ext x
      simp only [Set.mem_sdiff, Set.mem_union]
      constructor
      · rintro ⟨hxI, hnot⟩
        push Not at hnot
        have h1 : ¬ x < J.startPt := fun h => hnot.1 ((hPL_cov x hxI).mpr h)
        have h2 : ¬ J.endPt ≤ x := fun h => hnot.2 ((hPR_cov x hxI).mpr h)
        exact ⟨not_lt.mp h1, not_le.mp h2⟩
      · intro hxJ
        have hxI : x ∈ I.toSet :=
          ⟨le_trans (hpre.toGrid.getElem_le_getElem (lt_trans cI.lt hcIr) ham hI1) hxJ.1,
           lt_of_lt_of_le hxJ.2 (hpre.toGrid.getElem_le_getElem hbm hcIr hI2)⟩
        refine ⟨hxI, fun hu => ?_⟩
        rcases hu with hL | hR
        · exact not_lt.mpr hxJ.1 ((hPL_cov x hxI).mp hL)
        · exact not_le.mpr hxJ.2 ((hPR_cov x hxI).mp hR)
  have hout_len : out.length ≤ 2 * ℐ.card ^ 2 := by
    rw [← List.toFinset_card_of_nodup hout_nd]
    have hle : out.toFinset.card ≤ (intervalExposedPartsFinset ℐ).card := by
      refine Finset.card_le_card_of_injOn (fun runs => setOfRuns ci.pts runs) ?_ ?_
      · intro runs hr
        exact (hout_ex _).mpr ⟨runs, List.mem_toFinset.mp hr, rfl⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        obtain ⟨a₁, b₁, hab₁, hb₁, rfl, _⟩ := (hmem_out r₁).mp (List.mem_toFinset.mp hr₁)
        obtain ⟨a₂, b₂, hab₂, hb₂, rfl, _⟩ := (hmem_out r₂).mp (List.mem_toFinset.mp hr₂)
        have hset1 : setOfRuns ci.pts [(a₁, b₁)] =
            (hpre.toGrid.intervalOfIdx a₁ b₁ hab₁ hb₁).toSet := by
          ext x; rw [mem_setOfRuns]; simp only [List.mem_singleton, exists_eq_left]
          rw [array_getD_eq_getElem ci.pts (lt_trans hab₁ hb₁),
            array_getD_eq_getElem ci.pts hb₁]
          rfl
        have hset2 : setOfRuns ci.pts [(a₂, b₂)] =
            (hpre.toGrid.intervalOfIdx a₂ b₂ hab₂ hb₂).toSet := by
          ext x; rw [mem_setOfRuns]; simp only [List.mem_singleton, exists_eq_left]
          rw [array_getD_eq_getElem ci.pts (lt_trans hab₂ hb₂),
            array_getD_eq_getElem ci.pts hb₂]
          rfl
        dsimp only at heq
        rw [hset1, hset2] at heq
        have hIeq := RealInterval.toSet_injective heq
        exact congrArg (fun p => [p]) (Prod.ext
          (hpre.toGrid.getElem_inj (lt_trans hab₁ hb₁) (lt_trans hab₂ hb₂)
            (congrArg RealInterval.startPt hIeq))
          (hpre.toGrid.getElem_inj hb₁ hb₂ (congrArg RealInterval.endPt hIeq)))
    exact le_trans hle (card_intervalExposedPartsFinset_le ℐ)
  exact ⟨hout_nd, hout_len, hout_val, hout_ex⟩

/-! ### Theorem 2 (`thm:interval-exposed`) and Corollary 1 (`cor:subadditive`) -/

/-- **Theorem 2 (`thm:interval-exposed`) & Corollary 1 (`cor:subadditive`)**:
`O(n^5)` solver restricting Algorithm 1 to single-interval exposed parts `ℰ'_ℐ`. -/
@[expose] noncomputable def solveIntervalExposedM (L : List RealInterval) (f : ℝ → ℝ) :
    TimeM ℕ (Option ℝ) := do
  let ci ← compressIntervalsM L
  let pre ← preprocCoveredIntervalsM ci
  let exposedList ← computeIntervalExposedM ci pre.2.1
  let tbl ← algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 exposedList f
  sumTableComponentsM ci.pts.size tbl pre.2.2.2

/-- **Theorem 2 (`thm:interval-exposed`)**: Any instance admitting an optimal ordering where all
exposed parts are intervals is solved exactly by `solveIntervalExposedM` in `O(n^5)` time. -/
theorem solveIntervalExposedM_correct_and_time {ℐ : Finset RealInterval} {L : List RealInterval}
    (hL_nd : L.Nodup) (hL_mem : ∀ I, I ∈ L ↔ I ∈ ℐ) (f : ℝ → ℝ)
    (hopt : ∃ σ : Ordering ℐ, IsOptimalOrdering f σ ∧ IsIntervalExposed σ) :
    (solveIntervalExposedM L f).ret = some (optCost f ℐ) ∧
    (solveIntervalExposedM L f).time ≤ 100 * (ℐ.card + 1) ^ 5 := by
  classical
  have hcard : L.length = ℐ.card := by
    have hto : L.toFinset = ℐ := by ext I; simp [hL_mem]
    rw [← hto, List.toFinset_card_of_nodup hL_nd]
  obtain ⟨hpts_sorted, hpts_sz, hpts_eq, hbd, hnd, hci_len, hmem⟩ :=
    compressIntervalsM_spec hL_nd hL_mem
  set ci := (compressIntervalsM L).ret
  obtain ⟨hpre, hcov_len, htop_bd, htop_len, htop_decomp⟩ :=
    preprocCoveredIntervalsM_spec hpts_sorted hpts_eq hbd hnd hmem
  set pre := (preprocCoveredIntervalsM ci).ret
  obtain ⟨_, hexp_len, hexp_val, hexp_ex⟩ := computeIntervalExposedM_spec hpre
  set expList := (computeIntervalExposedM ci pre.2.1).ret
  constructor
  · unfold solveIntervalExposedM
    simp only [TimeM.ret_bind]
    obtain ⟨σ, hσ_opt, hσ_int⟩ := hopt
    refine algComputeOptM_correct_of_subset hpre expList
      (fun r hr => (hexp_val r hr).1)
      (fun r hr => (mem_intervalExposedPartsFinset.mp ((hexp_ex _).mpr ⟨r, hr, rfl⟩)).1)
      f ⟨σ, hσ_opt, fun k hne => ?_⟩ pre.2.2.2 htop_bd htop_decomp
    rcases (isIntervalExposed_iff.mp hσ_int) k with hemp | ⟨J, hJ⟩
    · exact absurd hemp (Set.nonempty_iff_ne_empty.mp hne)
    · exact (hexp_ex _).mp (mem_intervalExposedPartsFinset.mpr
        ⟨mem_exposedParts.mpr ⟨hne, σ, k, rfl⟩, J, hJ⟩)
  · unfold solveIntervalExposedM
    simp only [TimeM.time_bind]
    set n := ℐ.card
    change (compressIntervalsM L).time + ((preprocCoveredIntervalsM ci).time +
        ((computeIntervalExposedM ci pre.2.1).time +
        ((algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).time +
        (sumTableComponentsM ci.pts.size
          (algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).ret
          pre.2.2.2).time))) ≤
      100 * (n + 1) ^ 5
    have ht1 := compressIntervalsM_time_le L
    rw [hcard] at ht1
    have hlog2n : Nat.clog 2 (2 * n) ≤ n + 1 := by
      refine (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr ?_
      induction n with
      | zero => simp
      | succ k ih =>
        have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega
    have ht1' : (compressIntervalsM L).time ≤ 5 * n * (n + 1) + 6 * n + 3 := by
      have := Nat.mul_le_mul_left (5 * n) hlog2n; omega
    have ht2 := preprocCoveredIntervalsM_time_le ci (hci_len.symm ▸ hpts_sz)
    rw [hci_len] at ht2
    have ht3 := computeIntervalExposedM_time_le ci pre.2.1 (hci_len.symm ▸ hpts_sz)
    rw [hci_len] at ht3
    have ht4 := algComputeOptM_time_le ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f
      (fun r hr => by
        have hl1 := (hexp_val r hr).2
        have hne : expList ≠ [] := List.ne_nil_of_mem hr
        have hpos : 0 < n := by
          by_contra h0; push Not at h0
          have h0' : n = 0 := by omega
          rw [h0'] at hexp_len
          have hnil : expList.length = 0 := by omega
          exact hne (List.eq_nil_of_length_eq_zero hnil)
        rw [hci_len]; omega)
    rw [hci_len] at ht4
    have ht4_le : pre.1.length * (expList.length * (5 * n + 10) + 2) + 1 ≤
        n ^ 2 * (2 * n ^ 2 * (5 * n + 10) + 2) + 1 := by
      refine Nat.add_le_add_right (Nat.mul_le_mul hcov_len ?_) 1
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hexp_len) 2
    have ht5 := sumTableComponentsM_time_le ci.pts.size
      (algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).ret pre.2.2.2
    have hexp1 : n ^ 2 * (2 * n ^ 2 * (5 * n + 10) + 2) =
        10 * n ^ 5 + 20 * n ^ 4 + 2 * n ^ 2 := by ring
    have hexp2 : (n + 1) ^ 5 =
        n ^ 5 + 5 * n ^ 4 + 10 * n ^ 3 + 10 * n ^ 2 + 5 * n + 1 := by ring
    have hexp3 : 5 * n * (n + 1) = 5 * n ^ 2 + 5 * n := by ring
    omega

/-- **Corollary 1 (`cor:subadditive`)**: For every cost function `f` such that `f - f(0)` is
subadditive, `f`-Interval Ordering is solved exactly in `O(n^5)` time. -/
theorem solveSubadditiveM_correct_and_time {ℐ : Finset RealInterval} {L : List RealInterval}
    (hL_nd : L.Nodup) (hL_mem : ∀ I, I ∈ L ↔ I ∈ ℐ) {f : ℝ → ℝ} (hf : ShiftedSubadditive f) :
    (solveIntervalExposedM L f).ret = some (optCost f ℐ) ∧
    (solveIntervalExposedM L f).time ≤ 100 * (ℐ.card + 1) ^ 5 :=
  solveIntervalExposedM_correct_and_time hL_nd hL_mem f
    (exists_optimal_interval_exposed_of_shiftedSubadditive hf ℐ)

end Papers.arxiv_2604_24237
