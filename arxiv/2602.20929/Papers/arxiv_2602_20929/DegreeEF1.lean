module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotaka Yoneda, Masataka Yoneda, "Fair
   Division with Soft Conflicts", arXiv:2602.20929, https://arxiv.org/abs/2602.20929. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2602_20929.BiswasBarman
public import Papers.arxiv_2602_20929.ClosestPoints
public import Papers.arxiv_2602_20929.Defs
import CslibFrontier.Algorithms.Sorting.Counting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `DegreeEF1`, Bounded-Degree Guarantee, Remainder Round, and Degree Counting Sort

This module formalizes Algorithm 3 (`DegreeEF1`, `alg:bounded_degree`, `main.tex:399-425`),
Lemma (`lem:bounded-degree`, `main.tex:384-387`), the final padded Biswas–Barman remainder round
(`main.tex:461`), and linear-time counting sort by descending degree (`main.tex:485`, reusing
`Cslib.Algorithms.CountingSort`) of Hirotaka Yoneda and Masataka Yoneda,
*Fair Division with Soft Conflicts* (`arXiv:2602.20929`).

## Main definitions

* `Papers.arxiv_2602_20929.degreeEF1RoundsTimed`, `degreeEF1Timed`: timed implementation of
  Algorithm 3 (`DegreeEF1`) backed by `AllocState` and `ClosestPointsDS`.
* `Papers.arxiv_2602_20929.finishRemainderTimed`: handles the `m % n` remaining unallocated
  goods in one padded online Biswas–Barman round (`main.tex:461`).
* `Papers.arxiv_2602_20929.countingSortByDegTimed`: linear-time counting sort of vertices by
  descending degree via `Cslib.Algorithms.CountingSort` (`main.tex:485`).

## Main results

* `Papers.arxiv_2602_20929.degreeEF1Timed_spec`: correctness, EF1, balance, telescoping
  violation bound, and linear `O(|S| + ∑_{g ∈ S} d(g))` time bound for `DegreeEF1`.
* `Papers.arxiv_2602_20929.finishRemainderTimed_spec`: completeness, balance, EF1, degree-sum
  violation bound, and `O(n^4)` time bound for the final remainder round.
* `Papers.arxiv_2602_20929.bounded_degree_ef1_exists` (`lem:bounded-degree`, `main.tex:384-387`):
  for any constant `n ≥ 3` and maximum degree `Δ`, there exists a complete balanced EF1 allocation
  with at most `|E| / n + O(Δ · m^(1 - 1/(n-1)))` violations.
* `Papers.arxiv_2602_20929.countingSortByDegTimed_spec`: `Antitone (deg G ∘ ord)` in
  `4 * m + 2 * |E|` ticks.
-/

public section

namespace Papers.arxiv_2602_20929

open Cslib.GameTheory.FairDivision.Indivisible
open Cslib.Algorithms.Lean
open Cslib.Algorithms

/-! ### Algorithm 3 (`DegreeEF1`, `alg:bounded_degree`, `main.tex:399-425`) -/

/-- Execute `r` rounds of `DegreeEF1` (`alg:bounded_degree`, `main.tex:406-411`) from pointer
allocation state `s` and closest-points grid structure `ds`. -/
noncomputable def degreeEF1RoundsTimed {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hn : 3 ≤ n) (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m)) :
    (r : ℕ) → AllocState n m R → ClosestPointsDS n m →
    TimeM ℕ (AllocState n m R × ClosestPointsDS n m)
  | 0, s, ds => ⟨(s, ds), 0⟩
  | r + 1, s, ds =>
    let ext := ds.extractGroupTimed
    let M_r := ext.ret.1
    let ds1 := ext.ret.2
    if h : M_r.card = n ∧ Disjoint M_r s.toAllocation.allocatedGoods then
      let bb := biswasBarmanRoundTimed W s M_r h.1 h.2
      let s' := bb.ret.state
      let updTime := n * ∑ b : Fin n, deg G (bb.ret.assigned b)
      let ds2 := ClosestPointsDS.build (n := n) ds1.gridExp ds1.delta ds1.rem
        (profileVec G s'.bundles (by omega))
      let reb := ds2.maybeRebuildTimed r
      let tail := degreeEF1RoundsTimed hn W G r s' reb.ret
      ⟨tail.ret, ext.time + bb.time + updTime + reb.time + tail.time⟩
    else
      ⟨(s, ds1), ext.time⟩

/-- Inductive specification of `degreeEF1RoundsTimed`: preserves `AllocState.Inv` and `EF1`,
allocates all of `ds.rem`, grows every physical bundle by `r`, and satisfies both the per-round
telescoping violation bound and the Section 5.5 dynamic-grid time bound. -/
theorem degreeEF1RoundsTimed_spec {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hn : 3 ≤ n) (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m)) :
    ∀ (r c : ℕ) (s : AllocState n m R) (ds : ClosestPointsDS n m),
      s.Inv W →
      W.toMonotoneValuation.IsEF1 s.toAllocation →
      (∀ b : Fin n, (s.bundles b).card = c) →
      Disjoint ds.rem s.toAllocation.allocatedGoods →
      ds.rem.card = r * n →
      ds.Inv (by omega) G s.bundles →
      0 ≤ ds.delta →
      (1 ≤ r → ds.gridExp = gridExpOf (n - 1) r) →
      ((∀ g ∈ ds.rem, (deg G g : ℝ) ≤ ds.delta) ∨ ((c + r : ℕ) : ℝ) ≤ ds.delta) →
      let out := degreeEF1RoundsTimed hn W G r s ds
      let s_f := out.ret.1
      s_f.Inv W ∧
        W.toMonotoneValuation.IsEF1 s_f.toAllocation ∧
        s_f.toAllocation.allocatedGoods = s.toAllocation.allocatedGoods ∪ ds.rem ∧
        (∀ b : Fin n, (s_f.bundles b).card = c + r) ∧
        (violations G s_f.toAllocation : ℝ) ≤
          (violations G s.toAllocation : ℝ) +
            (((edgesIn G (s.toAllocation.allocatedGoods ∪ ds.rem)).ncard : ℝ) -
              ((edgesIn G s.toAllocation.allocatedGoods).ncard : ℝ)) / n +
            4 * (n : ℝ) * ds.delta *
              ∑ k ∈ Finset.Icc 1 r, (k : ℝ) ^ (-(1 : ℝ) / ((n - 1 : ℕ) : ℝ)) ∧
        out.time ≤
          r * (n ^ 4 + 4 * n ^ 2 + n + 1) +
            n * ∑ g ∈ ds.rem, deg G g +
            n * n * ∑ k ∈ Finset.Icc 1 r,
              (if 1 ≤ k - 1 ∧ gridExpOf (n - 1) (k - 1) < gridExpOf (n - 1) k
                then k - 1 else 0) := by
  classical
  intro r
  induction r with
  | zero =>
    intro c s ds hInv hEF1 hCardB _ hRemCard _ _ _ _
    have hRemEmpty : ds.rem = ∅ := Finset.card_eq_zero.mp (by simpa using hRemCard)
    dsimp only [degreeEF1RoundsTimed]
    rw [hRemEmpty]
    refine ⟨hInv, hEF1, by simp, fun b ↦ by simpa using hCardB b, ?_, ?_⟩
    · simp only [Finset.union_empty, sub_self, zero_div, add_zero,
        Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty, mul_zero, le_refl]
    · exact Nat.zero_le _
  | succ r ih =>
    intro c s ds hInv hEF1 hCardB hDisj hRemCard hDsInv hΔ hExp hProfBound
    have hnPos : 0 < n := by omega
    have hnPosR : (0 : ℝ) < n := Nat.cast_pos.mpr hnPos
    have hProfInBox : ∀ g ∈ ds.rem, ∀ j : Fin (n - 1),
        -ds.delta ≤ (ds.profile g j : ℝ) ∧ (ds.profile g j : ℝ) ≤ ds.delta := by
      intro g hg j
      rw [hDsInv.profile_eq hg, ← abs_le]
      rcases hProfBound with hDeg | hCardBound
      · exact (abs_profileVec_le_deg G s.bundles hnPos g j).trans (hDeg g hg)
      · have hcLe : (c : ℝ) ≤ ds.delta := by
          have : (c : ℝ) ≤ ((c + (r + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          linarith
        exact (abs_profileVec_le_card G s.bundles hnPos c (fun b ↦ le_of_eq (hCardB b)) g j).trans
          hcLe
    have hExt := ClosestPointsDS.extractGroupTimed_spec hn G s.bundles hDsInv
      (Nat.succ_pos r) hRemCard (hExp (Nat.succ_pos r)) hΔ hProfInBox
    set extRes := ds.extractGroupTimed
    set M_r := extRes.ret.1
    set ds1 := extRes.ret.2
    obtain ⟨hMSub, hMCard, hDs1Rem, hDs1Exp, hDs1Delta, _, hMSpread, hExtTime⟩ := hExt
    have hMDisj : Disjoint M_r s.toAllocation.allocatedGoods :=
      Finset.disjoint_of_subset_left hMSub hDisj
    have hCond : M_r.card = n ∧ Disjoint M_r s.toAllocation.allocatedGoods := ⟨hMCard, hMDisj⟩
    have hBB := biswasBarmanRoundTimed_spec W G hInv hEF1 M_r hMCard hMDisj
    set bbRes := biswasBarmanRoundTimed W s M_r hMCard hMDisj
    set s' := bbRes.ret.state
    set ass := bbRes.ret.assigned
    obtain ⟨hInv', hEF1', hAlloc', _, hAssInj, hAssImg, hCardStep, hViolBB, hBBTime⟩ := hBB
    have hCardB' : ∀ b : Fin n, (s'.bundles b).card = c + 1 := hCardStep c hCardB
    set ds2 := ClosestPointsDS.build (n := n) ds1.gridExp ds1.delta ds1.rem
      (profileVec G s'.bundles hnPos)
    have hDs2Inv : ds2.Inv hnPos G s'.bundles :=
      ClosestPointsDS.inv_build hnPos G s'.bundles _ _ _ _ fun _ _ ↦ rfl
    have hDs2Mono : 1 ≤ r → gridExpOf (n - 1) r ≤ ds2.gridExp := fun _ ↦ by
      rw [ClosestPointsDS.build_gridExp, hDs1Exp, hExp (Nat.succ_pos r)]
      exact gridExpOf_mono (Nat.le_succ r)
    have hReb := ClosestPointsDS.maybeRebuildTimed_spec hnPos G s'.bundles hDs2Inv hDs2Mono
    set rebRes := ds2.maybeRebuildTimed r
    set ds3 := rebRes.ret
    obtain ⟨hDs3Rem, hDs3Delta, _, hDs3Exp, hDs3Inv, hRebTime⟩ := hReb
    have hDs3RemEq : ds3.rem = ds.rem \ M_r := by
      rw [hDs3Rem, ClosestPointsDS.build_rem, hDs1Rem]
    have hDs3DeltaEq : ds3.delta = ds.delta := by
      rw [hDs3Delta, ClosestPointsDS.build_delta, hDs1Delta]
    have hDs3Disj : Disjoint ds3.rem s'.toAllocation.allocatedGoods := by
      rw [hDs3RemEq, hAlloc']
      refine Finset.disjoint_union_right.mpr ⟨?_, Finset.sdiff_disjoint⟩
      exact Finset.disjoint_of_subset_left Finset.sdiff_subset hDisj
    have hDs3Card : ds3.rem.card = r * n := by
      rw [hDs3RemEq, Finset.card_sdiff_of_subset hMSub, hRemCard, hMCard, Nat.succ_mul]
      omega
    have hDs3Prof : (∀ g ∈ ds3.rem, (deg G g : ℝ) ≤ ds3.delta) ∨
        (((c + 1) + r : ℕ) : ℝ) ≤ ds3.delta := by
      rw [hDs3DeltaEq]
      rcases hProfBound with hDeg | hCardBound
      · left
        intro g hg
        rw [hDs3RemEq] at hg
        exact hDeg g (Finset.mem_sdiff.mp hg).1
      · right
        have hEq : (c + 1) + r = c + (r + 1) := by omega
        rw [hEq]
        exact hCardBound
    have hIH := ih (c + 1) s' ds3 hInv' hEF1' hCardB' hDs3Disj hDs3Card hDs3Inv
      (hDs3DeltaEq ▸ hΔ) hDs3Exp hDs3Prof
    set tail := degreeEF1RoundsTimed hn W G r s' ds3
    obtain ⟨hInvF, hEF1F, hAllocF, hCardF, hViolF, hTimeF⟩ := hIH
    have hStepEq : degreeEF1RoundsTimed hn W G (r + 1) s ds =
        ⟨tail.ret, extRes.time + bbRes.time + (n * ∑ b : Fin n, deg G (ass b)) +
          rebRes.time + tail.time⟩ := by
      dsimp only [degreeEF1RoundsTimed]
      exact dite_eq_left hCond
    have hUnionEq : (s.toAllocation.allocatedGoods ∪ M_r) ∪ (ds.rem \ M_r) =
        s.toAllocation.allocatedGoods ∪ ds.rem := by
      rw [Finset.union_assoc, Finset.union_sdiff_of_subset hMSub]
    -- Build an embedding `Fin n ↪ Fin m` onto `M_r` to apply `matching_violation_increase_le`.
    let eM : Fin n ≃ M_r :=
      (Fintype.equivFinOfCardEq (by simp only [Fintype.card_coe]; exact hMCard)).symm
    let gEmb : Fin n ↪ Fin m := eM.toEmbedding.trans (Function.Embedding.subtype (· ∈ M_r))
    have hgEmbImg : Finset.univ.image gEmb = M_r := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, gEmb, Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply, Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨i, rfl⟩
        exact (eM i).2
      · intro hx
        exact ⟨eM.symm ⟨x, hx⟩, by simp⟩
    obtain ⟨τ, hViolEq⟩ := hViolBB gEmb hgEmbImg
    have hgDisjB : ∀ i : Fin n, gEmb i ∉ Finset.univ.biUnion s.bundles := fun i hmem ↦ by
      rw [← s.allocatedGoods_toAllocation] at hmem
      exact Finset.disjoint_left.mp hMDisj (eM i).2 hmem
    let lam : ℝ := 4 * ds.delta * ((r + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / ((n - 1 : ℕ) : ℝ))
    have hlam : 0 ≤ lam := by dsimp only [lam]; positivity
    have hMatch := matching_violation_increase_le hnPos G s.bundles s.pairwiseDisjoint gEmb hgDisjB
      hlam (fun j i₁ i₂ ↦ hMSpread (gEmb i₁) (eM i₁).2 (gEmb i₂) (eM i₂).2 j) τ
    rw [← s.allocatedGoods_toAllocation, hgEmbImg] at hMatch
    have hCutLe :
        ((edgesBetween G s.toAllocation.allocatedGoods M_r).ncard : ℝ) ≤
          ((edgesIn G (s.toAllocation.allocatedGoods ∪ M_r)).ncard : ℝ) -
            ((edgesIn G s.toAllocation.allocatedGoods).ncard : ℝ) := by
      have hNat := edgesBetween_ncard_le_edgesIn_sdiff G hMDisj.symm
      have hR : ((edgesBetween G s.toAllocation.allocatedGoods M_r).ncard : ℝ) +
          ((edgesIn G s.toAllocation.allocatedGoods).ncard : ℝ) ≤
          ((edgesIn G (s.toAllocation.allocatedGoods ∪ M_r)).ncard : ℝ) := by
        exact_mod_cast hNat
      linarith
    have hStepViol :
        (violations G s'.toAllocation : ℝ) ≤
          (violations G s.toAllocation : ℝ) +
            (((edgesIn G (s.toAllocation.allocatedGoods ∪ M_r)).ncard : ℝ) -
              ((edgesIn G s.toAllocation.allocatedGoods).ncard : ℝ)) / n +
            (n : ℝ) * lam := by
      have hViolR : (violations G s'.toAllocation : ℝ) =
          (violations G s.toAllocation : ℝ) +
            ∑ i : Fin n, (degIn G (s.bundles (τ i)) (gEmb i) : ℝ) := by
        exact_mod_cast hViolEq
      have hDivLe := div_le_div_of_nonneg_right hCutLe (le_of_lt hnPosR)
      linarith
    have hIccSucc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    dsimp only
    rw [hStepEq]
    dsimp only
    refine ⟨hInvF, hEF1F, ?_, ?_, ?_, ?_⟩
    · rw [hAllocF, hAlloc', hDs3RemEq, hUnionEq]
    · intro b
      rw [hCardF b]
      omega
    · rw [hAlloc', hDs3RemEq, hUnionEq, hDs3DeltaEq] at hViolF
      rw [hIccSucc, Finset.sum_insert (by simp), mul_add]
      have hLamEq : (n : ℝ) * lam =
          4 * (n : ℝ) * ds.delta * ((r + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
        dsimp only [lam]; ring
      have hTeleDiv :
          (((edgesIn G (s.toAllocation.allocatedGoods ∪ M_r)).ncard : ℝ) -
            ((edgesIn G s.toAllocation.allocatedGoods).ncard : ℝ)) / n +
          (((edgesIn G (s.toAllocation.allocatedGoods ∪ ds.rem)).ncard : ℝ) -
            ((edgesIn G (s.toAllocation.allocatedGoods ∪ M_r)).ncard : ℝ)) / n =
          (((edgesIn G (s.toAllocation.allocatedGoods ∪ ds.rem)).ncard : ℝ) -
            ((edgesIn G s.toAllocation.allocatedGoods).ncard : ℝ)) / n := by
        ring
      linarith
    · have hDegAss : ∑ b : Fin n, deg G (ass b) = ∑ g ∈ M_r, deg G g := by
        rw [← hAssImg, Finset.sum_image (fun _ _ _ _ h ↦ hAssInj h)]
      have hDegSplit : ∑ g ∈ M_r, deg G g + ∑ g ∈ ds.rem \ M_r, deg G g =
          ∑ g ∈ ds.rem, deg G g := by
        rw [add_comm, Finset.sum_sdiff hMSub]
      have hRebLe : rebRes.time ≤ 1 + n * n *
          (if 1 ≤ r ∧ gridExpOf (n - 1) r < gridExpOf (n - 1) (r + 1) then r else 0) := by
        rw [hRebTime, ClosestPointsDS.build_gridExp, ClosestPointsDS.build_rem, hDs1Exp,
          hExp (Nat.succ_pos r), hDs1Rem]
        have hSdiffCard : (ds.rem \ M_r).card = r * n := by
          rw [← hDs3RemEq]; exact hDs3Card
        rw [hSdiffCard]
        split_ifs
        · have hMulEq : n * (r * n) = n * n * r := by ring
          omega
        · omega
      rw [hDs3RemEq] at hTimeF
      rw [hIccSucc, Finset.sum_insert (by simp)]
      have hSubCancel : r + 1 - 1 = r := Nat.add_sub_cancel r 1
      rw [hSubCancel]
      have hRebDist : n * n *
          ((if 1 ≤ r ∧ gridExpOf (n - 1) r < gridExpOf (n - 1) (r + 1) then r else 0) +
            ∑ k ∈ Finset.Icc 1 r,
              if 1 ≤ k - 1 ∧ gridExpOf (n - 1) (k - 1) < gridExpOf (n - 1) k then k - 1 else 0) =
          n * n * (if 1 ≤ r ∧ gridExpOf (n - 1) r < gridExpOf (n - 1) (r + 1) then r else 0) +
          n * n * ∑ k ∈ Finset.Icc 1 r,
            if 1 ≤ k - 1 ∧ gridExpOf (n - 1) (k - 1) < gridExpOf (n - 1) k then k - 1 else 0 :=
        mul_add _ _ _
      rw [hRebDist]
      have hExtBB : extRes.time + bbRes.time = n ^ 4 + 4 * n ^ 2 + n := by
        rw [hExtTime, hBBTime]
        have : n * n = n ^ 2 := by ring
        omega
      have hSuccMul : (r + 1) * (n ^ 4 + 4 * n ^ 2 + n + 1) =
          r * (n ^ 4 + 4 * n ^ 2 + n + 1) + (n ^ 4 + 4 * n ^ 2 + n + 1) := by
        ring
      rw [hSuccMul, hDegAss]
      have hMulDeg : n * ∑ g ∈ M_r, deg G g + n * ∑ g ∈ ds.rem \ M_r, deg G g =
          n * ∑ g ∈ ds.rem, deg G g := by
        rw [← mul_add, hDegSplit]
      omega

/-- **Algorithm 3 (`DegreeEF1`, `alg:bounded_degree`, `main.tex:399-425`)**: starting from partial
allocation state `s`, allocates `S` (assumed disjoint from `s.toAllocation.allocatedGoods` with
`n ∣ S.card`) in `S.card / n` rounds using `ClosestPointsDS` and `biswasBarmanRoundTimed`. -/
noncomputable def degreeEF1Timed {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hn : 3 ≤ n) (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m))
    (Δ : ℝ) (s : AllocState n m R) (S : Finset (Fin m)) :
    TimeM ℕ (AllocState n m R) :=
  let k := S.card / n
  let initTime := n * S.card + n * ∑ g ∈ S, deg G g
  let ds0 := ClosestPointsDS.build (n := n) (gridExpOf (n - 1) k) Δ S
    (profileVec G s.bundles (by omega))
  let out := degreeEF1RoundsTimed hn W G k s ds0
  ⟨out.ret.1, initTime + out.time⟩

/-- Full specification of `degreeEF1Timed` (`alg:bounded_degree`, `main.tex:390-425,470-478`):
preserves `AllocState.Inv` and `EF1`, allocates `S`, grows every physical bundle by `k = S.card/n`,
increases violations by at most `(|E(A ∪ S)| - |E(A)|) / n + 8 * n * Δ * k^(1 - 1/(n-1))`, and
runs in time at most `(n^4 + 4*n^2 + 4*n + 1) * S.card + 2 * n * ∑ g ∈ S, deg G g`. -/
theorem degreeEF1Timed_spec {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hn : 3 ≤ n) (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m))
    {Δ : ℝ} (hΔ : 0 ≤ Δ) {c k : ℕ} {s : AllocState n m R}
    (hInv : s.Inv W) (hEF1 : W.toMonotoneValuation.IsEF1 s.toAllocation)
    (hCardB : ∀ b : Fin n, (s.bundles b).card = c)
    {S : Finset (Fin m)} (hDisj : Disjoint S s.toAllocation.allocatedGoods)
    (hCardS : S.card = k * n)
    (hProfBound : (∀ g ∈ S, (deg G g : ℝ) ≤ Δ) ∨ ((c + k : ℕ) : ℝ) ≤ Δ) :
    let res := degreeEF1Timed hn W G Δ s S
    let s' := res.ret
    s'.Inv W ∧
      W.toMonotoneValuation.IsEF1 s'.toAllocation ∧
      s'.toAllocation.allocatedGoods = s.toAllocation.allocatedGoods ∪ S ∧
      (∀ b : Fin n, (s'.bundles b).card = c + k) ∧
      (violations G s'.toAllocation : ℝ) ≤
        (violations G s.toAllocation : ℝ) +
          (((edgesIn G (s.toAllocation.allocatedGoods ∪ S)).ncard : ℝ) -
            ((edgesIn G s.toAllocation.allocatedGoods).ncard : ℝ)) / n +
          8 * (n : ℝ) * Δ * (k : ℝ) ^ (1 - (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) ∧
      res.time ≤
        (n ^ 4 + 4 * n ^ 2 + 4 * n + 1) * S.card + 2 * n * ∑ g ∈ S, deg G g := by
  have hnPos : 0 < n := by omega
  have hkEq : S.card / n = k := by
    rw [hCardS, Nat.mul_div_cancel k hnPos]
  let ds0 := ClosestPointsDS.build (n := n) (gridExpOf (n - 1) k) Δ S
    (profileVec G s.bundles hnPos)
  have hDs0Rem : ds0.rem = S := ClosestPointsDS.build_rem _ _ _ _
  have hDs0Delta : ds0.delta = Δ := ClosestPointsDS.build_delta _ _ _ _
  have hDs0Exp : ds0.gridExp = gridExpOf (n - 1) k := ClosestPointsDS.build_gridExp _ _ _ _
  have hDs0Inv : ds0.Inv hnPos G s.bundles :=
    ClosestPointsDS.inv_build hnPos G s.bundles _ _ _ _ fun _ _ ↦ rfl
  have hRounds := degreeEF1RoundsTimed_spec hn W G k c s ds0 hInv hEF1 hCardB
    (hDs0Rem ▸ hDisj) (hDs0Rem ▸ hCardS) hDs0Inv (hDs0Delta ▸ hΔ) (fun _ ↦ hDs0Exp)
    (hDs0Rem ▸ hDs0Delta ▸ hProfBound)
  obtain ⟨hInv', hEF1', hAlloc', hCard', hViol', hTime'⟩ := hRounds
  rw [hDs0Rem] at hAlloc' hViol' hTime'
  rw [hDs0Delta] at hViol'
  have hResEq : degreeEF1Timed hn W G Δ s S =
      ⟨(degreeEF1RoundsTimed hn W G k s ds0).ret.1,
        (n * S.card + n * ∑ g ∈ S, deg G g) + (degreeEF1RoundsTimed hn W G k s ds0).time⟩ := by
    dsimp only [degreeEF1Timed]
    simp only [hkEq, ds0]
  dsimp only
  rw [hResEq]
  dsimp only
  refine ⟨hInv', hEF1', hAlloc', hCard', ?_, ?_⟩
  · have hSumBound := sum_rpow_neg_inv_le hn k
    have hCoefNonneg : 0 ≤ 4 * (n : ℝ) * Δ := by positivity
    have hMulSum := mul_le_mul_of_nonneg_left hSumBound hCoefNonneg
    linarith
  · have hRebBound := sum_rebuild_rounds_le (d := n - 1) (by omega) k
    have hRebMul : n * n * ∑ j ∈ Finset.Icc 1 k,
        (if 1 ≤ j - 1 ∧ gridExpOf (n - 1) (j - 1) < gridExpOf (n - 1) j then j - 1 else 0) ≤
        2 * n * S.card := by
      calc n * n * ∑ j ∈ Finset.Icc 1 k,
            (if 1 ≤ j - 1 ∧ gridExpOf (n - 1) (j - 1) < gridExpOf (n - 1) j then j - 1 else 0)
          ≤ n * n * (2 * k) := Nat.mul_le_mul_left _ hRebBound
        _ = 2 * n * (k * n) := by ring
        _ = 2 * n * S.card := by rw [hCardS]
    have hkLeS : k ≤ S.card := by
      rw [hCardS]
      exact Nat.le_mul_of_pos_right k hnPos
    have hRoundMul : k * (n ^ 4 + 4 * n ^ 2 + n + 1) ≤ S.card * (n ^ 4 + 4 * n ^ 2 + n + 1) :=
      Nat.mul_le_mul_right _ hkLeS
    have hExpMul : (n ^ 4 + 4 * n ^ 2 + 4 * n + 1) * S.card =
        n * S.card + S.card * (n ^ 4 + 4 * n ^ 2 + n + 1) + 2 * n * S.card := by
      ring
    have hDegMul : 2 * n * ∑ g ∈ S, deg G g =
        n * ∑ g ∈ S, deg G g + n * ∑ g ∈ S, deg G g := by
      ring
    rw [hExpMul, hDegMul]
    omega

/-! ### Final Remainder Round with Dummy Goods (`main.tex:461`) & Lemma `lem:bounded-degree` -/

/-- Lift a partial `AllocState` on `m` goods into `m + d` goods by embedding `g ↦ Fin.castAdd d g`
(leaving all `d` dummy goods unallocated). -/
private def liftAllocState {n m : ℕ} {R : Type*} (s : AllocState n m R) (d : ℕ) :
    AllocState n (m + d) R where
  bundles b := (s.bundles b).map (Fin.castAddEmb d)
  pairwiseDisjoint b₁ b₂ hne := by
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
    rcases Finset.mem_map.mp hu₁ with ⟨g₁, hg₁, rfl⟩
    rcases Finset.mem_map.mp hu₂ with ⟨g₂, hg₂, hEq⟩
    have hEqG : g₁ = g₂ := Fin.castAdd_injective m d hEq.symm
    exact Finset.disjoint_left.mp (s.pairwiseDisjoint hne) hg₁ (hEqG ▸ hg₂)
  ptr := s.ptr
  owner u := if h : u.val < m then s.owner ⟨u.val, h⟩ else none
  valTable := s.valTable

private theorem stripDummies_liftAllocState {n m : ℕ} {R : Type*} (s : AllocState n m R) (d : ℕ) :
    stripDummies (liftAllocState s d).toAllocation = s.toAllocation := by
  ext i g
  simp only [mem_stripDummies, AllocState.toAllocation_bundle, liftAllocState, Finset.mem_map,
    Fin.castAddEmb_apply]
  exact ⟨fun ⟨g', hg', hEq⟩ ↦ (Fin.castAdd_injective m d hEq) ▸ hg', fun hg ↦ ⟨g, hg, rfl⟩⟩

private theorem allocatedGoods_liftAllocState {n m : ℕ} {R : Type*} (s : AllocState n m R) (d : ℕ) :
    (liftAllocState s d).toAllocation.allocatedGoods =
      s.toAllocation.allocatedGoods.map (Fin.castAddEmb d) := by
  ext u
  simp only [AllocState.allocatedGoods_toAllocation, Finset.mem_biUnion, Finset.mem_univ, true_and,
    liftAllocState, Finset.mem_map, Fin.castAddEmb_apply]
  exact ⟨fun ⟨b, g, hg, hEq⟩ ↦ ⟨g, ⟨b, hg⟩, hEq⟩, fun ⟨g, ⟨b, hg⟩, hEq⟩ ↦ ⟨b, g, hg, hEq⟩⟩

private theorem inv_liftAllocState {n m : ℕ} {R : Type*} [AddCommMonoid R] [PartialOrder R]
    {W : AdditiveValuation n m R} {s : AllocState n m R} (hInv : s.Inv W) (d : ℕ) :
    (liftAllocState s d).Inv (padValuation W d) := by
  refine AllocState.inv_mk (fun u b ↦ ?_) (fun i b ↦ ?_)
  · dsimp only [liftAllocState]
    split_ifs with hum
    · rw [AllocState.owner_eq_some_iff hInv ⟨u.val, hum⟩ b]
      simp only [Finset.mem_map, Fin.castAddEmb_apply]
      constructor
      · intro hu
        exact ⟨⟨u.val, hum⟩, hu, Fin.ext rfl⟩
      · rintro ⟨g, hg, hEq⟩
        have hEqG : g = ⟨u.val, hum⟩ := Fin.ext (by simpa using congrArg Fin.val hEq)
        exact hEqG ▸ hg
    · simp only [Finset.mem_map, Fin.castAddEmb_apply, false_iff, not_exists, not_and]
      intro g _ hEq
      have hVal : g.val = u.val := by simpa using congrArg Fin.val hEq
      exact hum (hVal ▸ g.isLt)
  · dsimp only [liftAllocState]
    rw [AllocState.valTable_eq hInv i b, bundleVal_padValuation]
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castAddEmb_apply]
    exact ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨g', hg', hEq⟩ ↦ (Fin.castAdd_injective m d hEq) ▸ hg'⟩

private theorem isEF1_liftAllocState {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {W : AdditiveValuation n m R} {s : AllocState n m R}
    (hEF1 : W.toMonotoneValuation.IsEF1 s.toAllocation) (d : ℕ) :
    (padValuation W d).toMonotoneValuation.IsEF1 (liftAllocState s d).toAllocation := by
  have hValEq : ∀ i k : Fin n,
      (padValuation W d).bundleVal i ((liftAllocState s d).toAllocation.bundle k) =
        W.bundleVal i (s.toAllocation.bundle k) := fun i k ↦ by
    rw [bundleVal_padValuation]
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, AllocState.toAllocation_bundle,
      liftAllocState, Finset.mem_map, Fin.castAddEmb_apply]
    exact ⟨fun ⟨g', hg', hEq⟩ ↦ (Fin.castAdd_injective m d hEq) ▸ hg', fun hg ↦ ⟨g, hg, rfl⟩⟩
  intro i j
  simp only [AdditiveValuation.toMonotoneValuation_val, hValEq]
  rcases hEF1 i j with hle | ⟨g, hg, hle⟩
  · exact Or.inl hle
  · right
    refine ⟨Fin.castAdd d g, ?_, ?_⟩
    · simp only [AllocState.toAllocation_bundle, liftAllocState, Finset.mem_map,
        Fin.castAddEmb_apply]
      rw [AllocState.toAllocation_bundle] at hg
      exact ⟨g, hg, rfl⟩
    · have hSdiff : (padValuation W d).bundleVal i
          ((liftAllocState s d).toAllocation.bundle j \ {Fin.castAdd d g}) =
          W.bundleVal i (s.toAllocation.bundle j \ {g}) := by
        rw [bundleVal_padValuation]
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_singleton, AllocState.toAllocation_bundle, liftAllocState, Finset.mem_map,
          Fin.castAddEmb_apply]
        constructor
        · rintro ⟨⟨x', hx', hEq⟩, hne⟩
          have hxEq : x' = x := Fin.castAdd_injective m d hEq
          exact ⟨hxEq ▸ hx', fun h ↦ hne (congrArg (Fin.castAdd d) h)⟩
        · rintro ⟨hx, hne⟩
          exact ⟨⟨x, hx, rfl⟩, fun h ↦ hne (Fin.castAdd_injective m d h)⟩
      rw [hSdiff]
      exact hle

/-- Finish allocating the remaining `r = m % n` unallocated goods by padding with `n - r` dummy
goods and running one single online Biswas–Barman round (`main.tex:461`). -/
noncomputable def finishRemainderTimed {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (W : AdditiveValuation n m R) (s : AllocState n m R) :
    TimeM ℕ (BundleAllocation n m) :=
  let r := m % n
  if hr : r = 0 then
    ⟨s.toAllocation, 0⟩
  else
    let d := n - r
    let sPad := liftAllocState s d
    let C_last : Finset (Fin (m + d)) := Finset.univ \ sPad.toAllocation.allocatedGoods
    if hCard : C_last.card = n then
      let res := biswasBarmanRoundTimed (padValuation W d) sPad C_last hCard
        (by exact Finset.sdiff_disjoint)
      ⟨stripDummies res.ret.state.toAllocation, res.time⟩
    else
      ⟨s.toAllocation, 0⟩

/-- Specification of `finishRemainderTimed` (`main.tex:461`): when `s` allocates `m - (m % n)`
goods with equal bundle sizes `c`, `finishRemainderTimed` yields a complete, balanced, EF1
allocation whose violations increase by at most `∑ g ∈ Finset.univ \ s.toAllocation.allocatedGoods,
deg G g` (and by `0` when `s.toAllocation.allocatedGoods = ∅`), in at most `n^4 + 3*n^2 + n` ticks
(and `0` ticks when `m % n = 0`). -/
theorem finishRemainderTimed_spec {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hn : 0 < n) (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m))
    {c : ℕ} {s : AllocState n m R} (hInv : s.Inv W)
    (hEF1 : W.toMonotoneValuation.IsEF1 s.toAllocation)
    (hCardB : ∀ b : Fin n, (s.bundles b).card = c)
    (hAllocCard : s.toAllocation.allocatedGoods.card = m - m % n) :
    let res := finishRemainderTimed W s
    let A := res.ret
    A.IsComplete ∧
      IsBalanced A ∧
      W.toMonotoneValuation.IsEF1 A ∧
      violations G A ≤ violations G s.toAllocation +
        ∑ g ∈ Finset.univ \ s.toAllocation.allocatedGoods, deg G g ∧
      (s.toAllocation.allocatedGoods = ∅ → violations G A = 0) ∧
      res.time ≤ if m % n = 0 then 0 else n ^ 4 + 3 * n ^ 2 + n := by
  classical
  have hModLt : m % n < n := Nat.mod_lt m hn
  have hModLe : m % n ≤ m := Nat.mod_le m n
  by_cases hr : m % n = 0
  · have hAllUniv : s.toAllocation.allocatedGoods = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hAllocCard, hr])
    have hComp : s.toAllocation.IsComplete :=
      BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.mpr hAllUniv
    have hBal : IsBalanced s.toAllocation :=
      isBalanced_of_const_card c fun i ↦ by rw [AllocState.toAllocation_bundle]; exact hCardB _
    have hResEq : finishRemainderTimed W s = ⟨s.toAllocation, 0⟩ := by
      dsimp only [finishRemainderTimed]
      exact dite_eq_left hr
    dsimp only
    rw [hResEq, ite_eq_left hr]
    refine ⟨hComp, hBal, hEF1, by simp [hAllUniv], fun hEmpty ↦
      violations_eq_zero_of_allocatedGoods_empty G hEmpty, le_rfl⟩
  · let d : ℕ := n - m % n
    let sPad := liftAllocState s d
    let C_last : Finset (Fin (m + d)) := Finset.univ \ sPad.toAllocation.allocatedGoods
    have hAllocPadCard : sPad.toAllocation.allocatedGoods.card = m - m % n := by
      rw [allocatedGoods_liftAllocState, Finset.card_map, hAllocCard]
    have hCCard : C_last.card = n := by
      dsimp only [C_last]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hAllocPadCard]
      omega
    have hDisjLast : Disjoint C_last sPad.toAllocation.allocatedGoods := Finset.sdiff_disjoint
    set bbRes := biswasBarmanRoundTimed (padValuation W d) sPad C_last hCCard hDisjLast
    have hResEq : finishRemainderTimed W s =
        ⟨stripDummies bbRes.ret.state.toAllocation, bbRes.time⟩ := by
      dsimp only [finishRemainderTimed]
      rw [dite_eq_right hr, dite_eq_left hCCard]
    have hBB := biswasBarmanRoundTimed_spec (padValuation W d) (padGraph G d)
      (inv_liftAllocState hInv d) (isEF1_liftAllocState hEF1 d) C_last hCCard hDisjLast
    set sPad' := bbRes.ret.state
    set ass := bbRes.ret.assigned
    obtain ⟨_, hEF1Pad, hAllocPad', hBundlesPad', _, _, hCardStepPad, hViolPad, hBBTime⟩ := hBB
    have hPadCards : ∀ b : Fin n, (sPad.bundles b).card = c := fun b ↦ by
      simp [sPad, liftAllocState, hCardB b]
    have hPadCards' : ∀ b : Fin n, (sPad'.bundles b).card = c + 1 := hCardStepPad c hPadCards
    have hCompPad : sPad'.toAllocation.IsComplete := by
      rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ, hAllocPad']
      exact Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hDummyLe1 : ∀ i : Fin n,
        ((sPad'.toAllocation.bundle i).filter fun g : Fin (m + d) ↦ m ≤ g.val).card ≤ 1 := by
      intro i
      rw [AllocState.toAllocation_bundle, hBundlesPad']
      have hSub : ((insert (ass (sPad'.ptr i)) (sPad.bundles (sPad'.ptr i))).filter
          fun g : Fin (m + d) ↦ m ≤ g.val) ⊆ {ass (sPad'.ptr i)} := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huIns, hum⟩
        rcases Finset.mem_insert.mp huIns with rfl | huOld
        · exact Finset.mem_singleton_self _
        · exfalso
          rcases Finset.mem_map.mp huOld with ⟨g, _, rfl⟩
          simp only [Fin.castAddEmb_apply, Fin.val_castAdd] at hum
          omega
      exact (Finset.card_le_card hSub).trans (by simp)
    have hViolLift : violations (padGraph G d) sPad.toAllocation = violations G s.toAllocation := by
      rw [← violations_stripDummies G sPad.toAllocation, stripDummies_liftAllocState]
    -- Build an embedding `Fin n ↪ Fin (m + d)` with image `C_last`.
    let eC : Fin n ≃ C_last := (Fintype.equivFinOfCardEq (by simp [hCCard])).symm
    let hEmb : Fin n ↪ Fin (m + d) := eC.toEmbedding.trans (Function.Embedding.subtype (· ∈ C_last))
    have hhEmbImg : Finset.univ.image hEmb = C_last := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and, hEmb, Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply, Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨i, rfl⟩
        exact (eC i).2
      · intro hu
        exact ⟨eC.symm ⟨u, hu⟩, by simp⟩
    obtain ⟨τ, hViolStep⟩ := hViolPad hEmb hhEmbImg
    dsimp only
    rw [hResEq, ite_eq_right hr]
    refine ⟨isComplete_stripDummies hCompPad,
      isBalanced_stripDummies (c + 1)
        (fun i ↦ by rw [AllocState.toAllocation_bundle]; exact hPadCards' _) hDummyLe1,
      isEF1_stripDummies W hEF1Pad, ?_, ?_, le_of_eq hBBTime⟩
    · rw [violations_stripDummies, hViolStep, hViolLift]
      refine Nat.add_le_add_left ?_ _
      calc ∑ i : Fin n, degIn (padGraph G d) (sPad.bundles (τ i)) (hEmb i)
          ≤ ∑ i : Fin n, deg (padGraph G d) (hEmb i) :=
            Finset.sum_le_sum fun i _ ↦ degIn_le_deg _ _ _
        _ = ∑ u ∈ C_last, deg (padGraph G d) u := by
            rw [← hhEmbImg, Finset.sum_image (fun _ _ _ _ h ↦ hEmb.injective h)]
        _ = ∑ g ∈ Finset.univ \ s.toAllocation.allocatedGoods, deg G g := by
            let M_last : Finset (Fin m) := Finset.univ \ s.toAllocation.allocatedGoods
            have hMapSub : M_last.map (Fin.castAddEmb d) ⊆ C_last := by
              intro u hu
              rcases Finset.mem_map.mp hu with ⟨g, hg, rfl⟩
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hAlloc ↦ ?_⟩
              rw [allocatedGoods_liftAllocState] at hAlloc
              rcases Finset.mem_map.mp hAlloc with ⟨g', hg', hEq⟩
              have hEqG : g' = g := Fin.castAdd_injective m d hEq
              exact (Finset.mem_sdiff.mp hg).2 (hEqG ▸ hg')
            have hSumEq : ∑ u ∈ M_last.map (Fin.castAddEmb d), deg (padGraph G d) u =
                ∑ u ∈ C_last, deg (padGraph G d) u := by
              refine Finset.sum_subset hMapSub fun u huC huNot ↦ ?_
              by_cases hum : u.val < m
              · exfalso
                apply huNot
                refine Finset.mem_map.mpr ⟨⟨u.val, hum⟩, ?_, Fin.ext rfl⟩
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hMem ↦ ?_⟩
                apply (Finset.mem_sdiff.mp huC).2
                rw [allocatedGoods_liftAllocState]
                exact Finset.mem_map.mpr ⟨⟨u.val, hum⟩, hMem, Fin.ext rfl⟩
              · exact deg_padGraph_dummy G d (by omega)
            rw [← hSumEq, Finset.sum_map]
            exact Finset.sum_congr rfl fun g _ ↦ deg_padGraph_castAdd G d g
    · intro hEmpty
      have hBundlesEmpty : ∀ b : Fin n, sPad.bundles b = ∅ := fun b ↦ by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_
        have hMem : u ∈ sPad.toAllocation.allocatedGoods := by
          rw [AllocState.allocatedGoods_toAllocation]
          exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hu⟩
        rw [allocatedGoods_liftAllocState, hEmpty, Finset.map_empty] at hMem
        exact Finset.notMem_empty u hMem
      have hViolZero : violations G s.toAllocation = 0 :=
        violations_eq_zero_of_allocatedGoods_empty G hEmpty
      rw [violations_stripDummies, hViolStep, hViolLift, hViolZero, zero_add]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hBundlesEmpty (τ i), degIn_eq_card_filter]
      simp

/-- **Lemma (`lem:bounded-degree`, `main.tex:384-387`)**: for every constant `n ≥ 3`, there exists
`C ≥ 0` (explicitly `C = 9 * n`) such that for every `m : ℕ`, `Δ ≥ 0`, additive valuation `W`, and
conflict graph `G` of maximum degree at most `Δ`, there exists a complete, balanced, EF1 allocation
with at most `|E| / n + C * Δ * m ^ (1 - 1 / (n - 1))` conflict violations. -/
theorem bounded_degree_ef1_exists {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
        (m : ℕ) (Δ : ℝ), 0 ≤ Δ →
        ∀ (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m)),
          (∀ v : Fin m, (deg G v : ℝ) ≤ Δ) →
          ∃ A : BundleAllocation n m,
            A.IsComplete ∧ IsBalanced A ∧ W.toMonotoneValuation.IsEF1 A ∧
              (violations G A : ℝ) ≤
                (edgeCount G : ℝ) / n +
                  C * Δ * (m : ℝ) ^ (1 - (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
  refine ⟨9 * (n : ℝ), by positivity, ?_⟩
  intro R _ _ _ m Δ hΔ W G hDeg
  have hnPos : 0 < n := by omega
  have hnPosR : (0 : ℝ) < n := Nat.cast_pos.mpr hnPos
  let k : ℕ := m / n
  let M' : Finset (Fin m) := Finset.univ.filter fun g : Fin m ↦ g.val < k * n
  have hM'Card : M'.card = k * n := by
    have hLe : k * n ≤ m := by
      dsimp only [k]; rw [Nat.mul_comm]; exact Nat.mul_div_le m n
    let emb : Fin (k * n) ↪ Fin m := Fin.castLEEmb hLe
    have hEq : M' = Finset.univ.map emb := by
      ext g
      simp only [M', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
        Fin.castLEEmb_apply]
      exact ⟨fun hlt ↦ ⟨⟨g.val, hlt⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hEmptyDisj : Disjoint M' (AllocState.empty n m R).toAllocation.allocatedGoods := by
    rw [AllocState.empty_toAllocation]; simp
  have hEmptyEF1 : W.toMonotoneValuation.IsEF1 (AllocState.empty n m R).toAllocation := by
    rw [AllocState.empty_toAllocation]; exact W.toMonotoneValuation.isEF1_empty
  have hDegRes := degreeEF1Timed_spec hn W G hΔ (c := 0) (k := k) (AllocState.empty_inv W)
    hEmptyEF1 (fun b ↦ by simp [AllocState.empty_bundles]) hEmptyDisj hM'Card
    (Or.inl fun g _ ↦ hDeg g)
  set s1 := (degreeEF1Timed hn W G Δ (AllocState.empty n m R) M').ret
  obtain ⟨hInv1, hEF11, hAlloc1, hCard1, hViol1, _⟩ := hDegRes
  have hAlloc1Eq : s1.toAllocation.allocatedGoods = M' := by
    rw [hAlloc1, AllocState.empty_toAllocation]; simp
  have hAlloc1Card : s1.toAllocation.allocatedGoods.card = m - m % n := by
    rw [hAlloc1Eq, hM'Card]
    have hDivMod := Nat.div_add_mod m n
    dsimp only [k]
    rw [Nat.mul_comm]
    omega
  have hFin := finishRemainderTimed_spec hnPos W G hInv1 hEF11 hCard1 hAlloc1Card
  set A := (finishRemainderTimed W s1).ret
  obtain ⟨hComp, hBal, hEF1, hViolFin, hViolEmpty, _⟩ := hFin
  refine ⟨A, hComp, hBal, hEF1, ?_⟩
  have hExpPos : 0 < 1 - (1 : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
    have hHalf : (1 : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  by_cases hk0 : k = 0
  · have hM'Empty : M' = ∅ := Finset.card_eq_zero.mp (by rw [hM'Card, hk0, zero_mul])
    have hV0 : violations G A = 0 := hViolEmpty (hAlloc1Eq.trans hM'Empty)
    rw [hV0, Nat.cast_zero]
    have hRhs1 : 0 ≤ (edgeCount G : ℝ) / n := by positivity
    have hRhs2 : 0 ≤ 9 * (n : ℝ) * Δ * (m : ℝ) ^ (1 - (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
      have : 0 ≤ (m : ℝ) ^ (1 - (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) :=
        Real.rpow_nonneg (Nat.cast_nonneg m) _
      positivity
    linarith
  · have hmGe1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
      subst hm0
      simp [k] at hk0
    have hEmptyViol : violations G (AllocState.empty n m R).toAllocation = 0 := by
      rw [AllocState.empty_toAllocation]
      exact violations_empty G
    have hEdgesLe : ((edgesIn G ((AllocState.empty n m R).toAllocation.allocatedGoods ∪ M')).ncard :
        ℝ) - ((edgesIn G (AllocState.empty n m R).toAllocation.allocatedGoods).ncard : ℝ) ≤
        (edgeCount G : ℝ) := by
      have h1 :
          ((edgesIn G ((AllocState.empty n m R).toAllocation.allocatedGoods ∪ M')).ncard : ℝ) ≤
            (edgeCount G : ℝ) := Nat.cast_le.mpr (edgesIn_ncard_le_edgeCount G _)
      have h2 : (0 : ℝ) ≤ ((edgesIn G (AllocState.empty n m R).toAllocation.allocatedGoods).ncard :
          ℝ) := Nat.cast_nonneg _
      linarith
    have hkLeM : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.div_le_self m n
    have hkPowLe : (k : ℝ) ^ (1 - (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤
        (m : ℝ) ^ (1 - (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg k) hkLeM (le_of_lt hExpPos)
    have hOneLeMPow : (1 : ℝ) ≤ (m : ℝ) ^ (1 - (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hmGe1) (le_of_lt hExpPos)
    have hRemCard : (Finset.univ \ s1.toAllocation.allocatedGoods).card = m % n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hAlloc1Card]
      have := Nat.mod_le m n
      omega
    have hRemDeg : (∑ g ∈ Finset.univ \ s1.toAllocation.allocatedGoods, (deg G g : ℝ)) ≤
        (n : ℝ) * Δ := by
      calc ∑ g ∈ Finset.univ \ s1.toAllocation.allocatedGoods, (deg G g : ℝ)
          ≤ ∑ _g ∈ Finset.univ \ s1.toAllocation.allocatedGoods, Δ :=
            Finset.sum_le_sum fun g _ ↦ hDeg g
        _ = ((m % n : ℕ) : ℝ) * Δ := by simp [hRemCard]
        _ ≤ (n : ℝ) * Δ := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (le_of_lt (Nat.mod_lt m hnPos))) hΔ
    have hRemBound : (∑ g ∈ Finset.univ \ s1.toAllocation.allocatedGoods, (deg G g : ℝ)) ≤
        (n : ℝ) * Δ * (m : ℝ) ^ (1 - (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
      calc ∑ g ∈ Finset.univ \ s1.toAllocation.allocatedGoods, (deg G g : ℝ)
          ≤ (n : ℝ) * Δ := hRemDeg
        _ = (n : ℝ) * Δ * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * Δ * (m : ℝ) ^ (1 - (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hOneLeMPow (by positivity)
    have hViolFinR : (violations G A : ℝ) ≤
        (violations G s1.toAllocation : ℝ) +
          ∑ g ∈ Finset.univ \ s1.toAllocation.allocatedGoods, (deg G g : ℝ) := by
      exact_mod_cast hViolFin
    rw [hEmptyViol, Nat.cast_zero, zero_add] at hViol1
    have hDivEdges := div_le_div_of_nonneg_right hEdgesLe (le_of_lt hnPosR)
    have hMulPow := mul_le_mul_of_nonneg_left hkPowLe (show (0 : ℝ) ≤ 8 * (n : ℝ) * Δ by positivity)
    linarith

/-! ### Linear-Time Counting Sort by Descending Degree (`main.tex:485`) -/

/-- Sort the vertices `Fin m` of `G` in nonincreasing order of degree in `O(m + |E|)` time using
counting sort (`Cslib.Algorithms.CountingSort`, `main.tex:485`). -/
noncomputable def countingSortByDegTimed {m : ℕ} (G : SimpleGraph (Fin m)) :
    TimeM ℕ (Fin m ≃ Fin m) :=
  let key : ℕ → ℕ := fun i ↦ if h : i < m then m - deg G ⟨i, h⟩ else 0
  let posEquiv : Fin m ≃ Fin m :=
    Equiv.ofBijective
      (fun i : Fin m ↦ ⟨CountingSort.position key m i.val, CountingSort.position_lt key i.isLt⟩)
      (CountingSort.position_bijective key m)
  -- Compute degrees (`m + 2*|E|`), populate `m + 1` buckets (`m`), scan buckets (`2*m`)
  ⟨posEquiv.symm, 4 * m + 2 * edgeCount G⟩

/-- Specification of `countingSortByDegTimed`: returns a bijection `ord : Fin m ≃ Fin m` with
`Antitone (deg G ∘ ord)` in `4 * m + 2 * edgeCount G` ticks. -/
theorem countingSortByDegTimed_spec {m : ℕ} (G : SimpleGraph (Fin m)) :
    let res := countingSortByDegTimed G
    Antitone (fun i : Fin m ↦ deg G (res.ret i)) ∧
      res.time = 4 * m + 2 * edgeCount G := by
  let key : ℕ → ℕ := fun i ↦ if h : i < m then m - deg G ⟨i, h⟩ else 0
  let posEquiv : Fin m ≃ Fin m :=
    Equiv.ofBijective
      (fun i : Fin m ↦ ⟨CountingSort.position key m i.val, CountingSort.position_lt key i.isLt⟩)
      (CountingSort.position_bijective key m)
  dsimp only [countingSortByDegTimed]
  refine ⟨?_, rfl⟩
  intro a b hab
  change deg G (posEquiv.symm b) ≤ deg G (posEquiv.symm a)
  by_contra hlt
  push Not at hlt
  have hKeyLt : key (posEquiv.symm b).val < key (posEquiv.symm a).val := by
    dsimp only [key]
    rw [dite_eq_left (posEquiv.symm b).isLt, dite_eq_left (posEquiv.symm a).isLt]
    have hDegA := deg_le_verts G (posEquiv.symm a)
    have hDegB := deg_le_verts G (posEquiv.symm b)
    have hEtaA : (⟨(posEquiv.symm a).val, (posEquiv.symm a).isLt⟩ : Fin m) = posEquiv.symm a :=
      Fin.ext rfl
    have hEtaB : (⟨(posEquiv.symm b).val, (posEquiv.symm b).isLt⟩ : Fin m) = posEquiv.symm b :=
      Fin.ext rfl
    rw [hEtaA, hEtaB]
    omega
  have hPosLt := CountingSort.position_lt_key key (posEquiv.symm b).isLt hKeyLt
  have hbEq : CountingSort.position key m (posEquiv.symm b).val = b.val :=
    congrArg Fin.val (posEquiv.apply_symm_apply b)
  have haEq : CountingSort.position key m (posEquiv.symm a).val = a.val :=
    congrArg Fin.val (posEquiv.apply_symm_apply a)
  rw [hbEq, haEq] at hPosLt
  have : a.val ≤ b.val := hab
  omega

end Papers.arxiv_2602_20929
