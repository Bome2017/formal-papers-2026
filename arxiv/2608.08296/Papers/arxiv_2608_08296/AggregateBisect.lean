module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08296.AggregatePart
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2608_08296.ColeLayout

/-!
# Level-Wide Parallel Bisection Pass and Flag-Prefix Classification

This module implements the first two building blocks of a level step in
`Theorem~\ref{cor:aggregate-sparsification}` (`main.tex` L273–306):

1. `aggLevelBisectProg`: executes `aggBisectPartProg` in parallel across all `P` current parts on
   a CREW PRAM, producing a refined `2 * P`-partition `partOf'` whose CSR adjacency slices and
   delimiters satisfy the ordered partition invariant and whose total induced edges decay by `5/6`.
2. `aggFlagPrefixProg`: classifies active vertices by `(side, isActive)` into a `{0, 1}` flag array
   and computes its exclusive prefix sum in `O(N_act + 1)` work and `O(log N_act + 1)` depth.

## Main definitions

- `OrderedAdjInv`: ordered CSR adjacency & delimiter invariant (independent of `actOff`/`actData`).
- `aggLevelBisectProg`: level-wide `parFor` calling `aggBisectPartProg` across all `P` parts.
- `aggFlagPrefixProg`: reusable `{0, 1}` vertex-classification and exclusive prefix-sum subroutine.

## Main results

- `eval_aggLevelBisectProg`: verifies `OrderedAdjInv` for `partOf'`, `6 * M' ≤ 5 * M`, strict CREW
  isolation from `isoPool`/`isoStart`/`isoLen`, `O(M + P + 1)` work, and `O(log n * log m)` depth.
- `eval_aggFlagPrefixProg`: exact flag and prefix-sum specification in `O(N_act + 1)` work.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Ordered Adjacency Invariant (`OrderedAdjInv`) and Level-Wide Bisection -/

/-- Ordered CSR adjacency and delimiter invariant for a `P`-partition `partOf` of `G` (without
the active-list arrays `actOff`/`actData`). -/
structure OrderedAdjInv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : ℕ) (mem : Mem) (adjOff adjData leftDel rightDel : ArrId)
    (P : ℕ) (partOf : Fin n → Fin P) : Prop where
  /-- `adjOff` and `adjData` form a valid CSR representation of `G`. -/
  csr : CSRGraph G w mem adjOff adjData
  /-- Delimiters partition each vertex's CSR adjacency slice. -/
  del_bounds : ∀ v : Fin n,
    mem adjOff v.1 ≤ mem leftDel v.1 ∧
    mem leftDel v.1 ≤ mem rightDel v.1 ∧
    mem rightDel v.1 ≤ mem adjOff (v.1 + 1)
  /-- Left block `[adjOff[v], leftDel[v])` holds strictly earlier-part neighbors. -/
  left_ordered : ∀ (v : Fin n) (j : ℕ),
    mem adjOff v.1 ≤ j → j < mem leftDel v.1 →
    ∃ hu : mem adjData j < n, partOf ⟨mem adjData j, hu⟩ < partOf v
  /-- Internal block `[leftDel[v], rightDel[v])` holds same-part neighbors. -/
  internal_ordered : ∀ (v : Fin n) (j : ℕ),
    mem leftDel v.1 ≤ j → j < mem rightDel v.1 →
    ∃ hu : mem adjData j < n, partOf ⟨mem adjData j, hu⟩ = partOf v
  /-- Right block `[rightDel[v], adjOff[v+1])` holds strictly later-part neighbors. -/
  right_ordered : ∀ (v : Fin n) (j : ℕ),
    mem rightDel v.1 ≤ j → j < mem adjOff (v.1 + 1) →
    ∃ hu : mem adjData j < n, partOf v < partOf ⟨mem adjData j, hu⟩

/-- Disjointness of `AllocUnder` across distinct `parFor` threads. -/
theorem allocUnder_ne_thread {sc : List ℕ} {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) {a : ArrId}
    (h1 : AllocUnder (i₁ :: sc) 0 a) (h2 : AllocUnder (i₂ :: sc) 0 a) : False := by
  rcases allocUnder_iff.mp h1 with ⟨pre₁, k₁, _, hEq1⟩
  rcases allocUnder_iff.mp h2 with ⟨pre₂, k₂, _, hEq2⟩
  have hEq : (pre₁ ++ [k₁, i₁]) ++ sc = (pre₂ ++ [k₂, i₂]) ++ sc := by
    simpa [List.append_assoc] using hEq1.symm.trans hEq2
  have hPre := List.append_cancel_right hEq
  have hLast : i₁ = i₂ := by
    have hl := congrArg List.getLast? hPre
    simpa using hl
  exact hne hLast

/-- Level-wide parallel bisection pass: runs `aggBisectPartProg` in parallel across all `P = env 2`
current parts on a CREW PRAM. -/
def aggLevelBisectProg : PRAMProg :=
  .parFor 13 (.reg 2) aggBisectPartProg

/-- Exact specification of `aggLevelBisectProg`: refines `partOf : Fin n → Fin P` into
`partOf' : Fin n → Fin (2 * P)` preserving `OrderedAdjInv`, sending already-isolated vertices of
part `p` to left child `2 * p`, decaying total induced edges by `5/6`, recording `sideArr[v]`, and
preserving all other arrays (`actData`, `actOff`, `adjOff`, `isoPool`, `isoStart`, `isoLen`). -/
theorem eval_aggLevelBisectProg {w n P : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {partOf : Fin n → Fin P} {s : PRAMState}
    (hw : 4 ≤ w) (he2 : s.env 2 = P)
    (hBound : 32 * (n + 2 * G.edgeFinset.card + P + 2) < 2 ^ w)
    (hDisj : ∀ a ∈ [1, 2, 3, 4, 5, 6], ∀ b ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10], a ≠ b →
      s.arrEnv a ≠ s.arrEnv b)
    (hFresh : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10], ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hInv : LevelPartitionInv G w s.mem (s.arrEnv 10) (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)
      (s.arrEnv 7) (s.arrEnv 0) P partOf) :
    let M := ∑ p : Fin P, inducedEdgeCount G (partSet partOf p)
    ∃ s' W D R T, ∃ partOf' : Fin n → Fin (2 * P),
      Eval .crew w aggLevelBisectProg s s' W D R T ∧
      s'.scope = s.scope ∧ s'.nextArr = s.nextArr + 1 ∧
      s'.env = s.env ∧ s'.arrEnv = s.arrEnv ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid →
        aid ≠ s.arrEnv 1 → aid ≠ s.arrEnv 2 → aid ≠ s.arrEnv 3 →
        aid ≠ s.arrEnv 4 → aid ≠ s.arrEnv 5 → aid ≠ s.arrEnv 6 →
        s'.mem aid j = s.mem aid j) ∧
      OrderedAdjInv G w s'.mem (s.arrEnv 10) (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)
        (2 * P) partOf' ∧
      (∀ v : Fin n, (partOf' v).1 / 2 = (partOf v).1) ∧
      (∀ v : Fin n, s.mem (s.arrEnv 2) v.1 = s.mem (s.arrEnv 3) v.1 →
        (partOf' v).1 = 2 * (partOf v).1 ∧
        s'.mem (s.arrEnv 2) v.1 = s'.mem (s.arrEnv 3) v.1) ∧
      (∀ v : Fin n, s.mem (s.arrEnv 2) v.1 < s.mem (s.arrEnv 3) v.1 →
        s'.mem (s.arrEnv 6) v.1 = (partOf' v).1 % 2 ∧
        (partOf' v).1 = 2 * (partOf v).1 + s'.mem (s.arrEnv 6) v.1) ∧
      6 * (∑ c : Fin (2 * P), inducedEdgeCount G (partSet partOf' c)) ≤ 5 * M ∧
      W ≤ 1160000 * (M + P + 1) ∧
      D ≤ 14100 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * G.edgeFinset.card + 1) + 1) := by
  intro M
  set m := G.edgeFinset.card
  let Ap : ℕ → Finset (Fin n) := fun p ↦
    if hp : p < P then activeSet s.mem (s.arrEnv 2) (s.arrEnv 3) partOf ⟨p, hp⟩ else ∅
  let mp : ℕ → ℕ := fun p ↦ inducedEdgeCount G (Ap p)
  let Post : ℕ → PRAMState → Prop := fun p st ↦
    ∀ (hp : p < P),
      let A := activeSet s.mem (s.arrEnv 2) (s.arrEnv 3) partOf ⟨p, hp⟩
      ∃ sideP : Fin n → Bool, ∃ midOf : Fin n → ℕ,
        (∀ v ∈ A, st.mem (s.arrEnv 6) v.1 = (sideP v).toNat) ∧
        12 * inducedEdgeCount G (A.filter (fun v ↦ sideP v = false)) ≤ 5 * inducedEdgeCount G A ∧
        12 * inducedEdgeCount G (A.filter (fun v ↦ sideP v = true)) ≤ 5 * inducedEdgeCount G A ∧
        (∀ v ∈ A,
          let ld := s.mem (s.arrEnv 2) v.1
          let rd := s.mem (s.arrEnv 3) v.1
          ld ≤ midOf v ∧ midOf v ≤ rd ∧
          (∀ j, ld ≤ j → j < midOf v →
            ∃ j', ld ≤ j' ∧ j' < rd ∧
              st.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j' ∧
              ∃ hu : st.mem (s.arrEnv 1) j < n, sideP ⟨st.mem (s.arrEnv 1) j, hu⟩ = false) ∧
          (∀ j, midOf v ≤ j → j < rd →
            ∃ j', ld ≤ j' ∧ j' < rd ∧
              st.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j' ∧
              ∃ hu : st.mem (s.arrEnv 1) j < n, sideP ⟨st.mem (s.arrEnv 1) j, hu⟩ = true) ∧
          (∀ j', ld ≤ j' → j' < rd →
            ∃ j, ld ≤ j ∧ j < rd ∧ st.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j') ∧
          (∀ j₁ j₂, ld ≤ j₁ → j₁ < rd → ld ≤ j₂ → j₂ < rd →
            st.mem (s.arrEnv 1) j₁ = st.mem (s.arrEnv 1) j₂ → j₁ = j₂) ∧
          (sideP v = false → st.mem (s.arrEnv 2) v.1 = ld ∧ st.mem (s.arrEnv 3) v.1 = midOf v) ∧
          (sideP v = true → st.mem (s.arrEnv 2) v.1 = midOf v ∧ st.mem (s.arrEnv 3) v.1 = rd))
  let Tb : ℕ → ArrId × ℕ → Prop := fun p q ↦
    (q.1 = s.arrEnv 1 ∧ ∃ v ∈ Ap p, s.mem (s.arrEnv 2) v.1 ≤ q.2 ∧ q.2 < s.mem (s.arrEnv 3) v.1) ∨
    (q.1 = s.arrEnv 2 ∧ ∃ v ∈ Ap p, q.2 = v.1) ∨
    (q.1 = s.arrEnv 3 ∧ ∃ v ∈ Ap p, q.2 = v.1) ∨
    (q.1 = s.arrEnv 4 ∧ ∃ v ∈ Ap p, q.2 = v.1) ∨
    (q.1 = s.arrEnv 5 ∧ ∃ v ∈ Ap p, q.2 = v.1) ∨
    (q.1 = s.arrEnv 6 ∧ ∃ v ∈ Ap p, q.2 = v.1) ∨
    AllocUnder (p :: s.nextArr :: s.scope) 0 q.1
  let Rb : ℕ → ArrId × ℕ → Prop := fun p q ↦
    (q.1 = s.arrEnv 0 ∧ s.mem (s.arrEnv 7) p ≤ q.2 ∧ q.2 < s.mem (s.arrEnv 7) (p + 1)) ∨
    (q.1 = s.arrEnv 1 ∧ ∃ v ∈ Ap p, s.mem (s.arrEnv 2) v.1 ≤ q.2 ∧ q.2 < s.mem (s.arrEnv 3) v.1) ∨
    (q.1 = s.arrEnv 2 ∧ ∃ v ∈ Ap p, q.2 = v.1) ∨
    (q.1 = s.arrEnv 3 ∧ ∃ v ∈ Ap p, q.2 = v.1) ∨
    (q.1 = s.arrEnv 4 ∧ ∃ v ∈ Ap p, q.2 = v.1) ∨
    (q.1 = s.arrEnv 5 ∧ ∃ v ∈ Ap p, q.2 = v.1) ∨
    (q.1 = s.arrEnv 6 ∧ ∃ v ∈ Ap p, q.2 = v.1) ∨
    (q.1 = s.arrEnv 7 ∧ (q.2 = p ∨ q.2 = p + 1)) ∨
    AllocUnder (p :: s.nextArr :: s.scope) 0 q.1
  have hApDisj : ∀ p₁ < P, ∀ p₂ < P, p₁ ≠ p₂ → ∀ v, v ∈ Ap p₁ → v ∈ Ap p₂ → False :=
    fun p₁ hp1 p₂ hp2 hne v hv1 hv2 ↦ by
      simp only [Ap, hp1, hp2, dite_true, mem_activeSet] at hv1 hv2
      exact hne (congrArg Fin.val (hv1.1.symm.trans hv2.1))
  have hNotAu : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7], ∀ p,
      ¬ AllocUnder (p :: s.nextArr :: s.scope) 0 (s.arrEnv reg) := fun reg hreg p hA ↦ by
    have hAu := AllocUnder.of_parChild hA
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hFresh _ (by decide) hAu
  have hDisj8 : ∀ a ∈ [1, 2, 3, 4, 5, 6], ∀ b ∈ [0, 1, 2, 3, 4, 5, 6, 7], a ≠ b →
      s.arrEnv a ≠ s.arrEnv b := fun a ha b hb hab ↦
    hDisj a ha b (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hab
  rcases Eval.parFor_of_spec (mode := .crew) (w := w) (var := 13) (countExpr := .reg 2)
      (body := aggBisectPartProg) (s := s) (WExpr.fits_reg (by rw [he2]; omega))
      Post (fun p ↦ 1150000 * (mp p + 1))
      (fun _ ↦ 14000 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1)) Rb Tb
      (fun p hp ↦ by
        have hpP : p < P := by simpa [he2] using hp
        let stIn : PRAMState :=
          { s with
            env := Function.update s.env 13 p
            scope := p :: s.nextArr :: s.scope
            nextArr := 0 }
        rcases eval_aggBisectPartProg (w := w) (n := n) (P := P) (G := G) (partOf := partOf)
            (p := ⟨p, hpP⟩) (s := stIn) hw (by simp [stIn]) hBound hDisj8
            (fun reg hreg ↦ hNotAu reg (by interval_cases reg <;> decide) p) hInv with
          ⟨stOut, Wp, Dp, Rp, Tp, sideP, midOf, hEp, _, _, hSideP, hB0, hB1, hMid,
            hTp, hRp, hWp, hDp⟩
        have hApEq : activeSet s.mem (s.arrEnv 2) (s.arrEnv 3) partOf ⟨p, hpP⟩ = Ap p := by
          simp [Ap, hpP]
        refine ⟨by omega, stOut, Wp, Dp, Rp, Tp, hEp,
          fun _ ↦ ⟨sideP, midOf, hSideP, hB0, hB1, hMid⟩,
          by simpa [stIn, mp, hApEq] using hWp, hDp,
          fun q hq ↦ by simpa [stIn, hApEq, Rb] using hRp q hq,
          fun q hq ↦ by simpa [stIn, hApEq, Tb] using hTp q hq⟩)
      (fun p₁ h1 p₂ h2 hne q ⟨hT1, hT2⟩ ↦ by
        have hp1 : p₁ < P := by simpa [he2] using h1
        have hp2 : p₂ < P := by simpa [he2] using h2
        rcases hT1 with ⟨h1a, v1, hv1, h1b, h1c⟩ | ⟨h1a, v1, hv1, h1b⟩ | ⟨h1a, v1, hv1, h1b⟩ |
            ⟨h1a, v1, hv1, h1b⟩ | ⟨h1a, v1, hv1, h1b⟩ | ⟨h1a, v1, hv1, h1b⟩ | h1A <;>
          rcases hT2 with ⟨h2a, v2, hv2, h2b, h2c⟩ | ⟨h2a, v2, hv2, h2b⟩ | ⟨h2a, v2, hv2, h2b⟩ |
            ⟨h2a, v2, hv2, h2b⟩ | ⟨h2a, v2, hv2, h2b⟩ | ⟨h2a, v2, hv2, h2b⟩ | h2A
        · have hvNe : v1 ≠ v2 := fun hEq ↦ hApDisj p₁ hp1 p₂ hp2 hne v1 hv1 (hEq ▸ hv2)
          have hdb1 := hInv.del_bounds v1; have hdb2 := hInv.del_bounds v2
          exact hInv.csr.slice_disjoint hvNe (le_trans hdb1.1 h1b) (lt_of_lt_of_le h1c hdb1.2.2)
            (le_trans hdb2.1 h2b) (lt_of_lt_of_le h2c hdb2.2.2)
        · exact hDisj8 1 (by decide) 2 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 1 (by decide) 3 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 1 (by decide) 4 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 1 (by decide) 5 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 1 (by decide) 6 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hNotAu 1 (by decide) p₂ (h1a ▸ h2A)
        · exact hDisj8 2 (by decide) 1 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hApDisj p₁ hp1 p₂ hp2 hne v1 hv1 (Fin.ext (h1b.symm.trans h2b) ▸ hv2)
        · exact hDisj8 2 (by decide) 3 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 2 (by decide) 4 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 2 (by decide) 5 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 2 (by decide) 6 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hNotAu 2 (by decide) p₂ (h1a ▸ h2A)
        · exact hDisj8 3 (by decide) 1 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 3 (by decide) 2 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hApDisj p₁ hp1 p₂ hp2 hne v1 hv1 (Fin.ext (h1b.symm.trans h2b) ▸ hv2)
        · exact hDisj8 3 (by decide) 4 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 3 (by decide) 5 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 3 (by decide) 6 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hNotAu 3 (by decide) p₂ (h1a ▸ h2A)
        · exact hDisj8 4 (by decide) 1 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 4 (by decide) 2 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 4 (by decide) 3 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hApDisj p₁ hp1 p₂ hp2 hne v1 hv1 (Fin.ext (h1b.symm.trans h2b) ▸ hv2)
        · exact hDisj8 4 (by decide) 5 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 4 (by decide) 6 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hNotAu 4 (by decide) p₂ (h1a ▸ h2A)
        · exact hDisj8 5 (by decide) 1 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 5 (by decide) 2 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 5 (by decide) 3 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 5 (by decide) 4 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hApDisj p₁ hp1 p₂ hp2 hne v1 hv1 (Fin.ext (h1b.symm.trans h2b) ▸ hv2)
        · exact hDisj8 5 (by decide) 6 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hNotAu 5 (by decide) p₂ (h1a ▸ h2A)
        · exact hDisj8 6 (by decide) 1 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 6 (by decide) 2 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 6 (by decide) 3 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 6 (by decide) 4 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hDisj8 6 (by decide) 5 (by decide) (by omega) (h1a.symm.trans h2a)
        · exact hApDisj p₁ hp1 p₂ hp2 hne v1 hv1 (Fin.ext (h1b.symm.trans h2b) ▸ hv2)
        · exact hNotAu 6 (by decide) p₂ (h1a ▸ h2A)
        · exact hNotAu 1 (by decide) p₁ (h2a ▸ h1A)
        · exact hNotAu 2 (by decide) p₁ (h2a ▸ h1A)
        · exact hNotAu 3 (by decide) p₁ (h2a ▸ h1A)
        · exact hNotAu 4 (by decide) p₁ (h2a ▸ h1A)
        · exact hNotAu 5 (by decide) p₁ (h2a ▸ h1A)
        · exact hNotAu 6 (by decide) p₁ (h2a ▸ h1A)
        · exact allocUnder_ne_thread hne h1A h2A)
      (fun p₁ h1 p₂ h2 hne q ⟨hR1, hT2⟩ ↦ by
        have hp1 : p₁ < P := by simpa [he2] using h1
        have hp2 : p₂ < P := by simpa [he2] using h2
        have hTDisj : ∀ (a : ℕ), a ∈ [2, 3, 4, 5, 6] →
            (q.1 = s.arrEnv a ∧ ∃ v ∈ Ap p₂, q.2 = v.1) → False := fun a ha ⟨h2a, v2, hv2, h2b⟩ ↦ by
          have ha6 : a ∈ [1, 2, 3, 4, 5, 6] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
            rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp
          rcases hR1 with ⟨h1a, _⟩ | ⟨h1a, _⟩ | ⟨h1a, v1, hv1, h1b⟩ | ⟨h1a, v1, hv1, h1b⟩ |
              ⟨h1a, v1, hv1, h1b⟩ | ⟨h1a, v1, hv1, h1b⟩ | ⟨h1a, v1, hv1, h1b⟩ | ⟨h1a, _⟩ | h1A
          · exact hDisj8 a ha6 0 (by decide) (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega) (h2a.symm.trans h1a)
          · exact hDisj8 a ha6 1 (by decide) (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega) (h2a.symm.trans h1a)
          · by_cases ha2 : a = 2
            · subst ha2; exact hApDisj p₁ hp1 p₂ hp2 hne v1 hv1 (Fin.ext (h1b.symm.trans h2b) ▸ hv2)
            · exact hDisj8 a ha6 2 (by decide) ha2 (h2a.symm.trans h1a)
          · by_cases ha3 : a = 3
            · subst ha3; exact hApDisj p₁ hp1 p₂ hp2 hne v1 hv1 (Fin.ext (h1b.symm.trans h2b) ▸ hv2)
            · exact hDisj8 a ha6 3 (by decide) ha3 (h2a.symm.trans h1a)
          · by_cases ha4 : a = 4
            · subst ha4; exact hApDisj p₁ hp1 p₂ hp2 hne v1 hv1 (Fin.ext (h1b.symm.trans h2b) ▸ hv2)
            · exact hDisj8 a ha6 4 (by decide) ha4 (h2a.symm.trans h1a)
          · by_cases ha5 : a = 5
            · subst ha5; exact hApDisj p₁ hp1 p₂ hp2 hne v1 hv1 (Fin.ext (h1b.symm.trans h2b) ▸ hv2)
            · exact hDisj8 a ha6 5 (by decide) ha5 (h2a.symm.trans h1a)
          · by_cases ha6' : a = 6
            · subst ha6'
              exact hApDisj p₁ hp1 p₂ hp2 hne v1 hv1 (Fin.ext (h1b.symm.trans h2b) ▸ hv2)
            · exact hDisj8 a ha6 6 (by decide) ha6' (h2a.symm.trans h1a)
          · exact hDisj8 a ha6 7 (by decide) (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega) (h2a.symm.trans h1a)
          · exact hNotAu a (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
              rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp) p₁ (h2a ▸ h1A)
        rcases hT2 with ⟨h2a, v2, hv2, h2b, h2c⟩ | h22 | h23 | h24 | h25 | h26 | h2A
        · rcases hR1 with ⟨h1a, _⟩ | ⟨h1a, v1, hv1, h1b, h1c⟩ | ⟨h1a, _⟩ | ⟨h1a, _⟩ |
              ⟨h1a, _⟩ | ⟨h1a, _⟩ | ⟨h1a, _⟩ | ⟨h1a, _⟩ | h1A
          · exact hDisj8 1 (by decide) 0 (by decide) (by omega) (h2a.symm.trans h1a)
          · have hvNe : v1 ≠ v2 := fun hEq ↦ hApDisj p₁ hp1 p₂ hp2 hne v1 hv1 (hEq ▸ hv2)
            have hdb1 := hInv.del_bounds v1; have hdb2 := hInv.del_bounds v2
            exact hInv.csr.slice_disjoint hvNe (le_trans hdb1.1 h1b) (lt_of_lt_of_le h1c hdb1.2.2)
              (le_trans hdb2.1 h2b) (lt_of_lt_of_le h2c hdb2.2.2)
          · exact hDisj8 1 (by decide) 2 (by decide) (by omega) (h2a.symm.trans h1a)
          · exact hDisj8 1 (by decide) 3 (by decide) (by omega) (h2a.symm.trans h1a)
          · exact hDisj8 1 (by decide) 4 (by decide) (by omega) (h2a.symm.trans h1a)
          · exact hDisj8 1 (by decide) 5 (by decide) (by omega) (h2a.symm.trans h1a)
          · exact hDisj8 1 (by decide) 6 (by decide) (by omega) (h2a.symm.trans h1a)
          · exact hDisj8 1 (by decide) 7 (by decide) (by omega) (h2a.symm.trans h1a)
          · exact hNotAu 1 (by decide) p₁ (h2a ▸ h1A)
        · exact hTDisj 2 (by decide) h22
        · exact hTDisj 3 (by decide) h23
        · exact hTDisj 4 (by decide) h24
        · exact hTDisj 5 (by decide) h25
        · exact hTDisj 6 (by decide) h26
        · rcases hR1 with ⟨h1a, _⟩ | ⟨h1a, _⟩ | ⟨h1a, _⟩ | ⟨h1a, _⟩ |
              ⟨h1a, _⟩ | ⟨h1a, _⟩ | ⟨h1a, _⟩ | ⟨h1a, _⟩ | h1A
          · exact hNotAu 0 (by decide) p₂ (h1a ▸ h2A)
          · exact hNotAu 1 (by decide) p₂ (h1a ▸ h2A)
          · exact hNotAu 2 (by decide) p₂ (h1a ▸ h2A)
          · exact hNotAu 3 (by decide) p₂ (h1a ▸ h2A)
          · exact hNotAu 4 (by decide) p₂ (h1a ▸ h2A)
          · exact hNotAu 5 (by decide) p₂ (h1a ▸ h2A)
          · exact hNotAu 6 (by decide) p₂ (h1a ▸ h2A)
          · exact hNotAu 7 (by decide) p₂ (h1a ▸ h2A)
          · exact allocUnder_ne_thread hne h1A h2A) with
    ⟨mem', st, W, D, R, T, hEval, hPost, hw', ho', hW, hD, hR, hT⟩
  have hCnt : (WExpr.reg 2).eval w s.mem s.arrEnv s.env = P := he2
  rw [hCnt] at hPost hw' ho' hW hD hR hT
  let s' : PRAMState := { s with mem := mem', nextArr := s.nextArr + 1 }
  -- Extract per-part `sideOf` and `midOf` via `Classical.choose`
  let sideOf : Fin P → Fin n → Bool := fun p ↦ Classical.choose (hPost p.1 p.2 p.2)
  let midOf : Fin P → Fin n → ℕ :=
    fun p ↦ Classical.choose (Classical.choose_spec (hPost p.1 p.2 p.2))
  have hPartSpec : ∀ p : Fin P,
      let A := activeSet s.mem (s.arrEnv 2) (s.arrEnv 3) partOf p
      (∀ v ∈ A, (st p.1).mem (s.arrEnv 6) v.1 = (sideOf p v).toNat) ∧
      12 * inducedEdgeCount G (A.filter (fun v ↦ sideOf p v = false)) ≤ 5 * inducedEdgeCount G A ∧
      12 * inducedEdgeCount G (A.filter (fun v ↦ sideOf p v = true)) ≤ 5 * inducedEdgeCount G A ∧
      (∀ v ∈ A,
        let ld := s.mem (s.arrEnv 2) v.1
        let rd := s.mem (s.arrEnv 3) v.1
        ld ≤ midOf p v ∧ midOf p v ≤ rd ∧
        (∀ j, ld ≤ j → j < midOf p v →
          ∃ j', ld ≤ j' ∧ j' < rd ∧
            (st p.1).mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j' ∧
            ∃ hu : (st p.1).mem (s.arrEnv 1) j < n,
              sideOf p ⟨(st p.1).mem (s.arrEnv 1) j, hu⟩ = false) ∧
        (∀ j, midOf p v ≤ j → j < rd →
          ∃ j', ld ≤ j' ∧ j' < rd ∧
            (st p.1).mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j' ∧
            ∃ hu : (st p.1).mem (s.arrEnv 1) j < n,
              sideOf p ⟨(st p.1).mem (s.arrEnv 1) j, hu⟩ = true) ∧
        (∀ j', ld ≤ j' → j' < rd →
          ∃ j, ld ≤ j ∧ j < rd ∧ (st p.1).mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j') ∧
        (∀ j₁ j₂, ld ≤ j₁ → j₁ < rd → ld ≤ j₂ → j₂ < rd →
          (st p.1).mem (s.arrEnv 1) j₁ = (st p.1).mem (s.arrEnv 1) j₂ → j₁ = j₂) ∧
        (sideOf p v = false →
          (st p.1).mem (s.arrEnv 2) v.1 = ld ∧ (st p.1).mem (s.arrEnv 3) v.1 = midOf p v) ∧
        (sideOf p v = true →
          (st p.1).mem (s.arrEnv 2) v.1 = midOf p v ∧ (st p.1).mem (s.arrEnv 3) v.1 = rd)) :=
    fun p ↦ Classical.choose_spec (Classical.choose_spec (hPost p.1 p.2 p.2))
  let partOf' : Fin n → Fin (2 * P) := fun v ↦
    if s.mem (s.arrEnv 2) v.1 < s.mem (s.arrEnv 3) v.1 then
      ⟨2 * (partOf v).1 + (sideOf (partOf v) v).toNat, by
        have := (partOf v).isLt; cases sideOf (partOf v) v <;> simp; omega⟩
    else ⟨2 * (partOf v).1, by have := (partOf v).isLt; omega⟩
  -- Memory transfer helpers from `st p` and `s` to `mem'`
  have hPresOther : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid →
      aid ≠ s.arrEnv 1 → aid ≠ s.arrEnv 2 → aid ≠ s.arrEnv 3 →
      aid ≠ s.arrEnv 4 → aid ≠ s.arrEnv 5 → aid ≠ s.arrEnv 6 →
      mem' aid j = s.mem aid j := fun aid j hAu h1 h2 h3 h4 h5 h6 ↦
    ho' aid j fun p _ ht ↦ by
      rcases ht with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | hA
      · exact h1 ha
      · exact h2 ha
      · exact h3 ha
      · exact h4 ha
      · exact h5 ha
      · exact h6 ha
      · exact hAu (AllocUnder.of_parChild hA)
  have hPresAdjOff : ∀ j, mem' (s.arrEnv 10) j = s.mem (s.arrEnv 10) j := fun j ↦
    hPresOther _ j (hFresh 10 (by decide))
      (hDisj 1 (by decide) 10 (by decide) (by omega)).symm
      (hDisj 2 (by decide) 10 (by decide) (by omega)).symm
      (hDisj 3 (by decide) 10 (by decide) (by omega)).symm
      (hDisj 4 (by decide) 10 (by decide) (by omega)).symm
      (hDisj 5 (by decide) 10 (by decide) (by omega)).symm
      (hDisj 6 (by decide) 10 (by decide) (by omega)).symm
  have hMem1In : ∀ (v : Fin n), s.mem (s.arrEnv 2) v.1 < s.mem (s.arrEnv 3) v.1 →
      ∀ j, s.mem (s.arrEnv 2) v.1 ≤ j → j < s.mem (s.arrEnv 3) v.1 →
        mem' (s.arrEnv 1) j = (st (partOf v).1).mem (s.arrEnv 1) j := fun v hv j hj1 hj2 ↦
    hw' (partOf v).1 (partOf v).isLt (s.arrEnv 1) j
      (Or.inl ⟨rfl, v, by simp [Ap, (partOf v).isLt, mem_activeSet, hv], hj1, hj2⟩)
  have hMem1Out : ∀ (v : Fin n) (j : ℕ),
      s.mem (s.arrEnv 10) v.1 ≤ j → j < s.mem (s.arrEnv 10) (v.1 + 1) →
      (j < s.mem (s.arrEnv 2) v.1 ∨ s.mem (s.arrEnv 3) v.1 ≤ j) →
      mem' (s.arrEnv 1) j = s.mem (s.arrEnv 1) j := fun v j hj1 hj2 hout ↦
    ho' (s.arrEnv 1) j fun p _ ht ↦ by
      rcases ht with ⟨_, u, _, hu1, hu2⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | hA
      · by_cases hEq : u = v
        · subst hEq; omega
        · have hdb := hInv.del_bounds u
          exact hInv.csr.slice_disjoint hEq
            (le_trans hdb.1 hu1) (lt_of_lt_of_le hu2 hdb.2.2) hj1 hj2
      · exact hDisj8 2 (by decide) 1 (by decide) (by omega) ha.symm
      · exact hDisj8 3 (by decide) 1 (by decide) (by omega) ha.symm
      · exact hDisj8 4 (by decide) 1 (by decide) (by omega) ha.symm
      · exact hDisj8 5 (by decide) 1 (by decide) (by omega) ha.symm
      · exact hDisj8 6 (by decide) 1 (by decide) (by omega) ha.symm
      · exact hNotAu 1 (by decide) p hA
  have hMemAct : ∀ (v : Fin n), s.mem (s.arrEnv 2) v.1 < s.mem (s.arrEnv 3) v.1 →
      mem' (s.arrEnv 2) v.1 = (st (partOf v).1).mem (s.arrEnv 2) v.1 ∧
      mem' (s.arrEnv 3) v.1 = (st (partOf v).1).mem (s.arrEnv 3) v.1 ∧
      mem' (s.arrEnv 6) v.1 = (st (partOf v).1).mem (s.arrEnv 6) v.1 := fun v hv ↦
    ⟨hw' (partOf v).1 (partOf v).isLt (s.arrEnv 2) v.1
        (Or.inr (Or.inl ⟨rfl, v, by simp [Ap, (partOf v).isLt, mem_activeSet, hv], rfl⟩)),
     hw' (partOf v).1 (partOf v).isLt (s.arrEnv 3) v.1
        (Or.inr (Or.inr (Or.inl ⟨rfl, v, by simp [Ap, (partOf v).isLt, mem_activeSet, hv], rfl⟩))),
     hw' (partOf v).1 (partOf v).isLt (s.arrEnv 6) v.1
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, v, by simp [Ap, (partOf v).isLt, mem_activeSet, hv], rfl⟩))))))⟩
  have hMemIso : ∀ (v : Fin n), s.mem (s.arrEnv 2) v.1 = s.mem (s.arrEnv 3) v.1 →
      mem' (s.arrEnv 2) v.1 = s.mem (s.arrEnv 2) v.1 ∧
      mem' (s.arrEnv 3) v.1 = s.mem (s.arrEnv 3) v.1 := fun v hv ↦ by
    have hNotT : ∀ reg ∈ [2, 3], ∀ p < P, ¬ Tb p (s.arrEnv reg, v.1) := fun reg hreg p hp ht ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases ht with ⟨ha, _⟩ | ⟨_, u, hu, huv⟩ | ⟨_, u, hu, huv⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | hA
      · rcases hreg with rfl | rfl <;> exact hDisj8 1 (by decide) _ (by decide) (by omega) ha.symm
      · have hEq : u = v := Fin.ext huv.symm
        subst hEq; simp only [Ap, hp, dite_true, mem_activeSet] at hu; omega
      · have hEq : u = v := Fin.ext huv.symm
        subst hEq; simp only [Ap, hp, dite_true, mem_activeSet] at hu; omega
      · rcases hreg with rfl | rfl <;> exact hDisj8 4 (by decide) _ (by decide) (by omega) ha.symm
      · rcases hreg with rfl | rfl <;> exact hDisj8 5 (by decide) _ (by decide) (by omega) ha.symm
      · rcases hreg with rfl | rfl <;> exact hDisj8 6 (by decide) _ (by decide) (by omega) ha.symm
      · rcases hreg with rfl | rfl <;> exact hNotAu _ (by decide) p hA
    exact ⟨ho' _ _ (hNotT 2 (by decide)), ho' _ _ (hNotT 3 (by decide))⟩
  -- Prove `OrderedAdjInv` for `(mem', partOf')`
  have hPartDiv : ∀ v : Fin n, (partOf' v).1 / 2 = (partOf v).1 := fun v ↦ by
    dsimp only [partOf']
    split_ifs
    · cases sideOf (partOf v) v <;> simp; omega
    · simp
  have hOrdInv : OrderedAdjInv G w mem' (s.arrEnv 10) (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)
      (2 * P) partOf' := by
    have hCSR' : CSRGraph G w mem' (s.arrEnv 10) (s.arrEnv 1) := by
      refine ⟨by rw [hPresAdjOff]; exact hInv.csr.off_zero,
        fun v ↦ by rw [hPresAdjOff, hPresAdjOff]; exact hInv.csr.off_succ v,
        by rw [hPresAdjOff]; exact hInv.csr.total_lt, hInv.csr.n_lt,
        fun v j hj1 hj2 ↦ by
          rw [hPresAdjOff] at hj1 hj2
          have hdb := hInv.del_bounds v
          by_cases hIn : s.mem (s.arrEnv 2) v.1 ≤ j ∧ j < s.mem (s.arrEnv 3) v.1
          · have hvAct : s.mem (s.arrEnv 2) v.1 < s.mem (s.arrEnv 3) v.1 := by omega
            have hvA : v ∈ activeSet s.mem (s.arrEnv 2) (s.arrEnv 3) partOf (partOf v) :=
              mem_activeSet.mpr ⟨rfl, hvAct⟩
            have hM := (hPartSpec (partOf v)).2.2.2 v hvA
            rw [hMem1In v hvAct j hIn.1 hIn.2]
            by_cases hLt : j < midOf (partOf v) v
            · rcases hM.2.2.1 j hIn.1 hLt with ⟨j', h1', h2', hEq, _⟩
              rw [hEq]
              exact hInv.csr.adj_mem v j' (le_trans hdb.1 h1') (lt_of_lt_of_le h2' hdb.2.2)
            · rcases hM.2.2.2.1 j (by omega) hIn.2 with ⟨j', h1', h2', hEq, _⟩
              rw [hEq]
              exact hInv.csr.adj_mem v j' (le_trans hdb.1 h1') (lt_of_lt_of_le h2' hdb.2.2)
          · rw [hMem1Out v j hj1 hj2 (by omega)]
            exact hInv.csr.adj_mem v j hj1 hj2,
        fun v j₁ j₂ h1 h2 h3 h4 hEq ↦ by
          rw [hPresAdjOff] at h1 h2 h3 h4
          have hdb := hInv.del_bounds v
          have hMap : ∀ j, s.mem (s.arrEnv 10) v.1 ≤ j → j < s.mem (s.arrEnv 10) (v.1 + 1) →
              ∃ j', s.mem (s.arrEnv 10) v.1 ≤ j' ∧ j' < s.mem (s.arrEnv 10) (v.1 + 1) ∧
                mem' (s.arrEnv 1) j = s.mem (s.arrEnv 1) j' ∧
                ((s.mem (s.arrEnv 2) v.1 ≤ j ∧ j < s.mem (s.arrEnv 3) v.1) ↔
                  (s.mem (s.arrEnv 2) v.1 ≤ j' ∧ j' < s.mem (s.arrEnv 3) v.1)) := by
            intro j a1 a2
            by_cases hIn : s.mem (s.arrEnv 2) v.1 ≤ j ∧ j < s.mem (s.arrEnv 3) v.1
            · have hvAct : s.mem (s.arrEnv 2) v.1 < s.mem (s.arrEnv 3) v.1 := by omega
              have hvA : v ∈ activeSet s.mem (s.arrEnv 2) (s.arrEnv 3) partOf (partOf v) :=
                mem_activeSet.mpr ⟨rfl, hvAct⟩
              have hM := (hPartSpec (partOf v)).2.2.2 v hvA
              rw [hMem1In v hvAct j hIn.1 hIn.2]
              by_cases hLt : j < midOf (partOf v) v
              · rcases hM.2.2.1 j hIn.1 hLt with ⟨j', b1, b2, b3, _⟩
                exact ⟨j', le_trans hdb.1 b1, lt_of_lt_of_le b2 hdb.2.2, b3, by simp [hIn, b1, b2]⟩
              · rcases hM.2.2.2.1 j (by omega) hIn.2 with ⟨j', b1, b2, b3, _⟩
                exact ⟨j', le_trans hdb.1 b1, lt_of_lt_of_le b2 hdb.2.2, b3, by simp [hIn, b1, b2]⟩
            · exact ⟨j, a1, a2, hMem1Out v j a1 a2 (by omega), Iff.rfl⟩
          by_cases hIn1 : s.mem (s.arrEnv 2) v.1 ≤ j₁ ∧ j₁ < s.mem (s.arrEnv 3) v.1 <;>
            by_cases hIn2 : s.mem (s.arrEnv 2) v.1 ≤ j₂ ∧ j₂ < s.mem (s.arrEnv 3) v.1
          · have hvAct : s.mem (s.arrEnv 2) v.1 < s.mem (s.arrEnv 3) v.1 := by omega
            have hvA : v ∈ activeSet s.mem (s.arrEnv 2) (s.arrEnv 3) partOf (partOf v) :=
              mem_activeSet.mpr ⟨rfl, hvAct⟩
            rw [hMem1In v hvAct j₁ hIn1.1 hIn1.2, hMem1In v hvAct j₂ hIn2.1 hIn2.2] at hEq
            exact (hPartSpec (partOf v)).2.2.2 v hvA |>.2.2.2.2.2.1
              j₁ j₂ hIn1.1 hIn1.2 hIn2.1 hIn2.2 hEq
          · rcases hMap j₁ h1 h2 with ⟨j₁', a1, a2, a3, a4⟩
            rcases hMap j₂ h3 h4 with ⟨j₂', b1, b2, b3, b4⟩
            have hJeq := hInv.csr.adj_nodup v j₁' j₂' a1 a2 b1 b2 (a3.symm.trans (hEq.trans b3))
            subst hJeq; exact absurd (b4.mpr (a4.mp hIn1)) hIn2
          · rcases hMap j₁ h1 h2 with ⟨j₁', a1, a2, a3, a4⟩
            rcases hMap j₂ h3 h4 with ⟨j₂', b1, b2, b3, b4⟩
            have hJeq := hInv.csr.adj_nodup v j₁' j₂' a1 a2 b1 b2 (a3.symm.trans (hEq.trans b3))
            subst hJeq; exact absurd (a4.mpr (b4.mp hIn2)) hIn1
          · rw [hMem1Out v j₁ h1 h2 (by omega), hMem1Out v j₂ h3 h4 (by omega)] at hEq
            exact hInv.csr.adj_nodup v j₁ j₂ h1 h2 h3 h4 hEq⟩
    have hDelB' : ∀ v : Fin n,
        mem' (s.arrEnv 10) v.1 ≤ mem' (s.arrEnv 2) v.1 ∧
        mem' (s.arrEnv 2) v.1 ≤ mem' (s.arrEnv 3) v.1 ∧
        mem' (s.arrEnv 3) v.1 ≤ mem' (s.arrEnv 10) (v.1 + 1) := by
      intro v
      rw [hPresAdjOff, hPresAdjOff]
      have hdb := hInv.del_bounds v
      by_cases hvAct : s.mem (s.arrEnv 2) v.1 < s.mem (s.arrEnv 3) v.1
      · have hvA : v ∈ activeSet s.mem (s.arrEnv 2) (s.arrEnv 3) partOf (partOf v) :=
          mem_activeSet.mpr ⟨rfl, hvAct⟩
        have hM := (hPartSpec (partOf v)).2.2.2 v hvA
        have hMA := hMemAct v hvAct
        rw [hMA.1, hMA.2.1]
        cases hS : sideOf (partOf v) v
        · have hD := hM.2.2.2.2.2.2.1 hS; omega
        · have hD := hM.2.2.2.2.2.2.2 hS; omega
      · have hEq : s.mem (s.arrEnv 2) v.1 = s.mem (s.arrEnv 3) v.1 := by omega
        have hMI := hMemIso v hEq
        rw [hMI.1, hMI.2]; exact hdb
    -- Helper: for any internal old slot `j'` of active `v`, `s.mem 1 j'` is active in `partOf v`
    have hNbrAct : ∀ (v : Fin n) (j' : ℕ),
        s.mem (s.arrEnv 2) v.1 ≤ j' → j' < s.mem (s.arrEnv 3) v.1 →
        ∃ hu : s.mem (s.arrEnv 1) j' < n,
          let u : Fin n := ⟨s.mem (s.arrEnv 1) j', hu⟩
          partOf u = partOf v ∧ s.mem (s.arrEnv 2) u.1 < s.mem (s.arrEnv 3) u.1 := by
      intro v j' h1 h2
      have hdb := hInv.del_bounds v
      have hM := hInv.csr.adj_mem v j' (le_trans hdb.1 h1) (lt_of_lt_of_le h2 hdb.2.2)
      rcases hInv.internal_ordered v j' h1 h2 with ⟨hu, hpEq⟩
      have hAdj : G.Adj v ⟨s.mem (s.arrEnv 1) j', hu⟩ := hM.2
      have hA := (hInv.adj_mem_activeSet rfl hpEq hAdj).2.1
      exact ⟨hu, hpEq, (mem_activeSet.mp hA).2⟩
    refine ⟨hCSR', hDelB', ?_, ?_, ?_⟩
    · -- `left_ordered`
      intro v j hj1 hj2
      rw [hPresAdjOff] at hj1
      have hdb := hInv.del_bounds v
      by_cases hOldL : j < s.mem (s.arrEnv 2) v.1
      · rw [hMem1Out v j hj1 (lt_of_lt_of_le (lt_of_lt_of_le hOldL hdb.2.1) hdb.2.2) (Or.inl hOldL)]
        rcases hInv.left_ordered v j hj1 hOldL with ⟨hu, hltP⟩
        refine ⟨hu, ?_⟩
        have h1 := hPartDiv ⟨s.mem (s.arrEnv 1) j, hu⟩
        have h2 := hPartDiv v
        have hltVal : (partOf ⟨s.mem (s.arrEnv 1) j, hu⟩).1 < (partOf v).1 := hltP
        exact Fin.lt_def.mpr (by omega)
      · have hvAct : s.mem (s.arrEnv 2) v.1 < s.mem (s.arrEnv 3) v.1 := by
          by_contra hNo
          have hEq : s.mem (s.arrEnv 2) v.1 = s.mem (s.arrEnv 3) v.1 := by omega
          rw [(hMemIso v hEq).1] at hj2; omega
        have hvA : v ∈ activeSet s.mem (s.arrEnv 2) (s.arrEnv 3) partOf (partOf v) :=
          mem_activeSet.mpr ⟨rfl, hvAct⟩
        have hM := (hPartSpec (partOf v)).2.2.2 v hvA
        have hMA := hMemAct v hvAct
        rw [hMA.1] at hj2
        cases hSv : sideOf (partOf v) v
        · have hD := hM.2.2.2.2.2.2.1 hSv; omega
        · have hD := hM.2.2.2.2.2.2.2 hSv
          have hjMid : j < midOf (partOf v) v := by omega
          rw [hMem1In v hvAct j (by omega) (by omega)]
          rcases hM.2.2.1 j (by omega) hjMid with ⟨j', a1, a2, a3, hu, hSu⟩
          rcases hNbrAct v j' a1 a2 with ⟨hu', hpU, huAct⟩
          refine ⟨hu, ?_⟩
          have huEq : (⟨(st (partOf v).1).mem (s.arrEnv 1) j, hu⟩ : Fin n) =
              ⟨s.mem (s.arrEnv 1) j', hu'⟩ := Fin.ext a3
          have hpU' : partOf ⟨(st (partOf v).1).mem (s.arrEnv 1) j, hu⟩ = partOf v := huEq ▸ hpU
          have huAct' : s.mem (s.arrEnv 2) ((st (partOf v).1).mem (s.arrEnv 1) j) <
              s.mem (s.arrEnv 3) ((st (partOf v).1).mem (s.arrEnv 1) j) := a3 ▸ huAct
          simp only [partOf', huAct', hvAct, ite_true, Fin.lt_def, hpU', hSu, hSv,
            Bool.toNat_false, Bool.toNat_true]
          omega
    · -- `internal_ordered`
      intro v j hj1 hj2
      have hdb := hInv.del_bounds v
      have hvAct : s.mem (s.arrEnv 2) v.1 < s.mem (s.arrEnv 3) v.1 := by
        by_contra hNo
        have hEq : s.mem (s.arrEnv 2) v.1 = s.mem (s.arrEnv 3) v.1 := by omega
        have hMI := hMemIso v hEq
        rw [hMI.1] at hj1; rw [hMI.2] at hj2; omega
      have hvA : v ∈ activeSet s.mem (s.arrEnv 2) (s.arrEnv 3) partOf (partOf v) :=
        mem_activeSet.mpr ⟨rfl, hvAct⟩
      have hM := (hPartSpec (partOf v)).2.2.2 v hvA
      have hMA := hMemAct v hvAct
      rw [hMA.1] at hj1; rw [hMA.2.1] at hj2
      cases hSv : sideOf (partOf v) v
      · have hD := hM.2.2.2.2.2.2.1 hSv
        rw [hMem1In v hvAct j (by omega) (by omega)]
        rcases hM.2.2.1 j (by omega) (by omega) with ⟨j', a1, a2, a3, hu, hSu⟩
        rcases hNbrAct v j' a1 a2 with ⟨hu', hpU, huAct⟩
        refine ⟨hu, Fin.ext ?_⟩
        have huEq : (⟨(st (partOf v).1).mem (s.arrEnv 1) j, hu⟩ : Fin n) =
            ⟨s.mem (s.arrEnv 1) j', hu'⟩ := Fin.ext a3
        have hpU' : partOf ⟨(st (partOf v).1).mem (s.arrEnv 1) j, hu⟩ = partOf v := huEq ▸ hpU
        have huAct' : s.mem (s.arrEnv 2) ((st (partOf v).1).mem (s.arrEnv 1) j) <
            s.mem (s.arrEnv 3) ((st (partOf v).1).mem (s.arrEnv 1) j) := a3 ▸ huAct
        simp [partOf', huAct', hvAct, hpU', hSu, hSv]
      · have hD := hM.2.2.2.2.2.2.2 hSv
        rw [hMem1In v hvAct j (by omega) (by omega)]
        rcases hM.2.2.2.1 j (by omega) (by omega) with ⟨j', a1, a2, a3, hu, hSu⟩
        rcases hNbrAct v j' a1 a2 with ⟨hu', hpU, huAct⟩
        refine ⟨hu, Fin.ext ?_⟩
        have huEq : (⟨(st (partOf v).1).mem (s.arrEnv 1) j, hu⟩ : Fin n) =
            ⟨s.mem (s.arrEnv 1) j', hu'⟩ := Fin.ext a3
        have hpU' : partOf ⟨(st (partOf v).1).mem (s.arrEnv 1) j, hu⟩ = partOf v := huEq ▸ hpU
        have huAct' : s.mem (s.arrEnv 2) ((st (partOf v).1).mem (s.arrEnv 1) j) <
            s.mem (s.arrEnv 3) ((st (partOf v).1).mem (s.arrEnv 1) j) := a3 ▸ huAct
        simp [partOf', huAct', hvAct, hpU', hSu, hSv]
    · -- `right_ordered`
      intro v j hj1 hj2
      rw [hPresAdjOff] at hj2
      have hdb := hInv.del_bounds v
      by_cases hOldR : s.mem (s.arrEnv 3) v.1 ≤ j
      · rw [hMem1Out v j (le_trans (le_trans hdb.1 hdb.2.1) hOldR) hj2 (Or.inr hOldR)]
        rcases hInv.right_ordered v j hOldR hj2 with ⟨hu, hgtP⟩
        refine ⟨hu, ?_⟩
        have h1 := hPartDiv ⟨s.mem (s.arrEnv 1) j, hu⟩
        have h2 := hPartDiv v
        have hgtVal : (partOf v).1 < (partOf ⟨s.mem (s.arrEnv 1) j, hu⟩).1 := hgtP
        exact Fin.lt_def.mpr (by omega)
      · have hvAct : s.mem (s.arrEnv 2) v.1 < s.mem (s.arrEnv 3) v.1 := by
          by_contra hNo
          have hEq : s.mem (s.arrEnv 2) v.1 = s.mem (s.arrEnv 3) v.1 := by omega
          rw [(hMemIso v hEq).2] at hj1; omega
        have hvA : v ∈ activeSet s.mem (s.arrEnv 2) (s.arrEnv 3) partOf (partOf v) :=
          mem_activeSet.mpr ⟨rfl, hvAct⟩
        have hM := (hPartSpec (partOf v)).2.2.2 v hvA
        have hMA := hMemAct v hvAct
        rw [hMA.2.1] at hj1
        cases hSv : sideOf (partOf v) v
        · have hD := hM.2.2.2.2.2.2.1 hSv
          rw [hMem1In v hvAct j (by omega) (by omega)]
          rcases hM.2.2.2.1 j (by omega) (by omega) with ⟨j', a1, a2, a3, hu, hSu⟩
          rcases hNbrAct v j' a1 a2 with ⟨hu', hpU, huAct⟩
          refine ⟨hu, ?_⟩
          have huEq : (⟨(st (partOf v).1).mem (s.arrEnv 1) j, hu⟩ : Fin n) =
              ⟨s.mem (s.arrEnv 1) j', hu'⟩ := Fin.ext a3
          have hpU' : partOf ⟨(st (partOf v).1).mem (s.arrEnv 1) j, hu⟩ = partOf v := huEq ▸ hpU
          have huAct' : s.mem (s.arrEnv 2) ((st (partOf v).1).mem (s.arrEnv 1) j) <
              s.mem (s.arrEnv 3) ((st (partOf v).1).mem (s.arrEnv 1) j) := a3 ▸ huAct
          simp only [partOf', huAct', hvAct, ite_true, Fin.lt_def, hpU', hSu, hSv,
            Bool.toNat_false, Bool.toNat_true]
          omega
        · have hD := hM.2.2.2.2.2.2.2 hSv; omega
  -- Edge decay `6 * M' ≤ 5 * M`
  have hDecay : 6 * (∑ c : Fin (2 * P), inducedEdgeCount G (partSet partOf' c)) ≤ 5 * M := by
    have hPairSum : ∑ c : Fin (2 * P), inducedEdgeCount G (partSet partOf' c) =
        ∑ p : Fin P,
          (inducedEdgeCount G (partSet partOf' ⟨2 * p.1, by omega⟩) +
           inducedEdgeCount G (partSet partOf' ⟨2 * p.1 + 1, by omega⟩)) := by
      rw [Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
      have hSplit : ∀ (g : ℕ → ℕ) (k : ℕ),
          ∑ c ∈ Finset.range (2 * k), g c = ∑ p ∈ Finset.range k, (g (2 * p) + g (2 * p + 1)) := by
        intro g k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
      rw [hSplit]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpP := Finset.mem_range.mp hp
      simp [hpP, show 2 * p < 2 * P by omega, show 2 * p + 1 < 2 * P by omega]
    rw [hPairSum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    set A := activeSet s.mem (s.arrEnv 2) (s.arrEnv 3) partOf p
    have hB := hPartSpec p
    -- Edges in child `2p` equal edges in `A.filter (sideOf p = false)` (isolated have no edges)
    have hE0 : inducedEdgeCount G (partSet partOf' ⟨2 * p.1, by omega⟩) =
        inducedEdgeCount G (A.filter (fun v ↦ sideOf p v = false)) := by
      have h2L := two_mul_inducedEdgeCount G (partSet partOf' ⟨2 * p.1, by omega⟩)
      have h2R := two_mul_inducedEdgeCount G (A.filter (fun v ↦ sideOf p v = false))
      have hSub : A.filter (fun v ↦ sideOf p v = false) ⊆ partSet partOf' ⟨2 * p.1, by omega⟩ := by
        intro v hv
        rw [Finset.mem_filter, mem_activeSet] at hv
        rw [mem_partSet]; apply Fin.ext
        simp [partOf', hv.1.1, hv.1.2, hv.2]
      have hSum : ∑ v ∈ partSet partOf' ⟨2 * p.1, by omega⟩,
            inducedDeg G (partSet partOf' ⟨2 * p.1, by omega⟩) v =
          ∑ v ∈ A.filter (fun v ↦ sideOf p v = false),
            inducedDeg G (A.filter (fun v ↦ sideOf p v = false)) v := by
        rw [← Finset.sum_subset hSub]
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [inducedDeg_eq_card_filter, inducedDeg_eq_card_filter]
          congr 1; ext u
          simp only [Finset.mem_filter, mem_partSet]
          constructor
          · rintro ⟨huP', hadj⟩
            have hvA := (Finset.mem_filter.mp hv).1
            have huP : partOf u = p := Fin.ext (by
              have := hPartDiv u; rw [huP'] at this; simp at this; omega)
            have huAct :=
              (mem_activeSet.mp (hInv.adj_mem_activeSet (mem_activeSet.mp hvA).1 huP hadj).2.1).2
            have hSu : sideOf p u = false := by
              have hVal := congrArg Fin.val huP'
              simp only [partOf', huAct, ite_true, huP] at hVal
              cases hS : sideOf p u
              · rfl
              · rw [hS] at hVal; simp only [Bool.toNat_true] at hVal; omega
            exact ⟨⟨mem_activeSet.mpr ⟨huP, huAct⟩, hSu⟩, hadj⟩
          · rintro ⟨⟨huA, hSu⟩, hadj⟩
            rcases mem_activeSet.mp huA with ⟨huP, huAct⟩
            exact ⟨Fin.ext (by simp [partOf', huAct, huP, hSu]), hadj⟩
        · intro v hvP' hvNot
          rw [inducedDeg_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u huP' hadj
          have hvP : partOf v = p := Fin.ext (by
            have := hPartDiv v; rw [mem_partSet.mp hvP'] at this; simp at this; omega)
          have huP : partOf u = p := Fin.ext (by
            have := hPartDiv u; rw [mem_partSet.mp huP'] at this; simp at this; omega)
          have hvAct := (mem_activeSet.mp (hInv.adj_mem_activeSet hvP huP hadj).1).2
          have hSv : sideOf p v = false := by
            have hVal := congrArg Fin.val (mem_partSet.mp hvP')
            simp only [partOf', hvAct, ite_true, hvP] at hVal
            cases hS : sideOf p v
            · rfl
            · rw [hS] at hVal; simp only [Bool.toNat_true] at hVal; omega
          exact hvNot (Finset.mem_filter.mpr ⟨mem_activeSet.mpr ⟨hvP, hvAct⟩, hSv⟩)
      omega
    have hE1 : partSet partOf' ⟨2 * p.1 + 1, by omega⟩ = A.filter (fun v ↦ sideOf p v = true) := by
      ext v
      simp only [mem_partSet, Finset.mem_filter, Fin.ext_iff, partOf']
      split_ifs with hvAct
      · constructor
        · intro hVal
          have hpV : partOf v = p := Fin.ext (by
            cases hS : sideOf (partOf v) v <;> simp [hS] at hVal <;> omega)
          subst hpV
          refine ⟨mem_activeSet.mpr ⟨rfl, hvAct⟩, ?_⟩
          cases hS : sideOf (partOf v) v <;> simp [hS] at hVal ⊢
        · rintro ⟨hvA, hSt⟩
          rcases mem_activeSet.mp hvA with ⟨rfl, _⟩
          simp [hSt]
      · constructor
        · intro hVal; simp at hVal; omega
        · rintro ⟨hvA, _⟩
          exact absurd (mem_activeSet.mp hvA).2 hvAct
    rw [hE0, hE1, hInv.inducedEdgeCount_eq_active p]
    have h1 : 12 * inducedEdgeCount G (A.filter (fun v ↦ sideOf p v = false)) ≤
        5 * inducedEdgeCount G A := hB.2.1
    have h2 : 12 * inducedEdgeCount G (A.filter (fun v ↦ sideOf p v = true)) ≤
        5 * inducedEdgeCount G A := hB.2.2.1
    change 6 * (inducedEdgeCount G (A.filter (fun v ↦ sideOf p v = false)) +
        inducedEdgeCount G (A.filter (fun v ↦ sideOf p v = true))) ≤
      5 * inducedEdgeCount G A
    omega
  -- Work and depth arithmetic
  have hSumW : ∑ p ∈ Finset.range P, 1150000 * (mp p + 1) = 1150000 * (M + P) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
    have hMSum : ∑ p ∈ Finset.range P, mp p = M := by
      rw [show M = ∑ p : Fin P, inducedEdgeCount G (partSet partOf p) from rfl,
        Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpP := Finset.mem_range.mp hp
      simp only [mp, Ap, hpP, dite_true]
      exact (hInv.inducedEdgeCount_eq_active ⟨p, hpP⟩).symm
    rw [hMSum]
  have hSupD : (Finset.range P).sup
      (fun _ ↦ 14000 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1)) ≤
      14000 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1) :=
    Finset.sup_le fun _ _ ↦ le_refl _
  have hDPos : 1 ≤ (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  refine ⟨s', W, D, R, T, partOf', hEval, rfl, rfl, rfl, rfl, hPresOther, hOrdInv, hPartDiv,
    fun v hv ↦ ⟨by simp [partOf', hv], by
      have hMI := hMemIso v hv; change mem' (s.arrEnv 2) v.1 = mem' (s.arrEnv 3) v.1
      rw [hMI.1, hMI.2, hv]⟩,
    fun v hv ↦ by
      have hvA : v ∈ activeSet s.mem (s.arrEnv 2) (s.arrEnv 3) partOf (partOf v) :=
        mem_activeSet.mpr ⟨rfl, hv⟩
      have hS := (hMemAct v hv).2.2.trans ((hPartSpec (partOf v)).1 v hvA)
      change mem' (s.arrEnv 6) v.1 = (partOf' v).1 % 2 ∧
        (partOf' v).1 = 2 * (partOf v).1 + mem' (s.arrEnv 6) v.1
      rw [hS]
      simp only [partOf', hv, ite_true]
      cases sideOf (partOf v) v <;> simp,
    hDecay,
    by rw [hSumW] at hW; simp at hW; omega,
    by
      have hD' : D ≤ 2 + 14000 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1) := by
        simp at hD; omega
      have h100 : 2 ≤ 100 * ((Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1)) := by omega
      change D ≤ 14100 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1)
      linarith⟩

/-! ### Reusable Vertex-Classification & Exclusive Prefix-Sum Primitive (`aggFlagPrefixProg`) -/

/-- Classifies each active vertex `v = actData[idx]` (`idx < N_act`) by
`sideArr[v] = wantSide ∧ (leftDel[v] < rightDel[v] ↔ wantAct = 1)` into a `{0, 1}` flag array
(`arr 0`) and computes its exclusive prefix sum (`arr 1`, total count in `env 0`).
Inputs: `env 0 = N_act`, `arr 0 = actData`, `arr 1 = leftDel`, `arr 2 = rightDel`,
`arr 3 = sideArr`. -/
def aggFlagPrefixProg (wantSide wantAct : ℕ) : PRAMProg :=
  .seq (.allocFill 4 15 (.reg 0)
    (.mul
      (.eq (.load 3 (.load 0 (.reg 15))) (.const wantSide))
      (.eq (.lt (.load 1 (.load 0 (.reg 15))) (.load 2 (.load 0 (.reg 15)))) (.const wantAct)))) <|
  .seq (.call [.reg 0] [4] [0] [1] prefixSumProg) <|
  .copyArrReg 0 4

/-- Exact specification of `aggFlagPrefixProg`: returns fresh `{0, 1}` flag array `arr 0` and its
exclusive prefix sum `arr 1` (`env 0 = total`) in `O(N_act + 1)` work and `O(log N_act + 1)` depth
on a CREW PRAM. -/
theorem eval_aggFlagPrefixProg {w n N_act wantSide wantAct : ℕ} {s : PRAMState}
    (hw : 4 ≤ w) (hws : wantSide ≤ 1) (hwa : wantAct ≤ 1)
    (hBound : 8 * (n + N_act + 2) < 2 ^ w)
    (he0 : s.env 0 = N_act)
    (hActLt : ∀ idx < N_act, s.mem (s.arrEnv 0) idx < n)
    (hDelFit : ∀ idx < N_act,
      s.mem (s.arrEnv 1) (s.mem (s.arrEnv 0) idx) < 2 ^ w ∧
      s.mem (s.arrEnv 2) (s.mem (s.arrEnv 0) idx) < 2 ^ w)
    (hSide01 : ∀ idx < N_act, s.mem (s.arrEnv 3) (s.mem (s.arrEnv 0) idx) ≤ 1) :
    let flgFn : ℕ → ℕ := fun idx ↦
      if s.mem (s.arrEnv 3) (s.mem (s.arrEnv 0) idx) = wantSide ∧
         (if s.mem (s.arrEnv 1) (s.mem (s.arrEnv 0) idx) <
             s.mem (s.arrEnv 2) (s.mem (s.arrEnv 0) idx) then 1 else 0) = wantAct
      then 1 else 0
    ∃ s' W D R T,
      Eval .crew w (aggFlagPrefixProg wantSide wantAct) s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 1) ∧
      ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv 0) ∧
      ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv 1) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      s'.env 0 = ∑ idx ∈ Finset.range N_act, flgFn idx ∧
      (∀ idx < N_act, s'.mem (s'.arrEnv 0) idx = flgFn idx) ∧
      (∀ i ≤ N_act, s'.mem (s'.arrEnv 1) i = ∑ idx ∈ Finset.range i, flgFn idx) ∧
      (∀ p, T p → AllocUnder s.scope s.nextArr p.1) ∧
      W ≤ 400 * (N_act + 1) ∧ D ≤ 200 * (Nat.clog 2 N_act + 1) := by
  intro flgFn
  let flgE : WExpr :=
    .mul
      (.eq (.load 3 (.load 0 (.reg 15))) (.const wantSide))
      (.eq (.lt (.load 1 (.load 0 (.reg 15))) (.load 2 (.load 0 (.reg 15)))) (.const wantAct))
  let a4 : ArrId := s.nextArr :: s.scope
  have hFlgSpec : ∀ idx < N_act,
      flgE.Fits w s.mem s.arrEnv (Function.update s.env 15 idx) ∧
      flgE.eval w s.mem s.arrEnv (Function.update s.env 15 idx) = flgFn idx := by
    intro idx hidx
    have h0Lt := hActLt idx hidx
    have hDF := hDelFit idx hidx
    have hS01 := hSide01 idx hidx
    have hL0F : (WExpr.load 0 (.reg 15)).Fits w s.mem s.arrEnv (Function.update s.env 15 idx) :=
      WExpr.fits_load (WExpr.fits_reg (by simp; omega)) (by simp; omega)
    have hL0Ev : (WExpr.load 0 (.reg 15)).eval w s.mem s.arrEnv (Function.update s.env 15 idx) =
        s.mem (s.arrEnv 0) idx := by simp
    have hL3F : (WExpr.load 3 (.load 0 (.reg 15))).Fits w s.mem s.arrEnv
        (Function.update s.env 15 idx) :=
      WExpr.fits_load hL0F (by rw [hL0Ev]; omega)
    have hL1F : (WExpr.load 1 (.load 0 (.reg 15))).Fits w s.mem s.arrEnv
        (Function.update s.env 15 idx) :=
      WExpr.fits_load hL0F (by rw [hL0Ev]; exact hDF.1)
    have hL2F : (WExpr.load 2 (.load 0 (.reg 15))).Fits w s.mem s.arrEnv
        (Function.update s.env 15 idx) :=
      WExpr.fits_load hL0F (by rw [hL0Ev]; exact hDF.2)
    have hEq1F := WExpr.fits_eq (by omega) hL3F (WExpr.fits_const (c := wantSide) (by omega))
    have hLtF := WExpr.fits_lt (by omega) hL1F hL2F
    have hEq2F := WExpr.fits_eq (by omega) hLtF (WExpr.fits_const (c := wantAct) (by omega))
    have hEq1Ev : (WExpr.eq (.load 3 (.load 0 (.reg 15))) (.const wantSide)).eval w s.mem s.arrEnv
        (Function.update s.env 15 idx) =
        if s.mem (s.arrEnv 3) (s.mem (s.arrEnv 0) idx) = wantSide then 1 else 0 := by
      simp
    have hEq2Ev : (WExpr.eq (.lt (.load 1 (.load 0 (.reg 15))) (.load 2 (.load 0 (.reg 15))))
        (.const wantAct)).eval w s.mem s.arrEnv (Function.update s.env 15 idx) =
        if (if s.mem (s.arrEnv 1) (s.mem (s.arrEnv 0) idx) <
            s.mem (s.arrEnv 2) (s.mem (s.arrEnv 0) idx) then 1 else 0) = wantAct then 1 else 0 := by
      simp
    refine ⟨WExpr.fits_mul hEq1F hEq2F (by
      rw [hEq1Ev, hEq2Ev]; split_ifs <;> omega), ?_⟩
    change (WExpr.eq (.load 3 (.load 0 (.reg 15))) (.const wantSide)).eval _ _ _ _ *
        (WExpr.eq (.lt (.load 1 (.load 0 (.reg 15))) (.load 2 (.load 0 (.reg 15))))
          (.const wantAct)).eval _ _ _ _ = _
    rw [hEq1Ev, hEq2Ev]
    dsimp only [flgFn]
    by_cases h1 : s.mem (s.arrEnv 3) (s.mem (s.arrEnv 0) idx) = wantSide <;>
      by_cases h2 : (if s.mem (s.arrEnv 1) (s.mem (s.arrEnv 0) idx) <
          s.mem (s.arrEnv 2) (s.mem (s.arrEnv 0) idx) then 1 else 0) = wantAct <;>
      simp [h1, h2]
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 4) (var := 15)
      (lenExpr := .reg 0) (initExpr := flgE) (s := s) (WExpr.fits_reg (by rw [he0]; omega))
      (fun idx hidx ↦ by
        have hi : idx < N_act := by simpa [he0] using hidx
        exact ⟨by omega, (hFlgSpec idx hi).1⟩) with ⟨mem1, hE1, hw1, ho1⟩
  let s1 : PRAMState :=
    { s with mem := mem1, arrEnv := Function.update s.arrEnv 4 a4, nextArr := s.nextArr + 1 }
  have hs1_m4 : ∀ idx < N_act, mem1 a4 idx = flgFn idx := fun idx hi ↦ by
    have hw := hw1 idx (by simpa [he0] using hi)
    exact hw.trans (hFlgSpec idx hi).2
  have hSumLe : ∑ idx ∈ Finset.range N_act, flgFn idx ≤ N_act := by
    calc ∑ idx ∈ Finset.range N_act, flgFn idx
        ≤ ∑ _idx ∈ Finset.range N_act, 1 := Finset.sum_le_sum fun idx _ ↦ by
          dsimp only [flgFn]; split_ifs <;> omega
      _ = N_act := by simp
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD i 0
      arrEnv := fun i ↦ s1.arrEnv ([4].getD i 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hsc2_0 : sc2.env 0 = N_act := he0
  have hsc2_a0 : sc2.arrEnv 0 = a4 := by simp [sc2, s1]
  have hSumEq : ∀ i ≤ N_act,
      ∑ idx ∈ Finset.range i, sc2.mem (sc2.arrEnv 0) idx = ∑ idx ∈ Finset.range i, flgFn idx :=
    fun i hi ↦ Finset.sum_congr rfl fun idx hidx ↦ by
      rw [hsc2_a0]; exact hs1_m4 idx (lt_of_lt_of_le (Finset.mem_range.mp hidx) hi)
  rcases eval_prefixSumProg (w := w) (s := sc2) hw (by rw [hsc2_0]; omega)
      (by rw [hsc2_0, hSumEq N_act (le_refl N_act)]; omega) with
    ⟨sb2, W2, D2, R2, T2, hEb2, _, _, hsb2A0, hTb2, _, hTot, hPre, hW2, hD2⟩
  rw [hsc2_0] at hTot hPre hW2 hD2
  have hCall2 : Eval .crew w (.call [.reg 0] [4] [0] [1] prefixSumProg) s1 _ _ _ _ _ :=
    Eval.call (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s1, he0]; omega)) hEb2
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [0] ((List.range 1).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [1] ((List.range 1).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  have hs2_pres : ∀ aid j, ¬ AllocUnder s1.scope s1.nextArr aid → s2.mem aid j = s1.mem aid j :=
    fun aid j hAu ↦ Eval.mem_eq_of_not_writes hEb2 fun hT ↦
      hAu (AllocUnder.of_child (hTb2 aid j hT))
  let s3 : PRAMState := s2.setArr 0 (s2.arrEnv 4)
  have hE3 : Eval .crew w (.copyArrReg 0 4) s2 s3 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 4 s2
  have hs2_a4 : s2.arrEnv 4 = a4 := by simp [s2, s1]
  have hs2_a1 : s2.arrEnv 1 = sb2.arrEnv 0 := by simp [s2]
  have hs1Nx : s1.nextArr = s.nextArr + 1 := rfl
  have hA4Not1 : ¬ AllocUnder s1.scope s1.nextArr a4 := by
    change ¬ AllocUnder s.scope (s.nextArr + 1) (s.nextArr :: s.scope)
    exact not_allocUnder_cons_of_lt (by omega)
  have hCostF : flgE.cost = 15 := rfl
  have hL1 : (WExpr.reg 0).eval w s.mem s.arrEnv s.env = N_act := he0
  refine ⟨s3, _, _, _, _, Eval.seq hE1 (Eval.seq hCall2 hE3),
    rfl, by change s.nextArr < s.nextArr + 2; omega,
    by
      simp only [s3, PRAMState.setArr_arrEnv, Function.update_self, hs2_a4]
      exact AllocUnder.self s.scope s.nextArr,
    by
      simp only [s3, PRAMState.setArr_arrEnv, Function.update_of_ne (by decide : (1 : ℕ) ≠ 0),
          hs2_a1]
      exact AllocUnder.mono (by omega) (AllocUnder.of_child hsb2A0),
    by
      simp only [s3, PRAMState.setArr_arrEnv, PRAMState.setArr_scope, PRAMState.setArr_nextArr,
          Function.update_self, hs2_a4]
      change ¬ AllocUnder s.scope (s.nextArr + 2) (s.nextArr :: s.scope)
      exact not_allocUnder_cons_of_lt (by omega),
    by
      simp only [s3, PRAMState.setArr_arrEnv, PRAMState.setArr_scope, PRAMState.setArr_nextArr,
          Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), hs2_a1]
      change ¬ AllocUnder s.scope ((s.nextArr + 1) + 1) (sb2.arrEnv 0)
      exact not_allocUnder_succ_of_child hsb2A0,
    fun aid j hAu ↦
      (hs2_pres aid j (fun hA ↦ hAu (AllocUnder.mono (by omega) hA))).trans
        (ho1 aid j (Or.inl (AllocUnder.ne_of_not hAu (AllocUnder.self s.scope s.nextArr)))),
    by simp only [s3, PRAMState.setArr_env, s2, writeRegs_cons, writeRegs_nil_left, List.range_one,
        List.map_cons, List.map_nil, Function.update_self, hTot, hSumEq N_act (le_refl N_act)],
    fun idx hi ↦ by
      simp only [s3, PRAMState.setArr_mem, PRAMState.setArr_arrEnv, Function.update_self, hs2_a4]
      exact (hs2_pres a4 idx hA4Not1).trans (hs1_m4 idx hi),
    fun i hi ↦ by
      simp only [s3, PRAMState.setArr_mem, PRAMState.setArr_arrEnv,
          Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), hs2_a1]
      exact (hPre i hi).trans (hSumEq i hi),
    fun p hp ↦ by
      rcases hp with h1 | h2 | h3
      · rw [h1.1]; exact AllocUnder.self s.scope s.nextArr
      · exact AllocUnder.mono (by omega) (AllocUnder.of_child (hTb2 p.1 p.2 h2))
      · exact False.elim h3,
    by
      rw [hL1, hCostF]
      simp; omega,
    by
      rw [hCostF]
      simp; omega⟩

end Papers.arxiv_2608_08296
