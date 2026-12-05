module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Battini, Marko Milenković, "ETH
   Flippers Approach to Parallel Reconfiguration of Triangulations: SAT formulation and
   Heuristics", arXiv:2603.22456, https://arxiv.org/abs/2603.22456. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22456.FacialTriangles
public import Papers.arxiv_2603_22456.XorSAT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4: Reverse Reachability Pruning and Literal Clause (5) Counterexample

Formalizes the center-side reverse reachability pruning (`main.tex:239-241, 316, 334, 344-350`) and
the 6-point general-position Case-1 counterexample (`main.tex:332`) to the literal Section 4
Clause (5) without the empty-triangle hypothesis.

## Main definitions

* `Papers.arxiv_2603_22456.mayBeInCenter`, `Papers.arxiv_2603_22456.centerReachSet`,
  `Papers.arxiv_2603_22456.minDistFromCenter`.
* `Papers.arxiv_2603_22456.nonXorCexPts`, `Papers.arxiv_2603_22456.nonXorCexTri`.

## Main results

* `Papers.arxiv_2603_22456.minDistFromCenter_le_of_parallelFlipReach`.
* `Papers.arxiv_2603_22456.flip_blocking_sound`.
* `Papers.arxiv_2603_22456.literalClause5_counterexample`.
-/

public section

namespace Papers.arxiv_2603_22456

open Finset Set

/-! ### Reverse reachability pruning from the center (`main.tex:239-241, 344-350`) -/

/-- Edges that may appear in a common center triangulation at distances `d`: edges reachable within
`d i` BFS steps from every input triangulation `T i` (`main.tex:239`). -/
noncomputable def mayBeInCenter {P : Finset Point2D} {m : ℕ}
    (T : Fin m → Triangulation P) (d : Fin m → ℕ) : Finset (Sym2 P) :=
  let _ := Classical.decPred (fun e : Sym2 P ↦ ∀ i : Fin m, e ∈ edgeReachSet P (T i) (d i))
  Finset.univ.filter fun e ↦ ∀ i : Fin m, e ∈ edgeReachSet P (T i) (d i)

theorem mem_mayBeInCenter {P : Finset Point2D} {m : ℕ}
    {T : Fin m → Triangulation P} {d : Fin m → ℕ} {e : Sym2 P} :
    e ∈ mayBeInCenter T d ↔ ∀ i : Fin m, e ∈ edgeReachSet P (T i) (d i) := by
  classical
  simp [mayBeInCenter]

/-- Iterative BFS expansion backward from `mayBeInCenter T d` (`main.tex:349`). -/
noncomputable def centerReachSet {P : Finset Point2D} {m : ℕ}
    (T : Fin m → Triangulation P) (d : Fin m → ℕ) : ℕ → Finset (Sym2 P)
  | 0 => mayBeInCenter T d
  | s + 1 => edgeReachStep P (centerReachSet T d s)

theorem centerReachSet_mono {P : Finset Point2D} {m : ℕ}
    (T : Fin m → Triangulation P) (d : Fin m → ℕ) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    centerReachSet T d s₁ ⊆ centerReachSet T d s₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih => exact (ih (Nat.le_add_right s₁ k)).trans (subset_edgeReachStep P _)

/-- `minDistanceFromCenter[e]` (`main.tex:240, 349`): minimum BFS distance from `mayBeInCenter T d`
to edge `e` (`⊤` if never reached). -/
noncomputable def minDistFromCenter {P : Finset Point2D} {m : ℕ}
    (T : Fin m → Triangulation P) (d : Fin m → ℕ) (e : Sym2 P) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ s : ℕ, n = (s : ℕ∞) ∧ e ∈ centerReachSet T d s}

theorem minDistFromCenter_le_iff {P : Finset Point2D} {m : ℕ}
    {T : Fin m → Triangulation P} {d : Fin m → ℕ} {e : Sym2 P} {s : ℕ} :
    minDistFromCenter T d e ≤ s ↔ e ∈ centerReachSet T d s := by
  constructor
  · intro hle
    unfold minDistFromCenter at hle
    by_cases hne : {n : ℕ∞ | ∃ k : ℕ, n = (k : ℕ∞) ∧ e ∈ centerReachSet T d k}.Nonempty
    · obtain ⟨k, hk, hmem⟩ := csInf_mem hne
      rw [hk] at hle
      exact centerReachSet_mono T d (Nat.cast_le.mp hle) hmem
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, sInf_empty] at hle
      exact absurd hle (by simp)
  · intro hmem
    exact sInf_le ⟨s, rfl, hmem⟩

/-- Helper: one parallel flip step maps any edge set inside `S` into `edgeReachStep P S`. -/
private theorem parallelFlipReach_subset_iterate_edgeReachStep {P : Finset Point2D}
    (hP : InGeneralPosition P) :
    ∀ {k : ℕ} {T₁ T₂ : Triangulation P}, ParallelFlipReach hP k T₁ T₂ →
      ∀ S : Finset (Sym2 P), T₁.edgeFinset ⊆ S →
        T₂.edgeFinset ⊆ Nat.iterate (edgeReachStep P) k S := by
  intro k
  induction k with
  | zero =>
    intro T₁ T₂ h S hS
    cases h with
    | refl => simpa using hS
  | succ k ih =>
    intro T₁ T₂ h S hS
    cases h with
    | step hstep hrest =>
      obtain ⟨F, hF, rfl⟩ := parallelFlipStep_iff.mp hstep
      have h1 : (applyParallelFlip hP T₁ F hF).edgeFinset ⊆ edgeReachStep P S := by
        classical
        rw [applyParallelFlip_edgeFinset]
        intro e he
        rw [mem_edgeReachStep_iff]
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image] at he
        rcases he with ⟨he1, _⟩ | ⟨q, hqF, rfl⟩
        · exact Or.inl (hS he1)
        · right
          have hp := (hF.flippable hqF).presentDiag_spec hP
          have ha := (hF.flippable hqF).absentDiag_spec hP
          refine ⟨q, (isFlippableIn_iff.mp (hF.flippable hqF)).trans hS, q.presentDiag T₁,
            q.mem_diagFinset.mpr hp.1, hS hp.2,
            (q.otherDiag_eq_of_mem_ne hP hp.1 ha.1 ha.2.2.1).symm⟩
      rw [Function.iterate_succ_apply]
      exact ih hrest (edgeReachStep P S) h1

/-- **Soundness of `minDistanceFromCenter` pruning (`main.tex:334, 349`)**: if `C` is a common
center at distances `d` from `T`, and `Ts` can reach `C` in `k` parallel flip rounds, then every
edge `e ∈ Ts.edgeFinset` satisfies `minDistFromCenter T d e ≤ k`. -/
theorem minDistFromCenter_le_of_parallelFlipReach {P : Finset Point2D} (hP : InGeneralPosition P)
    {m : ℕ} {T : Fin m → Triangulation P} {d : Fin m → ℕ} {C Ts : Triangulation P} {k : ℕ}
    (hC : ∀ i : Fin m, ParallelFlipReach hP (d i) (T i) C)
    (hTs : ParallelFlipReach hP k Ts C) :
    ∀ e ∈ Ts.edgeFinset, minDistFromCenter T d e ≤ k := by
  have hC_sub : C.edgeFinset ⊆ mayBeInCenter T d := by
    intro e he
    rw [mem_mayBeInCenter]
    intro i
    exact mightDist_le_of_parallelFlipReach hP (hC i) he
  have hiter : ∀ r, centerReachSet T d r = Nat.iterate (edgeReachStep P) r (mayBeInCenter T d) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => rw [centerReachSet, ih, Function.iterate_succ_apply']
  have hsub : Ts.edgeFinset ⊆ centerReachSet T d k := by
    rw [hiter k]
    exact parallelFlipReach_subset_iterate_edgeReachStep hP hTs.symm (mayBeInCenter T d) hC_sub
  intro e he
  exact minDistFromCenter_le_iff.mpr (hsub he)

/-- **Flip-blocking pruning soundness (`main.tex:316`)**: if a convex empty quadrilateral `q` is
flipped at step `s < d i` during a valid reconfiguration to a common center `C` at distances `d`,
then its new diagonal `q.absentDiag Ts` must satisfy
`minDistFromCenter T d (q.absentDiag Ts) ≤ d i - (s + 1)`. Equivalently, whenever
`d i - s ≤ minDistFromCenter T d (q.absentDiag Ts)`, flipping `q` at step `s` cannot lead to any
valid common center. -/
theorem flip_blocking_sound {P : Finset Point2D} (hP : InGeneralPosition P)
    {m : ℕ} {T : Fin m → Triangulation P} {d : Fin m → ℕ} {C Ts : Triangulation P}
    {i : Fin m} {s : ℕ} (hs : s < d i)
    (hC : ∀ j : Fin m, ParallelFlipReach hP (d j) (T j) C)
    (F : Finset (ConvexEmptyQuad P)) (hF : IsValidParallelFlip Ts F)
    (hrem : ParallelFlipReach hP (d i - (s + 1)) (applyParallelFlip hP Ts F hF) C)
    {q : ConvexEmptyQuad P} (hqF : q ∈ F) :
    minDistFromCenter T d (q.absentDiag Ts) ≤ (d i - (s + 1) : ℕ) := by
  have _ := hs
  have he : q.absentDiag Ts ∈ (applyParallelFlip hP Ts F hF).edgeFinset := by
    rw [applyParallelFlip_edgeFinset]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hqF)
  exact minDistFromCenter_le_of_parallelFlipReach hP hC hrem _ he

/-! ### Concrete 6-point counterexample to literal Section 4 Clause (5) (`main.tex:332`) -/

/-- Six integer points in general position witnessing the Case-1 counterexample to literal
Clause (5) (`main.tex:332`): `0 ↦ u = (0, 3)`, `1 ↦ v = (-2, -1)`, `2 ↦ y = (2, -1)`,
`3 ↦ w = (0, 0)`, `4 ↦ x₁ = (-3, 2)`, `5 ↦ x₂ = (3, 2)`. -/
noncomputable def nonXorCexVertex : Fin 6 → Point2D
  | 0 => mkPoint 0 3
  | 1 => mkPoint (-2) (-1)
  | 2 => mkPoint 2 (-1)
  | 3 => mkPoint 0 0
  | 4 => mkPoint (-3) 2
  | 5 => mkPoint 3 2

private theorem nonXorCexVertex_injective : Function.Injective nonXorCexVertex := by
  intro i j h
  have h0 := congrArg (fun p : Point2D ↦ p 0) h
  have h1 := congrArg (fun p : Point2D ↦ p 1) h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (simp only [nonXorCexVertex, mkPoint_zero, mkPoint_one] at h0 h1
       first | (norm_num at h0; done) | norm_num at h1)

/-- The 6-point integer configuration for the Clause (5) counterexample. -/
noncomputable def nonXorCexPts : Finset Point2D :=
  Finset.univ.image nonXorCexVertex

/-- Equivalence indexing `nonXorCexPts` by `Fin 6`. -/
noncomputable def nonXorCexEquiv : Fin 6 ≃ nonXorCexPts :=
  Equiv.ofBijective
    (fun k ↦ ⟨nonXorCexVertex k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
    ⟨fun _ _ h ↦ nonXorCexVertex_injective (congrArg Subtype.val h),
     fun ⟨p, hp⟩ ↦ by
       rcases Finset.mem_image.mp hp with ⟨k, -, rfl⟩
       exact ⟨k, rfl⟩⟩

theorem nonXorCexPts_inGeneralPosition : InGeneralPosition nonXorCexPts := by
  rw [inGeneralPosition_iff_orient2d]
  intro p hp q hq r hr hpq hpr hqr
  rcases Finset.mem_image.mp hp with ⟨i, -, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨j, -, rfl⟩
  rcases Finset.mem_image.mp hr with ⟨k, -, rfl⟩
  have hij : i ≠ j := fun h ↦ hpq (congrArg nonXorCexVertex h)
  have hik : i ≠ k := fun h ↦ hpr (congrArg nonXorCexVertex h)
  have hjk : j ≠ k := fun h ↦ hqr (congrArg nonXorCexVertex h)
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hjk
    | (simp only [orient2d_eq_det, nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)

/-- Adjacency predicate on `Fin 6` for the 10-edge triangulation `nonXorCexTri`:
hull edges `{04, 41, 12, 25, 50}` and interior edges `{01, 02, 30, 31, 32}`. -/
private def cexAdj (i j : Fin 6) : Bool :=
  (i == 0 && j == 4) || (i == 4 && j == 0) ||
  (i == 4 && j == 1) || (i == 1 && j == 4) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 2 && j == 5) || (i == 5 && j == 2) ||
  (i == 5 && j == 0) || (i == 0 && j == 5) ||
  (i == 0 && j == 1) || (i == 1 && j == 0) ||
  (i == 0 && j == 2) || (i == 2 && j == 0) ||
  (i == 3 && j == 0) || (i == 0 && j == 3) ||
  (i == 3 && j == 1) || (i == 1 && j == 3) ||
  (i == 3 && j == 2) || (i == 2 && j == 3)

private def nonXorCexGraph : SimpleGraph nonXorCexPts where
  Adj x y := cexAdj (nonXorCexEquiv.symm x) (nonXorCexEquiv.symm y) = true
  symm := ⟨fun x y h ↦ by
    generalize hi : nonXorCexEquiv.symm x = i at h ⊢
    generalize hj : nonXorCexEquiv.symm y = j at h ⊢
    fin_cases i <;> fin_cases j <;> simp_all [cexAdj]⟩
  loopless := ⟨fun x h ↦ by
    generalize hi : nonXorCexEquiv.symm x = i at h
    fin_cases i <;> simp [cexAdj] at h⟩

/-- Helper: verify `¬ SegCross` between any two distinct edges of `nonXorCexGraph`. -/
private theorem cexAdj_no_cross : ∀ i j k l : Fin 6,
    cexAdj i j = true → cexAdj k l = true →
    ¬ SegCross (nonXorCexVertex i) (nonXorCexVertex j)
      (nonXorCexVertex k) (nonXorCexVertex l) := by
  intro i j k l hij hkl hcr
  rw [segCross_iff] at hcr
  rcases hcr with ⟨h1, h2⟩
  fin_cases i <;> fin_cases j <;>
    first
    | (exfalso; revert hij; decide)
    | (fin_cases k <;> fin_cases l <;>
        first
        | (exfalso; revert hkl; decide)
        | (simp only [orient2d_eq_det, nonXorCexVertex, mkPoint_zero, mkPoint_one] at h1 h2
           first | (norm_num at h1; done) | norm_num at h2))

/-- The 10-edge triangulation on `nonXorCexPts` in which both convex empty quads
`q₁ = {u, x₁, v, w}` (present diagonal `u v`) and `q₂ = {u, w, y, x₂}` (present diagonal `u y`)
are simultaneously flippable while `s(v, y)` is also present. -/
noncomputable def nonXorCexTri : Triangulation nonXorCexPts := by
  have hCF : IsCrossingFree nonXorCexPts nonXorCexGraph := by
    rw [isCrossingFree_iff_not_edgeCross nonXorCexPts_inGeneralPosition]
    intro e₁ he₁ e₂ he₂ hcr
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    have hcr' : SegCross a.1 b.1 c.1 d.1 := pEdgeCross_mk_iff.mp hcr
    have ha : a.1 = nonXorCexVertex (nonXorCexEquiv.symm a) :=
      congrArg Subtype.val (nonXorCexEquiv.apply_symm_apply a).symm
    have hb : b.1 = nonXorCexVertex (nonXorCexEquiv.symm b) :=
      congrArg Subtype.val (nonXorCexEquiv.apply_symm_apply b).symm
    have hc : c.1 = nonXorCexVertex (nonXorCexEquiv.symm c) :=
      congrArg Subtype.val (nonXorCexEquiv.apply_symm_apply c).symm
    have hd : d.1 = nonXorCexVertex (nonXorCexEquiv.symm d) :=
      congrArg Subtype.val (nonXorCexEquiv.apply_symm_apply d).symm
    rw [ha, hb, hc, hd] at hcr'
    exact cexAdj_no_cross _ _ _ _ he₁ he₂ hcr'
  refine ⟨nonXorCexGraph, hCF, fun H hGH hHCF ↦ ?_⟩
  ext x y
  constructor
  · intro hxy
    by_contra hnot
    have hne : x ≠ y := H.ne_of_adj hxy
    generalize hi : nonXorCexEquiv.symm x = i
    generalize hj : nonXorCexEquiv.symm y = j
    have hij_ne : i ≠ j := fun h ↦ hne (nonXorCexEquiv.symm.injective (hi.trans (h.trans hj.symm)))
    have hx : x = nonXorCexEquiv i := by rw [← hi, nonXorCexEquiv.apply_symm_apply]
    have hy : y = nonXorCexEquiv j := by rw [← hj, nonXorCexEquiv.apply_symm_apply]
    rw [hx, hy] at hxy hnot
    have hnot' : cexAdj i j ≠ true := by
      simpa [nonXorCexGraph] using hnot
    -- Every missing non-edge among the 5 missing pairs crosses an edge of `nonXorCexGraph`.
    have hkill : ∀ a b : Fin 6, cexAdj a b = true →
        SegCross (nonXorCexVertex i) (nonXorCexVertex j)
          (nonXorCexVertex a) (nonXorCexVertex b) → False := by
      intro a b hab hcr
      have habG : nonXorCexGraph.Adj (nonXorCexEquiv a) (nonXorCexEquiv b) := by
        simpa [nonXorCexGraph] using hab
      have habH : s(nonXorCexEquiv a, nonXorCexEquiv b) ∈ H.edgeSet :=
        SimpleGraph.edgeSet_mono hGH habG
      exact (isCrossingFree_iff_not_edgeCross nonXorCexPts_inGeneralPosition).mp hHCF
        s(nonXorCexEquiv i, nonXorCexEquiv j) hxy
        s(nonXorCexEquiv a, nonXorCexEquiv b) habH (pEdgeCross_mk_iff.mpr hcr)
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij_ne
      | (exfalso; exact hnot' (by decide))
      | (apply hkill 0 1 (by decide); rw [segCross_iff]
         simp only [orient2d_eq_det, nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num; done)
      | (apply hkill 0 2 (by decide); rw [segCross_iff]
         simp only [orient2d_eq_det, nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
  · exact fun h ↦ hGH h

/-- Helper: build a `ConvexEmptyQuad nonXorCexPts` from a CCW 4-cycle `(a, b, c, d)` in `Fin 6`
containing no other point of `nonXorCexPts` in its convex hull. -/
private noncomputable def mkCexQuad (a b c d : Fin 6)
    (o1 : 0 < orient2d (nonXorCexVertex a) (nonXorCexVertex b) (nonXorCexVertex c))
    (o2 : 0 < orient2d (nonXorCexVertex b) (nonXorCexVertex c) (nonXorCexVertex d))
    (o3 : 0 < orient2d (nonXorCexVertex c) (nonXorCexVertex d) (nonXorCexVertex a))
    (o4 : 0 < orient2d (nonXorCexVertex d) (nonXorCexVertex a) (nonXorCexVertex b))
    (hisl : ∀ k : Fin 6, k ≠ a → k ≠ b → k ≠ c → k ≠ d →
      orient2d (nonXorCexVertex a) (nonXorCexVertex b) (nonXorCexVertex k) < 0 ∨
      orient2d (nonXorCexVertex b) (nonXorCexVertex c) (nonXorCexVertex k) < 0 ∨
      orient2d (nonXorCexVertex c) (nonXorCexVertex d) (nonXorCexVertex k) < 0 ∨
      orient2d (nonXorCexVertex d) (nonXorCexVertex a) (nonXorCexVertex k) < 0) :
    ConvexEmptyQuad nonXorCexPts :=
  ⟨{nonXorCexEquiv a, nonXorCexEquiv b, nonXorCexEquiv c, nonXorCexEquiv d}, by
    have hab : a ≠ b := fun h ↦ by subst h; simp at o1
    have hac : a ≠ c := fun h ↦ by subst h; simp at o1
    have had : a ≠ d := fun h ↦ by subst h; simp at o3
    have hbc : b ≠ c := fun h ↦ by subst h; simp at o1
    have hbd : b ≠ d := fun h ↦ by subst h; simp at o2
    have hcd : c ≠ d := fun h ↦ by subst h; simp at o2
    let s : Finset nonXorCexPts :=
      {nonXorCexEquiv a, nonXorCexEquiv b, nonXorCexEquiv c, nonXorCexEquiv d}
    let pts : Finset Point2D := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hval : ∀ k : Fin 6, (nonXorCexEquiv k).1 = nonXorCexVertex k := fun _ ↦ rfl
    have hpts_eq : pts =
        {nonXorCexVertex a, nonXorCexVertex b, nonXorCexVertex c, nonXorCexVertex d} := by
      simp [pts, s, hval]
    have hpts_sub : pts ⊆ nonXorCexPts := fun p hp ↦ by
      rcases Finset.mem_map.mp hp with ⟨x, -, rfl⟩; exact x.2
    have hpts_card : pts.card = 4 := by
      rw [hpts_eq]
      have hinj := nonXorCexVertex_injective
      simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
        Finset.mem_singleton, hinj.eq_iff, hab, hac, had, hbc, hbd, hcd, or_self,
        not_false_eq_true]
    have hnot_ch : ∀ p₁ p₂ p₃ p₄ : Point2D,
        0 < orient2d p₁ p₂ p₃ → 0 < orient2d p₂ p₃ p₄ → 0 < orient2d p₃ p₄ p₁ →
        0 < orient2d p₄ p₁ p₂ → p₁ ∉ convexHull ℝ ({p₂, p₃, p₄} : Set Point2D) := by
      intro p₁ p₂ p₃ p₄ _ q2 _ q4 hm
      rw [mem_convexHull_triple_iff q2.ne'] at hm
      have hneg : orient2d p₂ p₁ p₄ < 0 := by rw [orient2d_swap_left, ← orient2d_cyclic]; linarith
      have hdiv : orient2d p₂ p₁ p₄ / orient2d p₂ p₃ p₄ < 0 := div_neg_of_neg_of_pos hneg q2
      linarith [hm.2.1]
    have hpts_conv : EuclideanGeometry.IsInConvexPosition pts := by
      rw [EuclideanGeometry.isInConvexPosition_iff]
      intro x hx hmem
      rw [hpts_eq] at hx hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · refine hnot_ch _ _ _ _ o1 o2 o3 o4 (convexHull_mono ?_ hmem)
        intro y hy
        simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy ⊢
        rcases hy with ⟨rfl | rfl | rfl | rfl, hne⟩ <;> simp_all
      · refine hnot_ch _ _ _ _ o2 o3 o4 o1 (convexHull_mono ?_ hmem)
        intro y hy
        simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy ⊢
        rcases hy with ⟨rfl | rfl | rfl | rfl, hne⟩ <;> simp_all
      · refine hnot_ch _ _ _ _ o3 o4 o1 o2 (convexHull_mono ?_ hmem)
        intro y hy
        simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy ⊢
        rcases hy with ⟨rfl | rfl | rfl | rfl, hne⟩ <;> simp_all
      · refine hnot_ch _ _ _ _ o4 o1 o2 o3 (convexHull_mono ?_ hmem)
        intro y hy
        simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy ⊢
        rcases hy with ⟨rfl | rfl | rfl | rfl, hne⟩ <;> simp_all
    have hpts_isl : EuclideanGeometry.IsIslandIn nonXorCexPts pts := by
      rw [EuclideanGeometry.isIslandIn_iff]
      refine ⟨hpts_sub, Set.Subset.antisymm ?_
        (Set.subset_inter (subset_convexHull ℝ _) (Finset.coe_subset.mpr hpts_sub))⟩
      rintro p ⟨hpmem, hpP⟩
      rw [Finset.mem_coe] at hpP ⊢
      rcases Finset.mem_image.mp hpP with ⟨k, -, rfl⟩
      by_contra hnot
      rw [hpts_eq] at hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, nonXorCexVertex_injective.eq_iff,
        not_or] at hnot
      have hhalf : ∀ u v : Point2D, (∀ q ∈ pts, 0 ≤ orient2d u v q) →
          0 ≤ orient2d u v (nonXorCexVertex k) := by
        intro u v hall
        have hconv : Convex ℝ {x : Point2D | 0 ≤ orient2d u v x} := by
          intro x hx y hy α β hα hβ hsum
          change 0 ≤ orient2d u v (α • x + β • y)
          rw [orient2d_affine_right u v x y α β hsum]
          exact add_nonneg (mul_nonneg hα hx) (mul_nonneg hβ hy)
        exact convexHull_min (fun q hq ↦ hall q (Finset.mem_coe.mp hq)) hconv hpmem
      rcases hisl k hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2 with h | h | h | h
      · have := hhalf (nonXorCexVertex a) (nonXorCexVertex b) fun q hq ↦ by
          rw [hpts_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact o1.le
          · rw [← orient2d_cyclic]; exact o4.le
        linarith
      · have := hhalf (nonXorCexVertex b) (nonXorCexVertex c) fun q hq ↦ by
          rw [hpts_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · rw [← orient2d_cyclic]; exact o1.le
          · simp
          · simp
          · exact o2.le
        linarith
      · have := hhalf (nonXorCexVertex c) (nonXorCexVertex d) fun q hq ↦ by
          rw [hpts_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact o3.le
          · rw [← orient2d_cyclic]; exact o2.le
          · simp
          · simp
        linarith
      · have := hhalf (nonXorCexVertex d) (nonXorCexVertex a) fun q hq ↦ by
          rw [hpts_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · simp
          · exact o4.le
          · rw [← orient2d_cyclic]; exact o3.le
          · simp
        linarith
    exact EuclideanGeometry.isKHoleIn_iff.mpr ⟨hpts_sub, hpts_card, hpts_conv, hpts_isl⟩⟩

/-- **Concrete Case-1 counterexample to literal Section 4 Clause (5) (`main.tex:332`)**:
on the 6-point general-position configuration `nonXorCexPts` and triangulation `nonXorCexTri`,
the two edges `s(u, v)` and `s(u, y)` sharing vertex `u` are simultaneously flipped by the valid
parallel flip `F = {q₁, q₂}` (where `q₁ = {u, x₁, v, w}` and `q₂ = {u, w, y, x₂}`), while the
closing edge `s(v, y)` IS present in `nonXorCexTri`. Thus the literal clause
`¬p_{vy} ∨ ¬f_{uv} ∨ ¬f_{uy}` (applied to the non-empty triangle `{u, v, y}`, which contains `w`
in its interior) falsely forbids this valid parallel flip. -/
theorem literalClause5_counterexample :
    ∃ (u v y : nonXorCexPts) (q₁ q₂ : ConvexEmptyQuad nonXorCexPts)
      (F : Finset (ConvexEmptyQuad nonXorCexPts)),
      u ≠ v ∧ u ≠ y ∧ v ≠ y ∧
      s(v, y) ∈ nonXorCexTri.edgeFinset ∧
      q₁.presentDiag nonXorCexTri = s(u, v) ∧
      q₂.presentDiag nonXorCexTri = s(u, y) ∧
      ¬ IsEmptyTriangle nonXorCexPts {u, v, y} ∧
      q₁ ∈ F ∧ q₂ ∈ F ∧ q₁ ≠ q₂ ∧
      IsValidParallelFlip nonXorCexTri F := by
  classical
  let u := nonXorCexEquiv 0
  let v := nonXorCexEquiv 1
  let y := nonXorCexEquiv 2
  let w := nonXorCexEquiv 3
  let x₁ := nonXorCexEquiv 4
  let x₂ := nonXorCexEquiv 5
  let q₁ := mkCexQuad 0 4 1 3
    (by simp only [orient2d_eq_det, nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
    (by simp only [orient2d_eq_det, nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
    (by simp only [orient2d_eq_det, nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
    (by simp only [orient2d_eq_det, nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
    (fun k h0 h4 h1 h3 ↦ by
      fin_cases k
      · exact absurd rfl h0
      · exact absurd rfl h1
      · right; right; left
        simp only [orient2d_eq_det, nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num
      · exact absurd rfl h3
      · exact absurd rfl h4
      · right; right; right
        simp only [orient2d_eq_det, nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
  let q₂ := mkCexQuad 0 3 2 5
    (by simp only [orient2d_eq_det, nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
    (by simp only [orient2d_eq_det, nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
    (by simp only [orient2d_eq_det, nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
    (by simp only [orient2d_eq_det, nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
    (fun k h0 h3 h2 h5 ↦ by
      fin_cases k
      · exact absurd rfl h0
      · left; simp only [orient2d_eq_det, nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num
      · exact absurd rfl h2
      · exact absurd rfl h3
      · left; simp only [orient2d_eq_det, nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num
      · exact absurd rfl h5)
  have hmemT : ∀ a b : Fin 6, cexAdj a b = true →
      s(nonXorCexEquiv a, nonXorCexEquiv b) ∈ nonXorCexTri.edgeFinset := by
    intro a b hab
    rw [Triangulation.mem_edgeFinset]
    change cexAdj (nonXorCexEquiv.symm (nonXorCexEquiv a))
      (nonXorCexEquiv.symm (nonXorCexEquiv b)) = true
    simpa using hab
  have hq1_bd : q₁.diagFinset = {s(u, v), s(x₁, w)} ∧
      q₁.boundaryEdges = {s(u, x₁), s(x₁, v), s(v, w), s(w, u)} :=
    q₁.diagFinset_and_boundaryEdges_of_ccw rfl
      (by simp only [u, x₁, v, orient2d_eq_det, nonXorCexEquiv, Equiv.ofBijective_apply,
            nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
      (by simp only [x₁, v, w, orient2d_eq_det, nonXorCexEquiv, Equiv.ofBijective_apply,
            nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
      (by simp only [v, w, u, orient2d_eq_det, nonXorCexEquiv, Equiv.ofBijective_apply,
            nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
      (by simp only [w, u, x₁, orient2d_eq_det, nonXorCexEquiv, Equiv.ofBijective_apply,
            nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
  have hq2_bd : q₂.diagFinset = {s(u, y), s(w, x₂)} ∧
      q₂.boundaryEdges = {s(u, w), s(w, y), s(y, x₂), s(x₂, u)} :=
    q₂.diagFinset_and_boundaryEdges_of_ccw rfl
      (by simp only [u, w, y, orient2d_eq_det, nonXorCexEquiv, Equiv.ofBijective_apply,
            nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
      (by simp only [w, y, x₂, orient2d_eq_det, nonXorCexEquiv, Equiv.ofBijective_apply,
            nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
      (by simp only [y, x₂, u, orient2d_eq_det, nonXorCexEquiv, Equiv.ofBijective_apply,
            nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
      (by simp only [x₂, u, w, orient2d_eq_det, nonXorCexEquiv, Equiv.ofBijective_apply,
            nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)
  have hq1_fl : IsFlippableIn nonXorCexTri q₁ := isFlippableIn_iff.mpr fun e he ↦ by
    rw [hq1_bd.2] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact hmemT _ _ (by decide)
  have hq2_fl : IsFlippableIn nonXorCexTri q₂ := isFlippableIn_iff.mpr fun e he ↦ by
    rw [hq2_bd.2] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact hmemT _ _ (by decide)
  have hq1_p : q₁.presentDiag nonXorCexTri = s(u, v) :=
    hq1_fl.presentDiag_eq nonXorCexPts_inGeneralPosition
      (by rw [← q₁.mem_diagFinset, hq1_bd.1]; simp) (hmemT 0 1 (by decide))
  have hq2_p : q₂.presentDiag nonXorCexTri = s(u, y) :=
    hq2_fl.presentDiag_eq nonXorCexPts_inGeneralPosition
      (by rw [← q₂.mem_diagFinset, hq2_bd.1]; simp) (hmemT 0 2 (by decide))
  have hnot_emp : ¬ IsEmptyTriangle nonXorCexPts {u, v, y} := by
    rw [isEmptyTriangle_triple_iff nonXorCexPts_inGeneralPosition
      (fun h ↦ absurd (nonXorCexEquiv.injective h) (by decide))
      (fun h ↦ absurd (nonXorCexEquiv.injective h) (by decide))
      (fun h ↦ absurd (nonXorCexEquiv.injective h) (by decide))]
    push Not
    refine ⟨w.1, w.2, (mem_openTriangle_iff_orient2d
      (by simp only [orient2d_eq_det, nonXorCexEquiv, Equiv.ofBijective_apply,
            nonXorCexVertex, mkPoint_zero, mkPoint_one]; norm_num)).mpr ?_⟩
    simp only [w, orient2d_eq_det, nonXorCexEquiv, Equiv.ofBijective_apply,
      nonXorCexVertex, mkPoint_zero, mkPoint_one]
    norm_num
  have hq1_ne_q2 : q₁ ≠ q₂ := by
    intro h
    have hx1 : x₁ ∈ q₁.verts := by simp [q₁, mkCexQuad, x₁]
    rw [h] at hx1
    simp only [q₂, mkCexQuad, x₁, Finset.mem_insert, Finset.mem_singleton,
      nonXorCexEquiv.injective.eq_iff] at hx1
    omega
  have hnc12 : ¬ QuadsConflictIn nonXorCexTri q₁ q₂ := by
    intro hc
    have hge := (quadsConflictIn_iff_card_inter_ge_three nonXorCexPts_inGeneralPosition
      hq1_fl hq2_fl hq1_ne_q2).mp hc
    have hinter : q₁.verts ∩ q₂.verts = {u, w} := by
      ext z
      simp only [q₁, q₂, mkCexQuad, u, w, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h2⟩ <;>
          simp only [nonXorCexEquiv.injective.eq_iff] at h2 <;>
          first | exact Or.inl rfl | exact Or.inr rfl | omega
      · rintro (rfl | rfl) <;> simp
    rw [hinter, Finset.card_pair (fun h ↦ absurd (nonXorCexEquiv.injective h) (by decide))] at hge
    omega
  have hnc21 : ¬ QuadsConflictIn nonXorCexTri q₂ q₁ := fun hc ↦
    hnc12 (quadsConflictIn_symm nonXorCexPts_inGeneralPosition hq2_fl hq1_fl hc)
  refine ⟨u, v, y, q₁, q₂, {q₁, q₂},
    fun h ↦ absurd (nonXorCexEquiv.injective h) (by decide),
    fun h ↦ absurd (nonXorCexEquiv.injective h) (by decide),
    fun h ↦ absurd (nonXorCexEquiv.injective h) (by decide),
    hmemT 1 2 (by decide), hq1_p, hq2_p, hnot_emp, by simp, by simp, hq1_ne_q2, ?_⟩
  rw [isValidParallelFlip_iff]
  refine ⟨fun q hq ↦ ?_, fun a ha b hb hc ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (quadsConflictIn_iff.mp hc).1 rfl
    · exact hnc12 hc
    · exact hnc21 hc
    · exact (quadsConflictIn_iff.mp hc).1 rfl


end Papers.arxiv_2603_22456
