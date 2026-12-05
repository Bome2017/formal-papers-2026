module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Fabien Feschet,
   Yan Gerard, "Shadoks Approach to Parallel Reconfiguration of Triangulations",
   arXiv:2603.21293, https://arxiv.org/abs/2603.21293. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21293.SatEncoding

/-!
# Happy Edges SAT Pruning (`\ref{s:happy}`, `main.tex:259-261`)

This module formalizes the SAT pruning reductions derived from the Happy Edges Conjecture
(Conjecture 3, `main.tex:250-261`):

* Forcing every common edge `e ∈ T₀.edges ∩ Tℓ.edges` true at all steps and eliminating all edge
  variables crossing a common edge (`happyCommonPathSAT`).
* Eliminating flip variables removing any target edge `e ∈ Tℓ.edges` (`happyNoRemoveTargetSAT`)
  or inserting any starting edge `e ∈ T₀.edges` (`happyNoInsertStartSAT`), both proved
  equisatisfiable at `ℓ = flipDist T₀ Tℓ` under `HappyEdgesConjecture S`.
* The combined path formulation (`happyFullPathSAT`) and solution formulation (`happySolutionSAT`),
  with unconditional soundness and exact monotone-path characterization.

## Main definitions

* `Papers.arxiv_2603_21293.happyCommonPathSAT`: common-edge forced & crossing-eliminated SAT.
* `Papers.arxiv_2603_21293.happyNoRemoveTargetSAT`,
  `Papers.arxiv_2603_21293.happyNoInsertStartSAT`: target-removal and start-insertion flip
  pruning.
* `Papers.arxiv_2603_21293.happyFullPathSAT`, `Papers.arxiv_2603_21293.happySolutionSAT`:
  combined Happy Edges SAT encodings.

## Main results

* `Papers.arxiv_2603_21293.exists_shortest_noRemove_target_of_happyEdges`,
  `Papers.arxiv_2603_21293.exists_shortest_noInsert_start_of_happyEdges`: structural consequences
  of `HappyEdgesConjecture`.
* `Papers.arxiv_2603_21293.happyCommonPathSAT_satisfiable_iff_of_happyEdges`,
  `Papers.arxiv_2603_21293.happyNoRemoveTargetSAT_satisfiable_iff_of_happyEdges`,
  `Papers.arxiv_2603_21293.happyNoInsertStartSAT_satisfiable_iff_of_happyEdges`:
  equisatisfiability at `ℓ = flipDist T₀ Tℓ` conditioned on `HappyEdgesConjecture S`.
* `Papers.arxiv_2603_21293.happyFullPathSAT_sound`,
  `Papers.arxiv_2603_21293.happyFullPathSAT_satisfiable_iff_monotone`,
  `Papers.arxiv_2603_21293.happySolutionSAT_sound`.
-/

public section

namespace Papers.arxiv_2603_21293

open Cslib.Logic.PL EuclideanGeometry Set

private lemma flipPath_cast_tri {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T₀ Tℓ : PlanarTriangulation S} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ = ℓ₂) (P : FlipPath T₀ Tℓ ℓ₁)
    (i : Fin (ℓ₂ + 1)) :
    (h ▸ P).tri i = P.tri ⟨i.val, by omega⟩ := by
  subst h; rfl

/-- Under `HappyEdgesConjecture S`, every reachable pair `(T₀, Tℓ)` admits a shortest parallel flip
path that keeps every common edge `e ∈ T₀.edges ∩ Tℓ.edges` and never removes any target edge
`e ∈ Tℓ.edges`. -/
theorem exists_shortest_noRemove_target_of_happyEdges {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hhappy : HappyEdgesConjecture S)
    {T₀ Tℓ : PlanarTriangulation S} (hreach : ∃ ℓ, Nonempty (FlipPath T₀ Tℓ ℓ)) :
    ∃ P : FlipPath T₀ Tℓ (flipDist T₀ Tℓ),
      (∀ e ∈ T₀.edges, e ∈ Tℓ.edges → ∀ i, e ∈ (P.tri i).edges) ∧
      (∀ (i : Fin (flipDist T₀ Tℓ)) (e : Sym2 (EuclideanSpace ℝ (Fin 2))),
        e ∈ Tℓ.edges → e ∈ (P.tri i.castSucc).edges → e ∈ (P.tri i.succ).edges) := by
  have hmain : ∀ (d : ℕ) (T₀ Tℓ : PlanarTriangulation S),
      flipDist T₀ Tℓ = d → (∃ ℓ, Nonempty (FlipPath T₀ Tℓ ℓ)) →
      ∃ P : FlipPath T₀ Tℓ d,
        (∀ e ∈ T₀.edges, e ∈ Tℓ.edges → ∀ i, e ∈ (P.tri i).edges) ∧
        (∀ (i : Fin d) (e : Sym2 (EuclideanSpace ℝ (Fin 2))),
          e ∈ Tℓ.edges → e ∈ (P.tri i.castSucc).edges → e ∈ (P.tri i.succ).edges) := by
    intro d
    induction d with
    | zero =>
      intro T₀ Tℓ hd hreach'
      obtain ⟨P⟩ := exists_shortest_flipPath hreach'
      rw [hd] at P
      have heq : T₀ = Tℓ := P.start_eq.symm.trans P.end_eq
      subst heq
      exact ⟨FlipPath.refl T₀, fun e he _ _ ↦ he, fun i ↦ Fin.elim0 i⟩
    | succ d ih =>
      intro T₀ Tℓ hd hreach'
      obtain ⟨P0_raw, hP0_raw⟩ := hhappy T₀ Tℓ
      let P0 : FlipPath T₀ Tℓ (d + 1) := hd ▸ P0_raw
      have hP0_happy : ∀ e ∈ T₀.edges, e ∈ Tℓ.edges →
          ∀ i : Fin (d + 2), e ∈ (P0.tri i).edges := fun e he0 heℓ i ↦ by
        rw [flipPath_cast_tri hd P0_raw i]
        exact hP0_raw e he0 heℓ _
      let T₁ := P0.tri ⟨1, by omega⟩
      have hstep0 : IsParallelFlip T₀ T₁ := by
        have h := P0.step ⟨0, by omega⟩
        have h0 : ((⟨0, by omega⟩ : Fin (d + 1)).castSucc : Fin (d + 2)) = 0 := rfl
        have h1 : ((⟨0, by omega⟩ : Fin (d + 1)).succ : Fin (d + 2)) = ⟨1, by omega⟩ := rfl
        rwa [h0, h1, P0.start_eq] at h
      have hdrop : FlipPath T₁ Tℓ d := by
        simpa [T₁] using P0.drop 1 (by omega)
      have hd1 : flipDist T₁ Tℓ = d := by
        apply le_antisymm (flipDist_le hdrop)
        by_contra hlt; push Not at hlt
        obtain ⟨Q⟩ := exists_shortest_flipPath ⟨d, ⟨hdrop⟩⟩
        have htot := flipDist_le ((FlipPath.single hstep0).trans Q)
        omega
      obtain ⟨Q, hQ_happy, hQ_norem⟩ := ih T₁ Tℓ hd1 ⟨d, ⟨hdrop⟩⟩
      let P : FlipPath T₀ Tℓ (d + 1) := (Nat.add_comm 1 d) ▸ ((FlipPath.single hstep0).trans Q)
      have hP_zero : P.tri 0 = T₀ := P.start_eq
      have hP_succ : ∀ j : Fin (d + 1), P.tri j.succ = Q.tri j := by
        intro j
        have hcast := flipPath_cast_tri (Nat.add_comm 1 d) ((FlipPath.single hstep0).trans Q) j.succ
        change ((Nat.add_comm 1 d) ▸ ((FlipPath.single hstep0).trans Q)).tri j.succ = _
        rw [hcast]
        by_cases hj0 : j.val = 0
        · have hj' : j = 0 := by ext; exact hj0
          subst hj'
          have hle : (⟨(0 : Fin (d + 1)).succ.val, by omega⟩ : Fin (1 + d + 1)).val ≤ 1 := le_rfl
          rw [FlipPath.trans_tri_of_le (FlipPath.single hstep0) Q hle]
          exact (FlipPath.single_tri_one hstep0).trans Q.start_eq.symm
        · have hgt : 1 < (⟨j.succ.val, by have := j.succ.isLt; omega⟩ : Fin (1 + d + 1)).val := by
            simp only [Fin.val_succ]; omega
          rw [FlipPath.trans_tri_of_gt (FlipPath.single hstep0) Q hgt]
          rfl
      refine ⟨P, fun e he0 heℓ i ↦ ?_, fun i e heℓ hi ↦ ?_⟩
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · rwa [hP_zero]
        · rw [hP_succ j]
          exact hQ_happy e (hP0_happy e he0 heℓ ⟨1, by omega⟩) heℓ j
      · revert hi
        refine Fin.cases (fun hi ↦ ?_) (fun j hi ↦ ?_) i
        · have hc : (0 : Fin (d + 1)).castSucc = 0 := rfl
          rw [hc, hP_zero] at hi
          rw [hP_succ 0, Q.start_eq]
          exact hP0_happy e hi heℓ ⟨1, by omega⟩
        · have hc : j.succ.castSucc = j.castSucc.succ := rfl
          rw [hc, hP_succ j.castSucc] at hi
          rw [hP_succ j.succ]
          exact hQ_norem j e heℓ hi
  exact hmain (flipDist T₀ Tℓ) T₀ Tℓ rfl hreach

/-- Symmetric consequence of `HappyEdgesConjecture S`: every reachable pair `(T₀, Tℓ)` admits a
shortest parallel flip path that keeps every common edge `e ∈ T₀.edges ∩ Tℓ.edges` and never
inserts any starting edge `e ∈ T₀.edges`. -/
theorem exists_shortest_noInsert_start_of_happyEdges {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hhappy : HappyEdgesConjecture S)
    {T₀ Tℓ : PlanarTriangulation S} (hreach : ∃ ℓ, Nonempty (FlipPath T₀ Tℓ ℓ)) :
    ∃ P : FlipPath T₀ Tℓ (flipDist T₀ Tℓ),
      (∀ e ∈ T₀.edges, e ∈ Tℓ.edges → ∀ i, e ∈ (P.tri i).edges) ∧
      (∀ (i : Fin (flipDist T₀ Tℓ)) (e : Sym2 (EuclideanSpace ℝ (Fin 2))),
        e ∈ T₀.edges → e ∉ (P.tri i.castSucc).edges → e ∉ (P.tri i.succ).edges) := by
  have hreach_symm : ∃ ℓ, Nonempty (FlipPath Tℓ T₀ ℓ) := by
    rcases hreach with ⟨ℓ, ⟨P⟩⟩; exact ⟨ℓ, ⟨P.symm hgp⟩⟩
  obtain ⟨Q, hQ_happy, hQ_norem⟩ := exists_shortest_noRemove_target_of_happyEdges hhappy hreach_symm
  have hdsym : flipDist Tℓ T₀ = flipDist T₀ Tℓ := flipDist_symm hgp Tℓ T₀
  let P : FlipPath T₀ Tℓ (flipDist T₀ Tℓ) := hdsym ▸ Q.symm hgp
  have hP_tri : ∀ i : Fin (flipDist T₀ Tℓ + 1),
      P.tri i = Q.tri (Fin.rev ⟨i.val, by omega⟩) := fun i ↦ by
    exact flipPath_cast_tri hdsym (Q.symm hgp) i
  refine ⟨P, fun e he0 heℓ i ↦ ?_, fun i e he0 hnot hins ↦ ?_⟩
  · rw [hP_tri i]; exact hQ_happy e heℓ he0 _
  · rw [hP_tri i.castSucc] at hnot
    rw [hP_tri i.succ] at hins
    let j : Fin (flipDist Tℓ T₀) := Fin.rev ⟨i.val, by omega⟩
    have hj1 : j.castSucc = Fin.rev ⟨i.succ.val, by omega⟩ := by
      ext; simp [j, Fin.rev]
    have hj2 : j.succ = Fin.rev ⟨i.castSucc.val, by omega⟩ := by
      ext; simp [j, Fin.rev]; omega
    rw [← hj1] at hins
    rw [← hj2] at hnot
    exact hnot (hQ_norem j e he0 hins)

/-- Unit clauses forcing every common edge `e ∈ T₀.edges ∩ Tℓ.edges` to be `true` at every step `i`
(`main.tex:259`). -/
noncomputable def happyForceClauses {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T₀ Tℓ : PlanarTriangulation S) (ℓ : ℕ) : CNF (PathSATVar ℓ) := by
  classical
  exact (List.finRange (ℓ + 1)).flatMap fun i ↦
    (T₀.edges ∩ Tℓ.edges).toList.map fun e ↦ [(PathSATVar.edge e i, true)]

/-- Retention predicate eliminating all edge variables that cross a common edge `e ∈ T₀ ∩ Tℓ`
(`main.tex:259`). -/
noncomputable def happyCommonKeep {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T₀ Tℓ : PlanarTriangulation S) (ℓ : ℕ) : PathSATVar ℓ → Bool := by
  classical
  exact fun
    | .edge f _ => decide (∀ e ∈ T₀.edges ∩ Tℓ.edges, ¬ EdgeCrosses e f)
    | .flip _ _ _ => true

/-- **Happy Edges common-edge Path SAT formulation (`main.tex:259`)**: forces all common edges
`e ∈ T₀.edges ∩ Tℓ.edges` true at every step and eliminates all edge variables crossing them. -/
noncomputable def happyCommonPathSAT {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T₀ Tℓ : PlanarTriangulation S) (ℓ : ℕ) : CNF (PathSATVar ℓ) :=
  eliminateVars (happyCommonKeep T₀ Tℓ ℓ) (pathSAT T₀ Tℓ ℓ ++ happyForceClauses T₀ Tℓ ℓ)

/-- **Happy Edges no-target-removal Path SAT formulation (`main.tex:259, 261`)**: additionally
eliminates every flip variable `f(d₁, d₂, i)` with `d₁ ∈ Tℓ.edges`. -/
noncomputable def happyNoRemoveTargetSAT {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T₀ Tℓ : PlanarTriangulation S) (ℓ : ℕ) : CNF (PathSATVar ℓ) := by
  classical
  exact eliminateVars
    (fun v ↦ happyCommonKeep T₀ Tℓ ℓ v &&
      match v with | .edge _ _ => true | .flip d₁ _ _ => decide (d₁ ∉ Tℓ.edges))
    (pathSAT T₀ Tℓ ℓ ++ happyForceClauses T₀ Tℓ ℓ)

/-- **Happy Edges no-start-insertion Path SAT formulation (`main.tex:259, 261`)**: additionally
eliminates every flip variable `f(d₁, d₂, i)` with `d₂ ∈ T₀.edges`. -/
noncomputable def happyNoInsertStartSAT {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T₀ Tℓ : PlanarTriangulation S) (ℓ : ℕ) : CNF (PathSATVar ℓ) := by
  classical
  exact eliminateVars
    (fun v ↦ happyCommonKeep T₀ Tℓ ℓ v &&
      match v with | .edge _ _ => true | .flip _ d₂ _ => decide (d₂ ∉ T₀.edges))
    (pathSAT T₀ Tℓ ℓ ++ happyForceClauses T₀ Tℓ ℓ)

/-- **Full Happy Edges heuristic Path SAT formulation (`main.tex:259-261`)**: combines forced common
edges, crossing-edge elimination, no-target-removal, and no-start-insertion flip elimination. -/
noncomputable def happyFullPathSAT {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T₀ Tℓ : PlanarTriangulation S) (ℓ : ℕ) : CNF (PathSATVar ℓ) := by
  classical
  exact eliminateVars
    (fun v ↦ happyCommonKeep T₀ Tℓ ℓ v &&
      match v with
      | .edge _ _ => true
      | .flip d₁ d₂ _ => decide (d₁ ∉ Tℓ.edges ∧ d₂ ∉ T₀.edges))
    (pathSAT T₀ Tℓ ℓ ++ happyForceClauses T₀ Tℓ ℓ)

private lemma eval_happyForceClauses_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T₀ Tℓ : PlanarTriangulation S) (ℓ : ℕ) (σ : PathSATVar ℓ → Bool) :
    (happyForceClauses T₀ Tℓ ℓ).eval σ = true ↔
      ∀ (i : Fin (ℓ + 1)), ∀ e ∈ T₀.edges ∩ Tℓ.edges, σ (.edge e i) = true := by
  classical
  unfold happyForceClauses
  simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
    Finset.mem_toList, Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left,
    forall_true_left]

private lemma pathAssignment_edge_false_of_cross {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T₀ Tℓ : PlanarTriangulation S} {ℓ : ℕ} (P : FlipPath T₀ Tℓ ℓ)
    (hkeep : ∀ e ∈ T₀.edges, e ∈ Tℓ.edges → ∀ i, e ∈ (P.tri i).edges)
    {f : Sym2 (EuclideanSpace ℝ (Fin 2))} {i : Fin (ℓ + 1)}
    (hv : happyCommonKeep T₀ Tℓ ℓ (.edge f i) = false) :
    pathAssignment P (.edge f i) = false := by
  classical
  simp only [happyCommonKeep, decide_eq_false_iff_not, not_forall, Classical.not_not] at hv
  rcases hv with ⟨e, he, hcr⟩
  obtain ⟨he0, heℓ⟩ := Finset.mem_inter.mp he
  have hf_not : f ∉ (P.tri i).edges :=
    fun hf ↦ (P.tri i).edges_noncrossing (hkeep e he0 heℓ i) hf hcr
  cases hval : pathAssignment P (.edge f i) with
  | false => rfl
  | true => exact absurd ((pathAssignment_edge_eq_true P f i).mp hval) hf_not

private lemma pathAssignment_eval_happy_base {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T₀ Tℓ : PlanarTriangulation S} {ℓ : ℕ} (P : FlipPath T₀ Tℓ ℓ)
    (hkeep : ∀ e ∈ T₀.edges, e ∈ Tℓ.edges → ∀ i : Fin (ℓ + 1), e ∈ (P.tri i).edges) :
    (pathSAT T₀ Tℓ ℓ ++ happyForceClauses T₀ Tℓ ℓ).eval (pathAssignment P) = true := by
  simp only [CNF.eval_append, Bool.and_eq_true]
  refine ⟨pathAssignment_eval_pathSAT hgp P, (eval_happyForceClauses_iff T₀ Tℓ _ _).mpr ?_⟩
  intro i e he
  obtain ⟨he0, heℓ⟩ := Finset.mem_inter.mp he
  exact (pathAssignment_edge_eq_true P e i).mpr (hkeep e he0 heℓ i)

/-- **Equisatisfiability of Happy Edges common-edge pruning (`main.tex:259`)** at `ℓ = flipDist T₀
Tℓ`, conditioned on Conjecture 3 (`HappyEdgesConjecture S`). -/
theorem happyCommonPathSAT_satisfiable_iff_of_happyEdges {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hhappy : HappyEdgesConjecture S)
    (T₀ Tℓ : PlanarTriangulation S) :
    (happyCommonPathSAT T₀ Tℓ (flipDist T₀ Tℓ)).Satisfiable ↔
      Nonempty (FlipPath T₀ Tℓ (flipDist T₀ Tℓ)) := by
  classical
  rw [happyCommonPathSAT, satisfiable_eliminateVars_iff]
  constructor
  · rintro ⟨σ, hσ, _⟩
    simp only [CNF.eval_append, Bool.and_eq_true] at hσ
    exact (pathSAT_satisfiable_iff hgp T₀ Tℓ (flipDist T₀ Tℓ)).mp ⟨σ, hσ.1⟩
  · intro _
    obtain ⟨P, hP_happy⟩ := hhappy T₀ Tℓ
    refine ⟨pathAssignment P, pathAssignment_eval_happy_base hgp P hP_happy, fun v hv ↦ ?_⟩
    cases v with
    | edge f i => exact pathAssignment_edge_false_of_cross P hP_happy hv
    | flip _ _ _ => simp [happyCommonKeep] at hv

/-- **Equisatisfiability of Happy Edges target-removal flip pruning (`main.tex:259, 261`)** at
`ℓ = flipDist T₀ Tℓ`, conditioned on Conjecture 3 (`HappyEdgesConjecture S`). -/
theorem happyNoRemoveTargetSAT_satisfiable_iff_of_happyEdges
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hhappy : HappyEdgesConjecture S)
    (T₀ Tℓ : PlanarTriangulation S) (hreach : ∃ ℓ, Nonempty (FlipPath T₀ Tℓ ℓ)) :
    (happyNoRemoveTargetSAT T₀ Tℓ (flipDist T₀ Tℓ)).Satisfiable ↔
      Nonempty (FlipPath T₀ Tℓ (flipDist T₀ Tℓ)) := by
  classical
  rw [happyNoRemoveTargetSAT, satisfiable_eliminateVars_iff]
  constructor
  · rintro ⟨σ, hσ, _⟩
    simp only [CNF.eval_append, Bool.and_eq_true] at hσ
    exact (pathSAT_satisfiable_iff hgp T₀ Tℓ (flipDist T₀ Tℓ)).mp ⟨σ, hσ.1⟩
  · intro _
    obtain ⟨P, hP_happy, hP_norem⟩ := exists_shortest_noRemove_target_of_happyEdges hhappy hreach
    refine ⟨pathAssignment P, pathAssignment_eval_happy_base hgp P hP_happy, fun v hv ↦ ?_⟩
    cases v with
    | edge f i =>
      simp only [Bool.and_true] at hv
      exact pathAssignment_edge_false_of_cross P hP_happy hv
    | flip d₁ d₂ i =>
      simp only [happyCommonKeep, Bool.true_and, decide_eq_false_iff_not, Classical.not_not] at hv
      cases hval : pathAssignment P (.flip d₁ d₂ i) with
      | false => rfl
      | true =>
        obtain ⟨_, h1, hnot, _⟩ := (pathAssignment_flip_eq_true P d₁ d₂ i).mp hval
        exact absurd (hP_norem i d₁ hv h1) hnot

/-- **Equisatisfiability of Happy Edges start-insertion flip pruning (`main.tex:259, 261`)** at
`ℓ = flipDist T₀ Tℓ`, conditioned on Conjecture 3 (`HappyEdgesConjecture S`). -/
theorem happyNoInsertStartSAT_satisfiable_iff_of_happyEdges
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hhappy : HappyEdgesConjecture S)
    (T₀ Tℓ : PlanarTriangulation S) (hreach : ∃ ℓ, Nonempty (FlipPath T₀ Tℓ ℓ)) :
    (happyNoInsertStartSAT T₀ Tℓ (flipDist T₀ Tℓ)).Satisfiable ↔
      Nonempty (FlipPath T₀ Tℓ (flipDist T₀ Tℓ)) := by
  classical
  rw [happyNoInsertStartSAT, satisfiable_eliminateVars_iff]
  constructor
  · rintro ⟨σ, hσ, _⟩
    simp only [CNF.eval_append, Bool.and_eq_true] at hσ
    exact (pathSAT_satisfiable_iff hgp T₀ Tℓ (flipDist T₀ Tℓ)).mp ⟨σ, hσ.1⟩
  · intro _
    obtain ⟨P, hP_happy, hP_noins⟩ :=
      exists_shortest_noInsert_start_of_happyEdges hgp hhappy hreach
    refine ⟨pathAssignment P, pathAssignment_eval_happy_base hgp P hP_happy, fun v hv ↦ ?_⟩
    cases v with
    | edge f i =>
      simp only [Bool.and_true] at hv
      exact pathAssignment_edge_false_of_cross P hP_happy hv
    | flip d₁ d₂ i =>
      simp only [happyCommonKeep, Bool.true_and, decide_eq_false_iff_not, Classical.not_not] at hv
      cases hval : pathAssignment P (.flip d₁ d₂ i) with
      | false => rfl
      | true =>
        obtain ⟨hq, h1, _, h2⟩ := (pathAssignment_flip_eq_true P d₁ d₂ i).mp hval
        obtain ⟨u, v, u₂, v₂, h1_eq, h2_eq, _, _, _, _, hcr, _⟩ := (mem_flipQuads_iff hgp).mp hq
        dsimp only at h1_eq h2_eq
        have hcross : EdgeCrosses d₁ d₂ := h1_eq.symm ▸ h2_eq.symm ▸ (edgeCrosses_mk ..).mpr hcr
        have hd2_not : d₂ ∉ (P.tri i.castSucc).edges := fun h2_in ↦
          (P.tri i.castSucc).edges_noncrossing h1 h2_in hcross
        exact absurd h2 (hP_noins i d₂ hv hd2_not)

/-- **Unconditional soundness of `happyFullPathSAT` (`main.tex:259-261`)**: any satisfying
assignment yields a genuine parallel flip path of length `ℓ` from `T₀` to `Tℓ`. -/
theorem happyFullPathSAT_sound {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (T₀ Tℓ : PlanarTriangulation S) (ℓ : ℕ)
    (hsat : (happyFullPathSAT T₀ Tℓ ℓ).Satisfiable) :
    Nonempty (FlipPath T₀ Tℓ ℓ) := by
  classical
  rw [happyFullPathSAT, satisfiable_eliminateVars_iff] at hsat
  rcases hsat with ⟨σ, hσ, _⟩
  simp only [CNF.eval_append, Bool.and_eq_true] at hσ
  exact (pathSAT_satisfiable_iff hgp T₀ Tℓ ℓ).mp ⟨σ, hσ.1⟩

/-- **Exact characterization of `happyFullPathSAT` (`main.tex:259-261`)**: `happyFullPathSAT` is
satisfiable if and only if there exists a parallel flip path of length `ℓ` from `T₀` to `Tℓ`
that never removes any edge of `Tℓ` and never inserts any edge of `T₀`. -/
theorem happyFullPathSAT_satisfiable_iff_monotone {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (T₀ Tℓ : PlanarTriangulation S) (ℓ : ℕ) :
    (happyFullPathSAT T₀ Tℓ ℓ).Satisfiable ↔
      ∃ P : FlipPath T₀ Tℓ ℓ,
        (∀ i : Fin ℓ, ∀ e ∈ Tℓ.edges, e ∈ (P.tri i.castSucc).edges → e ∈ (P.tri i.succ).edges) ∧
        (∀ i : Fin ℓ, ∀ e ∈ T₀.edges, e ∉ (P.tri i.castSucc).edges → e ∉ (P.tri i.succ).edges) := by
  classical
  rw [happyFullPathSAT, satisfiable_eliminateVars_iff]
  constructor
  · rintro ⟨σ, hσ, helim⟩
    simp only [CNF.eval_append, Bool.and_eq_true] at hσ
    obtain ⟨hstart, htarget, htrans⟩ := eval_pathSAT_parts hσ.1
    obtain ⟨Tend, P, hP⟩ := exists_path_of_start_transition hgp T₀ ℓ σ hstart htrans
    have htarg' := (eval_targetClauses_iff Tℓ ℓ σ).mp htarget
    have hedges : Tend.edges = Tℓ.edges := by
      ext e
      by_cases he : e ∈ allEdges S
      · have h1 := hP (Fin.last ℓ) e he
        rw [P.end_eq] at h1
        exact h1.symm.trans (htarg' e he)
      · exact ⟨fun h ↦ absurd (Tend.edges_subset_allEdges h) he,
          fun h ↦ absurd (Tℓ.edges_subset_allEdges h) he⟩
    have hTeq : Tend = Tℓ := PlanarTriangulation.ext_edges hgp hedges
    subst Tend
    obtain ⟨hrem, hins⟩ := (eval_changeClauses_iff ℓ σ).mp (eval_changeClauses_of_transition htrans)
    refine ⟨P, fun i e heℓ h1 ↦ ?_, fun i e he0 hnot h2 ↦ ?_⟩
    · by_contra hnot
      have he_all := Tℓ.edges_subset_allEdges heℓ
      have hs1 : σ (.edge e i.castSucc) = true := (hP i.castSucc e he_all).mpr h1
      have hs2 : σ (.edge e i.succ) = false := by
        cases hv : σ (.edge e i.succ) with
        | false => rfl
        | true => exact absurd ((hP i.succ e he_all).mp hv) hnot
      obtain ⟨q, _, rfl, hact⟩ := hrem i e he_all hs1 hs2
      have hfalse := helim (.flip q.1 q.2 i) (by simp [happyCommonKeep, heℓ])
      rw [hact] at hfalse; cases hfalse
    · have he_all := T₀.edges_subset_allEdges he0
      have hs1 : σ (.edge e i.castSucc) = false := by
        cases hv : σ (.edge e i.castSucc) with
        | false => rfl
        | true => exact absurd ((hP i.castSucc e he_all).mp hv) hnot
      have hs2 : σ (.edge e i.succ) = true := (hP i.succ e he_all).mpr h2
      obtain ⟨q, _, rfl, hact⟩ := hins i e he_all hs1 hs2
      have hfalse := helim (.flip q.1 q.2 i) (by simp [happyCommonKeep, he0])
      rw [hact] at hfalse; cases hfalse
  · rintro ⟨P, hnorem, hnoins⟩
    have hcommon : ∀ e ∈ T₀.edges, e ∈ Tℓ.edges → ∀ i : Fin (ℓ + 1), e ∈ (P.tri i).edges := by
      intro e he0 heℓ i
      have hrec : ∀ k : ℕ, (hk : k ≤ ℓ) → e ∈ (P.tri ⟨k, by omega⟩).edges := by
        intro k
        induction k with
        | zero => intro _; exact P.start_eq.symm ▸ he0
        | succ k ih =>
          intro hk
          exact hnorem ⟨k, hk⟩ e heℓ (ih (Nat.le_of_succ_le hk))
      exact hrec i.val (Nat.lt_succ_iff.mp i.isLt)
    refine ⟨pathAssignment P, pathAssignment_eval_happy_base hgp P hcommon, fun v hv ↦ ?_⟩
    cases v with
    | edge f i =>
      simp only [Bool.and_true] at hv
      exact pathAssignment_edge_false_of_cross P hcommon hv
    | flip d₁ d₂ i =>
      simp only [happyCommonKeep, Bool.true_and, decide_eq_false_iff_not, not_and_or,
        Classical.not_not] at hv
      cases hval : pathAssignment P (.flip d₁ d₂ i) with
      | false => rfl
      | true =>
        obtain ⟨hq, h1, hnot, h2⟩ := (pathAssignment_flip_eq_true P d₁ d₂ i).mp hval
        rcases hv with hd1 | hd2
        · exact absurd (hnorem i d₁ hd1 h1) hnot
        · obtain ⟨u, v, u₂, v₂, h1_eq, h2_eq, _, _, _, _, hcr, _⟩ := (mem_flipQuads_iff hgp).mp hq
          dsimp only at h1_eq h2_eq
          have hcross : EdgeCrosses d₁ d₂ :=
            h1_eq.symm ▸ h2_eq.symm ▸ (edgeCrosses_mk ..).mpr hcr
          have hd2_not : d₂ ∉ (P.tri i.castSucc).edges := fun h2_in ↦
            (P.tri i.castSucc).edges_noncrossing h1 h2_in hcross
          exact absurd h2 (hnoins i d₂ hd2 hd2_not)

/-- Edges common to all input triangulations of a reconfiguration instance `I` (`main.tex:259`). -/
noncomputable def commonInputEdges (I : ReconfigInstance) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (allEdges I.pts).filter fun e ↦ ∀ p : Fin I.numInputs, e ∈ (I.inputs p).edges

/-- **Happy Edges Solution SAT formulation (`main.tex:259`)**: forces all edges common to every
input triangulation true at all steps and eliminates all edge variables crossing them. -/
noncomputable def happySolutionSAT (I : ReconfigInstance) (lengths : Fin I.numInputs → ℕ) :
    CNF (SolutionSATVar I lengths) := by
  classical
  let forceCenter : CNF (SolutionSATVar I lengths) :=
    (commonInputEdges I).toList.map fun e ↦ [(SolutionSATVar.centerEdge e, true)]
  let forcePaths : CNF (SolutionSATVar I lengths) :=
    (List.finRange I.numInputs).flatMap fun p ↦
      (List.finRange (lengths p + 1)).flatMap fun i ↦
        (commonInputEdges I).toList.map fun e ↦
          [(solutionVarMap I lengths p (.edge e i), true)]
  let keep : SolutionSATVar I lengths → Bool := fun
    | .centerEdge f => decide (∀ e ∈ commonInputEdges I, ¬ EdgeCrosses e f)
    | .pathEdge _ f _ => decide (∀ e ∈ commonInputEdges I, ¬ EdgeCrosses e f)
    | .pathFlip _ _ _ _ => true
  exact eliminateVars keep (solutionSAT I lengths ++ forceCenter ++ forcePaths)

/-- **Unconditional soundness of `happySolutionSAT` (`main.tex:259`)**: for `0 < I.numInputs`,
any satisfying assignment yields a valid reconfiguration solution with path lengths `lengths`. -/
theorem happySolutionSAT_sound (I : ReconfigInstance) (lengths : Fin I.numInputs → ℕ)
    (hne : 0 < I.numInputs) (hsat : (happySolutionSAT I lengths).Satisfiable) :
    ∃ sol : ReconfigSolution I, sol.lengths = lengths := by
  classical
  unfold happySolutionSAT at hsat
  rw [satisfiable_eliminateVars_iff] at hsat
  rcases hsat with ⟨σ, hσ, _⟩
  simp only [CNF.eval_append, Bool.and_eq_true] at hσ
  exact (solutionSAT_satisfiable_iff I lengths hne).mp ⟨σ, hσ.1.1⟩

end Papers.arxiv_2603_21293
