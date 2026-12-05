module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jincheng Guan, Shuai Shao, Ke Shi, "An LP
   Algorithm for Counting Eulerian Orientations Through the Lens of Quasi-polymorphism",
   arXiv:2607.27961, https://arxiv.org/abs/2607.27961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27961.LPQueries
public import Papers.arxiv_2607_27961.TractableClassA
public import Papers.arxiv_2607_27961.TractableClassP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 1, Proposition 3.5, and Theorem 1.1 (`#EO` Tractability via Quasi-polymorphisms)

This module assembles Algorithm 1 (`lpBasedEOAlgA` and `lpBasedEOAlgP`), proves its exactness,
query-count bound, and plain multi-tape Turing-machine polynomial-time computability
(Proposition 3.5), establishes the main tractability theorem for `#EO(ℱ)` under ternary-XOR
quasi-polymorphisms (Theorem 1.1), and supplies unconditional non-degenerate joint-hypothesis
witnesses.

## Main definitions

- `Papers.arxiv_2607_27961.lpRestrictGrid`: Lines 2–6 of Algorithm 1 (compute `L(f_v)` via LP
  feasibility queries, construct per-vertex perfect pairings `M_v` via Lemma 2.13, and restrict
  each vertex signature to `{0, 1}^{M_v}`).
- `Papers.arxiv_2607_27961.lpBasedEOAlgA`, `Papers.arxiv_2607_27961.lpBasedEOAlgP`: Algorithm 1
  for `EO^𝒜` and `EO^𝒫` signature families.

## Main results

- `Papers.arxiv_2607_27961.prop_algorithm_correctness_A`,
  `Papers.arxiv_2607_27961.prop_algorithm_correctness_P` (Proposition 3.5, exactness):
  `grToComplex (lpBasedEOAlgA G) = Ω.ceoEval` (resp. `lpBasedEOAlgP`).
- `Papers.arxiv_2607_27961.computableInPolyTime_lpBasedEOAlgA`,
  `Papers.arxiv_2607_27961.computableInPolyTime_lpBasedEOAlgP` (Proposition 3.5, runtime):
  polynomial-time computability on plain multi-tape Turing machines.
- `Papers.arxiv_2607_27961.thm_main_tractable` (Theorem 1.1): every complex-valued EO signature
  family `ℱ ⊆ Pol^↑(⊕_3)` or `ℱ ⊆ Pol^↓(⊕_3)` with `ℱ ⊆ EO^𝒜` or `ℱ ⊆ EO^𝒫` admits an exact
  polynomial-time counting algorithm for `#EO(ℱ)`.
- `Papers.arxiv_2607_27961.witness_nonvacuity`: unconditional non-degenerate (`n = 2, m = 4`,
  `#EO = 4 ≠ 0`) joint-hypothesis witness simultaneously satisfying all hypotheses of
  Proposition 3.5 and Theorem 1.1.
-/

public section

namespace Papers.arxiv_2607_27961

open Finset Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Algorithm 1 definitions -/

/-- Lines 2–6 of Algorithm 1: filter each vertex support to `L(f_v)` using Khachiyan LP queries,
compute the Lemma 2.13 perfect pairing `M_v`, and restrict each support to `{0, 1}^{M_v}`. -/
def lpRestrictGrid (G : EncodedEOGrid) : EncodedEOGrid :=
  let L := lpFilterSupports G
  let P := (List.range G.1.1).map fun v ↦ findPairingList (G.1.2.getD v 0) (L.getD v [])
  restrictGridByPairings G P

/-- **Algorithm 1** (`EO^𝒜` branch): check feasibility of `P(Ω)` via `khachiyanDecide`, then
restrict to `lpRestrictGrid G` and invoke the `#EO(𝒜)` solver `evalClassA`. -/
def lpBasedEOAlgA (G : EncodedEOGrid) : GaussRat :=
  if khachiyanDecide (lpFeasibilitySystem G) then evalClassA (lpRestrictGrid G) else (0, 0)

/-- **Algorithm 1** (`EO^𝒫` branch): check feasibility of `P(Ω)` via `khachiyanDecide`, then
restrict to `lpRestrictGrid G` and invoke the `#EO(𝒫)` solver `evalClassP`. -/
def lpBasedEOAlgP (G : EncodedEOGrid) : GaussRat :=
  if khachiyanDecide (lpFeasibilitySystem G) then evalClassP (lpRestrictGrid G) else (0, 0)

/-! ### Part 2: Structural correctness of LP filtering and pairing restriction -/

/-- If `P(Ω)` is nonempty, then every vertex's LP feasible support set `L(f_v)` is nonempty. -/
theorem lpFeasibleSupport_nonempty_of_polytope_nonempty {V E : Type*} [Fintype V] [Fintype E]
    {Ω : SignatureGrid V E} (hne : (polytope Ω).Nonempty) (v : V) :
    (lpFeasibleSupport Ω v).Nonempty := by
  obtain ⟨lam, hlam⟩ := hne
  have hpoly : InPolytope Ω lam := mem_polytope_iff.mp hlam
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hzero : ∀ α ∈ supportFinset (Ω.sig v), lam v α = 0 := by
    intro α hα
    by_contra hne0
    have hpos : 0 < lam v α := lt_of_le_of_ne (hpoly.nonneg v α) (Ne.symm hne0)
    have hmem : α ∈ lpFeasibleSupport Ω v :=
      mem_lpFeasibleSupport_iff.mpr ⟨mem_supportFinset.mp hα, lam, hpoly, hpos⟩
    rw [hemp] at hmem
    exact Set.notMem_empty α hmem
  have hsum := hpoly.vertex_sum v
  rw [Finset.sum_eq_zero hzero] at hsum
  norm_num at hsum

/-- If `P(Ω)` is empty, then `Ω` has no effective Eulerian orientations and `#EO_Ω = 0`. -/
theorem ceoEval_eq_zero_of_polytope_empty {V E : Type*} [Fintype V] [Fintype E]
    {Ω : SignatureGrid V E} (hemp : ¬(polytope Ω).Nonempty) :
    Ω.ceoEval = 0 := by
  classical
  rw [Ω.ceoEval_eq_sum_all]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  by_contra hne0
  have hsupp : ∀ v : V, Ω.restrictAt σ v ∈ Function.support (Ω.sig v) := fun v ↦
    (Finset.prod_ne_zero_iff.mp hne0) v (Finset.mem_univ v)
  have heff : Ω.IsEffectiveOrientation σ :=
    (Ω.isEffectiveOrientation_iff_forall_mem_support σ).mpr hsupp
  exact hemp ⟨Ω.ttIndicator σ, mem_polytope_iff.mpr (ttIndicator_inPolytope Ω heff)⟩

/-- Exact specification of Algorithm 1 lines 2–5 (`lpFilterSupports`): for every vertex `v`,
`(lpFilterSupports G).getD v.1 []` lists exactly the bitstrings in `lpFeasibleSupport Ω v`. -/
theorem lpFilterSupports_spec {G : EncodedEOGrid} {n m : ℕ}
    {Ω : SignatureGrid (Fin n) (Fin m)} (hG : G.Represents Ω) (v : Fin n) :
    (∀ bs ∈ (lpFilterSupports G).getD v.1 [], bs.length = 2 * Ω.halfArity v) ∧
    (∀ α : Fin (2 * Ω.halfArity v) → ZMod 2,
      α ∈ lpFeasibleSupport Ω v ↔ bitsOfFin α ∈ (lpFilterSupports G).getD v.1 []) := by
  have hv_lt : v.1 < G.1.1 := by rw [hG.numVertices]; exact v.2
  rw [lpFilterSupports_getD G hv_lt]
  dsimp only
  set S := G.2.2.getD v.1 []
  constructor
  · intro bs hbs
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hbs
    obtain ⟨idx, ⟨hidx, -⟩, rfl⟩ := hbs
    rw [list_getD_eq_getElem _ _ hidx]
    exact (hG.support_wf v S[idx] (List.getElem_mem hidx)).1
  · intro α
    simp only [List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · intro hα
      obtain ⟨w, hw⟩ := ((hG.support_spec v α).1).mp (mem_lpFeasibleSupport_iff.mp hα).1
      obtain ⟨idx, hidx, hSidx⟩ := List.mem_iff_getElem.mp hw
      refine ⟨idx, ⟨hidx, ?_⟩, ?_⟩
      · rw [khachiyanDecide_eq_true_iff, lpSupportQuery_mem_iff hG v ⟨idx, hidx⟩]
        rw [list_getD_eq_getElem _ _ hidx, hSidx]
        simpa [finOfBits_bitsOfFin] using hα
      · rw [list_getD_eq_getElem _ _ hidx, hSidx]
    · rintro ⟨idx, ⟨hidx, hdec⟩, hbits⟩
      have hmem := (lpSupportQuery_mem_iff hG v ⟨idx, hidx⟩).mp
        ((khachiyanDecide_eq_true_iff _).mp hdec)
      rw [hbits, finOfBits_bitsOfFin] at hmem
      exact hmem

/-- Exact structural specification of `lpRestrictGrid`: when `P(Ω)` is nonempty and all signatures
belong to `Pol^↑(⊕_3)` (or all belong to `Pol^↓(⊕_3)`), there exist per-vertex perfect pairings
`M v` with `L(f_v) ⊆ {0, 1}^{M_v}` such that `lpRestrictGrid G` represents the restricted grid
`Ω.restrictGrid (fun v ↦ pairingSet (M v))`. -/
theorem lpRestrictGrid_represents {G : EncodedEOGrid} {n m : ℕ}
    {Ω : SignatureGrid (Fin n) (Fin m)} (hG : G.Represents Ω)
    (hne : (polytope Ω).Nonempty)
    (hpol : (∀ v : Fin n, IsUpPolXor3 (Ω.sig v)) ∨ (∀ v : Fin n, IsDownPolXor3 (Ω.sig v))) :
    ∃ M : ∀ v : Fin n, PerfectPairing (Ω.halfArity v),
      (∀ v : Fin n, lpFeasibleSupport Ω v ⊆ pairingSet (M v)) ∧
      (lpRestrictGrid G).Represents (Ω.restrictGrid fun v ↦ pairingSet (M v)) := by
  have hM_exists : ∀ v : Fin n, ∃ M : PerfectPairing (Ω.halfArity v),
      lpFeasibleSupport Ω v ⊆ pairingSet M ∧
      ∀ α : Fin (2 * Ω.halfArity v) → ZMod 2,
        inPairingBool (findPairingList (Ω.halfArity v) ((lpFilterSupports G).getD v.1 []))
          (bitsOfFin α) = true ↔ α ∈ pairingSet M := by
    intro v
    obtain ⟨hwf, hS⟩ := lpFilterSupports_spec hG v
    obtain ⟨M, hsub, -, -, hinp⟩ := findPairingList_spec
      (lpFeasibleSupport_nonempty_of_polytope_nonempty hne v)
      (isAffineSet_lpFeasibleSupport Ω hpol v)
      ((lpFeasibleSupport_subset_support Ω v).trans (isEOSignature_iff.mp (Ω.isEO v)))
      hS hwf
    exact ⟨M, hsub, hinp⟩
  choose M hM_sub hM_inp using hM_exists
  refine ⟨M, hM_sub, ?_⟩
  have hP_get : ∀ v : Fin n,
      ((List.range G.1.1).map fun u ↦
        findPairingList (G.1.2.getD u 0) ((lpFilterSupports G).getD u [])).getD v.1 [] =
        findPairingList (Ω.halfArity v) ((lpFilterSupports G).getD v.1 []) := fun v ↦ by
    have hv_lt : v.1 < ((List.range G.1.1).map fun u ↦
        findPairingList (G.1.2.getD u 0) ((lpFilterSupports G).getD u [])).length := by
      simp [hG.numVertices]
    rw [list_getD_eq_getElem _ _ hv_lt, List.getElem_map, List.getElem_range, hG.halfArity_eq v]
  have hsupp_get : ∀ v : Fin n,
      (lpRestrictGrid G).2.2.getD v.1 [] =
        (G.2.2.getD v.1 []).filter fun p ↦
          inPairingBool (findPairingList (Ω.halfArity v) ((lpFilterSupports G).getD v.1 []))
            p.1 := fun v ↦ by
    unfold lpRestrictGrid
    dsimp only
    rw [restrictGridByPairings_supports_getD G _ (by rw [hG.numVertices]; exact v.2), hP_get v]
  refine
    { numVertices := hG.numVertices
      halfArities_length := hG.halfArities_length
      edgePorts_length := hG.edgePorts_length
      supports_length := by
        unfold lpRestrictGrid
        dsimp only
        rw [restrictGridByPairings_supports_length, hG.numVertices]
      halfArity_eq := hG.halfArity_eq
      edgePort_eq := hG.edgePort_eq
      support_nodup := fun v ↦ by
        rw [hsupp_get v]
        exact (hG.support_nodup v).sublist ((List.filter_sublist).map Prod.fst)
      support_wf := fun v p hp ↦ by
        rw [hsupp_get v, List.mem_filter] at hp
        exact hG.support_wf v p hp.1
      support_spec := fun v α ↦ by
        rw [hsupp_get v]
        let α' : Fin (2 * Ω.halfArity v) → ZMod 2 := α
        change (Set.indicator (pairingSet (M v)) (Ω.sig v) α' ≠ 0 ↔
            ∃ w, (bitsOfFin α', w) ∈ (G.2.2.getD v.1 []).filter fun p ↦
              inPairingBool (findPairingList (Ω.halfArity v) ((lpFilterSupports G).getD v.1 []))
                p.1) ∧
          (∀ w, (bitsOfFin α', w) ∈ ((G.2.2.getD v.1 []).filter fun p ↦
              inPairingBool (findPairingList (Ω.halfArity v) ((lpFilterSupports G).getD v.1 []))
                p.1) →
            Set.indicator (pairingSet (M v)) (Ω.sig v) α' = grToComplex w)
        constructor
        · simp only [List.mem_filter]
          constructor
          · intro hne0
            have hmemM : α' ∈ pairingSet (M v) := by
              by_contra hnot
              exact hne0 (Set.indicator_of_notMem hnot _)
            have hsupp : α' ∈ Function.support (Ω.sig v) := by
              rw [Function.mem_support]
              rwa [Set.indicator_of_mem hmemM] at hne0
            obtain ⟨w, hw⟩ := ((hG.support_spec v α').1).mp hsupp
            exact ⟨w, hw, (hM_inp v α').mpr hmemM⟩
          · rintro ⟨w, hw, hinp⟩
            have hmemM : α' ∈ pairingSet (M v) := (hM_inp v α').mp hinp
            have hsupp : α' ∈ Function.support (Ω.sig v) := ((hG.support_spec v α').1).mpr ⟨w, hw⟩
            rw [Set.indicator_of_mem hmemM]
            exact Function.mem_support.mp hsupp
        · intro w hw
          rw [List.mem_filter] at hw
          have hmemM : α' ∈ pairingSet (M v) := (hM_inp v α').mp hw.2
          rw [Set.indicator_of_mem hmemM]
          exact (hG.support_spec v α').2 w hw.1 }

/-! ### Part 3: Proposition 3.5 (exactness, query bound, and polynomial runtime) -/

/-- **Proposition 3.5** (exactness, `EO^𝒜` branch): Algorithm 1 (`lpBasedEOAlgA`) computes `#EO_Ω`
exactly whenever `Ω` is a `#EO(ℱ)` instance with `ℱ ⊆ Pol^↑(⊕_3)` or `ℱ ⊆ Pol^↓(⊕_3)` and
`ℱ ⊆ EO^𝒜`. -/
theorem prop_algorithm_correctness_A {G : EncodedEOGrid} {n m : ℕ}
    {Ω : SignatureGrid (Fin n) (Fin m)} (hG : G.Represents Ω)
    (hpol : (∀ v : Fin n, IsUpPolXor3 (Ω.sig v)) ∨ (∀ v : Fin n, IsDownPolXor3 (Ω.sig v)))
    (hA : ∀ v : Fin n, IsEOClassA (Ω.sig v)) :
    grToComplex (lpBasedEOAlgA G) = Ω.ceoEval := by
  unfold lpBasedEOAlgA
  by_cases hne : (polytope Ω).Nonempty
  · have hdec : khachiyanDecide (lpFeasibilitySystem G) = true :=
      (khachiyanDecide_eq_true_iff _).mpr ((lpFeasibilitySystem_mem_iff hG).mpr hne)
    rw [ite_eq_left hdec]
    obtain ⟨M, hM_sub, hG'⟩ := lpRestrictGrid_represents hG hne hpol
    have hA' : ∀ v : Fin n, IsClassA ((Ω.restrictGrid fun u ↦ pairingSet (M u)).sig v) :=
      fun v ↦ (isEOClassA_iff.mp (hA v)).2 (M v)
    rw [grToComplex_evalClassA hG' hA']
    exact Ω.ceoEval_restrictGrid_eq (fun v ↦ pairingSet (M v)) fun v ↦
      (locallyEffectiveSupport_subset_lpFeasibleSupport Ω v).trans (hM_sub v)
  · have hdec : ¬(khachiyanDecide (lpFeasibilitySystem G) = true) := fun h ↦
      hne ((lpFeasibilitySystem_mem_iff hG).mp ((khachiyanDecide_eq_true_iff _).mp h))
    rw [ite_eq_right hdec, grToComplex_zero, ceoEval_eq_zero_of_polytope_empty hne]

/-- **Proposition 3.5** (exactness, `EO^𝒫` branch): Algorithm 1 (`lpBasedEOAlgP`) computes `#EO_Ω`
exactly whenever `Ω` is a `#EO(ℱ)` instance with `ℱ ⊆ Pol^↑(⊕_3)` or `ℱ ⊆ Pol^↓(⊕_3)` and
`ℱ ⊆ EO^𝒫`. -/
theorem prop_algorithm_correctness_P {G : EncodedEOGrid} {n m : ℕ}
    {Ω : SignatureGrid (Fin n) (Fin m)} (hG : G.Represents Ω)
    (hpol : (∀ v : Fin n, IsUpPolXor3 (Ω.sig v)) ∨ (∀ v : Fin n, IsDownPolXor3 (Ω.sig v)))
    (hP : ∀ v : Fin n, IsEOClassP (Ω.sig v)) :
    grToComplex (lpBasedEOAlgP G) = Ω.ceoEval := by
  unfold lpBasedEOAlgP
  by_cases hne : (polytope Ω).Nonempty
  · have hdec : khachiyanDecide (lpFeasibilitySystem G) = true :=
      (khachiyanDecide_eq_true_iff _).mpr ((lpFeasibilitySystem_mem_iff hG).mpr hne)
    rw [ite_eq_left hdec]
    obtain ⟨M, hM_sub, hG'⟩ := lpRestrictGrid_represents hG hne hpol
    have hP' : ∀ v : Fin n, IsClassP ((Ω.restrictGrid fun u ↦ pairingSet (M u)).sig v) :=
      fun v ↦ (isEOClassP_iff.mp (hP v)).2 (M v)
    rw [grToComplex_evalClassP hG' hP']
    exact Ω.ceoEval_restrictGrid_eq (fun v ↦ pairingSet (M v)) fun v ↦
      (locallyEffectiveSupport_subset_lpFeasibleSupport Ω v).trans (hM_sub v)
  · have hdec : ¬(khachiyanDecide (lpFeasibilitySystem G) = true) := fun h ↦
      hne ((lpFeasibilitySystem_mem_iff hG).mp ((khachiyanDecide_eq_true_iff _).mp h))
    rw [ite_eq_right hdec, grToComplex_zero, ceoEval_eq_zero_of_polytope_empty hne]

/-- **Proposition 3.5** (LP query bound): Algorithm 1 makes at most `n · s + 1` LP calls, where
`n` is the number of vertices and `s = max_v |S(f_v)|`. -/
theorem prop_algorithm_query_count (G : EncodedEOGrid) (s : ℕ)
    (hs : ∀ S ∈ G.2.2, S.length ≤ s) (hlen : G.2.2.length = G.1.1) :
    lpQueryCount G ≤ G.1.1 * s + 1 := by
  rw [← hlen]
  exact lpQueryCount_le hs

/-- Algorithm 1 lines 2–6 (`lpRestrictGrid`) run in polynomial time on plain multi-tape Turing
machines. -/
theorem computableInPolyTime_lpRestrictGrid :
    ComputableInPolyTime lpRestrictGrid encEncodedEOGrid encEncodedEOGrid := by
  have hP : ComputableInPolyTime (fun G : EncodedEOGrid ↦
      (List.range G.1.1).map fun v ↦
        findPairingList (G.1.2.getD v 0) ((lpFilterSupports G).getD v []))
      encEncodedEOGrid (encList (encList encUnary)) := by
    apply mapWithInput (range.comp (fst _ _).fst')
    have hG := fst encEncodedEOGrid encUnary
    have hv := snd encEncodedEOGrid encUnary
    have hd := listGetDWithInput hG.fst'.snd' hv 0
    have hL := listGetDWithInput (computableInPolyTime_lpFilterSupports.comp hG) hv []
    exact computableInPolyTime_findPairingList.comp (hd.prod hL)
  exact (computableInPolyTime_restrictGridByPairings.comp (id'.prod hP)).of_enc_eq fun _ ↦
    congrArg encEncodedEOGrid (by unfold lpRestrictGrid; rfl)

/-- **Proposition 3.5** (runtime, `EO^𝒜` branch): `lpBasedEOAlgA` runs in polynomial time on plain
multi-tape Turing machines. -/
theorem computableInPolyTime_lpBasedEOAlgA :
    ComputableInPolyTime lpBasedEOAlgA encEncodedEOGrid encGaussRat := by
  have hfeas := computableInPolyTime_khachiyanDecide.comp computableInPolyTime_lpFeasibilitySystem
  have heval := computableInPolyTime_evalClassA.comp computableInPolyTime_lpRestrictGrid
  exact (hfeas.ite' heval (const (encOut := encGaussRat) (0, 0))).of_enc_eq fun _ ↦
    congrArg encGaussRat (by unfold lpBasedEOAlgA; rfl)

/-- **Proposition 3.5** (runtime, `EO^𝒫` branch): `lpBasedEOAlgP` runs in polynomial time on plain
multi-tape Turing machines. -/
theorem computableInPolyTime_lpBasedEOAlgP :
    ComputableInPolyTime lpBasedEOAlgP encEncodedEOGrid encGaussRat := by
  have hfeas := computableInPolyTime_khachiyanDecide.comp computableInPolyTime_lpFeasibilitySystem
  have heval := computableInPolyTime_evalClassP.comp computableInPolyTime_lpRestrictGrid
  exact (hfeas.ite' heval (const (encOut := encGaussRat) (0, 0))).of_enc_eq fun _ ↦
    congrArg encGaussRat (by unfold lpBasedEOAlgP; rfl)

/-! ### Part 4: Theorem 1.1 (Main Tractability Theorem) -/

/-- **Theorem 1.1** (tractability side of the `#EO` dichotomy): for any family `ℱ` of complex-valued
EO signatures satisfying `(ℱ ⊆ Pol^↑(⊕_3) ∨ ℱ ⊆ Pol^↓(⊕_3))` and `(ℱ ⊆ EO^𝒜 ∨ ℱ ⊆ EO^𝒫)`, there
exists an exact polynomial-time algorithm `alg` on plain multi-tape Turing machines computing
`#EO_Ω` on every `#EO(ℱ)` instance `Ω`. -/
theorem thm_main_tractable
    (ℱ : Set (Σ d : ℕ, (Fin (2 * d) → ZMod 2) → ℂ))
    (hpol : (∀ s ∈ ℱ, IsUpPolXor3 s.2) ∨ (∀ s ∈ ℱ, IsDownPolXor3 s.2))
    (hclass : (∀ s ∈ ℱ, IsEOClassA s.2) ∨ (∀ s ∈ ℱ, IsEOClassP s.2)) :
    ∃ alg : EncodedEOGrid → GaussRat,
      ComputableInPolyTime alg encEncodedEOGrid encGaussRat ∧
      ∀ {n m : ℕ} (Ω : SignatureGrid (Fin n) (Fin m)) (G : EncodedEOGrid),
        G.Represents Ω →
        (∀ v : Fin n, (⟨Ω.halfArity v, Ω.sig v⟩ : Σ d : ℕ, (Fin (2 * d) → ZMod 2) → ℂ) ∈ ℱ) →
        grToComplex (alg G) = Ω.ceoEval := by
  rcases hclass with hA | hP
  · refine ⟨lpBasedEOAlgA, computableInPolyTime_lpBasedEOAlgA, fun Ω G hG hmem ↦ ?_⟩
    have hpol' : (∀ v, IsUpPolXor3 (Ω.sig v)) ∨ (∀ v, IsDownPolXor3 (Ω.sig v)) :=
      hpol.imp (fun h v ↦ h _ (hmem v)) (fun h v ↦ h _ (hmem v))
    exact prop_algorithm_correctness_A hG hpol' fun v ↦ hA _ (hmem v)
  · refine ⟨lpBasedEOAlgP, computableInPolyTime_lpBasedEOAlgP, fun Ω G hG hmem ↦ ?_⟩
    have hpol' : (∀ v, IsUpPolXor3 (Ω.sig v)) ∨ (∀ v, IsDownPolXor3 (Ω.sig v)) :=
      hpol.imp (fun h v ↦ h _ (hmem v)) (fun h v ↦ h _ (hmem v))
    exact prop_algorithm_correctness_P hG hpol' fun v ↦ hP _ (hmem v)

/-! ### Part 5: Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete arity-4 EO signature `g(x₀, x₁, x₂, x₃) = [x₀ ≠ x₃ ∧ x₁ ≠ x₂]` with support size `4`
(`0011, 0101, 1010, 1100`), belonging simultaneously to `Pol^↑(⊕_3) ∩ Pol^↓(⊕_3) ∩ EO^𝒜 ∩ EO^𝒫`. -/
def witnessSig (x : Fin (2 * 2) → ZMod 2) : ℂ :=
  if x 0 ≠ x 3 ∧ x 1 ≠ x 2 then 1 else 0

theorem witnessSig_isEOSignature : IsEOSignature witnessSig := by
  rw [isEOSignature_iff]
  intro x hx
  rw [Function.mem_support, witnessSig] at hx
  have hcond : x 0 ≠ x 3 ∧ x 1 ≠ x 2 := by
    by_contra h; exact hx (ite_eq_right h)
  rw [mem_hwEq_iff, hammingWeight_eq_sum_val, Fin.sum_univ_four]
  have h03 : (x 0).val + (x 3).val = 1 := by
    have h := hcond.1
    rcases zmod2_eq_zero_or_one (x 0) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (x 3) with h2 | h2
    all_goals rw [h1, h2] at h ⊢
    all_goals first | decide | exact absurd rfl h
  have h12 : (x 1).val + (x 2).val = 1 := by
    have h := hcond.2
    rcases zmod2_eq_zero_or_one (x 1) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (x 2) with h2 | h2
    all_goals rw [h1, h2] at h ⊢
    all_goals first | decide | exact absurd rfl h
  omega

private lemma witnessSig_xor3_closed {α β γ : Fin (2 * 2) → ZMod 2}
    (hα : α ∈ Function.support witnessSig) (hβ : β ∈ Function.support witnessSig)
    (hγ : γ ∈ Function.support witnessSig) :
    α + β + γ ∈ Function.support witnessSig := by
  have extract : ∀ x ∈ Function.support witnessSig, x 0 ≠ x 3 ∧ x 1 ≠ x 2 := fun x hx ↦ by
    rw [Function.mem_support, witnessSig] at hx
    by_contra h; exact hx (ite_eq_right h)
  obtain ⟨ha0, ha1⟩ := extract α hα
  obtain ⟨hb0, hb1⟩ := extract β hβ
  obtain ⟨hc0, hc1⟩ := extract γ hγ
  have hpair : ∀ i j : Fin 4, α i ≠ α j → β i ≠ β j → γ i ≠ γ j →
      (α + β + γ) i ≠ (α + β + γ) j := fun i j h1 h2 h3 ↦ by
    simp only [Pi.add_apply]
    rcases zmod2_eq_zero_or_one (α i) with a1 | a1 <;>
      rcases zmod2_eq_zero_or_one (α j) with a2 | a2 <;>
      rcases zmod2_eq_zero_or_one (β i) with b1 | b1 <;>
      rcases zmod2_eq_zero_or_one (β j) with b2 | b2 <;>
      rcases zmod2_eq_zero_or_one (γ i) with c1 | c1 <;>
      rcases zmod2_eq_zero_or_one (γ j) with c2 | c2
    all_goals rw [a1, a2] at h1; rw [b1, b2] at h2; rw [c1, c2] at h3; rw [a1, a2, b1, b2, c1, c2]
    all_goals first | decide | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
  rw [Function.mem_support, witnessSig,
    ite_eq_left ⟨hpair 0 3 ha0 hb0 hc0, hpair 1 2 ha1 hb1 hc1⟩]
  exact one_ne_zero

theorem witnessSig_isUpPolXor3 : IsUpPolXor3 witnessSig :=
  isUpPolXor3_iff.mpr fun _ hα _ hβ _ hγ ↦ Or.inl (witnessSig_xor3_closed hα hβ hγ)

theorem witnessSig_isDownPolXor3 : IsDownPolXor3 witnessSig :=
  isDownPolXor3_iff.mpr fun _ hα _ hβ _ hγ ↦ Or.inl (witnessSig_xor3_closed hα hβ hγ)

theorem witnessSig_isEOClassA : IsEOClassA witnessSig := by
  rw [isEOClassA_iff]
  refine ⟨witnessSig_isEOSignature, fun M ↦ ?_⟩
  rw [isClassA_iff]
  right
  let A : Fin 6 → AffineForm (2 * 2) := fun j ↦
    match h : j.1 with
    | 0 => ⟨![1, 0, 0, 1], 1⟩
    | 1 => ⟨![0, 1, 1, 0], 1⟩
    | k + 2 =>
      let i : Fin 4 := ⟨k, by omega⟩
      ⟨fun t ↦ (if t = i then 1 else 0) + (if t = M.mate i then 1 else 0), 1⟩
  refine ⟨1, one_ne_zero, 6, A, 0, Fin.elim0, fun x ↦ ?_⟩
  have hcond_iff : (∀ j : Fin 6, (A j).eval x = 0) ↔
      (x 0 ≠ x 3 ∧ x 1 ≠ x 2) ∧ x ∈ pairingSet M := by
    have h0_iff : (A 0).eval x = 0 ↔ x 0 ≠ x 3 := by
      rw [AffineForm.eval_eq]
      change (∑ i : Fin 4, (![1, 0, 0, 1] : Fin 4 → ZMod 2) i * x i) + 1 = 0 ↔ x 0 ≠ x 3
      rw [Fin.sum_univ_four]
      rcases zmod2_eq_zero_or_one (x 0) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (x 3) with h2 | h2 <;>
        simp [h1, h2, show (1 : ZMod 2) + 1 = 0 by decide]
    have h1_iff : (A 1).eval x = 0 ↔ x 1 ≠ x 2 := by
      rw [AffineForm.eval_eq]
      change (∑ i : Fin 4, (![0, 1, 1, 0] : Fin 4 → ZMod 2) i * x i) + 1 = 0 ↔ x 1 ≠ x 2
      rw [Fin.sum_univ_four]
      rcases zmod2_eq_zero_or_one (x 1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (x 2) with h2 | h2 <;>
        simp [h1, h2, show (1 : ZMod 2) + 1 = 0 by decide]
    have hM_iff : ∀ i : Fin 4, (A ⟨i.1 + 2, by omega⟩).eval x = 0 ↔ x (M.mate i) ≠ x i := by
      intro i
      simp only [AffineForm.eval_eq, A, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rcases zmod2_eq_zero_or_one (x i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (x (M.mate i)) with h2 | h2 <;>
        simp [h1, h2, show (1 : ZMod 2) + 1 = 0 by decide]
    constructor
    · intro h
      refine ⟨⟨h0_iff.mp (h 0), h1_iff.mp (h 1)⟩,
        mem_pairingSet_iff.mpr fun i ↦ (hM_iff i).mp (h ⟨i.1 + 2, by omega⟩)⟩
    · rintro ⟨⟨h0, h1⟩, hM⟩ j
      have hM' := mem_pairingSet_iff.mp hM
      fin_cases j
      · exact h0_iff.mpr h0
      · exact h1_iff.mpr h1
      · exact (hM_iff 0).mpr (hM' 0)
      · exact (hM_iff 1).mpr (hM' 1)
      · exact (hM_iff 2).mpr (hM' 2)
      · exact (hM_iff 3).mpr (hM' 3)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, mul_one]
  by_cases hM : x ∈ pairingSet M
  · rw [Set.indicator_of_mem hM, witnessSig]
    by_cases h01 : x 0 ≠ x 3 ∧ x 1 ≠ x 2
    · rw [ite_eq_left h01, ite_eq_left (hcond_iff.mpr ⟨h01, hM⟩)]
    · rw [ite_eq_right h01, ite_eq_right fun h ↦ h01 (hcond_iff.mp h).1]
  · rw [Set.indicator_of_notMem hM, ite_eq_right fun h ↦ hM (hcond_iff.mp h).2]

theorem witnessSig_isEOClassP : IsEOClassP witnessSig := by
  classical
  rw [isEOClassP_iff]
  refine ⟨witnessSig_isEOSignature, fun M ↦ ?_⟩
  rw [isClassP_iff]
  refine ⟨[PFactor.neq 0 3, PFactor.neq 1 2] ++
    (List.finRange 4).map (fun i : Fin 4 ↦ PFactor.neq (M.mate i) i), fun x ↦ ?_⟩
  simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, PFactor.eval_neq, neq2_eq_ite]
  have hMprod :
      (((List.finRange 4).map fun i : Fin 4 ↦ PFactor.neq (M.mate i) i).map
        fun g ↦ g.eval x).prod = if x ∈ pairingSet M then (1 : ℂ) else 0 := by
    by_cases hM : x ∈ pairingSet M
    · rw [ite_eq_left hM]
      refine List.prod_eq_one fun z hz ↦ ?_
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
      simp [PFactor.eval_neq, neq2_eq_ite, mem_pairingSet_iff.mp hM i]
    · rw [ite_eq_right hM]
      rw [mem_pairingSet_iff] at hM
      push Not at hM
      obtain ⟨i, hi⟩ := hM
      refine List.prod_eq_zero ?_
      refine List.mem_map.mpr ⟨PFactor.neq (M.mate i) i,
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
      simp [PFactor.eval_neq, neq2_eq_ite, hi]
  rw [hMprod]
  by_cases hM : x ∈ pairingSet M
  · rw [Set.indicator_of_mem hM, ite_eq_left hM, mul_one, witnessSig]
    by_cases h0 : x 0 ≠ x 3 <;> by_cases h1 : x 1 ≠ x 2 <;> simp [h0, h1]
  · rw [Set.indicator_of_notMem hM, ite_eq_right hM, mul_zero]

/-- Concrete non-degenerate 2-vertex, 4-edge `#EO` grid with 4 parallel edges between vertices `0`
and `1`, both carrying `witnessSig`. -/
def witnessGrid : SignatureGrid (Fin 2) (Fin 4) where
  halfArity := fun _ ↦ 2
  halfEdgeEquiv :=
    { toFun := fun eb ↦ ⟨eb.2, eb.1⟩
      invFun := fun vi ↦ (vi.2, vi.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  sig := fun _ ↦ witnessSig
  isEO := fun _ ↦ witnessSig_isEOSignature

/-- Concrete discrete encoding of `witnessGrid` as an `EncodedEOGrid`. -/
def witnessEncodedGrid : EncodedEOGrid :=
  let s : EncodedSupport :=
    [([false, false, true, true], (1, 0)),
     ([false, true, false, true], (1, 0)),
     ([true, false, true, false], (1, 0)),
     ([true, true, false, false], (1, 0))]
  ((2, [2, 2]),
   ([((0, 0), (1, 0)), ((0, 1), (1, 1)), ((0, 2), (1, 2)), ((0, 3), (1, 3))], [s, s]))

theorem witnessEncodedGrid_represents : witnessEncodedGrid.Represents witnessGrid where
  numVertices := rfl
  halfArities_length := rfl
  edgePorts_length := rfl
  supports_length := rfl
  halfArity_eq := fun v ↦ by fin_cases v <;> rfl
  edgePort_eq := fun e ↦ by fin_cases e <;> rfl
  support_nodup := fun v ↦ by fin_cases v <;> decide
  support_wf := fun v p hp ↦ by
    fin_cases v <;>
      (simp only [witnessEncodedGrid, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, List.mem_cons, List.not_mem_nil,
        or_false] at hp
       rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩)
  support_spec := fun v α ↦ by
    dsimp only [witnessGrid] at α ⊢
    have hv_eq : witnessEncodedGrid.2.2.getD v.1 [] =
        [([false, false, true, true], (1, 0)),
         ([false, true, false, true], (1, 0)),
         ([true, false, true, false], (1, 0)),
         ([true, true, false, false], (1, 0))] := by
      fin_cases v <;> rfl
    rw [hv_eq]
    have hbits : bitsOfFin α =
        [decide (α 0 = 1), decide (α 1 = 1), decide (α 2 = 1), decide (α 3 = 1)] :=
      bitsOfFin_four α
    change (witnessSig α ≠ 0 ↔ _) ∧ _
    constructor
    · rw [witnessSig, hbits]
      rcases zmod2_eq_zero_or_one (α 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (α 1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (α 2) with h2 | h2 <;>
        rcases zmod2_eq_zero_or_one (α 3) with h3 | h3 <;>
        simp [h0, h1, h2, h3]
    · intro w hw
      rw [hbits] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq,
        and_true] at hw
      rw [witnessSig]
      rcases zmod2_eq_zero_or_one (α 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (α 1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (α 2) with h2 | h2 <;>
        rcases zmod2_eq_zero_or_one (α 3) with h3 | h3 <;>
        simp only [h0, h1, h2, h3, zero_ne_one, decide_false, decide_true,
          Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, false_or, or_false,
          and_false, and_true] at hw ⊢
      all_goals (subst hw; rw [grToComplex_one]; simp)

theorem witnessGrid_ceoEval : witnessGrid.ceoEval = 4 := by
  rw [witnessGrid.ceoEval_eq_sum_all]
  have hterm : ∀ σ : Fin 4 → ZMod 2,
      (∏ v : Fin 2, witnessGrid.sig v (witnessGrid.restrictAt σ v)) =
        if σ 0 ≠ σ 3 ∧ σ 1 ≠ σ 2 then (1 : ℂ) else 0 := by
    intro σ
    rw [Fin.prod_univ_two]
    have h0 : witnessGrid.restrictAt σ 0 = σ := by
      funext i; exact SignatureGrid.restrictAt_halfEdgeEquiv_zero witnessGrid σ i
    have h1 : witnessGrid.restrictAt σ 1 = fun i ↦ σ i + 1 := by
      funext i; exact SignatureGrid.restrictAt_halfEdgeEquiv_one witnessGrid σ i
    change witnessSig (witnessGrid.restrictAt σ 0) * witnessSig (witnessGrid.restrictAt σ 1) = _
    rw [h0, h1, witnessSig, witnessSig]
    rcases zmod2_eq_zero_or_one (σ 0) with a0 | a0 <;>
      rcases zmod2_eq_zero_or_one (σ 1) with a1 | a1 <;>
      rcases zmod2_eq_zero_or_one (σ 2) with a2 | a2 <;>
      rcases zmod2_eq_zero_or_one (σ 3) with a3 | a3 <;>
      simp [a0, a1, a2, a3, show (1 : ZMod 2) + 1 = 0 by decide]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter fun σ : Fin 4 → ZMod 2 ↦ σ 0 ≠ σ 3 ∧ σ 1 ≠ σ 2).card = 4 := by
    decide
  rw [hcard]
  norm_num

/-- **Unconditional non-degenerate joint-hypothesis non-vacuity witness**: `witnessGrid` (`n = 2`,
`m = 4`, `#EO = 4 ≠ 0`) simultaneously satisfies all hypotheses of Proposition 3.5 and Theorem 1.1,
and both branches of Algorithm 1 evaluate it to `4`. -/
theorem witness_nonvacuity :
    witnessEncodedGrid.Represents witnessGrid ∧
    (polytope witnessGrid).Nonempty ∧
    (∀ v : Fin 2, IsUpPolXor3 (witnessGrid.sig v)) ∧
    (∀ v : Fin 2, IsDownPolXor3 (witnessGrid.sig v)) ∧
    (∀ v : Fin 2, IsEOClassA (witnessGrid.sig v)) ∧
    (∀ v : Fin 2, IsEOClassP (witnessGrid.sig v)) ∧
    witnessGrid.ceoEval = 4 ∧
    grToComplex (lpBasedEOAlgA witnessEncodedGrid) = 4 ∧
    grToComplex (lpBasedEOAlgP witnessEncodedGrid) = 4 := by
  have hne : (polytope witnessGrid).Nonempty := by
    by_contra hemp
    have h0 := ceoEval_eq_zero_of_polytope_empty hemp
    rw [witnessGrid_ceoEval] at h0
    norm_num at h0
  have hup : ∀ v : Fin 2, IsUpPolXor3 (witnessGrid.sig v) := fun _ ↦ witnessSig_isUpPolXor3
  have hdown : ∀ v : Fin 2, IsDownPolXor3 (witnessGrid.sig v) := fun _ ↦ witnessSig_isDownPolXor3
  have hA : ∀ v : Fin 2, IsEOClassA (witnessGrid.sig v) := fun _ ↦ witnessSig_isEOClassA
  have hP : ∀ v : Fin 2, IsEOClassP (witnessGrid.sig v) := fun _ ↦ witnessSig_isEOClassP
  have halgA : grToComplex (lpBasedEOAlgA witnessEncodedGrid) = 4 := by
    rw [prop_algorithm_correctness_A witnessEncodedGrid_represents (Or.inl hup) hA,
      witnessGrid_ceoEval]
  have halgP : grToComplex (lpBasedEOAlgP witnessEncodedGrid) = 4 := by
    rw [prop_algorithm_correctness_P witnessEncodedGrid_represents (Or.inl hup) hP,
      witnessGrid_ceoEval]
  exact ⟨witnessEncodedGrid_represents, hne, hup, hdown, hA, hP, witnessGrid_ceoEval, halgA, halgP⟩

end NonVacuityWitness

end Papers.arxiv_2607_27961
