module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeonseok Lee, "Separation Logic for Memory
   Conflict Detection in High-Level Synthesis", arXiv:2607.07126,
   https://arxiv.org/abs/2607.07126. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07126.BankPredicates

import Mathlib.Tactic.Basic

/-!
# Conflict-Free Unrolling, SMT Translation, Fallback, and Theorem 1

Formalizes Sections 4, 5, and 6 (`main.tex:575-844`) of Yeonseok Lee, *Separation Logic for
Memory Conflict Detection in High-Level Synthesis* (`arXiv:2607.07126`):

- **Section 4.1 (`main.tex:577-611`)**: Conflict-Free Unrolling condition
  `cfu(E, A, N) = ⊛_{i=1}^{U} bank(B(expr_i, N), A, N)` as a syntactic `Spatial` formula
  (`cfuSpatial`) with exact heaplet-disjointness characterization (`cfuSpatial_sat_iff`).
- **Section 4.2 (`main.tex:613-631`)**: Spatial Collapse as Conflict Detection
  (`cfu_spatial_collapse`, `cfu_spatial_collapse_inBounds`): concurrent accesses targeting the
  same non-empty bank yield `cfu(E, A, N) ⇒ ⊥`.
- **Section 5.1 (`main.tex:761-781`)**: Algebraic translation function
  `T(π ⊢ cfu(K, A, N)) = (π ⇒ ⋀_{1 ≤ i < j ≤ U} k_i ≠ k_j)` (`translateVC`) and the
  soundness-and-completeness equivalence on in-bounds traces
  (`translateVC_valid_iff_cfu_satisfiable`).
- **Section 5.2 (`main.tex:783-803`)**: SMT verification status (`SmtStatus`), scheduler
  permission mapping `M(S)` (`permissionMap`), conservative sequential fallback, and end-to-end
  collision freedom (`conservative_fallback_safety`).
- **Section 6 (`main.tex:805-844`)**: **Theorem 1 (Hardware Safety via Spatial Soundness)**
  (`hardwareSafety_via_spatialSoundness`) and its physical-array framing strengthening
  (`hardwareSafety_with_arrayFrame`), together with intended-domain non-vacuity witnesses
  including unbounded symbolic non-affine cyclic indexing `(x · Y + y + i) mod N` (`main.tex:459`).
-/

public section

namespace Papers.arxiv_2607_07126

universe u v w

/-! ## Conflict-Free Unrolling (CFU) Condition (`main.tex:577-611`) -/

/-- Syntactic Conflict-Free Unrolling (CFU) spatial assertion (`main.tex:602`):
`cfu(E, A, N) = ⊛_{i=1}^{U} bank(B(expr_i, N), A, N)`. -/
def cfuSpatial {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) (A : ArrID) {U : ℕ}
    (E : Fin U → Expr Reg Reg') (N : ℕ) : Spatial Reg Reg' ArrID :=
  Spatial.bigSepFin fun i ↦ .bank (bankMapExpr Γ A (E i) N) A (.const N)

/-- Exact domain characterization of `cfuSpatial` when every access offset `E i` evaluates to
`idx i` in store `s`: `cfu(E, A, N)` holds on heap `H` iff the targeted bank domains are pairwise
disjoint and `H.keys` equals their union. -/
theorem cfuSpatial_sat_iff {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) (A : ArrID) {U N : ℕ}
    (E : Fin U → Expr Reg Reg') (hv : ValidPartition N (Γ A).capacity (Γ A).scheme)
    {s : Store Reg Reg'} {idx : Fin U → ℕ}
    (hEval : ∀ i, (E i).evalNat s = some (idx i)) (H : Heap) :
    (cfuSpatial Γ A E N).Sat Γ s H ↔
      ((Finset.univ : Finset (Fin U)) : Set (Fin U)).PairwiseDisjoint
        (fun i ↦ bankAddrs Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N)) ∧
      H.keys = Finset.univ.biUnion
        (fun i ↦ bankAddrs Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N)) := by
  unfold cfuSpatial
  rw [Spatial.bigSepFin_sat_iff]
  have hchar : ∀ i ∈ (Finset.univ : Finset (Fin U)), ∀ h : Heap,
      (Spatial.bank (bankMapExpr Γ A (E i) N) A (.const N)).Sat Γ s h ↔
        h.keys = bankAddrs Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N) := by
    intro i _ h
    rw [Spatial.sat_bank_iff]
    have hki : (bankMapExpr Γ A (E i) N).evalNat s =
        some (bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N) :=
      bankMapExpr_evalNat Γ A hv (hEval i)
    constructor
    · rintro ⟨k, N', hk, hN', hb⟩
      rw [hki] at hk
      rw [Expr.evalNat_const] at hN'
      cases hk
      cases hN'
      exact (bankPred_iff_keys Γ A hv.banks_pos _ h).mp hb
    · intro hkeys
      exact ⟨bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N, N, hki,
        Expr.evalNat_const s N, (bankPred_iff_keys Γ A hv.banks_pos _ h).mpr hkeys⟩
  exact bigSep_iff_of_keys hchar H

/-! ## Spatial Collapse as Conflict Detection (`main.tex:613-631`) -/

/-- **Spatial Collapse** (`main.tex:626-629`): if two distinct concurrent accesses `i ≠ j` map to
the same physical bank `k` whose address domain is non-empty, then `cfu(E, A, N)` collapses to `⊥`
(no spatial heap `H` can satisfy it). -/
theorem cfu_spatial_collapse {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) (A : ArrID) {U N : ℕ}
    (E : Fin U → Expr Reg Reg') (hv : ValidPartition N (Γ A).capacity (Γ A).scheme)
    {s : Store Reg Reg'} {idx : Fin U → ℕ}
    (hEval : ∀ i, (E i).evalNat s = some (idx i))
    {i j : Fin U} (hij : i ≠ j)
    (hcol : bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N =
      bankMapVal (Γ A).scheme (Γ A).capacity (idx j) N)
    (hne : (bankAddrs Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N)).Nonempty)
    (H : Heap) :
    ¬ (cfuSpatial Γ A E N).Sat Γ s H := by
  intro hsat
  have hpw := ((cfuSpatial_sat_iff Γ A E hv hEval H).mp hsat).1
  have hdisj := hpw (Finset.mem_coe.mpr (Finset.mem_univ i))
    (Finset.mem_coe.mpr (Finset.mem_univ j)) hij
  change Disjoint (bankAddrs Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N))
    (bankAddrs Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity (idx j) N)) at hdisj
  rw [← hcol] at hdisj
  rcases hne with ⟨l, hl⟩
  exact Finset.disjoint_left.mp hdisj hl hl

/-- Spatial Collapse for in-bounds accesses (`main.tex:626-629`): whenever two distinct concurrent
accesses `i ≠ j` target the same bank and `idx i < M`, the targeted bank is automatically
non-empty and `cfu(E, A, N)` collapses to `⊥`. -/
theorem cfu_spatial_collapse_inBounds {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) (A : ArrID) {U N : ℕ}
    (E : Fin U → Expr Reg Reg') (hv : ValidPartition N (Γ A).capacity (Γ A).scheme)
    {s : Store Reg Reg'} {idx : Fin U → ℕ}
    (hEval : ∀ i, (E i).evalNat s = some (idx i))
    {i j : Fin U} (hij : i ≠ j) (hbound : idx i < (Γ A).capacity)
    (hcol : bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N =
      bankMapVal (Γ A).scheme (Γ A).capacity (idx j) N)
    (H : Heap) :
    ¬ (cfuSpatial Γ A E N).Sat Γ s H :=
  cfu_spatial_collapse Γ A E hv hEval hij hcol (bankAddrs_nonempty_of_bankMapVal Γ A hv hbound) H

/-! ## Algebraic Translation `T` to SMT Verification Conditions (`main.tex:759-781`) -/

/-- First-order Verification Condition `premise ⇒ conclusion` dispatched to an SMT oracle
(`main.tex:767, 822`). -/
@[ext]
structure VerificationCondition (Reg : Type u) (Reg' : Type v) : Type (max u v) where
  /-- Pure LLVM IR path condition `π`. -/
  premise : Pure Reg Reg'
  /-- Pure algebraic safety obligation (pairwise bank index disequalities). -/
  conclusion : Pure Reg Reg'
  deriving DecidableEq, Repr

/-- Semantic validity of a Verification Condition across all monotonic SSA stores `s`
(`Valid(π ⇒ conclusion)`, `main.tex:822`). -/
def VerificationCondition.Valid {Reg : Type u} {Reg' : Type v}
    (vc : VerificationCondition Reg Reg') : Prop :=
  ∀ s : Store Reg Reg', vc.premise.Sat s → vc.conclusion.Sat s

/-- Helper building the conjunction `⋀_{j ∈ l} (e ≠ ks j)` in `Pure`. -/
def neqAgainst {Reg : Type u} {Reg' : Type v} {U : ℕ}
    (e : Expr Reg Reg') (ks : Fin U → Expr Reg Reg') : List (Fin U) → Pure Reg Reg'
  | [] => .tt
  | j :: js => .and (.ne e (ks j)) (neqAgainst e ks js)

/-- Helper building the syntactic pairwise inequality matrix `⋀_{i < j} (ks i ≠ ks j)` over a
list of indices. -/
def pairwiseNeqList {Reg : Type u} {Reg' : Type v} {U : ℕ}
    (ks : Fin U → Expr Reg Reg') : List (Fin U) → Pure Reg Reg'
  | [] => .tt
  | i :: is => .and (neqAgainst (ks i) ks is) (pairwiseNeqList ks is)

/-- Syntactic pairwise disequality conjunction `⋀_{1 ≤ i < j ≤ U} (k_i ≠ k_j)` (`main.tex:767`). -/
def pairwiseNeq {Reg : Type u} {Reg' : Type v} {U : ℕ}
    (ks : Fin U → Expr Reg Reg') : Pure Reg Reg' :=
  pairwiseNeqList ks (List.finRange U)

private theorem neqAgainst_sat_iff {Reg : Type u} {Reg' : Type v} {U : ℕ}
    (s : Store Reg Reg') (e : Expr Reg Reg') (ks : Fin U → Expr Reg Reg') :
    ∀ l : List (Fin U), (neqAgainst e ks l).Sat s ↔ ∀ j ∈ l, (Pure.ne e (ks j)).Sat s
  | [] => by simp [neqAgainst]
  | j :: js => by
    rw [neqAgainst, Pure.sat_and_iff, neqAgainst_sat_iff s e ks js]
    simp

private theorem pairwiseNeqList_sat_iff {Reg : Type u} {Reg' : Type v} {U : ℕ}
    (s : Store Reg Reg') (ks : Fin U → Expr Reg Reg') :
    ∀ l : List (Fin U), l.Pairwise (· < ·) →
      ((pairwiseNeqList ks l).Sat s ↔
        ∀ i ∈ l, ∀ j ∈ l, i < j → (Pure.ne (ks i) (ks j)).Sat s)
  | [], _ => by simp [pairwiseNeqList]
  | a :: tl, hpw => by
    have ⟨ha, htl⟩ := List.pairwise_cons.mp hpw
    rw [pairwiseNeqList, Pure.sat_and_iff, neqAgainst_sat_iff, pairwiseNeqList_sat_iff s ks tl htl]
    constructor
    · rintro ⟨h1, h2⟩ i hi j hj hij
      rcases List.mem_cons.mp hi with rfl | hitl <;>
      rcases List.mem_cons.mp hj with rfl | hjtl
      · exact absurd hij (lt_irrefl _)
      · exact h1 j hjtl
      · exact absurd (lt_trans (ha i hitl) hij) (lt_irrefl _)
      · exact h2 i hitl j hjtl hij
    · intro h
      refine ⟨fun j hj ↦ h a List.mem_cons_self j (List.mem_cons_of_mem a hj) (ha j hj),
        fun i hi j hj hij ↦
          h i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) hij⟩

/-- Semantic characterization of `pairwiseNeq`: it holds in store `s` iff `k_i ≠ k_j` holds in `s`
for all `i < j`. -/
theorem pairwiseNeq_sat_iff {Reg : Type u} {Reg' : Type v} {U : ℕ}
    (s : Store Reg Reg') (ks : Fin U → Expr Reg Reg') :
    (pairwiseNeq ks).Sat s ↔ ∀ i j : Fin U, i < j → (Pure.ne (ks i) (ks j)).Sat s := by
  have hpw : (List.finRange U).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp [hab]
  rw [pairwiseNeq, pairwiseNeqList_sat_iff s ks (List.finRange U) hpw]
  simp [List.mem_finRange]

/-- Symmetric form of `pairwiseNeq_sat_iff`: for all `i ≠ j`, `k_i ≠ k_j` holds in `s`. -/
theorem pairwiseNeq_sat_iff_ne {Reg : Type u} {Reg' : Type v} {U : ℕ}
    (s : Store Reg Reg') (ks : Fin U → Expr Reg Reg') :
    (pairwiseNeq ks).Sat s ↔ ∀ i j : Fin U, i ≠ j → (Pure.ne (ks i) (ks j)).Sat s := by
  rw [pairwiseNeq_sat_iff]
  constructor
  · intro h i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h i j hlt
    · rcases (Pure.sat_ne_iff s (ks j) (ks i)).mp (h j i hgt) with ⟨v₁, v₂, h₁, h₂, hne⟩
      exact (Pure.sat_ne_iff s (ks i) (ks j)).mpr ⟨v₂, v₁, h₂, h₁, hne.symm⟩
  · intro h i j hlt
    exact h i j (ne_of_lt hlt)

/-- Algebraic translation function `T(π ⊢ cfu(K, A, N))` (`main.tex:767`):
maps path condition `π` and symbolic bank indices `K = {k_1, ..., k_U}` to the SMT Verification
Condition `π ⇒ ⋀_{1 ≤ i < j ≤ U} (k_i ≠ k_j)`. -/
def translateVC {Reg : Type u} {Reg' : Type v} {U : ℕ}
    (π : Pure Reg Reg') (K : Fin U → Expr Reg Reg') : VerificationCondition Reg Reg' :=
  ⟨π, pairwiseNeq K⟩

/-- **Algebraic–Spatial Equivalence** (`main.tex:778`):
When every execution trace `s ⊨ π` evaluates all `U` array access offsets to valid in-bounds
indices `< M`, validity of the SMT Verification Condition `T(π ⊢ cfu(K, A, N))` is strictly
equivalent to spatial satisfiability of `cfu(E, A, N)` (absence of collapse to `⊥`) across all
valid execution traces `s ⊨ π`. -/
theorem translateVC_valid_iff_cfu_satisfiable
    {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) (A : ArrID) {U N : ℕ}
    (E : Fin U → Expr Reg Reg') (π : Pure Reg Reg')
    (hv : ValidPartition N (Γ A).capacity (Γ A).scheme)
    (hInBounds : ∀ s : Store Reg Reg', π.Sat s →
      ∀ i : Fin U, ∃ idx < (Γ A).capacity, (E i).evalNat s = some idx) :
    (translateVC π (fun i ↦ bankMapExpr Γ A (E i) N)).Valid ↔
      ∀ s : Store Reg Reg', π.Sat s → ∃ H : Heap, (cfuSpatial Γ A E N).Sat Γ s H := by
  constructor
  · intro hvc s hπ
    choose idx hidx_lt hEval using hInBounds s hπ
    have hneq : ∀ i j : Fin U, i ≠ j →
        bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N ≠
        bankMapVal (Γ A).scheme (Γ A).capacity (idx j) N := by
      have hpws := (pairwiseNeq_sat_iff_ne s _).mp (hvc s hπ)
      intro i j hij
      rcases (Pure.sat_ne_iff s _ _).mp (hpws i j hij) with ⟨v₁, v₂, hv₁, hv₂, hne⟩
      have hk₁ := Expr.eval_of_evalNat (bankMapExpr_evalNat Γ A hv (hEval i))
      have hk₂ := Expr.eval_of_evalNat (bankMapExpr_evalNat Γ A hv (hEval j))
      rw [hk₁] at hv₁
      rw [hk₂] at hv₂
      cases hv₁
      cases hv₂
      intro heq
      exact hne (by rw [heq])
    let D : Fin U → Finset Loc :=
      fun i ↦ bankAddrs Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N)
    let H : Heap := Heap.constOn (Finset.univ.biUnion D) (.int 0)
    refine ⟨H, (cfuSpatial_sat_iff Γ A E hv hEval H).mpr ⟨?_, Heap.keys_constOn _ _⟩⟩
    intro i _ j _ hij
    exact bankAddrs_disjoint_of_bankMapVal Γ A hv (hneq i j hij)
  · intro hsat s hπ
    choose idx hidx_lt hEval using hInBounds s hπ
    rcases hsat s hπ with ⟨H, hH⟩
    change (pairwiseNeq (fun i ↦ bankMapExpr Γ A (E i) N)).Sat s
    rw [pairwiseNeq_sat_iff_ne]
    intro i j hij
    have hk₁ := Expr.eval_of_evalNat (bankMapExpr_evalNat Γ A hv (hEval i))
    have hk₂ := Expr.eval_of_evalNat (bankMapExpr_evalNat Γ A hv (hEval j))
    refine (Pure.sat_ne_iff s _ _).mpr ⟨_, _, hk₁, hk₂, ?_⟩
    intro heq
    have hval : bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N =
        bankMapVal (Γ A).scheme (Γ A).capacity (idx j) N := by
      injection heq with hz
      exact Int.ofNat.inj hz
    exact cfu_spatial_collapse_inBounds Γ A E hv hEval hij (hidx_lt i) hval H hH

/-! ## Conservative Fallback and RTL Hardware Scheduling (`main.tex:783-844`) -/

/-- Verification status returned by an SMT oracle (`S ∈ {Sat, Unsat, Unknown, T_out}`,
`main.tex:787-795`). Following the paper, `sat` denotes that the SMT solver validated the VC. -/
inductive SmtStatus : Type where
  /-- Verification Condition validated by the SMT solver. -/
  | sat
  /-- Verification Condition falsified (bank collision detected). -/
  | unsat
  /-- Solver returned `Unknown` (e.g., undecidable non-linear integer arithmetic). -/
  | unknown
  /-- Deterministic synthesis timeout (`T_out`). -/
  | timeout
  deriving DecidableEq, Repr

/-- Scheduler synthesis mode output by the permission mapping `M(S)` (`main.tex:788-795`). -/
inductive ScheduleMode : Type where
  /-- Synthesize all `U` accesses concurrently in parallel RTL within a single clock cycle. -/
  | parallel
  /-- Conservative fallback: serialize accesses across distinct clock cycles with stall logic. -/
  | sequential
  deriving DecidableEq, Repr

/-- Scheduler permission mapping `M(S)` (`main.tex:790-795`): permits parallel synthesis strictly
on `S = Sat`, and deterministically falls back to `Sequential` on `Unsat`, `Unknown`, or `T_out`. -/
def permissionMap : SmtStatus → ScheduleMode
  | .sat => .parallel
  | .unsat | .unknown | .timeout => .sequential

/-- Soundness contract of an SMT oracle: returning `.sat` certifies validity of the VC. -/
def SoundSmtOracle {Reg : Type u} {Reg' : Type v}
    (oracle : VerificationCondition Reg Reg' → SmtStatus) : Prop :=
  ∀ vc : VerificationCondition Reg Reg', oracle vc = .sat → vc.Valid

/-- Clock-cycle assignment for `U` duplicated memory instructions in synthesized RTL. -/
abbrev RtlSchedule (U : ℕ) : Type := Fin U → ℕ

/-- Parallel RTL schedule: all `U` concurrent memory instructions execute in clock cycle `0`. -/
def parallelSchedule (U : ℕ) : RtlSchedule U := fun _ ↦ 0

/-- Sequential fallback RTL schedule (`Fig. 4`, `main.tex:728-744`): memory instruction `i` executes
in dedicated clock cycle `i.val`, preventing simultaneous access to any single-ported bank. -/
def sequentialSchedule (U : ℕ) : RtlSchedule U := fun i ↦ i.val

/-- Schedule selected by the HLS scheduler from the permission mapping mode. -/
def synthSchedule (U : ℕ) : ScheduleMode → RtlSchedule U
  | .parallel => parallelSchedule U
  | .sequential => sequentialSchedule U

/-- RTL structural hardware safety predicate (`main.tex:839-843`): under execution trace `s`, no
two distinct memory operations `i ≠ j` scheduled in the same clock cycle (`sched i = sched j`)
access the same physical memory bank or any overlapping physical SRAM address domain. -/
def BankCollisionFree {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) (A : ArrID) {U : ℕ}
    (E : Fin U → Expr Reg Reg') (N : ℕ)
    (s : Store Reg Reg') (sched : RtlSchedule U) : Prop :=
  ∀ i j : Fin U, i ≠ j → sched i = sched j →
    ∀ idxᵢ idxⱼ : ℕ, (E i).evalNat s = some idxᵢ → (E j).evalNat s = some idxⱼ →
      bankMapVal (Γ A).scheme (Γ A).capacity idxᵢ N ≠
        bankMapVal (Γ A).scheme (Γ A).capacity idxⱼ N ∧
      Disjoint (bankAddrs Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity idxᵢ N))
        (bankAddrs Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity idxⱼ N))

/-- The sequential fallback schedule is unconditionally free of structural memory bank
collisions (`main.tex:802`). -/
theorem sequentialSchedule_collisionFree {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) (A : ArrID) {U : ℕ}
    (E : Fin U → Expr Reg Reg') (N : ℕ) (s : Store Reg Reg') :
    BankCollisionFree Γ A E N s (sequentialSchedule U) := by
  intro i j hij hcyc
  exact absurd (Fin.ext hcyc) hij

/-! ## Theorem 1: Hardware Safety via Spatial Soundness (`main.tex:805-844`) -/

/-- **Theorem 1 (Hardware Safety via Spatial Soundness)** (`main.tex:811-844`):
Let `E` be `U` concurrent memory accesses targeting an array `A` partitioned into `N` banks
(`ValidPartition N (Γ A).capacity (Γ A).scheme`), evaluated under a pure LLVM IR path condition
`π`, with symbolic bank indices `K_i = B(E_i, N)`. If the translated algebraic Verification
Condition `T(π ⊢ cfu(K, A, N))` is valid, then for every valid monotonic execution trace `s ⊨ π`
on which each offset `E_i` evaluates to `idx_i`:
1. (**Step 1 — Algebraic Satisfaction**) all evaluated bank indices `B(idx_i, N)` are pairwise
   distinct;
2. (**Steps 2 & 3 — Spatial Expansion & Disjointness**) there exists a spatial heap `H` satisfying
   `cfu(E, A, N)` decomposed into `U` pairwise disjoint bank heaplets `f i ⊨ bank(B(idx_i, N))`;
3. (**Step 4 — Hardware Synthesis Translation**) the synthesized parallel RTL schedule is strictly
   free of structural memory bank collisions. -/
theorem hardwareSafety_via_spatialSoundness
    {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) (A : ArrID) {U N : ℕ}
    (E : Fin U → Expr Reg Reg') (π : Pure Reg Reg')
    (hv : ValidPartition N (Γ A).capacity (Γ A).scheme)
    (hvc : (translateVC π (fun i ↦ bankMapExpr Γ A (E i) N)).Valid)
    {s : Store Reg Reg'} (hπ : π.Sat s)
    {idx : Fin U → ℕ} (hEval : ∀ i, (E i).evalNat s = some (idx i)) :
    (∀ i j : Fin U, i ≠ j →
      bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N ≠
      bankMapVal (Γ A).scheme (Γ A).capacity (idx j) N) ∧
    (∃ H : Heap, (cfuSpatial Γ A E N).Sat Γ s H ∧
      ∃ f : Fin U → Heap,
        (∀ i : Fin U,
          bankPred Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N) (f i)) ∧
        (∀ i j : Fin U, i ≠ j → (f i).Disjoint (f j)) ∧
        (∀ l : Loc, l ∈ H ↔ ∃ i : Fin U, l ∈ f i)) ∧
    BankCollisionFree Γ A E N s (parallelSchedule U) := by
  -- Step 1: Algebraic Satisfaction via modus ponens from VC validity and s ⊨ π.
  have hstep1 : ∀ i j : Fin U, i ≠ j →
      bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N ≠
      bankMapVal (Γ A).scheme (Γ A).capacity (idx j) N := by
    have hpws := (pairwiseNeq_sat_iff_ne s _).mp (hvc s hπ)
    intro i j hij
    rcases (Pure.sat_ne_iff s _ _).mp (hpws i j hij) with ⟨v₁, v₂, hv₁, hv₂, hne⟩
    have hk₁ := Expr.eval_of_evalNat (bankMapExpr_evalNat Γ A hv (hEval i))
    have hk₂ := Expr.eval_of_evalNat (bankMapExpr_evalNat Γ A hv (hEval j))
    rw [hk₁] at hv₁
    rw [hk₂] at hv₂
    cases hv₁
    cases hv₂
    intro heq
    exact hne (by rw [heq])
  -- Steps 2 & 3: Spatial Expansion and Mutual Disjointness of Bank Heaplets.
  let D : Fin U → Finset Loc :=
    fun i ↦ bankAddrs Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N)
  have hpw : ((Finset.univ : Finset (Fin U)) : Set (Fin U)).PairwiseDisjoint D := by
    intro i _ j _ hij
    exact bankAddrs_disjoint_of_bankMapVal Γ A hv (hstep1 i j hij)
  let H : Heap := Heap.constOn (Finset.univ.biUnion D) (.int 0)
  have hH_keys : H.keys = Finset.univ.biUnion D := Heap.keys_constOn _ _
  have hcfu : (cfuSpatial Γ A E N).Sat Γ s H :=
    (cfuSpatial_sat_iff Γ A E hv hEval H).mpr ⟨hpw, hH_keys⟩
  let f : Fin U → Heap := fun i ↦ H.restrict (D i)
  have hf_bank : ∀ i : Fin U,
      bankPred Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N) (f i) := by
    intro i
    rw [bankPred_iff_keys Γ A hv.banks_pos]
    rw [Heap.keys_restrict, hH_keys, Finset.inter_eq_right]
    exact Finset.subset_biUnion_of_mem D (Finset.mem_univ i)
  have hf_disj : ∀ i j : Fin U, i ≠ j → (f i).Disjoint (f j) := by
    intro i j hij
    exact Heap.disjoint_restrict H (hpw (Finset.mem_coe.mpr (Finset.mem_univ i))
      (Finset.mem_coe.mpr (Finset.mem_univ j)) hij)
  have hf_cover : ∀ l : Loc, l ∈ H ↔ ∃ i : Fin U, l ∈ f i := by
    intro l
    constructor
    · intro hl
      have hlk : l ∈ Finset.univ.biUnion D := hH_keys ▸ Finmap.mem_keys.mpr hl
      rcases Finset.mem_biUnion.mp hlk with ⟨i, _, hli⟩
      exact ⟨i, (Heap.mem_restrict H (D i) l).mpr ⟨hli, hl⟩⟩
    · rintro ⟨i, hli⟩
      exact ((Heap.mem_restrict H (D i) l).mp hli).2
  -- Step 4: Hardware Synthesis Translation to Collision-Free Parallel RTL.
  have hstep4 : BankCollisionFree Γ A E N s (parallelSchedule U) := by
    intro i j hij _ idxᵢ idxⱼ hEi hEj
    have hi : idxᵢ = idx i := Option.some.inj (hEi.symm.trans (hEval i))
    have hj : idxⱼ = idx j := Option.some.inj (hEj.symm.trans (hEval j))
    subst hi
    subst hj
    have hne := hstep1 i j hij
    exact ⟨hne, bankAddrs_disjoint_of_bankMapVal Γ A hv hne⟩
  exact ⟨hstep1, ⟨H, hcfu, f, hf_bank, hf_disj, hf_cover⟩, hstep4⟩

/-- Physical SRAM framing refinement of Theorem 1: given any physical array heap `H_arr`
satisfying `arr(A)` and in-bounds offsets `idx i < M`, the `U` concurrent banks accessed under
`cfu(E, A, N)` carve out a disjoint sub-heap `H` of `H_arr` with an explicit frame `H_frame`,
such that each accessed address `(Γ A).base + idx i` lies in its dedicated bank heaplet `f i`. -/
theorem hardwareSafety_with_arrayFrame
    {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) (A : ArrID) {U N : ℕ}
    (E : Fin U → Expr Reg Reg') (π : Pure Reg Reg')
    (hv : ValidPartition N (Γ A).capacity (Γ A).scheme)
    (hvc : (translateVC π (fun i ↦ bankMapExpr Γ A (E i) N)).Valid)
    {s : Store Reg Reg'} (hπ : π.Sat s)
    {idx : Fin U → ℕ} (hEval : ∀ i, (E i).evalNat s = some (idx i))
    (hBounds : ∀ i : Fin U, idx i < (Γ A).capacity)
    {H_arr : Heap} (hArr : (Spatial.arr A : Spatial Reg Reg' ArrID).Sat Γ s H_arr) :
    ∃ H H_frame : Heap,
      H.Disjoint H_frame ∧ H_arr = H ∪ H_frame ∧
      (cfuSpatial Γ A E N).Sat Γ s H ∧
      ∃ f : Fin U → Heap,
        (∀ i : Fin U,
          bankPred Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N) (f i)) ∧
        (∀ i j : Fin U, i ≠ j → (f i).Disjoint (f j)) ∧
        (∀ i : Fin U, (Γ A).base + idx i ∈ f i) := by
  have hmain := hardwareSafety_via_spatialSoundness Γ A E π hv hvc hπ hEval
  have hstep1 := hmain.1
  let D : Fin U → Finset Loc :=
    fun i ↦ bankAddrs Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N)
  have hpw : ((Finset.univ : Finset (Fin U)) : Set (Fin U)).PairwiseDisjoint D := by
    intro i _ j _ hij
    exact bankAddrs_disjoint_of_bankMapVal Γ A hv (hstep1 i j hij)
  have hArrKeys : H_arr.keys = arrAddrs Γ A :=
    (arrPred_iff_keys Γ A H_arr).mp ((Spatial.sat_arr_iff Γ s A H_arr).mp hArr)
  have hSub : Finset.univ.biUnion D ⊆ H_arr.keys := by
    rw [hArrKeys, ← biUnion_bankAddrs_eq_arrAddrs Γ A hv]
    intro l hl
    rcases Finset.mem_biUnion.mp hl with ⟨i, _, hli⟩
    exact Finset.mem_biUnion.mpr ⟨bankMapVal (Γ A).scheme (Γ A).capacity (idx i) N,
      Finset.mem_range.mpr (bankMapVal_lt hv (hBounds i)), hli⟩
  let H : Heap := H_arr.restrict (Finset.univ.biUnion D)
  let H_frame : Heap := H_arr.restrict (H_arr.keys \ Finset.univ.biUnion D)
  have hsplit := Heap.restrict_union_sdiff H_arr (Finset.univ.biUnion D)
  have hH_keys : H.keys = Finset.univ.biUnion D := by
    rw [Heap.keys_restrict, Finset.inter_eq_right.mpr hSub]
  have hcfu : (cfuSpatial Γ A E N).Sat Γ s H :=
    (cfuSpatial_sat_iff Γ A E hv hEval H).mpr ⟨hpw, hH_keys⟩
  let f : Fin U → Heap := fun i ↦ H.restrict (D i)
  refine ⟨H, H_frame, hsplit.1, hsplit.2, hcfu, f, ?_, ?_, ?_⟩
  · intro i
    rw [bankPred_iff_keys Γ A hv.banks_pos, Heap.keys_restrict, hH_keys, Finset.inter_eq_right]
    exact Finset.subset_biUnion_of_mem D (Finset.mem_univ i)
  · intro i j hij
    exact Heap.disjoint_restrict H (hpw (Finset.mem_coe.mpr (Finset.mem_univ i))
      (Finset.mem_coe.mpr (Finset.mem_univ j)) hij)
  · intro i
    have hmemD : (Γ A).base + idx i ∈ D i := mem_bankAddrs_bankMapVal Γ A hv (hBounds i)
    have hmemH : (Γ A).base + idx i ∈ H := by
      rw [← Finmap.mem_keys, hH_keys]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmemD⟩
    exact (Heap.mem_restrict H (D i) _).mpr ⟨hmemD, hmemH⟩

/-- **End-to-End Conservative Fallback Safety** (`main.tex:787-803`):
For any sound SMT oracle `oracle`, scheduling via `synthSchedule U (permissionMap (oracle vc))`
unconditionally guarantees collision-free RTL under every valid execution trace `s ⊨ π`,
whether the oracle validates the VC (`.sat` → parallel RTL) or triggers the conservative fallback
(`.unsat`, `.unknown`, or `.timeout` → sequential RTL). -/
theorem conservative_fallback_safety
    {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) (A : ArrID) {U N : ℕ}
    (E : Fin U → Expr Reg Reg') (π : Pure Reg Reg')
    (hv : ValidPartition N (Γ A).capacity (Γ A).scheme)
    (oracle : VerificationCondition Reg Reg' → SmtStatus)
    (hSound : SoundSmtOracle oracle)
    {s : Store Reg Reg'} (hπ : π.Sat s) :
    BankCollisionFree Γ A E N s
      (synthSchedule U
        (permissionMap (oracle (translateVC π (fun i ↦ bankMapExpr Γ A (E i) N))))) := by
  let vc := translateVC π (fun i ↦ bankMapExpr Γ A (E i) N)
  cases hst : oracle vc with
  | sat =>
    have hvc : vc.Valid := hSound vc hst
    intro i j hij _ idxᵢ idxⱼ hEi hEj
    have hpws := (pairwiseNeq_sat_iff_ne s _).mp (hvc s hπ)
    rcases (Pure.sat_ne_iff s _ _).mp (hpws i j hij) with ⟨v₁, v₂, hv₁, hv₂, hne⟩
    have hk₁ := Expr.eval_of_evalNat (bankMapExpr_evalNat Γ A hv hEi)
    have hk₂ := Expr.eval_of_evalNat (bankMapExpr_evalNat Γ A hv hEj)
    rw [hk₁] at hv₁
    rw [hk₂] at hv₂
    cases hv₁
    cases hv₂
    have hval : bankMapVal (Γ A).scheme (Γ A).capacity idxᵢ N ≠
        bankMapVal (Γ A).scheme (Γ A).capacity idxⱼ N := by
      intro heq
      exact hne (by rw [heq])
    exact ⟨hval, bankAddrs_disjoint_of_bankMapVal Γ A hv hval⟩
  | unsat =>
    exact sequentialSchedule_collisionFree Γ A E N s
  | unknown =>
    exact sequentialSchedule_collisionFree Γ A E N s
  | timeout =>
    exact sequentialSchedule_collisionFree Γ A E N s

/-! ## Intended-Domain Non-Vacuity and Paper Benchmark Witnesses -/

/-- Sample LLVM virtual registers for concrete HLS non-vacuity benchmarks (`main.tex:459`). -/
inductive SampleReg : Type where
  /-- Outer loop / symbolic coordinate `%x`. -/
  | regX
  /-- Symbolic stride `%Y` (gives non-affine product `%x * %Y`). -/
  | regY
  /-- Inner coordinate `%y`. -/
  | regSmallY
  /-- Synthesized array identifier `@A` (subset `ArrID ⊂ Reg`). -/
  | arrA
  deriving DecidableEq, Repr

/-- Sample auxiliary primed registers (`Reg'`, `main.tex:243`) used to express unbounded symbolic
non-negativity constraints in `Pure`. -/
inductive SamplePrimed : Type where
  /-- Primed witness for `%x`. -/
  | px
  /-- Primed witness for `%Y`. -/
  | pY
  /-- Primed witness for `%y`. -/
  | py
  deriving DecidableEq, Repr

/-- Sample array identifier subtype strictly inside `SampleReg` (`ArrID ⊂ Reg`, `main.tex:243`). -/
abbrev SampleArrID : Type := { r : SampleReg // r = .arrA }

/-- The array identifier `@A : SampleArrID`. -/
def sampleArrA : SampleArrID := ⟨.arrA, rfl⟩

/-- Non-affine cyclic partitioning environment (`M = 16`, `N = 4`, base `0x1000`,
`main.tex:459`). -/
def nonAffineCyclicEnv : HardwareEnv SampleArrID :=
  fun _ ↦ ⟨0x1000, 16, .cyclic⟩

/-- Four unrolled non-affine GEP offset expressions `expr_i = %x * %Y + %y + i` (`i ∈ Fin 4`,
`main.tex:459`). -/
def nonAffineAccesses : Fin 4 → Expr SampleReg SamplePrimed :=
  fun i ↦ .add (.add (.mul (.reg .regX) (.reg .regY)) (.reg .regSmallY)) (.const i.val)

/-- Symbolic path condition constraining `%x = x' · x'`, `%Y = Y' · Y'`, and `%y = y' · y'`,
which holds on infinitely many stores while enforcing non-negativity of all three registers. -/
def symbolicNonAffinePathCond : Pure SampleReg SamplePrimed :=
  .and (.eq (.reg .regX) (.mul (.primed .px) (.primed .px)))
    (.and (.eq (.reg .regY) (.mul (.primed .pY) (.primed .pY)))
      (.eq (.reg .regSmallY) (.mul (.primed .py) (.primed .py))))

/-- Family of concrete SSA stores parameterized by arbitrary integers `a b c : ℤ`, binding
`%x ↦ a²`, `%Y ↦ b²`, `%y ↦ c²`, `@A ↦ 0x1000`. -/
def symbolicNonAffineStore (a b c : ℤ) : Store SampleReg SamplePrimed where
  reg
    | .regX => some (.int (a * a))
    | .regY => some (.int (b * b))
    | .regSmallY => some (.int (c * c))
    | .arrA => some (.addr 0x1000)
  primed
    | .px => some (.int a)
    | .pY => some (.int b)
    | .py => some (.int c)

private theorem evalNat_of_eq_sq {Reg : Type u} {Reg' : Type v} {s : Store Reg Reg'}
    {x : Reg} {p : Reg'} (h : (Pure.eq (.reg x) (.mul (.primed p) (.primed p))).Sat s) :
    ∃ n : ℕ, (Expr.reg x : Expr Reg Reg').evalNat s = some n := by
  rcases (Pure.sat_eq_iff s _ _).mp h with ⟨v, hx, hmul⟩
  rcases Expr.eval_mul_eq_some_iff.mp hmul with ⟨a, b, ha, hb, rfl⟩
  rw [ha] at hb
  cases hb
  have hnn : 0 ≤ a * a := by
    rcases le_total 0 a with ha0 | ha0
    · exact Int.mul_nonneg ha0 ha0
    · exact Int.mul_nonneg_of_nonpos_of_nonpos ha0 ha0
  refine ⟨(a * a).toNat, Expr.evalNat_of_eval_nat ?_⟩
  rw [hx, Int.toNat_of_nonneg hnn]

/-- Joint intended-domain non-vacuity witness for **Theorem 1**
(`hardwareSafety_via_spatialSoundness`) on an **unbounded symbolic non-affine** cyclic HLS loop
(`expr_i = %x * %Y + %y + i`, `M = 16`, `N = 4`, `U = 4`): the translated VC is valid across all
infinitely many stores satisfying `symbolicNonAffinePathCond`, and Theorem 1 certifies
collision-free parallel RTL for concrete trace `(a, b, c) = (2, 1, 1)` (offsets `5, 6, 7, 8`). -/
theorem witness_nonAffine_cyclic_theorem1 :
    ValidPartition 4 (nonAffineCyclicEnv sampleArrA).capacity
      (nonAffineCyclicEnv sampleArrA).scheme ∧
    (translateVC symbolicNonAffinePathCond
      (fun i ↦ bankMapExpr nonAffineCyclicEnv sampleArrA (nonAffineAccesses i) 4)).Valid ∧
    symbolicNonAffinePathCond.Sat (symbolicNonAffineStore 2 1 1) ∧
    BankCollisionFree nonAffineCyclicEnv sampleArrA nonAffineAccesses 4
      (symbolicNonAffineStore 2 1 1) (parallelSchedule 4) := by
  have hv : ValidPartition 4 (nonAffineCyclicEnv sampleArrA).capacity
      (nonAffineCyclicEnv sampleArrA).scheme :=
    ⟨by omega, by change 0 < 16; omega, fun h ↦ by cases h⟩
  have hStoreEval : ∀ s : Store SampleReg SamplePrimed, symbolicNonAffinePathCond.Sat s →
      ∃ baseOff : ℕ, ∀ i : Fin 4, (nonAffineAccesses i).evalNat s = some (baseOff + i.val) := by
    intro s hπ
    rcases (Pure.sat_and_iff _ _ _).mp hπ with ⟨hx, hYy⟩
    rcases (Pure.sat_and_iff _ _ _).mp hYy with ⟨hY, hy⟩
    rcases evalNat_of_eq_sq hx with ⟨nx, hnx⟩
    rcases evalNat_of_eq_sq hY with ⟨nY, hnY⟩
    rcases evalNat_of_eq_sq hy with ⟨ny, hny⟩
    refine ⟨nx * nY + ny, fun i ↦ ?_⟩
    exact Expr.evalNat_add (Expr.evalNat_add (Expr.evalNat_mul hnx hnY) hny)
      (Expr.evalNat_const s i.val)
  have hvc : (translateVC symbolicNonAffinePathCond
      (fun i ↦ bankMapExpr nonAffineCyclicEnv sampleArrA (nonAffineAccesses i) 4)).Valid := by
    intro s hπ
    rcases hStoreEval s hπ with ⟨baseOff, hEval⟩
    change (pairwiseNeq _).Sat s
    rw [pairwiseNeq_sat_iff_ne]
    intro i j hij
    have hi := Expr.eval_of_evalNat
      (bankMapExpr_evalNat nonAffineCyclicEnv sampleArrA hv (hEval i))
    have hj := Expr.eval_of_evalNat
      (bankMapExpr_evalNat nonAffineCyclicEnv sampleArrA hv (hEval j))
    refine (Pure.sat_ne_iff s _ _).mpr ⟨_, _, hi, hj, ?_⟩
    intro heq
    injection heq with hz
    have hmod : (baseOff + i.val) % 4 = (baseOff + j.val) % 4 := by
      have h' := Int.ofNat.inj hz
      simpa [nonAffineCyclicEnv, bankMapVal_cyclic] using h'
    exact hij (Fin.ext (by omega))
  have hπ₀ : symbolicNonAffinePathCond.Sat (symbolicNonAffineStore 2 1 1) := by
    refine (Pure.sat_and_iff _ _ _).mpr ⟨?_, (Pure.sat_and_iff _ _ _).mpr ⟨?_, ?_⟩⟩
    · exact (Pure.sat_eq_iff _ _ _).mpr ⟨.int (2 * 2),
        Expr.eval_reg _ SampleReg.regX,
        Expr.eval_mul_int (Expr.eval_primed _ SamplePrimed.px)
          (Expr.eval_primed _ SamplePrimed.px)⟩
    · exact (Pure.sat_eq_iff _ _ _).mpr ⟨.int (1 * 1),
        Expr.eval_reg _ SampleReg.regY,
        Expr.eval_mul_int (Expr.eval_primed _ SamplePrimed.pY)
          (Expr.eval_primed _ SamplePrimed.pY)⟩
    · exact (Pure.sat_eq_iff _ _ _).mpr ⟨.int (1 * 1),
        Expr.eval_reg _ SampleReg.regSmallY,
        Expr.eval_mul_int (Expr.eval_primed _ SamplePrimed.py)
          (Expr.eval_primed _ SamplePrimed.py)⟩
  rcases hStoreEval (symbolicNonAffineStore 2 1 1) hπ₀ with ⟨baseOff, hEval₀⟩
  have hsafe := hardwareSafety_via_spatialSoundness nonAffineCyclicEnv sampleArrA
    nonAffineAccesses symbolicNonAffinePathCond hv hvc hπ₀ hEval₀
  exact ⟨hv, hvc, hπ₀, hsafe.2.2⟩

/-- Block partitioning environment matching Figure 3 (`M = 8`, `N = 4`, `B = 2`, `main.tex:516`). -/
def blockFig3Env : HardwareEnv SampleArrID :=
  fun _ ↦ ⟨0x1000, 8, .block⟩

/-- Spatial Collapse witness on Figure 3's block-partitioned array (`M = 8`, `N = 4`, `B = 2`):
concurrent accesses to offsets `0` and `1` both target Block Bank `0`, triggering an automatic
spatial contradiction (`∀ H, ¬ cfu.Sat s H`). -/
theorem witness_block_spatial_collapse :
    let E : Fin 2 → Expr SampleReg Empty := fun i ↦ .const i.val
    ∀ H : Heap, ¬ (cfuSpatial blockFig3Env sampleArrA E 4).Sat blockFig3Env Store.empty H := by
  intro E H
  have hv : ValidPartition 4 (blockFig3Env sampleArrA).capacity
      (blockFig3Env sampleArrA).scheme :=
    ⟨by omega, by change 0 < 8; omega, fun h ↦ by cases h⟩
  have hEval : ∀ i : Fin 2, (E i).evalNat Store.empty = some i.val :=
    fun i ↦ Expr.evalNat_const Store.empty i.val
  have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have hcol : bankMapVal (blockFig3Env sampleArrA).scheme (blockFig3Env sampleArrA).capacity 0 4 =
      bankMapVal (blockFig3Env sampleArrA).scheme (blockFig3Env sampleArrA).capacity 1 4 := by
    simp [blockFig3Env, bankMapVal_block, blockSize_eq]
  have hlt0 : (0 : ℕ) < (blockFig3Env sampleArrA).capacity := by
    change 0 < 8
    omega
  exact cfu_spatial_collapse_inBounds blockFig3Env sampleArrA E hv hEval h01 hlt0 hcol H

/-- Concrete computable sound SMT oracle checking constant-expression VCs via `Store.empty`
and returning `.unknown` on symbolic/non-linear formulas (triggering conservative sequential
fallback). -/
def constantCheckPure {Reg : Type u} {Reg' : Type v} : Pure Reg Reg' → Bool
  | .tt => true
  | .ff => false
  | .eq e₁ e₂ =>
    match e₁.eval Store.empty, e₂.eval Store.empty with
    | some v₁, some v₂ => decide (v₁ = v₂)
    | _, _ => false
  | .ne e₁ e₂ =>
    match e₁.eval Store.empty, e₂.eval Store.empty with
    | some v₁, some v₂ => decide (v₁ ≠ v₂)
    | _, _ => false
  | .and π₁ π₂ => constantCheckPure π₁ && constantCheckPure π₂

/-- Soundness of `constantCheckPure`: whenever it returns `true`, the pure formula holds in EVERY
monotonic store `s` (by SSA store monotonicity from `Store.empty`). -/
theorem constantCheckPure_sound {Reg : Type u} {Reg' : Type v} :
    ∀ {π : Pure Reg Reg'}, constantCheckPure π = true →
      ∀ s : Store Reg Reg', π.Sat s
  | .tt, _, s => Pure.sat_tt s
  | .ff, h, _ => by cases h
  | .eq e₁ e₂, h, s => by
    have hext : (Store.empty : Store Reg Reg').Extends s := Store.empty_extends s
    unfold constantCheckPure at h
    cases h₁ : e₁.eval Store.empty with
    | none => simp [h₁] at h
    | some v₁ =>
      cases h₂ : e₂.eval Store.empty with
      | none => simp [h₁, h₂] at h
      | some v₂ =>
        simp only [h₁, h₂, decide_eq_true_eq] at h
        subst h
        exact (Pure.sat_eq_iff s e₁ e₂).mpr
          ⟨v₁, Expr.eval_mono hext e₁ h₁, Expr.eval_mono hext e₂ h₂⟩
  | .ne e₁ e₂, h, s => by
    have hext : (Store.empty : Store Reg Reg').Extends s := Store.empty_extends s
    unfold constantCheckPure at h
    cases h₁ : e₁.eval Store.empty with
    | none => simp [h₁] at h
    | some v₁ =>
      cases h₂ : e₂.eval Store.empty with
      | none => simp [h₁, h₂] at h
      | some v₂ =>
        simp only [h₁, h₂, decide_eq_true_eq] at h
        exact (Pure.sat_ne_iff s e₁ e₂).mpr
          ⟨v₁, v₂, Expr.eval_mono hext e₁ h₁, Expr.eval_mono hext e₂ h₂, h⟩
  | .and π₁ π₂, h, s => by
    unfold constantCheckPure at h
    have ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    exact (Pure.sat_and_iff s π₁ π₂).mpr
      ⟨constantCheckPure_sound h₁ s, constantCheckPure_sound h₂ s⟩

/-- Concrete sound SMT oracle implementing `.sat` on decidable constant VCs and `.unknown`
fallback otherwise. -/
def basicSmtOracle {Reg : Type u} {Reg' : Type v}
    (vc : VerificationCondition Reg Reg') : SmtStatus :=
  if constantCheckPure vc.conclusion then .sat else .unknown

/-- `basicSmtOracle` satisfies the `SoundSmtOracle` contract. -/
theorem sound_basicSmtOracle {Reg : Type u} {Reg' : Type v} :
    SoundSmtOracle (basicSmtOracle (Reg := Reg) (Reg' := Reg')) := by
  intro vc hsat s _
  unfold basicSmtOracle at hsat
  split_ifs at hsat with hchk
  exact constantCheckPure_sound hchk s

private theorem constantCheckPure_neqAgainst_eq_true {Reg : Type u} {Reg' : Type v} {U : ℕ}
    {e : Expr Reg Reg'} {ks : Fin U → Expr Reg Reg'} {l : List (Fin U)}
    (h : ∀ j ∈ l, ∃ v₁ v₂, e.eval Store.empty = some v₁ ∧
      (ks j).eval Store.empty = some v₂ ∧ v₁ ≠ v₂) :
    constantCheckPure (neqAgainst e ks l) = true := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    rcases h j List.mem_cons_self with ⟨v₁, v₂, h₁, h₂, hne⟩
    simp only [neqAgainst, constantCheckPure, h₁, h₂, decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨hne, ih (fun j' hj' ↦ h j' (List.mem_cons_of_mem j hj'))⟩

private theorem constantCheckPure_pairwiseNeqList_eq_true {Reg : Type u} {Reg' : Type v} {U : ℕ}
    {ks : Fin U → Expr Reg Reg'} {l : List (Fin U)} (hpw : l.Pairwise (· < ·))
    (h : ∀ i ∈ l, ∀ j ∈ l, i < j → ∃ v₁ v₂, (ks i).eval Store.empty = some v₁ ∧
      (ks j).eval Store.empty = some v₂ ∧ v₁ ≠ v₂) :
    constantCheckPure (pairwiseNeqList ks l) = true := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have ⟨ha, htl⟩ := List.pairwise_cons.mp hpw
    simp only [pairwiseNeqList, constantCheckPure, Bool.and_eq_true]
    refine ⟨constantCheckPure_neqAgainst_eq_true ?_, ih htl ?_⟩
    · intro j hj
      exact h a List.mem_cons_self j (List.mem_cons_of_mem a hj) (ha j hj)
    · intro i hi j hj hij
      exact h i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) hij

/-- Concrete end-to-end witness of `conservative_fallback_safety` on Figure 3's block-partitioned
array (`M = 8`, `N = 4`): `basicSmtOracle` validates conflict-free accesses `[0, 2, 4, 6]`
(`→ .parallel`) and triggers sequential fallback (`→ .sequential`) on conflicting `[0, 1]`. -/
theorem witness_oracle_parallel_and_fallback :
    let E_safe : Fin 4 → Expr SampleReg Empty := fun i ↦ .const (2 * i.val)
    let E_conf : Fin 2 → Expr SampleReg Empty := fun i ↦ .const i.val
    permissionMap (basicSmtOracle
      (translateVC .tt (fun i ↦ bankMapExpr blockFig3Env sampleArrA (E_safe i) 4))) = .parallel ∧
    permissionMap (basicSmtOracle
      (translateVC .tt (fun i ↦ bankMapExpr blockFig3Env sampleArrA (E_conf i) 4))) = .sequential ∧
    BankCollisionFree blockFig3Env sampleArrA E_safe 4 Store.empty
      (synthSchedule 4 (permissionMap (basicSmtOracle
        (translateVC .tt (fun i ↦ bankMapExpr blockFig3Env sampleArrA (E_safe i) 4))))) ∧
    BankCollisionFree blockFig3Env sampleArrA E_conf 4 Store.empty
      (synthSchedule 2 (permissionMap (basicSmtOracle
        (translateVC .tt (fun i ↦ bankMapExpr blockFig3Env sampleArrA (E_conf i) 4))))) := by
  intro E_safe E_conf
  have hv : ValidPartition 4 (blockFig3Env sampleArrA).capacity
      (blockFig3Env sampleArrA).scheme :=
    ⟨by omega, by change 0 < 8; omega, fun h ↦ by cases h⟩
  have hPar : permissionMap (basicSmtOracle
      (translateVC .tt (fun i ↦ bankMapExpr blockFig3Env sampleArrA (E_safe i) 4))) =
      .parallel := by
    have hchk : constantCheckPure
        (pairwiseNeq (fun i ↦ bankMapExpr blockFig3Env sampleArrA (E_safe i) 4)) = true := by
      have hpw : (List.finRange 4).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp [hab]
      refine constantCheckPure_pairwiseNeqList_eq_true hpw ?_
      intro i _ j _ hij
      let s₀ : Store SampleReg Empty := Store.empty
      have hi := Expr.eval_of_evalNat
        (bankMapExpr_evalNat blockFig3Env sampleArrA hv (Expr.evalNat_const s₀ (2 * i.val)))
      have hj := Expr.eval_of_evalNat
        (bankMapExpr_evalNat blockFig3Env sampleArrA hv (Expr.evalNat_const s₀ (2 * j.val)))
      refine ⟨_, _, hi, hj, ?_⟩
      intro heq
      injection heq with hz
      have hval : (2 * i.val) / 2 = (2 * j.val) / 2 := by
        have h' := Int.ofNat.inj hz
        simpa [blockFig3Env, bankMapVal_block, blockSize_eq] using h'
      have hlt : i.val < j.val := hij
      omega
    simp [permissionMap, basicSmtOracle, translateVC, hchk]
  have hSeq : permissionMap (basicSmtOracle
      (translateVC .tt (fun i ↦ bankMapExpr blockFig3Env sampleArrA (E_conf i) 4))) =
      .sequential := by
    have hchk : constantCheckPure
        (pairwiseNeq (fun i ↦ bankMapExpr blockFig3Env sampleArrA (E_conf i) 4)) = false := by
      by_contra hne
      have htrue : constantCheckPure
          (pairwiseNeq (fun i ↦ bankMapExpr blockFig3Env sampleArrA (E_conf i) 4)) = true :=
        Bool.eq_true_of_not_eq_false hne
      have hsat := constantCheckPure_sound htrue Store.empty
      have h01 := (pairwiseNeq_sat_iff Store.empty _).mp hsat 0 1 (by decide)
      rcases (Pure.sat_ne_iff Store.empty _ _).mp h01 with ⟨v₁, v₂, h₁, h₂, hnev⟩
      have hk0 := Expr.eval_of_evalNat
        (bankMapExpr_evalNat blockFig3Env sampleArrA hv
          (Expr.evalNat_const (Store.empty : Store SampleReg Empty) 0))
      have hk1 := Expr.eval_of_evalNat
        (bankMapExpr_evalNat blockFig3Env sampleArrA hv
          (Expr.evalNat_const (Store.empty : Store SampleReg Empty) 1))
      change Expr.eval Store.empty (bankMapExpr blockFig3Env sampleArrA (Expr.const 0) 4) =
        some v₁ at h₁
      change Expr.eval Store.empty (bankMapExpr blockFig3Env sampleArrA (Expr.const 1) 4) =
        some v₂ at h₂
      rw [hk0] at h₁
      rw [hk1] at h₂
      cases h₁
      cases h₂
      apply hnev
      simp [blockFig3Env, bankMapVal_block, blockSize_eq]
    simp [permissionMap, basicSmtOracle, translateVC, hchk]
  refine ⟨hPar, hSeq, ?_, ?_⟩
  · exact conservative_fallback_safety blockFig3Env sampleArrA E_safe .tt hv
      basicSmtOracle sound_basicSmtOracle (Pure.sat_tt Store.empty)
  · exact conservative_fallback_safety blockFig3Env sampleArrA E_conf .tt hv
      basicSmtOracle sound_basicSmtOracle (Pure.sat_tt Store.empty)

/-- Complete-partitioning environment matching Figure 3 (`M = 8`, `N = 8`, `main.tex:546-556`). -/
def completeFig3Env : HardwareEnv SampleArrID :=
  fun _ ↦ ⟨0x1000, 8, .complete⟩

/-- Non-vacuity witness for **Theorem 1** (`hardwareSafety_with_arrayFrame`) and the **Array
Composition Rule** on Figure 3's complete-partitioned array (`M = 8`, `N = 8`, `U = 4` concurrent
register accesses `0, 2, 5, 7`): carves out 4 disjoint singleton register heaplets and a non-empty
4-register frame from the physical array heap `H_arr ⊨ arr(@A)`. -/
theorem witness_complete_partitioning_frame :
    let E : Fin 4 → Expr SampleReg Empty := fun i ↦ .const (2 * i.val)
    let H_arr : Heap := Heap.constOn (arrAddrs completeFig3Env sampleArrA) (.int 42)
    (Spatial.arr sampleArrA : Spatial SampleReg Empty SampleArrID).Sat
      completeFig3Env Store.empty H_arr ∧
    ∃ H H_frame : Heap,
      H.Disjoint H_frame ∧ H_arr = H ∪ H_frame ∧
      (cfuSpatial completeFig3Env sampleArrA E 8).Sat completeFig3Env Store.empty H ∧
      H_frame.keys.card = 4 := by
  intro E H_arr
  have hv : ValidPartition 8 (completeFig3Env sampleArrA).capacity
      (completeFig3Env sampleArrA).scheme :=
    ⟨by omega, by change 0 < 8; omega, fun _ ↦ rfl⟩
  have hArr : (Spatial.arr sampleArrA : Spatial SampleReg Empty SampleArrID).Sat
      completeFig3Env Store.empty H_arr :=
    (Spatial.sat_arr_iff _ _ _ _).mpr
      ((arrPred_iff_keys completeFig3Env sampleArrA H_arr).mpr (Heap.keys_constOn _ _))
  have hEval : ∀ i : Fin 4, (E i).evalNat Store.empty = some (2 * i.val) :=
    fun i ↦ Expr.evalNat_const Store.empty (2 * i.val)
  have hBounds : ∀ i : Fin 4, 2 * i.val < (completeFig3Env sampleArrA).capacity := by
    intro i
    change 2 * i.val < 8
    omega
  have hvc : (translateVC (Pure.tt : Pure SampleReg Empty)
      (fun i ↦ bankMapExpr completeFig3Env sampleArrA (E i) 8)).Valid := by
    intro s _
    change (pairwiseNeq _).Sat s
    rw [pairwiseNeq_sat_iff_ne]
    intro i j hij
    have hi := Expr.eval_of_evalNat
      (bankMapExpr_evalNat completeFig3Env sampleArrA hv (Expr.evalNat_const s (2 * i.val)))
    have hj := Expr.eval_of_evalNat
      (bankMapExpr_evalNat completeFig3Env sampleArrA hv (Expr.evalNat_const s (2 * j.val)))
    refine (Pure.sat_ne_iff s _ _).mpr ⟨_, _, hi, hj, ?_⟩
    intro heq
    injection heq with hz
    have hval : 2 * i.val = 2 * j.val := by
      simpa [completeFig3Env, bankMapVal_complete] using Int.ofNat.inj hz
    exact hij (Fin.ext (by omega))
  rcases hardwareSafety_with_arrayFrame completeFig3Env sampleArrA E .tt hv hvc
      (Pure.sat_tt Store.empty) hEval hBounds hArr with
    ⟨H, H_frame, hdisj, hEq, hcfu, _⟩
  refine ⟨hArr, H, H_frame, hdisj, hEq, hcfu, ?_⟩
  have hHkeys := ((cfuSpatial_sat_iff completeFig3Env sampleArrA E hv hEval H).mp hcfu).2
  have hArrCard : H_arr.keys.card = 8 := by
    rw [Heap.keys_constOn, arrAddrs_card]
    rfl
  have hHCard : H.keys.card = 4 := by
    rw [hHkeys]
    have hbank : ∀ i : Fin 4, bankAddrs completeFig3Env sampleArrA 8
        (bankMapVal (completeFig3Env sampleArrA).scheme
          (completeFig3Env sampleArrA).capacity (2 * i.val) 8) = {0x1000 + 2 * i.val} := by
      intro i
      rw [bankAddrs_complete (Γ := completeFig3Env) (A := sampleArrA) rfl]
      simp [completeFig3Env, bankMapVal_complete]
    have hbi : Finset.univ.biUnion
        (fun i : Fin 4 ↦ bankAddrs completeFig3Env sampleArrA 8
          (bankMapVal (completeFig3Env sampleArrA).scheme
            (completeFig3Env sampleArrA).capacity (2 * i.val) 8)) =
        Finset.univ.image (fun i : Fin 4 ↦ (0x1000 + 2 * i.val : Loc)) := by
      ext l
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hbank, Finset.mem_singleton,
        Finset.mem_image, eq_comm]
    rw [hbi, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have h' : 0x1000 + 2 * a.val = 0x1000 + 2 * b.val := hab
      exact Fin.ext (by omega)
  have hUnion : H_arr.keys = H.keys ∪ H_frame.keys := by
    rw [hEq, Finmap.keys_union]
  have hDisjK : Disjoint H.keys H_frame.keys := (heap_disjoint_iff_keys H H_frame).mp hdisj
  have hCardUnion : H_arr.keys.card = H.keys.card + H_frame.keys.card := by
    rw [hUnion, Finset.card_union_of_disjoint hDisjK]
  omega

end Papers.arxiv_2607_07126
