module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mathys Rennela, "Quasilinear Equivalence Checking for Detector Error Models", arXiv:2606.14677 (v1),
https://arxiv.org/abs/2606.14677. Original paper copyright (c) 2026 Mathys Rennela, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2606_14677.Rewriting
public import Papers.arxiv_2606_14677.Invariants
public import Mathlib.Data.Finset.Sum

/-!
# Unrolled Scope-Tree Distribution, Separation, and Completeness

Formalization of the first half of Section 5 of Mathys Rennela, *Quasilinear Equivalence Checking
for Detector Error Models* (`arXiv:2606.14677v1`), establishing:

1. **Unrolled scope-tree distribution and soundness of scope-local equivalence**:
   - Decomposition of `scopeDist t.unroll` as the iterated XOR-convolution over all valid scope
     paths `path` in `t.skeleton` of `xorConvPow (scopeDist (t|_{path})) (scopeMultiplier path)`.
   - `Papers.arxiv_2606_14677.decoderEquiv_of_scopeEquiv`: scope-local equivalence implies
     decoder-equivalence ($t_1 \sim t_2 \implies t_1 \approx t_2$).
2. **Observable-separation, detector-separation, and completeness**:
   - Scope-local target, observable, and detector extractors (`DemTerm.topLocalTargets`,
     `DemTerm.scopeTargetsAt`, `DemTerm.scopeObsAt`, `DemTerm.scopeDetAt`), separation predicates
     (`IsObservableSeparated`, `IsDetectorSeparated`), and matching-allocation predicates
     (`SameObsAllocation`, `SameDetAllocation`).
   - `Papers.arxiv_2606_14677.completeness_of_separated`: completeness of scope-local
     equivalence for decoder-equivalence on skeleton-compatible, observable- and detector-separated
     terms with matching observable and detector scope allocations.
   - `Papers.arxiv_2606_14677.counterexample_mismatched_obs_allocation` and
     `Papers.arxiv_2606_14677.counterexample_mismatched_det_allocation`: necessity of matching
     observable and detector scope allocations.

## Main declarations

- **Unrolled scope-tree distribution and soundness**:
  - `Papers.arxiv_2606_14677.ScopePos`, `Papers.arxiv_2606_14677.Skeleton.pathList`,
    `Papers.arxiv_2606_14677.Skeleton.pathList_nodup`,
    `Papers.arxiv_2606_14677.Skeleton.paths`,
    `Papers.arxiv_2606_14677.mem_skeleton_paths`,
    `Papers.arxiv_2606_14677.xorConvFinset`,
    `Papers.arxiv_2606_14677.scopePathDist`,
    `Papers.arxiv_2606_14677.scopeDist_unroll_eq_xorConvFinset`,
    `Papers.arxiv_2606_14677.scopeDist_unroll_eq_xorConvFinset_scopePos`,
    `Papers.arxiv_2606_14677.decoderEquiv_of_scopeEquiv`.
- **Separation, completeness, and allocation counterexamples**:
  - `Papers.arxiv_2606_14677.DemTerm.topLocalTargets`,
    `Papers.arxiv_2606_14677.DemTerm.scopeTargetsAt`,
    `Papers.arxiv_2606_14677.DemTerm.scopeObsAt`,
    `Papers.arxiv_2606_14677.DemTerm.scopeDetAt`.
  - `Papers.arxiv_2606_14677.IsObservableSeparated` (`_def`, `_iff`),
    `Papers.arxiv_2606_14677.IsDetectorSeparated` (`_def`, `_iff`),
    `Papers.arxiv_2606_14677.SameObsAllocation` (`_def`, `_iff`),
    `Papers.arxiv_2606_14677.SameDetAllocation` (`_def`, `_iff`),
    `Papers.arxiv_2606_14677.completeness_of_separated`,
    `Papers.arxiv_2606_14677.counterexample_mismatched_obs_allocation`,
    `Papers.arxiv_2606_14677.counterexample_mismatched_det_allocation`.

## Source correspondence

`arXiv:2606.14677v1` Section 5:

- `scopeDist_unroll_eq_xorConvFinset`, `decoderEquiv_of_scopeEquiv`.
- `\label{def:obs-separated}`: `IsObservableSeparated`, `IsDetectorSeparated`.
- `\label{prop:completeness}`: `completeness_of_separated` (with matching detector-scope
  allocation `SameDetAllocation`), `counterexample_mismatched_obs_allocation`,
  `counterexample_mismatched_det_allocation`.

## Formalization notes

In `arXiv:2606.14677v1` Section 5, the stated completeness
proposition assumes skeleton-compatibility, observable-separation, matching observable-scope
allocation, and detector-separation, omitting the symmetric matching detector-scope allocation
hypothesis `SameDetAllocation`. Without matching detector-scope allocation, terms such as
`REPEAT 2 {error(0.1) D0}` and `REPEAT 2 {ε} ; error(0.18) D0` satisfy all stated hypotheses and are
decoder-equivalent without being scope-locally equivalent
(`counterexample_mismatched_det_allocation`). `completeness_of_separated` formalizes the repaired
equivalence with `SameDetAllocation` included.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2606_14677

/-! ### 1. Unrolled Scope-Tree Distribution and Soundness of Scope-Local Equivalence -/

section UnrolledScopeTree

/-- Valid scope position in a DEM term `t`, pairing a scope path with a proof that it exists in
`t.skeleton`. -/
abbrev ScopePos {D O : Type*} (t : DemTerm D O) :=
  { path : ScopePath // t.skeleton.hasPath path }

/-- Ordered duplicate-free list of all valid scope paths in a term skeleton. -/
def Skeleton.pathList : Skeleton → List ScopePath
  | [] => [[]]
  | .node _ children :: rest =>
    [] :: ((Skeleton.pathList children).map (0 :: ·)) ++
      ((Skeleton.pathList rest).filterMap fun p ↦
        match p with
        | [] => none
        | k :: ks => some ((k + 1) :: ks))

private lemma mem_pathList_iff (sk : Skeleton) (path : ScopePath) :
    path ∈ Skeleton.pathList sk ↔ sk.hasPath path := by
  match sk with
  | [] => cases path <;> simp [Skeleton.pathList]
  | .node count children :: rest =>
    have ih_ch := fun p ↦ mem_pathList_iff children p
    have ih_rest := fun p ↦ mem_pathList_iff rest p
    cases path with
    | nil => simp [Skeleton.pathList]
    | cons i ks =>
      cases i with
      | zero =>
        simp only [Skeleton.pathList, List.cons_append, List.mem_cons, List.mem_append,
          Skeleton.hasPath_cons, List.getElem?_cons_zero]
        constructor
        · rintro (h | h | h)
          · cases h
          · rcases List.mem_map.mp h with ⟨p, hp, hpeq⟩
            cases hpeq; exact ⟨_, rfl, (ih_ch ks).mp hp⟩
          · rcases List.mem_filterMap.mp h with ⟨q, _, hq⟩
            cases q <;> cases hq
        · rintro ⟨node, hnode, hks⟩
          cases hnode; exact Or.inr (Or.inl (List.mem_map.mpr ⟨ks, (ih_ch ks).mpr hks, rfl⟩))
      | succ k =>
        simp only [Skeleton.pathList, List.cons_append, List.mem_cons, List.mem_append,
          Skeleton.hasPath_cons, List.getElem?_cons_succ]
        constructor
        · rintro (h | h | h)
          · cases h
          · rcases List.mem_map.mp h with ⟨p, _, hpeq⟩; cases hpeq
          · rcases List.mem_filterMap.mp h with ⟨p, hp, hpeq⟩
            cases p with
            | nil => simp at hpeq
            | cons m ms =>
              simp only [Option.some.injEq, List.cons.injEq, Nat.succ.injEq] at hpeq
              rcases hpeq with ⟨rfl, rfl⟩; exact (ih_rest (m :: ms)).mp hp
        · intro hrest
          exact Or.inr (Or.inr (List.mem_filterMap.mpr
            ⟨k :: ks, (ih_rest (k :: ks)).mpr hrest, rfl⟩))

/-- The scope path list `Skeleton.pathList sk` has no duplicate entries. -/
theorem Skeleton.pathList_nodup (sk : Skeleton) : (Skeleton.pathList sk).Nodup := by
  match sk with
  | [] => simp [Skeleton.pathList]
  | .node count children :: rest =>
    have ih_ch := Skeleton.pathList_nodup children
    have ih_rest := Skeleton.pathList_nodup rest
    rw [Skeleton.pathList, List.cons_append, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      simp only [List.mem_append, List.mem_map, List.mem_filterMap] at hmem
      rcases hmem with ⟨p, _, h⟩ | ⟨q, _, h⟩
      · cases h
      · cases q <;> cases h
    · rw [List.nodup_append]
      refine ⟨ih_ch.map (fun a b h ↦ List.cons.inj h |>.2), ?_, ?_⟩
      · refine ih_rest.filterMap fun a b c ha hb ↦ ?_
        cases a with
        | nil => rw [Option.mem_def] at ha; cases ha
        | cons k₁ r₁ =>
          cases b with
          | nil => rw [Option.mem_def] at hb; cases hb
          | cons k₂ r₂ =>
            rw [Option.mem_def, Option.some.injEq] at ha hb
            rw [← ha, List.cons.injEq] at hb
            rcases hb with ⟨hk, rfl⟩; congr 1; omega
      · intro x hx₁ y hx₂ hxy
        subst hxy
        rcases List.mem_map.mp hx₁ with ⟨p₁, _, h₁⟩
        rcases List.mem_filterMap.mp hx₂ with ⟨p₂, _, hp₂⟩
        cases p₂ with
        | nil => simp at hp₂
        | cons k ks =>
          simp only [Option.some.injEq] at hp₂
          rw [← h₁] at hp₂; exact Nat.succ_ne_zero k (List.cons.inj hp₂).1

/-- Finite set of all valid scope paths in a term skeleton `sk`. -/
def Skeleton.paths (sk : Skeleton) : Finset ScopePath :=
  ⟨Skeleton.pathList sk, Skeleton.pathList_nodup sk⟩

/-- Characterization of membership in `Skeleton.paths sk` via `sk.hasPath`. -/
@[simp]
theorem mem_skeleton_paths {sk : Skeleton} {path : ScopePath} :
    path ∈ Skeleton.paths sk ↔ sk.hasPath path := mem_pathList_iff sk path

/-- Fintype instance on `ScopePos t` backed by `Skeleton.paths t.skeleton`. -/
instance instFintypeScopePos {D O : Type*} (t : DemTerm D O) : Fintype (ScopePos t) :=
  Fintype.subtype (Skeleton.paths t.skeleton) (fun _ ↦ mem_skeleton_paths)

/-- Commutativity instance for `xorConv`. -/
instance instStdCommutativeXorConv {α : Type*} [AddCommGroup α] :
    Std.Commutative (xorConv (α := α)) where comm := xorConv_comm

/-- Associativity instance for `xorConv`. -/
instance instStdAssociativeXorConv {α : Type*} [AddCommGroup α] :
    Std.Associative (xorConv (α := α)) where assoc := xorConv_assoc

/-- Iterated XOR-convolution of a family of distributions indexed by a finite set `s`. -/
noncomputable def xorConvFinset {α β : Type*} [AddCommGroup α]
    (s : Finset β) (f : β → PMF α) : PMF α := s.fold xorConv (PMF.pure 0) f

/-- Definitional unfolding lemma for `xorConvFinset`. -/
theorem xorConvFinset_def {α β : Type*} [AddCommGroup α] (s : Finset β) (f : β → PMF α) :
    xorConvFinset s f = s.fold xorConv (PMF.pure 0) f := rfl

@[simp]
theorem xorConvFinset_empty {α β : Type*} [AddCommGroup α] (f : β → PMF α) :
    xorConvFinset (∅ : Finset β) f = PMF.pure 0 := by rw [xorConvFinset_def, Finset.fold_empty]

@[simp]
theorem xorConvFinset_singleton {α β : Type*} [AddCommGroup α] (b : β) (f : β → PMF α) :
    xorConvFinset ({b} : Finset β) f = f b := by
  rw [xorConvFinset_def, Finset.fold_singleton, xorConv_pure_zero]

/-- Insertion law for `xorConvFinset`. -/
theorem xorConvFinset_insert {α β : Type*} [AddCommGroup α] [DecidableEq β]
    {b : β} {s : Finset β} (hb : b ∉ s) (f : β → PMF α) :
    xorConvFinset (insert b s) f = xorConv (f b) (xorConvFinset s f) := by
  rw [xorConvFinset_def, Finset.fold_insert hb, xorConvFinset_def]

/-- Pointwise congruence for `xorConvFinset` over `s`. -/
theorem xorConvFinset_congr {α β : Type*} [AddCommGroup α]
    {s : Finset β} {f g : β → PMF α} (h : ∀ x ∈ s, f x = g x) :
    xorConvFinset s f = xorConvFinset s g := by
  rw [xorConvFinset_def, xorConvFinset_def]; exact Finset.fold_congr h

/-- Reindexing `xorConvFinset` along an injective function on `s`. -/
theorem xorConvFinset_image {α β γ : Type*} [AddCommGroup α] [DecidableEq β]
    {g : γ → β} {s : Finset γ} (hg : Set.InjOn g s) (f : β → PMF α) :
    xorConvFinset (s.image g) f = xorConvFinset s (fun x ↦ f (g x)) := by
  rw [xorConvFinset_def, xorConvFinset_def]; exact Finset.fold_image hg

/-- Splitting `xorConvFinset` over a disjoint union of finite sets. -/
theorem xorConvFinset_union_of_disjoint {α β : Type*} [AddCommGroup α] [DecidableEq β]
    {s₁ s₂ : Finset β} (hdisj : Disjoint s₁ s₂) (f : β → PMF α) :
    xorConvFinset (s₁ ∪ s₂) f = xorConv (xorConvFinset s₁ f) (xorConvFinset s₂ f) := by
  induction s₁ using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.disjoint_insert_left] at hdisj
    rw [Finset.insert_union, xorConvFinset_insert (Finset.notMem_union.mpr ⟨ha, hdisj.1⟩),
      xorConvFinset_insert ha, ih hdisj.2, xorConv_assoc]

/-- Distributivity of `xorConvFinset` over pointwise `xorConv`. -/
theorem xorConvFinset_distrib {α β : Type*} [AddCommGroup α]
    (s : Finset β) (f g : β → PMF α) :
    xorConvFinset s (fun x ↦ xorConv (f x) (g x)) =
      xorConv (xorConvFinset s f) (xorConvFinset s g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [xorConvFinset_insert ha, xorConvFinset_insert ha, xorConvFinset_insert ha, ih,
      xorConv_assoc, xorConv_assoc]
    congr 1; rw [← xorConv_assoc, xorConv_comm (g a) (xorConvFinset s f), xorConv_assoc]

/-- An iterated XOR-convolution of `PMF.pure 0` factors collapses to `PMF.pure 0`. -/
theorem xorConvFinset_eq_pure_zero {α β : Type*} [AddCommGroup α]
    {s : Finset β} {f : β → PMF α} (h : ∀ x ∈ s, f x = PMF.pure 0) :
    xorConvFinset s f = PMF.pure 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [xorConvFinset_insert ha, h a (Finset.mem_insert_self a s),
      ih (fun x hx ↦ h x (Finset.mem_insert_of_mem hx)), pure_zero_xorConv]

/-- Restricting `xorConvFinset` to elements satisfying a predicate `P`. -/
theorem xorConvFinset_filter_ite_pure_zero {α β : Type*} [AddCommGroup α]
    (s : Finset β) (P : β → Prop) [DecidablePred P] (f : β → PMF α) :
    xorConvFinset s (fun x ↦ if P x then f x else PMF.pure 0) =
      xorConvFinset (s.filter P) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [xorConvFinset_insert ha, ih]
    by_cases hPa : P a
    · have hfilt : (insert a s).filter P = insert a (s.filter P) := by
        ext x; by_cases hxa : x = a <;> simp [hPa, hxa]
      simp [hPa, hfilt, xorConvFinset_insert (fun h ↦ ha (Finset.mem_filter.mp h).1)]
    · have hfilt : (insert a s).filter P = s.filter P := by
        ext x; by_cases hxa : x = a <;> simp [hPa, hxa]
      simp [hPa, hfilt]

private lemma xorConvFinset_eq_single {α β : Type*} [AddCommGroup α]
    {s : Finset β} {f : β → PMF α} (b : β) (hb : b ∈ s)
    (hzero : ∀ x ∈ s, x ≠ b → f x = PMF.pure 0) : xorConvFinset s f = f b := by
  classical
  rw [← Finset.insert_erase hb, xorConvFinset_insert (Finset.notMem_erase b s),
    xorConvFinset_eq_pure_zero (fun x hx ↦
      hzero x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)),
    xorConv_pure_zero]

/-- Pushforward of `xorConv` along an `AddMonoidHom`. -/
theorem map_addMonoidHom_xorConv {α β : Type*} [AddCommGroup α] [AddCommGroup β]
    (g : α →+ β) (μ ν : PMF α) : (xorConv μ ν).map g = xorConv (μ.map g) (ν.map g) := by
  simp only [xorConv_def, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, map_add]

/-- Pushforward of `PMF.pure 0` along an `AddMonoidHom`. -/
private lemma map_addMonoidHom_pure_zero {α β : Type*} [AddCommGroup α] [AddCommGroup β]
    (g : α →+ β) : (PMF.pure (0 : α)).map g = PMF.pure 0 := by rw [PMF.pure_map, map_zero]

/-- Pushforward of any distribution along the zero `AddMonoidHom`. -/
private lemma map_zero_hom_eq_pure_zero {β α : Type*} [AddCommGroup β] [AddCommGroup α]
    (μ : PMF β) : μ.map (0 : β →+ α) = PMF.pure 0 := by
  have h : (⇑(0 : β →+ α)) = Function.const β 0 := rfl; rw [h, PMF.map_const]

/-- Pushforward of `xorConvPow` along an `AddMonoidHom`. -/
theorem map_addMonoidHom_xorConvPow {α β : Type*} [AddCommGroup α] [AddCommGroup β]
    (g : α →+ β) (μ : PMF α) (n : ℕ) : (xorConvPow μ n).map g = xorConvPow (μ.map g) n := by
  induction n with
  | zero => simp [map_addMonoidHom_pure_zero]
  | succ n ih => simp [map_addMonoidHom_xorConv, ih]

/-- Pushforward of `xorConvFinset` along an `AddMonoidHom`. -/
theorem map_addMonoidHom_xorConvFinset {α β γ : Type*} [AddCommGroup α] [AddCommGroup β]
    (g : α →+ β) (s : Finset γ) (f : γ → PMF α) :
    (xorConvFinset s f).map g = xorConvFinset s (fun x ↦ (f x).map g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [map_addMonoidHom_pure_zero]
  | insert a s ha ih =>
    rw [xorConvFinset_insert ha, xorConvFinset_insert ha, map_addMonoidHom_xorConv, ih]

/-- Iterated XOR-convolution power of `PMF.pure 0` is `PMF.pure 0`. -/
@[simp]
theorem xorConvPow_pure_zero {α : Type*} [AddCommGroup α] (n : ℕ) :
    xorConvPow (PMF.pure (0 : α)) n = PMF.pure 0 := by
  induction n with | zero => rfl | succ n ih => simp [ih]

private lemma xorConvPow_xorConv {α : Type*} [AddCommGroup α] (μ ν : PMF α) (n : ℕ) :
    xorConvPow (xorConv μ ν) n = xorConv (xorConvPow μ n) (xorConvPow ν n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [xorConvPow_succ, ih]; rw [xorConv_assoc, xorConv_assoc]; congr 1
    rw [← xorConv_assoc, xorConv_comm ν (xorConvPow μ n), xorConv_assoc]

private lemma xorConvPow_mul {α : Type*} [AddCommGroup α] (μ : PMF α) (m n : ℕ) :
    xorConvPow μ (m * n) = xorConvPow (xorConvPow μ n) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, add_comm, xorConvPow_add, ih, xorConvPow_succ]

private lemma xorConvPow_xorConvFinset {α β : Type*} [AddCommGroup α]
    (s : Finset β) (f : β → PMF α) (n : ℕ) :
    xorConvPow (xorConvFinset s f) n = xorConvFinset s (fun x ↦ xorConvPow (f x) n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [xorConvPow_pure_zero]
  | insert a s ha ih =>
    rw [xorConvFinset_insert ha, xorConvFinset_insert ha, xorConvPow_xorConv, ih]

/-- Per-scope contribution at scope path `path` to the unrolled distribution of `t`, namely the
`scopeMultiplier path`-fold XOR-convolution power of `scopeDist (t|_{path})`. -/
noncomputable def scopePathDist {D O : Type*} [DecidableEq D] [DecidableEq O]
    (t : DemTerm D O) (path : ScopePath) : PMF (DemConfig D O) :=
  xorConvPow (scopeDist ((t.subtermAtScope path).getD .empty)) (t.skeleton.scopeMultiplier path)

/-- Definitional unfolding lemma for `scopePathDist`. -/
theorem scopePathDist_def {D O : Type*} [DecidableEq D] [DecidableEq O]
    (t : DemTerm D O) (path : ScopePath) :
    scopePathDist t path =
      xorConvPow (scopeDist ((t.subtermAtScope path).getD .empty))
        (t.skeleton.scopeMultiplier path) := rfl

private lemma scopeMultiplier_cons (sk : Skeleton) (i : ℕ) (rest : ScopePath) :
    sk.scopeMultiplier (i :: rest) =
      match sk[i]? with
      | some node => (node.count : ℕ) * node.children.scopeMultiplier rest
      | none => 1 := rfl

private def shiftScopePath (k : ℕ) : ScopePath → ScopePath
  | [] => []
  | i :: rest => (k + i) :: rest

private lemma shiftScopePath_injOn (k : ℕ) (s : Finset ScopePath) (hnil : [] ∉ s) :
    Set.InjOn (shiftScopePath k) s := by
  intro p₁ hp₁ p₂ hp₂ h
  cases p₁ with
  | nil => exact absurd hp₁ hnil
  | cons i₁ r₁ =>
    cases p₂ with
    | nil => exact absurd hp₂ hnil
    | cons i₂ r₂ =>
      simp only [shiftScopePath, List.cons.injEq] at h
      obtain ⟨hi, rfl⟩ := h; congr 1; omega

private lemma skeleton_paths_repeat (n : ℕ+) (sk : Skeleton) :
    Skeleton.paths [SkeletonNode.node n sk] =
      insert [] ((Skeleton.paths sk).image (0 :: ·)) := by
  ext path; simp only [mem_skeleton_paths, Finset.mem_insert, Finset.mem_image]
  cases path with | nil => simp | cons i rest => cases i <;> simp

private lemma skeleton_paths_append (sk₁ sk₂ : Skeleton) :
    Skeleton.paths (sk₁ ++ sk₂) =
      insert [] (((Skeleton.paths sk₁).erase []) ∪
        ((Skeleton.paths sk₂).erase []).image (shiftScopePath sk₁.length)) := by
  ext path
  simp only [mem_skeleton_paths, Finset.mem_insert, Finset.mem_union, Finset.mem_erase,
    Finset.mem_image]
  cases path with
  | nil => simp
  | cons i rest =>
    simp only [Skeleton.hasPath_cons, List.getElem?_append, reduceCtorEq, ne_eq, not_false_eq_true,
      true_and, false_or]
    by_cases hi : i < sk₁.length
    · simp only [hi, ↓reduceIte]
      refine ⟨Or.inl, ?_⟩
      rintro (h | ⟨q, ⟨hqne, _⟩, hq⟩)
      · exact h
      · cases q with
        | nil => exact absurd rfl hqne
        | cons j r' =>
          simp only [shiftScopePath, List.cons.injEq] at hq
          omega
    · have hij : sk₁.length + (i - sk₁.length) = i := by omega
      simp only [hi, ↓reduceIte]
      constructor
      · intro h
        exact Or.inr ⟨(i - sk₁.length) :: rest, ⟨by simp, h⟩, by simp [shiftScopePath, hij]⟩
      · rintro (⟨node, hnode, _⟩ | ⟨q, ⟨hqne, hq⟩, hshift⟩)
        · exact absurd (List.getElem?_eq_some_iff.mp hnode).1 hi
        · cases q with
          | nil => exact absurd rfl hqne
          | cons j r' =>
            simp only [shiftScopePath, List.cons.injEq] at hshift
            rcases hshift with ⟨hj, rfl⟩
            have hj' : i - sk₁.length = j := by omega
            rwa [hj']

private lemma subtermAtScope_seq_left {D O : Type*} (t₁ t₂ : DemTerm D O)
    {i : ℕ} (hi : i < t₁.skeleton.length) (rest : ScopePath) :
    (DemTerm.seq t₁ t₂).subtermAtScope (i :: rest) = t₁.subtermAtScope (i :: rest) := by
  have hlen : i < t₁.topRepeatBodies.length := (topRepeatBodies_length t₁) ▸ hi
  simp [List.getElem?_append, hlen]

private lemma subtermAtScope_seq_right {D O : Type*} (t₁ t₂ : DemTerm D O)
    (j : ℕ) (rest : ScopePath) :
    (DemTerm.seq t₁ t₂).subtermAtScope ((t₁.skeleton.length + j) :: rest) =
      t₂.subtermAtScope (j :: rest) := by
  have hlen : ¬ (t₁.skeleton.length + j < t₁.topRepeatBodies.length) := by
    rw [topRepeatBodies_length]; omega
  have hsub : t₁.skeleton.length + j - t₁.topRepeatBodies.length = j := by
    rw [topRepeatBodies_length]; omega
  simp [List.getElem?_append, hlen, hsub]

private lemma scopeMultiplier_seq_left {D O : Type*} (t₁ t₂ : DemTerm D O)
    {i : ℕ} (hi : i < t₁.skeleton.length) (rest : ScopePath) :
    (DemTerm.seq t₁ t₂).skeleton.scopeMultiplier (i :: rest) =
      t₁.skeleton.scopeMultiplier (i :: rest) := by
  simp [scopeMultiplier_cons, List.getElem?_append, hi]

private lemma scopeMultiplier_seq_right {D O : Type*} (t₁ t₂ : DemTerm D O)
    (j : ℕ) (rest : ScopePath) :
    (DemTerm.seq t₁ t₂).skeleton.scopeMultiplier ((t₁.skeleton.length + j) :: rest) =
      t₂.skeleton.scopeMultiplier (j :: rest) := by
  have hi : ¬ (t₁.skeleton.length + j < t₁.skeleton.length) := by omega
  simp [scopeMultiplier_cons, List.getElem?_append, hi]

private lemma scopePathDist_seq_left {D O : Type*} [DecidableEq D] [DecidableEq O]
    (t₁ t₂ : DemTerm D O) {p : ScopePath} (hp : p ∈ (Skeleton.paths t₁.skeleton).erase []) :
    scopePathDist (.seq t₁ t₂) p = scopePathDist t₁ p := by
  rw [Finset.mem_erase, mem_skeleton_paths] at hp
  rcases hp with ⟨hpne, hp⟩
  cases p with
  | nil => exact absurd rfl hpne
  | cons i rest =>
    rw [Skeleton.hasPath_cons] at hp
    rcases hp with ⟨node, hnode, _⟩
    have hi : i < t₁.skeleton.length := (List.getElem?_eq_some_iff.mp hnode).1
    simp only [scopePathDist_def, subtermAtScope_seq_left t₁ t₂ hi rest,
      scopeMultiplier_seq_left t₁ t₂ hi rest]

private lemma scopePathDist_seq_right {D O : Type*} [DecidableEq D] [DecidableEq O]
    (t₁ t₂ : DemTerm D O) {q : ScopePath} (hq : q ∈ (Skeleton.paths t₂.skeleton).erase []) :
    scopePathDist (.seq t₁ t₂) (shiftScopePath t₁.skeleton.length q) = scopePathDist t₂ q := by
  rw [Finset.mem_erase] at hq
  cases q with
  | nil => exact absurd rfl hq.1
  | cons j rest =>
    simp only [shiftScopePath, scopePathDist_def, subtermAtScope_seq_right t₁ t₂ j rest,
      scopeMultiplier_seq_right t₁ t₂ j rest]

/-- The unrolled global distribution `scopeDist t.unroll` equals the iterated XOR-convolution
over all valid scope paths `path` in `t.skeleton` of
`xorConvPow (scopeDist ((t.subtermAtScope path).getD .empty)) (t.skeleton.scopeMultiplier path)`. -/
theorem scopeDist_unroll_eq_xorConvFinset {D O : Type*} [DecidableEq D] [DecidableEq O]
    (t : DemTerm D O) :
    scopeDist t.unroll = xorConvFinset (Skeleton.paths t.skeleton) (scopePathDist t) := by
  induction t with
  | empty =>
    have hpaths : Skeleton.paths (DemTerm.empty : DemTerm D O).skeleton = {[]} := by
      ext p; cases p <;> simp
    rw [hpaths, xorConvFinset_singleton]; simp [scopePathDist_def]
  | error p S =>
    have hpaths : Skeleton.paths (DemTerm.error p S : DemTerm D O).skeleton = {[]} := by
      ext path; cases path <;> simp
    rw [hpaths, xorConvFinset_singleton]; simp [scopePathDist_def]
  | seq t₁ t₂ ih₁ ih₂ =>
    rw [DemTerm.unroll_seq, scopeDist_seq, ih₁, ih₂, DemTerm.skeleton_seq, skeleton_paths_append]
    have hnotmem1 : [] ∉ (Skeleton.paths t₁.skeleton).erase [] := Finset.notMem_erase [] _
    have hnotmem2 : [] ∉ ((Skeleton.paths t₂.skeleton).erase []).image
        (shiftScopePath t₁.skeleton.length) := by
      simp only [Finset.mem_image, Finset.mem_erase, not_exists, not_and]
      rintro q ⟨hqne, _⟩ hq
      cases q with
      | nil => exact absurd rfl hqne
      | cons _ _ => cases hq
    have hdisj : Disjoint ((Skeleton.paths t₁.skeleton).erase [])
        (((Skeleton.paths t₂.skeleton).erase []).image (shiftScopePath t₁.skeleton.length)) := by
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_erase, mem_skeleton_paths] at hp₁
      rcases Finset.mem_image.mp hp₂ with ⟨q, hq, rfl⟩
      rw [Finset.mem_erase] at hq
      cases q with
      | nil => exact absurd rfl hq.1
      | cons j rest =>
        simp only [shiftScopePath, Skeleton.hasPath_cons] at hp₁
        rcases hp₁.2 with ⟨node, hnode, _⟩
        have hi := (List.getElem?_eq_some_iff.mp hnode).1
        omega
    rw [xorConvFinset_insert (Finset.notMem_union.mpr ⟨hnotmem1, hnotmem2⟩),
      xorConvFinset_union_of_disjoint hdisj,
      xorConvFinset_image (shiftScopePath_injOn t₁.skeleton.length _ (Finset.notMem_erase [] _)),
      xorConvFinset_congr (fun p hp ↦ scopePathDist_seq_left t₁ t₂ hp),
      xorConvFinset_congr (fun q hq ↦ scopePathDist_seq_right t₁ t₂ hq)]
    have htop : scopePathDist (.seq t₁ t₂) [] =
        xorConv (scopePathDist t₁ []) (scopePathDist t₂ []) := by
      simp [scopePathDist_def]
    have hsplit1 : xorConvFinset (Skeleton.paths t₁.skeleton) (scopePathDist t₁) =
        xorConv (scopePathDist t₁ [])
          (xorConvFinset ((Skeleton.paths t₁.skeleton).erase []) (scopePathDist t₁)) := by
      have h0 : [] ∈ Skeleton.paths t₁.skeleton := by simp
      conv_lhs => rw [← Finset.insert_erase h0, xorConvFinset_insert hnotmem1]
    have hsplit2 : xorConvFinset (Skeleton.paths t₂.skeleton) (scopePathDist t₂) =
        xorConv (scopePathDist t₂ [])
          (xorConvFinset ((Skeleton.paths t₂.skeleton).erase []) (scopePathDist t₂)) := by
      have h0 : [] ∈ Skeleton.paths t₂.skeleton := by simp
      conv_lhs => rw [← Finset.insert_erase h0, xorConvFinset_insert (Finset.notMem_erase [] _)]
    rw [htop, hsplit1, hsplit2, xorConv_assoc, xorConv_assoc]
    congr 1; rw [← xorConv_assoc, xorConv_comm _ (scopePathDist t₂ []), xorConv_assoc]
  | «repeat» n body ih =>
    rw [scopeDist_unroll_repeat, ih, DemTerm.skeleton_repeat, skeleton_paths_repeat]
    have hinj : Set.InjOn (0 :: ·) (Skeleton.paths body.skeleton : Set ScopePath) :=
      fun _ _ _ _ h ↦ (List.cons.inj h).2
    have hnotmem : [] ∉ (Skeleton.paths body.skeleton).image (0 :: ·) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro p _ h; cases h
    rw [xorConvFinset_insert hnotmem, xorConvFinset_image hinj]
    have htop : scopePathDist (.repeat n body) [] = PMF.pure 0 := by simp [scopePathDist_def]
    have hbody : xorConvFinset (Skeleton.paths body.skeleton)
          (fun p ↦ scopePathDist (.repeat n body) (0 :: p)) =
        xorConvFinset (Skeleton.paths body.skeleton)
          (fun p ↦ xorConvPow (scopePathDist body p) n) :=
      xorConvFinset_congr fun p _ ↦ by
        simp [scopePathDist_def, scopeMultiplier_cons, xorConvPow_mul]
    rw [htop, pure_zero_xorConv, hbody, ← xorConvPow_xorConvFinset]

/-- Iterated XOR-convolution over `Finset.univ : Finset (ScopePos t)` for `scopeDist t.unroll`. -/
theorem scopeDist_unroll_eq_xorConvFinset_scopePos
    {D O : Type*} [DecidableEq D] [DecidableEq O] (t : DemTerm D O) :
    scopeDist t.unroll =
      xorConvFinset (Finset.univ : Finset (ScopePos t)) fun p ↦
        xorConvPow (scopeDist ((t.subtermAtScope p.1).getD .empty))
          (t.skeleton.scopeMultiplier p.1) := by
  rw [scopeDist_unroll_eq_xorConvFinset]
  have himg : (Finset.univ : Finset (ScopePos t)).image Subtype.val =
      Skeleton.paths t.skeleton := by
    ext path
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, mem_skeleton_paths]
    exact ⟨fun ⟨_, h, rfl⟩ ↦ h, fun h ↦ ⟨path, h, rfl⟩⟩
  rw [← himg, xorConvFinset_image (fun _ _ _ _ h ↦ Subtype.ext h)]
  rfl

/-- Soundness of scope-local equivalence for decoder-equivalence: if $t_1 \sim t_2$, then
$t_1 \approx t_2$. -/
theorem decoderEquiv_of_scopeEquiv {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t₁ t₂ : DemTerm D O} (h : ScopeEquiv t₁ t₂) : DecoderEquiv t₁ t₂ := by
  rw [decoderEquiv_iff, scopeDist_unroll_eq_xorConvFinset t₁,
    scopeDist_unroll_eq_xorConvFinset t₂, h.1]
  refine xorConvFinset_congr fun path _ ↦ ?_
  simp only [scopePathDist_def, h.1]
  have hopt : ∀ o : Option (DemTerm D O),
      scopeDist (o.getD .empty) = (o.map scopeDist).getD (PMF.pure 0) := by
    intro o; cases o <;> simp
  rw [hopt, hopt, h.2 path]

end UnrolledScopeTree

/-! ### 2. Observable-Separation, Detector-Separation, and Completeness -/

section SeparationAndCompleteness

section TargetExtractors

variable {D O : Type*} [DecidableEq D] [DecidableEq O]

/-- Finset of detector and observable targets occurring in top-level `error` instructions of `t`
(not inside nested `REPEAT` blocks). -/
def DemTerm.topLocalTargets : DemTerm D O → Finset (D ⊕ O)
  | .empty => ∅
  | .error _ S => S.toFinset
  | .seq t₁ t₂ => t₁.topLocalTargets ∪ t₂.topLocalTargets
  | .repeat _ _ => ∅

@[simp]
theorem DemTerm.topLocalTargets_empty :
    (DemTerm.empty : DemTerm D O).topLocalTargets = ∅ := rfl

@[simp]
theorem DemTerm.topLocalTargets_error (p : Prob) (S : Multiset (D ⊕ O)) :
    (DemTerm.error p S : DemTerm D O).topLocalTargets = S.toFinset := rfl

@[simp]
theorem DemTerm.topLocalTargets_seq (t₁ t₂ : DemTerm D O) :
    (DemTerm.seq t₁ t₂).topLocalTargets = t₁.topLocalTargets ∪ t₂.topLocalTargets := rfl

@[simp]
theorem DemTerm.topLocalTargets_repeat (n : ℕ+) (body : DemTerm D O) :
    (DemTerm.repeat n body).topLocalTargets = ∅ := rfl

/-- Finset of targets appearing in instructions directly at scope path `path` of `t`. -/
def DemTerm.scopeTargetsAt (t : DemTerm D O) (path : ScopePath) : Finset (D ⊕ O) :=
  match t.subtermAtScope path with
  | some u => u.topLocalTargets
  | none => ∅

/-- Definitional unfolding lemma for `DemTerm.scopeTargetsAt`. -/
theorem DemTerm.scopeTargetsAt_def (t : DemTerm D O) (path : ScopePath) :
    t.scopeTargetsAt path =
      match t.subtermAtScope path with
      | some u => u.topLocalTargets
      | none => ∅ := rfl

@[simp]
theorem DemTerm.scopeTargetsAt_nil (t : DemTerm D O) :
    t.scopeTargetsAt [] = t.topLocalTargets := rfl

/-- Finset of observable indices appearing in instructions directly at scope path `path` of `t`. -/
def DemTerm.scopeObsAt (t : DemTerm D O) (path : ScopePath) : Finset O :=
  (t.scopeTargetsAt path).toRight

/-- Definitional unfolding lemma for `DemTerm.scopeObsAt`. -/
theorem DemTerm.scopeObsAt_def (t : DemTerm D O) (path : ScopePath) :
    t.scopeObsAt path = (t.scopeTargetsAt path).toRight := rfl

@[simp]
theorem DemTerm.mem_scopeObsAt (t : DemTerm D O) (path : ScopePath) (j : O) :
    j ∈ t.scopeObsAt path ↔ Sum.inr j ∈ t.scopeTargetsAt path := Finset.mem_toRight

/-- Finset of detector indices appearing in instructions directly at scope path `path` of `t`. -/
def DemTerm.scopeDetAt (t : DemTerm D O) (path : ScopePath) : Finset D :=
  (t.scopeTargetsAt path).toLeft

/-- Definitional unfolding lemma for `DemTerm.scopeDetAt`. -/
theorem DemTerm.scopeDetAt_def (t : DemTerm D O) (path : ScopePath) :
    t.scopeDetAt path = (t.scopeTargetsAt path).toLeft := rfl

@[simp]
theorem DemTerm.mem_scopeDetAt (t : DemTerm D O) (path : ScopePath) (i : D) :
    i ∈ t.scopeDetAt path ↔ Sum.inl i ∈ t.scopeTargetsAt path := Finset.mem_toLeft

/-- Predicate asserting that `t` is observable-separated: each observable index appears in
instructions of at most one scope of `t`. -/
def IsObservableSeparated (t : DemTerm D O) : Prop :=
  ∀ p₁ p₂ : ScopePath, ∀ j : O, j ∈ t.scopeObsAt p₁ → j ∈ t.scopeObsAt p₂ → p₁ = p₂

/-- Definitional unfolding lemma for `IsObservableSeparated`. -/
theorem isObservableSeparated_def (t : DemTerm D O) :
    IsObservableSeparated t =
      (∀ p₁ p₂ j, j ∈ t.scopeObsAt p₁ → j ∈ t.scopeObsAt p₂ → p₁ = p₂) := rfl

/-- Characterization of `IsObservableSeparated`. -/
theorem isObservableSeparated_iff {t : DemTerm D O} :
    IsObservableSeparated t ↔
      ∀ p₁ p₂ j, j ∈ t.scopeObsAt p₁ → j ∈ t.scopeObsAt p₂ → p₁ = p₂ := Iff.rfl

/-- Predicate asserting that `t` is detector-separated: each detector index appears in
instructions of at most one scope of `t`. -/
def IsDetectorSeparated (t : DemTerm D O) : Prop :=
  ∀ p₁ p₂ : ScopePath, ∀ i : D, i ∈ t.scopeDetAt p₁ → i ∈ t.scopeDetAt p₂ → p₁ = p₂

/-- Definitional unfolding lemma for `IsDetectorSeparated`. -/
theorem isDetectorSeparated_def (t : DemTerm D O) :
    IsDetectorSeparated t =
      (∀ p₁ p₂ i, i ∈ t.scopeDetAt p₁ → i ∈ t.scopeDetAt p₂ → p₁ = p₂) := rfl

/-- Characterization of `IsDetectorSeparated`. -/
theorem isDetectorSeparated_iff {t : DemTerm D O} :
    IsDetectorSeparated t ↔
      ∀ p₁ p₂ i, i ∈ t.scopeDetAt p₁ → i ∈ t.scopeDetAt p₂ → p₁ = p₂ := Iff.rfl

/-- Predicate asserting that `t₁` and `t₂` assign the same observable sets to every scope path. -/
def SameObsAllocation (t₁ t₂ : DemTerm D O) : Prop :=
  ∀ path : ScopePath, t₁.scopeObsAt path = t₂.scopeObsAt path

/-- Definitional unfolding lemma for `SameObsAllocation`. -/
theorem sameObsAllocation_def (t₁ t₂ : DemTerm D O) :
    SameObsAllocation t₁ t₂ = (∀ path : ScopePath, t₁.scopeObsAt path = t₂.scopeObsAt path) := rfl

/-- Characterization of `SameObsAllocation`. -/
theorem sameObsAllocation_iff {t₁ t₂ : DemTerm D O} :
    SameObsAllocation t₁ t₂ ↔ ∀ path, t₁.scopeObsAt path = t₂.scopeObsAt path := Iff.rfl

/-- Predicate asserting that `t₁` and `t₂` assign the same detector sets to every scope path. -/
def SameDetAllocation (t₁ t₂ : DemTerm D O) : Prop :=
  ∀ path : ScopePath, t₁.scopeDetAt path = t₂.scopeDetAt path

/-- Definitional unfolding lemma for `SameDetAllocation`. -/
theorem sameDetAllocation_def (t₁ t₂ : DemTerm D O) :
    SameDetAllocation t₁ t₂ = (∀ path : ScopePath, t₁.scopeDetAt path = t₂.scopeDetAt path) := rfl

/-- Characterization of `SameDetAllocation`. -/
theorem sameDetAllocation_iff {t₁ t₂ : DemTerm D O} :
    SameDetAllocation t₁ t₂ ↔ ∀ path, t₁.scopeDetAt path = t₂.scopeDetAt path := Iff.rfl

end TargetExtractors

section CompletenessProof

/-- Two `AddMonoidHom`s agreeing on all `targetVec` images of local target multisets induce the
same pushforward of `scopeDist u`. -/
theorem map_addMonoidHom_scopeDist_eq_of_targetVec {D O α : Type*}
    [DecidableEq D] [DecidableEq O] [AddCommGroup α] (g h : DemConfig D O →+ α)
    {u : DemTerm D O}
    (htv : ∀ T : Multiset (D ⊕ O), T.toFinset ⊆ u.topLocalTargets →
      g (targetVec T) = h (targetVec T)) :
    (scopeDist u).map g = (scopeDist u).map h := by
  induction u with
  | empty | «repeat» _ _ _ =>
    simp only [scopeDist_empty, scopeDist_repeat, map_addMonoidHom_pure_zero]
  | error p T =>
    simp only [scopeDist_error, bernoulliConfigPMF_def, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.map · (bernoulliBoolPMF p)) (funext fun b ↦ ?_)
    cases b
    · simp only [Bool.cond_false, map_zero]
    · exact htv T (by simp)
  | seq a b iha ihb =>
    rw [scopeDist_seq, map_addMonoidHom_xorConv g, map_addMonoidHom_xorConv h,
      iha (fun T hT ↦ htv T (hT.trans (by simp))), ihb (fun T hT ↦ htv T (hT.trans (by simp)))]

private def restrictFinsetHom {D O : Type*} (F : Finset (D ⊕ O)) :
    DemConfig D O →+ (F → ZMod 2) where
  toFun x a := Sum.elim x.1 x.2 a.1
  map_zero' := by ext a; rcases a with ⟨d | o, _⟩ <;> rfl
  map_add' x y := by ext a; rcases a with ⟨d | o, _⟩ <;> rfl

private def extendFinsetHom {D O : Type*} [DecidableEq D] [DecidableEq O] (F : Finset (D ⊕ O)) :
    (F → ZMod 2) →+ DemConfig D O where
  toFun y :=
    (fun d ↦ if h : Sum.inl d ∈ F then y ⟨Sum.inl d, h⟩ else 0,
     fun o ↦ if h : Sum.inr o ∈ F then y ⟨Sum.inr o, h⟩ else 0)
  map_zero' := by ext d <;> simp
  map_add' y₁ y₂ := by
    ext d
    · by_cases h : Sum.inl d ∈ F <;> simp [h]
    · by_cases h : Sum.inr d ∈ F <;> simp [h]

private lemma extend_restrict_targetVec {D O : Type*} [DecidableEq D] [DecidableEq O]
    {F : Finset (D ⊕ O)} {S : Multiset (D ⊕ O)} (hsub : S.toFinset ⊆ F) :
    extendFinsetHom F (restrictFinsetHom F (targetVec S)) = targetVec S := by
  ext x
  · by_cases hF : Sum.inl x ∈ F
    · simp [extendFinsetHom, restrictFinsetHom, hF]
    · have hx : Sum.inl x ∉ effectiveTargets S :=
        fun h ↦ hF (hsub (effectiveTargets_subset_toFinset S h))
      simp only [extendFinsetHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dite_eq_right_iff,
        targetVec_fst, hx, ↓reduceIte]
      exact fun h ↦ absurd h hF
  · by_cases hF : Sum.inr x ∈ F
    · simp [extendFinsetHom, restrictFinsetHom, hF]
    · have hx : Sum.inr x ∉ effectiveTargets S :=
        fun h ↦ hF (hsub (effectiveTargets_subset_toFinset S h))
      simp only [extendFinsetHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dite_eq_right_iff,
        targetVec_snd, hx, ↓reduceIte]
      exact fun h ↦ absurd h hF

private lemma map_extend_restrict_scopeDist {D O : Type*} [DecidableEq D] [DecidableEq O]
    {F : Finset (D ⊕ O)} {u : DemTerm D O} (hsub : u.topLocalTargets ⊆ F) :
    ((scopeDist u).map (restrictFinsetHom F)).map (extendFinsetHom F) = scopeDist u := by
  rw [PMF.map_comp]
  have h := map_addMonoidHom_scopeDist_eq_of_targetVec
    ((extendFinsetHom F).comp (restrictFinsetHom F)) (AddMonoidHom.id _) (u := u)
    (fun T hT ↦ extend_restrict_targetVec (hT.trans hsub))
  simpa only [AddMonoidHom.coe_comp, AddMonoidHom.coe_id, PMF.map_id] using h

private lemma restrictFinsetHom_targetVec_of_disjoint
    {D O : Type*} [DecidableEq D] [DecidableEq O]
    {F : Finset (D ⊕ O)} {S : Multiset (D ⊕ O)} (hdisj : Disjoint S.toFinset F) :
    restrictFinsetHom F (targetVec S) = 0 := by
  ext a
  have haS : a.1 ∉ effectiveTargets S := fun h ↦
    Finset.disjoint_left.mp hdisj (effectiveTargets_subset_toFinset S h) a.2
  cases ha : a.1 <;> (rw [ha] at haS; simp [restrictFinsetHom, ha, haS])

private lemma map_restrictFinsetHom_eq_pure_zero_of_disjoint
    {D O : Type*} [DecidableEq D] [DecidableEq O]
    {F : Finset (D ⊕ O)} {u : DemTerm D O} (hdisj : Disjoint u.topLocalTargets F) :
    (scopeDist u).map (restrictFinsetHom F) = PMF.pure 0 := by
  rw [map_addMonoidHom_scopeDist_eq_of_targetVec (restrictFinsetHom F) 0 (u := u)
    (fun T hT ↦ restrictFinsetHom_targetVec_of_disjoint (hdisj.mono_left hT)),
    map_zero_hom_eq_pure_zero]

private lemma walshExpect_map_restrictFinsetHom_pos
    {D O : Type*} [DecidableEq D] [DecidableEq O]
    (F : Finset (D ⊕ O)) (u : DemTerm D O) (s : F → ZMod 2) :
    0 < walshExpect ((scopeDist u).map (restrictFinsetHom F)) s := by
  induction u with
  | empty => simp [map_addMonoidHom_pure_zero]
  | error p S =>
    have hmap : (scopeDist (DemTerm.error p S)).map (restrictFinsetHom F) =
        bernoulliConfigPMF p (restrictFinsetHom F (targetVec S)) := by
      simp only [scopeDist_error, bernoulliConfigPMF_def, PMF.map_comp, Function.comp_def]
      refine congrArg (PMF.map · (bernoulliBoolPMF p)) (funext fun b ↦ ?_)
      cases b <;> simp
    rw [hmap, walshExpect_bernoulliConfigPMF]
    split_ifs <;> [exact zero_lt_one; exact Prob.one_sub_two_mul_pos p]
  | seq a b iha ihb =>
    rw [scopeDist_seq, map_addMonoidHom_xorConv, walshExpect_xorConv]; exact mul_pos iha ihb
  | «repeat» n body _ => simp [map_addMonoidHom_pure_zero]

private lemma walshExpect_xorConvPow {α : Type*} [Fintype α] [DecidableEq α]
    (μ : PMF (α → ZMod 2)) (n : ℕ) (s : α → ZMod 2) :
    walshExpect (xorConvPow μ n) s = (walshExpect μ s) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [xorConvPow_succ, walshExpect_xorConv, ih, pow_succ']

private lemma disjoint_scopeTargetsAt_of_separated
    {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t₁ t₂ : DemTerm D O} (hobs₁ : IsObservableSeparated t₁)
    (hobsAlloc : SameObsAllocation t₁ t₂)
    (hdet₁ : IsDetectorSeparated t₁)
    (hdetAlloc : SameDetAllocation t₁ t₂)
    {p path : ScopePath} (hne : p ≠ path) :
    Disjoint (t₁.scopeTargetsAt p) (t₁.scopeTargetsAt path ∪ t₂.scopeTargetsAt path) := by
  rw [Finset.disjoint_left]
  intro x hxp hxF
  cases x with
  | inl i =>
    rw [← DemTerm.mem_scopeDetAt] at hxp
    rcases Finset.mem_union.mp hxF with hx1 | hx2
    · rw [← DemTerm.mem_scopeDetAt] at hx1; exact hne (hdet₁ p path i hxp hx1)
    · rw [← DemTerm.mem_scopeDetAt, ← hdetAlloc path] at hx2; exact hne (hdet₁ p path i hxp hx2)
  | inr j =>
    rw [← DemTerm.mem_scopeObsAt] at hxp
    rcases Finset.mem_union.mp hxF with hx1 | hx2
    · rw [← DemTerm.mem_scopeObsAt] at hx1; exact hne (hobs₁ p path j hxp hx1)
    · rw [← DemTerm.mem_scopeObsAt, ← hobsAlloc path] at hx2; exact hne (hobs₁ p path j hxp hx2)

private lemma map_restrictFinsetHom_unroll_eq
    {D O : Type*} [DecidableEq D] [DecidableEq O]
    (t : DemTerm D O) (F : Finset (D ⊕ O)) (path : ScopePath)
    (hpath : t.skeleton.hasPath path)
    (hdisj : ∀ p ∈ Skeleton.paths t.skeleton, p ≠ path → Disjoint (t.scopeTargetsAt p) F) :
    (scopeDist t.unroll).map (restrictFinsetHom F) =
      xorConvPow ((scopeDist ((t.subtermAtScope path).getD .empty)).map (restrictFinsetHom F))
        (t.skeleton.scopeMultiplier path) := by
  rw [scopeDist_unroll_eq_xorConvFinset t, map_addMonoidHom_xorConvFinset (restrictFinsetHom F)]
  have hcongr : xorConvFinset (Skeleton.paths t.skeleton)
        (fun p ↦ (scopePathDist t p).map (restrictFinsetHom F)) =
      xorConvFinset (Skeleton.paths t.skeleton) (fun p ↦
        xorConvPow ((scopeDist ((t.subtermAtScope p).getD .empty)).map (restrictFinsetHom F))
          (t.skeleton.scopeMultiplier p)) :=
    xorConvFinset_congr fun p _ ↦ by
      simp only [scopePathDist_def, map_addMonoidHom_xorConvPow]
  rw [hcongr]
  refine xorConvFinset_eq_single path (mem_skeleton_paths.mpr hpath) fun p hp hne ↦ ?_
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp
    ((subtermAtScope_isSome_iff_hasPath t p).mpr (mem_skeleton_paths.mp hp))
  have hloc : u.topLocalTargets = t.scopeTargetsAt p := by simp [DemTerm.scopeTargetsAt_def, hu]
  rw [hu, Option.getD_some, map_restrictFinsetHom_eq_pure_zero_of_disjoint (hloc ▸ hdisj p hp hne),
    xorConvPow_pure_zero]

/-- Repaired completeness criterion: for skeleton-compatible DEM
terms that are observable-separated and detector-separated with matching observable-scope and
detector-scope allocations, scope-local equivalence coincides with decoder-equivalence
($t_1 \sim t_2 \iff t_1 \approx t_2$). -/
theorem completeness_of_separated {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t₁ t₂ : DemTerm D O} (hskel : t₁.skeleton = t₂.skeleton)
    (hobs₁ : IsObservableSeparated t₁) (hobs₂ : IsObservableSeparated t₂)
    (hobsAlloc : SameObsAllocation t₁ t₂)
    (hdet₁ : IsDetectorSeparated t₁) (hdet₂ : IsDetectorSeparated t₂)
    (hdetAlloc : SameDetAllocation t₁ t₂) :
    ScopeEquiv t₁ t₂ ↔ DecoderEquiv t₁ t₂ := by
  refine ⟨decoderEquiv_of_scopeEquiv, fun hdec ↦ ?_⟩
  rw [scopeEquiv_iff]
  refine ⟨hskel, fun path ↦ ?_⟩
  by_cases hpath : t₁.skeleton.hasPath path
  · have hpath₂ : t₂.skeleton.hasPath path := hskel ▸ hpath
    obtain ⟨u₁, hu₁⟩ :=
      Option.isSome_iff_exists.mp ((subtermAtScope_isSome_iff_hasPath t₁ path).mpr hpath)
    obtain ⟨u₂, hu₂⟩ :=
      Option.isSome_iff_exists.mp ((subtermAtScope_isSome_iff_hasPath t₂ path).mpr hpath₂)
    rw [hu₁, hu₂, Option.map_some, Option.map_some]
    congr 1
    let F : Finset (D ⊕ O) := t₁.scopeTargetsAt path ∪ t₂.scopeTargetsAt path
    have hdisj₁ : ∀ p ∈ Skeleton.paths t₁.skeleton, p ≠ path →
        Disjoint (t₁.scopeTargetsAt p) F :=
      fun p _ hne ↦ disjoint_scopeTargetsAt_of_separated hobs₁ hobsAlloc hdet₁ hdetAlloc hne
    have hdisj₂ : ∀ p ∈ Skeleton.paths t₂.skeleton, p ≠ path →
        Disjoint (t₂.scopeTargetsAt p) F := by
      intro p _ hne
      have hF : F = t₂.scopeTargetsAt path ∪ t₁.scopeTargetsAt path := Finset.union_comm _ _
      rw [hF]
      exact disjoint_scopeTargetsAt_of_separated hobs₂ (fun q ↦ (hobsAlloc q).symm)
        hdet₂ (fun q ↦ (hdetAlloc q).symm) hne
    have hmap₁ := map_restrictFinsetHom_unroll_eq t₁ F path hpath hdisj₁
    have hmap₂ := map_restrictFinsetHom_unroll_eq t₂ F path hpath₂ hdisj₂
    rw [hu₁, Option.getD_some] at hmap₁
    rw [hu₂, Option.getD_some, ← hskel] at hmap₂
    have heq_pow :
        xorConvPow ((scopeDist u₁).map (restrictFinsetHom F)) (t₁.skeleton.scopeMultiplier path) =
          xorConvPow ((scopeDist u₂).map (restrictFinsetHom F))
            (t₁.skeleton.scopeMultiplier path) := by
      rw [← hmap₁, ← hmap₂, decoderEquiv_iff.mp hdec]
    have hmap_eq : (scopeDist u₁).map (restrictFinsetHom F) =
        (scopeDist u₂).map (restrictFinsetHom F) := by
      refine walshExpect_injective (funext fun s ↦ ?_)
      have hpow_real :
          (walshExpect ((scopeDist u₁).map (restrictFinsetHom F)) s) ^
              (t₁.skeleton.scopeMultiplier path) =
            (walshExpect ((scopeDist u₂).map (restrictFinsetHom F)) s) ^
              (t₁.skeleton.scopeMultiplier path) := by
        rw [← walshExpect_xorConvPow, ← walshExpect_xorConvPow, heq_pow]
      exact (pow_left_inj₀
        (walshExpect_map_restrictFinsetHom_pos F u₁ s).le
        (walshExpect_map_restrictFinsetHom_pos F u₂ s).le
        (t₁.skeleton.scopeMultiplier_pos path).ne').mp hpow_real
    have hsub₁ : u₁.topLocalTargets ⊆ F :=
      (by simp [DemTerm.scopeTargetsAt_def, hu₁] : u₁.topLocalTargets = t₁.scopeTargetsAt path) ▸
        Finset.subset_union_left
    have hsub₂ : u₂.topLocalTargets ⊆ F :=
      (by simp [DemTerm.scopeTargetsAt_def, hu₂] : u₂.topLocalTargets = t₂.scopeTargetsAt path) ▸
        Finset.subset_union_right
    calc
      scopeDist u₁ = ((scopeDist u₁).map (restrictFinsetHom F)).map (extendFinsetHom F) :=
        (map_extend_restrict_scopeDist hsub₁).symm
      _ = ((scopeDist u₂).map (restrictFinsetHom F)).map (extendFinsetHom F) := by rw [hmap_eq]
      _ = scopeDist u₂ := map_extend_restrict_scopeDist hsub₂
  · have hpath₂ : ¬ t₂.skeleton.hasPath path := hskel ▸ hpath
    have h1 : t₁.subtermAtScope path = none :=
      Option.not_isSome_iff_eq_none.mp (mt (subtermAtScope_isSome_iff_hasPath t₁ path).mp hpath)
    have h2 : t₂.subtermAtScope path = none :=
      Option.not_isSome_iff_eq_none.mp (mt (subtermAtScope_isSome_iff_hasPath t₂ path).mp hpath₂)
    simp [h1, h2]

end CompletenessProof

/-! ### 3. Section 5 Counterexamples for Mismatched Scope Allocations -/

section AllocationCounterexamples

/-- Section 5 counterexample (`arXiv:2606.14677v1` lines 636–642):
`t₁ = REPEAT 2 {error(0.1) L0}` and `t₂ = REPEAT 2 {ε} ; error(0.18) L0` are skeleton-compatible,
observable-separated, detector-separated, and share detector-scope allocations, and they are
decoder-equivalent ($0.1 \oplus 0.1 = 0.18$), yet they are not scope-locally equivalent because
`SameObsAllocation` fails. -/
theorem counterexample_mismatched_obs_allocation :
    let p10 : Prob := Prob.ofRat (1 / 10) (by norm_num) (by norm_num)
    let p18 : Prob := Prob.ofRat (9 / 50) (by norm_num) (by norm_num)
    let t₁ : DemTerm ℕ ℕ := .repeat 2 (.error p10 {Sum.inr 0})
    let t₂ : DemTerm ℕ ℕ := .seq (.repeat 2 .empty) (.error p18 {Sum.inr 0})
    t₁.skeleton = t₂.skeleton ∧
      IsObservableSeparated t₁ ∧ IsObservableSeparated t₂ ∧
      IsDetectorSeparated t₁ ∧ IsDetectorSeparated t₂ ∧
      SameDetAllocation t₁ t₂ ∧
      DecoderEquiv t₁ t₂ ∧ ¬ ScopeEquiv t₁ t₂ := by
  let p10 : Prob := Prob.ofRat (1 / 10) (by norm_num) (by norm_num)
  let p18 : Prob := Prob.ofRat (9 / 50) (by norm_num) (by norm_num)
  let t₁ : DemTerm ℕ ℕ := .repeat 2 (.error p10 {Sum.inr 0})
  let t₂ : DemTerm ℕ ℕ := .seq (.repeat 2 .empty) (.error p18 {Sum.inr 0})
  have hobs₁ : IsObservableSeparated t₁ := by
    intro p₁ p₂ j hj₁ hj₂
    rcases p₁ with _ | ⟨_ | _, _ | _⟩ <;> rcases p₂ with _ | ⟨_ | _, _ | _⟩ <;>
      simp_all [t₁, DemTerm.scopeObsAt_def, DemTerm.scopeTargetsAt_def]
  have hobs₂ : IsObservableSeparated t₂ := by
    intro p₁ p₂ j hj₁ hj₂
    rcases p₁ with _ | ⟨_ | _, _ | _⟩ <;> rcases p₂ with _ | ⟨_ | _, _ | _⟩ <;>
      simp_all [t₂, DemTerm.scopeObsAt_def, DemTerm.scopeTargetsAt_def]
  have hdet₁ : IsDetectorSeparated t₁ := by
    intro p₁ p₂ i hi₁ hi₂
    rcases p₁ with _ | ⟨_ | _, _ | _⟩ <;>
      simp_all [t₁, DemTerm.scopeDetAt_def, DemTerm.scopeTargetsAt_def]
  have hdet₂ : IsDetectorSeparated t₂ := by
    intro p₁ p₂ i hi₁ hi₂
    rcases p₁ with _ | ⟨_ | _, _ | _⟩ <;>
      simp_all [t₂, DemTerm.scopeDetAt_def, DemTerm.scopeTargetsAt_def]
  have hdetAlloc : SameDetAllocation t₁ t₂ := by
    intro p
    ext x
    rcases p with _ | ⟨_ | _, _ | _⟩ <;>
      simp [t₁, t₂, DemTerm.scopeDetAt_def, DemTerm.scopeTargetsAt_def]
  have hfold : p10.xorFold p10 = p18 := by
    ext
    simp only [p10, p18, Prob.coe_xorFold, Prob.coe_ofRat, xorFoldReal_def]
    norm_num
  have hdec : DecoderEquiv t₁ t₂ := by
    rw [decoderEquiv_iff]
    have hu₁ : t₁.unroll = .seq (.error p10 {Sum.inr 0}) (.error p10 {Sum.inr 0}) := rfl
    have hu₂ : t₂.unroll = .seq (.seq .empty .empty) (.error p18 {Sum.inr 0}) := rfl
    rw [hu₁, hu₂, scopeDist_seq, scopeDist_seq, scopeDist_seq, scopeDist_empty, pure_zero_xorConv,
      pure_zero_xorConv, scopeDist_error, scopeDist_error,
      xorConv_bernoulliConfigPMF_same p10 p10 (demConfig_add_self _), hfold]
  have hnotSim : ¬ ScopeEquiv t₁ t₂ := by
    intro hsim
    have hbody := (scopeEquiv_iff.mp hsim).2 [0]
    simp only [t₁, t₂, subtermAtScope_cons, DemTerm.topRepeatBodies_seq,
      DemTerm.topRepeatBodies_repeat, DemTerm.topRepeatBodies_error, List.append_nil,
      List.getElem?_cons_zero, Option.bind_some, subtermAtScope_nil, Option.map_some,
      scopeDist_error, scopeDist_empty] at hbody
    have hbody' : bernoulliConfigPMF p10 (targetVec ({Sum.inr 0} : Multiset (ℕ ⊕ ℕ))) =
        PMF.pure 0 := Option.some.inj hbody
    let v : DemConfig ℕ ℕ := targetVec ({Sum.inr 0} : Multiset (ℕ ⊕ ℕ))
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h0 : v.2 0 = 0 := congrFun (congrArg Prod.snd hv0) 0
      have h1 : v.2 0 = 1 := by decide
      exact absurd (h1.symm.trans h0) (by decide)
    have heval := congrFun (DFunLike.coe_injective.eq_iff.mpr hbody') v
    rw [bernoulliConfigPMF_apply_self p10 hv_ne] at heval
    simp only [PMF.pure_apply, hv_ne, ↓reduceIte] at heval
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (p10 : ℝ) :=
      ENNReal.ofReal_pos.mpr (by simp [p10])
    rw [heval] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨rfl, hobs₁, hobs₂, hdet₁, hdet₂, hdetAlloc, hdec, hnotSim⟩

/-- Erratum counterexample for the Section 5 completeness criterion
in `arXiv:2606.14677v1`: `t₁ = REPEAT 2 {error(0.1) D0}` and `t₂ = REPEAT 2 {ε} ; error(0.18) D0`
satisfy skeleton-compatibility, observable-separation, identical observable-scope allocations, and
detector-separation, and they are decoder-equivalent ($0.1 \oplus 0.1 = 0.18$), yet they are not
scope-locally equivalent because `SameDetAllocation` is violated. -/
theorem counterexample_mismatched_det_allocation :
    let p10 : Prob := Prob.ofRat (1 / 10) (by norm_num) (by norm_num)
    let p18 : Prob := Prob.ofRat (9 / 50) (by norm_num) (by norm_num)
    let t₁ : DemTerm ℕ ℕ := .repeat 2 (.error p10 {Sum.inl 0})
    let t₂ : DemTerm ℕ ℕ := .seq (.repeat 2 .empty) (.error p18 {Sum.inl 0})
    t₁.skeleton = t₂.skeleton ∧
      IsObservableSeparated t₁ ∧ IsObservableSeparated t₂ ∧
      SameObsAllocation t₁ t₂ ∧
      IsDetectorSeparated t₁ ∧ IsDetectorSeparated t₂ ∧
      DecoderEquiv t₁ t₂ ∧ ¬ ScopeEquiv t₁ t₂ := by
  let p10 : Prob := Prob.ofRat (1 / 10) (by norm_num) (by norm_num)
  let p18 : Prob := Prob.ofRat (9 / 50) (by norm_num) (by norm_num)
  let t₁ : DemTerm ℕ ℕ := .repeat 2 (.error p10 {Sum.inl 0})
  let t₂ : DemTerm ℕ ℕ := .seq (.repeat 2 .empty) (.error p18 {Sum.inl 0})
  have hobs₁ : IsObservableSeparated t₁ := by
    intro p₁ p₂ j hj₁ hj₂
    rcases p₁ with _ | ⟨_ | _, _ | _⟩ <;>
      simp_all [t₁, DemTerm.scopeObsAt_def, DemTerm.scopeTargetsAt_def]
  have hobs₂ : IsObservableSeparated t₂ := by
    intro p₁ p₂ j hj₁ hj₂
    rcases p₁ with _ | ⟨_ | _, _ | _⟩ <;>
      simp_all [t₂, DemTerm.scopeObsAt_def, DemTerm.scopeTargetsAt_def]
  have hobsAlloc : SameObsAllocation t₁ t₂ := by
    intro p
    ext x
    rcases p with _ | ⟨_ | _, _ | _⟩ <;>
      simp [t₁, t₂, DemTerm.scopeObsAt_def, DemTerm.scopeTargetsAt_def]
  have hdet₁ : IsDetectorSeparated t₁ := by
    intro p₁ p₂ i hi₁ hi₂
    rcases p₁ with _ | ⟨_ | _, _ | _⟩ <;> rcases p₂ with _ | ⟨_ | _, _ | _⟩ <;>
      simp_all [t₁, DemTerm.scopeDetAt_def, DemTerm.scopeTargetsAt_def]
  have hdet₂ : IsDetectorSeparated t₂ := by
    intro p₁ p₂ i hi₁ hi₂
    rcases p₁ with _ | ⟨_ | _, _ | _⟩ <;> rcases p₂ with _ | ⟨_ | _, _ | _⟩ <;>
      simp_all [t₂, DemTerm.scopeDetAt_def, DemTerm.scopeTargetsAt_def]
  have hfold : p10.xorFold p10 = p18 := by
    ext
    simp only [p10, p18, Prob.coe_xorFold, Prob.coe_ofRat, xorFoldReal_def]
    norm_num
  have hdec : DecoderEquiv t₁ t₂ := by
    rw [decoderEquiv_iff]
    have hu₁ : t₁.unroll = .seq (.error p10 {Sum.inl 0}) (.error p10 {Sum.inl 0}) := rfl
    have hu₂ : t₂.unroll = .seq (.seq .empty .empty) (.error p18 {Sum.inl 0}) := rfl
    rw [hu₁, hu₂, scopeDist_seq, scopeDist_seq, scopeDist_seq, scopeDist_empty, pure_zero_xorConv,
      pure_zero_xorConv, scopeDist_error, scopeDist_error,
      xorConv_bernoulliConfigPMF_same p10 p10 (demConfig_add_self _), hfold]
  have hnotSim : ¬ ScopeEquiv t₁ t₂ := by
    intro hsim
    have hbody := (scopeEquiv_iff.mp hsim).2 [0]
    simp only [t₁, t₂, subtermAtScope_cons, DemTerm.topRepeatBodies_seq,
      DemTerm.topRepeatBodies_repeat, DemTerm.topRepeatBodies_error, List.append_nil,
      List.getElem?_cons_zero, Option.bind_some, subtermAtScope_nil, Option.map_some,
      scopeDist_error, scopeDist_empty] at hbody
    have hbody' : bernoulliConfigPMF p10 (targetVec ({Sum.inl 0} : Multiset (ℕ ⊕ ℕ))) =
        PMF.pure 0 := Option.some.inj hbody
    let v : DemConfig ℕ ℕ := targetVec ({Sum.inl 0} : Multiset (ℕ ⊕ ℕ))
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h0 : v.1 0 = 0 := congrFun (congrArg Prod.fst hv0) 0
      have h1 : v.1 0 = 1 := by decide
      exact absurd (h1.symm.trans h0) (by decide)
    have heval := congrFun (DFunLike.coe_injective.eq_iff.mpr hbody') v
    rw [bernoulliConfigPMF_apply_self p10 hv_ne] at heval
    simp only [PMF.pure_apply, hv_ne, ↓reduceIte] at heval
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (p10 : ℝ) :=
      ENNReal.ofReal_pos.mpr (by simp [p10])
    rw [heval] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨rfl, hobs₁, hobs₂, hobsAlloc, hdet₁, hdet₂, hdec, hnotSim⟩

end AllocationCounterexamples

end SeparationAndCompleteness

end Papers.arxiv_2606_14677

end
