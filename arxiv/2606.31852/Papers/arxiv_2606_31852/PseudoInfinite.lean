module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajab Aghamov, Andrey Kudinov, Maik Thanh
   Nguyen, and Jakob Piribauer, "On Modal Logics of Full Products of Neighborhood Frames",
   arXiv:2606.31852, https://arxiv.org/abs/2606.31852 (EPTCS 447, 2026, pp. 1-15, DOI:
   https://doi.org/10.4204/EPTCS.447.1). Original paper copyright (c) 2026 Aghamov, Kudinov,
   Nguyen & Piribauer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31852.Trees

/-!
# Pseudo-Infinite Sequence Neighborhood Frames $N_\omega^r$ and $N_\omega^i$ (`arXiv:2606.31852`)

Construction of the pseudo-infinite sequence domain $X$, the $\star$-forgetting projection
`forget`, the stabilization index `stabilizeIndex` ($st(\alpha)$), the decreasing neighborhood bases
`basicNhdR` and `basicNhdI` ($U_k(\alpha)$), and the neighborhood frames $N_\omega^r$ (`frameNr`)
and $N_\omega^i$ (`frameNi`), together with proofs that neither frame is Kripke, that `forget`
is a surjective neighborhood bounded morphism onto $N(T_\omega^r)$ and $N(T_\omega^i)$, and that
$\mathrm{Log}(N_\omega^r) = \mathbf{T}$ and $\mathrm{Log}(N_\omega^i) = \mathbf{D}$.

## Main declarations

- `MultiModal.PseudoInfSeq`: sequences in $(\mathbb{N} \cup \{\star\})^\omega$ eventually equal
  to $\star$ (`none`).
- `MultiModal.stabilizeIndex`, `MultiModal.forget`: stabilization index $st(\alpha)$ and
  $\star$-deletion map $\mathrm{forget}(\alpha) \in \mathbb{N}^*$.
- `MultiModal.basicNhdR`, `MultiModal.basicNhdI`: basic neighborhoods $U_k(\alpha)$ in
  $N_\omega^r$ and $N_\omega^i$.
- `MultiModal.frameNr`, `MultiModal.frameNi`: neighborhood frames $N_\omega^r$ and $N_\omega^i$.
- `MultiModal.frameNr_not_kripke`, `MultiModal.frameNi_not_kripke`: neither $N_\omega^r$ nor
  $N_\omega^i$ arises from a Kripke frame via `kripkeToNhd`.
- `MultiModal.isNhdBoundedMorphism_forget_nr`, `MultiModal.isNhdBoundedMorphism_forget_ni`,
  `MultiModal.forget_surjective`: `forget` is a surjective neighborhood bounded morphism from
  $N_\omega^r$ to $N(T_\omega^r)$ and from $N_\omega^i$ to $N(T_\omega^i)$.
- `MultiModal.frameNr_logic_eq_logicUniT`, `MultiModal.frameNi_logic_eq_logicUniD`:
  $\mathrm{Log}(N_\omega^r) = \mathbf{T}$ and $\mathrm{Log}(N_\omega^i) = \mathbf{D}$.

## Source correspondence

- `sections/pseudoinfinite.tex` (Remark and definitions of $X$,
  $\mathrm{forget}$, $st$, $U_k$, $N_\omega^r$, $N_\omega^i$, lines 8–61):
  `MultiModal.PseudoInfSeq`, `MultiModal.stabilizeIndex`, `MultiModal.forget`,
  `MultiModal.basicNhdR`, `MultiModal.basicNhdI`, `MultiModal.frameNr`, `MultiModal.frameNi`,
  `MultiModal.basicNhdR_ssubset_succ`, `MultiModal.frameNr_not_kripke`,
  `MultiModal.frameNi_not_kripke`, `MultiModal.logicUniT_subset_frameNr_logic`,
  `MultiModal.logicUniD_subset_frameNi_logic`.
- `sections/pseudoinfinite.tex` (Lemma, lines 63–67):
  `MultiModal.forget_surjective`, `MultiModal.isNhdBoundedMorphism_forget_nr`,
  `MultiModal.isNhdBoundedMorphism_forget_ni`, `MultiModal.frameNr_logic_eq_logicUniT`,
  `MultiModal.frameNi_logic_eq_logicUniD`.

## Formalization Notes

None.
-/

@[expose] public section

universe v

namespace MultiModal

section PseudoInfSeqDef

/-! ### Pseudo-Infinite Sequences, Stabilization Index, and `forget` -/

/-- A pseudo-infinite sequence over $\mathbb{N}$, i.e., a sequence in
$(\mathbb{N} \cup \{\star\})^\omega$ that is eventually $\star$ (`none`). -/
@[ext]
structure PseudoInfSeq where
  /-- Underlying `ℕ → Option ℕ` sequence, where `none` represents $\star$. -/
  seq : ℕ → Option ℕ
  /-- Stabilization witness: `seq` is eventually `none`. -/
  eventually_none : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → seq k = none

/-- `PseudoInfSeq` is inhabited by the constantly `none` sequence. -/
instance PseudoInfSeq.instNonempty : Nonempty PseudoInfSeq := ⟨⟨fun _ ↦ none, 0, fun _ _ ↦ rfl⟩⟩

/-- `PseudoInfSeq` has at least two distinct elements. -/
instance PseudoInfSeq.instNontrivial : Nontrivial PseudoInfSeq :=
  ⟨⟨⟨fun _ ↦ none, 0, fun _ _ ↦ rfl⟩,
    ⟨fun k ↦ if k = 0 then some 0 else none, 1, fun k hk ↦ by simp [Nat.ne_of_gt hk]⟩,
    fun h ↦ by
      have h0 : (none : Option ℕ) = some 0 := congrFun (congrArg PseudoInfSeq.seq h) 0
      cases h0⟩⟩

/-- Build a `PseudoInfSeq` from a list of `Option ℕ` padded infinitely with `none`. -/
def PseudoInfSeq.ofList (l : List (Option ℕ)) : PseudoInfSeq where
  seq k := (l[k]?).join
  eventually_none := ⟨l.length, fun k hk ↦ by simp [List.getElem?_eq_none hk]⟩

/-- The $k$-th entry of `PseudoInfSeq.ofList l` equals `(l[k]?).join`. -/
lemma PseudoInfSeq.ofList_seq (l : List (Option ℕ)) (k : ℕ) :
    (PseudoInfSeq.ofList l).seq k = (l[k]?).join := rfl

/-- Splice a sequence `α` up to index `m` with a shifted eventually-`none` tail `g`. -/
def PseudoInfSeq.patch (α : PseudoInfSeq) (m : ℕ) (g : ℕ → Option ℕ)
    (hg : ∃ r : ℕ, ∀ k : ℕ, r ≤ k → g k = none) : PseudoInfSeq where
  seq k := if k ≤ m then α.seq k else g (k - (m + 1))
  eventually_none :=
    let ⟨r, hr⟩ := hg
    ⟨m + 1 + r, fun k hk ↦ by
      have hgt : ¬ k ≤ m := by omega
      simp only [hgt, ↓reduceIte]
      exact hr (k - (m + 1)) (by omega)⟩

@[simp]
theorem PseudoInfSeq.patch_seq_of_le (α : PseudoInfSeq) (m : ℕ) (g : ℕ → Option ℕ)
    (hg : ∃ r : ℕ, ∀ k : ℕ, r ≤ k → g k = none) {k : ℕ} (hk : k ≤ m) :
    (α.patch m g hg).seq k = α.seq k := by
  simp [PseudoInfSeq.patch, hk]

@[simp]
theorem PseudoInfSeq.patch_seq_of_gt (α : PseudoInfSeq) (m : ℕ) (g : ℕ → Option ℕ)
    (hg : ∃ r : ℕ, ∀ k : ℕ, r ≤ k → g k = none) {k : ℕ} (hk : m < k) :
    (α.patch m g hg).seq k = g (k - (m + 1)) := by
  have hnot : ¬ k ≤ m := Nat.not_le_of_gt hk
  simp [PseudoInfSeq.patch, hnot]

/-- The stabilization index $st(\alpha) := \min \{ N \in \mathbb{N} \mid \forall k \ge N,\,
\alpha_k = \star \}$. -/
noncomputable def stabilizeIndex (α : PseudoInfSeq) : ℕ := by
  classical
  exact Nat.find α.eventually_none

lemma stabilizeIndex_def (α : PseudoInfSeq) :
    stabilizeIndex α = @Nat.find (fun N ↦ ∀ k, N ≤ k → α.seq k = none)
      (Classical.decPred _) α.eventually_none := rfl

/-- All entries at indices `≥ stabilizeIndex α` are `none`. -/
theorem stabilizeIndex_spec (α : PseudoInfSeq) {k : ℕ} (hk : stabilizeIndex α ≤ k) :
    α.seq k = none := by
  classical
  exact Nat.find_spec α.eventually_none k hk

/-- `stabilizeIndex α ≤ N` iff `α.seq k = none` for all `k ≥ N`. -/
theorem stabilizeIndex_le_iff (α : PseudoInfSeq) {N : ℕ} :
    stabilizeIndex α ≤ N ↔ ∀ k : ℕ, N ≤ k → α.seq k = none := by
  classical
  exact ⟨fun hle k hk ↦ stabilizeIndex_spec α (hle.trans hk),
    fun h ↦ Nat.find_min' α.eventually_none h⟩

/-- Every `some` entry of `α` occurs strictly before `stabilizeIndex α`. -/
theorem lt_stabilizeIndex_of_eq_some (α : PseudoInfSeq) {k n : ℕ} (hk : α.seq k = some n) :
    k < stabilizeIndex α := by
  by_contra hle
  have hnone := stabilizeIndex_spec α (Nat.le_of_not_lt hle)
  rw [hk] at hnone
  cases hnone

/-- The forget map $\mathrm{forget} : X \to \mathbb{N}^*$ deleting all occurrences of $\star$. -/
noncomputable def forget (α : PseudoInfSeq) : List ℕ :=
  (List.range (stabilizeIndex α)).filterMap α.seq

lemma forget_def (α : PseudoInfSeq) :
    forget α = (List.range (stabilizeIndex α)).filterMap α.seq := rfl

private lemma filterMap_range_add_eq (f : ℕ → Option ℕ) (a b : ℕ)
    (h : ∀ k : ℕ, a ≤ k → f k = none) :
    (List.range (a + b)).filterMap f = (List.range a).filterMap f := by
  rw [List.range_add, List.filterMap_append]
  have hemp : (List.map (a + ·) (List.range b)).filterMap f = [] := by
    rw [List.filterMap_map]
    induction List.range b with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, Function.comp_apply, h (a + x) (Nat.le_add_right a x)]
      exact ih
  rw [hemp, List.append_nil]

/-- `forget α` equals `(List.range N).filterMap α.seq` for any bound `N ≥ stabilizeIndex α`. -/
theorem forget_eq_filterMap_range (α : PseudoInfSeq) {N : ℕ} (hN : stabilizeIndex α ≤ N) :
    forget α = (List.range N).filterMap α.seq := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hN
  rw [hr, filterMap_range_add_eq α.seq (stabilizeIndex α) r (fun k hk ↦ stabilizeIndex_spec α hk)]
  rfl

/-- `forget (PseudoInfSeq.ofList (l.map some)) = l`. -/
theorem forget_ofList_map_some (l : List ℕ) :
    forget (PseudoInfSeq.ofList (l.map some)) = l := by
  let α := PseudoInfSeq.ofList (l.map some)
  have hst : stabilizeIndex α ≤ l.length := (stabilizeIndex_le_iff α).mpr fun k hk ↦ by
    dsimp only [α, PseudoInfSeq.ofList]
    rw [List.getElem?_eq_none (by simpa using hk)]
    rfl
  rw [forget_eq_filterMap_range α hst]
  have hsub : ∀ n : ℕ, n ≤ l.length →
      (List.range n).filterMap α.seq = l.take n := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filterMap_append, ih (Nat.le_of_succ_le hn), List.filterMap_cons]
      have hkt : k < l.length := Nat.lt_of_succ_le hn
      have hkseq : α.seq k = some l[k] := by
        dsimp only [α, PseudoInfSeq.ofList]
        rw [List.getElem?_eq_getElem (by simpa using hkt)]
        simp
      simp only [hkseq, List.filterMap_nil, List.take_succ_eq_append_getElem hkt]
  simpa using hsub l.length le_rfl

/-- `forget` is surjective onto `List ℕ`. -/
theorem forget_surjective : Function.Surjective forget :=
  fun l ↦ ⟨PseudoInfSeq.ofList (l.map some), forget_ofList_map_some l⟩

/-- `forget` of a spliced sequence `α.patch m g hg` when `stabilizeIndex α ≤ m`. -/
theorem forget_patch (α : PseudoInfSeq) {m r : ℕ} (hm : stabilizeIndex α ≤ m)
    (g : ℕ → Option ℕ) (hg : ∀ k : ℕ, r ≤ k → g k = none) :
    forget (α.patch m g ⟨r, hg⟩) = forget α ++ (List.range r).filterMap g := by
  let β := α.patch m g ⟨r, hg⟩
  have hst : stabilizeIndex β ≤ m + 1 + r := (stabilizeIndex_le_iff β).mpr fun k hk ↦ by
    have hm_lt : m < k := by omega
    rw [PseudoInfSeq.patch_seq_of_gt α m g ⟨r, hg⟩ hm_lt]
    exact hg (k - (m + 1)) (by omega)
  rw [forget_eq_filterMap_range β hst, List.range_add, List.filterMap_append]
  have hleft : (List.range (m + 1)).filterMap β.seq = forget α := by
    rw [forget_eq_filterMap_range α (Nat.le_succ_of_le hm)]
    refine List.filterMap_congr fun k hk ↦ ?_
    rw [List.mem_range] at hk
    exact PseudoInfSeq.patch_seq_of_le α m g ⟨r, hg⟩ (Nat.lt_succ_iff.mp hk)
  have hright : ((List.range r).map (m + 1 + ·)).filterMap β.seq = (List.range r).filterMap g := by
    rw [List.filterMap_map]
    refine List.filterMap_congr fun k _ ↦ ?_
    have hm_lt : m < m + 1 + k := by omega
    dsimp only [Function.comp_apply, β]
    rw [PseudoInfSeq.patch_seq_of_gt α m g ⟨r, hg⟩ hm_lt, Nat.add_sub_cancel_left]
  rw [hleft, hright]

end PseudoInfSeqDef

section BasicNeighborhoods

/-! ### Basic Neighborhoods $U_k(\alpha)$ and Frames $N_\omega^r$, $N_\omega^i$ -/

/-- The reflexive basic neighborhood $U_k^r(\alpha)$ in $N_\omega^r$: sequences $\beta$ with
$\mathrm{forget}(\alpha) \, S \, \mathrm{forget}(\beta)$ in $T_\omega^r$ agreeing with $\alpha$
on indices $\le \max(k, st(\alpha))$. -/
def basicNhdR (α : PseudoInfSeq) (k : ℕ) : Set PseudoInfSeq :=
  {β : PseudoInfSeq | (forget α, forget β) ∈ treeTr.rel () ∧
    ∀ i : ℕ, i ≤ max k (stabilizeIndex α) → β.seq i = α.seq i}

lemma basicNhdR_def (α : PseudoInfSeq) (k : ℕ) :
    basicNhdR α k = {β : PseudoInfSeq | (forget α, forget β) ∈ treeTr.rel () ∧
      ∀ i : ℕ, i ≤ max k (stabilizeIndex α) → β.seq i = α.seq i} := rfl

@[simp]
theorem mem_basicNhdR_iff {α β : PseudoInfSeq} {k : ℕ} :
    β ∈ basicNhdR α k ↔ (forget α, forget β) ∈ treeTr.rel () ∧
      ∀ i : ℕ, i ≤ max k (stabilizeIndex α) → β.seq i = α.seq i := Iff.rfl

/-- `basicNhdR α k` is antitone in `k`. -/
theorem basicNhdR_antitone (α : PseudoInfSeq) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    basicNhdR α k₂ ⊆ basicNhdR α k₁ := fun _ hβ ↦
  ⟨hβ.1, fun i hi ↦ hβ.2 i (hi.trans (max_le_max_right _ hk))⟩

/-- `α` belongs to every reflexive basic neighborhood `basicNhdR α k`. -/
theorem self_mem_basicNhdR (α : PseudoInfSeq) (k : ℕ) : α ∈ basicNhdR α k :=
  ⟨treeTr_refl _, fun _ _ ↦ rfl⟩

/-- `basicNhdR α k` stabilizes for `k ≤ stabilizeIndex α`. -/
theorem basicNhdR_eq_of_le_stabilizeIndex (α : PseudoInfSeq) {k : ℕ}
    (hk : k ≤ stabilizeIndex α) : basicNhdR α k = basicNhdR α (stabilizeIndex α) := by
  ext β
  simp only [mem_basicNhdR_iff, max_eq_right hk, max_self]

/-- The irreflexive basic neighborhood $U_k^i(\alpha)$ in $N_\omega^i$: sequences $\beta$ with
$\mathrm{forget}(\alpha) \, S' \, \mathrm{forget}(\beta)$ in $T_\omega^i$ agreeing with $\alpha$
on indices $\le \max(k, st(\alpha))$. -/
def basicNhdI (α : PseudoInfSeq) (k : ℕ) : Set PseudoInfSeq :=
  {β : PseudoInfSeq | (forget α, forget β) ∈ treeTi.rel () ∧
    ∀ i : ℕ, i ≤ max k (stabilizeIndex α) → β.seq i = α.seq i}

lemma basicNhdI_def (α : PseudoInfSeq) (k : ℕ) :
    basicNhdI α k = {β : PseudoInfSeq | (forget α, forget β) ∈ treeTi.rel () ∧
      ∀ i : ℕ, i ≤ max k (stabilizeIndex α) → β.seq i = α.seq i} := rfl

@[simp]
theorem mem_basicNhdI_iff {α β : PseudoInfSeq} {k : ℕ} :
    β ∈ basicNhdI α k ↔ (forget α, forget β) ∈ treeTi.rel () ∧
      ∀ i : ℕ, i ≤ max k (stabilizeIndex α) → β.seq i = α.seq i := Iff.rfl

/-- `basicNhdI α k` is antitone in `k`. -/
theorem basicNhdI_antitone (α : PseudoInfSeq) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    basicNhdI α k₂ ⊆ basicNhdI α k₁ := fun _ hβ ↦
  ⟨hβ.1, fun i hi ↦ hβ.2 i (hi.trans (max_le_max_right _ hk))⟩

/-- Every irreflexive basic neighborhood is contained in the corresponding reflexive one. -/
theorem basicNhdI_subset_basicNhdR (α : PseudoInfSeq) (k : ℕ) :
    basicNhdI α k ⊆ basicNhdR α k := fun _ hβ ↦
  ⟨treeTi_rel_subset_treeTr_rel hβ.1, hβ.2⟩

/-- Appending `some u` at index `max k (stabilizeIndex α) + 1` gives an element of
`basicNhdI α k` whose value at `max k (stabilizeIndex α) + 1` is `some u` and whose `forget`
image is `forget α ++ [u]`. -/
private lemma exists_basicNhdI_witness (α : PseudoInfSeq) (k u : ℕ) :
    ∃ β : PseudoInfSeq, β ∈ basicNhdI α k ∧
      β.seq (max k (stabilizeIndex α) + 1) = some u ∧
      forget β = forget α ++ [u] := by
  let m := max k (stabilizeIndex α)
  let g : ℕ → Option ℕ := fun j ↦ if j = 0 then some u else none
  have hg : ∀ j : ℕ, 1 ≤ j → g j = none := fun j hj ↦ by simp [g, Nat.ne_of_gt hj]
  refine ⟨α.patch m g ⟨1, hg⟩, ⟨⟨u, ?_⟩, fun i hi ↦ ?_⟩, ?_, ?_⟩
  · rw [forget_patch α (le_max_right k (stabilizeIndex α)) g hg]
    simp [g]
  · exact PseudoInfSeq.patch_seq_of_le α m g ⟨1, hg⟩ hi
  · rw [PseudoInfSeq.patch_seq_of_gt α m g ⟨1, hg⟩ (Nat.lt_succ_self m)]
    simp [g]
  · rw [forget_patch α (le_max_right k (stabilizeIndex α)) g hg]
    simp [g]

/-- Appending a single `some u` at index `max k (stabilizeIndex α) + 1` gives an element of
`basicNhdI α k` (and hence `basicNhdR α k`) whose `forget`-image is `forget α ++ [u]`. -/
theorem exists_mem_basicNhdI_forget_eq_append (α : PseudoInfSeq) (k u : ℕ) :
    ∃ β ∈ basicNhdI α k, forget β = forget α ++ [u] :=
  let ⟨β, hβ, _, hfor⟩ := exists_basicNhdI_witness α k u
  ⟨β, hβ, hfor⟩

/-- Every irreflexive basic neighborhood `basicNhdI α k` is nonempty. -/
theorem basicNhdI_nonempty (α : PseudoInfSeq) (k : ℕ) : (basicNhdI α k).Nonempty :=
  let ⟨β, hβ, _⟩ := exists_mem_basicNhdI_forget_eq_append α k 0
  ⟨β, hβ⟩

/-- Starting at `stabilizeIndex α`, the reflexive basic neighborhoods strictly decrease:
$U_{k+1}^r(\alpha) \subsetneq U_k^r(\alpha)$ for all $k \ge st(\alpha)$. -/
theorem basicNhdR_ssubset_succ (α : PseudoInfSeq) {k : ℕ} (hk : stabilizeIndex α ≤ k) :
    basicNhdR α (k + 1) ⊂ basicNhdR α k := by
  refine ⟨basicNhdR_antitone α (Nat.le_succ k), fun hsub ↦ ?_⟩
  obtain ⟨β, hβI, hseq, _⟩ := exists_basicNhdI_witness α k 0
  have hβ1 := hsub (basicNhdI_subset_basicNhdR α k hβI)
  have hm : max k (stabilizeIndex α) = k := max_eq_left hk
  rw [hm] at hseq
  have h1 := (mem_basicNhdR_iff.mp hβ1).2 (k + 1) (le_max_left _ _)
  have hnone : α.seq (k + 1) = none := stabilizeIndex_spec α (hk.trans (Nat.le_succ k))
  rw [hseq, hnone] at h1
  cases h1

/-- Starting at `stabilizeIndex α`, the irreflexive basic neighborhoods strictly decrease:
$U_{k+1}^i(\alpha) \subsetneq U_k^i(\alpha)$ for all $k \ge st(\alpha)$. -/
theorem basicNhdI_ssubset_succ (α : PseudoInfSeq) {k : ℕ} (hk : stabilizeIndex α ≤ k) :
    basicNhdI α (k + 1) ⊂ basicNhdI α k := by
  refine ⟨basicNhdI_antitone α (Nat.le_succ k), fun hsub ↦ ?_⟩
  obtain ⟨β, hβI, hseq, _⟩ := exists_basicNhdI_witness α k 0
  have hβ1 := hsub hβI
  have hm : max k (stabilizeIndex α) = k := max_eq_left hk
  rw [hm] at hseq
  have h1 := (mem_basicNhdI_iff.mp hβ1).2 (k + 1) (le_max_left _ _)
  have hnone : α.seq (k + 1) = none := stabilizeIndex_spec α (hk.trans (Nat.le_succ k))
  rw [hseq, hnone] at h1
  cases h1

private lemma filterMap_range_eq_nil_iff {f : ℕ → Option ℕ} {n : ℕ} :
    (List.range n).filterMap f = [] ↔ ∀ i < n, f i = none := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filterMap_append, List.append_eq_nil_iff, ih]
    constructor
    · rintro ⟨hl, hr⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact hl i hlt
      · rw [heq]
        cases hfk : f k with
        | none => rfl
        | some v => simp [hfk] at hr
    · intro h
      refine ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), ?_⟩
      simp [h k (Nat.lt_succ_self k)]

private lemma filterMap_range_eq_singleton_iff {f : ℕ → Option ℕ} {n u : ℕ} :
    (List.range n).filterMap f = [u] →
      ∃ j < n, f j = some u ∧ ∀ i < n, i ≠ j → f i = none := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filterMap_append]
    intro h
    cases hfk : f k with
    | none =>
      simp only [List.filterMap_cons, hfk, List.filterMap_nil, List.append_nil] at h
      obtain ⟨j, hj, hju, hrest⟩ := ih h
      refine ⟨j, Nat.lt_succ_of_lt hj, hju, fun i hi hne ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact hrest i hlt hne
      · rw [heq]; exact hfk
    | some v =>
      simp only [List.filterMap_cons, hfk, List.filterMap_nil] at h
      have htail : (List.range k).filterMap f = [] ∧ v = u := by
        cases hpre : (List.range k).filterMap f with
        | nil =>
          simp only [hpre, List.nil_append, List.cons.injEq, and_true] at h
          exact ⟨rfl, h⟩
        | cons x xs =>
          simp only [hpre, List.cons_append, List.cons.injEq] at h
          have hlen := congrArg List.length h.2
          simp at hlen
      refine ⟨k, Nat.lt_succ_self k, htail.2 ▸ hfk, fun i hi hne ↦ ?_⟩
      exact filterMap_range_eq_nil_iff.mp htail.1 i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hne)

/-- Classification of elements `β ∈ basicNhdR α m` when `stabilizeIndex α ≤ m`: either `β = α`,
or `β` adds a single `some d` at a unique index `j > m`. -/
theorem eq_or_exists_unique_of_mem_basicNhdR {α β : PseudoInfSeq} {m : ℕ}
    (hm : stabilizeIndex α ≤ m) (hβ : β ∈ basicNhdR α m) :
    β = α ∨
      ∃ j : ℕ, m < j ∧ ∃ d : ℕ, β.seq j = some d ∧
        (∀ k : ℕ, m < k → k ≠ j → β.seq k = none) ∧ forget β = forget α ++ [d] := by
  have hm' : max m (stabilizeIndex α) = m := max_eq_left hm
  have hagree : ∀ i : ℕ, i ≤ m → β.seq i = α.seq i := fun i hi ↦
    (mem_basicNhdR_iff.mp hβ).2 i (hm'.symm ▸ hi)
  set N := max (m + 1) (stabilizeIndex β)
  have hpre : (List.range (m + 1)).filterMap β.seq = forget α := by
    rw [forget_eq_filterMap_range α (Nat.le_succ_of_le hm)]
    exact List.filterMap_congr fun i hi ↦ hagree i (Nat.lt_succ_iff.mp (List.mem_range.mp hi))
  have hN : max (m + 1) (stabilizeIndex β) = (m + 1) + (N - (m + 1)) :=
    (Nat.add_sub_cancel' (le_max_left _ _)).symm
  have hsplit : forget β =
      forget α ++ (List.range (N - (m + 1))).filterMap (fun r ↦ β.seq (m + 1 + r)) := by
    conv_lhs => rw [forget_eq_filterMap_range β (le_max_right (m + 1) (stabilizeIndex β)),
      hN, List.range_add, List.filterMap_append, hpre, List.filterMap_map]
    rfl
  rcases (mem_treeTr_rel_iff.mp (mem_basicNhdR_iff.mp hβ).1) with hEq | ⟨d, hApp⟩
  · left
    rw [hEq] at hsplit
    have hnil : (List.range (N - (m + 1))).filterMap (fun r ↦ β.seq (m + 1 + r)) = [] := by
      have := (congrArg (List.drop (forget α).length) hsplit).symm
      simpa using this
    have hzero := filterMap_range_eq_nil_iff.mp hnil
    refine PseudoInfSeq.ext (funext fun k ↦ ?_)
    by_cases hk : k ≤ m
    · exact hagree k hk
    · have hnoneα : α.seq k = none := stabilizeIndex_spec α (by omega)
      rw [hnoneα]
      by_cases hkN : k < N
      · have := hzero (k - (m + 1)) (by omega)
        rwa [show m + 1 + (k - (m + 1)) = k from by omega] at this
      · exact stabilizeIndex_spec β (le_trans (le_max_right _ _) (Nat.le_of_not_lt hkN))
  · right
    rw [hApp] at hsplit
    have hsing : (List.range (N - (m + 1))).filterMap (fun r ↦ β.seq (m + 1 + r)) = [d] := by
      have := (congrArg (List.drop (forget α).length) hsplit).symm
      simpa using this
    obtain ⟨r, hr, hrd, hrest⟩ := filterMap_range_eq_singleton_iff hsing
    refine ⟨m + 1 + r, by omega, d, hrd, fun k hk hne ↦ ?_, hApp⟩
    by_cases hkN : k < N
    · have h1 := hrest (k - (m + 1)) (by omega) (by omega)
      rwa [show m + 1 + (k - (m + 1)) = k from by omega] at h1
    · exact stabilizeIndex_spec β (le_trans (le_max_right _ _) (Nat.le_of_not_lt hkN))

/-- Classification of elements `β ∈ basicNhdI α m` when `stabilizeIndex α ≤ m`: `β` adds a
single `some d` at a unique index `j > m`. -/
theorem exists_unique_of_mem_basicNhdI {α β : PseudoInfSeq} {m : ℕ}
    (hm : stabilizeIndex α ≤ m) (hβ : β ∈ basicNhdI α m) :
    ∃ j : ℕ, m < j ∧ ∃ d : ℕ, β.seq j = some d ∧
      (∀ k : ℕ, m < k → k ≠ j → β.seq k = none) ∧ forget β = forget α ++ [d] := by
  rcases eq_or_exists_unique_of_mem_basicNhdR hm (basicNhdI_subset_basicNhdR α m hβ) with
    rfl | h
  · obtain ⟨d, hd⟩ := (mem_treeTi_rel_iff.mp (mem_basicNhdI_iff.mp hβ).1)
    have hlen := congrArg List.length hd
    simp at hlen
  · exact h

/-- The neighborhood filter at `α` in $N_\omega^r$. -/
def nhdFilterR (α : PseudoInfSeq) : Filter PseudoInfSeq where
  sets := {U : Set PseudoInfSeq | ∃ k : ℕ, basicNhdR α k ⊆ U}
  univ_sets := ⟨0, Set.subset_univ _⟩
  sets_of_superset := fun ⟨k, hk⟩ hsub ↦ ⟨k, hk.trans hsub⟩
  inter_sets := fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦ ⟨max k₁ k₂,
    Set.subset_inter ((basicNhdR_antitone α (le_max_left k₁ k₂)).trans h₁)
      ((basicNhdR_antitone α (le_max_right k₁ k₂)).trans h₂)⟩

@[simp, grind =]
theorem mem_nhdFilterR_iff {α : PseudoInfSeq} {U : Set PseudoInfSeq} :
    U ∈ nhdFilterR α ↔ ∃ k : ℕ, basicNhdR α k ⊆ U := Iff.rfl

/-- The neighborhood filter at `α` in $N_\omega^i$. -/
def nhdFilterI (α : PseudoInfSeq) : Filter PseudoInfSeq where
  sets := {U : Set PseudoInfSeq | ∃ k : ℕ, basicNhdI α k ⊆ U}
  univ_sets := ⟨0, Set.subset_univ _⟩
  sets_of_superset := fun ⟨k, hk⟩ hsub ↦ ⟨k, hk.trans hsub⟩
  inter_sets := fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦ ⟨max k₁ k₂,
    Set.subset_inter ((basicNhdI_antitone α (le_max_left k₁ k₂)).trans h₁)
      ((basicNhdI_antitone α (le_max_right k₁ k₂)).trans h₂)⟩

@[simp, grind =]
theorem mem_nhdFilterI_iff {α : PseudoInfSeq} {U : Set PseudoInfSeq} :
    U ∈ nhdFilterI α ↔ ∃ k : ℕ, basicNhdI α k ⊆ U := Iff.rfl

/-- The pseudo-infinite sequence neighborhood frame $N_\omega^r = (X, \tau)$ built over
$T_\omega^r$. -/
def frameNr : NeighborhoodFrame.{0, 0} Unit where
  World := PseudoInfSeq
  nonempty := inferInstance
  nhds := fun _ ↦ nhdFilterR

lemma frameNr_world : frameNr.World = PseudoInfSeq := rfl
lemma frameNr_nhds_apply (α : PseudoInfSeq) : frameNr.nhds () α = nhdFilterR α := rfl

/-- The pseudo-infinite sequence neighborhood frame $N_\omega^i = (X, \tau')$ built over
$T_\omega^i$. -/
def frameNi : NeighborhoodFrame.{0, 0} Unit where
  World := PseudoInfSeq
  nonempty := inferInstance
  nhds := fun _ ↦ nhdFilterI

lemma frameNi_world : frameNi.World = PseudoInfSeq := rfl
lemma frameNi_nhds_apply (α : PseudoInfSeq) : frameNi.nhds () α = nhdFilterI α := rfl

end BasicNeighborhoods

section PropertiesAndLogics

/-! ### Non-Kripke-ness, Bounded Morphisms, and Logics of $N_\omega^r$ and $N_\omega^i$ -/

/-- `frameNr` does not arise from any Kripke relation via `kripkeToNhd`. -/
theorem frameNr_not_kripke :
    Nontrivial frameNr.World ∧
      ∀ R : Unit → SetRel frameNr.World frameNr.World, frameNr.nhds ≠ kripkeToNhd R := by
  refine ⟨(inferInstance : Nontrivial PseudoInfSeq), fun R heq ↦ ?_⟩
  let α : PseudoInfSeq := Classical.arbitrary PseudoInfSeq
  have hfn : nhdFilterR α = kripkeToNhd R () α := congrFun (congrFun heq ()) α
  let S : Set PseudoInfSeq := {v : PseudoInfSeq | (α, v) ∈ R ()}
  have hS : S ∈ nhdFilterR α := by rw [hfn]; exact mem_kripkeToNhd_iff.mpr fun _ hv ↦ hv
  obtain ⟨k, hk⟩ := mem_nhdFilterR_iff.mp hS
  let m := max k (stabilizeIndex α)
  obtain ⟨β, hβI, hseq, _⟩ := exists_basicNhdI_witness α m 0
  have hβS : β ∈ S :=
    hk (basicNhdR_antitone α (le_max_left k _) (basicNhdI_subset_basicNhdR α m hβI))
  have hdiff : S \ {β} ∈ nhdFilterR α := by
    refine mem_nhdFilterR_iff.mpr ⟨m + 1, fun γ hγ ↦ ⟨hk ?_, fun heqβ ↦ ?_⟩⟩
    · exact basicNhdR_antitone α ((le_max_left k (stabilizeIndex α)).trans (Nat.le_succ m)) hγ
    · subst heqβ
      have h1 := (mem_basicNhdR_iff.mp hγ).2 (m + 1) (le_max_left _ _)
      have hnone : α.seq (m + 1) = none :=
        stabilizeIndex_spec α ((le_max_right k (stabilizeIndex α)).trans (Nat.le_succ m))
      have hm : max m (stabilizeIndex α) = m := max_eq_left (le_max_right k (stabilizeIndex α))
      rw [hm] at hseq
      rw [hseq, hnone] at h1
      cases h1
  rw [hfn] at hdiff
  exact (mem_kripkeToNhd_iff.mp hdiff β hβS).2 rfl

/-- `frameNi` does not arise from any Kripke relation via `kripkeToNhd`. -/
theorem frameNi_not_kripke :
    Nontrivial frameNi.World ∧
      ∀ R : Unit → SetRel frameNi.World frameNi.World, frameNi.nhds ≠ kripkeToNhd R := by
  refine ⟨(inferInstance : Nontrivial PseudoInfSeq), fun R heq ↦ ?_⟩
  let α : PseudoInfSeq := Classical.arbitrary PseudoInfSeq
  have hfn : nhdFilterI α = kripkeToNhd R () α := congrFun (congrFun heq ()) α
  let S : Set PseudoInfSeq := {v : PseudoInfSeq | (α, v) ∈ R ()}
  have hS : S ∈ nhdFilterI α := by rw [hfn]; exact mem_kripkeToNhd_iff.mpr fun _ hv ↦ hv
  obtain ⟨k, hk⟩ := mem_nhdFilterI_iff.mp hS
  let m := max k (stabilizeIndex α)
  obtain ⟨β, hβI, hseq, _⟩ := exists_basicNhdI_witness α m 0
  have hβS : β ∈ S := hk (basicNhdI_antitone α (le_max_left k _) hβI)
  have hdiff : S \ {β} ∈ nhdFilterI α := by
    refine mem_nhdFilterI_iff.mpr ⟨m + 1, fun γ hγ ↦ ⟨hk ?_, fun heqβ ↦ ?_⟩⟩
    · exact basicNhdI_antitone α ((le_max_left k (stabilizeIndex α)).trans (Nat.le_succ m)) hγ
    · subst heqβ
      have h1 := (mem_basicNhdI_iff.mp hγ).2 (m + 1) (le_max_left _ _)
      have hnone : α.seq (m + 1) = none :=
        stabilizeIndex_spec α ((le_max_right k (stabilizeIndex α)).trans (Nat.le_succ m))
      have hm : max m (stabilizeIndex α) = m := max_eq_left (le_max_right k (stabilizeIndex α))
      rw [hm] at hseq
      rw [hseq, hnone] at h1
      cases h1
  rw [hfn] at hdiff
  exact (mem_kripkeToNhd_iff.mp hdiff β hβS).2 rfl

/-- `frameNr` validates $\mathbf{T}$. -/
theorem logicUniT_subset_frameNr_logic {P : Type v} :
    (logicUniT : Set (Formula Unit P)) ⊆ frameNr.logic := by
  rw [NeighborhoodFrame.logic_def, logicUniT_def]
  refine normalLogicClosure_minimal ?_ (isNormalLogic_nhdFrameLogic frameNr.nhds)
  rintro _ ⟨ψ, rfl⟩
  refine Formula.nhdValidOnFrame_axiomT_of_mem_self (fun α U hU ↦ ?_) ψ
  obtain ⟨k, hk⟩ := mem_nhdFilterR_iff.mp hU
  exact hk (self_mem_basicNhdR α k)

/-- `frameNi` validates $\mathbf{D}$. -/
theorem logicUniD_subset_frameNi_logic {P : Type v} :
    (logicUniD : Set (Formula Unit P)) ⊆ frameNi.logic := by
  rw [NeighborhoodFrame.logic_def, logicUniD_subset_nhdFrameLogic_iff]
  intro α hmem
  obtain ⟨k, hk⟩ := mem_nhdFilterI_iff.mp hmem
  obtain ⟨β, hβ⟩ := basicNhdI_nonempty α k
  exact hk hβ

/-- `forget` is a neighborhood bounded morphism from `frameNr` to `treeTr.toNeighborhood`. -/
theorem isNhdBoundedMorphism_forget_nr :
    IsNhdBoundedMorphism frameNr.nhds treeTr.toNeighborhood.nhds forget := by
  let Rtr : Unit → SetRel (List ℕ) (List ℕ) :=
    fun _ ↦ {p : List ℕ × List ℕ | p.2 = p.1 ∨ ∃ u : ℕ, p.2 = p.1 ++ [u]}
  change IsNhdBoundedMorphism frameNr.nhds (kripkeToNhd Rtr) forget
  refine ⟨fun ⟨⟩ α U hU ↦ ?_, fun ⟨⟩ α V hV ↦ ?_⟩
  · obtain ⟨k, hk⟩ := mem_nhdFilterR_iff.mp hU
    rw [mem_kripkeToNhd_iff]
    intro t ht
    rcases ht with heq | ⟨u, heq⟩
    · exact ⟨α, hk (self_mem_basicNhdR α k), heq.symm⟩
    · obtain ⟨β, hβI, hfor⟩ := exists_mem_basicNhdI_forget_eq_append α k u
      exact ⟨β, hk (basicNhdI_subset_basicNhdR α k hβI), hfor.trans heq.symm⟩
  · rw [mem_kripkeToNhd_iff] at hV
    refine ⟨basicNhdR α 0, mem_nhdFilterR_iff.mpr ⟨0, Set.Subset.rfl⟩, ?_⟩
    rintro t ⟨β, hβ, rfl⟩
    exact hV (forget β) (mem_basicNhdR_iff.mp hβ).1

/-- `forget` is a neighborhood bounded morphism from `frameNi` to `treeTi.toNeighborhood`. -/
theorem isNhdBoundedMorphism_forget_ni :
    IsNhdBoundedMorphism frameNi.nhds treeTi.toNeighborhood.nhds forget := by
  let Rti : Unit → SetRel (List ℕ) (List ℕ) :=
    fun _ ↦ {p : List ℕ × List ℕ | ∃ u : ℕ, p.2 = p.1 ++ [u]}
  change IsNhdBoundedMorphism frameNi.nhds (kripkeToNhd Rti) forget
  refine ⟨fun ⟨⟩ α U hU ↦ ?_, fun ⟨⟩ α V hV ↦ ?_⟩
  · obtain ⟨k, hk⟩ := mem_nhdFilterI_iff.mp hU
    rw [mem_kripkeToNhd_iff]
    intro t ht
    rcases ht with ⟨u, heq⟩
    obtain ⟨β, hβI, hfor⟩ := exists_mem_basicNhdI_forget_eq_append α k u
    exact ⟨β, hk hβI, hfor.trans heq.symm⟩
  · rw [mem_kripkeToNhd_iff] at hV
    refine ⟨basicNhdI α 0, mem_nhdFilterI_iff.mpr ⟨0, Set.Subset.rfl⟩, ?_⟩
    rintro t ⟨β, hβ, rfl⟩
    exact hV (forget β) (mem_basicNhdI_iff.mp hβ).1

/-- $\mathrm{Log}(N_\omega^r) = \mathbf{T}$. -/
theorem frameNr_logic_eq_logicUniT {P : Type v} :
    (frameNr.logic : Set (Formula Unit P)) = logicUniT := by
  refine Set.Subset.antisymm ?_ logicUniT_subset_frameNr_logic
  rw [logicUniT_eq_treeTr_logic, ← KripkeFrame.logic_toNeighborhood]
  exact isNhdBoundedMorphism_forget_nr.logic_subset_of_surjective forget_surjective

/-- $\mathrm{Log}(N_\omega^i) = \mathbf{D}$. -/
theorem frameNi_logic_eq_logicUniD {P : Type v} :
    (frameNi.logic : Set (Formula Unit P)) = logicUniD := by
  refine Set.Subset.antisymm ?_ logicUniD_subset_frameNi_logic
  rw [logicUniD_eq_treeTi_logic, ← KripkeFrame.logic_toNeighborhood]
  exact isNhdBoundedMorphism_forget_ni.logic_subset_of_surjective forget_surjective

end PropertiesAndLogics

end MultiModal
