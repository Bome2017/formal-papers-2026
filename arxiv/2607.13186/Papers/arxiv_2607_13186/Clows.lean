module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Pak, Daniel Soskin, "Quantum
   determinants in polynomial time", arXiv:2607.13186 (v1), https://arxiv.org/abs/2607.13186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Standardization
public import Mathlib.Data.List.Rotate
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Closed Ordered Walks, Clow Sequences, and Canonical Cycle Decompositions

This module formalizes closed ordered walks (clows), clow sequences, canonical cycle
decompositions of permutations, finiteness of clow sequences of fixed total length, the
word-inversion difference identity between column and row words, and order-embedding
functoriality for support compression under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_13186.Clow`: closed ordered walk on `Fin n` whose initial vertex is
  strictly smaller than every vertex in its tail, together with cyclic rotation constructors
  `Clow.ofNodupList`, `Clow.rotate_idxOf_verts_ofNodupList`, and `Clow.ofNodupList_rotate`.
* `Papers.arxiv_2607_13186.ClowSeq`, `Papers.arxiv_2607_13186.ClowSeqOfLen`,
  `Papers.arxiv_2607_13186.ClowSeqN`: sequences of clows with strictly increasing heads, and
  finite subtypes of prescribed total length.
* `Papers.arxiv_2607_13186.Clow.wordInvCount_muWord`,
  `Papers.arxiv_2607_13186.ClowSeq.wordInvCount_muWord`,
  `Papers.arxiv_2607_13186.ClowSeq.wordInvCount_muWord_sub_lambdaWord`: word-inversion
  difference identity between $\mu^{\mathbf{C}}$ and $\lambda^{\mathbf{C}}$.
* `Papers.arxiv_2607_13186.CycleDecomp`, `Papers.arxiv_2607_13186.DefectedClowSeq`,
  `Papers.arxiv_2607_13186.NonNodupClowSeq`: duplicate-free cycle decompositions and defected
  clow sequences.
* `Papers.arxiv_2607_13186.permEquivCycleDecomp`: canonical bijection between
  `Equiv.Perm (Fin n)` and `CycleDecomp n` preserving arcs, cycle count, and sign.
* `Papers.arxiv_2607_13186.Clow.mapOrderEmb`, `Papers.arxiv_2607_13186.ClowSeq.mapOrderEmb`:
  order-embedding functoriality for support compression.

## Source correspondence

Formalizes material from `arXiv:2607.13186v1`:
* Subsection `ss:def-cycle` (`main.tex:1504-1568`): `CycleDecomp`, `permEquivCycleDecomp`, and
  Lemma `l:q-inv` (`main.tex:1544-1546`, `ClowSeq.wordInvCount_muWord_sub_lambdaWord`).
* Subsection `ss:clow` (`main.tex:1613-1646`): `Clow`, `ClowSeq`, `ClowSeqN`, `DefectedClowSeq`.
* Subsection `ss:cancellation` (`main.tex:2680-2687`): Remark `r:support-interval`
  (`Clow.mapOrderEmb`, `ClowSeq.mapOrderEmb`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13186

/-! ### Closed ordered walks and cyclic rotations -/

/-- A closed ordered walk (clow) on `Fin n`: a non-empty vertex list whose first vertex (the head)
is strictly smaller than every vertex in its tail. -/
@[ext]
structure Clow (n : ℕ) where
  /-- The ordered list of vertices visited by the clow. -/
  verts : List (Fin n)
  /-- A clow has at least one vertex. -/
  verts_ne_nil : verts ≠ []
  /-- The head vertex is strictly smaller than every subsequent vertex in the walk. -/
  head_lt_tail : ∀ x ∈ verts.tail, verts.head verts_ne_nil < x
  deriving DecidableEq

/-- The head (initial and unique minimum vertex) of a clow. -/
@[expose]
def Clow.head {n : ℕ} (C : Clow n) : Fin n :=
  C.verts.head C.verts_ne_nil

theorem Clow.head_def {n : ℕ} (C : Clow n) : C.head = C.verts.head C.verts_ne_nil := rfl

/-- The length (number of vertices/arcs) of a clow. -/
@[expose]
def Clow.len {n : ℕ} (C : Clow n) : ℕ :=
  C.verts.length

theorem Clow.len_def {n : ℕ} (C : Clow n) : C.len = C.verts.length := rfl

/-- Every clow has positive length. -/
@[simp]
theorem Clow.len_pos {n : ℕ} (C : Clow n) : 0 < C.len :=
  List.length_pos_of_ne_nil C.verts_ne_nil

/-- Decomposition of a clow's vertex list into its head and tail. -/
theorem Clow.verts_eq_head_cons_tail {n : ℕ} (C : Clow n) :
    C.verts = C.head :: C.verts.tail :=
  (List.cons_head_tail C.verts_ne_nil).symm

@[simp]
theorem Clow.head_mem_verts {n : ℕ} (C : Clow n) : C.head ∈ C.verts := by
  rw [C.verts_eq_head_cons_tail]; exact List.mem_cons_self

@[simp]
theorem Clow.verts_getElem_zero {n : ℕ} (C : Clow n) :
    C.verts[0]'C.len_pos = C.head :=
  (List.head_eq_getElem C.verts_ne_nil).symm

/-- The head of a clow does not appear in its tail. -/
theorem Clow.head_notMem_tail {n : ℕ} (C : Clow n) : C.head ∉ C.verts.tail :=
  fun hmem ↦ lt_irrefl C.head (C.head_lt_tail C.head hmem)

/-- The head of a clow is less than or equal to every vertex in the clow. -/
theorem Clow.head_le_of_mem {n : ℕ} (C : Clow n) : ∀ x ∈ C.verts, C.head ≤ x := by
  intro x hx
  rw [C.verts_eq_head_cons_tail, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact le_rfl
  · exact (C.head_lt_tail x hx).le

/-- Any vertex of `C` distinct from `C.head` is strictly greater than `C.head`. -/
theorem Clow.head_lt_of_mem_of_ne {n : ℕ} (C : Clow n) {x : Fin n}
    (hx : x ∈ C.verts) (hne : x ≠ C.head) : C.head < x :=
  lt_of_le_of_ne (C.head_le_of_mem x hx) hne.symm

/-- The column word $\lambda^C$ of a clow, equal to its vertex list. -/
@[expose]
def Clow.lambdaWord {n : ℕ} (C : Clow n) : List (Fin n) :=
  C.verts

theorem Clow.lambdaWord_def {n : ℕ} (C : Clow n) : C.lambdaWord = C.verts := rfl

/-- The row word $\mu^C$ of a clow, obtained by rotating the head to the end. -/
@[expose]
def Clow.muWord {n : ℕ} (C : Clow n) : List (Fin n) :=
  C.verts.tail ++ [C.head]

theorem Clow.muWord_def {n : ℕ} (C : Clow n) : C.muWord = C.verts.tail ++ [C.head] := rfl

/-- `C.muWord` agrees with rotating `C.verts` left by one step. -/
theorem Clow.muWord_eq_rotate_one {n : ℕ} (C : Clow n) : C.muWord = C.verts.rotate 1 := by
  conv_rhs => rw [C.verts_eq_head_cons_tail, List.rotate_cons_succ, List.rotate_zero]
  rfl

/-- The list of directed arcs $(c_1, c_2), \ldots, (c_\ell, c_1)$ of a clow. -/
@[expose]
def Clow.arcs {n : ℕ} (C : Clow n) : List (Fin n × Fin n) :=
  List.zip C.lambdaWord C.muWord

theorem Clow.arcs_def {n : ℕ} (C : Clow n) : C.arcs = List.zip C.lambdaWord C.muWord := rfl

@[simp]
theorem Clow.length_lambdaWord {n : ℕ} (C : Clow n) : C.lambdaWord.length = C.len := rfl

@[simp]
theorem Clow.length_muWord {n : ℕ} (C : Clow n) : C.muWord.length = C.len := by
  rw [C.muWord_eq_rotate_one, List.length_rotate, Clow.len]

@[simp]
theorem Clow.length_arcs {n : ℕ} (C : Clow n) : C.arcs.length = C.len := by
  simp [Clow.arcs, Clow.length_muWord]

/-- `C.muWord` is a permutation of `C.lambdaWord`. -/
theorem Clow.muWord_perm_lambdaWord {n : ℕ} (C : Clow n) : C.muWord.Perm C.lambdaWord := by
  rw [C.muWord_eq_rotate_one, Clow.lambdaWord]
  exact List.rotate_perm C.verts 1

/-- Second coordinates of `C.arcs` form `C.muWord`. -/
theorem Clow.map_snd_arcs {n : ℕ} (C : Clow n) : C.arcs.map Prod.snd = C.muWord := by
  rw [Clow.arcs, List.map_snd_zip (by rw [C.length_lambdaWord, C.length_muWord])]

/-- A clow is a simple cycle when its vertices are pairwise distinct. -/
@[expose]
def Clow.IsCycle {n : ℕ} (C : Clow n) : Prop :=
  C.verts.Nodup

@[simp]
theorem Clow.isCycle_iff {n : ℕ} (C : Clow n) : C.IsCycle ↔ C.verts.Nodup := Iff.rfl

/-- Decidability of `Clow.IsCycle`. -/
instance Clow.instDecidablePredIsCycle {n : ℕ} : DecidablePred (@Clow.IsCycle n) :=
  fun C ↦ inferInstanceAs (Decidable C.verts.Nodup)

private theorem head?_rotate_idxOf {α : Type*} [DecidableEq α] {l : List α} {e : α}
    (he : e ∈ l) : (l.rotate (l.idxOf e)).head? = some e := by
  have hlt : l.idxOf e < l.length := List.idxOf_lt_length_of_mem he
  rw [List.head?_rotate hlt, List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]

private theorem eq_of_isRotated_of_head?_eq {α : Type*} {l₁ l₂ : List α}
    (hnodup : l₁.Nodup) (hrot : l₁.IsRotated l₂) (hhd : l₁.head? = l₂.head?) :
    l₁ = l₂ := by
  rcases eq_or_ne l₁ [] with rfl | hne
  · exact List.isRotated_nil_iff'.mp hrot
  · obtain ⟨k, rfl⟩ := hrot
    have hpos : 0 < l₁.length := List.length_pos_of_ne_nil hne
    have hlt : k % l₁.length < l₁.length := Nat.mod_lt k hpos
    rw [← List.rotate_mod] at hhd ⊢
    rw [List.head?_rotate hlt, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos,
      List.getElem?_eq_getElem hlt, Option.some_inj, hnodup.getElem_inj_iff] at hhd
    rw [← hhd, List.rotate_zero]

/-- Canonical cycle clow obtained from a non-empty duplicate-free list `l : List (Fin n)` by
cyclically rotating `l` so that its minimum element is at the front. -/
def Clow.ofNodupList {n : ℕ} (l : List (Fin n)) (hl : l ≠ []) (hnodup : l.Nodup) : Clow n :=
  have hfin_ne : l.toFinset.Nonempty := ⟨l.head hl, List.mem_toFinset.mpr (List.head_mem hl)⟩
  let m : Fin n := l.toFinset.min' hfin_ne
  let r : ℕ := l.idxOf m
  have hm_mem : m ∈ l := List.mem_toFinset.mp (Finset.min'_mem _ _)
  have hrot_ne : l.rotate r ≠ [] := List.rotate_eq_nil_iff.not.mpr hl
  have hhead : (l.rotate r).head hrot_ne = m :=
    Option.some_inj.mp ((List.head?_eq_some_head hrot_ne).symm.trans (head?_rotate_idxOf hm_mem))
  { verts := l.rotate r
    verts_ne_nil := hrot_ne
    head_lt_tail := fun x hx ↦ by
      rw [hhead]
      have hnodup' : (l.rotate r).Nodup := List.nodup_rotate.mpr hnodup
      rw [← List.cons_head_tail hrot_ne, hhead, List.nodup_cons] at hnodup'
      have hx_ne : x ≠ m := fun h ↦ hnodup'.1 (h ▸ hx)
      have hx_mem : x ∈ l := List.mem_rotate.mp (List.mem_of_mem_tail hx)
      exact lt_of_le_of_ne (Finset.min'_le _ x (List.mem_toFinset.mpr hx_mem)) hx_ne.symm }

@[simp]
theorem Clow.nodup_verts_ofNodupList {n : ℕ} (l : List (Fin n)) (hl : l ≠ []) (hnodup : l.Nodup) :
    (Clow.ofNodupList l hl hnodup).verts.Nodup := by
  simp [Clow.ofNodupList, hnodup]

/-- `Clow.ofNodupList` produces a simple cycle. -/
theorem Clow.isCycle_ofNodupList {n : ℕ} (l : List (Fin n)) (hl : l ≠ []) (hnodup : l.Nodup) :
    (Clow.ofNodupList l hl hnodup).IsCycle :=
  Clow.nodup_verts_ofNodupList l hl hnodup

/-- Explicit rotation index witness for `Clow.ofNodupList`. -/
theorem Clow.exists_rotate_eq_verts_ofNodupList {n : ℕ} (l : List (Fin n)) (hl : l ≠ [])
    (hnodup : l.Nodup) : ∃ r : ℕ, l.rotate r = (Clow.ofNodupList l hl hnodup).verts :=
  ⟨_, rfl⟩

/-- The vertex list of `Clow.ofNodupList l hl hnodup` is a cyclic rotation of `l`. -/
theorem Clow.isRotated_verts_ofNodupList {n : ℕ} (l : List (Fin n)) (hl : l ≠ [])
    (hnodup : l.Nodup) : l.IsRotated (Clow.ofNodupList l hl hnodup).verts :=
  ⟨_, rfl⟩

@[simp]
theorem Clow.mem_verts_ofNodupList {n : ℕ} {l : List (Fin n)} (hl : l ≠ []) (hnodup : l.Nodup)
    {x : Fin n} : x ∈ (Clow.ofNodupList l hl hnodup).verts ↔ x ∈ l := by
  simp [Clow.ofNodupList]

@[simp]
theorem Clow.len_ofNodupList {n : ℕ} (l : List (Fin n)) (hl : l ≠ []) (hnodup : l.Nodup) :
    (Clow.ofNodupList l hl hnodup).len = l.length := by
  simp [Clow.ofNodupList, Clow.len]

/-- Rotating `(Clow.ofNodupList l hl hnodup).verts` back to any chosen element `e ∈ l` recovers
the exact cyclic order `l.rotate (l.idxOf e)` starting at `e`. -/
theorem Clow.rotate_idxOf_verts_ofNodupList {n : ℕ} (l : List (Fin n)) (hl : l ≠ [])
    (hnodup : l.Nodup) {e : Fin n} (he : e ∈ l) :
    let v := (Clow.ofNodupList l hl hnodup).verts
    v.rotate (v.idxOf e) = l.rotate (l.idxOf e) := by
  intro v
  have he_v : e ∈ v := (Clow.mem_verts_ofNodupList hl hnodup).mpr he
  have hrot : (v.rotate (v.idxOf e)).IsRotated (l.rotate (l.idxOf e)) :=
    (List.IsRotated.forall v _).trans
      ((Clow.isRotated_verts_ofNodupList l hl hnodup).symm.trans
        (List.IsRotated.forall l _).symm)
  exact eq_of_isRotated_of_head?_eq
    (List.nodup_rotate.mpr (Clow.isCycle_ofNodupList l hl hnodup)) hrot
    ((head?_rotate_idxOf he_v).trans (head?_rotate_idxOf he).symm)

/-- When `l` starts with `e`, rotating `(Clow.ofNodupList l hl hnodup).verts` to `e` recovers
`l`. -/
theorem Clow.rotate_idxOf_head_ofNodupList {n : ℕ} (e : Fin n) (tl : List (Fin n))
    (hnodup : (e :: tl).Nodup) :
    let v := (Clow.ofNodupList (e :: tl) (List.cons_ne_nil e tl) hnodup).verts
    v.rotate (v.idxOf e) = e :: tl := by
  simpa using Clow.rotate_idxOf_verts_ofNodupList (e :: tl) (List.cons_ne_nil e tl) hnodup
    List.mem_cons_self

/-- Rotating a cycle clow `C` by any step `r` and applying `Clow.ofNodupList` recovers `C`. -/
theorem Clow.ofNodupList_rotate {n : ℕ} (C : Clow n) (hC : C.IsCycle) (r : ℕ) :
    Clow.ofNodupList (C.verts.rotate r) (List.rotate_eq_nil_iff.not.mpr C.verts_ne_nil)
      (List.nodup_rotate.mpr hC) = C := by
  ext1
  let D := Clow.ofNodupList (C.verts.rotate r) (List.rotate_eq_nil_iff.not.mpr C.verts_ne_nil)
    (List.nodup_rotate.mpr hC)
  have hrot : D.verts.IsRotated C.verts :=
    (Clow.isRotated_verts_ofNodupList _ _ _).symm.trans (List.IsRotated.forall C.verts r)
  have hhd_eq : D.head = C.head := le_antisymm
    (D.head_le_of_mem C.head (hrot.mem_iff.mpr C.head_mem_verts))
    (C.head_le_of_mem D.head (hrot.mem_iff.mp D.head_mem_verts))
  refine eq_of_isRotated_of_head?_eq (Clow.isCycle_ofNodupList _ _ _) hrot ?_
  rw [List.head?_eq_some_head D.verts_ne_nil, List.head?_eq_some_head C.verts_ne_nil,
    ← Clow.head_def, ← Clow.head_def, hhd_eq]

/-! ### Clow sequences, finiteness, and word inversions -/

/-- A clow sequence on `Fin n`: a list of clows whose heads are strictly increasing. -/
@[ext]
structure ClowSeq (n : ℕ) where
  /-- The ordered list of constituent clows. -/
  clows : List (Clow n)
  /-- Heads of the constituent clows form a strictly increasing sequence. -/
  heads_strictMono : (clows.map Clow.head).Pairwise (· < ·)
  deriving DecidableEq

/-- Number of clows $k(\mathbf{C})$ in a clow sequence. -/
@[expose]
def ClowSeq.numClows {n : ℕ} (C : ClowSeq n) : ℕ :=
  C.clows.length

theorem ClowSeq.numClows_def {n : ℕ} (C : ClowSeq n) : C.numClows = C.clows.length := rfl

/-- Total length $\mathrm{length}(\mathbf{C})$ of a clow sequence. -/
@[expose]
def ClowSeq.totalLen {n : ℕ} (C : ClowSeq n) : ℕ :=
  (C.clows.map Clow.len).sum

theorem ClowSeq.totalLen_def {n : ℕ} (C : ClowSeq n) :
    C.totalLen = (C.clows.map Clow.len).sum := rfl

private theorem length_le_sum_map_len {n : ℕ} :
    ∀ l : List (Clow n), l.length ≤ (l.map Clow.len).sum
  | [] => le_rfl
  | c :: cs => by
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := c.len_pos; have := length_le_sum_map_len cs; omega

/-- Every clow contributes at least one vertex, so `numClows ≤ totalLen`. -/
theorem ClowSeq.numClows_le_totalLen {n : ℕ} (C : ClowSeq n) :
    C.numClows ≤ C.totalLen :=
  length_le_sum_map_len C.clows

/-- Concatenated row word $\lambda^{\mathbf{C}}$ of a clow sequence. -/
@[expose]
def ClowSeq.lambdaWord {n : ℕ} (C : ClowSeq n) : List (Fin n) :=
  (C.clows.map Clow.lambdaWord).flatten

theorem ClowSeq.lambdaWord_def {n : ℕ} (C : ClowSeq n) :
    C.lambdaWord = (C.clows.map Clow.lambdaWord).flatten := rfl

/-- Concatenated column word $\mu^{\mathbf{C}}$ of a clow sequence. -/
@[expose]
def ClowSeq.muWord {n : ℕ} (C : ClowSeq n) : List (Fin n) :=
  (C.clows.map Clow.muWord).flatten

theorem ClowSeq.muWord_def {n : ℕ} (C : ClowSeq n) :
    C.muWord = (C.clows.map Clow.muWord).flatten := rfl

/-- Concatenated list of directed arcs of a clow sequence. -/
@[expose]
def ClowSeq.arcs {n : ℕ} (C : ClowSeq n) : List (Fin n × Fin n) :=
  (C.clows.map Clow.arcs).flatten

theorem ClowSeq.arcs_def {n : ℕ} (C : ClowSeq n) :
    C.arcs = (C.clows.map Clow.arcs).flatten := rfl

@[simp]
theorem ClowSeq.length_lambdaWord {n : ℕ} (C : ClowSeq n) :
    C.lambdaWord.length = C.totalLen := by
  simp [ClowSeq.lambdaWord, ClowSeq.totalLen, List.length_flatten, Function.comp_def]

@[simp]
theorem ClowSeq.length_muWord {n : ℕ} (C : ClowSeq n) :
    C.muWord.length = C.totalLen := by
  simp [ClowSeq.muWord, ClowSeq.totalLen, List.length_flatten, Function.comp_def]

@[simp]
theorem ClowSeq.length_arcs {n : ℕ} (C : ClowSeq n) :
    C.arcs.length = C.totalLen := by
  simp [ClowSeq.arcs, ClowSeq.totalLen, List.length_flatten, Function.comp_def]

/-- `C.arcs` is `List.zip C.lambdaWord C.muWord`. -/
theorem ClowSeq.arcs_eq_zip {n : ℕ} (C : ClowSeq n) :
    C.arcs = List.zip C.lambdaWord C.muWord := by
  rw [ClowSeq.arcs, ClowSeq.lambdaWord, ClowSeq.muWord]
  induction C.clows with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.map_cons, List.flatten_cons]
      rw [List.zip_append (by rw [c.length_lambdaWord, c.length_muWord]), ih, Clow.arcs]

/-- `C.muWord` is a permutation of `C.lambdaWord`. -/
theorem ClowSeq.muWord_perm_lambdaWord {n : ℕ} (C : ClowSeq n) :
    C.muWord.Perm C.lambdaWord := by
  rw [ClowSeq.muWord, ClowSeq.lambdaWord]
  induction C.clows with
  | nil => exact List.Perm.nil
  | cons c cs ih => exact c.muWord_perm_lambdaWord.append ih

/-- Combinatorial sign $(-1)^{\mathrm{length}(\mathbf{C}) - k(\mathbf{C})}$ of a clow sequence. -/
@[expose]
def ClowSeq.sign {n : ℕ} (C : ClowSeq n) : ℤˣ :=
  (-1 : ℤˣ) ^ (C.totalLen - C.numClows)

theorem ClowSeq.sign_def {n : ℕ} (C : ClowSeq n) :
    C.sign = (-1 : ℤˣ) ^ (C.totalLen - C.numClows) := rfl

/-- Clow sequences on `Fin n` of prescribed total length `L`. -/
abbrev ClowSeqOfLen (n L : ℕ) : Type :=
  {C : ClowSeq n // C.totalLen = L}

/-- Clow sequences on `Fin n` of total length `n` ($\mathcal{C}_n$). -/
abbrev ClowSeqN (n : ℕ) : Type :=
  ClowSeqOfLen n n

private theorem eq_of_flatten_eq_of_map_length_eq {α : Type*} :
    ∀ {xss yss : List (List α)},
      xss.flatten = yss.flatten → xss.map List.length = yss.map List.length → xss = yss
  | [], [], _, _ => rfl
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _, [], _, hlen => by simp at hlen
  | x :: xs, y :: ys, hflat, hlen => by
      simp only [List.map_cons, List.cons.injEq] at hlen
      obtain ⟨hxy, hxsys⟩ := List.append_inj hflat hlen.1
      rw [hxy, eq_of_flatten_eq_of_map_length_eq hxsys hlen.2]

private def encodeClowSeqOfLen (n L : ℕ) (C : ClowSeqOfLen n L) :
    (Fin L → Fin n) × (Fin L → Fin (L + 1)) :=
  (fun i ↦ C.1.lambdaWord[i.val]'(by rw [C.1.length_lambdaWord, C.2]; exact i.isLt),
   fun j ↦ if hj : j.val < C.1.clows.length then
     ⟨C.1.clows[j.val].len, Nat.lt_succ_of_le <|
       (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hj))).trans_eq C.2⟩
   else 0)

/-- Existence of an injection from `ClowSeqOfLen n L` into a finite product of `Fin`-function
types. -/
theorem exists_injective_clowSeqOfLen (n L : ℕ) :
    ∃ f : ClowSeqOfLen n L → (Fin L → Fin n) × (Fin L → Fin (L + 1)),
      Function.Injective f := by
  refine ⟨encodeClowSeqOfLen n L, ?_⟩
  rintro ⟨C₁, hL₁⟩ ⟨C₂, hL₂⟩ heq
  rw [encodeClowSeqOfLen, encodeClowSeqOfLen, Prod.mk.injEq] at heq
  obtain ⟨hw, hlens⟩ := heq
  have hw_eq : C₁.lambdaWord = C₂.lambdaWord :=
    List.ext_getElem (by rw [C₁.length_lambdaWord, C₂.length_lambdaWord, hL₁, hL₂]) fun i hi₁ _ ↦
      congr_fun hw ⟨i, by rwa [C₁.length_lambdaWord, hL₁] at hi₁⟩
  have hk : C₁.clows.length = C₂.clows.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj_lt : C₁.clows.length < L := hlt.trans_le (C₂.numClows_le_totalLen.trans_eq hL₂)
      have h := congr_arg Fin.val (congr_fun hlens ⟨C₁.clows.length, hj_lt⟩)
      simp only [lt_irrefl, ↓reduceDIte, hlt, Fin.val_zero] at h
      exact (C₂.clows[C₁.clows.length].len_pos).ne h
    · have hj_lt : C₂.clows.length < L := hgt.trans_le (C₁.numClows_le_totalLen.trans_eq hL₁)
      have h := congr_arg Fin.val (congr_fun hlens ⟨C₂.clows.length, hj_lt⟩)
      simp only [lt_irrefl, ↓reduceDIte, hgt, Fin.val_zero] at h
      exact (C₁.clows[C₂.clows.length].len_pos).ne' h
  have hlen_eq : C₁.clows.map Clow.len = C₂.clows.map Clow.len :=
    List.ext_getElem (by simp [hk]) fun j hj₁ hj₂ ↦ by
      simp only [List.length_map] at hj₁ hj₂
      have hj_lt : j < L := hj₁.trans_le (C₁.numClows_le_totalLen.trans_eq hL₁)
      simpa [hj₁, hj₂] using congr_arg Fin.val (congr_fun hlens ⟨j, hj_lt⟩)
  ext1; ext1
  have hlen_verts : (C₁.clows.map Clow.verts).map List.length =
      (C₂.clows.map Clow.verts).map List.length := by
    rw [List.map_map, List.map_map]; exact hlen_eq
  exact List.map_injective_iff.mpr (fun _ _ h ↦ Clow.ext h)
    (eq_of_flatten_eq_of_map_length_eq hw_eq hlen_verts)

/-- Finite type structure on clow sequences of fixed total length `L` over `Fin n`. -/
noncomputable instance instFintypeClowSeqOfLen (n L : ℕ) : Fintype (ClowSeqOfLen n L) :=
  Fintype.ofInjective (exists_injective_clowSeqOfLen n L).choose
    (exists_injective_clowSeqOfLen n L).choose_spec

/-- Word-inversion identity for a single clow: rotating the minimum-element head to the end adds
exactly `C.len - 1` inversions. -/
theorem Clow.wordInvCount_muWord {n : ℕ} (C : Clow n) :
    C.muWord.wordInvCount = C.lambdaWord.wordInvCount + (C.len - 1) := by
  have hlam : C.lambdaWord.wordInvCount = C.verts.tail.wordInvCount := by
    conv_lhs => rw [Clow.lambdaWord, C.verts_eq_head_cons_tail, List.wordInvCount_cons]
    have hzero : C.verts.tail.countP (· < C.head) = 0 :=
      List.countP_eq_zero.mpr fun x hx ↦ by
        simp only [decide_eq_true_eq, not_lt]; exact (C.head_lt_tail x hx).le
    rw [hzero, zero_add]
  rw [Clow.muWord, List.wordInvCount_append, List.wordInvCount_singleton, add_zero, hlam]
  congr 1
  have hmap : (C.verts.tail.map fun x ↦ [C.head].countP (· < x)) =
      List.replicate C.verts.tail.length 1 :=
    List.ext_getElem (by simp) fun i hi₁ _ ↦ by
      simp only [List.length_map] at hi₁
      have hlt : C.head < C.verts.tail[i] := C.head_lt_tail _ (List.getElem_mem hi₁)
      rw [List.getElem_map, List.getElem_replicate, List.countP_cons, List.countP_nil, zero_add]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (decide_eq_true hlt) h
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_one, Clow.len, List.length_tail]

private theorem wordInvCount_mu_eq_lambda_aux {n : ℕ} :
    ∀ cs : List (Clow n),
      (cs.map Clow.muWord).flatten.wordInvCount =
        (cs.map Clow.lambdaWord).flatten.wordInvCount + ((cs.map Clow.len).sum - cs.length)
  | [] => by simp
  | c :: cs => by
      simp only [List.map_cons, List.flatten_cons, List.sum_cons, List.length_cons]
      rw [List.wordInvCount_append, List.wordInvCount_append, c.wordInvCount_muWord,
        wordInvCount_mu_eq_lambda_aux cs]
      have hperm_cs : (cs.map Clow.muWord).flatten.Perm (cs.map Clow.lambdaWord).flatten := by
        induction cs with
        | nil => exact List.Perm.nil
        | cons d ds ih => exact d.muWord_perm_lambdaWord.append ih
      have hcross :
          (c.muWord.map fun x ↦ (cs.map Clow.muWord).flatten.countP (· < x)).sum =
            (c.lambdaWord.map fun x ↦ (cs.map Clow.lambdaWord).flatten.countP (· < x)).sum := by
        have hfun : (fun x ↦ (cs.map Clow.muWord).flatten.countP (· < x)) =
            (fun x ↦ (cs.map Clow.lambdaWord).flatten.countP (· < x)) :=
          funext fun x ↦ hperm_cs.countP_eq (· < x)
        rw [hfun]; exact (c.muWord_perm_lambdaWord.map _).sum_eq
      have := c.len_pos; have := length_le_sum_map_len cs; omega

/-- Word-inversion identity for any clow sequence: `inv(μ^C) = inv(λ^C) + (length(C) - k(C))`,
holding unconditionally even when vertices repeat. -/
theorem ClowSeq.wordInvCount_muWord {n : ℕ} (C : ClowSeq n) :
    C.muWord.wordInvCount = C.lambdaWord.wordInvCount + (C.totalLen - C.numClows) :=
  wordInvCount_mu_eq_lambda_aux C.clows

/-- Integer subtraction form of the clow-sequence word-inversion identity:
`inv(μ^C) - inv(λ^C) = length(C) - k(C)`. -/
theorem ClowSeq.wordInvCount_muWord_sub_lambdaWord {n : ℕ} (C : ClowSeq n) :
    (C.muWord.wordInvCount : ℤ) - (C.lambdaWord.wordInvCount : ℤ) =
      (C.totalLen : ℤ) - (C.numClows : ℤ) := by
  have := C.wordInvCount_muWord; have := C.numClows_le_totalLen; omega

/-! ### Canonical cycle decompositions of permutations -/

/-- Canonical cycle decompositions on `Fin n` ($\mathcal{S}_n$): clow sequences of total length
`n` whose concatenated vertex word has no repeated entries. -/
abbrev CycleDecomp (n : ℕ) : Type :=
  {C : ClowSeqN n // C.1.lambdaWord.Nodup}

/-- Defected clow sequences of total length `n` ($\mathcal{C}_n^{\circ} = \mathcal{C}_n \setminus
\mathcal{S}_n$). -/
abbrev DefectedClowSeq (n : ℕ) : Type :=
  {C : ClowSeqN n // ¬ C.1.lambdaWord.Nodup}

/-- Clow sequences of arbitrary total length whose vertex word contains at least one repeated
vertex. -/
abbrev NonNodupClowSeq (n : ℕ) : Type :=
  {C : ClowSeq n // ¬ C.lambdaWord.Nodup}

/-- Specialization of the word-inversion difference identity to a canonical cycle decomposition of
length `n`. -/
theorem CycleDecomp.wordInvCount_muWord_sub_lambdaWord {n : ℕ} (D : CycleDecomp n) :
    (D.1.1.muWord.wordInvCount : ℤ) - (D.1.1.lambdaWord.wordInvCount : ℤ) =
      (n : ℤ) - (D.1.1.numClows : ℤ) := by
  rw [D.1.1.wordInvCount_muWord_sub_lambdaWord, D.1.2]

section PermCycleDecomp

private noncomputable def orbitList {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    List (Fin n) :=
  (List.range (Function.minimalPeriod σ x)).map (fun k ↦ (σ^[k]) x)

private theorem minimalPeriod_pos_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    0 < Function.minimalPeriod σ x :=
  Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.injective_iff_periodicPts_eq_univ.mp σ.injective ▸ Set.mem_univ x)

private theorem orbitList_ne_nil {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    orbitList σ x ≠ [] := by
  simp [orbitList, (minimalPeriod_pos_perm σ x).ne']

private theorem head_orbitList {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (orbitList σ x).head (orbitList_ne_nil σ x) = x := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_perm σ x).ne'
  simp [orbitList, hm, List.range_succ_eq_map]

private theorem nodup_orbitList {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (orbitList σ x).Nodup := by
  rw [orbitList, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj hij
  rw [List.mem_range] at hi hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    refine Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod
      (Nat.sub_pos_of_lt hlt).ne' (Nat.sub_lt_of_lt hj) (σ.injective.iterate i ?_)
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hij.symm
  · rfl
  · exfalso
    refine Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod
      (Nat.sub_pos_of_lt hgt).ne' (Nat.sub_lt_of_lt hi) (σ.injective.iterate j ?_)
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le]; exact hij

private theorem mem_orbitList_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y : Fin n} :
    y ∈ orbitList σ x ↔ σ.SameCycle x y := by
  rw [orbitList, List.mem_map]
  constructor
  · rintro ⟨k, -, rfl⟩; exact ⟨k, by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  · rintro ⟨m, rfl⟩
    let p := Function.minimalPeriod σ x
    have hp : 0 < p := minimalPeriod_pos_perm σ x
    induction m using Int.induction_on with
    | zero => exact ⟨0, List.mem_range.mpr hp, by simp⟩
    | succ k ih =>
        obtain ⟨r, hr, heq⟩ := ih
        rw [List.mem_range] at hr
        by_cases hlast : r + 1 < p
        · refine ⟨r + 1, List.mem_range.mpr hlast, ?_⟩
          rw [Function.iterate_succ_apply', heq, add_comm, zpow_add, zpow_one,
            Equiv.Perm.mul_apply]
        · have hr_eq : r + 1 = p := by omega
          refine ⟨0, List.mem_range.mpr hp, ?_⟩
          calc (σ^[0]) x = (σ^[p]) x := (Function.isPeriodicPt_minimalPeriod σ x).symm
            _ = σ ((σ^[r]) x) := by rw [← hr_eq, Function.iterate_succ_apply']
            _ = (σ ^ ((k : ℤ) + 1)) x := by
              rw [heq, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    | pred k ih =>
        obtain ⟨r, hr, heq⟩ := ih
        rw [List.mem_range] at hr
        rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
        · refine ⟨p - 1, List.mem_range.mpr (Nat.sub_lt hp Nat.one_pos), σ.injective ?_⟩
          calc σ ((σ^[p - 1]) x) = (σ^[p - 1 + 1]) x := (Function.iterate_succ_apply' σ _ x).symm
            _ = (σ^[p]) x := by rw [Nat.sub_add_cancel hp]
            _ = (σ ^ (-(k : ℤ))) x := (Function.isPeriodicPt_minimalPeriod σ x).trans heq
            _ = σ ((σ ^ (-(k : ℤ) - 1)) x) := by
              rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one,
                ← Equiv.Perm.mul_apply, mul_inv_cancel_left]
        · refine ⟨r - 1, List.mem_range.mpr (Nat.sub_lt_of_lt hr), σ.injective ?_⟩
          calc σ ((σ^[r - 1]) x) = (σ^[r - 1 + 1]) x := (Function.iterate_succ_apply' σ _ x).symm
            _ = (σ ^ (-(k : ℤ))) x := by rw [Nat.sub_add_cancel hr_pos, heq]
            _ = σ ((σ ^ (-(k : ℤ) - 1)) x) := by
              rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one,
                ← Equiv.Perm.mul_apply, mul_inv_cancel_left]

private theorem rotate_one_orbitList {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (orbitList σ x).rotate 1 = (orbitList σ x).map σ := by
  let p := Function.minimalPeriod σ x
  refine List.ext_getElem (by simp [orbitList]) fun k hk₁ _ ↦ ?_
  simp only [List.length_rotate, orbitList, List.length_map, List.length_range] at hk₁
  rw [List.getElem_rotate, List.getElem_map]
  simp only [orbitList, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  by_cases hlast : k + 1 < p
  · rw [Nat.mod_eq_of_lt hlast, Function.iterate_succ_apply']
  · have hk_eq : k + 1 = p := by omega
    rw [hk_eq, Nat.mod_self]
    symm
    calc σ ((σ^[k]) x) = (σ^[k + 1]) x := (Function.iterate_succ_apply' σ k x).symm
      _ = (σ^[p]) x := by rw [hk_eq]
      _ = (σ^[0]) x := Function.isPeriodicPt_minimalPeriod σ x

private noncomputable def cycleHeads {n : ℕ} (σ : Equiv.Perm (Fin n)) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun x ↦ decide (∀ y, σ.SameCycle x y → x ≤ y))

private theorem mem_cycleHeads_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {x : Fin n} :
    x ∈ cycleHeads σ ↔ ∀ y, σ.SameCycle x y → x ≤ y := by
  classical simp [cycleHeads]

private theorem pairwise_lt_cycleHeads {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (cycleHeads σ).Pairwise (· < ·) := by
  classical exact (List.pairwise_lt_finRange n).filter _

private noncomputable def orbitClow {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n)
    (hx : x ∈ cycleHeads σ) : Clow n where
  verts := orbitList σ x
  verts_ne_nil := orbitList_ne_nil σ x
  head_lt_tail y hy := by
    rw [head_orbitList]
    have hnodup := nodup_orbitList σ x
    rw [← List.cons_head_tail (orbitList_ne_nil σ x), head_orbitList, List.nodup_cons] at hnodup
    exact lt_of_le_of_ne
      (mem_cycleHeads_iff.mp hx y ((mem_orbitList_iff σ).mp (List.mem_of_mem_tail hy)))
      (fun h ↦ hnodup.1 (h.symm ▸ hy))

private noncomputable def minOfOrbit {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n) : Fin n :=
  let l := orbitList σ z
  have hne : l ≠ [] := orbitList_ne_nil σ z
  l.toFinset.min' ⟨l.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩

private theorem minOfOrbit_mem_cycleHeads {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n) :
    minOfOrbit σ z ∈ cycleHeads σ ∧ σ.SameCycle (minOfOrbit σ z) z := by
  have hsc : σ.SameCycle z (minOfOrbit σ z) :=
    (mem_orbitList_iff σ).mp (List.mem_toFinset.mp (Finset.min'_mem _ _))
  refine ⟨mem_cycleHeads_iff.mpr fun y hy ↦ ?_, hsc.symm⟩
  exact Finset.min'_le _ y (List.mem_toFinset.mpr ((mem_orbitList_iff σ).mpr (hsc.trans hy)))

private theorem eq_minOfOrbit_of_mem_cycleHeads {n : ℕ} {σ : Equiv.Perm (Fin n)} {x z : Fin n}
    (hx : x ∈ cycleHeads σ) (hsc : σ.SameCycle x z) : x = minOfOrbit σ z := by
  obtain ⟨hm, hm_sc⟩ := minOfOrbit_mem_cycleHeads σ z
  exact le_antisymm (mem_cycleHeads_iff.mp hx _ (hsc.trans hm_sc.symm))
    (mem_cycleHeads_iff.mp hm _ (hm_sc.trans hsc.symm))

private noncomputable def permToClowSeq {n : ℕ} (σ : Equiv.Perm (Fin n)) : ClowSeq n where
  clows := (cycleHeads σ).pmap (orbitClow σ) (fun _ hx ↦ hx)
  heads_strictMono := by
    have hmap : (((cycleHeads σ).pmap (orbitClow σ) (fun _ hx ↦ hx)).map Clow.head) =
        cycleHeads σ :=
      List.ext_getElem (by simp) fun i _ _ ↦ by
        simp only [List.getElem_map, List.getElem_pmap]; exact head_orbitList σ _
    rw [hmap]; exact pairwise_lt_cycleHeads σ

private theorem nodup_lambdaWord_permToClowSeq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permToClowSeq σ).lambdaWord.Nodup := by
  rw [ClowSeq.lambdaWord, permToClowSeq, List.nodup_flatten]
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    obtain ⟨x, _, rfl⟩ := List.mem_pmap.mp hc
    exact nodup_orbitList σ x
  · rw [List.pairwise_map, List.pairwise_pmap]
    refine (pairwise_lt_cycleHeads σ).imp_of_mem fun {x₁ x₂} hx₁ hx₂ hlt _ _ z hz₁ hz₂ ↦ ?_
    have heq : x₁ = x₂ :=
      (eq_minOfOrbit_of_mem_cycleHeads hx₁ ((mem_orbitList_iff σ).mp hz₁)).trans
        (eq_minOfOrbit_of_mem_cycleHeads hx₂ ((mem_orbitList_iff σ).mp hz₂)).symm
    exact absurd heq (ne_of_lt hlt)

private theorem mem_lambdaWord_permToClowSeq {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n) :
    z ∈ (permToClowSeq σ).lambdaWord := by
  obtain ⟨hm, hsc⟩ := minOfOrbit_mem_cycleHeads σ z
  rw [ClowSeq.lambdaWord, permToClowSeq, List.mem_flatten]
  exact ⟨orbitList σ (minOfOrbit σ z),
    List.mem_map.mpr ⟨orbitClow σ (minOfOrbit σ z) hm,
      List.mem_pmap.mpr ⟨minOfOrbit σ z, hm, rfl⟩, rfl⟩,
    (mem_orbitList_iff σ).mpr hsc⟩

private theorem perm_lambdaWord_permToClowSeq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permToClowSeq σ).lambdaWord.Perm (List.finRange n) := by
  rw [List.perm_iff_count]
  intro z
  rw [List.count_eq_one_of_mem (nodup_lambdaWord_permToClowSeq σ)
      (mem_lambdaWord_permToClowSeq σ z),
    List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange z)]

private theorem muWord_permToClowSeq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permToClowSeq σ).muWord = (permToClowSeq σ).lambdaWord.map σ := by
  rw [ClowSeq.muWord, ClowSeq.lambdaWord, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun c hc ↦ ?_
  rw [Function.comp_apply, c.muWord_eq_rotate_one, Clow.lambdaWord]
  obtain ⟨x, _, rfl⟩ := List.mem_pmap.mp hc
  exact rotate_one_orbitList σ x

private noncomputable def cycleDecompToPerm {n : ℕ} (D : CycleDecomp n) : Equiv.Perm (Fin n) :=
  have hlen_lam : D.1.1.lambdaWord.length = n := D.1.1.length_lambdaWord.trans D.1.2
  have hlen_mu : D.1.1.muWord.length = n := D.1.1.length_muWord.trans D.1.2
  have hnodup_mu : D.1.1.muWord.Nodup := D.1.1.muWord_perm_lambdaWord.nodup_iff.mpr D.2
  let f_lam : Fin n → Fin n := fun i ↦ D.1.1.lambdaWord[i.val]'(i.isLt.trans_eq hlen_lam.symm)
  let f_mu : Fin n → Fin n := fun i ↦ D.1.1.muWord[i.val]'(i.isLt.trans_eq hlen_mu.symm)
  (Equiv.ofBijective f_lam (Finite.injective_iff_bijective.mp
      (fun _ _ hij ↦ Fin.ext (D.2.getElem_inj_iff.mp hij)))).symm.trans
    (Equiv.ofBijective f_mu (Finite.injective_iff_bijective.mp
      (fun _ _ hij ↦ Fin.ext (hnodup_mu.getElem_inj_iff.mp hij))))

private theorem muWord_eq_map_cycleDecompToPerm {n : ℕ} (D : CycleDecomp n) :
    D.1.1.muWord = D.1.1.lambdaWord.map (cycleDecompToPerm D) := by
  have hlen_lam : D.1.1.lambdaWord.length = n := D.1.1.length_lambdaWord.trans D.1.2
  have hlen_mu : D.1.1.muWord.length = n := D.1.1.length_muWord.trans D.1.2
  refine List.ext_getElem (by simp [hlen_lam, hlen_mu]) fun i hi₁ _ ↦ ?_
  rw [List.getElem_map]
  let idx : Fin n := ⟨i, hi₁.trans_eq hlen_mu⟩
  change D.1.1.muWord[idx.val] = cycleDecompToPerm D (D.1.1.lambdaWord[idx.val])
  simp only [cycleDecompToPerm, Equiv.trans_apply]
  have hsymm :
      (Equiv.ofBijective
        (fun j : Fin n ↦ D.1.1.lambdaWord[j.val]'(j.isLt.trans_eq hlen_lam.symm))
        (Finite.injective_iff_bijective.mp
          (fun _ _ hab ↦ Fin.ext (D.2.getElem_inj_iff.mp hab)))).symm
        (D.1.1.lambdaWord[idx.val]) = idx :=
    (Equiv.ofBijective _ _).symm_apply_apply idx
  rw [hsymm]; rfl

private theorem clow_eq_orbitClow_of_muWord_eq_map {n : ℕ} {σ : Equiv.Perm (Fin n)} {C : Clow n}
    (hnodup : C.verts.Nodup) (hmu : C.muWord = C.lambdaWord.map σ) :
    ∃ hx : C.head ∈ cycleHeads σ, C = orbitClow σ C.head hx := by
  have hrot : C.verts.rotate 1 = C.verts.map σ := by
    rw [← C.muWord_eq_rotate_one, hmu, Clow.lambdaWord]
  have hpos : 0 < C.verts.length := List.length_pos_of_ne_nil C.verts_ne_nil
  have h0_head : C.verts[0]'hpos = C.head := (List.head_eq_getElem C.verts_ne_nil).symm
  have hiter : ∀ k (hk : k < C.verts.length), C.verts[k] = (σ^[k]) C.head := by
    intro k
    induction k with
    | zero => intro _; exact h0_head
    | succ k ih =>
        intro hk
        have hk_lt : k < C.verts.length := Nat.lt_of_succ_lt hk
        have hstep := congr_arg (fun l ↦ l[k]?) hrot
        rw [List.getElem?_eq_getElem (by simpa using hk_lt),
          List.getElem?_eq_getElem (by simpa using hk_lt),
          List.getElem_rotate, List.getElem_map, Option.some_inj, ih hk_lt] at hstep
        have hmod : (k + 1) % C.verts.length = k + 1 := Nat.mod_eq_of_lt hk
        simpa only [hmod, Function.iterate_succ_apply'] using hstep
  have hper : Function.IsPeriodicPt σ C.verts.length C.head := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hk_lt : k < C.verts.length := by omega
    have hstep := congr_arg (fun l ↦ l[k]?) hrot
    rw [List.getElem?_eq_getElem (by simpa using hk_lt),
      List.getElem?_eq_getElem (by simpa using hk_lt),
      List.getElem_rotate, List.getElem_map, Option.some_inj, hiter k hk_lt] at hstep
    have hmod : (k + 1) % C.verts.length = 0 := by
      have hk1 : k + 1 = C.verts.length := hk.symm; rw [hk1, Nat.mod_self]
    have h0_eq : C.verts[0]'hpos = σ ((σ^[k]) C.head) := by simpa only [hmod] using hstep
    rw [h0_head] at h0_eq
    rw [Function.IsPeriodicPt, Function.IsFixedPt, hk, Nat.succ_eq_add_one,
      Function.iterate_succ_apply', ← h0_eq]
  have hmin : Function.minimalPeriod σ C.head = C.verts.length := by
    refine le_antisymm (hper.minimalPeriod_le hpos) (not_lt.mp fun hlt ↦ ?_)
    have h0 : C.verts[Function.minimalPeriod σ C.head]'hlt = C.verts[0]'hpos := by
      rw [hiter _ hlt, h0_head]; exact Function.isPeriodicPt_minimalPeriod σ C.head
    exact (minimalPeriod_pos_perm σ C.head).ne' (hnodup.getElem_inj_iff.mp h0)
  have hverts : C.verts = orbitList σ C.head :=
    List.ext_getElem (by rw [orbitList, List.length_map, List.length_range, hmin])
      fun k hk₁ _ ↦ by
        simp only [orbitList, List.getElem_map, List.getElem_range]; exact hiter k hk₁
  exact ⟨mem_cycleHeads_iff.mpr fun y hy ↦
    C.head_le_of_mem y (hverts.symm ▸ (mem_orbitList_iff σ).mpr hy), Clow.ext hverts⟩

private theorem eq_of_perm_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: l₁, b :: l₂, hperm, hp₁, hp₂ => by
      rw [List.pairwise_cons] at hp₁ hp₂
      have hab : a = b := le_antisymm
        (by rcases List.mem_cons.mp (hperm.symm.subset List.mem_cons_self) with rfl | hb
            · exact le_rfl
            · exact (hp₁.1 b hb).le)
        (by rcases List.mem_cons.mp (hperm.subset List.mem_cons_self) with rfl | ha
            · exact le_rfl
            · exact (hp₂.1 a ha).le)
      subst hab
      rw [eq_of_perm_of_pairwise_lt hperm.cons_inv hp₁.2 hp₂.2]

private theorem permCycleDecomp_left_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    cycleDecompToPerm
      ⟨⟨permToClowSeq σ, by
        rw [← ClowSeq.length_lambdaWord, (perm_lambdaWord_permToClowSeq σ).length_eq,
          List.length_finRange]⟩,
       nodup_lambdaWord_permToClowSeq σ⟩ = σ := by
  let D : CycleDecomp n :=
    ⟨⟨permToClowSeq σ, by
      rw [← ClowSeq.length_lambdaWord, (perm_lambdaWord_permToClowSeq σ).length_eq,
        List.length_finRange]⟩,
     nodup_lambdaWord_permToClowSeq σ⟩
  have h12 : D.1.1.lambdaWord.map (cycleDecompToPerm D) = D.1.1.lambdaWord.map σ :=
    (muWord_eq_map_cycleDecompToPerm D).symm.trans (muWord_permToClowSeq σ)
  ext x
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_lambdaWord_permToClowSeq σ x)
  have heq := congr_arg (fun l ↦ l[i]?) h12
  rw [List.getElem?_eq_getElem (by simpa using hi),
    List.getElem?_eq_getElem (by simpa using hi),
    List.getElem_map, List.getElem_map, Option.some_inj] at heq
  exact congr_arg Fin.val heq

private theorem permCycleDecomp_right_inv {n : ℕ} (D : CycleDecomp n) :
    (⟨⟨permToClowSeq (cycleDecompToPerm D), by
        rw [← ClowSeq.length_lambdaWord,
          (perm_lambdaWord_permToClowSeq (cycleDecompToPerm D)).length_eq,
          List.length_finRange]⟩,
      nodup_lambdaWord_permToClowSeq (cycleDecompToPerm D)⟩ : CycleDecomp n) = D := by
  let σ := cycleDecompToPerm D
  ext1; ext1; ext1
  have hmu_all : D.1.1.muWord = D.1.1.lambdaWord.map σ := muWord_eq_map_cycleDecompToPerm D
  rw [ClowSeq.muWord, ClowSeq.lambdaWord, List.map_flatten, List.map_map] at hmu_all
  have hblocks : D.1.1.clows.map Clow.muWord =
      D.1.1.clows.map (fun c ↦ c.lambdaWord.map σ) :=
    eq_of_flatten_eq_of_map_length_eq hmu_all (by simp [Function.comp_def])
  have hnodup_lam := D.2
  rw [ClowSeq.lambdaWord, List.nodup_flatten] at hnodup_lam
  have hclow_orb : ∀ c ∈ D.1.1.clows,
      ∃ hx : c.head ∈ cycleHeads σ, c = orbitClow σ c.head hx := by
    intro c hc
    have hcnodup : c.verts.Nodup := hnodup_lam.1 c.lambdaWord (List.mem_map_of_mem hc)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hci := congr_arg (fun l ↦ l[i]?) hblocks
    simp only [List.getElem?_eq_getElem, List.length_map, hi, List.getElem_map,
      Option.some_inj] at hci
    exact clow_eq_orbitClow_of_muWord_eq_map hcnodup hci
  have hheads_eq : D.1.1.clows.map Clow.head = cycleHeads σ := by
    refine eq_of_perm_of_pairwise_lt ?_ D.1.1.heads_strictMono (pairwise_lt_cycleHeads σ)
    have hnodup_D := D.1.1.heads_strictMono.nodup
    have hnodup_C := (pairwise_lt_cycleHeads σ).nodup
    rw [List.perm_iff_count]
    intro x
    by_cases hx : x ∈ cycleHeads σ
    · have hu : D.1.1.lambdaWord.toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup D.2, D.1.1.length_lambdaWord, D.1.2, Fintype.card_fin]
      have hx_lam : x ∈ D.1.1.lambdaWord := List.mem_toFinset.mp (hu.symm ▸ Finset.mem_univ x)
      rw [ClowSeq.lambdaWord, List.mem_flatten] at hx_lam
      obtain ⟨w, hw, hxw⟩ := hx_lam
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
      obtain ⟨hch, hce⟩ := hclow_orb c hc
      have hsc : σ.SameCycle c.head x := by
        rw [hce] at hxw; exact (mem_orbitList_iff σ).mp hxw
      have hxeq : c.head = x := (eq_minOfOrbit_of_mem_cycleHeads hch hsc).trans
        (eq_minOfOrbit_of_mem_cycleHeads hx (.refl _ x)).symm
      rw [List.count_eq_one_of_mem hnodup_D (hxeq ▸ List.mem_map_of_mem hc),
        List.count_eq_one_of_mem hnodup_C hx]
    · have hxD : x ∉ D.1.1.clows.map Clow.head := by
        rintro hxD
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hxD
        exact hx (hclow_orb c hc).1
      rw [List.count_eq_zero_of_not_mem hxD, List.count_eq_zero_of_not_mem hx]
  have hlen_eq : (permToClowSeq σ).clows.length = D.1.1.clows.length := by
    have := congr_arg List.length hheads_eq
    simpa [permToClowSeq] using this.symm
  refine List.ext_getElem hlen_eq fun i hi₁ hi₂ ↦ ?_
  simp only [permToClowSeq, List.getElem_pmap]
  obtain ⟨_, hce⟩ := hclow_orb D.1.1.clows[i] (List.getElem_mem hi₂)
  have hi_ch : i < (cycleHeads σ).length := by simpa [permToClowSeq] using hi₁
  have hhead_i : (cycleHeads σ)[i]'hi_ch = D.1.1.clows[i].head := by
    simpa [List.getElem?_eq_getElem, hi₂, hi_ch] using congr_arg (fun l ↦ l[i]?) hheads_eq.symm
  ext1
  have hv := congr_arg Clow.verts hce
  dsimp only [orbitClow] at hv ⊢
  rw [hhead_i]; exact hv.symm

/-- Canonical bijection between permutations `σ : Equiv.Perm (Fin n)` and cycle decompositions
`CycleDecomp n`, sending each permutation to its disjoint cycles rotated to their minimum heads
and ordered by strictly increasing heads. -/
noncomputable def permEquivCycleDecomp (n : ℕ) : Equiv.Perm (Fin n) ≃ CycleDecomp n where
  toFun σ :=
    ⟨⟨permToClowSeq σ, by
      rw [← ClowSeq.length_lambdaWord, (perm_lambdaWord_permToClowSeq σ).length_eq,
        List.length_finRange]⟩,
     nodup_lambdaWord_permToClowSeq σ⟩
  invFun := cycleDecompToPerm
  left_inv := permCycleDecomp_left_inv
  right_inv := permCycleDecomp_right_inv

/-- Column word of `permEquivCycleDecomp n σ` equals `σ` mapped over its row word. -/
theorem muWord_permEquivCycleDecomp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permEquivCycleDecomp n σ).1.1.muWord = (permEquivCycleDecomp n σ).1.1.lambdaWord.map σ :=
  muWord_permToClowSeq σ

/-- Row word of `permEquivCycleDecomp n σ` is a permutation of `List.finRange n`. -/
theorem perm_lambdaWord_permEquivCycleDecomp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permEquivCycleDecomp n σ).1.1.lambdaWord.Perm (List.finRange n) :=
  perm_lambdaWord_permToClowSeq σ

/-- An ordered pair `e` is an arc of `permEquivCycleDecomp n σ` if and only if `e.2 = σ e.1`. -/
theorem arcs_permEquivCycleDecomp {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Fin n × Fin n) :
    e ∈ (permEquivCycleDecomp n σ).1.1.arcs ↔ e.2 = σ e.1 := by
  rw [(permEquivCycleDecomp n σ).1.1.arcs_eq_zip, muWord_permEquivCycleDecomp]
  have hzip : List.zip (permEquivCycleDecomp n σ).1.1.lambdaWord
      ((permEquivCycleDecomp n σ).1.1.lambdaWord.map σ) =
      (permEquivCycleDecomp n σ).1.1.lambdaWord.map (fun x ↦ (x, σ x)) := by
    induction (permEquivCycleDecomp n σ).1.1.lambdaWord with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [hzip, List.mem_map]
  exact ⟨by rintro ⟨x, -, rfl⟩; rfl, fun he ↦
    ⟨e.1, (perm_lambdaWord_permEquivCycleDecomp σ).mem_iff.mpr (List.mem_finRange e.1),
      Prod.ext rfl he.symm⟩⟩

/-- For `0 < n`, the row word of `permEquivCycleDecomp n σ` starts with `⟨0, hn⟩` followed by
strictly larger elements. -/
theorem head_first_permEquivCycleDecomp {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    ∃ tail : List (Fin n),
      (permEquivCycleDecomp n σ).1.1.lambdaWord = ⟨0, hn⟩ :: tail ∧
        ∀ x ∈ tail, (⟨0, hn⟩ : Fin n) < x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hch_eq : ∃ restHeads, cycleHeads σ = ⟨0, hn⟩ :: restHeads := by
    classical
    rw [cycleHeads, List.finRange_succ, List.filter_cons_of_pos]
    · exact ⟨_, rfl⟩
    · simp only [decide_eq_true_eq]; exact fun y _ ↦ Fin.mk_le_mk.mpr (Nat.zero_le y.val)
  obtain ⟨restHeads, hch_eq⟩ := hch_eq
  let w := (permEquivCycleDecomp (m + 1) σ).1.1.lambdaWord
  have hw_ne : w ≠ [] := fun hnil ↦ by
    have := congr_arg List.length hnil
    simp [w, (permEquivCycleDecomp (m + 1) σ).1.2] at this
  have hfirst : w.head hw_ne = ⟨0, hn⟩ := by
    have hw_def : w = (((cycleHeads σ).pmap (orbitClow σ) (fun _ hx ↦ hx)).map
        Clow.lambdaWord).flatten := rfl
    have hpmap : (cycleHeads σ).pmap (orbitClow σ) (fun _ hx ↦ hx) =
        orbitClow σ ⟨0, hn⟩ (hch_eq ▸ List.mem_cons_self) ::
          restHeads.pmap (orbitClow σ) (fun _ hx ↦ hch_eq ▸ List.mem_cons_of_mem _ hx) := by
      simp [hch_eq]
    apply Option.some_inj.mp
    rw [← List.head?_eq_some_head hw_ne, hw_def, hpmap, List.map_cons, List.flatten_cons]
    dsimp only [orbitClow, Clow.lambdaWord]
    rw [List.head?_append_of_ne_nil _ (orbitList_ne_nil σ ⟨0, hn⟩),
      List.head?_eq_some_head (orbitList_ne_nil σ ⟨0, hn⟩), head_orbitList]
  refine ⟨w.tail, (hfirst ▸ List.cons_head_tail hw_ne).symm, fun x hx ↦ ?_⟩
  have hnodup : w.Nodup := (permEquivCycleDecomp (m + 1) σ).2
  rw [← List.cons_head_tail hw_ne, hfirst, List.nodup_cons] at hnodup
  exact lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le x.val)) (fun h ↦ hnodup.1 (h.symm ▸ hx))

/-- Number of clows in `permEquivCycleDecomp n σ` equals `TauCeti.orbitCount σ`. -/
@[simp]
theorem numClows_permEquivCycleDecomp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permEquivCycleDecomp n σ).1.1.numClows = TauCeti.orbitCount σ := by
  rw [TauCeti.orbitCount_def]
  have hlen : (permEquivCycleDecomp n σ).1.1.numClows =
      Nat.card {x : Fin n // x ∈ cycleHeads σ} := by
    rw [Nat.card_eq_fintype_card]
    have hcard := List.toFinset_card_of_nodup (pairwise_lt_cycleHeads σ).nodup
    have hfin : Fintype.card {x : Fin n // x ∈ cycleHeads σ} = (cycleHeads σ).toFinset.card := by
      rw [← Fintype.card_coe (cycleHeads σ).toFinset]
      exact Fintype.card_congr
        ⟨fun ⟨x, hx⟩ ↦ ⟨x, List.mem_toFinset.mpr hx⟩,
         fun ⟨x, hx⟩ ↦ ⟨x, List.mem_toFinset.mp hx⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hfin, hcard]; exact List.length_pmap
  rw [hlen]
  exact Nat.card_congr
    { toFun := fun ⟨x, _⟩ ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x
      invFun := Quotient.lift (fun z ↦ ⟨minOfOrbit σ z, (minOfOrbit_mem_cycleHeads σ z).1⟩)
        (fun z₁ _ (h : σ.SameCycle _ _) ↦ Subtype.ext <|
          eq_minOfOrbit_of_mem_cycleHeads (minOfOrbit_mem_cycleHeads σ z₁).1
            ((minOfOrbit_mem_cycleHeads σ z₁).2.trans h))
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (eq_minOfOrbit_of_mem_cycleHeads hx (.refl _ x)).symm
      right_inv := Quotient.ind fun z ↦ Quotient.sound (minOfOrbit_mem_cycleHeads σ z).2 }

/-- Combinatorial sign of `permEquivCycleDecomp n σ` equals `Equiv.Perm.sign σ`. -/
@[simp]
theorem sign_permEquivCycleDecomp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permEquivCycleDecomp n σ).1.1.sign = Equiv.Perm.sign σ := by
  rw [ClowSeq.sign, (permEquivCycleDecomp n σ).1.2, numClows_permEquivCycleDecomp,
    Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Fintype.card_fin]

end PermCycleDecomp

/-! ### Order-embedding functoriality on clows and clow sequences -/

/-- Pushforward of a clow along an order embedding `ι : Fin m ↪o Fin n`. -/
def Clow.mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : Clow m) : Clow n where
  verts := C.verts.map ι
  verts_ne_nil := by simp [C.verts_ne_nil]
  head_lt_tail y hy := by
    have hhd : (C.verts.map ι).head (by simp [C.verts_ne_nil]) = ι C.head := by simp [Clow.head]
    have htl : (C.verts.map ι).tail = C.verts.tail.map ι := by simp
    rw [hhd]
    rw [htl, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ι.strictMono (C.head_lt_tail x hx)

@[simp]
theorem Clow.verts_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : Clow m) :
    (C.mapOrderEmb ι).verts = C.verts.map ι := by rfl

@[simp]
theorem Clow.head_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : Clow m) :
    (C.mapOrderEmb ι).head = ι C.head := by
  simp [Clow.head, Clow.mapOrderEmb]

@[simp]
theorem Clow.len_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : Clow m) :
    (C.mapOrderEmb ι).len = C.len := by
  simp [Clow.len]

@[simp]
theorem Clow.lambdaWord_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : Clow m) :
    (C.mapOrderEmb ι).lambdaWord = C.lambdaWord.map ι := by rfl

@[simp]
theorem Clow.muWord_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : Clow m) :
    (C.mapOrderEmb ι).muWord = C.muWord.map ι := by
  rw [Clow.muWord_eq_rotate_one, Clow.muWord_eq_rotate_one, Clow.verts_mapOrderEmb,
    List.map_rotate]

private theorem zip_map_same {α β : Type*} (f : α → β) :
    ∀ u v : List α, List.zip (u.map f) (v.map f) = (List.zip u v).map (Prod.map f f)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp [zip_map_same f xs ys]

@[simp]
theorem Clow.arcs_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : Clow m) :
    (C.mapOrderEmb ι).arcs = C.arcs.map (Prod.map ι ι) := by
  rw [Clow.arcs, Clow.lambdaWord_mapOrderEmb, Clow.muWord_mapOrderEmb]
  exact zip_map_same ι C.lambdaWord C.muWord

/-- `Clow.mapOrderEmb ι` preserves `Clow.IsCycle`. -/
theorem Clow.isCycle_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : Clow m) :
    (C.mapOrderEmb ι).IsCycle ↔ C.IsCycle := by
  rw [Clow.isCycle_iff, Clow.verts_mapOrderEmb, List.nodup_map_iff ι.injective, Clow.isCycle_iff]

/-- `Clow.mapOrderEmb ι` is injective. -/
theorem Clow.mapOrderEmb_injective {m n : ℕ} (ι : Fin m ↪o Fin n) :
    Function.Injective (Clow.mapOrderEmb ι) := fun _ _ h ↦
  Clow.ext (List.map_injective_iff.mpr ι.injective (by simpa using congr_arg Clow.verts h))

/-- Pushforward of a clow sequence along an order embedding `ι : Fin m ↪o Fin n`. -/
def ClowSeq.mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : ClowSeq m) : ClowSeq n where
  clows := C.clows.map (Clow.mapOrderEmb ι)
  heads_strictMono := by
    have hmap : (C.clows.map (Clow.mapOrderEmb ι)).map Clow.head =
        (C.clows.map Clow.head).map ι := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, List.pairwise_map]
    exact C.heads_strictMono.imp fun h ↦ ι.strictMono h

@[simp]
theorem ClowSeq.clows_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : ClowSeq m) :
    (C.mapOrderEmb ι).clows = C.clows.map (Clow.mapOrderEmb ι) := by rfl

@[simp]
theorem ClowSeq.numClows_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : ClowSeq m) :
    (C.mapOrderEmb ι).numClows = C.numClows := by
  simp [ClowSeq.numClows]

@[simp]
theorem ClowSeq.totalLen_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : ClowSeq m) :
    (C.mapOrderEmb ι).totalLen = C.totalLen := by
  simp [ClowSeq.totalLen, Function.comp_def]

@[simp]
theorem ClowSeq.sign_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : ClowSeq m) :
    (C.mapOrderEmb ι).sign = C.sign := by
  simp [ClowSeq.sign]

@[simp]
theorem ClowSeq.lambdaWord_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : ClowSeq m) :
    (C.mapOrderEmb ι).lambdaWord = C.lambdaWord.map ι := by
  simp [ClowSeq.lambdaWord, List.map_flatten, List.map_map, Function.comp_def]

@[simp]
theorem ClowSeq.muWord_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : ClowSeq m) :
    (C.mapOrderEmb ι).muWord = C.muWord.map ι := by
  simp [ClowSeq.muWord, List.map_flatten, List.map_map, Function.comp_def]

@[simp]
theorem ClowSeq.arcs_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : ClowSeq m) :
    (C.mapOrderEmb ι).arcs = C.arcs.map (Prod.map ι ι) := by
  simp [ClowSeq.arcs, List.map_flatten, List.map_map, Function.comp_def]

/-- `ClowSeq.mapOrderEmb ι` preserves duplicate-freeness of `lambdaWord`. -/
theorem ClowSeq.nodup_lambdaWord_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : ClowSeq m) :
    (C.mapOrderEmb ι).lambdaWord.Nodup ↔ C.lambdaWord.Nodup := by
  rw [ClowSeq.lambdaWord_mapOrderEmb, List.nodup_map_iff ι.injective]

/-- `ClowSeq.mapOrderEmb ι` is injective. -/
theorem ClowSeq.mapOrderEmb_injective {m n : ℕ} (ι : Fin m ↪o Fin n) :
    Function.Injective (ClowSeq.mapOrderEmb ι) := fun _ _ h ↦
  ClowSeq.ext (List.map_injective_iff.mpr (Clow.mapOrderEmb_injective ι)
    (by simpa using congr_arg ClowSeq.clows h))

/-- A clow sequence `C' : ClowSeq n` lies in the image of `ClowSeq.mapOrderEmb ι` if and only if
every vertex of `C'.lambdaWord` lies in `Set.range ι`. -/
theorem ClowSeq.exists_mapOrderEmb_eq_iff {m n : ℕ} (ι : Fin m ↪o Fin n) (C' : ClowSeq n) :
    (∃ C : ClowSeq m, C.mapOrderEmb ι = C') ↔ ∀ x ∈ C'.lambdaWord, x ∈ Set.range ι := by
  constructor
  · rintro ⟨C, rfl⟩ x hx
    rw [ClowSeq.lambdaWord_mapOrderEmb, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact ⟨y, rfl⟩
  · intro hrange
    have hclow : ∀ c' ∈ C'.clows, ∃ c : Clow m, c.mapOrderEmb ι = c' := by
      intro c' hc'
      have hc'_mem : ∀ x ∈ c'.verts, x ∈ Set.range ι := fun x hx ↦
        hrange x (List.mem_flatten.mpr ⟨c'.lambdaWord, List.mem_map_of_mem hc', hx⟩)
      let e := Equiv.ofInjective ι ι.injective
      let v : List (Fin m) := c'.verts.pmap (fun x hx ↦ e.symm ⟨x, hx⟩) hc'_mem
      have hv_map : v.map ι = c'.verts :=
        List.ext_getElem (by simp [v]) fun i _ hi₂ ↦ by
          simp only [List.getElem_map, v, List.getElem_pmap]
          exact congr_arg (Subtype.val : Set.range ι → Fin n)
            (e.apply_symm_apply ⟨c'.verts[i], hc'_mem _ (List.getElem_mem hi₂)⟩)
      have hv_ne : v ≠ [] := fun hnil ↦ c'.verts_ne_nil (hv_map ▸ by simp [hnil])
      refine ⟨{ verts := v, verts_ne_nil := hv_ne, head_lt_tail := fun y hy ↦ ?_ },
        Clow.ext hv_map⟩
      apply ι.lt_iff_lt.mp
      have hv_cons : v.map ι = ι (v.head hv_ne) :: v.tail.map ι := by
        conv_lhs => rw [← List.cons_head_tail hv_ne]
        rfl
      have hhd : ι (v.head hv_ne) = c'.head := by
        have := congr_arg List.head? (hv_cons.symm.trans hv_map)
        simpa [List.head?_eq_some_head c'.verts_ne_nil, Clow.head] using this
      have htl : v.tail.map ι = c'.verts.tail := by
        simpa using congr_arg List.tail (hv_cons.symm.trans hv_map)
      rw [hhd]
      exact c'.head_lt_tail (ι y) (htl ▸ List.mem_map_of_mem hy)
    let cs : List (Clow m) := C'.clows.pmap (fun c' hc' ↦ (hclow c' hc').choose) (fun _ h ↦ h)
    have hcs_map : cs.map (Clow.mapOrderEmb ι) = C'.clows :=
      List.ext_getElem (by simp [cs]) fun i _ hi₂ ↦ by
        simp only [List.getElem_map, cs, List.getElem_pmap]
        exact (hclow C'.clows[i] (List.getElem_mem hi₂)).choose_spec
    refine ⟨{ clows := cs, heads_strictMono := ?_ }, ClowSeq.ext hcs_map⟩
    have hheads : (cs.map Clow.head).map ι = C'.clows.map Clow.head := by
      calc (cs.map Clow.head).map ι
          = (cs.map (Clow.mapOrderEmb ι)).map Clow.head := by
            simp [List.map_map, Function.comp_def]
        _ = C'.clows.map Clow.head := by rw [hcs_map]
    have hpw := C'.heads_strictMono
    rw [← hheads, List.pairwise_map] at hpw
    exact hpw.imp fun h ↦ ι.lt_iff_lt.mp h

end Papers.arxiv_2607_13186
