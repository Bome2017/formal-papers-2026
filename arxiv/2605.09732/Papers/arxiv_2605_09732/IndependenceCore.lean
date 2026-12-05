module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateus de Oliveira Oliveira, Sam Urmian,
   "TreeWidzard: An Engine for Width-Based Dynamic Programming and Automated Theorem Proving",
   arXiv:2605.09732 (v1), https://arxiv.org/abs/2605.09732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Papers.arxiv_2605_09732.ATPSymmetryPruning

/-!
# The `IndependenceNumber` Optimization DP-Core, Dominance Pruning, and Diamond Invariant

This file formalizes the `IndependenceNumber` maximization dynamic programming core, its local
witness representation (`IndependentSetWitness`), dominance-pruning operator
(`cleanIndepWitnesses`), exact bottom-up witness characterization on valid $k$-instructive tree
decompositions, soundness and completeness for computing the graph independence number
$\alpha(G(\tau))$, active-bag state-space bounds, isomorphism invariance, relabel-equivariance,
and concrete evaluation on the 4-vertex diamond graph from `arXiv:2605.09732v1`.

## Main declarations

* `Papers.«arxiv-2605.09732».IndependentSetWitness`: local witness storing the partial independent
  set size `size` and currently selected active labels `used`, equipped with `isEqual`,
  lexicographical `isLess`, label permutation `relabel`, and injective `hashTokens`.
* `Papers.«arxiv-2605.09732».cleanIndepWitnesses`: dominance-pruning operator retaining, for each
  active-label subset `U`, only the witness with maximum `size`.
* `Papers.«arxiv-2605.09732».independenceNumberCoreRaw`,
  `Papers.«arxiv-2605.09732».independenceNumberCore`: unpruned (`clean := id`) and
  dominance-pruned (`clean := cleanIndepWitnesses`) maximization DP-cores for the independence
  number.
* `Papers.«arxiv-2605.09732».activeTrace`,
  `Papers.«arxiv-2605.09732».mem_evalWitnesses_independenceNumberCoreRaw_iff`,
  `Papers.«arxiv-2605.09732».evalWitnesses_independenceNumberCore_eq_clean`: active-label trace of
  an independent set, exact characterization of raw DP witnesses, and exact commutation of
  dominance pruning with bottom-up evaluation.
* `Papers.«arxiv-2605.09732».evalInv_independenceNumberCoreRaw_eq_indepNum`,
  `Papers.«arxiv-2605.09732».evalInv_independenceNumberCore_eq_indepNum`,
  `Papers.«arxiv-2605.09732».card_evalWitnesses_independenceNumberCore_le_two_pow_activeBag`,
  `Papers.«arxiv-2605.09732».isIsoInvariant_independenceNumberCore`,
  `Papers.«arxiv-2605.09732».isRelabelEquivariant_independenceNumberCore`: soundness,
  completeness, $2^{|B(\tau)|} \le 2^{k+1}$ witness-set ceiling, isomorphism invariance, and
  relabel-equivariance.
* `Papers.«arxiv-2605.09732».diamondGraph_indepNum`,
  `Papers.«arxiv-2605.09732».evalInv_independenceNumberCore_diamondIPD`,
  `Papers.«arxiv-2605.09732».maxWitnessSetSize_independenceNumberCore_diamondIPD`,
  `Papers.«arxiv-2605.09732».evalInv_independenceNumberCore_diamondJoinITD`: evaluation of
  `IndependenceNumber` on the diamond graph ITD/IPD decompositions (`INV(x) = 2`, maximum witness
  set `6`).

## Source correspondence

* Section 5.1 (`IndependentSet_Max_Witness`): `IndependentSetWitness`,
  `IndependentSetWitness.isEqual`, `IndependentSetWitness.isLess`,
  `IndependentSetWitness.relabel`, `IndependentSetWitness.hashTokens`,
  `IndependentSetWitness.witnessInfo`.
* Section 5.2 (`IndependentSet_Max_Core`): `cleanIndepWitnesses`, `independenceNumberCoreRaw`,
  `independenceNumberCore`, `mem_evalWitnesses_independenceNumberCoreRaw_iff`,
  `evalWitnesses_independenceNumberCore_eq_clean`,
  `evalInv_independenceNumberCore_eq_indepNum`,
  `card_evalWitnesses_independenceNumberCore_le_two_pow_activeBag`,
  `isIsoInvariant_independenceNumberCore`, `isRelabelEquivariant_independenceNumberCore`.
* Section 3.3 (`\label{usage:computing invariant}`): `diamondGraph_indepNum`,
  `accepts_independenceNumberCore_diamondIPD`, `evalInv_independenceNumberCore_diamondIPD`,
  `maxWitnessSetSize_independenceNumberCore_diamondIPD`,
  `accepts_independenceNumberCore_diamondJoinITD`,
  `evalInv_independenceNumberCore_diamondJoinITD`, `diamondInvEqTwoFormula`,
  `holdsOnITD_diamondInvEqTwoFormula_diamondIPD`,
  `holdsOnITD_diamondInvEqTwoFormula_diamondJoinITD`.
-/

public section

namespace Papers.arxiv_2605_09732

/-! ### 1. Local Witness Representation (`IndependentSetWitness`) -/

/-- Local witness for the `IndependenceNumber` maximization DP-core over $k$-instructive tree
decompositions, tracking the total cardinality `size` of a partial independent set (including
already forgotten vertices) and the subset `used` of currently active labels selected into it. -/
@[ext]
structure IndependentSetWitness (k : ℕ) where
  /-- Total number of vertices included in the partial independent set so far. -/
  size : ℕ := 0
  /-- Subset of currently active labels included in the partial independent set. -/
  used : Finset (Fin (k + 1)) := ∅
  deriving DecidableEq

instance instReprIndependentSetWitness (k : ℕ) : Repr (IndependentSetWitness k) where
  reprPrec w _ :=
    reprStr w.size ++ " : " ++ reprStr (w.used.sort (· ≤ ·))

namespace IndependentSetWitness

private theorem sort_used_inj {k : ℕ} {s₁ s₂ : Finset (Fin (k + 1))}
    (h : s₁.sort (· ≤ ·) = s₂.sort (· ≤ ·)) : s₁ = s₂ := by
  have hfin := congrArg List.toFinset h
  simpa only [Finset.sort_toFinset] using hfin

/-- Computable Boolean equality test on `IndependentSetWitness k`. -/
def isEqual {k : ℕ} (l r : IndependentSetWitness k) : Bool :=
  decide (l = r)

theorem isEqual_def {k : ℕ} (l r : IndependentSetWitness k) :
    isEqual l r = decide (l = r) := by rfl

@[simp, grind =]
theorem isEqual_eq_true_iff {k : ℕ} (l r : IndependentSetWitness k) :
    isEqual l r = true ↔ l = r :=
  decide_eq_true_iff

theorem isEqual_eq_decide_fields {k : ℕ} (l r : IndependentSetWitness k) :
    isEqual l r = decide (l.size = r.size ∧ l.used = r.used) := by
  rw [Bool.eq_iff_iff, isEqual_eq_true_iff, decide_eq_true_iff, IndependentSetWitness.ext_iff]

/-- Strict ordering on `IndependentSetWitness k`, comparing `size` first and breaking ties by
comparing the sorted active-label lists of `used` lexicographically. -/
def isLess {k : ℕ} (l r : IndependentSetWitness k) : Bool :=
  if l.size ≠ r.size then decide (l.size < r.size)
  else if l.used ≠ r.used then decide (l.used.sort (· ≤ ·) < r.used.sort (· ≤ ·))
  else false

theorem isLess_def {k : ℕ} (l r : IndependentSetWitness k) :
    isLess l r =
      if l.size ≠ r.size then decide (l.size < r.size)
      else if l.used ≠ r.used then decide (l.used.sort (· ≤ ·) < r.used.sort (· ≤ ·))
      else false := by rfl

@[simp, grind =]
theorem isLess_eq_true_iff {k : ℕ} (l r : IndependentSetWitness k) :
    isLess l r = true ↔
      l.size < r.size ∨ (l.size = r.size ∧ l.used.sort (· ≤ ·) < r.used.sort (· ≤ ·)) := by
  rw [isLess_def]
  split_ifs with hs hu
  · simp only [decide_eq_true_iff]
    exact ⟨Or.inl, fun h => h.elim id (fun h' => False.elim (hs h'.1))⟩
  · push Not at hs
    simp [hs]
  · push Not at hs hu
    simp [hs, hu]

/-- `isLess` is irreflexive on `IndependentSetWitness k`. -/
@[simp, grind =]
theorem isLess_irrefl {k : ℕ} (w : IndependentSetWitness k) :
    isLess w w = false := by
  rw [Bool.eq_false_iff, ne_eq, isLess_eq_true_iff]
  simp

/-- `isLess` is transitive on `IndependentSetWitness k`. -/
theorem isLess_trans {k : ℕ} {a b c : IndependentSetWitness k}
    (hab : isLess a b = true) (hbc : isLess b c = true) :
    isLess a c = true := by
  rw [isLess_eq_true_iff] at hab hbc ⊢
  rcases hab with hab | ⟨hsab, huab⟩ <;> rcases hbc with hbc | ⟨hsbc, hubc⟩
  · exact Or.inl (lt_trans hab hbc)
  · exact Or.inl (hsbc ▸ hab)
  · exact Or.inl (hsab.symm ▸ hbc)
  · exact Or.inr ⟨hsab.trans hsbc, lt_trans huab hubc⟩

/-- `isLess` is asymmetric on `IndependentSetWitness k`. -/
theorem isLess_asymm {k : ℕ} {a b : IndependentSetWitness k}
    (hab : isLess a b = true) : isLess b a = false := by
  rw [Bool.eq_false_iff, ne_eq]
  intro hba
  have haa := isLess_trans hab hba
  rw [isLess_irrefl] at haa
  exact Bool.false_ne_true haa

/-- `isLess` satisfies strict total order trichotomy on `IndependentSetWitness k`. -/
theorem isLess_trichotomous {k : ℕ} (l r : IndependentSetWitness k) :
    isLess l r = true ∨ l = r ∨ isLess r l = true := by
  rcases lt_trichotomy l.size r.size with hs | hs | hs
  · exact Or.inl ((isLess_eq_true_iff l r).mpr (Or.inl hs))
  · rcases lt_trichotomy (l.used.sort (· ≤ ·)) (r.used.sort (· ≤ ·)) with hu | hu | hu
    · exact Or.inl ((isLess_eq_true_iff l r).mpr (Or.inr ⟨hs, hu⟩))
    · exact Or.inr (Or.inl (IndependentSetWitness.ext hs (sort_used_inj hu)))
    · exact Or.inr (Or.inr ((isLess_eq_true_iff r l).mpr (Or.inr ⟨hs.symm, hu⟩)))
  · exact Or.inr (Or.inr ((isLess_eq_true_iff r l).mpr (Or.inl hs)))

/-- Relabels the active-label set of a local witness under a label permutation
$\sigma \in S_{k+1}$ while keeping `size` unchanged. -/
def relabel {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (w : IndependentSetWitness k) : IndependentSetWitness k :=
  ⟨w.size, w.used.map σ.toEmbedding⟩

theorem relabel_def {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (w : IndependentSetWitness k) :
    relabel σ w = ⟨w.size, w.used.map σ.toEmbedding⟩ := by rfl

@[simp, grind =]
theorem size_relabel {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (w : IndependentSetWitness k) :
    (relabel σ w).size = w.size := by rfl

@[simp, grind =]
theorem used_relabel {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (w : IndependentSetWitness k) :
    (relabel σ w).used = w.used.map σ.toEmbedding := by rfl

@[simp, grind =]
theorem relabel_mk {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (sz : ℕ) (U : Finset (Fin (k + 1))) :
    relabel σ ⟨sz, U⟩ = ⟨sz, U.map σ.toEmbedding⟩ := by rfl

@[simp, grind =]
theorem relabel_one {k : ℕ} (w : IndependentSetWitness k) :
    relabel (1 : Equiv.Perm (Fin (k + 1))) w = w := by
  ext x
  · rfl
  · rw [used_relabel, Finset.mem_map_equiv]
    rfl

@[simp, grind =]
theorem relabel_mul {k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin (k + 1)))
    (w : IndependentSetWitness k) :
    relabel (σ₁ * σ₂) w = relabel σ₁ (relabel σ₂ w) := by
  ext x
  · rfl
  · rw [used_relabel, used_relabel, used_relabel, Finset.mem_map_equiv,
      Finset.mem_map_equiv, Finset.mem_map_equiv]
    rfl

theorem relabel_injective {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    Function.Injective (relabel σ) := by
  intro w₁ w₂ h
  have h1 : relabel σ⁻¹ (relabel σ w₁) = relabel σ⁻¹ (relabel σ w₂) :=
    congrArg (relabel σ⁻¹) h
  simpa only [← relabel_mul, inv_mul_cancel, relabel_one] using h1

/-- Token sequence fed to the hash stream by `IndependentSet_Max_Witness::hash`: the witness
`size` followed by the sorted active labels of `used` as natural numbers. -/
def hashTokens {k : ℕ} (w : IndependentSetWitness k) : List ℕ :=
  w.size :: (w.used.sort (· ≤ ·)).map Fin.val

theorem hashTokens_def {k : ℕ} (w : IndependentSetWitness k) :
    hashTokens w = w.size :: (w.used.sort (· ≤ ·)).map Fin.val := by rfl

@[simp, grind =]
theorem hashTokens_mk {k : ℕ} (sz : ℕ) (U : Finset (Fin (k + 1))) :
    hashTokens (⟨sz, U⟩ : IndependentSetWitness k) =
      sz :: (U.sort (· ≤ ·)).map Fin.val := by rfl

/-- The hash token representation uniquely identifies every `IndependentSetWitness k`. -/
theorem hashTokens_injective {k : ℕ} :
    Function.Injective (hashTokens (k := k)) := by
  intro w₁ w₂ h
  rw [hashTokens_def, hashTokens_def, List.cons.injEq] at h
  rcases h with ⟨hsz, hmap⟩
  have hsort : w₁.used.sort (· ≤ ·) = w₂.used.sort (· ≤ ·) :=
    List.map_injective_iff.mpr Fin.val_injective hmap
  exact IndependentSetWitness.ext hsz (sort_used_inj hsort)

/-- Human-readable summary string formatted by `IndependentSet_Max_Witness::witness_info`. -/
def witnessInfo {k : ℕ} (w : IndependentSetWitness k) : String :=
  "Independent set of size " ++ toString w.size ++ " using" ++
    String.join ((w.used.sort (· ≤ ·)).map (fun i => " " ++ toString i.val)) ++ "\n"

theorem witnessInfo_def {k : ℕ} (w : IndependentSetWitness k) :
    witnessInfo w =
      "Independent set of size " ++ toString w.size ++ " using" ++
        String.join ((w.used.sort (· ≤ ·)).map (fun i => " " ++ toString i.val)) ++ "\n" := by
  rfl

end IndependentSetWitness

/-! ### 2. Dominance Pruning and the `IndependenceNumber` DP-Cores -/

/-- Dominance-pruning (`clean`) operator on finite sets of `IndependentSetWitness k`: for each
active-label subset `U` represented in `S`, retains only the witness with maximum `size`. -/
def cleanIndepWitnesses {k : ℕ} (S : Finset (IndependentSetWitness k)) :
    Finset (IndependentSetWitness k) :=
  S.filter (fun w => ∀ w' ∈ S, w'.used = w.used → w'.size ≤ w.size)

theorem cleanIndepWitnesses_def {k : ℕ} (S : Finset (IndependentSetWitness k)) :
    cleanIndepWitnesses S =
      S.filter (fun w => ∀ w' ∈ S, w'.used = w.used → w'.size ≤ w.size) := by rfl

@[simp, grind =]
theorem mem_cleanIndepWitnesses_iff {k : ℕ} {S : Finset (IndependentSetWitness k)}
    {w : IndependentSetWitness k} :
    w ∈ cleanIndepWitnesses S ↔
      w ∈ S ∧ ∀ w' ∈ S, w'.used = w.used → w'.size ≤ w.size :=
  Finset.mem_filter

theorem cleanIndepWitnesses_subset {k : ℕ} (S : Finset (IndependentSetWitness k)) :
    cleanIndepWitnesses S ⊆ S :=
  Finset.filter_subset _ S

@[simp, grind =]
theorem cleanIndepWitnesses_empty {k : ℕ} :
    cleanIndepWitnesses (∅ : Finset (IndependentSetWitness k)) = ∅ := by
  ext w; simp

@[simp, grind =]
theorem cleanIndepWitnesses_singleton {k : ℕ} (w : IndependentSetWitness k) :
    cleanIndepWitnesses ({w} : Finset (IndependentSetWitness k)) = {w} := by
  ext x
  simp only [mem_cleanIndepWitnesses_iff, Finset.mem_singleton]
  exact ⟨fun h => h.1, fun h => ⟨h, fun y hy _ => by rw [h, hy]⟩⟩

/-- Every witness `w ∈ S` is dominated by a witness `w' ∈ cleanIndepWitnesses S` with the same
active-label set `used` and at least as large a `size`. -/
theorem exists_ge_mem_cleanIndepWitnesses {k : ℕ} {S : Finset (IndependentSetWitness k)} :
    ∀ w ∈ S, ∃ w' ∈ cleanIndepWitnesses S, w'.used = w.used ∧ w.size ≤ w'.size := by
  intro w hw
  let F := S.filter (fun w' => w'.used = w.used)
  have hwF : w ∈ F := Finset.mem_filter.mpr ⟨hw, rfl⟩
  have hne : (F.image IndependentSetWitness.size).Nonempty :=
    ⟨w.size, Finset.mem_image_of_mem _ hwF⟩
  let m := (F.image IndependentSetWitness.size).max' hne
  rcases Finset.mem_image.mp (Finset.max'_mem _ hne) with ⟨w', hw'F, hsz⟩
  rcases Finset.mem_filter.mp hw'F with ⟨hw'S, hused⟩
  refine ⟨w', mem_cleanIndepWitnesses_iff.mpr ⟨hw'S, ?_⟩, hused, ?_⟩
  · intro w'' hw''S hw''u
    have hw''F : w'' ∈ F := Finset.mem_filter.mpr ⟨hw''S, hw''u.trans hused⟩
    rw [hsz]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hw''F)
  · rw [hsz]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hwF)

/-- Distinct witnesses in `cleanIndepWitnesses S` have distinct `used` sets. -/
theorem injOn_used_cleanIndepWitnesses {k : ℕ} (S : Finset (IndependentSetWitness k)) :
    Set.InjOn IndependentSetWitness.used
      (cleanIndepWitnesses S : Set (IndependentSetWitness k)) :=
  fun w₁ hw₁ w₂ hw₂ hu => by
    rcases mem_cleanIndepWitnesses_iff.mp hw₁ with ⟨hw₁S, hmax₁⟩
    rcases mem_cleanIndepWitnesses_iff.mp hw₂ with ⟨hw₂S, hmax₂⟩
    exact IndependentSetWitness.ext
      (le_antisymm (hmax₂ w₁ hw₁S hu) (hmax₁ w₂ hw₂S hu.symm)) hu

/-- Cleaning preserves the set of active-label `used` profiles present in `S`. -/
@[simp, grind =]
theorem image_used_cleanIndepWitnesses {k : ℕ} (S : Finset (IndependentSetWitness k)) :
    (cleanIndepWitnesses S).image IndependentSetWitness.used =
      S.image IndependentSetWitness.used := by
  apply le_antisymm
  · exact Finset.image_subset_image (cleanIndepWitnesses_subset S)
  · intro U hU
    rcases Finset.mem_image.mp hU with ⟨w, hw, rfl⟩
    rcases exists_ge_mem_cleanIndepWitnesses w hw with ⟨w', hw', hu, _⟩
    exact hu ▸ Finset.mem_image_of_mem _ hw'

/-- The cardinality of `cleanIndepWitnesses S` equals the number of distinct `used` sets in
`S`. -/
theorem card_cleanIndepWitnesses_eq {k : ℕ} (S : Finset (IndependentSetWitness k)) :
    (cleanIndepWitnesses S).card = (S.image IndependentSetWitness.used).card := by
  rw [← image_used_cleanIndepWitnesses S,
    Finset.card_image_of_injOn (injOn_used_cleanIndepWitnesses S)]

/-- The cardinality of `cleanIndepWitnesses S` never exceeds the number of distinct `used` sets in
`S`. -/
theorem card_cleanIndepWitnesses_le {k : ℕ} (S : Finset (IndependentSetWitness k)) :
    (cleanIndepWitnesses S).card ≤ (S.image IndependentSetWitness.used).card :=
  (card_cleanIndepWitnesses_eq S).le

/-- Dominance pruning is idempotent. -/
@[simp, grind =]
theorem cleanIndepWitnesses_idem {k : ℕ} (S : Finset (IndependentSetWitness k)) :
    cleanIndepWitnesses (cleanIndepWitnesses S) = cleanIndepWitnesses S := by
  ext w
  simp only [mem_cleanIndepWitnesses_iff]
  exact ⟨fun ⟨⟨hwS, hmax⟩, _⟩ => ⟨hwS, hmax⟩,
    fun ⟨hwS, hmax⟩ => ⟨⟨hwS, hmax⟩, fun w' ⟨hw'S, _⟩ hu => hmax w' hw'S hu⟩⟩

/-- Dominance pruning commutes with witness relabeling under any label permutation
$\sigma \in S_{k+1}$. -/
theorem cleanIndepWitnesses_relabel {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (S : Finset (IndependentSetWitness k)) :
    cleanIndepWitnesses (S.image (IndependentSetWitness.relabel σ)) =
      (cleanIndepWitnesses S).image (IndependentSetWitness.relabel σ) := by
  ext w
  simp only [mem_cleanIndepWitnesses_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨w₀, hw₀S, rfl⟩, hmax⟩
    refine ⟨w₀, ⟨hw₀S, ?_⟩, rfl⟩
    intro w' hw'S hu
    have h := hmax (IndependentSetWitness.relabel σ w') ⟨w', hw'S, rfl⟩ (by simp [hu])
    simpa using h
  · rintro ⟨w₀, ⟨hw₀S, hmax⟩, rfl⟩
    refine ⟨⟨w₀, hw₀S, rfl⟩, ?_⟩
    rintro _ ⟨w', hw'S, rfl⟩ hu
    simp only [IndependentSetWitness.used_relabel, Finset.map_inj] at hu
    simpa using hmax w' hw'S hu

/-- Unpruned (`clean := id`) maximization DP-core for the independence number over $k$-instructive
tree decompositions. -/
def independenceNumberCoreRaw (k : ℕ) : DPCore k (IndependentSetWitness k) where
  coreName := "IndependenceNumber"
  coreType := .max
  initializeLeaf := {⟨0, ∅⟩}
  introV u _ w := {w, ⟨w.size + 1, insert u w.used⟩}
  introE u v _ w := if u ∈ w.used ∧ v ∈ w.used then ∅ else {w}
  forgetV u _ w := {⟨w.size, w.used.erase u⟩}
  join _ w₁ w₂ :=
    if w₁.used = w₂.used then {⟨w₁.size + w₂.size - w₁.used.card, w₁.used⟩} else ∅
  isFinalWitness _ _ := true
  clean := id
  inv _ w := (w.size : ℤ)

/-- Dominance-pruned (`clean := cleanIndepWitnesses`) maximization DP-core for the independence
number over $k$-instructive tree decompositions. -/
def independenceNumberCore (k : ℕ) : DPCore k (IndependentSetWitness k) where
  coreName := "IndependenceNumber"
  coreType := .max
  initializeLeaf := {⟨0, ∅⟩}
  introV u _ w := {w, ⟨w.size + 1, insert u w.used⟩}
  introE u v _ w := if u ∈ w.used ∧ v ∈ w.used then ∅ else {w}
  forgetV u _ w := {⟨w.size, w.used.erase u⟩}
  join _ w₁ w₂ :=
    if w₁.used = w₂.used then {⟨w₁.size + w₂.size - w₁.used.card, w₁.used⟩} else ∅
  isFinalWitness _ _ := true
  clean := cleanIndepWitnesses
  inv _ w := (w.size : ℤ)

@[simp, grind =] theorem independenceNumberCoreRaw_coreName (k : ℕ) :
    (independenceNumberCoreRaw k).coreName = "IndependenceNumber" := by rfl
@[simp, grind =] theorem independenceNumberCoreRaw_coreType (k : ℕ) :
    (independenceNumberCoreRaw k).coreType = .max := by rfl
@[simp, grind =] theorem independenceNumberCoreRaw_initializeLeaf (k : ℕ) :
    (independenceNumberCoreRaw k).initializeLeaf = {⟨0, ∅⟩} := by rfl
@[simp, grind =] theorem independenceNumberCoreRaw_introV (k : ℕ) (u : Fin (k + 1))
    (B : Finset (Fin (k + 1))) (w : IndependentSetWitness k) :
    (independenceNumberCoreRaw k).introV u B w = {w, ⟨w.size + 1, insert u w.used⟩} := by rfl
@[simp, grind =] theorem independenceNumberCoreRaw_introE (k : ℕ) (u v : Fin (k + 1))
    (B : Finset (Fin (k + 1))) (w : IndependentSetWitness k) :
    (independenceNumberCoreRaw k).introE u v B w =
      if u ∈ w.used ∧ v ∈ w.used then ∅ else {w} := by rfl
@[simp, grind =] theorem independenceNumberCoreRaw_forgetV (k : ℕ) (u : Fin (k + 1))
    (B : Finset (Fin (k + 1))) (w : IndependentSetWitness k) :
    (independenceNumberCoreRaw k).forgetV u B w = {⟨w.size, w.used.erase u⟩} := by rfl
@[simp, grind =] theorem independenceNumberCoreRaw_join (k : ℕ)
    (B : Finset (Fin (k + 1))) (w₁ w₂ : IndependentSetWitness k) :
    (independenceNumberCoreRaw k).join B w₁ w₂ =
      if w₁.used = w₂.used then {⟨w₁.size + w₂.size - w₁.used.card, w₁.used⟩} else ∅ := by rfl
@[simp, grind =] theorem independenceNumberCoreRaw_isFinalWitness (k : ℕ)
    (B : Finset (Fin (k + 1))) (w : IndependentSetWitness k) :
    (independenceNumberCoreRaw k).isFinalWitness B w = true := by rfl
@[simp, grind =] theorem independenceNumberCoreRaw_clean (k : ℕ)
    (S : Finset (IndependentSetWitness k)) :
    (independenceNumberCoreRaw k).clean S = S := by rfl
@[simp, grind =] theorem independenceNumberCoreRaw_inv (k : ℕ)
    (B : Finset (Fin (k + 1))) (w : IndependentSetWitness k) :
    (independenceNumberCoreRaw k).inv B w = (w.size : ℤ) := by rfl

@[simp, grind =] theorem independenceNumberCore_coreName (k : ℕ) :
    (independenceNumberCore k).coreName = "IndependenceNumber" := by rfl
@[simp, grind =] theorem independenceNumberCore_coreType (k : ℕ) :
    (independenceNumberCore k).coreType = .max := by rfl
@[simp, grind =] theorem independenceNumberCore_initializeLeaf (k : ℕ) :
    (independenceNumberCore k).initializeLeaf = {⟨0, ∅⟩} := by rfl
@[simp, grind =] theorem independenceNumberCore_introV (k : ℕ) (u : Fin (k + 1))
    (B : Finset (Fin (k + 1))) (w : IndependentSetWitness k) :
    (independenceNumberCore k).introV u B w = {w, ⟨w.size + 1, insert u w.used⟩} := by rfl
@[simp, grind =] theorem independenceNumberCore_introE (k : ℕ) (u v : Fin (k + 1))
    (B : Finset (Fin (k + 1))) (w : IndependentSetWitness k) :
    (independenceNumberCore k).introE u v B w =
      if u ∈ w.used ∧ v ∈ w.used then ∅ else {w} := by rfl
@[simp, grind =] theorem independenceNumberCore_forgetV (k : ℕ) (u : Fin (k + 1))
    (B : Finset (Fin (k + 1))) (w : IndependentSetWitness k) :
    (independenceNumberCore k).forgetV u B w = {⟨w.size, w.used.erase u⟩} := by rfl
@[simp, grind =] theorem independenceNumberCore_join (k : ℕ)
    (B : Finset (Fin (k + 1))) (w₁ w₂ : IndependentSetWitness k) :
    (independenceNumberCore k).join B w₁ w₂ =
      if w₁.used = w₂.used then {⟨w₁.size + w₂.size - w₁.used.card, w₁.used⟩} else ∅ := by rfl
@[simp, grind =] theorem independenceNumberCore_isFinalWitness (k : ℕ)
    (B : Finset (Fin (k + 1))) (w : IndependentSetWitness k) :
    (independenceNumberCore k).isFinalWitness B w = true := by rfl
@[simp, grind =] theorem independenceNumberCore_clean (k : ℕ)
    (S : Finset (IndependentSetWitness k)) :
    (independenceNumberCore k).clean S = cleanIndepWitnesses S := by rfl
@[simp, grind =] theorem independenceNumberCore_inv (k : ℕ)
    (B : Finset (Fin (k + 1))) (w : IndependentSetWitness k) :
    (independenceNumberCore k).inv B w = (w.size : ℤ) := by rfl

@[simp, grind =]
theorem finalWitnesses_independenceNumberCoreRaw (k : ℕ) (τ : ITDTerm k) :
    finalWitnesses (independenceNumberCoreRaw k) τ =
      evalWitnesses (independenceNumberCoreRaw k) τ := by
  ext w; simp

@[simp, grind =]
theorem finalWitnesses_independenceNumberCore (k : ℕ) (τ : ITDTerm k) :
    finalWitnesses (independenceNumberCore k) τ =
      evalWitnesses (independenceNumberCore k) τ := by
  ext w; simp

/-! ### 3. Active-Label Trace, Raw Witness Characterization, and Dominance-Pruning Equivalence -/

/-- Active-label trace of a vertex subset `I : Finset (ITDVert τ)`: the set of currently active
labels in `activeBag τ` whose assigned vertex in `labelMap τ` belongs to `I`. -/
def activeTrace {k : ℕ} (τ : ITDTerm k) (I : Finset (ITDVert τ)) : Finset (Fin (k + 1)) :=
  (activeBag τ).filter (fun u => ∃ x ∈ I, labelMap τ u = some x)

theorem activeTrace_def {k : ℕ} (τ : ITDTerm k) (I : Finset (ITDVert τ)) :
    activeTrace τ I = (activeBag τ).filter (fun u => ∃ x ∈ I, labelMap τ u = some x) := by rfl

theorem activeTrace_subset_activeBag {k : ℕ} (τ : ITDTerm k) (I : Finset (ITDVert τ)) :
    activeTrace τ I ⊆ activeBag τ :=
  Finset.filter_subset _ _

@[simp, grind =]
theorem mem_activeTrace_iff {k : ℕ} (τ : ITDTerm k) (I : Finset (ITDVert τ))
    (u : Fin (k + 1)) :
    u ∈ activeTrace τ I ↔ ∃ x ∈ I, labelMap τ u = some x := by
  rw [activeTrace_def, Finset.mem_filter]
  refine ⟨fun h => h.2, fun ⟨x, hx, hlu⟩ => ⟨?_, x, hx, hlu⟩⟩
  exact (isSome_labelMap_iff τ u).mp (by rw [hlu]; rfl)

@[simp, grind =]
theorem activeTrace_empty {k : ℕ} (τ : ITDTerm k) :
    activeTrace τ (∅ : Finset (ITDVert τ)) = ∅ := by
  ext u; simp

private theorem isIndepSet_coe_empty {V : Type*} (G : SimpleGraph V) :
    G.IsIndepSet ((∅ : Finset V) : Set V) := by
  intro x hx
  exact False.elim (Finset.notMem_empty x hx)

private theorem card_activeTrace_eq_card_filter {k : ℕ} (τ : ITDTerm k)
    (I : Finset (ITDVert τ)) :
    (activeTrace τ I).card =
      (I.filter (fun x => ∃ u : Fin (k + 1), labelMap τ u = some x)).card := by
  refine Finset.card_bij
    (fun u hu => (labelMap τ u).get
      ((isSome_labelMap_iff τ u).mpr (activeTrace_subset_activeBag τ I hu)))
    (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ h => ?_) (fun x hx => ?_)
  · rcases (mem_activeTrace_iff τ I u).mp hu with ⟨x, hxI, hlu⟩
    have hget : (labelMap τ u).get
        ((isSome_labelMap_iff τ u).mpr (activeTrace_subset_activeBag τ I hu)) = x := by
      simp [hlu]
    rw [hget]
    exact Finset.mem_filter.mpr ⟨hxI, u, hlu⟩
  · have h₁' : (labelMap τ u₁).isSome :=
      (isSome_labelMap_iff τ u₁).mpr (activeTrace_subset_activeBag τ I hu₁)
    have h₂' : (labelMap τ u₂).isSome :=
      (isSome_labelMap_iff τ u₂).mpr (activeTrace_subset_activeBag τ I hu₂)
    have h₁ : labelMap τ u₁ = some ((labelMap τ u₁).get h₁') := Option.eq_some_of_isSome h₁'
    have h₂ : labelMap τ u₂ = some ((labelMap τ u₂).get h₂') := Option.eq_some_of_isSome h₂'
    rw [h] at h₁
    exact labelMap_injective τ h₁ h₂
  · rcases Finset.mem_filter.mp hx with ⟨hxI, u, hlu⟩
    have hu : u ∈ activeTrace τ I := (mem_activeTrace_iff τ I u).mpr ⟨x, hxI, hlu⟩
    refine ⟨u, hu, ?_⟩
    simp [hlu]

/-- The cardinality of `activeTrace τ I` never exceeds `I.card`. -/
theorem card_activeTrace_le {k : ℕ} (τ : ITDTerm k) (I : Finset (ITDVert τ)) :
    (activeTrace τ I).card ≤ I.card := by
  rw [card_activeTrace_eq_card_filter]
  exact Finset.card_filter_le _ _

private def someIntroVert {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    ITDVert t ↪ ITDVert (.introVertex u t) :=
  ⟨Option.some, Option.some_injective _⟩

private def noneIntroVert {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    ITDVert (.introVertex u t) :=
  (none : Option (ITDVert t))

private theorem noneIntroVert_notMem_map {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k)
    (I₀ : Finset (ITDVert t)) :
    noneIntroVert u t ∉ I₀.map (someIntroVert u t) := by
  rw [Finset.mem_map]
  rintro ⟨x, _, h⟩
  exact Option.some_ne_none x h

private theorem activeTrace_introVertex_skip {k : ℕ} {u : Fin (k + 1)} {t : ITDTerm k}
    (hu : u ∉ activeBag t) (I₀ : Finset (ITDVert t)) :
    activeTrace (.introVertex u t) (I₀.map (someIntroVert u t)) = activeTrace t I₀ := by
  ext v
  rw [mem_activeTrace_iff, mem_activeTrace_iff]
  constructor
  · rintro ⟨a, ha, hlv⟩
    rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩
    rw [labelMap_introVertex] at hlv
    split_ifs at hlv with hvu
    · exact False.elim (Option.some_ne_none x (Option.some.inj hlv).symm)
    · cases hlt : labelMap t v <;> rw [hlt] at hlv
      · cases hlv
      · next x' =>
        cases Option.some.inj (Option.some.inj hlv)
        exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, hlv⟩
    have hvu : v ≠ u := fun h => hu (h ▸ (isSome_labelMap_iff t v).mp (by rw [hlv]; rfl))
    refine ⟨someIntroVert u t x, Finset.mem_map_of_mem _ hx, ?_⟩
    rw [labelMap_introVertex, ite_eq_right_iff.mpr (fun h => False.elim (hvu h)), hlv]; rfl

private theorem activeTrace_introVertex_take {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k)
    (I₀ : Finset (ITDVert t)) :
    activeTrace (.introVertex u t)
        (insert (noneIntroVert u t) (I₀.map (someIntroVert u t))) =
      insert u (activeTrace t I₀) := by
  ext v
  rw [mem_activeTrace_iff, Finset.mem_insert, mem_activeTrace_iff]
  by_cases hvu : v = u
  · subst hvu
    refine ⟨fun _ => Or.inl rfl, fun _ => ⟨noneIntroVert v t, Finset.mem_insert_self _ _, ?_⟩⟩
    rw [labelMap_introVertex, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]; rfl
  · constructor
    · rintro ⟨a, ha, hlv⟩
      rw [labelMap_introVertex, ite_eq_right_iff.mpr (fun h => False.elim (hvu h))] at hlv
      rcases Finset.mem_insert.mp ha with hnone | hmap
      · cases hlt : labelMap t v <;> rw [hlt] at hlv
        · cases hlv
        · next x =>
          exact False.elim (Option.some_ne_none x ((Option.some.inj hlv).trans hnone))
      · rcases Finset.mem_map.mp hmap with ⟨x', hx', rfl⟩
        cases hlt : labelMap t v <;> rw [hlt] at hlv
        · cases hlv
        · next x =>
          cases Option.some.inj (Option.some.inj hlv)
          exact Or.inr ⟨x', hx', rfl⟩
    · rintro (rfl | ⟨x, hx, hlv⟩)
      · exact False.elim (hvu rfl)
      · refine ⟨someIntroVert u t x,
          Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hx), ?_⟩
        rw [labelMap_introVertex, ite_eq_right_iff.mpr (fun h => False.elim (hvu h)), hlv]; rfl

private theorem isIndepSet_introVertex_skip {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k)
    (I₀ : Finset (ITDVert t)) :
    (itdGraph (.introVertex u t)).IsIndepSet
        ((I₀.map (someIntroVert u t)) : Set (ITDVert (.introVertex u t))) ↔
      (itdGraph t).IsIndepSet (I₀ : Set (ITDVert t)) := by
  refine ⟨fun h x hx y hy hne hadj =>
    h (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hx))
      (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hy)) (fun hs => hne (Option.some.inj hs))
      ((itdGraph_introVertex_adj u t _ _).mpr ⟨x, y, rfl, rfl, hadj⟩),
    fun h a ha b hb hne hadj => ?_⟩
  rcases (itdGraph_introVertex_adj u t a b).mp hadj with ⟨x, y, rfl, rfl, hadj'⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨x', hx', hsome₁⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨y', hy', hsome₂⟩
  cases Option.some.inj hsome₁; cases Option.some.inj hsome₂
  exact h hx' hy' (fun hxy => hne (congrArg Option.some hxy)) hadj'

private theorem isIndepSet_introVertex_take {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k)
    (I₀ : Finset (ITDVert t)) :
    (itdGraph (.introVertex u t)).IsIndepSet
        ((insert (noneIntroVert u t) (I₀.map (someIntroVert u t)) :
          Finset (ITDVert (.introVertex u t))) : Set (ITDVert (.introVertex u t))) ↔
      (itdGraph t).IsIndepSet (I₀ : Set (ITDVert t)) := by
  refine ⟨fun h x hx y hy hne hadj =>
    h (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hx)))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hy)))
      (fun hs => hne (Option.some.inj hs))
      ((itdGraph_introVertex_adj u t _ _).mpr ⟨x, y, rfl, rfl, hadj⟩),
    fun h a ha b hb hne hadj => ?_⟩
  rcases (itdGraph_introVertex_adj u t a b).mp hadj with ⟨x, y, rfl, rfl, hadj'⟩
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with ha0 | ha1
  · exact False.elim (Option.some_ne_none x ha0)
  · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with hb0 | hb1
    · exact False.elim (Option.some_ne_none y hb0)
    · rcases Finset.mem_map.mp ha1 with ⟨x', hx', hsome₁⟩
      rcases Finset.mem_map.mp hb1 with ⟨y', hy', hsome₂⟩
      cases Option.some.inj hsome₁; cases Option.some.inj hsome₂
      exact h hx' hy' (fun hxy => hne (congrArg Option.some hxy)) hadj'

private theorem activeTrace_forgetVertex {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k)
    (I : Finset (ITDVert t)) :
    activeTrace (.forgetVertex u t) I = (activeTrace t I).erase u := by
  ext v
  rw [mem_activeTrace_iff (.forgetVertex u t) I, Finset.mem_erase, mem_activeTrace_iff t I]
  by_cases hvu : v = u
  · subst hvu; simp [labelMap_forgetVertex]
  · simp only [labelMap_forgetVertex, hvu, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    exact Iff.rfl

private theorem activeTrace_introEdge {k : ℕ} (u v : Fin (k + 1)) (t : ITDTerm k)
    (I : Finset (ITDVert t)) :
    activeTrace (.introEdge u v t) I = activeTrace t I := by
  ext w
  rw [mem_activeTrace_iff (.introEdge u v t) I, mem_activeTrace_iff t I]
  simp only [labelMap_introEdge]
  exact Iff.rfl

private theorem isIndepSet_introEdge_iff {k : ℕ} {u v : Fin (k + 1)} {t : ITDTerm k}
    (hu : u ∈ activeBag t) (hv : v ∈ activeBag t) (hne : u ≠ v)
    (I : Finset (ITDVert t)) :
    (itdGraph (.introEdge u v t)).IsIndepSet (I : Set (ITDVert t)) ↔
      (itdGraph t).IsIndepSet (I : Set (ITDVert t)) ∧
        ¬(u ∈ activeTrace t I ∧ v ∈ activeTrace t I) := by
  rcases Option.isSome_iff_exists.mp ((isSome_labelMap_iff t u).mpr hu) with ⟨xu, hxu⟩
  rcases Option.isSome_iff_exists.mp ((isSome_labelMap_iff t v).mpr hv) with ⟨xv, hxv⟩
  have hxne : xu ≠ xv := fun h => hne (labelMap_injective t hxu (h ▸ hxv))
  have hmem_u : u ∈ activeTrace t I ↔ xu ∈ I := by
    simp only [mem_activeTrace_iff, hxu, Option.some.injEq]
    exact ⟨fun ⟨x, hx, hEq⟩ => hEq ▸ hx, fun h => ⟨xu, h, rfl⟩⟩
  have hmem_v : v ∈ activeTrace t I ↔ xv ∈ I := by
    simp only [mem_activeTrace_iff, hxv, Option.some.injEq]
    exact ⟨fun ⟨x, hx, hEq⟩ => hEq ▸ hx, fun h => ⟨xv, h, rfl⟩⟩
  rw [hmem_u, hmem_v]
  constructor
  · intro hI
    refine ⟨fun a ha b hb hab hadj =>
      hI ha hb hab ((itdGraph_introEdge_adj u v t a b).mpr (Or.inl hadj)), ?_⟩
    rintro ⟨hxuI, hxvI⟩
    exact hI hxuI hxvI hxne
      ((itdGraph_introEdge_adj u v t xu xv).mpr
        (Or.inr ⟨xu, xv, hxu, hxv, hxne, Or.inl ⟨rfl, rfl⟩⟩))
  · rintro ⟨hI, hnot⟩ a ha b hb hab hadj
    rcases (itdGraph_introEdge_adj u v t a b).mp hadj with
      hadj' | ⟨x, y, hx, hy, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hI ha hb hab hadj'
    · have h1 : a = xu := Option.some.inj (hx.symm.trans hxu)
      have h2 : b = xv := Option.some.inj (hy.symm.trans hxv)
      exact hnot ⟨h1 ▸ ha, h2 ▸ hb⟩
    · have h1 : b = xu := Option.some.inj (hx.symm.trans hxu)
      have h2 : a = xv := Option.some.inj (hy.symm.trans hxv)
      exact hnot ⟨h1 ▸ hb, h2 ▸ ha⟩

private theorem join_pullback_exact {k : ℕ} {t₁ t₂ : ITDTerm k}
    {I₁ : Finset (ITDVert t₁)} {I₂ : Finset (ITDVert t₂)}
    (htrace : activeTrace t₁ I₁ = activeTrace t₂ I₂) :
    let I := I₁.image (inlJoin t₁ t₂) ∪ I₂.image (inrJoin t₁ t₂)
    (∀ x : ITDVert t₁, inlJoin t₁ t₂ x ∈ I ↔ x ∈ I₁) ∧
      (∀ y : ITDVert t₂, inrJoin t₁ t₂ y ∈ I ↔ y ∈ I₂) := by
  dsimp only
  refine ⟨fun x => ⟨?_, fun hx => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)⟩,
    fun y => ⟨?_, fun hy => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)⟩⟩
  · intro hx
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · rcases Finset.mem_image.mp hx₁ with ⟨x', hx', hEq⟩
      exact inlJoin_injective t₁ t₂ hEq ▸ hx'
    · rcases Finset.mem_image.mp hx₂ with ⟨y, hy, hEq⟩
      rcases (inlJoin_eq_inrJoin_iff t₁ t₂ x y).mp hEq.symm with ⟨u, hlu₁, hlu₂⟩
      have hu₂ : u ∈ activeTrace t₂ I₂ := (mem_activeTrace_iff t₂ I₂ u).mpr ⟨y, hy, hlu₂⟩
      rw [← htrace, mem_activeTrace_iff] at hu₂
      rcases hu₂ with ⟨x', hx', hlu₁'⟩
      have hxx' : x = x' := Option.some.inj (hlu₁.symm.trans hlu₁')
      exact hxx' ▸ hx'
  · intro hy
    rcases Finset.mem_union.mp hy with hy₁ | hy₂
    · rcases Finset.mem_image.mp hy₁ with ⟨x, hx, hEq⟩
      rcases (inlJoin_eq_inrJoin_iff t₁ t₂ x y).mp hEq with ⟨u, hlu₁, hlu₂⟩
      have hu₁ : u ∈ activeTrace t₁ I₁ := (mem_activeTrace_iff t₁ I₁ u).mpr ⟨x, hx, hlu₁⟩
      rw [htrace, mem_activeTrace_iff] at hu₁
      rcases hu₁ with ⟨y', hy', hlu₂'⟩
      have hyy' : y = y' := Option.some.inj (hlu₂.symm.trans hlu₂')
      exact hyy' ▸ hy'
    · rcases Finset.mem_image.mp hy₂ with ⟨y', hy', hEq⟩
      exact inrJoin_injective t₁ t₂ hEq ▸ hy'

private theorem join_decomp_props {k : ℕ} {t₁ t₂ : ITDTerm k}
    (hbag : activeBag t₁ = activeBag t₂) (I : Finset (ITDVert (.join t₁ t₂))) :
    let I₁ := Finset.univ.filter (fun x : ITDVert t₁ => inlJoin t₁ t₂ x ∈ I)
    let I₂ := Finset.univ.filter (fun y : ITDVert t₂ => inrJoin t₁ t₂ y ∈ I)
    activeTrace t₁ I₁ = activeTrace (.join t₁ t₂) I ∧
      activeTrace t₂ I₂ = activeTrace (.join t₁ t₂) I ∧
      I = I₁.image (inlJoin t₁ t₂) ∪ I₂.image (inrJoin t₁ t₂) ∧
      I.card = I₁.card + I₂.card - (activeTrace t₁ I₁).card := by
  intro I₁ I₂
  have htr₁ : activeTrace t₁ I₁ = activeTrace (.join t₁ t₂) I := by
    ext u
    simp only [mem_activeTrace_iff, labelMap_join_inl, Option.map_eq_some_iff, I₁,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hxI, hlu⟩ => ⟨inlJoin t₁ t₂ x, hxI, x, hlu, rfl⟩,
      fun ⟨z, hzI, x, hlu, hEq⟩ => ⟨x, hEq ▸ hzI, hlu⟩⟩
  have htr₂ : activeTrace t₂ I₂ = activeTrace (.join t₁ t₂) I := by
    ext u
    simp only [mem_activeTrace_iff, labelMap_join_inr t₁ t₂ hbag, Option.map_eq_some_iff, I₂,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, hyI, hlu⟩ => ⟨inrJoin t₁ t₂ y, hyI, y, hlu, rfl⟩,
      fun ⟨z, hzI, y, hlu, hEq⟩ => ⟨y, hEq ▸ hzI, hlu⟩⟩
  have hunion : I = I₁.image (inlJoin t₁ t₂) ∪ I₂.image (inrJoin t₁ t₂) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_image, I₁, I₂, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hz
      have hcov : z ∈ Set.range (inlJoin t₁ t₂) ∪ Set.range (inrJoin t₁ t₂) := by
        rw [range_inlJoin_union_range_inrJoin]
        trivial
      rcases hcov with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨x, hz, rfl⟩
      · exact Or.inr ⟨y, hz, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) <;> assumption
  have hinter :
      I₁.image (inlJoin t₁ t₂) ∩ I₂.image (inrJoin t₁ t₂) =
        (I₁.filter (fun x => ∃ u : Fin (k + 1), labelMap t₁ u = some x)).image
          (inlJoin t₁ t₂) := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨x, hx₁, rfl⟩, ⟨y, _, hEq⟩⟩
      rcases (inlJoin_eq_inrJoin_iff t₁ t₂ x y).mp hEq.symm with ⟨u, hlu₁, _⟩
      exact ⟨x, ⟨hx₁, u, hlu₁⟩, rfl⟩
    · rintro ⟨x, ⟨hx₁, u, hlu₁⟩, rfl⟩
      refine ⟨⟨x, hx₁, rfl⟩, ?_⟩
      have hu₁ : u ∈ activeBag t₁ := (isSome_labelMap_iff t₁ u).mp (by rw [hlu₁]; rfl)
      rcases Option.isSome_iff_exists.mp ((isSome_labelMap_iff t₂ u).mpr (hbag ▸ hu₁)) with
        ⟨y, hlu₂⟩
      have hxy : inlJoin t₁ t₂ x = inrJoin t₁ t₂ y :=
        (inlJoin_eq_inrJoin_iff t₁ t₂ x y).mpr ⟨u, hlu₁, hlu₂⟩
      have hxI : inlJoin t₁ t₂ x ∈ I := (Finset.mem_filter.mp hx₁).2
      have hy₂ : y ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy ▸ hxI⟩
      exact ⟨y, hy₂, hxy.symm⟩
  have hcard : I.card = I₁.card + I₂.card - (activeTrace t₁ I₁).card := by
    have hsum := Finset.card_union_add_card_inter
      (I₁.image (inlJoin t₁ t₂)) (I₂.image (inrJoin t₁ t₂))
    rw [← hunion, hinter,
      Finset.card_image_of_injective _ (inlJoin_injective t₁ t₂),
      Finset.card_image_of_injective _ (inrJoin_injective t₁ t₂),
      Finset.card_image_of_injective _ (inlJoin_injective t₁ t₂),
      ← card_activeTrace_eq_card_filter] at hsum
    omega
  exact ⟨htr₁, htr₂, hunion, hcard⟩

/-- **Exact Witness Characterization for Raw `IndependenceNumber`**: on every valid $k$-ITD
$\tau$, the unpruned DP-core `independenceNumberCoreRaw k` produces `w` at the root if and only if
there is an independent set $I \subseteq V(G(\tau))$ of cardinality `w.size` whose active-label
trace is `w.used`. -/
theorem mem_evalWitnesses_independenceNumberCoreRaw_iff {k : ℕ} {τ : ITDTerm k}
    (hτ : IsValidITD τ) (w : IndependentSetWitness k) :
    w ∈ evalWitnesses (independenceNumberCoreRaw k) τ ↔
      ∃ I : Finset (ITDVert τ),
        (itdGraph τ).IsIndepSet (I : Set (ITDVert τ)) ∧
          I.card = w.size ∧ activeTrace τ I = w.used := by
  induction τ generalizing w with
  | leaf =>
      simp only [evalWitnesses_leaf, independenceNumberCoreRaw_clean,
        independenceNumberCoreRaw_initializeLeaf, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨∅, isIndepSet_coe_empty _, rfl, activeTrace_empty _⟩
      · rintro ⟨I, _, hsz, htr⟩
        have hI : I = ∅ := Finset.eq_empty_of_forall_notMem (fun x => Empty.elim x)
        subst hI
        exact IndependentSetWitness.ext hsz.symm (htr.symm.trans (activeTrace_empty _))
  | introVertex u t ih =>
      rcases (isValidITD_introVertex_iff u t).mp hτ with ⟨hu, ht⟩
      simp only [evalWitnesses_introVertex, independenceNumberCoreRaw_clean, Finset.mem_biUnion,
        independenceNumberCoreRaw_introV, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨w₀, hw₀, hwEq | hwEq⟩
        · subst hwEq
          rcases (ih ht w).mp hw₀ with ⟨I₀, hI₀, hsz, htr⟩
          refine ⟨I₀.map (someIntroVert u t),
            (isIndepSet_introVertex_skip u t I₀).mpr hI₀, ?_, ?_⟩
          · rw [Finset.card_map, hsz]
          · rw [activeTrace_introVertex_skip hu I₀, htr]
        · subst hwEq
          rcases (ih ht w₀).mp hw₀ with ⟨I₀, hI₀, hsz, htr⟩
          refine ⟨insert (noneIntroVert u t) (I₀.map (someIntroVert u t)),
            (isIndepSet_introVertex_take u t I₀).mpr hI₀, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem (noneIntroVert_notMem_map u t I₀),
              Finset.card_map, hsz]
          · rw [activeTrace_introVertex_take u t I₀, htr]
      · rintro ⟨I, hI, hsz, htr⟩
        let I₀ : Finset (ITDVert t) := Finset.univ.filter (fun x => someIntroVert u t x ∈ I)
        by_cases hnone : noneIntroVert u t ∈ I
        · have hIeq : I = insert (noneIntroVert u t) (I₀.map (someIntroVert u t)) := by
            ext (a : Option (ITDVert t))
            cases a with
            | none =>
                change noneIntroVert u t ∈ I ↔
                  noneIntroVert u t ∈ insert (noneIntroVert u t) (I₀.map (someIntroVert u t))
                simp [hnone]
            | some x =>
                change someIntroVert u t x ∈ I ↔
                  someIntroVert u t x ∈ insert (noneIntroVert u t) (I₀.map (someIntroVert u t))
                have hne : someIntroVert u t x ≠ noneIntroVert u t := Option.some_ne_none x
                simp [hne, I₀]
          rw [hIeq] at hI hsz htr
          have hI₀ : (itdGraph t).IsIndepSet (I₀ : Set (ITDVert t)) :=
            (isIndepSet_introVertex_take u t I₀).mp hI
          refine ⟨⟨I₀.card, activeTrace t I₀⟩,
            (ih ht _).mpr ⟨I₀, hI₀, rfl, rfl⟩, Or.inr ?_⟩
          apply IndependentSetWitness.ext
          · rw [Finset.card_insert_of_notMem (noneIntroVert_notMem_map u t I₀),
              Finset.card_map] at hsz
            exact hsz.symm
          · rw [activeTrace_introVertex_take u t I₀] at htr
            exact htr.symm
        · have hIeq : I = I₀.map (someIntroVert u t) := by
            ext (a : Option (ITDVert t))
            cases a with
            | none =>
                change noneIntroVert u t ∈ I ↔ noneIntroVert u t ∈ I₀.map (someIntroVert u t)
                exact ⟨fun h => False.elim (hnone h),
                  fun h => False.elim (noneIntroVert_notMem_map u t I₀ h)⟩
            | some x =>
                change someIntroVert u t x ∈ I ↔ someIntroVert u t x ∈ I₀.map (someIntroVert u t)
                simp [I₀]
          rw [hIeq] at hI hsz htr
          have hI₀ : (itdGraph t).IsIndepSet (I₀ : Set (ITDVert t)) :=
            (isIndepSet_introVertex_skip u t I₀).mp hI
          refine ⟨⟨I₀.card, activeTrace t I₀⟩, (ih ht _).mpr ⟨I₀, hI₀, rfl, rfl⟩, Or.inl ?_⟩
          rw [Finset.card_map] at hsz; rw [activeTrace_introVertex_skip hu I₀] at htr
          exact IndependentSetWitness.ext hsz.symm htr.symm
  | forgetVertex u t ih =>
      rcases (isValidITD_forgetVertex_iff u t).mp hτ with ⟨_, ht⟩
      simp only [evalWitnesses_forgetVertex, independenceNumberCoreRaw_clean, Finset.mem_biUnion,
        independenceNumberCoreRaw_forgetV, Finset.mem_singleton]
      have hindep_eq : ∀ I : Finset (ITDVert t),
          (itdGraph (.forgetVertex u t)).IsIndepSet (I : Set (ITDVert t)) ↔
            (itdGraph t).IsIndepSet (I : Set (ITDVert t)) := fun I =>
        ⟨fun h a ha b hb hne hadj => h ha hb hne ((itdGraph_forgetVertex_adj u t a b).mpr hadj),
          fun h a ha b hb hne hadj => h ha hb hne ((itdGraph_forgetVertex_adj u t a b).mp hadj)⟩
      constructor
      · rintro ⟨w₀, hw₀, rfl⟩
        rcases (ih ht w₀).mp hw₀ with ⟨I, hI, hsz, htr⟩
        exact ⟨I, (hindep_eq I).mpr hI, hsz, by rw [activeTrace_forgetVertex, htr]⟩
      · rintro ⟨(I : Finset (ITDVert t)), hI, hsz, htr⟩
        refine ⟨⟨I.card, activeTrace t I⟩,
          (ih ht _).mpr ⟨I, (hindep_eq I).mp hI, rfl, rfl⟩, ?_⟩
        exact IndependentSetWitness.ext hsz.symm (by rw [← htr, activeTrace_forgetVertex])
  | introEdge u v t ih =>
      rcases (isValidITD_introEdge_iff u v t).mp hτ with ⟨hu, hv, hne, ht⟩
      simp only [evalWitnesses_introEdge, independenceNumberCoreRaw_clean, Finset.mem_biUnion,
        independenceNumberCoreRaw_introE]
      constructor
      · rintro ⟨w₀, hw₀, hw⟩
        by_cases huv : u ∈ w₀.used ∧ v ∈ w₀.used
        · simp [huv] at hw
        · simp only [huv, ↓reduceIte, Finset.mem_singleton] at hw; subst hw
          rcases (ih ht w).mp hw₀ with ⟨I, hI, hsz, htr⟩
          exact ⟨I, (isIndepSet_introEdge_iff hu hv hne I).mpr ⟨hI, htr ▸ huv⟩,
            hsz, by rw [activeTrace_introEdge, htr]⟩
      · rintro ⟨(I : Finset (ITDVert t)), hI, hsz, htr⟩
        rcases (isIndepSet_introEdge_iff hu hv hne I).mp hI with ⟨hIt, hnot⟩
        rw [activeTrace_introEdge] at htr; rw [htr] at hnot
        exact ⟨w, (ih ht w).mpr ⟨I, hIt, hsz, htr⟩, by simp [hnot]⟩
  | join t₁ t₂ ih₁ ih₂ =>
      rcases (isValidITD_join_iff t₁ t₂).mp hτ with ⟨hbag, ht₁, ht₂⟩
      simp only [evalWitnesses_join, independenceNumberCoreRaw_clean, Finset.mem_biUnion,
        independenceNumberCoreRaw_join]
      constructor
      · rintro ⟨w₁, hw₁, w₂, hw₂, hw⟩
        by_cases hused : w₁.used = w₂.used
        · simp only [hused, ↓reduceIte, Finset.mem_singleton] at hw; subst hw
          rcases (ih₁ ht₁ w₁).mp hw₁ with ⟨I₁, hI₁, hsz₁, htr₁⟩
          rcases (ih₂ ht₂ w₂).mp hw₂ with ⟨I₂, hI₂, hsz₂, htr₂⟩
          have htrace : activeTrace t₁ I₁ = activeTrace t₂ I₂ :=
            htr₁.trans (hused.trans htr₂.symm)
          let I : Finset (ITDVert (.join t₁ t₂)) :=
            I₁.image (inlJoin t₁ t₂) ∪ I₂.image (inrJoin t₁ t₂)
          rcases join_pullback_exact htrace with ⟨hp₁, hp₂⟩
          have hI₁_eq : Finset.univ.filter (fun x => inlJoin t₁ t₂ x ∈ I) = I₁ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp₁ x
          have hI₂_eq : Finset.univ.filter (fun y => inrJoin t₁ t₂ y ∈ I) = I₂ := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp₂ y
          rcases join_decomp_props hbag I with ⟨hdtr₁, _, _, hdcard⟩
          rw [hI₁_eq] at hdtr₁; rw [hI₁_eq, hI₂_eq] at hdcard
          refine ⟨I, ?_, by rw [hdcard, hsz₁, hsz₂, htr₁, hused],
            by rw [← hdtr₁, htr₁, hused]⟩
          intro a ha b hb hab hadj
          rcases (itdGraph_join_adj t₁ t₂ a b).mp hadj with
            ⟨x₁, y₁, rfl, rfl, hadj₁⟩ | ⟨x₂, y₂, rfl, rfl, hadj₂⟩
          · exact hI₁ ((hp₁ x₁).mp ha) ((hp₁ y₁).mp hb)
              (fun hxy => hab (congrArg (inlJoin t₁ t₂) hxy)) hadj₁
          · exact hI₂ ((hp₂ x₂).mp ha) ((hp₂ y₂).mp hb)
              (fun hxy => hab (congrArg (inrJoin t₁ t₂) hxy)) hadj₂
        · simp [hused] at hw
      · rintro ⟨I, hI, hsz, htr⟩
        let I₁ := Finset.univ.filter (fun x : ITDVert t₁ => inlJoin t₁ t₂ x ∈ I)
        let I₂ := Finset.univ.filter (fun y : ITDVert t₂ => inrJoin t₁ t₂ y ∈ I)
        rcases join_decomp_props hbag I with ⟨htr₁, htr₂, _, hcard⟩
        have hI₁ : (itdGraph t₁).IsIndepSet (I₁ : Set (ITDVert t₁)) := fun x hx y hy hxy hadj =>
          hI (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
            ((inlJoin_injective t₁ t₂).ne hxy)
            ((itdGraph_join_adj t₁ t₂ _ _).mpr (Or.inl ⟨x, y, rfl, rfl, hadj⟩))
        have hI₂ : (itdGraph t₂).IsIndepSet (I₂ : Set (ITDVert t₂)) := fun x hx y hy hxy hadj =>
          hI (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
            ((inrJoin_injective t₁ t₂).ne hxy)
            ((itdGraph_join_adj t₁ t₂ _ _).mpr (Or.inr ⟨x, y, rfl, rfl, hadj⟩))
        refine ⟨⟨I₁.card, activeTrace t₁ I₁⟩, (ih₁ ht₁ _).mpr ⟨I₁, hI₁, rfl, rfl⟩,
          ⟨I₂.card, activeTrace t₂ I₂⟩, (ih₂ ht₂ _).mpr ⟨I₂, hI₂, rfl, rfl⟩, ?_⟩
        have hused : activeTrace t₁ I₁ = activeTrace t₂ I₂ := htr₁.trans htr₂.symm
        simp only [hused, ↓reduceIte, Finset.mem_singleton]
        exact IndependentSetWitness.ext (by rw [← hsz, hcard, hused]) (by rw [← htr, htr₂])

private def WitnessDominatedBy {k : ℕ} (A B : Finset (IndependentSetWitness k)) : Prop :=
  ∀ w ∈ A, ∃ w' ∈ B, w'.used = w.used ∧ w.size ≤ w'.size

private theorem witnessDominatedBy_of_subset {k : ℕ}
    {A B : Finset (IndependentSetWitness k)} (h : A ⊆ B) :
    WitnessDominatedBy A B :=
  fun w hw => ⟨w, h hw, rfl, le_rfl⟩

private theorem cleanIndepWitnesses_eq_of_mutual_dom {k : ℕ}
    {A B : Finset (IndependentSetWitness k)}
    (hAB : WitnessDominatedBy A B) (hBA : WitnessDominatedBy B A) :
    cleanIndepWitnesses A = cleanIndepWitnesses B := by
  have hsub : ∀ {X Y : Finset (IndependentSetWitness k)},
      WitnessDominatedBy X Y → WitnessDominatedBy Y X →
        cleanIndepWitnesses X ⊆ cleanIndepWitnesses Y := by
    intro X Y hXY hYX w hw
    rcases mem_cleanIndepWitnesses_iff.mp hw with ⟨hwX, hmaxX⟩
    rcases hXY w hwX with ⟨w₁, hw₁Y, hu₁, hle₁⟩
    rcases hYX w₁ hw₁Y with ⟨w₂, hw₂X, hu₂, hle₂⟩
    have hle₃ : w₂.size ≤ w.size := hmaxX w₂ hw₂X (hu₂.trans hu₁)
    have hww₁ : w₁ = w := IndependentSetWitness.ext (by omega) hu₁
    subst hww₁
    refine mem_cleanIndepWitnesses_iff.mpr ⟨hw₁Y, fun y hyY hyu => ?_⟩
    rcases hYX y hyY with ⟨x, hxX, hxu, hyx⟩
    exact hyx.trans (hmaxX x hxX (hxu.trans hyu))
  exact Finset.Subset.antisymm (hsub hAB hBA) (hsub hBA hAB)

private theorem dom_biUnion_mono {k : ℕ} {A B : Finset (IndependentSetWitness k)}
    (hAB : WitnessDominatedBy A B)
    {f : IndependentSetWitness k → Finset (IndependentSetWitness k)}
    (hf : ∀ {w w' : IndependentSetWitness k},
      w'.used = w.used → w.size ≤ w'.size → WitnessDominatedBy (f w) (f w')) :
    WitnessDominatedBy (A.biUnion f) (B.biUnion f) := by
  intro z hz
  rcases Finset.mem_biUnion.mp hz with ⟨w, hwA, hzf⟩
  rcases hAB w hwA with ⟨w', hw'B, hu, hle⟩
  rcases hf hu hle z hzf with ⟨z', hz'f, hzu, hzle⟩
  exact ⟨z', Finset.mem_biUnion.mpr ⟨w', hw'B, hz'f⟩, hzu, hzle⟩

/-- **Dominance-Pruning Equivalence**: at every node of any instruction tree $\tau$, bottom-up
evaluation of `independenceNumberCore k` produces `cleanIndepWitnesses` applied to the unpruned
witness set of `independenceNumberCoreRaw k`. -/
theorem evalWitnesses_independenceNumberCore_eq_clean {k : ℕ} (τ : ITDTerm k) :
    evalWitnesses (independenceNumberCore k) τ =
      cleanIndepWitnesses (evalWitnesses (independenceNumberCoreRaw k) τ) := by
  induction τ with
  | leaf => rfl
  | introVertex u t ih =>
      simp only [evalWitnesses_introVertex, independenceNumberCore_clean,
        independenceNumberCoreRaw_clean, ih]
      have hmono : ∀ {w w' : IndependentSetWitness k},
          w'.used = w.used → w.size ≤ w'.size →
            WitnessDominatedBy ((independenceNumberCore k).introV u (activeBag t) w)
              ((independenceNumberCore k).introV u (activeBag t) w') := by
        intro w w' hu hle z hz
        simp only [independenceNumberCore_introV, Finset.mem_insert,
          Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl
        · exact ⟨w', Or.inl rfl, hu, hle⟩
        · exact ⟨⟨w'.size + 1, insert u w'.used⟩, Or.inr rfl,
            by simp [hu], Nat.add_le_add_right hle 1⟩
      exact cleanIndepWitnesses_eq_of_mutual_dom
        (dom_biUnion_mono (witnessDominatedBy_of_subset (cleanIndepWitnesses_subset _)) hmono)
        (dom_biUnion_mono exists_ge_mem_cleanIndepWitnesses hmono)
  | forgetVertex u t ih =>
      simp only [evalWitnesses_forgetVertex, independenceNumberCore_clean,
        independenceNumberCoreRaw_clean, ih]
      have hmono : ∀ {w w' : IndependentSetWitness k},
          w'.used = w.used → w.size ≤ w'.size →
            WitnessDominatedBy ((independenceNumberCore k).forgetV u (activeBag t) w)
              ((independenceNumberCore k).forgetV u (activeBag t) w') := by
        intro w w' hu hle z hz
        simp only [independenceNumberCore_forgetV, Finset.mem_singleton] at hz ⊢
        subst hz; exact ⟨⟨w'.size, w'.used.erase u⟩, rfl, by simp [hu], hle⟩
      exact cleanIndepWitnesses_eq_of_mutual_dom
        (dom_biUnion_mono (witnessDominatedBy_of_subset (cleanIndepWitnesses_subset _)) hmono)
        (dom_biUnion_mono exists_ge_mem_cleanIndepWitnesses hmono)
  | introEdge u v t ih =>
      simp only [evalWitnesses_introEdge, independenceNumberCore_clean,
        independenceNumberCoreRaw_clean, ih]
      have hmono : ∀ {w w' : IndependentSetWitness k},
          w'.used = w.used → w.size ≤ w'.size →
            WitnessDominatedBy ((independenceNumberCore k).introE u v (activeBag t) w)
              ((independenceNumberCore k).introE u v (activeBag t) w') := by
        intro w w' hu hle z hz
        simp only [independenceNumberCore_introE] at hz ⊢
        by_cases huv : u ∈ w.used ∧ v ∈ w.used
        · simp [huv] at hz
        · have huv' : ¬(u ∈ w'.used ∧ v ∈ w'.used) := by rwa [hu]
          simp only [huv, ↓reduceIte, Finset.mem_singleton] at hz; subst hz
          simp only [huv', ↓reduceIte, Finset.mem_singleton]
          exact ⟨w', rfl, hu, hle⟩
      exact cleanIndepWitnesses_eq_of_mutual_dom
        (dom_biUnion_mono (witnessDominatedBy_of_subset (cleanIndepWitnesses_subset _)) hmono)
        (dom_biUnion_mono exists_ge_mem_cleanIndepWitnesses hmono)
  | join t₁ t₂ ih₁ ih₂ =>
      simp only [evalWitnesses_join, independenceNumberCore_clean,
        independenceNumberCoreRaw_clean, ih₁, ih₂]
      let R₁ := evalWitnesses (independenceNumberCoreRaw k) t₁
      let R₂ := evalWitnesses (independenceNumberCoreRaw k) t₂
      have hjoin_mono : ∀ {a₁ a₁' a₂ a₂' : IndependentSetWitness k},
          a₁'.used = a₁.used → a₁.size ≤ a₁'.size →
          a₂'.used = a₂.used → a₂.size ≤ a₂'.size →
            WitnessDominatedBy ((independenceNumberCore k).join (activeBag t₁) a₁ a₂)
              ((independenceNumberCore k).join (activeBag t₁) a₁' a₂') := by
        intro a₁ a₁' a₂ a₂' hu₁ hle₁ hu₂ hle₂ z hz
        simp only [independenceNumberCore_join] at hz ⊢
        by_cases h12 : a₁.used = a₂.used
        · have h12' : a₁'.used = a₂'.used := hu₁.trans (h12.trans hu₂.symm)
          rw [ite_eq_left_iff.mpr (fun h => False.elim (h h12)), Finset.mem_singleton] at hz
          subst hz
          rw [ite_eq_left_iff.mpr (fun h => False.elim (h h12'))]
          refine ⟨_, Finset.mem_singleton_self _, hu₁, ?_⟩
          dsimp only; rw [hu₁]
          exact Nat.sub_le_sub_right (Nat.add_le_add hle₁ hle₂) _
        · simp [h12] at hz
      refine cleanIndepWitnesses_eq_of_mutual_dom (witnessDominatedBy_of_subset ?_) ?_
      · intro z hz
        simp only [Finset.mem_biUnion] at hz ⊢
        rcases hz with ⟨w₁, hw₁, w₂, hw₂, hz⟩
        exact ⟨w₁, cleanIndepWitnesses_subset R₁ hw₁,
          w₂, cleanIndepWitnesses_subset R₂ hw₂, hz⟩
      · intro z hz
        simp only [Finset.mem_biUnion] at hz ⊢
        rcases hz with ⟨w₁, hw₁, w₂, hw₂, hz⟩
        rcases exists_ge_mem_cleanIndepWitnesses w₁ hw₁ with ⟨w₁', hw₁', hu₁, hle₁⟩
        rcases exists_ge_mem_cleanIndepWitnesses w₂ hw₂ with ⟨w₂', hw₂', hu₂, hle₂⟩
        rcases hjoin_mono hu₁ hle₁ hu₂ hle₂ z hz with ⟨z', hz', hzu, hzle⟩
        exact ⟨z', ⟨w₁', hw₁', w₂', hw₂', hz'⟩, hzu, hzle⟩

theorem evalWitnesses_independenceNumberCore_subset_raw {k : ℕ} (τ : ITDTerm k) :
    evalWitnesses (independenceNumberCore k) τ ⊆
      evalWitnesses (independenceNumberCoreRaw k) τ := by
  rw [evalWitnesses_independenceNumberCore_eq_clean]
  exact cleanIndepWitnesses_subset _

theorem exists_ge_mem_evalWitnesses_independenceNumberCore {k : ℕ} (τ : ITDTerm k) :
    ∀ w ∈ evalWitnesses (independenceNumberCoreRaw k) τ,
      ∃ w' ∈ evalWitnesses (independenceNumberCore k) τ,
        w'.used = w.used ∧ w.size ≤ w'.size := by
  rw [evalWitnesses_independenceNumberCore_eq_clean]
  exact exists_ge_mem_cleanIndepWitnesses

/-- Every witness reachable at a valid $k$-ITD under `independenceNumberCoreRaw k` has its active
trace contained in `activeBag τ` and satisfies `w.used.card ≤ w.size` (so the `ℕ` subtraction
`w₁.size + w₂.size - w₁.used.card` in `join` never truncates at zero on reachable witnesses). -/
theorem used_card_le_size_of_mem_evalWitnesses_raw {k : ℕ} {τ : ITDTerm k}
    (hτ : IsValidITD τ) {w : IndependentSetWitness k}
    (hw : w ∈ evalWitnesses (independenceNumberCoreRaw k) τ) :
    w.used ⊆ activeBag τ ∧ w.used.card ≤ w.size := by
  rcases (mem_evalWitnesses_independenceNumberCoreRaw_iff hτ w).mp hw with ⟨I, _, hsz, htr⟩
  exact ⟨htr ▸ activeTrace_subset_activeBag τ I, htr ▸ hsz ▸ card_activeTrace_le τ I⟩

/-- Every witness reachable at a valid $k$-ITD under `independenceNumberCore k` has its active
trace contained in `activeBag τ` and satisfies `w.used.card ≤ w.size`. -/
theorem used_card_le_size_of_mem_evalWitnesses {k : ℕ} {τ : ITDTerm k}
    (hτ : IsValidITD τ) {w : IndependentSetWitness k}
    (hw : w ∈ evalWitnesses (independenceNumberCore k) τ) :
    w.used ⊆ activeBag τ ∧ w.used.card ≤ w.size :=
  used_card_le_size_of_mem_evalWitnesses_raw hτ
    (evalWitnesses_independenceNumberCore_subset_raw τ hw)

/-! ### 4. Soundness, Completeness, State-Space Bounds, and Invariance -/

/-- Both `independenceNumberCore` and `independenceNumberCoreRaw` accept the same instruction
trees. -/
theorem accepts_independenceNumberCore_iff_raw {k : ℕ} (τ : ITDTerm k) :
    accepts (independenceNumberCore k) τ ↔ accepts (independenceNumberCoreRaw k) τ := by
  rw [accepts_iff, accepts_iff, finalWitnesses_independenceNumberCore,
    finalWitnesses_independenceNumberCoreRaw]
  exact ⟨fun ⟨w, hw⟩ => ⟨w, evalWitnesses_independenceNumberCore_subset_raw τ hw⟩,
    fun ⟨w, hw⟩ =>
      let ⟨w', hw', _, _⟩ := exists_ge_mem_evalWitnesses_independenceNumberCore τ w hw
      ⟨w', hw'⟩⟩

/-- Dominance pruning preserves the root numerical invariant `evalInv` on every instruction
tree. -/
theorem evalInv_independenceNumberCore_eq_raw {k : ℕ} (τ : ITDTerm k) :
    evalInv (independenceNumberCore k) τ = evalInv (independenceNumberCoreRaw k) τ := by
  by_cases hacc : accepts (independenceNumberCoreRaw k) τ
  · have hacc_c : accepts (independenceNumberCore k) τ :=
      (accepts_independenceNumberCore_iff_raw τ).mpr hacc
    apply le_antisymm
    · rcases exists_mem_finalWitnesses_evalInv_eq_of_max
        (independenceNumberCore_coreType k) (accepts_iff _ _ |>.mp hacc_c) with ⟨w, hw, hEq⟩
      rw [hEq, independenceNumberCore_inv]
      rw [finalWitnesses_independenceNumberCore] at hw
      have hw_raw : w ∈ finalWitnesses (independenceNumberCoreRaw k) τ := by
        rw [finalWitnesses_independenceNumberCoreRaw]
        exact evalWitnesses_independenceNumberCore_subset_raw τ hw
      simpa using inv_le_evalInv_of_max (independenceNumberCoreRaw_coreType k) hw_raw
    · rcases exists_mem_finalWitnesses_evalInv_eq_of_max
        (independenceNumberCoreRaw_coreType k) (accepts_iff _ _ |>.mp hacc) with ⟨w, hw, hEq⟩
      rw [hEq, independenceNumberCoreRaw_inv]
      rw [finalWitnesses_independenceNumberCoreRaw] at hw
      rcases exists_ge_mem_evalWitnesses_independenceNumberCore τ w hw with ⟨w', hw', _, hle⟩
      have hw'_fin : w' ∈ finalWitnesses (independenceNumberCore k) τ := by
        rwa [finalWitnesses_independenceNumberCore]
      have hle' : (w.size : ℤ) ≤ (w'.size : ℤ) := Int.ofNat_le.mpr hle
      have hle'' : (w'.size : ℤ) ≤ evalInv (independenceNumberCore k) τ := by
        simpa using inv_le_evalInv_of_max (independenceNumberCore_coreType k) hw'_fin
      exact hle'.trans hle''
  · have hacc_c : ¬accepts (independenceNumberCore k) τ :=
      mt (accepts_independenceNumberCore_iff_raw τ).mp hacc
    rw [evalInv_eq_zero_of_max_of_not_accepts (independenceNumberCore_coreType k) hacc_c,
      evalInv_eq_zero_of_max_of_not_accepts (independenceNumberCoreRaw_coreType k) hacc]

/-- On every valid $k$-ITD $\tau$, `independenceNumberCoreRaw k` accepts $\tau$ (witnessed at
least by the empty independent set). -/
theorem accepts_independenceNumberCoreRaw {k : ℕ} {τ : ITDTerm k} (hτ : IsValidITD τ) :
    accepts (independenceNumberCoreRaw k) τ := by
  rw [accepts_iff, finalWitnesses_independenceNumberCoreRaw]
  refine ⟨⟨0, ∅⟩, (mem_evalWitnesses_independenceNumberCoreRaw_iff hτ ⟨0, ∅⟩).mpr ?_⟩
  exact ⟨∅, isIndepSet_coe_empty _, rfl, activeTrace_empty τ⟩

/-- On every valid $k$-ITD $\tau$, `independenceNumberCore k` accepts $\tau$. -/
theorem accepts_independenceNumberCore {k : ℕ} {τ : ITDTerm k} (hτ : IsValidITD τ) :
    accepts (independenceNumberCore k) τ :=
  (accepts_independenceNumberCore_iff_raw τ).mpr (accepts_independenceNumberCoreRaw hτ)

/-- **Soundness and Completeness (Raw Core)**: on every valid $k$-ITD $\tau$, the numerical
invariant computed by `independenceNumberCoreRaw k` equals the independence number
$\alpha(G(\tau))$. -/
theorem evalInv_independenceNumberCoreRaw_eq_indepNum {k : ℕ} {τ : ITDTerm k}
    (hτ : IsValidITD τ) :
    evalInv (independenceNumberCoreRaw k) τ = ((itdGraph τ).indepNum : ℤ) := by
  apply le_antisymm
  · rcases exists_mem_finalWitnesses_evalInv_eq_of_max
      (independenceNumberCoreRaw_coreType k)
      ((accepts_iff _ _).mp (accepts_independenceNumberCoreRaw hτ)) with ⟨w, hw, hEq⟩
    rw [hEq, independenceNumberCoreRaw_inv]
    rw [finalWitnesses_independenceNumberCoreRaw] at hw
    rcases (mem_evalWitnesses_independenceNumberCoreRaw_iff hτ w).mp hw with ⟨I, hI, hsz, _⟩
    exact Int.ofNat_le.mpr (hsz ▸ hI.card_le_indepNum)
  · rcases (itdGraph τ).exists_isNIndepSet_indepNum with ⟨I, hNI⟩
    let w : IndependentSetWitness k := ⟨I.card, activeTrace τ I⟩
    have hw : w ∈ finalWitnesses (independenceNumberCoreRaw k) τ := by
      rw [finalWitnesses_independenceNumberCoreRaw]
      exact (mem_evalWitnesses_independenceNumberCoreRaw_iff hτ w).mpr
        ⟨I, hNI.isIndepSet, rfl, rfl⟩
    have hle := inv_le_evalInv_of_max (independenceNumberCoreRaw_coreType k) hw
    simpa [w, hNI.card_eq] using hle

/-- **Soundness and Completeness (Cleaned Core)**: on every valid $k$-ITD $\tau$, the numerical
invariant computed by `independenceNumberCore k` equals the independence number $\alpha(G(\tau))$.
-/
theorem evalInv_independenceNumberCore_eq_indepNum {k : ℕ} {τ : ITDTerm k}
    (hτ : IsValidITD τ) :
    evalInv (independenceNumberCore k) τ = ((itdGraph τ).indepNum : ℤ) := by
  rw [evalInv_independenceNumberCore_eq_raw, evalInv_independenceNumberCoreRaw_eq_indepNum hτ]

/-- On every valid $k$-ITD $\tau$, dominance pruning bounds the root witness-set size of
`independenceNumberCore k` by $2^{|B(\tau)|}$. -/
theorem card_evalWitnesses_independenceNumberCore_le_two_pow_activeBag {k : ℕ} {τ : ITDTerm k}
    (hτ : IsValidITD τ) :
    (evalWitnesses (independenceNumberCore k) τ).card ≤ 2 ^ (activeBag τ).card := by
  rw [evalWitnesses_independenceNumberCore_eq_clean]
  refine (card_cleanIndepWitnesses_le _).trans ?_
  have hsub : (evalWitnesses (independenceNumberCoreRaw k) τ).image IndependentSetWitness.used ⊆
      (activeBag τ).powerset := by
    intro U hU
    rcases Finset.mem_image.mp hU with ⟨w, hw, rfl⟩
    rcases (mem_evalWitnesses_independenceNumberCoreRaw_iff hτ w).mp hw with ⟨I, _, _, htr⟩
    exact Finset.mem_powerset.mpr (htr ▸ activeTrace_subset_activeBag τ I)
  simpa using Finset.card_le_card hsub

/-- On every valid $k$-ITD $\tau$, the root witness-set size of `independenceNumberCore k` is at
most $2^{k + 1}$. -/
theorem card_evalWitnesses_independenceNumberCore_le_two_pow {k : ℕ} {τ : ITDTerm k}
    (hτ : IsValidITD τ) :
    (evalWitnesses (independenceNumberCore k) τ).card ≤ 2 ^ (k + 1) :=
  (card_evalWitnesses_independenceNumberCore_le_two_pow_activeBag hτ).trans
    (Nat.pow_le_pow_right (by omega) (card_activeBag_le τ))

/-- Across all subtrees of a valid $k$-ITD $\tau$, the maximum witness-set size of
`independenceNumberCore k` never exceeds $2^{k + 1}$. -/
theorem maxWitnessSetSize_independenceNumberCore_le_two_pow {k : ℕ} {τ : ITDTerm k}
    (hτ : IsValidITD τ) :
    maxWitnessSetSize (independenceNumberCore k) τ ≤ 2 ^ (k + 1) := by
  induction τ with
  | leaf =>
      rw [maxWitnessSetSize_leaf]
      exact card_evalWitnesses_independenceNumberCore_le_two_pow isValidITD_leaf
  | introVertex u t ih =>
      rcases (isValidITD_introVertex_iff u t).mp hτ with ⟨_, ht⟩
      rw [maxWitnessSetSize_introVertex]
      exact max_le (card_evalWitnesses_independenceNumberCore_le_two_pow hτ) (ih ht)
  | forgetVertex u t ih =>
      rcases (isValidITD_forgetVertex_iff u t).mp hτ with ⟨_, ht⟩
      rw [maxWitnessSetSize_forgetVertex]
      exact max_le (card_evalWitnesses_independenceNumberCore_le_two_pow hτ) (ih ht)
  | introEdge u v t ih =>
      rcases (isValidITD_introEdge_iff u v t).mp hτ with ⟨_, _, _, ht⟩
      rw [maxWitnessSetSize_introEdge]
      exact max_le (card_evalWitnesses_independenceNumberCore_le_two_pow hτ) (ih ht)
  | join t₁ t₂ ih₁ ih₂ =>
      rcases (isValidITD_join_iff t₁ t₂).mp hτ with ⟨_, ht₁, ht₂⟩
      rw [maxWitnessSetSize_join]
      exact max_le (card_evalWitnesses_independenceNumberCore_le_two_pow hτ)
        (max_le (ih₁ ht₁) (ih₂ ht₂))

private theorem indepNum_le_of_iso {V W : Type*} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.indepNum ≤ H.indepNum := by
  rcases G.exists_isNIndepSet_indepNum with ⟨s, hs⟩
  let t : Finset W := s.map e.toEquiv.toEmbedding
  have ht : H.IsIndepSet (t : Set W) := by
    intro a ha b hb hab hadj
    rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨y, hy, rfl⟩
    exact hs.isIndepSet hx hy (fun hxy => hab (congrArg e hxy)) (e.map_rel_iff.mp hadj)
  have hcard : t.card = G.indepNum := by simpa [t] using hs.card_eq
  exact hcard ▸ ht.card_le_indepNum

private theorem indepNum_congr_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.indepNum = H.indepNum :=
  le_antisymm (indepNum_le_of_iso e) (indepNum_le_of_iso e.symm)

/-- `independenceNumberCoreRaw k` is decomposition-independent (graph-isomorphism invariant) over
valid $k$-ITDs. -/
theorem isIsoInvariant_independenceNumberCoreRaw (k : ℕ) :
    IsIsoInvariant (independenceNumberCoreRaw k) := by
  refine isIsoInvariant_of_accepts_all
    (fun _ hτ => accepts_independenceNumberCoreRaw hτ) ?_
  rintro τ₁ τ₂ h₁ h₂ ⟨e⟩
  rw [evalInv_independenceNumberCoreRaw_eq_indepNum h₁,
    evalInv_independenceNumberCoreRaw_eq_indepNum h₂, indepNum_congr_iso e]

/-- `independenceNumberCore k` is decomposition-independent (graph-isomorphism invariant) over
valid $k$-ITDs. -/
theorem isIsoInvariant_independenceNumberCore (k : ℕ) :
    IsIsoInvariant (independenceNumberCore k) := by
  refine isIsoInvariant_of_accepts_all
    (fun _ hτ => accepts_independenceNumberCore hτ) ?_
  rintro τ₁ τ₂ h₁ h₂ ⟨e⟩
  rw [evalInv_independenceNumberCore_eq_indepNum h₁,
    evalInv_independenceNumberCore_eq_indepNum h₂, indepNum_congr_iso e]

/-- `independenceNumberCoreRaw k` is relabel-equivariant with respect to
`IndependentSetWitness.relabel`. -/
theorem isRelabelEquivariant_independenceNumberCoreRaw (k : ℕ) :
    IsRelabelEquivariant (independenceNumberCoreRaw k) IndependentSetWitness.relabel where
  initializeLeaf_relabel σ := by simp
  introV_relabel σ u B w := by ext x; simp [Finset.map_insert]
  forgetV_relabel σ u B w := by ext x; simp
  introE_relabel σ u v B w := by
    simp only [independenceNumberCoreRaw_introE, IndependentSetWitness.used_relabel,
      Finset.mem_map_equiv, Equiv.symm_apply_apply]
    by_cases h : u ∈ w.used ∧ v ∈ w.used <;> simp [h]
  join_relabel σ B w₁ w₂ := by
    simp only [independenceNumberCoreRaw_join, IndependentSetWitness.used_relabel,
      IndependentSetWitness.size_relabel, Finset.map_inj, Finset.card_map]
    by_cases h : w₁.used = w₂.used <;> simp [h]
  clean_relabel _ _ := rfl
  isFinalWitness_relabel _ _ _ := rfl
  inv_relabel _ _ _ := rfl

/-- `independenceNumberCore k` is relabel-equivariant with respect to
`IndependentSetWitness.relabel`. -/
theorem isRelabelEquivariant_independenceNumberCore (k : ℕ) :
    IsRelabelEquivariant (independenceNumberCore k) IndependentSetWitness.relabel where
  initializeLeaf_relabel :=
    (isRelabelEquivariant_independenceNumberCoreRaw k).initializeLeaf_relabel
  introV_relabel := (isRelabelEquivariant_independenceNumberCoreRaw k).introV_relabel
  forgetV_relabel := (isRelabelEquivariant_independenceNumberCoreRaw k).forgetV_relabel
  introE_relabel := (isRelabelEquivariant_independenceNumberCoreRaw k).introE_relabel
  join_relabel := (isRelabelEquivariant_independenceNumberCoreRaw k).join_relabel
  clean_relabel := cleanIndepWitnesses_relabel
  isFinalWitness_relabel _ _ _ := rfl
  inv_relabel _ _ _ := rfl

/-! ### 5. Concrete Evaluation on the Diamond Graph -/

/-- The independence number of the 4-vertex diamond graph `SimpleGraph.diamondGraph` is `2`
(attained by `{0, 3}`). -/
theorem diamondGraph_indepNum : SimpleGraph.diamondGraph.indepNum = 2 := by
  have hmax : SimpleGraph.diamondGraph.IsMaximumIndepSet ({0, 3} : Finset (Fin 4)) := by
    refine ⟨by decide, ?_⟩
    decide
  have hcard : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
  rw [← SimpleGraph.maximumIndepSet_card_eq_indepNum _ hmax, hcard]

/-- `independenceNumberCore 2` accepts the 11-node diamond path decomposition `diamondIPD`. -/
theorem accepts_independenceNumberCore_diamondIPD :
    accepts (independenceNumberCore 2) diamondIPD :=
  accepts_independenceNumberCore isValidITD_diamondIPD

/-- On `diamondIPD`, `independenceNumberCore 2` reports invariant value `INV(x) = 2`. -/
theorem evalInv_independenceNumberCore_diamondIPD :
    evalInv (independenceNumberCore 2) diamondIPD = 2 := by
  rw [evalInv_independenceNumberCore_eq_indepNum isValidITD_diamondIPD,
    indepNum_congr_iso diamondIPDGraphIso, diamondGraph_indepNum]
  rfl

/-- Across all 11 instruction nodes of `diamondIPD`, the maximum cleaned witness-set size produced
by `independenceNumberCore 2` is `6`. -/
theorem maxWitnessSetSize_independenceNumberCore_diamondIPD :
    maxWitnessSetSize (independenceNumberCore 2) diamondIPD = 6 := by
  decide

/-- `independenceNumberCore 2` accepts the 16-node joined diamond tree decomposition
`diamondJoinITD`. -/
theorem accepts_independenceNumberCore_diamondJoinITD :
    accepts (independenceNumberCore 2) diamondJoinITD :=
  accepts_independenceNumberCore isValidITD_diamondJoinITD

/-- On `diamondJoinITD`, `independenceNumberCore 2` reports invariant value `INV(x) = 2`. -/
theorem evalInv_independenceNumberCore_diamondJoinITD :
    evalInv (independenceNumberCore 2) diamondJoinITD = 2 := by
  rw [evalInv_independenceNumberCore_eq_indepNum isValidITD_diamondJoinITD,
    indepNum_congr_iso diamondJoinITDGraphIso, diamondGraph_indepNum]
  rfl

/-- The property-file formula `INV(x) == 2` over a single DP-core variable `x : Unit`. -/
def diamondInvEqTwoFormula : PropFormula Unit :=
  .cmp .eq (.inv ()) (.const 2)

theorem diamondInvEqTwoFormula_def :
    diamondInvEqTwoFormula = .cmp .eq (.inv ()) (.const 2) := by rfl

/-- Evaluating `INV(x) == 2` with `x := IndependenceNumber()` on `diamondIPD` satisfies the
property formula. -/
theorem holdsOnITD_diamondInvEqTwoFormula_diamondIPD :
    diamondInvEqTwoFormula.HoldsOnITD (fun _ => independenceNumberCore 2) diamondIPD := by
  rw [PropFormula.holdsOnITD_iff, diamondInvEqTwoFormula_def, PropFormula.holds_cmp_iff,
    CmpOp.eval_eq, NumExpr.eval_inv, NumExpr.eval_const,
    evalInv_independenceNumberCore_diamondIPD]
  norm_num

/-- Evaluating `INV(x) == 2` with `x := IndependenceNumber()` on `diamondJoinITD` satisfies the
property formula. -/
theorem holdsOnITD_diamondInvEqTwoFormula_diamondJoinITD :
    diamondInvEqTwoFormula.HoldsOnITD (fun _ => independenceNumberCore 2) diamondJoinITD := by
  rw [PropFormula.holdsOnITD_iff, diamondInvEqTwoFormula_def, PropFormula.holds_cmp_iff,
    CmpOp.eval_eq, NumExpr.eval_inv, NumExpr.eval_const,
    evalInv_independenceNumberCore_diamondJoinITD]
  norm_num

end Papers.arxiv_2605_09732

end
