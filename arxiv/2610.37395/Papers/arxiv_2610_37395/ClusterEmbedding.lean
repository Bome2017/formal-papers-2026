module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weining Zhu, "Code uniqueness of 4-cell
   connected disjoint clusters in spatial chromatic model", arXiv:2610.37395 (v1),
   https://arxiv.org/abs/2610.37395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Papers.arxiv_2610_37395.Defs

/-!
# Embedding, Value-Lifting, and Support Alignment of Chromatic Clusters

Defines the canonical embedding of cellular permutations and clusters from `Fin n` into
`Fin (n + 6)` (fixing the six padding subcodes), value lifting along strictly monotone
embeddings `Fin k ↪o Fin m`, support-matching lemmas between order embeddings, and permutation-sum
threshold lemmas used for both 3-cc and 4-cc cluster classification and code uniqueness in
Weining Zhu, *"Code uniqueness of 4-cell connected disjoint clusters in spatial chromatic model"*
(`arXiv:2610.37395v1`).

## Main declarations

- `embedPermPlus6`, `embedClusterPlus6`, `embedClusterPlus6_isMCCCluster`,
  `embedClusterPlus6_disjoint_iff`, `embedClusterPlus6_code_eq_iff`:
  embedding cellular permutations and clusters from `Fin n` into `Fin (n + 6)` while preserving
  $m$-cc connectivity, disjointness, and chromatic code equality.
- `liftValuePerm`, `liftCluster`, `liftCluster_four_cells`:
  lifting `Fin k` permutations and cluster templates to `Fin m` along strictly monotone value
  embeddings.
- `exists_perm_matching_orderEmb`, `exists_perm_matching_cells`:
  aligning strictly monotone value embeddings and anchor cells across equal moved-value images.
- `sum_perm_ge_sum_range`, `forall_lt_of_sum_perm_eq`, `sum_perm_eq_of_forall_lt`:
  permutation lower-bound and prefix-invariance characterization on finite coordinate sets.

## Source correspondence

- `arXiv:2610.37395v1` (`SCM4CellCode.tex`):
  - Reduction of general transition intervals and bases to canonical finite models
    (Section 2.2 Property 3, lines 166--168; Section 3.1 Eq. (8), lines 331--335; Section 3.2
    Eq. (17), lines 437--465): `embedPermPlus6`, `embedClusterPlus6`, `liftValuePerm`,
    `liftCluster`, `exists_perm_matching_orderEmb`, `exists_perm_matching_cells`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37395

section EmbedPlus6

/-- Embeds a cellular permutation on `Fin n` into `Fin (n + 6)` by acting as `c` on `< n` and
fixing all indices `≥ n`. -/
def embedPermPlus6 {n : ℕ} (c : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 6)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr c 1)

/-- Unfolding lemma for `embedPermPlus6`. -/
lemma embedPermPlus6_def {n : ℕ} (c : Equiv.Perm (Fin n)) :
    embedPermPlus6 c = finSumFinEquiv.permCongr (Equiv.sumCongr c 1) :=
  rfl

/-- Evaluation of `embedPermPlus6 c` on indices `< n` (`Fin.castAdd 6 i`). -/
@[simp]
lemma embedPermPlus6_castAdd {n : ℕ} (c : Equiv.Perm (Fin n)) (i : Fin n) :
    embedPermPlus6 c (Fin.castAdd 6 i) = Fin.castAdd 6 (c i) := by
  rw [embedPermPlus6_def, ← finSumFinEquiv_apply_left, Equiv.permCongr_apply,
    Equiv.symm_apply_apply]
  simp

/-- Evaluation of `embedPermPlus6 c` on indices `≥ n` (`Fin.natAdd n q`). -/
@[simp]
lemma embedPermPlus6_natAdd {n : ℕ} (c : Equiv.Perm (Fin n)) (q : Fin 6) :
    embedPermPlus6 c (Fin.natAdd n q) = Fin.natAdd n q := by
  rw [embedPermPlus6_def, ← finSumFinEquiv_apply_right, Equiv.permCongr_apply,
    Equiv.symm_apply_apply]
  simp

/-- `embedPermPlus6` is injective. -/
lemma embedPermPlus6_injective {n : ℕ} : Function.Injective (@embedPermPlus6 n) := by
  intro c₁ c₂ h
  ext i
  have hi := congrArg (fun σ : Equiv.Perm (Fin (n + 6)) ↦ σ (Fin.castAdd 6 i)) h
  simp only [embedPermPlus6_castAdd] at hi
  exact congrArg Fin.val (Fin.castAdd_injective n 6 hi)

/-- `embedPermPlus6` intertwines `valueTransition` on `Fin n` with `Fin.castAdd 6`. -/
lemma embedPermPlus6_valueTransition {n : ℕ} (c : Equiv.Perm (Fin n)) (u v : Fin n) :
    embedPermPlus6 (valueTransition c u v) =
      valueTransition (embedPermPlus6 c) (Fin.castAdd 6 u) (Fin.castAdd 6 v) := by
  ext x
  refine Fin.addCases (fun i ↦ ?_) (fun q ↦ ?_) x
  · simp only [embedPermPlus6_castAdd, valueTransition_apply]
    by_cases hci : c i = u
    · subst hci; simp
    · by_cases hcj : c i = v
      · subst hcj; simp
      · have h1 : Fin.castAdd 6 (c i) ≠ Fin.castAdd 6 u :=
          fun h ↦ hci (Fin.castAdd_injective n 6 h)
        have h2 : Fin.castAdd 6 (c i) ≠ Fin.castAdd 6 v :=
          fun h ↦ hcj (Fin.castAdd_injective n 6 h)
        rw [Equiv.swap_apply_of_ne_of_ne hci hcj, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · simp only [embedPermPlus6_natAdd, valueTransition_apply]
    have h1 : Fin.natAdd n q ≠ Fin.castAdd 6 u := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h2 : Fin.natAdd n q ≠ Fin.castAdd 6 v := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- `embedPermPlus6` preserves and reflects cell adjacency in `scmGraph`. -/
lemma scmAdj_embedPermPlus6 {n : ℕ} (c₁ c₂ : Equiv.Perm (Fin n)) :
    scmAdj (embedPermPlus6 c₁) (embedPermPlus6 c₂) ↔ scmAdj c₁ c₂ := by
  constructor
  · rintro ⟨a, ha, heq⟩
    have ha_lt : a + 1 < n := by
      by_contra hge
      push Not at hge
      by_cases han : a < n
      · have ha1 : a + 1 = n := by omega
        have hval := congrArg (fun σ : Equiv.Perm (Fin (n + 6)) ↦ σ (Fin.natAdd n 0)) heq
        simp only [embedPermPlus6_natAdd, valueTransition_apply] at hval
        have hu : (⟨a, Nat.lt_of_succ_lt ha⟩ : Fin (n + 6)) = Fin.castAdd 6 ⟨a, han⟩ := rfl
        have hv : (⟨a + 1, ha⟩ : Fin (n + 6)) = Fin.natAdd n 0 := by ext; dsimp; omega
        rw [hu, hv, Equiv.swap_apply_right] at hval
        have := congrArg Fin.val hval
        dsimp at this
        omega
      · have hval := congrArg
          (fun σ : Equiv.Perm (Fin (n + 6)) ↦ σ (Fin.natAdd n ⟨a - n, by omega⟩)) heq
        simp only [embedPermPlus6_natAdd, valueTransition_apply] at hval
        have hu : (⟨a, Nat.lt_of_succ_lt ha⟩ : Fin (n + 6)) = Fin.natAdd n ⟨a - n, by omega⟩ := by
          ext; dsimp; omega
        rw [hu, Equiv.swap_apply_left] at hval
        have := congrArg Fin.val hval
        dsimp at this
        omega
    refine ⟨a, ha_lt, embedPermPlus6_injective ?_⟩
    rw [heq, embedPermPlus6_valueTransition]
    rfl
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a, by omega, ?_⟩
    rw [embedPermPlus6_valueTransition]
    rfl

/-- Embeds a cluster `z` on `Fin n` into `Fin (n + 6)` via `embedPermPlus6`. -/
def embedClusterPlus6 {n : ℕ} (z : Finset (Equiv.Perm (Fin n))) :
    Finset (Equiv.Perm (Fin (n + 6))) :=
  z.map ⟨embedPermPlus6, embedPermPlus6_injective⟩

/-- Unfolding lemma for `embedClusterPlus6`. -/
lemma embedClusterPlus6_def {n : ℕ} (z : Finset (Equiv.Perm (Fin n))) :
    embedClusterPlus6 z = z.map ⟨embedPermPlus6, embedPermPlus6_injective⟩ :=
  rfl

/-- `embedClusterPlus6` preserves and reflects `IsMCCCluster`. -/
theorem embedClusterPlus6_isMCCCluster {n m : ℕ} (z : Finset (Equiv.Perm (Fin n))) :
    IsMCCCluster m (embedClusterPlus6 z) ↔ IsMCCCluster m z := by
  simp only [isMCCCluster_def, embedClusterPlus6_def, Finset.card_map, and_congr_right_iff]
  intro _
  let fEmb : Equiv.Perm (Fin n) ↪ Equiv.Perm (Fin (n + 6)) :=
    ⟨embedPermPlus6, embedPermPlus6_injective⟩
  let e : (z : Set (Equiv.Perm (Fin n))) ≃
      ((z.map fEmb : Finset (Equiv.Perm (Fin (n + 6)))) : Set (Equiv.Perm (Fin (n + 6)))) :=
    { toFun := fun x ↦
        ⟨fEmb x.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
      invFun := fun y ↦
        ⟨Classical.choose (Finset.mem_map.mp (Finset.mem_coe.mp y.2)),
          (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_coe.mp y.2))).1⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        apply fEmb.injective
        exact (Classical.choose_spec (Finset.mem_map.mp
          (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)))).2
      right_inv := fun y ↦ Subtype.ext
        (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_coe.mp y.2))).2 }
  let iso : ((scmGraph n).induce (z : Set (Equiv.Perm (Fin n)))) ≃g
      ((scmGraph (n + 6)).induce
        ((z.map fEmb : Finset (Equiv.Perm (Fin (n + 6)))) : Set (Equiv.Perm (Fin (n + 6))))) :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        exact scmAdj_embedPermPlus6 x.1 y.1 }
  exact iso.connected_iff.symm

/-- `embedClusterPlus6` preserves and reflects disjointness of clusters. -/
theorem embedClusterPlus6_disjoint_iff {n : ℕ} (z₁ z₂ : Finset (Equiv.Perm (Fin n))) :
    Disjoint (embedClusterPlus6 z₁) (embedClusterPlus6 z₂) ↔ Disjoint z₁ z₂ := by
  simp [embedClusterPlus6_def, Finset.disjoint_map]

/-- Evaluation of `clusterCode (embedClusterPlus6 z)` at coordinates `< n`. -/
@[simp]
lemma clusterCode_embedClusterPlus6_castAdd {n : ℕ} (z : Finset (Equiv.Perm (Fin n))) (i : Fin n) :
    clusterCode (embedClusterPlus6 z) (Fin.castAdd 6 i) = clusterCode z i := by
  simp [embedClusterPlus6_def, clusterCode_def]

/-- Evaluation of `clusterCode (embedClusterPlus6 z)` at padding coordinates `≥ n`. -/
@[simp]
lemma clusterCode_embedClusterPlus6_natAdd {n : ℕ} (z : Finset (Equiv.Perm (Fin n))) (q : Fin 6) :
    clusterCode (embedClusterPlus6 z) (Fin.natAdd n q) = z.card * (n + q.val) := by
  simp [embedClusterPlus6_def, clusterCode_def]

/-- Equality of cluster codes after `embedClusterPlus6` is equivalent to equality of original
cluster codes together with equal cluster cardinalities. -/
theorem embedClusterPlus6_code_eq_iff {n : ℕ} (z₁ z₂ : Finset (Equiv.Perm (Fin n))) :
    clusterCode (embedClusterPlus6 z₁) = clusterCode (embedClusterPlus6 z₂) ↔
      clusterCode z₁ = clusterCode z₂ ∧ z₁.card = z₂.card := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      have hi := congrFun h (Fin.castAdd 6 i)
      simpa using hi
    · have h1 := congrFun h (Fin.natAdd n 1)
      simp only [clusterCode_embedClusterPlus6_natAdd, Fin.val_one'] at h1
      exact Nat.mul_right_cancel (Nat.succ_pos n) h1
  · rintro ⟨hcode, hcard⟩
    ext x
    refine Fin.addCases (fun i ↦ ?_) (fun q ↦ ?_) x
    · simp [congrFun hcode i]
    · simp [hcard]

end EmbedPlus6

section LiftValuePerm

/-- Lifts a permutation `π` on `Fin k` to `Fin m` along a strictly monotone value embedding
`v : Fin k ↪o Fin m`, acting as `v (π q)` on `v q` and as the identity outside `Set.range v`. -/
noncomputable def liftValuePerm {k m : ℕ} (v : Fin k ↪o Fin m) (π : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin m) :=
  Equiv.Perm.viaEmbeddingHom v.toEmbedding π

/-- Unfolding lemma for `liftValuePerm`. -/
lemma liftValuePerm_def {k m : ℕ} (v : Fin k ↪o Fin m) (π : Equiv.Perm (Fin k)) :
    liftValuePerm v π = Equiv.Perm.viaEmbeddingHom v.toEmbedding π :=
  rfl

/-- Evaluation of `liftValuePerm v π` on the range of `v`. -/
@[simp]
lemma liftValuePerm_apply {k m : ℕ} (v : Fin k ↪o Fin m) (π : Equiv.Perm (Fin k)) (q : Fin k) :
    liftValuePerm v π (v q) = v (π q) :=
  Equiv.Perm.viaEmbedding_apply π v.toEmbedding q

/-- Evaluation of `liftValuePerm v π` outside the range of `v`. -/
lemma liftValuePerm_apply_of_notMem {k m : ℕ} (v : Fin k ↪o Fin m) (π : Equiv.Perm (Fin k))
    {x : Fin m} (hx : x ∉ Set.range v) :
    liftValuePerm v π x = x :=
  Equiv.Perm.viaEmbedding_apply_of_notMem π v.toEmbedding x hx

/-- `liftValuePerm v` preserves `1`. -/
@[simp]
lemma liftValuePerm_one {k m : ℕ} (v : Fin k ↪o Fin m) :
    liftValuePerm v 1 = 1 :=
  map_one (Equiv.Perm.viaEmbeddingHom v.toEmbedding)

/-- `liftValuePerm v` preserves multiplication. -/
@[simp]
lemma liftValuePerm_mul {k m : ℕ} (v : Fin k ↪o Fin m) (π₁ π₂ : Equiv.Perm (Fin k)) :
    liftValuePerm v (π₁ * π₂) = liftValuePerm v π₁ * liftValuePerm v π₂ :=
  map_mul (Equiv.Perm.viaEmbeddingHom v.toEmbedding) π₁ π₂

/-- `liftValuePerm v` is injective. -/
lemma liftValuePerm_injective {k m : ℕ} (v : Fin k ↪o Fin m) :
    Function.Injective (liftValuePerm v) :=
  Equiv.Perm.viaEmbeddingHom_injective v.toEmbedding

/-- `liftValuePerm v` maps `Equiv.swap q₁ q₂` to `Equiv.swap (v q₁) (v q₂)`. -/
lemma liftValuePerm_swap {k m : ℕ} (v : Fin k ↪o Fin m) (q₁ q₂ : Fin k) :
    liftValuePerm v (Equiv.swap q₁ q₂) = Equiv.swap (v q₁) (v q₂) := by
  ext x
  by_cases hx : x ∈ Set.range v
  · rcases hx with ⟨q, rfl⟩
    rw [liftValuePerm_apply]
    by_cases h1 : q = q₁
    · subst h1; simp
    · by_cases h2 : q = q₂
      · subst h2; simp
      · have hv1 : v q ≠ v q₁ := fun h ↦ h1 (v.injective h)
        have hv2 : v q ≠ v q₂ := fun h ↦ h2 (v.injective h)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hv1 hv2]
  · rw [liftValuePerm_apply_of_notMem v _ hx]
    have hv1 : x ≠ v q₁ := fun h ↦ hx ⟨q₁, h.symm⟩
    have hv2 : x ≠ v q₂ := fun h ↦ hx ⟨q₂, h.symm⟩
    rw [Equiv.swap_apply_of_ne_of_ne hv1 hv2]

/-- `liftValuePerm v` intertwines `valueTransition` with `v`. -/
lemma liftValuePerm_valueTransition {k m : ℕ} (v : Fin k ↪o Fin m) (π : Equiv.Perm (Fin k))
    (q₁ q₂ : Fin k) :
    liftValuePerm v (valueTransition π q₁ q₂) =
      valueTransition (liftValuePerm v π) (v q₁) (v q₂) := by
  rw [valueTransition_def, liftValuePerm_mul, liftValuePerm_swap, valueTransition_def]

/-- `liftValuePerm v` composed on the right with a base cell `c₀` intertwines `valueTransition`. -/
lemma liftValuePerm_valueTransition_mul_right {k m : ℕ} (v : Fin k ↪o Fin m)
    (c₀ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin k)) (q₁ q₂ : Fin k) :
    liftValuePerm v (valueTransition π q₁ q₂) * c₀ =
      valueTransition (liftValuePerm v π * c₀) (v q₁) (v q₂) := by
  rw [liftValuePerm_valueTransition, valueTransition_mul_right]

/-- Lifts a template cluster `Z` on `Fin k` to `Fin m` anchored at base cell `c₀` along `v`. -/
noncomputable def liftCluster {k m : ℕ} (v : Fin k ↪o Fin m) (c₀ : Equiv.Perm (Fin m))
    (Z : Finset (Equiv.Perm (Fin k))) : Finset (Equiv.Perm (Fin m)) :=
  Z.map ⟨fun π ↦ liftValuePerm v π * c₀,
    fun _ _ h ↦ liftValuePerm_injective v (mul_right_cancel h)⟩

/-- Unfolding lemma for `liftCluster`. -/
lemma liftCluster_def {k m : ℕ} (v : Fin k ↪o Fin m) (c₀ : Equiv.Perm (Fin m))
    (Z : Finset (Equiv.Perm (Fin k))) :
    liftCluster v c₀ Z =
      Z.map ⟨fun π ↦ liftValuePerm v π * c₀,
        fun _ _ h ↦ liftValuePerm_injective v (mul_right_cancel h)⟩ :=
  rfl

/-- Expansion of `liftCluster` on a 3-cell template `{π₀, π₁, π₂}`. -/
lemma liftCluster_three_cells {k m : ℕ} (v : Fin k ↪o Fin m) (c₀ : Equiv.Perm (Fin m))
    (π₀ π₁ π₂ : Equiv.Perm (Fin k)) :
    liftCluster v c₀ {π₀, π₁, π₂} =
      {liftValuePerm v π₀ * c₀, liftValuePerm v π₁ * c₀, liftValuePerm v π₂ * c₀} := by
  simp only [liftCluster_def, Finset.map_insert, Finset.map_singleton]
  rfl

/-- Expansion of `liftCluster` on a 4-cell template `{π₀, π₁, π₂, π₃}`. -/
lemma liftCluster_four_cells {k m : ℕ} (v : Fin k ↪o Fin m) (c₀ : Equiv.Perm (Fin m))
    (π₀ π₁ π₂ π₃ : Equiv.Perm (Fin k)) :
    liftCluster v c₀ {π₀, π₁, π₂, π₃} =
      {liftValuePerm v π₀ * c₀, liftValuePerm v π₁ * c₀,
       liftValuePerm v π₂ * c₀, liftValuePerm v π₃ * c₀} := by
  simp only [liftCluster_def, Finset.map_insert, Finset.map_singleton]
  rfl

/-- `liftCluster v c₀` preserves and reflects disjointness of `Fin k` templates. -/
lemma liftCluster_disjoint_iff {k m : ℕ} (v : Fin k ↪o Fin m) (c₀ : Equiv.Perm (Fin m))
    (Z₁ Z₂ : Finset (Equiv.Perm (Fin k))) :
    Disjoint (liftCluster v c₀ Z₁) (liftCluster v c₀ Z₂) ↔ Disjoint Z₁ Z₂ := by
  simp [liftCluster_def, Finset.disjoint_map]

end LiftValuePerm

section SupportAlignment

/-- Strictly monotone embeddings `Fin k ↪o Fin m` with identical ranges are equal. -/
lemma orderEmb_eq_of_range_eq {k m : ℕ} (f₁ f₂ : Fin k ↪o Fin m)
    (hrange : Set.range f₁ = Set.range f₂) : f₁ = f₂ := by
  ext i
  suffices h : ∀ (n : ℕ) (hn : n < k), f₁ ⟨n, hn⟩ = f₂ ⟨n, hn⟩ from
    congrArg Fin.val (h i.val i.isLt)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    let idxN : Fin k := ⟨n, hn⟩
    have hmem1 : f₁ idxN ∈ Set.range f₂ := hrange ▸ Set.mem_range_self idxN
    rcases hmem1 with ⟨j, hj⟩
    have hmem2 : f₂ idxN ∈ Set.range f₁ := hrange.symm ▸ Set.mem_range_self idxN
    rcases hmem2 with ⟨l, hl⟩
    have hjn : n ≤ j.val := by
      by_contra hlt
      push Not at hlt
      have heq_j : f₁ j = f₂ j := ih j.val hlt j.isLt
      have hlt1 : f₁ j < f₁ idxN := f₁.lt_iff_lt.mpr (Fin.lt_def.mpr hlt)
      rw [heq_j, hj] at hlt1
      exact lt_irrefl _ hlt1
    have hln : n ≤ l.val := by
      by_contra hlt
      push Not at hlt
      have heq_l : f₁ l = f₂ l := ih l.val hlt l.isLt
      have hlt2 : f₂ l < f₂ idxN := f₂.lt_iff_lt.mpr (Fin.lt_def.mpr hlt)
      rw [← heq_l, hl] at hlt2
      exact lt_irrefl _ hlt2
    have hle1 : f₂ idxN ≤ f₂ j := f₂.le_iff_le.mpr (Fin.le_def.mpr hjn)
    have hle2 : f₁ idxN ≤ f₁ l := f₁.le_iff_le.mpr (Fin.le_def.mpr hln)
    rw [hj] at hle1
    rw [hl] at hle2
    exact le_antisymm hle2 hle1

/-- Constructs a permutation `φ` of `Fin k` aligning two strictly monotone embeddings
`v₁, v₂ : Fin k ↪o Fin m` on subsets `M₁, M₂` with identical images and `0 ∈ M₁, M₂`. -/
lemma exists_perm_matching_orderEmb {k m : ℕ} [NeZero k] (M₁ M₂ : Finset (Fin k))
    (v₁ v₂ : Fin k ↪o Fin m)
    (himg : v₁ '' (M₁ : Set (Fin k)) = v₂ '' (M₂ : Set (Fin k)))
    (h0₁ : (0 : Fin k) ∈ M₁) (h0₂ : (0 : Fin k) ∈ M₂) :
    ∃ φ : Equiv.Perm (Fin k),
      (∀ r : Fin k, r ∈ M₁ ↔ φ r ∈ M₂) ∧
      (∀ r ∈ M₁, v₂ (φ r) = v₁ r) ∧
      φ 0 = 0 := by
  have himg_fin : M₁.image v₁ = M₂.image v₂ := by
    ext x
    simp only [Finset.mem_image]
    have hx := Set.ext_iff.mp himg x
    simpa [Set.mem_image] using hx
  have hcard : M₁.card = M₂.card := by
    rw [← Finset.card_image_of_injective M₁ v₁.injective,
      ← Finset.card_image_of_injective M₂ v₂.injective, himg_fin]
  let c := M₁.card
  let e₁ : Fin c ≃o M₁ := M₁.orderIsoOfFin rfl
  let e₂ : Fin c ≃o M₂ := M₂.orderIsoOfFin hcard.symm
  let f₁ : Fin c ↪o Fin m := (M₁.orderEmbOfFin rfl).trans v₁
  let f₂ : Fin c ↪o Fin m := (M₂.orderEmbOfFin hcard.symm).trans v₂
  have hf_eq : f₁ = f₂ := by
    refine orderEmb_eq_of_range_eq f₁ f₂ ?_
    have hr1 : Set.range f₁ = v₁ '' (M₁ : Set (Fin k)) := by
      ext x
      simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, f₁, RelEmbedding.coe_trans,
        Function.comp_apply]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨_, Finset.orderEmbOfFin_mem M₁ rfl y, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        have ha' : a ∈ Set.range (M₁.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact ha
        rcases ha' with ⟨y, rfl⟩
        exact ⟨y, rfl⟩
    have hr2 : Set.range f₂ = v₂ '' (M₂ : Set (Fin k)) := by
      ext x
      simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, f₂, RelEmbedding.coe_trans,
        Function.comp_apply]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨_, Finset.orderEmbOfFin_mem M₂ hcard.symm y, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        have ha' : a ∈ Set.range (M₂.orderEmbOfFin hcard.symm) := by
          rw [Finset.range_orderEmbOfFin]
          exact ha
        rcases ha' with ⟨y, rfl⟩
        exact ⟨y, rfl⟩
    rw [hr1, hr2, himg]
  let C₁ : Finset (Fin k) := Finset.univ \ M₁
  let C₂ : Finset (Fin k) := Finset.univ \ M₂
  have hccard : C₁.card = C₂.card := by
    simp [C₁, C₂, Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard]
  let g₁ : Fin C₁.card ≃o C₁ := C₁.orderIsoOfFin rfl
  let g₂ : Fin C₁.card ≃o C₂ := C₂.orderIsoOfFin hccard.symm
  let toFun : Fin k → Fin k := fun r ↦
    if hr : r ∈ M₁ then (e₂ (e₁.symm ⟨r, hr⟩)).1
    else (g₂ (g₁.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩⟩)).1
  let invFun : Fin k → Fin k := fun s ↦
    if hs : s ∈ M₂ then (e₁ (e₂.symm ⟨s, hs⟩)).1
    else (g₁ (g₂.symm ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩⟩)).1
  let φ : Equiv.Perm (Fin k) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun r ↦ by
        dsimp [toFun, invFun]
        split_ifs with hr hs1 hs2
        · simp
        · exact absurd (e₂ (e₁.symm ⟨r, hr⟩)).2 hs1
        · have hmem := (g₂ (g₁.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩⟩)).2
          exact absurd hs2 (Finset.mem_sdiff.mp hmem).2
        · simp
      right_inv := fun s ↦ by
        dsimp [toFun, invFun]
        split_ifs with hs hr1 hr2
        · simp
        · exact absurd (e₁ (e₂.symm ⟨s, hs⟩)).2 hr1
        · have hmem := (g₁ (g₂.symm ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩⟩)).2
          exact absurd hr2 (Finset.mem_sdiff.mp hmem).2
        · simp }
  have hmem_iff : ∀ r : Fin k, r ∈ M₁ ↔ φ r ∈ M₂ := by
    intro r
    change r ∈ M₁ ↔ toFun r ∈ M₂
    dsimp [toFun]
    split_ifs with hr
    · exact ⟨fun _ ↦ (e₂ (e₁.symm ⟨r, hr⟩)).2, fun _ ↦ hr⟩
    · have hmem := (g₂ (g₁.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩⟩)).2
      exact ⟨fun h ↦ absurd h hr, fun h ↦ absurd h (Finset.mem_sdiff.mp hmem).2⟩
  have hv_match : ∀ r ∈ M₁, v₂ (φ r) = v₁ r := by
    intro r hr
    change v₂ (toFun r) = v₁ r
    dsimp [toFun]
    simp only [hr, ↓reduceDIte]
    let t := e₁.symm ⟨r, hr⟩
    have ht1 : (e₁ t).1 = r := congrArg Subtype.val (e₁.apply_symm_apply ⟨r, hr⟩)
    have hft := congrFun (congrArg DFunLike.coe hf_eq) t
    change v₁ (M₁.orderEmbOfFin rfl t) = v₂ (M₂.orderEmbOfFin hcard.symm t) at hft
    have he1t : M₁.orderEmbOfFin rfl t = (e₁ t).1 := rfl
    have he2t : M₂.orderEmbOfFin hcard.symm t = (e₂ t).1 := rfl
    rw [he1t, he2t, ht1] at hft
    exact hft.symm
  have h0_pos : 0 < c := Finset.card_pos.mpr ⟨0, h0₁⟩
  have hφ0 : φ 0 = 0 := by
    have hmin1 : (e₁ ⟨0, h0_pos⟩).1 = 0 := by
      have hm : M₁.orderEmbOfFin rfl ⟨0, h0_pos⟩ = M₁.min' ⟨0, h0₁⟩ :=
        Finset.orderEmbOfFin_zero rfl h0_pos
      have hle : M₁.min' ⟨0, h0₁⟩ ≤ 0 := Finset.min'_le M₁ 0 h0₁
      have hge : (0 : Fin k) ≤ M₁.min' ⟨0, h0₁⟩ := Fin.zero_le _
      exact hm.trans (le_antisymm hle hge)
    have hmin2 : (e₂ ⟨0, h0_pos⟩).1 = 0 := by
      have hm : M₂.orderEmbOfFin hcard.symm ⟨0, h0_pos⟩ = M₂.min' ⟨0, h0₂⟩ :=
        Finset.orderEmbOfFin_zero hcard.symm h0_pos
      have hle : M₂.min' ⟨0, h0₂⟩ ≤ 0 := Finset.min'_le M₂ 0 h0₂
      have hge : (0 : Fin k) ≤ M₂.min' ⟨0, h0₂⟩ := Fin.zero_le _
      exact hm.trans (le_antisymm hle hge)
    have hs1 : e₁.symm ⟨(0 : Fin k), h0₁⟩ = (⟨0, h0_pos⟩ : Fin c) :=
      e₁.injective (Subtype.ext (by rw [e₁.apply_symm_apply, hmin1]))
    change toFun 0 = 0
    dsimp [toFun]
    simp only [h0₁, ↓reduceDIte]
    rw [hs1, hmin2]
  exact ⟨φ, hmem_iff, hv_match, hφ0⟩

/-- If two permutations `c₁, c₂ : Equiv.Perm (Fin m)` only differ at coordinates taking values in
`Set.range v₂`, then `c₁ = liftValuePerm v₂ σ * c₂` for some `σ : Equiv.Perm (Fin k)`. -/
lemma exists_perm_matching_cells {k m : ℕ} (v₂ : Fin k ↪o Fin m)
    (c₁ c₂ : Equiv.Perm (Fin m))
    (hdiff : ∀ i : Fin m, c₁ i ≠ c₂ i → c₁ i ∈ Set.range v₂ ∧ c₂ i ∈ Set.range v₂) :
    ∃ σ : Equiv.Perm (Fin k), c₁ = liftValuePerm v₂ σ * c₂ := by
  have hmem₁ : ∀ q : Fin k, c₁ (c₂.symm (v₂ q)) ∈ Set.range v₂ := by
    intro q
    by_cases heq : c₁ (c₂.symm (v₂ q)) = c₂ (c₂.symm (v₂ q))
    · rw [heq, c₂.apply_symm_apply]
      exact ⟨q, rfl⟩
    · exact (hdiff _ heq).1
  have hmem₂ : ∀ q : Fin k, c₂ (c₁.symm (v₂ q)) ∈ Set.range v₂ := by
    intro q
    by_cases heq : c₂ (c₁.symm (v₂ q)) = c₁ (c₁.symm (v₂ q))
    · rw [heq, c₁.apply_symm_apply]
      exact ⟨q, rfl⟩
    · exact (hdiff _ (Ne.symm heq)).2
  let σ : Equiv.Perm (Fin k) :=
    { toFun := fun q ↦ Classical.choose (hmem₁ q)
      invFun := fun q ↦ Classical.choose (hmem₂ q)
      left_inv := fun q ↦ v₂.injective (by
        dsimp
        rw [Classical.choose_spec (hmem₂ _), Classical.choose_spec (hmem₁ q),
          c₁.symm_apply_apply, c₂.apply_symm_apply])
      right_inv := fun q ↦ v₂.injective (by
        dsimp
        rw [Classical.choose_spec (hmem₁ _), Classical.choose_spec (hmem₂ q),
          c₂.symm_apply_apply, c₁.apply_symm_apply]) }
  refine ⟨σ, ?_⟩
  ext i
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hrange : c₂ i ∈ Set.range v₂
  · rcases hrange with ⟨q, hq⟩
    have hi : c₂.symm (v₂ q) = i := c₂.symm_apply_eq.mpr hq
    rw [← hq, liftValuePerm_apply]
    have hspec : v₂ (σ q) = c₁ (c₂.symm (v₂ q)) := Classical.choose_spec (hmem₁ q)
    rw [hspec, hi]
  · have heq : c₁ i = c₂ i := by
      by_contra hne
      exact hrange (hdiff i hne).2
    rw [liftValuePerm_apply_of_notMem v₂ σ hrange, heq]

/-- For any permutation `c` on `Fin m` and coordinate set `L`, the sum of `(c i).val` over `L`
is at least `∑ k ∈ Finset.range L.card, k`. -/
lemma sum_perm_ge_sum_range {m : ℕ} (L : Finset (Fin m)) (c : Equiv.Perm (Fin m)) :
    ∑ k ∈ Finset.range L.card, k ≤ ∑ i ∈ L, (c i).val := by
  let B : Finset ℕ := L.image (fun i ↦ (c i).val)
  let R : Finset ℕ := Finset.range L.card
  have hinj : Function.Injective (fun i : Fin m ↦ (c i).val) :=
    fun _ _ h ↦ c.injective (Fin.ext h)
  have hBsum : (∑ i ∈ L, (c i).val) = ∑ x ∈ B, x :=
    (Finset.sum_image (f := fun x : ℕ ↦ x) (fun _ _ _ _ h ↦ hinj h)).symm
  have hBcard : B.card = L.card := Finset.card_image_of_injective L hinj
  have hRcard : R.card = L.card := Finset.card_range L.card
  have hsdiff_card : (B \ R).card = (R \ B).card := by
    have h1 := Finset.card_sdiff_add_card_inter B R
    have h2 := Finset.card_sdiff_add_card_inter R B
    rw [Finset.inter_comm] at h2
    omega
  have hBsplit : (∑ x ∈ B, x) = (∑ x ∈ B ∩ R, x) + ∑ x ∈ B \ R, x := by
    have hd : Disjoint (B ∩ R) (B \ R) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    rw [← Finset.sum_union hd]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hRsplit : (∑ x ∈ R, x) = (∑ x ∈ B ∩ R, x) + ∑ x ∈ R \ B, x := by
    have hd : Disjoint (R ∩ B) (R \ B) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    rw [Finset.inter_comm B R, ← Finset.sum_union hd]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hlo : (∑ x ∈ R \ B, x) ≤ (R \ B).card * L.card := by
    calc
      (∑ x ∈ R \ B, x) ≤ ∑ _x ∈ R \ B, L.card := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        exact le_of_lt (Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1)
      _ = (R \ B).card * L.card := by simp [Finset.sum_const, smul_eq_mul]
  have hhi : (B \ R).card * L.card ≤ ∑ x ∈ B \ R, x := by
    calc
      (B \ R).card * L.card = ∑ _x ∈ B \ R, L.card := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ B \ R, x := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hnot := (Finset.mem_sdiff.mp hx).2
        rw [Finset.mem_range] at hnot
        omega
  rw [hBsum, hBsplit, hRsplit]
  rw [hsdiff_card] at hhi
  omega

/-- If `∑ i ∈ L, (c i).val = ∑ k ∈ Finset.range L.card, k`, then every `i ∈ L` has
`(c i).val < L.card`. -/
lemma forall_lt_of_sum_perm_eq {m : ℕ} {L : Finset (Fin m)} {c : Equiv.Perm (Fin m)}
    (heq : ∑ i ∈ L, (c i).val = ∑ k ∈ Finset.range L.card, k) :
    ∀ i ∈ L, (c i).val < L.card := by
  let B : Finset ℕ := L.image (fun i ↦ (c i).val)
  let R : Finset ℕ := Finset.range L.card
  have hinj : Function.Injective (fun i : Fin m ↦ (c i).val) :=
    fun _ _ h ↦ c.injective (Fin.ext h)
  have hBsum : (∑ i ∈ L, (c i).val) = ∑ x ∈ B, x :=
    (Finset.sum_image (f := fun x : ℕ ↦ x) (fun _ _ _ _ h ↦ hinj h)).symm
  have hBcard : B.card = L.card := Finset.card_image_of_injective L hinj
  have hRcard : R.card = L.card := Finset.card_range L.card
  have hsdiff_card : (B \ R).card = (R \ B).card := by
    have h1 := Finset.card_sdiff_add_card_inter B R
    have h2 := Finset.card_sdiff_add_card_inter R B
    rw [Finset.inter_comm] at h2
    omega
  have hB_eq_R : B = R := by
    by_contra hne
    have hRB_ne : (R \ B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hRB
      rw [Finset.sdiff_eq_empty_iff_subset] at hRB
      exact hne (Finset.eq_of_subset_of_card_le hRB (by omega)).symm
    have hBsplit : (∑ x ∈ B, x) = (∑ x ∈ B ∩ R, x) + ∑ x ∈ B \ R, x := by
      have hd : Disjoint (B ∩ R) (B \ R) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      rw [← Finset.sum_union hd]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hRsplit : (∑ x ∈ R, x) = (∑ x ∈ B ∩ R, x) + ∑ x ∈ R \ B, x := by
      have hd : Disjoint (R ∩ B) (R \ B) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      rw [Finset.inter_comm B R, ← Finset.sum_union hd]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hlo_lt : (∑ x ∈ R \ B, x) < ∑ _x ∈ R \ B, L.card := by
      refine Finset.sum_lt_sum_of_nonempty hRB_ne fun x hx ↦ ?_
      exact Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1
    simp only [Finset.sum_const, smul_eq_mul] at hlo_lt
    have hhi : (B \ R).card * L.card ≤ ∑ x ∈ B \ R, x := by
      calc
        (B \ R).card * L.card = ∑ _x ∈ B \ R, L.card := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ B \ R, x := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hnot := (Finset.mem_sdiff.mp hx).2
          rw [Finset.mem_range] at hnot
          omega
    rw [hBsum, hBsplit, hRsplit] at heq
    rw [hsdiff_card] at hhi
    omega
  intro i hi
  have hmem : (c i).val ∈ B := Finset.mem_image_of_mem _ hi
  rw [hB_eq_R, Finset.mem_range] at hmem
  exact hmem

/-- Conversely, if every `i ∈ L` satisfies `(c i).val < L.card`, then
`∑ i ∈ L, (c i).val = ∑ k ∈ Finset.range L.card, k`. -/
lemma sum_perm_eq_of_forall_lt {m : ℕ} {L : Finset (Fin m)} {c : Equiv.Perm (Fin m)}
    (hlt : ∀ i ∈ L, (c i).val < L.card) :
    ∑ i ∈ L, (c i).val = ∑ k ∈ Finset.range L.card, k := by
  let B : Finset ℕ := L.image (fun i ↦ (c i).val)
  let R : Finset ℕ := Finset.range L.card
  have hinj : Function.Injective (fun i : Fin m ↦ (c i).val) :=
    fun _ _ h ↦ c.injective (Fin.ext h)
  have hsub : B ⊆ R := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr (hlt i hi)
  have hBeq : B = R :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_range, Finset.card_image_of_injective L hinj])
  rw [← Finset.sum_image (f := fun x : ℕ ↦ x) (fun _ _ _ _ h ↦ hinj h)]
  exact congrArg (fun s : Finset ℕ ↦ ∑ x ∈ s, x) hBeq

end SupportAlignment

end Papers.arxiv_2610_37395
