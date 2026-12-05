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

public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_2610_37395.Defs

/-!
# Spatial Chromatic Model: Congruence Codes, Drift Bounds, and Base Separation

Congruence codes, residue (`r`-)codes, subcode drift bounds in $m$-cell connected ($m$-cc)
clusters, moved-subcode transition bases, Case (2) base separation, and value-shift invariance
for Weining Zhu, *"Code uniqueness of 4-cell connected disjoint clusters in spatial chromatic
model"* (`arXiv:2610.37395v1`).

## Main declarations

- `congruenceCode`, `rCode`, `property4_clusterCode_ne_of_rCode_ne`,
  `static_congruenceCode_eq_zero`:
  modulo-$m$ congruence codes, sorted nonzero residue codes (`r`-codes), Property 4
  (distinct `r`-codes imply distinct cluster chromatic codes), and vanishing of static
  subcode residues modulo $4$.
- `subcode_range_of_isMCCCluster`, `clusterCode_range_of_isMCCCluster`:
  Lemma 1 bounding the drift of any individual subcode by $\pm(m - 1)$ across an $m$-cc cluster,
  together with the implied bound on cluster chromatic subcodes.
- `movedValues`, `movedValues_nonempty_of_isMCCCluster`, `minMovedBase`, `minMovedBase_lt_n`,
  `static_below_minMovedBase`, `eq_of_lt_minMovedBase`, `ge_minMovedBase_of_seed_ge`,
  `clusterCode_ne_four_mul_minMovedBase`, `case2_diff_base_clusterCode_ne`:
  transition-base analysis and Case (2) of the main uniqueness proof showing that 4-cc clusters
  with distinct minimum moved subcode bases have distinct chromatic codes.
- `isMCCCluster_map_mulLeft`, `property5_orderEmb_preserves_isMCCCluster`:
  Property 5 showing that re-indexing subcode values by a permutation preserving unit adjacency
  on realized transitions preserves $m$-cc cluster connectivity.

## Source correspondence

- `arXiv:2610.37395v1` (`SCM4CellCode.tex`):
  - Congruence code and residue code (`r`-code) (Eq. (9), lines 337--342):
    `congruenceCode`, `rCode`, `rCode_mul_right`, `static_congruenceCode_eq_zero`.
  - Property 4 (lines 343--357): `property4_clusterCode_ne_of_rCode_ne`.
  - Case (2) of the uniqueness proof (lines 398--404):
    `movedValues`, `minMovedBase`, `static_below_minMovedBase`, `ge_minMovedBase_of_seed_ge`,
    `clusterCode_ne_four_mul_minMovedBase`, `case2_diff_base_clusterCode_ne`.
  - Lemma 1 (lines 452--457):
    `subcode_range_of_isMCCCluster`, `clusterCode_range_of_isMCCCluster`.
  - Property 5 (lines 458--460):
    `isMCCCluster_map_mulLeft`, `property5_orderEmb_preserves_isMCCCluster`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37395

section CongruenceAndRCode

/-- Modulo-`m` congruence code of a cluster `z` at entity location `i`. -/
def congruenceCode {n : ℕ} (m : ℕ) (z : Finset (Equiv.Perm (Fin n))) (i : Fin n) : ℕ :=
  clusterCode z i % m

/-- Unfolding lemma for `congruenceCode`. -/
lemma congruenceCode_def {n : ℕ} (m : ℕ) (z : Finset (Equiv.Perm (Fin n))) (i : Fin n) :
    congruenceCode m z i = clusterCode z i % m :=
  rfl

/-- Every entry of `congruenceCode m z` is strictly less than `m` whenever `0 < m`. -/
lemma congruenceCode_lt {n m : ℕ} (hm : 0 < m) (z : Finset (Equiv.Perm (Fin n))) (i : Fin n) :
    congruenceCode m z i < m :=
  Nat.mod_lt _ hm

/-- Equal cluster chromatic codes produce identical modulo-`m` congruence codes. -/
lemma congruenceCode_congr {n : ℕ} (m : ℕ) {z₁ z₂ : Finset (Equiv.Perm (Fin n))}
    (h : clusterCode z₁ = clusterCode z₂) :
    congruenceCode m z₁ = congruenceCode m z₂ := by
  ext i
  simp [congruenceCode_def, h]

/-- Right location permutations permute the coordinates of `congruenceCode`. -/
lemma congruenceCode_mul_right {n : ℕ} (m : ℕ) (z : Finset (Equiv.Perm (Fin n)))
    (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    congruenceCode m (z.map (Equiv.mulRight τ).toEmbedding) i = congruenceCode m z (τ i) := by
  simp [congruenceCode_def, clusterCode_mul_right]

/-- Residue code (`r`-code) of a cluster `z` modulo `m`, formed by removing zeros from the
congruence code and sorting the remaining nonzero residues in ascending order. -/
def rCode {n : ℕ} (m : ℕ) (z : Finset (Equiv.Perm (Fin n))) : List ℕ :=
  ((Finset.univ.val.map (congruenceCode m z)).filter (· ≠ 0)).sort (· ≤ ·)

/-- Unfolding lemma for `rCode`. -/
lemma rCode_def {n : ℕ} (m : ℕ) (z : Finset (Equiv.Perm (Fin n))) :
    rCode m z = ((Finset.univ.val.map (congruenceCode m z)).filter (· ≠ 0)).sort (· ≤ ·) :=
  rfl

/-- Entries of `rCode m z` are sorted in nondecreasing order. -/
lemma rCode_sorted {n : ℕ} (m : ℕ) (z : Finset (Equiv.Perm (Fin n))) :
    (rCode m z).Pairwise (· ≤ ·) := by
  rw [rCode_def]
  exact Multiset.pairwise_sort _ _

/-- Every entry in `rCode m z` is strictly positive. -/
lemma rCode_pos {n : ℕ} (m : ℕ) (z : Finset (Equiv.Perm (Fin n))) {r : ℕ}
    (hr : r ∈ rCode m z) :
    0 < r := by
  rw [rCode_def, Multiset.mem_sort, Multiset.mem_filter] at hr
  exact Nat.pos_of_ne_zero hr.2

/-- Every entry in `rCode m z` is strictly less than `m` whenever `0 < m`. -/
lemma rCode_lt {n m : ℕ} (hm : 0 < m) (z : Finset (Equiv.Perm (Fin n))) {r : ℕ}
    (hr : r ∈ rCode m z) :
    r < m := by
  rw [rCode_def, Multiset.mem_sort, Multiset.mem_filter, Multiset.mem_map] at hr
  rcases hr.1 with ⟨i, _, rfl⟩
  exact congruenceCode_lt hm z i

/-- Equal cluster chromatic codes produce identical `r`-codes. -/
lemma rCode_congr {n : ℕ} (m : ℕ) {z₁ z₂ : Finset (Equiv.Perm (Fin n))}
    (h : clusterCode z₁ = clusterCode z₂) :
    rCode m z₁ = rCode m z₂ := by
  simp [rCode_def, congruenceCode_congr m h]

/-- Applying the same location permutation `τ` to all cells of a cluster preserves `rCode`. -/
theorem rCode_mul_right {n : ℕ} (m : ℕ) (z : Finset (Equiv.Perm (Fin n)))
    (τ : Equiv.Perm (Fin n)) :
    rCode m (z.map (Equiv.mulRight τ).toEmbedding) = rCode m z := by
  simp only [rCode_def]
  congr 2
  have hfun : congruenceCode m (z.map (Equiv.mulRight τ).toEmbedding) =
      fun i : Fin n ↦ congruenceCode m z (τ i) := by
    ext i
    exact congruenceCode_mul_right m z τ i
  rw [hfun]
  have huniv : (Finset.univ.map τ.toEmbedding : Finset (Fin n)) = Finset.univ :=
    Finset.map_univ_equiv τ
  calc
    Finset.univ.val.map (fun i : Fin n ↦ congruenceCode m z (τ i))
      = (Finset.univ.val.map τ.toEmbedding).map (congruenceCode m z) := by
          rw [Multiset.map_map]
          rfl
    _ = (Finset.univ.map τ.toEmbedding).val.map (congruenceCode m z) := by
          rw [Finset.map_val]
    _ = Finset.univ.val.map (congruenceCode m z) := by
          rw [huniv]

/-- **Property 4**: if the `r`-codes of two 4-cc clusters differ, then their cluster chromatic
codes are not equal. -/
theorem property4_clusterCode_ne_of_rCode_ne {n : ℕ} {z₁ z₂ : Finset (Equiv.Perm (Fin n))}
    (h : rCode 4 z₁ ≠ rCode 4 z₂) :
    clusterCode z₁ ≠ clusterCode z₂ :=
  fun hcode ↦ h (rCode_congr 4 hcode)

/-- If all cells in a 4-cell cluster `z` share the same subcode at location `i`, then the
modulo-4 congruence code vanishes at `i`. -/
lemma static_congruenceCode_eq_zero {n : ℕ} {z : Finset (Equiv.Perm (Fin n))} (hz : z.card = 4)
    {c₀ : Equiv.Perm (Fin n)} {i : Fin n} (hstat : ∀ c ∈ z, c i = c₀ i) :
    congruenceCode 4 z i = 0 := by
  rw [congruenceCode_def, clusterCode_def]
  have hsum : (∑ c ∈ z, (c i : ℕ)) = 4 * (c₀ i : ℕ) := by
    have hcongr : (∑ c ∈ z, (c i : ℕ)) = ∑ _c ∈ z, (c₀ i : ℕ) :=
      Finset.sum_congr rfl fun c hc ↦ congrArg Fin.val (hstat c hc)
    rw [hcongr, Finset.sum_const, hz, smul_eq_mul]
  rw [hsum, Nat.mul_mod_right]

end CongruenceAndRCode

section SubcodeDriftBound

private lemma scmAdj_subcode_step {n : ℕ} {c₁ c₂ : Equiv.Perm (Fin n)} (h : scmAdj c₁ c₂)
    (i : Fin n) :
    (c₁ i : ℤ) - 1 ≤ (c₂ i : ℤ) ∧ (c₂ i : ℤ) ≤ (c₁ i : ℤ) + 1 := by
  rcases (scmAdj_def c₁ c₂).mp h with ⟨a, ha, rfl⟩
  let u : Fin n := ⟨a, Nat.lt_of_succ_lt ha⟩
  let v : Fin n := ⟨a + 1, ha⟩
  change (c₁ i : ℤ) - 1 ≤ (valueTransition c₁ u v i : ℤ) ∧
    (valueTransition c₁ u v i : ℤ) ≤ (c₁ i : ℤ) + 1
  simp only [valueTransition_apply]
  by_cases hiu : c₁ i = u
  · rw [hiu, Equiv.swap_apply_left]
    dsimp [u, v]
    omega
  · by_cases hiv : c₁ i = v
    · rw [hiv, Equiv.swap_apply_right]
      dsimp [u, v]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hiu hiv]
      omega

private lemma walk_subcode_bound {n : ℕ} {z : Finset (Equiv.Perm (Fin n))}
    {u v : (z : Set (Equiv.Perm (Fin n)))}
    (p : ((scmGraph n).induce (z : Set (Equiv.Perm (Fin n)))).Walk u v) (i : Fin n) :
    (u.1 i : ℤ) - (p.length : ℤ) ≤ (v.1 i : ℤ) ∧
      (v.1 i : ℤ) ≤ (u.1 i : ℤ) + (p.length : ℤ) := by
  induction p with
  | nil =>
      simp
  | @cons u w v hadj q ih =>
      have hadj' : scmAdj u.1 w.1 := hadj
      have hstep := scmAdj_subcode_step hadj' i
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      omega

/-- **Lemma 1**: within an `m`-cc cluster `z`, any subcode starting at `(c₀ i : ℤ)` stays within
`[(c₀ i : ℤ) - (m - 1), (c₀ i : ℤ) + (m - 1)]` across all cells `c ∈ z`. -/
theorem subcode_range_of_isMCCCluster {n m : ℕ} {z : Finset (Equiv.Perm (Fin n))}
    (hz : IsMCCCluster m z) {c₀ c : Equiv.Perm (Fin n)} (hc₀ : c₀ ∈ z) (hc : c ∈ z) (i : Fin n) :
    (c₀ i : ℤ) - (m - 1 : ℕ) ≤ (c i : ℤ) ∧ (c i : ℤ) ≤ (c₀ i : ℤ) + (m - 1 : ℕ) := by
  rcases hz.2.preconnected ⟨c₀, hc₀⟩ ⟨c, hc⟩ with ⟨p⟩
  let q := p.bypass
  have hlt_card : q.length < Fintype.card (z : Set (Equiv.Perm (Fin n))) :=
    p.bypass_isPath.length_lt
  have hcard_z : Fintype.card (z : Set (Equiv.Perm (Fin n))) = m := by
    simp [hz.1]
  have hq_le : q.length ≤ m - 1 := by
    omega
  have hq_int : (q.length : ℤ) ≤ ((m - 1 : ℕ) : ℤ) := Int.ofNat_le.mpr hq_le
  have hwalk := walk_subcode_bound q i
  change (c₀ i : ℤ) - (q.length : ℤ) ≤ (c i : ℤ) ∧
    (c i : ℤ) ≤ (c₀ i : ℤ) + (q.length : ℤ) at hwalk
  omega

/-- Summing Lemma 1 over all `m` cells of an `m`-cc cluster `z` bounds the cluster chromatic
subcode at location `i` within `m * ((c₀ i : ℤ) ± (m - 1))`. -/
theorem clusterCode_range_of_isMCCCluster {n m : ℕ} {z : Finset (Equiv.Perm (Fin n))}
    (hz : IsMCCCluster m z) {c₀ : Equiv.Perm (Fin n)} (hc₀ : c₀ ∈ z) (i : Fin n) :
    (m : ℤ) * ((c₀ i : ℤ) - (m - 1 : ℕ)) ≤ (clusterCode z i : ℤ) ∧
      (clusterCode z i : ℤ) ≤ (m : ℤ) * ((c₀ i : ℤ) + (m - 1 : ℕ)) := by
  rw [clusterCode_def, Nat.cast_sum]
  have hlo : (∑ _c ∈ z, ((c₀ i : ℤ) - (m - 1 : ℕ))) ≤ ∑ c ∈ z, (c i : ℤ) :=
    Finset.sum_le_sum fun c hc ↦ (subcode_range_of_isMCCCluster hz hc₀ hc i).1
  have hhi : (∑ c ∈ z, (c i : ℤ)) ≤ ∑ _c ∈ z, ((c₀ i : ℤ) + (m - 1 : ℕ)) :=
    Finset.sum_le_sum fun c hc ↦ (subcode_range_of_isMCCCluster hz hc₀ hc i).2
  simp only [Finset.sum_const, hz.1, nsmul_eq_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

end SubcodeDriftBound

section MovedValuesAndCase2

/-- The finite set of subcode values in `{0, ..., n - 1}` that change between at least two cells
of cluster `z` at some entity location. -/
def movedValues {n : ℕ} (z : Finset (Equiv.Perm (Fin n))) : Finset ℕ :=
  (Finset.range n).filter fun v : ℕ ↦
    ∃ (c₁ c₂ : Equiv.Perm (Fin n)) (i : Fin n),
      c₁ ∈ z ∧ c₂ ∈ z ∧ (c₁ i : ℕ) = v ∧ (c₂ i : ℕ) ≠ v

/-- Unfolding lemma for `movedValues`. -/
lemma movedValues_def {n : ℕ} (z : Finset (Equiv.Perm (Fin n))) :
    movedValues z =
      (Finset.range n).filter fun v : ℕ ↦
        ∃ (c₁ c₂ : Equiv.Perm (Fin n)) (i : Fin n),
          c₁ ∈ z ∧ c₂ ∈ z ∧ (c₁ i : ℕ) = v ∧ (c₂ i : ℕ) ≠ v :=
  rfl

/-- Membership characterization for `movedValues`. -/
@[simp]
lemma mem_movedValues {n : ℕ} (z : Finset (Equiv.Perm (Fin n))) (v : ℕ) :
    v ∈ movedValues z ↔
      ∃ (c₁ c₂ : Equiv.Perm (Fin n)) (i : Fin n),
        c₁ ∈ z ∧ c₂ ∈ z ∧ (c₁ i : ℕ) = v ∧ (c₂ i : ℕ) ≠ v := by
  rw [movedValues_def, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨c₁, _, i, _, _, rfl, _⟩
  exact (c₁ i).isLt

/-- Every `m`-cc cluster with `m ≥ 2` has at least one moved subcode value. -/
lemma movedValues_nonempty_of_isMCCCluster {n m : ℕ} {z : Finset (Equiv.Perm (Fin n))}
    (hm : 2 ≤ m) (hz : IsMCCCluster m z) :
    (movedValues z).Nonempty := by
  have hgt : 1 < z.card := by
    rw [hz.1]
    omega
  rcases Finset.one_lt_card.mp hgt with ⟨c₁, hc₁, c₂, hc₂, hne⟩
  have hex : ∃ i : Fin n, c₁ i ≠ c₂ i := by
    by_contra hall
    push Not at hall
    exact hne (Equiv.Perm.ext hall)
  rcases hex with ⟨i, hi⟩
  refine ⟨(c₁ i : ℕ), (mem_movedValues z _).mpr ⟨c₁, c₂, i, hc₁, hc₂, rfl, ?_⟩⟩
  exact fun hval ↦ hi (Fin.ext hval.symm)

/-- Minimum moved subcode value (the transition base) of an `m`-cc cluster with `m ≥ 2`. -/
noncomputable def minMovedBase {n m : ℕ} {z : Finset (Equiv.Perm (Fin n))} (hm : 2 ≤ m)
    (hz : IsMCCCluster m z) : ℕ :=
  (movedValues z).min' (movedValues_nonempty_of_isMCCCluster hm hz)

/-- Unfolding lemma for `minMovedBase`. -/
lemma minMovedBase_def {n m : ℕ} {z : Finset (Equiv.Perm (Fin n))} (hm : 2 ≤ m)
    (hz : IsMCCCluster m z) :
    minMovedBase hm hz = (movedValues z).min' (movedValues_nonempty_of_isMCCCluster hm hz) :=
  rfl

/-- `minMovedBase hm hz` is an element of `movedValues z`. -/
lemma minMovedBase_mem {n m : ℕ} {z : Finset (Equiv.Perm (Fin n))} (hm : 2 ≤ m)
    (hz : IsMCCCluster m z) :
    minMovedBase hm hz ∈ movedValues z :=
  Finset.min'_mem _ _

/-- The minimum moved subcode value of an `m`-cc cluster (`m ≥ 2`) is strictly less than `n`. -/
lemma minMovedBase_lt_n {n m : ℕ} {z : Finset (Equiv.Perm (Fin n))} (hm : 2 ≤ m)
    (hz : IsMCCCluster m z) :
    minMovedBase hm hz < n := by
  rcases (mem_movedValues z _).mp (minMovedBase_mem hm hz) with ⟨c₁, _, i, _, _, hval, _⟩
  rw [← hval]
  exact (c₁ i).isLt

/-- Every subcode value strictly below `minMovedBase hm hz` is static across all cells of `z`. -/
lemma static_below_minMovedBase {n m : ℕ} {z : Finset (Equiv.Perm (Fin n))} (hm : 2 ≤ m)
    (hz : IsMCCCluster m z) {v : ℕ} (hv : v < minMovedBase hm hz)
    {c₀ c : Equiv.Perm (Fin n)} (hc₀ : c₀ ∈ z) (hc : c ∈ z) (i : Fin n) :
    (c i : ℕ) = v ↔ (c₀ i : ℕ) = v := by
  have hnot : v ∉ movedValues z := fun hmem ↦
    not_lt_of_ge (Finset.min'_le _ _ hmem) hv
  rw [mem_movedValues] at hnot
  push Not at hnot
  exact ⟨fun hcv ↦ hnot c c₀ i hc hc₀ hcv, fun hc₀v ↦ hnot c₀ c i hc₀ hc hc₀v⟩

/-- If a cell `c₀ ∈ z` has subcode strictly below `minMovedBase hm hz` at location `i`, then every
cell `c ∈ z` has the same subcode at location `i`. -/
lemma eq_of_lt_minMovedBase {n m : ℕ} {z : Finset (Equiv.Perm (Fin n))} (hm : 2 ≤ m)
    (hz : IsMCCCluster m z) {c₀ c : Equiv.Perm (Fin n)} (hc₀ : c₀ ∈ z) (hc : c ∈ z) {i : Fin n}
    (hlt : (c₀ i : ℕ) < minMovedBase hm hz) :
    (c i : ℕ) = (c₀ i : ℕ) :=
  (static_below_minMovedBase hm hz hlt hc₀ hc i).mpr rfl

/-- If some cell `c₀ ∈ z` has subcode at least `minMovedBase hm hz` at location `i`, then every
cell `c ∈ z` has subcode at least `minMovedBase hm hz` at location `i`. -/
lemma ge_minMovedBase_of_seed_ge {n m : ℕ} {z : Finset (Equiv.Perm (Fin n))} (hm : 2 ≤ m)
    (hz : IsMCCCluster m z) {c₀ c : Equiv.Perm (Fin n)} (hc₀ : c₀ ∈ z) (hc : c ∈ z) {i : Fin n}
    (hge : minMovedBase hm hz ≤ (c₀ i : ℕ)) :
    minMovedBase hm hz ≤ (c i : ℕ) := by
  by_contra hlt
  push Not at hlt
  have heq := eq_of_lt_minMovedBase hm hz hc hc₀ hlt
  omega

private lemma clusterCode_gt_four_mul_of_witness_gt {n : ℕ} {z : Finset (Equiv.Perm (Fin n))}
    (hz : IsMCCCluster 4 z) {c' : Equiv.Perm (Fin n)} (hc' : c' ∈ z) (i : Fin n)
    (hgt : minMovedBase (by omega) hz + 1 ≤ (c' i : ℕ)) :
    4 * minMovedBase (by omega) hz + 1 ≤ clusterCode z i := by
  let a := minMovedBase (by omega) hz
  have hge_all : ∀ c ∈ z, a ≤ (c i : ℕ) := fun c hc ↦
    ge_minMovedBase_of_seed_ge (by omega) hz hc' hc (by omega)
  rw [clusterCode_def, ← Finset.add_sum_erase _ _ hc']
  have hrest : 3 * a ≤ ∑ c ∈ z.erase c', (c i : ℕ) := by
    have hsum_le : (∑ _c ∈ z.erase c', a) ≤ ∑ c ∈ z.erase c', (c i : ℕ) :=
      Finset.sum_le_sum fun c hc ↦ hge_all c (Finset.mem_of_mem_erase hc)
    have hcard_erase : (z.erase c').card = 3 := by
      rw [Finset.card_erase_of_mem hc', hz.1]
    simp only [Finset.sum_const, hcard_erase, smul_eq_mul] at hsum_le
    exact hsum_le
  omega

/-- Key base-exclusion bound for Case (2): for any 4-cc cluster `z` with minimum moved subcode
base `a = minMovedBase _ hz`, no coordinate of `clusterCode z` equals `4 * a`. -/
theorem clusterCode_ne_four_mul_minMovedBase {n : ℕ} {z : Finset (Equiv.Perm (Fin n))}
    (hz : IsMCCCluster 4 z) (i : Fin n) :
    clusterCode z i ≠ 4 * minMovedBase (by omega) hz := by
  let a := minMovedBase (by omega) hz
  rcases isMCCCluster_nonempty hz with ⟨c₀, hc₀⟩
  rcases lt_trichotomy (c₀ i : ℕ) a with hlt | heq | hgt
  · have hstat : ∀ c ∈ z, (c i : ℕ) = (c₀ i : ℕ) := fun c hc ↦
      eq_of_lt_minMovedBase (by omega) hz hc₀ hc hlt
    have hcode : clusterCode z i = 4 * (c₀ i : ℕ) := by
      rw [clusterCode_def]
      have hcongr : (∑ c ∈ z, (c i : ℕ)) = ∑ _c ∈ z, (c₀ i : ℕ) :=
        Finset.sum_congr rfl fun c hc ↦ hstat c hc
      rw [hcongr, Finset.sum_const, hz.1, smul_eq_mul]
    dsimp [a] at hlt
    omega
  · have hex : ∃ c' ∈ z, (c' i : ℕ) ≠ a := by
      by_contra hall
      push Not at hall
      rcases (mem_movedValues z _).mp (minMovedBase_mem (by omega) hz) with
        ⟨c₁, c₂, j, hc₁, hc₂, hj1, hj2⟩
      have hci1 : c₁ i = c₁ j := Fin.ext ((hall c₁ hc₁).trans hj1.symm)
      have hij : i = j := c₁.injective hci1
      subst hij
      exact hj2 (hall c₂ hc₂)
    rcases hex with ⟨c', hc', hne⟩
    have hge : a ≤ (c' i : ℕ) :=
      ge_minMovedBase_of_seed_ge (by omega) hz hc₀ hc' (by omega)
    have hbound := clusterCode_gt_four_mul_of_witness_gt hz hc' i
      (by dsimp [a] at hge hne ⊢; omega)
    omega
  · have hbound := clusterCode_gt_four_mul_of_witness_gt hz hc₀ i (by dsimp [a] at hgt ⊢; omega)
    omega

private lemma case2_diff_base_clusterCode_ne_of_lt {n : ℕ}
    {w₁ w₂ : Finset (Equiv.Perm (Fin n))}
    (hw₁ : IsMCCCluster 4 w₁) (hw₂ : IsMCCCluster 4 w₂)
    (hlt : minMovedBase (by omega) hw₁ < minMovedBase (by omega) hw₂) :
    clusterCode w₁ ≠ clusterCode w₂ := by
  let a₁ := minMovedBase (by omega) hw₁
  let a₁Fin : Fin n := ⟨a₁, minMovedBase_lt_n (by omega) hw₁⟩
  rcases isMCCCluster_nonempty hw₂ with ⟨c₀, hc₀⟩
  let i₀ : Fin n := c₀.symm a₁Fin
  have hc₀_i₀ : (c₀ i₀ : ℕ) = a₁ := by
    simp [i₀, a₁Fin]
  have hstat : ∀ c ∈ w₂, (c i₀ : ℕ) = a₁ := by
    intro c hc
    have heq := eq_of_lt_minMovedBase (by omega) hw₂ hc₀ hc (by rw [hc₀_i₀]; exact hlt)
    exact heq.trans hc₀_i₀
  have hcode₂ : clusterCode w₂ i₀ = 4 * a₁ := by
    rw [clusterCode_def]
    have hcongr : (∑ c ∈ w₂, (c i₀ : ℕ)) = ∑ _c ∈ w₂, a₁ :=
      Finset.sum_congr rfl fun c hc ↦ hstat c hc
    rw [hcongr, Finset.sum_const, hw₂.1, smul_eq_mul]
  have hcode₁ : clusterCode w₁ i₀ ≠ 4 * a₁ :=
    clusterCode_ne_four_mul_minMovedBase hw₁ i₀
  intro hcode
  have hi₀ := congrFun hcode i₀
  omega

/-- **Case (2)**: two 4-cc clusters with distinct minimum moved subcode bases have distinct
cluster chromatic codes. -/
theorem case2_diff_base_clusterCode_ne {n : ℕ} {z₁ z₂ : Finset (Equiv.Perm (Fin n))}
    (hz₁ : IsMCCCluster 4 z₁) (hz₂ : IsMCCCluster 4 z₂)
    (hne : minMovedBase (by omega) hz₁ ≠ minMovedBase (by omega) hz₂) :
    clusterCode z₁ ≠ clusterCode z₂ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact case2_diff_base_clusterCode_ne_of_lt hz₁ hz₂ hlt
  · exact (case2_diff_base_clusterCode_ne_of_lt hz₂ hz₁ hgt).symm

end MovedValuesAndCase2

section Property5

private lemma mul_left_valueTransition {n : ℕ} (φ c : Equiv.Perm (Fin n)) (u v : Fin n) :
    φ * valueTransition c u v = valueTransition (φ * c) (φ u) (φ v) := by
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, valueTransition_apply]
  by_cases hxu : c x = u
  · simp [hxu]
  · by_cases hxv : c x = v
    · simp [hxv]
    · have hφu : φ (c x) ≠ φ u := fun h ↦ hxu (φ.injective h)
      have hφv : φ (c x) ≠ φ v := fun h ↦ hxv (φ.injective h)
      rw [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hφu hφv]

/-- Left multiplication by `φ` preserves `IsMCCCluster m` whenever it preserves `scmAdj` on
pairs of cells inside `z`. -/
theorem isMCCCluster_map_mulLeft {n m : ℕ} {z : Finset (Equiv.Perm (Fin n))}
    (hz : IsMCCCluster m z) (φ : Equiv.Perm (Fin n))
    (hadj : ∀ c₁ ∈ z, ∀ c₂ ∈ z, scmAdj c₁ c₂ → scmAdj (φ * c₁) (φ * c₂)) :
    IsMCCCluster m (z.map (Equiv.mulLeft φ).toEmbedding) := by
  refine ⟨by simpa using hz.1, ?_⟩
  let G := (scmGraph n).induce (z : Set (Equiv.Perm (Fin n)))
  let H := (scmGraph n).induce
    ((z.map (Equiv.mulLeft φ).toEmbedding : Finset (Equiv.Perm (Fin n))) :
      Set (Equiv.Perm (Fin n)))
  let f : G →g H :=
    { toFun := fun x ↦ ⟨φ * x.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
      map_rel' := fun {x y} hxy ↦ hadj x.1 x.2 y.1 y.2 hxy }
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩
  have hne : Nonempty
      ((z.map (Equiv.mulLeft φ).toEmbedding : Finset (Equiv.Perm (Fin n))) :
        Set (Equiv.Perm (Fin n))) := by
    rcases hz.2.nonempty with ⟨x₀⟩
    exact ⟨f x₀⟩
  exact
    { preconnected := fun y₁ y₂ ↦ by
        rcases hsurj y₁ with ⟨x₁, rfl⟩
        rcases hsurj y₂ with ⟨x₂, rfl⟩
        rcases hz.2.preconnected x₁ x₂ with ⟨p⟩
        exact ⟨p.map f⟩ }

/-- **Property 5**: re-indexing subcode values by a permutation `φ` that preserves unit
adjacency on every value transition realized in an `m`-cc cluster `z` preserves `IsMCCCluster m`. -/
theorem property5_orderEmb_preserves_isMCCCluster {n m : ℕ} {z : Finset (Equiv.Perm (Fin n))}
    (hz : IsMCCCluster m z) (φ : Equiv.Perm (Fin n))
    (hφ : ∀ u v : Fin n,
      (∃ c₁ ∈ z, ∃ c₂ ∈ z, scmAdj c₁ c₂ ∧ c₂ = valueTransition c₁ u v) →
        (φ u : ℕ) + 1 = (φ v : ℕ) ∨ (φ v : ℕ) + 1 = (φ u : ℕ)) :
    IsMCCCluster m (z.map (Equiv.mulLeft φ).toEmbedding) := by
  refine isMCCCluster_map_mulLeft hz φ fun c₁ hc₁ c₂ hc₂ hadj ↦ ?_
  rcases (scmAdj_def c₁ c₂).mp hadj with ⟨a, ha, hc₂_eq⟩
  let u : Fin n := ⟨a, Nat.lt_of_succ_lt ha⟩
  let v : Fin n := ⟨a + 1, ha⟩
  have hunit := hφ u v ⟨c₁, hc₁, c₂, hc₂, hadj, hc₂_eq⟩
  have hmul : φ * c₂ = valueTransition (φ * c₁) (φ u) (φ v) := by
    rw [hc₂_eq, mul_left_valueTransition]
  rcases hunit with hup | hdown
  · have hb : (φ u : ℕ) + 1 < n := by
      rw [hup]
      exact (φ v).isLt
    have hφu : (⟨(φ u : ℕ), Nat.lt_of_succ_lt hb⟩ : Fin n) = φ u := Fin.ext rfl
    have hφv : (⟨(φ u : ℕ) + 1, hb⟩ : Fin n) = φ v := Fin.ext hup
    refine (scmAdj_def (φ * c₁) (φ * c₂)).mpr ⟨(φ u : ℕ), hb, ?_⟩
    rw [hφu, hφv, hmul]
  · have hb : (φ v : ℕ) + 1 < n := by
      rw [hdown]
      exact (φ u).isLt
    have hφv : (⟨(φ v : ℕ), Nat.lt_of_succ_lt hb⟩ : Fin n) = φ v := Fin.ext rfl
    have hφu : (⟨(φ v : ℕ) + 1, hb⟩ : Fin n) = φ u := Fin.ext hdown
    refine (scmAdj_def (φ * c₁) (φ * c₂)).mpr ⟨(φ v : ℕ), hb, ?_⟩
    rw [hφv, hφu, valueTransition_def, Equiv.swap_comm, ← valueTransition_def, hmul]

end Property5

end Papers.arxiv_2610_37395
