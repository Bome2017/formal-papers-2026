module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lillian Ates, Zachary Chapman, John Estes,
   Tyler Jackson, "Average Steps until Absorption on Random Walks on Sea Dragon Trees",
   arXiv:2604.23379v1, https://arxiv.org/abs/2604.23379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23379.SeaDragons

/-!
# Closed-Form ASUA Theorems for Sea Dragon Families (SD1, SD2, SD3, SD4)

Formalization of the main ASUA classification theorems in Sections 4 and 5 of
Ates–Chapman–Estes–Jackson (`arXiv:2604.23379v1`):

- **Section 4 (`theorems/thm_sd1_revise.tex`, `thm:sd1`)**:
  - `Papers.arxiv_2604_23379.sd1SpineASUA`: unified closed-form formula for the spine ASUA of any
    SD1 tree `sd1Graph n a k` (`T(n, {k_1, ..., k_a})`), valid for arbitrary (not necessarily
    monotone or distinct) leaf attachment functions `k : Fin a → Fin n` and all `0 < n` (`a ≥ 0`).
  - `Papers.arxiv_2604_23379.asua_sd1Graph_spine` and `Papers.arxiv_2604_23379.asua_sd1Graph_leaf`:
    exact ASUA formulas for every spine vertex `.inl i` and pendant leaf `.inr s`.
  - `Papers.arxiv_2604_23379.asua_sd1Graph_spine_section` and
    `Papers.arxiv_2604_23379.asua_sd1Graph_spine_tail`: exact two-branch formulation of `thm:sd1`
    assuming `Monotone k`.
- **Section 5 (`chapters/sd4_sd2sd3.tex`, `thm:sd4`, `thm_sd2`, `thm_sd3`)**:
  - `Papers.arxiv_2604_23379.sd4SpineASUA`: closed-form formula for `T(n, k, (c_1, ..., c_r))`.
  - `Papers.arxiv_2604_23379.asua_sd4Graph_inl_lt`,
    `Papers.arxiv_2604_23379.asua_sd4Graph_inl_ge`, `Papers.arxiv_2604_23379.asua_sd4Graph_stem`:
    exact ASUA values on spine and stem vertices of `sd4Graph`.
  - Amended `thm_sd2` (`Papers.arxiv_2604_23379.asua_sd2Graph_spine_lt`,
    `Papers.arxiv_2604_23379.asua_sd2Graph_spine_ge`, `Papers.arxiv_2604_23379.asua_sd2Graph_leaf`)
    and `thm_sd3` (`Papers.arxiv_2604_23379.asua_sd3Graph_spine_lt`,
    `Papers.arxiv_2604_23379.asua_sd3Graph_spine_ge`, `Papers.arxiv_2604_23379.asua_sd3Graph_stem`),
    using the corrected `+(k - 1)^2` term (`+(k.val : ℝ)^2 - (i.val : ℝ)^2` in `0`-indexed `Fin n`)
    for `1 ≤ i ≤ k - 1`, together with concrete sanity checks and companion counterexamples in
    `ErrataCounterexamples.lean`.

## Main declarations

- `Papers.arxiv_2604_23379.sd1PrefixCount`, `Papers.arxiv_2604_23379.sd1TailSum`,
  `Papers.arxiv_2604_23379.sd1SpineASUA`, `Papers.arxiv_2604_23379.sd1SectionStart`.
- `Papers.arxiv_2604_23379.asua_sd1Graph_spine`, `Papers.arxiv_2604_23379.asua_sd1Graph_leaf`,
  `Papers.arxiv_2604_23379.asua_sd1Graph_spine_section`,
  `Papers.arxiv_2604_23379.asua_sd1Graph_spine_tail`,
  `Papers.arxiv_2604_23379.asua_sd1Graph_of_iso`.
- `Papers.arxiv_2604_23379.sd4SpineASUA`, `Papers.arxiv_2604_23379.asua_sd4Graph`,
  `Papers.arxiv_2604_23379.asua_sd4Graph_inl_lt`, `Papers.arxiv_2604_23379.asua_sd4Graph_inl_ge`,
  `Papers.arxiv_2604_23379.asua_sd4Graph_stem`, `Papers.arxiv_2604_23379.asua_sd4Graph_of_iso`.
- `Papers.arxiv_2604_23379.asua_sd2Graph_spine_lt`,
  `Papers.arxiv_2604_23379.asua_sd2Graph_spine_ge`, `Papers.arxiv_2604_23379.asua_sd2Graph_leaf`,
  `Papers.arxiv_2604_23379.asua_sd2Graph_of_iso`.
- `Papers.arxiv_2604_23379.asua_sd3Graph_spine_lt`,
  `Papers.arxiv_2604_23379.asua_sd3Graph_spine_ge`, `Papers.arxiv_2604_23379.asua_sd3Graph_stem`,
  `Papers.arxiv_2604_23379.asua_sd3Graph_of_iso`.

## Source correspondence

`theorems/thm_sd1_revise.tex` and `chapters/sd4_sd2sd3.tex`:
- Section 4 (`thm:sd1`): `asua_sd1Graph_spine`, `asua_sd1Graph_spine_section`,
  `asua_sd1Graph_spine_tail`, `asua_sd1Graph_leaf`, `asua_sd1Graph_of_iso`.
- Section 5 (`thm:sd4`): `asua_sd4Graph_inl_lt`, `asua_sd4Graph_inl_ge`,
  `asua_sd4Graph_stem`, `asua_sd4Graph_of_iso`.
- Section 5 (`thm_sd2`, amended): `asua_sd2Graph_spine_lt`, `asua_sd2Graph_spine_ge`,
  `asua_sd2Graph_leaf`, `asua_sd2Graph_of_iso`.
- Section 5 (`thm_sd3`, amended): `asua_sd3Graph_spine_lt`, `asua_sd3Graph_spine_ge`,
  `asua_sd3Graph_stem`, `asua_sd3Graph_of_iso`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_23379

/-! ### 0. Shared Path Neighborhood Helpers -/

section PathNeighbors

private lemma neighborFinset_pathGraph_zero (m : ℕ) (hm : 0 < m) :
    (pathGraph (m + 1)).neighborFinset 0 = {⟨1, by omega⟩} := by
  ext w
  rw [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
  dsimp only
  omega

private lemma degree_pathGraph_zero (m : ℕ) (hm : 0 < m) :
    (pathGraph (m + 1)).degree 0 = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_pathGraph_zero m hm, Finset.card_singleton]

private lemma neighborFinset_pathGraph_interior (m : ℕ) {i : Fin (m + 1)}
    (hi0 : 0 < i.val) (him : i.val < m) :
    (pathGraph (m + 1)).neighborFinset i =
      {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
  ext w
  rw [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
    Fin.ext_iff]
  dsimp only
  omega

private lemma degree_pathGraph_interior (m : ℕ) {i : Fin (m + 1)}
    (hi0 : 0 < i.val) (him : i.val < m) :
    (pathGraph (m + 1)).degree i = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_pathGraph_interior m hi0 him,
    Finset.card_pair]
  intro h
  have := congrArg Fin.val h
  dsimp only at this
  omega

end PathNeighbors

/-! ### 1. Exact ASUAs of SD1 Sea Dragons (`thm:sd1`) -/

section SD1ASUA

/-- Number of pendant leaves attached at spine indices `≤ i` (`0`-indexed). -/
@[nolint defsWithUnderscore]
def sd1PrefixCount {n a : ℕ} (k : Fin a → Fin n) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin a ↦ (k j).val ≤ i).card

/-- Tail sum `∑_{i < k_j} (k_j + 1)` (in `1`-indexed spine coordinates) over leaves attached
strictly to the right of spine vertex `i`. -/
@[nolint defsWithUnderscore]
def sd1TailSum {n a : ℕ} (k : Fin a → Fin n) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter fun j : Fin a ↦ i < (k j).val, ((k j : ℝ) + 1)

/-- Unified closed-form ASUA along the spine of an SD1 tree `sd1Graph n a k` absorbed at
`Fin.last (n - 1)`. Valid for arbitrary `k : Fin a → Fin n` without monotonicity. -/
@[nolint defsWithUnderscore]
def sd1SpineASUA (n a : ℕ) (k : Fin a → Fin n) (i : Fin n) : ℝ :=
  (n : ℝ) ^ 2 - ((i : ℝ) + 1) ^ 2 + 2 * ((a : ℝ) - 1) * (n : ℝ) -
    2 * (((sd1PrefixCount k i.val : ℕ) : ℝ) - 1) * ((i : ℝ) + 1) -
    2 * sd1TailSum k i.val

/-- Starting index `k_s` (`0`-indexed, returning `0` at `s = 0` for the paper's `k_0 = 1`)
of section `s` in `thm:sd1`. -/
@[nolint defsWithUnderscore]
def sd1SectionStart {n a : ℕ} (k : Fin a → Fin n) (s : ℕ) : ℕ :=
  if h : 0 < s ∧ s - 1 < a then (k ⟨s - 1, h.2⟩).val else 0

/-- Definitional expansion of `sd1PrefixCount`. -/
theorem sd1PrefixCount_def {n a : ℕ} (k : Fin a → Fin n) (i : ℕ) :
    sd1PrefixCount k i = (Finset.univ.filter fun j : Fin a ↦ (k j).val ≤ i).card := by
  rfl

/-- Definitional expansion of `sd1TailSum`. -/
theorem sd1TailSum_def {n a : ℕ} (k : Fin a → Fin n) (i : ℕ) :
    sd1TailSum k i =
      ∑ j ∈ Finset.univ.filter fun j : Fin a ↦ i < (k j).val, ((k j : ℝ) + 1) := by
  rfl

/-- Definitional expansion of `sd1SpineASUA`. -/
theorem sd1SpineASUA_def (n a : ℕ) (k : Fin a → Fin n) (i : Fin n) :
    sd1SpineASUA n a k i =
      (n : ℝ) ^ 2 - ((i : ℝ) + 1) ^ 2 + 2 * ((a : ℝ) - 1) * (n : ℝ) -
        2 * (((sd1PrefixCount k i.val : ℕ) : ℝ) - 1) * ((i : ℝ) + 1) -
        2 * sd1TailSum k i.val := by
  rfl

/-- Definitional expansion of `sd1SectionStart`. -/
theorem sd1SectionStart_def {n a : ℕ} (k : Fin a → Fin n) (s : ℕ) :
    sd1SectionStart k s =
      if h : 0 < s ∧ s - 1 < a then (k ⟨s - 1, h.2⟩).val else 0 := by
  rfl

private def sd1Mult {n a : ℕ} (k : Fin a → Fin n) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin a ↦ (k j).val = r).card

private lemma sd1Mult_eq_filter_val {n a : ℕ} (k : Fin a → Fin n) (i : Fin n) :
    (Finset.univ.filter fun s : Fin a ↦ k s = i).card = sd1Mult k i.val := by
  rw [sd1Mult]
  have hset : (Finset.univ.filter fun s : Fin a ↦ k s = i) =
      Finset.univ.filter fun j : Fin a ↦ (k j).val = i.val := by
    ext s
    simp [Fin.ext_iff]
  rw [hset]

private lemma sd1PrefixCount_zero {n a : ℕ} (k : Fin a → Fin n) :
    sd1PrefixCount k 0 = sd1Mult k 0 := by
  rw [sd1PrefixCount_def, sd1Mult]
  have hset : (Finset.univ.filter fun j : Fin a ↦ (k j).val ≤ 0) =
      Finset.univ.filter fun j : Fin a ↦ (k j).val = 0 := by
    ext j
    simp
  rw [hset]

private lemma sd1PrefixCount_succ {n a : ℕ} (k : Fin a → Fin n) (r : ℕ) :
    sd1PrefixCount k (r + 1) = sd1PrefixCount k r + sd1Mult k (r + 1) := by
  rw [sd1PrefixCount_def, sd1PrefixCount_def, sd1Mult, ← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter] at hj1 hj2
    omega

private lemma sd1TailSum_eq_succ {n a : ℕ} (k : Fin a → Fin n) (r : ℕ) :
    sd1TailSum k r =
      sd1TailSum k (r + 1) + (sd1Mult k (r + 1) : ℝ) * ((r : ℝ) + 2) := by
  rw [sd1TailSum_def, sd1TailSum_def, sd1Mult]
  have hunion :
      (Finset.univ.filter fun j : Fin a ↦ r < (k j).val) =
        (Finset.univ.filter fun j : Fin a ↦ r + 1 < (k j).val) ∪
          (Finset.univ.filter fun j : Fin a ↦ (k j).val = r + 1) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj :
      Disjoint (Finset.univ.filter fun j : Fin a ↦ r + 1 < (k j).val)
        (Finset.univ.filter fun j : Fin a ↦ (k j).val = r + 1) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter] at hj1 hj2
    omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  have hconst :
      ∑ j ∈ (Finset.univ.filter fun j : Fin a ↦ (k j).val = r + 1), (((k j).val : ℝ) + 1) =
        ∑ _j ∈ (Finset.univ.filter fun j : Fin a ↦ (k j).val = r + 1), ((r : ℝ) + 2) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj : (k j).val = r + 1 := (Finset.mem_filter.mp hj).2
    rw [hkj]
    push_cast
    ring
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

private lemma sd1SpineASUA_last {n : ℕ} (hn : 0 < n) (a : ℕ) (k : Fin a → Fin n) :
    sd1SpineASUA n a k ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 0 := by
  rw [sd1SpineASUA_def]
  have hpre : sd1PrefixCount k (n - 1) = a := by
    rw [sd1PrefixCount_def, Finset.filter_true_of_mem]
    · simp
    · intro j _
      have := (k j).isLt
      omega
  have htail : sd1TailSum k (n - 1) = 0 := by
    rw [sd1TailSum_def, Finset.filter_false_of_mem]
    · simp
    · intro j _
      have := (k j).isLt
      omega
  have hcast : ((⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n) : ℝ) + 1 = (n : ℝ) := by
    change ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ)
    rw [Nat.cast_sub hn]
    ring
  rw [hpre, htail, hcast]
  ring

private lemma sd1SpineASUA_sub_succ {n a : ℕ} (k : Fin a → Fin n) {i j : Fin n}
    (hij : j.val = i.val + 1) :
    sd1SpineASUA n a k i - sd1SpineASUA n a k j =
      2 * ((i : ℝ) + 1) + 2 * (sd1PrefixCount k i.val : ℝ) - 1 := by
  have hj_cast : (j : ℝ) = (i : ℝ) + 1 := by
    rw [hij]
    push_cast
    ring
  rw [sd1SpineASUA_def, sd1SpineASUA_def, hj_cast, hij, sd1PrefixCount_succ, sd1TailSum_eq_succ]
  push_cast
  ring

private lemma sum_sd1Graph_neighborFinset {n a : ℕ} (k : Fin a → Fin n) (i : Fin n)
    (f : Fin n ⊕ Fin a → ℝ) :
    ∑ w ∈ (sd1Graph n a k).neighborFinset (.inl i), f w =
      ∑ j ∈ (pathGraph n).neighborFinset i, f (.inl j) +
        ∑ s ∈ Finset.univ.filter fun s : Fin a ↦ k s = i, f (.inr s) := by
  rw [neighborFinset_sd1Graph_inl, Finset.sum_union, Finset.sum_map, Finset.sum_map]
  · rfl
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hw1 hw2
    obtain ⟨_, _, rfl⟩ := hw1
    obtain ⟨_, _, h⟩ := hw2
    cases h

/-- **Exact spine ASUA of an SD1 sea dragon (`thm:sd1`, unified general form).**
For any `0 < n`, `a : ℕ`, and arbitrary leaf attachment map `k : Fin a → Fin n`, starting at
spine vertex `.inl i` with absorbing vertex `.inl ⟨n - 1, _⟩`,
`asua (sd1Graph n a k) (.inl i) (.inl ⟨n - 1, _⟩) = sd1SpineASUA n a k i`. -/
theorem asua_sd1Graph_spine (n : ℕ) (hn : 0 < n) (a : ℕ) (k : Fin a → Fin n) (i : Fin n) :
    asua (sd1Graph n a k) (.inl i) (.inl ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) =
      sd1SpineASUA n a k i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let u : Fin (m + 1) ⊕ Fin a := .inl ⟨m + 1 - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let f : Fin (m + 1) ⊕ Fin a → ℝ
    | .inl x => sd1SpineASUA (m + 1) a k x
    | .inr s => sd1SpineASUA (m + 1) a k (k s) + 1
  have hzero : f u = 0 := sd1SpineASUA_last hn a k
  have hpoisson : ∀ v ≠ u, f v =
      1 + ((sd1Graph (m + 1) a k).degree v : ℝ)⁻¹ *
        ∑ w ∈ (sd1Graph (m + 1) a k).neighborFinset v, f w := fun v hvu ↦ by
    rcases v with x | s
    · have hxm : x.val < m := by
        have hne : x ≠ ⟨m + 1 - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
          fun h ↦ hvu (congrArg Sum.inl h)
        have hlt := x.isLt
        by_contra hge
        exact hne (Fin.ext (by dsimp only; omega))
      have hmpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hxm
      rw [degree_sd1Graph_inl, sum_sd1Graph_neighborFinset, sd1Mult_eq_filter_val]
      have hleaf :
          ∑ s ∈ Finset.univ.filter (fun s : Fin a ↦ k s = x), f (.inr s) =
            (sd1Mult k x.val : ℝ) * (sd1SpineASUA (m + 1) a k x + 1) := by
        have hconst :
            ∑ s ∈ Finset.univ.filter (fun s : Fin a ↦ k s = x), f (.inr s) =
              ∑ _s ∈ Finset.univ.filter (fun s : Fin a ↦ k s = x),
                (sd1SpineASUA (m + 1) a k x + 1) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hks : k s = x := (Finset.mem_filter.mp hs).2
          simp [f, hks]
        rw [hconst, Finset.sum_const, sd1Mult_eq_filter_val, nsmul_eq_mul]
      rw [hleaf]
      rcases Nat.eq_zero_or_pos x.val with hx0 | hxpos
      · have hx_eq : x = 0 := Fin.ext hx0
        subst hx_eq
        have hx1 : (⟨1, by omega⟩ : Fin (m + 1)).val = (0 : Fin (m + 1)).val + 1 := by simp
        have hdiff := sd1SpineASUA_sub_succ k hx1
        rw [Fin.val_zero, sd1PrefixCount_zero] at hdiff
        simp only [Nat.cast_zero, zero_add] at hdiff
        rw [neighborFinset_pathGraph_zero m hmpos, Finset.sum_singleton,
          degree_pathGraph_zero m hmpos]
        have h1 : f (.inl ⟨1, by omega⟩) = f (.inl 0) - (1 + 2 * (sd1Mult k 0 : ℝ)) := by
          change sd1SpineASUA (m + 1) a k ⟨1, by omega⟩ =
            sd1SpineASUA (m + 1) a k 0 - (1 + 2 * (sd1Mult k 0 : ℝ))
          linarith
        rw [Fin.val_zero, h1]
        have hne0 : 1 + (sd1Mult k 0 : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hne0]
        change (sd1SpineASUA (m + 1) a k 0) * (1 + (sd1Mult k 0 : ℝ)) = _
        ring
      · have hx1 : (⟨x.val + 1, by omega⟩ : Fin (m + 1)).val = x.val + 1 := rfl
        have hxp : x.val = (⟨x.val - 1, by omega⟩ : Fin (m + 1)).val + 1 := by
          dsimp only; omega
        have hdiffR := sd1SpineASUA_sub_succ k hx1
        have hdiffL := sd1SpineASUA_sub_succ k hxp
        have hpre : sd1PrefixCount k x.val = sd1PrefixCount k (x.val - 1) + sd1Mult k x.val := by
          simpa [Nat.sub_add_cancel hxpos] using sd1PrefixCount_succ k (x.val - 1)
        have hpair_ne : (⟨x.val - 1, by omega⟩ : Fin (m + 1)) ≠ ⟨x.val + 1, by omega⟩ := by
          intro h
          have := congrArg Fin.val h
          dsimp only at this
          omega
        rw [neighborFinset_pathGraph_interior m hxpos hxm, Finset.sum_pair hpair_ne,
          degree_pathGraph_interior m hxpos hxm]
        have hL_val : f (.inl ⟨x.val - 1, by omega⟩) =
            f (.inl x) + (2 * (x : ℝ) + 2 * (sd1PrefixCount k (x.val - 1) : ℝ) - 1) := by
          change sd1SpineASUA (m + 1) a k ⟨x.val - 1, by omega⟩ =
            sd1SpineASUA (m + 1) a k x +
              (2 * (x : ℝ) + 2 * (sd1PrefixCount k (x.val - 1) : ℝ) - 1)
          dsimp only at hdiffL
          have hcast : ((⟨x.val - 1, by omega⟩ : Fin (m + 1)) : ℝ) + 1 = (x : ℝ) := by
            change ((x.val - 1 : ℕ) : ℝ) + 1 = (x.val : ℝ)
            rw [Nat.cast_sub hxpos]
            ring
          rw [hcast] at hdiffL
          linarith
        have hR_val : f (.inl ⟨x.val + 1, by omega⟩) =
            f (.inl x) - (2 * ((x : ℝ) + 1) + 2 * (sd1PrefixCount k x.val : ℝ) - 1) := by
          change sd1SpineASUA (m + 1) a k ⟨x.val + 1, by omega⟩ =
            sd1SpineASUA (m + 1) a k x -
              (2 * ((x : ℝ) + 1) + 2 * (sd1PrefixCount k x.val : ℝ) - 1)
          linarith
        rw [hL_val, hR_val, hpre]
        have hne0 : 2 + (sd1Mult k x.val : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hne0]
        change (sd1SpineASUA (m + 1) a k x) * (2 + (sd1Mult k x.val : ℝ)) = _
        ring
    · rw [degree_sd1Graph_inr, neighborFinset_sd1Graph_inr, Finset.sum_singleton]
      simp only [Nat.cast_one, inv_one, one_mul, f]
      ring
  exact (asua_eq_of_poisson_neighborFinset (connected_sd1Graph hn a k) hzero hpoisson (.inl i)).symm

/-- **Exact pendant-leaf ASUA of an SD1 sea dragon.**
For any `0 < n` and leaf index `s : Fin a`,
`asua (sd1Graph n a k) (.inr s) (.inl ⟨n - 1, _⟩) = sd1SpineASUA n a k (k s) + 1`. -/
theorem asua_sd1Graph_leaf (n : ℕ) (hn : 0 < n) (a : ℕ) (k : Fin a → Fin n) (s : Fin a) :
    asua (sd1Graph n a k) (.inr s) (.inl ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) =
      sd1SpineASUA n a k (k s) + 1 := by
  rw [asua_eq_add_one_of_neighborFinset_eq_singleton (connected_sd1Graph hn a k)
    (neighborFinset_sd1Graph_inr k s) (by simp), asua_sd1Graph_spine n hn a k (k s)]

private lemma sd1SpineASUA_eq_section {n a : ℕ} {k : Fin a → Fin n} (hk : Monotone k)
    (s : Fin a) {i : Fin n} (hlo : sd1SectionStart k s.val ≤ i.val) (hhi : i.val ≤ (k s).val) :
    sd1SpineASUA n a k i =
      (n : ℝ) ^ 2 - ((i : ℝ) + 1) ^ 2 + 2 * ((a : ℝ) - 1) * (n : ℝ) -
        2 * ((s.val : ℝ) - 1) * ((i : ℝ) + 1) -
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin a ↦ s.val ≤ j.val), ((k j : ℝ) + 1) := by
  let L : Finset (Fin a) := Finset.univ.filter fun j ↦ j.val < s.val
  let E : Finset (Fin a) := Finset.univ.filter fun j ↦ s.val ≤ j.val ∧ (k j).val ≤ i.val
  let R : Finset (Fin a) := Finset.univ.filter fun j ↦ s.val ≤ j.val ∧ i.val < (k j).val
  have hL_le : ∀ j ∈ L, (k j).val ≤ i.val := fun j hj ↦ by
    have hjs : j.val < s.val := (Finset.mem_filter.mp hj).2
    have hspos : 0 < s.val := lt_of_le_of_lt (Nat.zero_le _) hjs
    have hs1 : s.val - 1 < a := by omega
    have hsec : sd1SectionStart k s.val = (k ⟨s.val - 1, hs1⟩).val := by
      rw [sd1SectionStart_def]
      split_ifs with h
      · rfl
      · exact absurd ⟨hspos, hs1⟩ h
    have hjm : j ≤ ⟨s.val - 1, hs1⟩ := Fin.mk_le_mk.mpr (by omega)
    have hkj := Fin.mk_le_mk.mp (hk hjm)
    omega
  have hE_eq : ∀ j ∈ E, (k j).val = i.val := fun j hj ↦ by
    obtain ⟨hsj, hkj_le⟩ := (Finset.mem_filter.mp hj).2
    have hsk : (k s).val ≤ (k j).val := Fin.mk_le_mk.mp (hk (Fin.mk_le_mk.mpr hsj))
    omega
  have hpre_split : (Finset.univ.filter fun j : Fin a ↦ (k j).val ≤ i.val) = L ∪ E := by
    ext j
    simp only [L, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hkj
      by_cases hj : j.val < s.val
      · exact Or.inl hj
      · exact Or.inr ⟨by omega, hkj⟩
    · rintro (hj | ⟨_, hkj⟩)
      · exact hL_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      · exact hkj
  have hdisj_LE : Disjoint L E := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [L, E, Finset.mem_filter] at hj1 hj2
    omega
  have hL_card : L.card = s.val := by
    have himg : L = (Finset.univ : Finset (Fin s.val)).map
        ⟨fun t ↦ ⟨t.val, lt_trans t.isLt s.isLt⟩, fun t₁ t₂ h ↦
          Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext j
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hj
        exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
      · rintro ⟨t, rfl⟩
        exact t.isLt
    rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hpre : sd1PrefixCount k i.val = s.val + E.card := by
    rw [sd1PrefixCount_def, hpre_split, Finset.card_union_of_disjoint hdisj_LE, hL_card]
  have htail_eq : (Finset.univ.filter fun j : Fin a ↦ i.val < (k j).val) = R := by
    ext j
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      refine ⟨?_, hlt⟩
      by_contra hnot
      have hkj := hL_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩)
      omega
    · exact And.right
  have htail : sd1TailSum k i.val = ∑ j ∈ R, ((k j : ℝ) + 1) := by
    rw [sd1TailSum_def, htail_eq]
  have hER_union : (Finset.univ.filter fun j : Fin a ↦ s.val ≤ j.val) = E ∪ R := by
    ext j
    simp only [E, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj_ER : Disjoint E R := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [E, R, Finset.mem_filter] at hj1 hj2
    omega
  have hE_sum : (E.card : ℝ) * ((i : ℝ) + 1) = ∑ j ∈ E, ((k j : ℝ) + 1) := by
    have hconst : ∑ j ∈ E, ((k j : ℝ) + 1) = ∑ _j ∈ E, ((i : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hE_eq j hj]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [sd1SpineASUA_def, hpre, htail, hER_union, Finset.sum_union hdisj_ER, ← hE_sum]
  push_cast
  ring

/-- **Exact section-form of `thm:sd1`.** Under `Monotone k`, if `s : Fin a` (`0 ≤ s ≤ a - 1`) and
spine vertex `i` satisfies `k_s ≤ i ≤ k_{s+1}` (`sd1SectionStart k s.val ≤ i.val ≤ (k s).val`),
then `t(v_{i+1}) = n^2 - (i + 1)^2 + 2(a - 1)n - 2(s - 1)(i + 1) - 2 ∑_{s ≤ j} ((k j) + 1)`. -/
theorem asua_sd1Graph_spine_section (n : ℕ) (hn : 0 < n) (a : ℕ) {k : Fin a → Fin n}
    (hk : Monotone k) (s : Fin a) {i : Fin n}
    (hlo : sd1SectionStart k s.val ≤ i.val) (hhi : i.val ≤ (k s).val) :
    asua (sd1Graph n a k) (.inl i) (.inl ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) =
      (n : ℝ) ^ 2 - ((i : ℝ) + 1) ^ 2 + 2 * ((a : ℝ) - 1) * (n : ℝ) -
        2 * ((s.val : ℝ) - 1) * ((i : ℝ) + 1) -
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin a ↦ s.val ≤ j.val), ((k j : ℝ) + 1) := by
  rw [asua_sd1Graph_spine n hn a k i, sd1SpineASUA_eq_section hk s hlo hhi]

/-- **Exact tail-form of `thm:sd1`.** Whenever every leaf attachment index satisfies
`(k j).val ≤ i.val` (corresponding to `k_a ≤ i + 1 ≤ n - 1`, and including `a = 0`),
`t(v_{i+1}) = n^2 - (i + 1)^2 + 2(a - 1)(n - (i + 1))`. -/
theorem asua_sd1Graph_spine_tail (n : ℕ) (hn : 0 < n) (a : ℕ) (k : Fin a → Fin n) {i : Fin n}
    (hi : ∀ j : Fin a, (k j).val ≤ i.val) :
    asua (sd1Graph n a k) (.inl i) (.inl ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) =
      (n : ℝ) ^ 2 - ((i : ℝ) + 1) ^ 2 + 2 * ((a : ℝ) - 1) * ((n : ℝ) - ((i : ℝ) + 1)) := by
  rw [asua_sd1Graph_spine n hn a k i, sd1SpineASUA_def]
  have hpre : sd1PrefixCount k i.val = a := by
    rw [sd1PrefixCount_def, Finset.filter_true_of_mem]
    · simp
    · intro j _; exact hi j
  have htail : sd1TailSum k i.val = 0 := by
    rw [sd1TailSum_def, Finset.filter_false_of_mem]
    · simp
    · intro j _; exact Nat.not_lt.mpr (hi j)
  rw [hpre, htail]
  ring

/-- **Isomorphism-transfer form of `thm:sd1`.** -/
theorem asua_sd1Graph_of_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hn : 0 < n) (a : ℕ) (k : Fin a → Fin n) (e : G ≃g sd1Graph n a k)
    (v : V) (i : Fin n) (hv : e v = .inl i) :
    asua G v (e.symm (.inl ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)) = sd1SpineASUA n a k i := by
  have heq := Iso.asua_eq e v (e.symm (.inl ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩))
  rw [RelIso.apply_symm_apply, hv, asua_sd1Graph_spine n hn] at heq
  exact heq.symm

end SD1ASUA

/-! ### 2. Exact ASUAs of SD4, SD2, and SD3 Sea Dragons (`thm:sd4`, repaired SD2/SD3) -/

section SD4ASUA

/-- Closed-form spine ASUA of an SD4 sea dragon `sd4Graph n k r c` with total stem length `d`,
absorbing at `.inl ⟨n - 1, _⟩` (`0`-indexed `i k : Fin n`). -/
@[nolint defsWithUnderscore]
def sd4SpineASUA (n : ℕ) (k : Fin n) (d : ℕ) (i : Fin n) : ℝ :=
  if i.val < k.val then
    (n : ℝ) ^ 2 - ((k : ℝ) + 1) ^ 2 +
      2 * ((d : ℝ) - 1) * ((n : ℝ) - ((k : ℝ) + 1)) + (k : ℝ) ^ 2 - (i : ℝ) ^ 2
  else
    (n : ℝ) ^ 2 - ((i : ℝ) + 1) ^ 2 + 2 * ((d : ℝ) - 1) * ((n : ℝ) - ((i : ℝ) + 1))

/-- Definitional expansion of `sd4SpineASUA`. -/
theorem sd4SpineASUA_def (n : ℕ) (k : Fin n) (d : ℕ) (i : Fin n) :
    sd4SpineASUA n k d i =
      if i.val < k.val then
        (n : ℝ) ^ 2 - ((k : ℝ) + 1) ^ 2 +
          2 * ((d : ℝ) - 1) * ((n : ℝ) - ((k : ℝ) + 1)) + (k : ℝ) ^ 2 - (i : ℝ) ^ 2
      else
        (n : ℝ) ^ 2 - ((i : ℝ) + 1) ^ 2 + 2 * ((d : ℝ) - 1) * ((n : ℝ) - ((i : ℝ) + 1)) := by
  rfl

private lemma sd4SpineASUA_last {n : ℕ} (hn : 0 < n) (k : Fin n) (d : ℕ) :
    sd4SpineASUA n k d ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 0 := by
  have hk_le : ¬ n - 1 < k.val := by have := k.isLt; omega
  have hcast : ((⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n) : ℝ) + 1 = (n : ℝ) := by
    change ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ)
    rw [Nat.cast_sub hn]
    ring
  rw [sd4SpineASUA_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk_le, hcast]
  ring

private lemma sd4SpineASUA_sub_succ_lt {n : ℕ} {k i j : Fin n} (d : ℕ)
    (hik : i.val < k.val) (hij : j.val = i.val + 1) :
    sd4SpineASUA n k d i - sd4SpineASUA n k d j = 2 * (i : ℝ) + 1 := by
  rw [sd4SpineASUA_def, sd4SpineASUA_def, ite_eq_left_iff.mpr fun h ↦ absurd hik h]
  have hj_cast : (j : ℝ) = (i : ℝ) + 1 := by
    rw [hij]
    push_cast
    ring
  by_cases hjk : j.val < k.val
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjk h, hj_cast]
    ring
  · have hjk_eq : j.val = k.val := by omega
    have hk_cast : (k : ℝ) = (i : ℝ) + 1 := by
      rw [← hjk_eq, hij]
      push_cast
      ring
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, hk_cast, hj_cast]
    ring

private lemma sd4SpineASUA_sub_succ_ge {n : ℕ} {k i j : Fin n} (d : ℕ)
    (hki : k.val ≤ i.val) (hij : j.val = i.val + 1) :
    sd4SpineASUA n k d i - sd4SpineASUA n k d j = 2 * (i : ℝ) + 2 * (d : ℝ) + 1 := by
  have hik : ¬ i.val < k.val := by omega
  have hjk : ¬ j.val < k.val := by omega
  have hj_cast : (j : ℝ) = (i : ℝ) + 1 := by
    rw [hij]
    push_cast
    ring
  rw [sd4SpineASUA_def, sd4SpineASUA_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hik,
    ite_eq_right_iff.mpr fun h ↦ absurd h hjk, hj_cast]
  ring

private lemma sd4SpineASUA_at_k {n : ℕ} (k : Fin n) (d : ℕ) :
    sd4SpineASUA n k d k =
      (n : ℝ) ^ 2 - ((k : ℝ) + 1) ^ 2 + 2 * ((d : ℝ) - 1) * ((n : ℝ) - ((k : ℝ) + 1)) := by
  rw [sd4SpineASUA_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]

private lemma sd4_stem_poisson {n : ℕ} {k : Fin n} {r : ℕ} {c : Fin r → ℕ} (d : ℕ)
    (f : Fin n ⊕ (Σ i : Fin r, Fin (c i)) → ℝ)
    (hf_k : f (.inl k) = sd4SpineASUA n k d k)
    (hf_stem : ∀ q (y : Fin (c q)),
      f (.inr ⟨q, y⟩) = sd4SpineASUA n k d k + (c q : ℝ) ^ 2 - (y : ℝ) ^ 2)
    (q : Fin r) (y : Fin (c q)) :
    f (.inr ⟨q, y⟩) =
      1 + ((sd4Graph n k r c).degree (.inr ⟨q, y⟩) : ℝ)⁻¹ *
        ∑ w ∈ (sd4Graph n k r c).neighborFinset (.inr ⟨q, y⟩), f w := by
  have hq : 0 < c q := Nat.zero_lt_of_lt y.isLt
  have hstem := sd4Stem_isStem (n := n) (k := k) (r := r) (c := c) q hq
  rcases Nat.eq_zero_or_pos y.val with hy0 | hypos
  · have hy_eq : y = ⟨0, hq⟩ := Fin.ext hy0
    subst hy_eq
    have hdeg := hstem.degree_zero
    have hN : (sd4Graph n k r c).neighborFinset (.inr ⟨q, ⟨0, hq⟩⟩) =
        {if h : 1 < c q then .inr ⟨q, ⟨1, h⟩⟩ else .inl k} := by
      ext w
      rw [mem_neighborFinset, Finset.mem_singleton, ← mem_neighborSet, hstem.neighborSet_zero,
        Set.mem_singleton_iff]
    rw [hdeg, hN, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul, hf_stem]
    split_ifs with h1
    · rw [hf_stem]
      change sd4SpineASUA n k d k + (c q : ℝ) ^ 2 - ((0 : ℕ) : ℝ) ^ 2 =
        1 + (sd4SpineASUA n k d k + (c q : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2)
      push_cast
      ring
    · have hcq1 : (c q : ℝ) = 1 := by exact_mod_cast (by omega : c q = 1)
      rw [hf_k, hcq1]
      change sd4SpineASUA n k d k + 1 ^ 2 - ((0 : ℕ) : ℝ) ^ 2 = 1 + sd4SpineASUA n k d k
      push_cast
      ring
  · obtain ⟨j, hj⟩ : ∃ j, y.val = j + 1 := ⟨y.val - 1, by omega⟩
    have hj1 : j + 1 < c q := by omega
    have hy_eq : y = ⟨j + 1, hj1⟩ := Fin.ext hj
    subst hy_eq
    have hdeg := hstem.degree_succ hj1
    have hN : (sd4Graph n k r c).neighborFinset (.inr ⟨q, ⟨j + 1, hj1⟩⟩) =
        {.inr ⟨q, ⟨j, by omega⟩⟩,
          if h : j + 2 < c q then .inr ⟨q, ⟨j + 2, h⟩⟩ else .inl k} := by
      ext w
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, ← mem_neighborSet,
        hstem.neighborSet_succ j hj1, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hne : (.inr ⟨q, ⟨j, by omega⟩⟩ : Fin n ⊕ Σ i : Fin r, Fin (c i)) ≠
        if h : j + 2 < c q then .inr ⟨q, ⟨j + 2, h⟩⟩ else .inl k := by
      split_ifs with h2
      · intro h
        obtain ⟨_, hjv⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
        have hv := congrArg Fin.val (eq_of_heq hjv)
        dsimp only at hv
        omega
      · simp
    rw [hdeg, hN, Finset.sum_pair hne, hf_stem]
    split_ifs with h2
    · rw [hf_stem, hf_stem]
      change sd4SpineASUA n k d k + (c q : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ) ^ 2 =
        1 + ((2 : ℕ) : ℝ)⁻¹ *
          ((sd4SpineASUA n k d k + (c q : ℝ) ^ 2 - (j : ℝ) ^ 2) +
            (sd4SpineASUA n k d k + (c q : ℝ) ^ 2 - ((j + 2 : ℕ) : ℝ) ^ 2))
      push_cast
      ring
    · have hcq : (c q : ℝ) = ((j + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : c q = j + 2)
      rw [hf_stem, hf_k, hcq]
      change sd4SpineASUA n k d k + ((j + 2 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ) ^ 2 =
        1 + ((2 : ℕ) : ℝ)⁻¹ *
          ((sd4SpineASUA n k d k + ((j + 2 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2) +
            sd4SpineASUA n k d k)
      push_cast
      ring

private lemma sum_sd4_branches (n : ℕ) (k : Fin n) (r : ℕ) (c : Fin r → ℕ)
    (f : Fin n ⊕ (Σ i : Fin r, Fin (c i)) → ℝ)
    (hf_stem : ∀ q (y : Fin (c q)),
      f (.inr ⟨q, y⟩) =
        sd4SpineASUA n k (∑ i : Fin r, c i) k + (c q : ℝ) ^ 2 - (y : ℝ) ^ 2) :
    ∑ w ∈ ((Finset.univ.filter fun q : Fin r ↦ 0 < c q).attach.image fun q ↦
        (.inr ⟨q.1, ⟨c q.1 - 1,
          Nat.sub_lt (Finset.mem_filter.mp q.2 : q.1 ∈ Finset.univ ∧ 0 < c q.1).2
            Nat.zero_lt_one⟩⟩ : Fin n ⊕ Σ i : Fin r, Fin (c i))), f w =
      ((Finset.univ.filter fun q : Fin r ↦ 0 < c q).card : ℝ) *
          sd4SpineASUA n k (∑ i : Fin r, c i) k +
        2 * ((∑ i : Fin r, c i : ℕ) : ℝ) -
        ((Finset.univ.filter fun q : Fin r ↦ 0 < c q).card : ℝ) := by
  rw [Finset.sum_image]
  swap
  · rintro ⟨q₁, _⟩ _ ⟨q₂, _⟩ _ h
    obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
    rfl
  have hpoint : ∀ q ∈ (Finset.univ.filter fun q : Fin r ↦ 0 < c q).attach,
      f (.inr ⟨q.1, ⟨c q.1 - 1,
        Nat.sub_lt (Finset.mem_filter.mp q.2 : q.1 ∈ Finset.univ ∧ 0 < c q.1).2
          Nat.zero_lt_one⟩⟩) =
        sd4SpineASUA n k (∑ i : Fin r, c i) k + 2 * (c q.1 : ℝ) - 1 := by
    intro q _
    have hpos : 0 < c q.1 := (Finset.mem_filter.mp q.2).2
    rw [hf_stem]
    have hcast : ((⟨c q.1 - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ : Fin (c q.1)) : ℝ) =
        (c q.1 : ℝ) - 1 := by
      change ((c q.1 - 1 : ℕ) : ℝ) = (c q.1 : ℝ) - 1
      rw [Nat.cast_sub hpos]
      ring
    rw [hcast]
    ring
  rw [Finset.sum_congr rfl hpoint]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_attach, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hsum_pos : ∑ q ∈ (Finset.univ.filter fun q : Fin r ↦ 0 < c q).attach, (c q.1 : ℝ) =
      ((∑ i : Fin r, c i : ℕ) : ℝ) := by
    rw [Finset.sum_attach (Finset.univ.filter fun q : Fin r ↦ 0 < c q) (fun q ↦ (c q : ℝ)),
      ← Nat.cast_sum]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin r ↦ 0 < c q) c]
    have hzero : ∑ q ∈ Finset.univ.filter (fun q : Fin r ↦ ¬ 0 < c q), c q = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have := (Finset.mem_filter.mp hq).2
      omega
    omega
  rw [hsum_pos]

private lemma sd4_spine_poisson_eq_hub (m : ℕ) (k : Fin (m + 1)) (r : ℕ) (c : Fin r → ℕ)
    (f : Fin (m + 1) ⊕ (Σ i : Fin r, Fin (c i)) → ℝ)
    (hf_inl : ∀ i : Fin (m + 1), f (.inl i) = sd4SpineASUA (m + 1) k (∑ q : Fin r, c q) i)
    (hf_stem : ∀ q (y : Fin (c q)),
      f (.inr ⟨q, y⟩) =
        sd4SpineASUA (m + 1) k (∑ q : Fin r, c q) k + (c q : ℝ) ^ 2 - (y : ℝ) ^ 2)
    (hkm : k.val < m) :
    f (.inl k) =
      1 + ((sd4Graph (m + 1) k r c).degree (.inl k) : ℝ)⁻¹ *
        ∑ z ∈ (sd4Graph (m + 1) k r c).neighborFinset (.inl k), f z := by
  let d := ∑ q : Fin r, c q
  have hmpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hkm
  have hdisj : Disjoint
      (((pathGraph (m + 1)).neighborFinset k).map ⟨.inl, Sum.inl_injective⟩)
      ((Finset.univ.filter fun q : Fin r ↦ 0 < c q).attach.image fun q ↦
        (.inr ⟨q.1, ⟨c q.1 - 1,
          Nat.sub_lt (Finset.mem_filter.mp q.2 : q.1 ∈ Finset.univ ∧ 0 < c q.1).2
            Nat.zero_lt_one⟩⟩ : Fin (m + 1) ⊕ Σ i : Fin r, Fin (c i))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_map, Finset.mem_image] at hz1 hz2
    obtain ⟨_, _, rfl⟩ := hz1
    obtain ⟨_, _, h⟩ := hz2
    cases h
  rw [degree_sd4Graph_inl_eq, neighborFinset_sd4Graph_inl_eq, Finset.sum_union hdisj,
    Finset.sum_map, sum_sd4_branches _ k r c f hf_stem]
  let bcard : ℕ := (Finset.univ.filter fun q : Fin r ↦ 0 < c q).card
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hk_eq : k = 0 := Fin.ext hk0
    subst hk_eq
    have hi1 : (⟨1, by omega⟩ : Fin (m + 1)).val = (0 : Fin (m + 1)).val + 1 := by simp
    have hdiff := sd4SpineASUA_sub_succ_ge (k := (0 : Fin (m + 1))) d (le_refl _) hi1
    have h1 : f (.inl ⟨1, by omega⟩) = f (.inl 0) - (2 * (d : ℝ) + 1) := by
      rw [hf_inl, hf_inl]
      have h0c : ((0 : Fin (m + 1)) : ℝ) = 0 := by simp
      rw [h0c] at hdiff
      linarith
    rw [neighborFinset_pathGraph_zero m hmpos, Finset.sum_singleton,
      degree_pathGraph_zero m hmpos]
    change f (.inl 0) = 1 + ((1 + bcard : ℕ) : ℝ)⁻¹ *
      (f (.inl ⟨1, by omega⟩) +
        ((bcard : ℝ) * sd4SpineASUA (m + 1) 0 d 0 + 2 * (d : ℝ) - (bcard : ℝ)))
    rw [h1, hf_inl]
    have hdeg_pos : (1 : ℝ) + (bcard : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hdeg_pos]
    ring
  · have hi1 : (⟨k.val + 1, by omega⟩ : Fin (m + 1)).val = k.val + 1 := rfl
    have hip : k.val = (⟨k.val - 1, by omega⟩ : Fin (m + 1)).val + 1 := by
      dsimp only; omega
    have hdiffR := sd4SpineASUA_sub_succ_ge d (le_refl k.val) hi1
    have hdiffL := sd4SpineASUA_sub_succ_lt d (k := k) (by dsimp only; omega) hip
    have hpair_ne : (⟨k.val - 1, by omega⟩ : Fin (m + 1)) ≠ ⟨k.val + 1, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      dsimp only at this
      omega
    have hL : f (.inl ⟨k.val - 1, by omega⟩) = f (.inl k) + (2 * (k : ℝ) - 1) := by
      rw [hf_inl, hf_inl]
      have hcast : ((⟨k.val - 1, by omega⟩ : Fin (m + 1)) : ℝ) = (k : ℝ) - 1 := by
        change ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1
        rw [Nat.cast_sub hkpos]
        ring
      rw [hcast] at hdiffL
      linarith
    have hR : f (.inl ⟨k.val + 1, by omega⟩) =
        f (.inl k) - (2 * (k : ℝ) + 2 * (d : ℝ) + 1) := by
      rw [hf_inl, hf_inl]
      linarith
    rw [neighborFinset_pathGraph_interior m hkpos hkm, Finset.sum_pair hpair_ne,
      degree_pathGraph_interior m hkpos hkm]
    change f (.inl k) = 1 + ((2 + bcard : ℕ) : ℝ)⁻¹ *
      ((f (.inl ⟨k.val - 1, by omega⟩) + f (.inl ⟨k.val + 1, by omega⟩)) +
        ((bcard : ℝ) * sd4SpineASUA (m + 1) k d k + 2 * (d : ℝ) - (bcard : ℝ)))
    rw [hL, hR, hf_inl]
    have hdeg_pos : (2 : ℝ) + (bcard : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hdeg_pos]
    ring

private lemma sd4_spine_poisson_ne_hub (m : ℕ) (k i : Fin (m + 1)) (r : ℕ) (c : Fin r → ℕ)
    (f : Fin (m + 1) ⊕ (Σ i : Fin r, Fin (c i)) → ℝ)
    (hf_inl : ∀ j : Fin (m + 1), f (.inl j) = sd4SpineASUA (m + 1) k (∑ q : Fin r, c q) j)
    (him : i.val < m) (hik : i ≠ k) :
    f (.inl i) =
      1 + ((sd4Graph (m + 1) k r c).degree (.inl i) : ℝ)⁻¹ *
        ∑ z ∈ (sd4Graph (m + 1) k r c).neighborFinset (.inl i), f z := by
  let d := ∑ q : Fin r, c q
  have hmpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) him
  rw [degree_sd4Graph_inl_ne hik, neighborFinset_sd4Graph_inl_ne hik, Finset.sum_map]
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    have hik_lt : (0 : Fin (m + 1)).val < k.val := by
      have hne : k.val ≠ 0 := fun h ↦ hik (Fin.ext h.symm)
      rw [Fin.val_zero]
      omega
    have hi1 : (⟨1, by omega⟩ : Fin (m + 1)).val = (0 : Fin (m + 1)).val + 1 := by simp
    have hdiff := sd4SpineASUA_sub_succ_lt d hik_lt hi1
    have h1 : f (.inl ⟨1, by omega⟩) = f (.inl 0) - 1 := by
      rw [hf_inl, hf_inl]
      have h0c : ((0 : Fin (m + 1)) : ℝ) = 0 := by simp
      rw [h0c] at hdiff
      linarith
    rw [neighborFinset_pathGraph_zero m hmpos, Finset.sum_singleton,
      degree_pathGraph_zero m hmpos]
    change f (.inl 0) = 1 + ((1 : ℕ) : ℝ)⁻¹ * f (.inl ⟨1, by omega⟩)
    rw [h1]
    push_cast
    ring
  · have hi1 : (⟨i.val + 1, by omega⟩ : Fin (m + 1)).val = i.val + 1 := rfl
    have hip : i.val = (⟨i.val - 1, by omega⟩ : Fin (m + 1)).val + 1 := by
      dsimp only; omega
    have hpair_ne : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ≠ ⟨i.val + 1, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      dsimp only at this
      omega
    rw [neighborFinset_pathGraph_interior m hipos him, Finset.sum_pair hpair_ne,
      degree_pathGraph_interior m hipos him]
    change f (.inl i) =
      1 + ((2 : ℕ) : ℝ)⁻¹ * (f (.inl ⟨i.val - 1, by omega⟩) + f (.inl ⟨i.val + 1, by omega⟩))
    rcases lt_or_gt_of_ne hik with hik_lt | hik_gt
    · have hik' : i.val < k.val := Fin.lt_def.mp hik_lt
      have hip' : (⟨i.val - 1, by omega⟩ : Fin (m + 1)).val < k.val := by
        dsimp only; omega
      have hdiffR := sd4SpineASUA_sub_succ_lt d hik' hi1
      have hdiffL := sd4SpineASUA_sub_succ_lt d (k := k) hip' hip
      have hL : f (.inl ⟨i.val - 1, by omega⟩) = f (.inl i) + (2 * (i : ℝ) - 1) := by
        rw [hf_inl, hf_inl]
        have hcast : ((⟨i.val - 1, by omega⟩ : Fin (m + 1)) : ℝ) = (i : ℝ) - 1 := by
          change ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1
          rw [Nat.cast_sub hipos]
          ring
        rw [hcast] at hdiffL
        linarith
      have hR : f (.inl ⟨i.val + 1, by omega⟩) = f (.inl i) - (2 * (i : ℝ) + 1) := by
        rw [hf_inl, hf_inl]
        linarith
      rw [hL, hR]
      push_cast
      ring
    · have hik' : k.val < i.val := Fin.lt_def.mp hik_gt
      have hdiffR := sd4SpineASUA_sub_succ_ge d hik'.le hi1
      have hdiffL := sd4SpineASUA_sub_succ_ge d (k := k) (by dsimp only; omega) hip
      have hL : f (.inl ⟨i.val - 1, by omega⟩) =
          f (.inl i) + (2 * (i : ℝ) + 2 * (d : ℝ) - 1) := by
        rw [hf_inl, hf_inl]
        have hcast : ((⟨i.val - 1, by omega⟩ : Fin (m + 1)) : ℝ) = (i : ℝ) - 1 := by
          change ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1
          rw [Nat.cast_sub hipos]
          ring
        rw [hcast] at hdiffL
        linarith
      have hR : f (.inl ⟨i.val + 1, by omega⟩) =
          f (.inl i) - (2 * (i : ℝ) + 2 * (d : ℝ) + 1) := by
        rw [hf_inl, hf_inl]
        linarith
      rw [hL, hR]
      push_cast
      ring

/-- **Unified Poisson ASUA theorem for `sd4Graph`.**
For any `n ≥ 1`, `k : Fin n`, `r : ℕ`, `c : Fin r → ℕ`, and `v : Fin n ⊕ Σ i, Fin (c i)`:
- on spine vertices `.inl i`, `t(.inl i) = sd4SpineASUA n k (∑ q, c q) i`,
- on stem vertices `.inr ⟨q, y⟩`,
  `t(.inr ⟨q, y⟩) = sd4SpineASUA n k (∑ q, c q) k + (c q)^2 - y^2`. -/
theorem asua_sd4Graph (n : ℕ) (k : Fin n) (r : ℕ) (c : Fin r → ℕ)
    (v : Fin n ⊕ (Σ i : Fin r, Fin (c i))) :
    asua (sd4Graph n k r c) v (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt)
      Nat.zero_lt_one⟩) =
      match v with
      | .inl i => sd4SpineASUA n k (∑ q : Fin r, c q) i
      | .inr ⟨q, y⟩ =>
          sd4SpineASUA n k (∑ q : Fin r, c q) k + (c q : ℝ) ^ 2 - (y : ℝ) ^ 2 := by
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let d := ∑ q : Fin r, c q
  let u : Fin (m + 1) ⊕ (Σ i : Fin r, Fin (c i)) :=
    .inl ⟨m + 1 - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let f : Fin (m + 1) ⊕ (Σ i : Fin r, Fin (c i)) → ℝ
    | .inl i => sd4SpineASUA (m + 1) k d i
    | .inr ⟨q, y⟩ => sd4SpineASUA (m + 1) k d k + (c q : ℝ) ^ 2 - (y : ℝ) ^ 2
  have hzero : f u = 0 := sd4SpineASUA_last hn k d
  have hpoisson : ∀ w ≠ u, f w =
      1 + ((sd4Graph (m + 1) k r c).degree w : ℝ)⁻¹ *
        ∑ z ∈ (sd4Graph (m + 1) k r c).neighborFinset w, f z := fun w hwu ↦ by
    rcases w with i | ⟨q, y⟩
    · have him : i.val < m := by
        have hne : i ≠ ⟨m + 1 - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
          fun h ↦ hwu (congrArg Sum.inl h)
        have hlt := i.isLt
        by_contra hge
        exact hne (Fin.ext (by dsimp only; omega))
      by_cases hik : i = k
      · subst hik
        exact sd4_spine_poisson_eq_hub m i r c f (fun _ ↦ rfl) (fun _ _ ↦ rfl) him
      · exact sd4_spine_poisson_ne_hub m k i r c f (fun _ ↦ rfl) him hik
    · exact sd4_stem_poisson d f rfl (fun _ _ ↦ rfl) q y
  have hasua := (asua_eq_of_poisson_neighborFinset (connected_sd4Graph (m + 1) k r c)
    hzero hpoisson v).symm
  rcases v with i | ⟨q, y⟩
  · exact hasua
  · exact hasua

/-- **Spine ASUA of `sd4Graph` (`thm:sd4`, left of hub `i < k`).** -/
theorem asua_sd4Graph_inl_lt (n : ℕ) (k : Fin n) (r : ℕ) (c : Fin r → ℕ)
    {i : Fin n} (hik : i.val < k.val) :
    asua (sd4Graph n k r c) (.inl i) (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt)
      Nat.zero_lt_one⟩) =
      (n : ℝ) ^ 2 - ((k : ℝ) + 1) ^ 2 +
        2 * (((∑ q : Fin r, c q : ℕ) : ℝ) - 1) * ((n : ℝ) - ((k : ℝ) + 1)) +
        (k : ℝ) ^ 2 - (i : ℝ) ^ 2 := by
  rw [asua_sd4Graph]
  dsimp only
  rw [sd4SpineASUA_def, ite_eq_left_iff.mpr fun h ↦ absurd hik h]

/-- **Spine ASUA of `sd4Graph` (`thm:sd4`, at or right of hub `k ≤ i`).** -/
theorem asua_sd4Graph_inl_ge (n : ℕ) (k : Fin n) (r : ℕ) (c : Fin r → ℕ)
    {i : Fin n} (hki : k.val ≤ i.val) :
    asua (sd4Graph n k r c) (.inl i) (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt)
      Nat.zero_lt_one⟩) =
      (n : ℝ) ^ 2 - ((i : ℝ) + 1) ^ 2 +
        2 * (((∑ q : Fin r, c q : ℕ) : ℝ) - 1) * ((n : ℝ) - ((i : ℝ) + 1)) := by
  rw [asua_sd4Graph]
  dsimp only
  rw [sd4SpineASUA_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- **Stem vertex ASUA of `sd4Graph` (`thm:sd4` + `thm_stems`).** -/
theorem asua_sd4Graph_stem (n : ℕ) (k : Fin n) (r : ℕ) (c : Fin r → ℕ)
    (q : Fin r) (y : Fin (c q)) :
    asua (sd4Graph n k r c) (.inr ⟨q, y⟩) (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt)
      Nat.zero_lt_one⟩) =
      (n : ℝ) ^ 2 - ((k : ℝ) + 1) ^ 2 +
        2 * (((∑ j : Fin r, c j : ℕ) : ℝ) - 1) * ((n : ℝ) - ((k : ℝ) + 1)) +
        (c q : ℝ) ^ 2 - (y : ℝ) ^ 2 := by
  rw [asua_sd4Graph]
  dsimp only
  rw [sd4SpineASUA_at_k]

/-- **Isomorphism-transfer form of `thm:sd4`.** -/
theorem asua_sd4Graph_of_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (k : Fin n) (r : ℕ) (c : Fin r → ℕ)
    (e : G ≃g sd4Graph n k r c) (v : V) (i : Fin n) (hv : e v = .inl i) :
    asua G v (e.symm (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.zero_lt_one⟩)) =
      sd4SpineASUA n k (∑ q : Fin r, c q) i := by
  have heq := Iso.asua_eq e v (e.symm (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt)
    Nat.zero_lt_one⟩))
  rw [RelIso.apply_symm_apply, hv, asua_sd4Graph] at heq
  exact heq.symm

/-! ### 3. Repaired `thm_sd2` and `thm_sd3` (`(k - 1)^2` instead of printed `(k + 1)^2`) -/

/-- **Repaired `thm_sd2` (left of hub `i < k`).**
In `0`-indexed spine coordinates, `+(k.val : ℝ)^2 - (i.val : ℝ)^2` replaces the paper's
printed `(k + 1)^2` coefficient in the `1 ≤ i ≤ k - 1` branch. -/
theorem asua_sd2Graph_spine_lt (n : ℕ) (k : Fin n) (b : ℕ) {i : Fin n} (hik : i.val < k.val) :
    asua (sd2Graph n k b) (.inl i) (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt)
      Nat.zero_lt_one⟩) =
      (n : ℝ) ^ 2 - ((k : ℝ) + 1) ^ 2 + 2 * ((b : ℝ) - 1) * ((n : ℝ) - ((k : ℝ) + 1)) +
        (k : ℝ) ^ 2 - (i : ℝ) ^ 2 := by
  have heq := Iso.asua_eq (sd2GraphIsoSd4Graph n k b) (.inl i)
    (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.zero_lt_one⟩)
  rw [sd2GraphIsoSd4Graph_apply_inl, sd2GraphIsoSd4Graph_apply_inl,
    asua_sd4Graph_inl_lt n k b (fun _ ↦ 1) hik] at heq
  simpa using heq.symm

/-- **Exact `thm_sd2` (at or right of hub `k ≤ i`).** -/
theorem asua_sd2Graph_spine_ge (n : ℕ) (k : Fin n) (b : ℕ) {i : Fin n} (hki : k.val ≤ i.val) :
    asua (sd2Graph n k b) (.inl i) (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt)
      Nat.zero_lt_one⟩) =
      (n : ℝ) ^ 2 - ((i : ℝ) + 1) ^ 2 + 2 * ((b : ℝ) - 1) * ((n : ℝ) - ((i : ℝ) + 1)) := by
  have heq := Iso.asua_eq (sd2GraphIsoSd4Graph n k b) (.inl i)
    (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.zero_lt_one⟩)
  rw [sd2GraphIsoSd4Graph_apply_inl, sd2GraphIsoSd4Graph_apply_inl,
    asua_sd4Graph_inl_ge n k b (fun _ ↦ 1) hki] at heq
  simpa using heq.symm

/-- **Leaf ASUA of `sd2Graph` (`thm_sd2` + `cor_degreeone`).** -/
theorem asua_sd2Graph_leaf (n : ℕ) (k : Fin n) (b : ℕ) (j : Fin b) :
    asua (sd2Graph n k b) (.inr j) (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt)
      Nat.zero_lt_one⟩) =
      (n : ℝ) ^ 2 - ((k : ℝ) + 1) ^ 2 + 2 * ((b : ℝ) - 1) * ((n : ℝ) - ((k : ℝ) + 1)) + 1 := by
  have heq := Iso.asua_eq (sd2GraphIsoSd4Graph n k b) (.inr j)
    (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.zero_lt_one⟩)
  rw [sd2GraphIsoSd4Graph_apply_inr, sd2GraphIsoSd4Graph_apply_inl,
    asua_sd4Graph_stem n k b (fun _ ↦ 1) j 0] at heq
  simpa using heq.symm

/-- **Isomorphism-transfer form of repaired `thm_sd2`.** -/
theorem asua_sd2Graph_of_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (k : Fin n) (b : ℕ) (e : G ≃g sd2Graph n k b) (v : V) (i : Fin n)
    (hv : e v = .inl i) :
    asua G v (e.symm (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.zero_lt_one⟩)) =
      sd4SpineASUA n k b i := by
  have h := asua_sd4Graph_of_iso k b (fun _ ↦ 1)
    (e.trans (sd2GraphIsoSd4Graph n k b)) v i (by simp [hv])
  simpa using h

/-- **Repaired `thm_sd3` (left of hub `i < k`).**
In `0`-indexed spine coordinates, `+(k.val : ℝ)^2 - (i.val : ℝ)^2` replaces the paper's
printed `(k + 1)^2` coefficient in the `1 ≤ i ≤ k - 1` branch. -/
theorem asua_sd3Graph_spine_lt (n : ℕ) (k : Fin n) (c : ℕ) {i : Fin n} (hik : i.val < k.val) :
    asua (sd3Graph n k c) (.inl i) (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt)
      Nat.zero_lt_one⟩) =
      (n : ℝ) ^ 2 - ((k : ℝ) + 1) ^ 2 + 2 * ((c : ℝ) - 1) * ((n : ℝ) - ((k : ℝ) + 1)) +
        (k : ℝ) ^ 2 - (i : ℝ) ^ 2 := by
  have heq := Iso.asua_eq (sd3GraphIsoSd4Graph n k c) (.inl i)
    (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.zero_lt_one⟩)
  rw [sd3GraphIsoSd4Graph_apply_inl, sd3GraphIsoSd4Graph_apply_inl,
    asua_sd4Graph_inl_lt n k 1 (fun _ ↦ c) hik] at heq
  simpa using heq.symm

/-- **Exact `thm_sd3` (at or right of hub `k ≤ i`).** -/
theorem asua_sd3Graph_spine_ge (n : ℕ) (k : Fin n) (c : ℕ) {i : Fin n} (hki : k.val ≤ i.val) :
    asua (sd3Graph n k c) (.inl i) (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt)
      Nat.zero_lt_one⟩) =
      (n : ℝ) ^ 2 - ((i : ℝ) + 1) ^ 2 + 2 * ((c : ℝ) - 1) * ((n : ℝ) - ((i : ℝ) + 1)) := by
  have heq := Iso.asua_eq (sd3GraphIsoSd4Graph n k c) (.inl i)
    (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.zero_lt_one⟩)
  rw [sd3GraphIsoSd4Graph_apply_inl, sd3GraphIsoSd4Graph_apply_inl,
    asua_sd4Graph_inl_ge n k 1 (fun _ ↦ c) hki] at heq
  simpa using heq.symm

/-- **Stem vertex ASUA of `sd3Graph` (`thm_sd3` + `thm_stems`).** -/
theorem asua_sd3Graph_stem (n : ℕ) (k : Fin n) (c : ℕ) (y : Fin c) :
    asua (sd3Graph n k c) (.inr y) (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt)
      Nat.zero_lt_one⟩) =
      (n : ℝ) ^ 2 - ((k : ℝ) + 1) ^ 2 + 2 * ((c : ℝ) - 1) * ((n : ℝ) - ((k : ℝ) + 1)) +
        (c : ℝ) ^ 2 - (y : ℝ) ^ 2 := by
  have heq := Iso.asua_eq (sd3GraphIsoSd4Graph n k c) (.inr y)
    (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.zero_lt_one⟩)
  rw [sd3GraphIsoSd4Graph_apply_inr, sd3GraphIsoSd4Graph_apply_inl,
    asua_sd4Graph_stem n k 1 (fun _ ↦ c) 0 y] at heq
  simpa using heq.symm

/-- **Isomorphism-transfer form of repaired `thm_sd3`.** -/
theorem asua_sd3Graph_of_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (k : Fin n) (c : ℕ) (e : G ≃g sd3Graph n k c) (v : V) (i : Fin n)
    (hv : e v = .inl i) :
    asua G v (e.symm (.inl ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.zero_lt_one⟩)) =
      sd4SpineASUA n k c i := by
  have h := asua_sd4Graph_of_iso k 1 (fun _ ↦ c)
    (e.trans (sd3GraphIsoSd4Graph n k c)) v i (by simp [hv])
  simpa using h

end SD4ASUA

/-! ### 4. Non-Trivial Intended-Domain Sanity Checks -/

section SanityChecks

/-- Concrete SD1 sea-dragon tree check: `T(4, {1, 1, 2})` (`0`-indexed `k = ![1, 1, 2]`, repeated
leaf attachment at `v_2` and single leaf at `v_3`), confirming `IsSeaDragon` and
`asua (sd1Graph 4 3 ![1, 1, 2]) (.inl 0) (.inl 3) = 19`. -/
theorem sd1Graph_sample_asua :
    IsSeaDragon (sd1Graph 4 3 ![1, 1, 2]) ∧
      asua (sd1Graph 4 3 ![1, 1, 2]) (.inl 0) (.inl 3) = 19 := by
  refine ⟨isSeaDragon_sd1Graph (by omega) 3 ![1, 1, 2], ?_⟩
  have hsp : asua (sd1Graph 4 3 ![1, 1, 2]) (.inl 0) (.inl 3) =
      sd1SpineASUA 4 3 ![1, 1, 2] 0 :=
    asua_sd1Graph_spine 4 (by omega) 3 ![1, 1, 2] 0
  rw [hsp, sd1SpineASUA_def]
  have hpre : sd1PrefixCount (n := 4) ![1, 1, 2] 0 = 0 := by decide
  have htail : sd1TailSum (n := 4) ![1, 1, 2] 0 = 7 := by
    rw [sd1TailSum_def]
    have hfilt : (Finset.univ.filter fun j : Fin 3 ↦
        0 < ((![1, 1, 2] : Fin 3 → Fin 4) j).val) = Finset.univ := by
      decide
    rw [hfilt, Fin.sum_univ_three]
    norm_num
  rw [Fin.val_zero, hpre, htail]
  norm_num

/-- Concrete SD4 sea-dragon tree check: `T(4, 2, (1, 2))` (`0`-indexed `k = 1`, stems of lengths
`1` and `2`), confirming `IsSeaDragon`, `asua (sd4Graph 4 1 2 ![1, 2]) (.inl 0) (.inl 3) = 21`, and
`asua (sd4Graph 4 1 2 ![1, 2]) (.inr ⟨1, ⟨0, _⟩⟩) (.inl 3) = 24`. -/
theorem sd4Graph_sample_asua :
    IsSeaDragon (sd4Graph 4 1 2 ![1, 2]) ∧
      asua (sd4Graph 4 1 2 ![1, 2]) (.inl 0) (.inl 3) = 21 ∧
      asua (sd4Graph 4 1 2 ![1, 2]) (.inr ⟨1, ⟨0, by decide⟩⟩) (.inl 3) = 24 := by
  refine ⟨isSeaDragon_sd4Graph 4 1 2 ![1, 2], ?_, ?_⟩
  · have hsp : asua (sd4Graph 4 1 2 ![1, 2]) (.inl 0) (.inl 3) =
        (4 : ℝ) ^ 2 - ((1 : Fin 4) + 1) ^ 2 +
          2 * (((∑ q : Fin 2, ![1, 2] q : ℕ) : ℝ) - 1) * ((4 : ℝ) - ((1 : Fin 4) + 1)) +
          ((1 : Fin 4) : ℝ) ^ 2 - ((0 : Fin 4) : ℝ) ^ 2 :=
      asua_sd4Graph_inl_lt 4 1 2 ![1, 2] (i := 0) (by decide)
    rw [hsp, Fin.sum_univ_two]
    norm_num
  · have hst : asua (sd4Graph 4 1 2 ![1, 2]) (.inr ⟨1, ⟨0, by decide⟩⟩) (.inl 3) =
        (4 : ℝ) ^ 2 - ((1 : Fin 4) + 1) ^ 2 +
          2 * (((∑ j : Fin 2, ![1, 2] j : ℕ) : ℝ) - 1) * ((4 : ℝ) - ((1 : Fin 4) + 1)) +
          ((![1, 2] (1 : Fin 2) : ℕ) : ℝ) ^ 2 -
            ((⟨0, by decide⟩ : Fin ((![1, 2] : Fin 2 → ℕ) 1)) : ℝ) ^ 2 :=
      asua_sd4Graph_stem 4 1 2 ![1, 2] (1 : Fin 2) ⟨0, by decide⟩
    rw [hst, Fin.sum_univ_two]
    norm_num

end SanityChecks

end Papers.arxiv_2604_23379

end
