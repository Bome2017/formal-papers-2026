module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Limasset, "ZOR filters: fast and
   smaller than fuse filters", arXiv:2602.03525v1, https://arxiv.org/abs/2602.03525v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03525.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# ZOR Filters: Deterministic Peeling, Correctness, and Construction Burden

Formalization of Sections 2.1–2.3 and 2.8 of Antoine Limasset's *ZOR filters: fast and smaller
than fuse filters* (`arXiv:2602.03525v1`, `main.tex` lines 120–209, 307–319).

## Main definitions

- `IsFusePeelable`: characterization of key sets admitting standard restart-free fuse peeling.
- `zorPeel`: always-terminating deterministic ZOR peeling parameterized by a minimal-degree cell
  selector and a kept-key selector (`main.tex:147–158`).
- `pureZORTable`: pure ZOR cell array obtained by reverse assignment over the peeled order
  (`main.tex:134–138, 159–161`).
- `xorAgg`: per-cell XOR aggregate of incident key identifiers (`main.tex:309–317`).

## Main results

- `xorQuery_reverseAssign_of_isPeelingOrder`: reverse assignment on any valid peeling order
  recovers every key's fingerprint with zero false negatives (`main.tex:134–138`).
- `zorPeel_isPeelingOrder`, `zorPeel_abandoned_subset`, `zorPeel_length_add_abandoned`:
  deterministic ZOR peeling always terminates, partitioning `S` into a valid peeling order on
  `S \ A` and an abandoned set `A ⊆ S` (`main.tex:155–160`).
- `pureZOR_noFalseNegatives_on_kept`: a pure ZOR filter has zero false negatives outside `A`
  (`main.tex:160, 212`).
- `zorPeel_abandoned_lower_bound`: choosing `m < |S|` forces at least `|S| - m` abandoned keys
  (`main.tex:166`).
- `zorPeel_abandoned_eq_empty_iff`: ZOR peeling abandons zero keys iff the hypergraph admits a
  fuse peeling order (`main.tex:140–160`).
- `zorPeel_abandoned_card_indep_of_keptKey`: the abandoned cardinality (and hence abandoned
  fraction) is completely independent of which single key is kept during each intervention
  (`main.tex:173–174`).
- `cellDeg_after_intervention_eq_one`: intervening at `v` turns any degree-2 neighbor sharing a
  unique active key with `v` into a degree-1 cell (`main.tex:183`).
- `xorAgg_of_incidentKeys_singleton` and `exists_disjoint_deg_two_same_count_xorAgg`: count+XOR
  uniquely identifies the incident key at degree 1, but cannot identify any incident key at
  degree ≥ 2 (`main.tex:309–317`).
-/

public section

namespace Papers.arxiv_2602_03525

open Finset

section PeelingOrderProperties

variable {K : Type*} {m F : ℕ}

theorem IsPeelingList.mem_of_mem {H : K → Finset (Fin m)} {L : List (K × Fin m)}
    (hL : IsPeelingList H L) {x : K} {v : Fin m} (hp : (x, v) ∈ L) :
    v ∈ H x := by
  induction hL with
  | nil => cases hp
  | cons hv _ _ ih =>
    rcases List.mem_cons.mp hp with h | h
    · cases h
      exact hv
    · exact ih h

theorem IsPeelingList.nodup_keys {H : K → Finset (Fin m)} {L : List (K × Fin m)}
    (hL : IsPeelingList H L) : (L.map Prod.fst).Nodup := by
  induction hL with
  | nil => simp
  | cons hv hfresh _ ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih⟩
    rcases List.mem_map.mp hmem with ⟨p, hp, hfst⟩
    exact hfresh p hp (hfst ▸ hv)

theorem IsPeelingList.nodup_cells {H : K → Finset (Fin m)} {L : List (K × Fin m)}
    (hL : IsPeelingList H L) : (L.map Prod.snd).Nodup := by
  induction hL with
  | nil => simp
  | cons _ hfresh hrest ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih⟩
    rcases List.mem_map.mp hmem with ⟨p, hp, hsnd⟩
    have hv' : p.2 ∈ H p.1 := hrest.mem_of_mem hp
    exact hfresh p hp (by dsimp only at hsnd; rw [← hsnd]; exact hv')

/-- A valid peeling order links keys to pairwise distinct cells, so `|S'| ≤ m` (`main.tex:166`). -/
theorem IsPeelingOrder.card_le_cells [DecidableEq K] {H : K → Finset (Fin m)}
    {S' : Finset K} {L : List (K × Fin m)} (hord : IsPeelingOrder H S' L) :
    S'.card ≤ m := by
  rcases isPeelingOrder_iff.mp hord with ⟨hL, hset⟩
  have hcard1 : S'.card = L.length := by
    rw [← hset, List.toFinset_card_of_nodup hL.nodup_keys, List.length_map]
  have hcard2 : (L.map Prod.snd).toFinset.card = L.length := by
    rw [List.toFinset_card_of_nodup hL.nodup_cells, List.length_map]
  have hle : (L.map Prod.snd).toFinset.card ≤ Fintype.card (Fin m) :=
    Finset.card_le_univ _
  rw [Fintype.card_fin] at hle
  omega

/-- Reverse assignment over a valid peeling list satisfies `⨁_{u ∈ H(x)} T[u] = f(x)` for every
key `x` in the list (`main.tex:134–138`). -/
theorem xorFold_reverseAssign_of_mem {H : K → Finset (Fin m)} {f : K → BitVec F}
    {L : List (K × Fin m)} (hL : IsPeelingList H L) (T₀ : Fin m → BitVec F)
    {x : K} {v : Fin m} (hp : (x, v) ∈ L) :
    xorFold (reverseAssign H f L T₀) (H x) = f x := by
  induction hL with
  | nil => cases hp
  | cons hv hfresh _ ih =>
    rw [reverseAssign_cons]
    rcases List.mem_cons.mp hp with h | h
    · cases h
      exact xorFold_update_solve _ hv _
    · have hnot : _ ∉ H x := hfresh (x, v) h
      rw [xorFold_update_of_notMem _ hnot]
      exact ih h

/-- Reverse assignment over a valid peeling order for `S'` ensures `xorQuery` returns `true` for
every `x ∈ S'` (`main.tex:134–138`). -/
theorem xorQuery_reverseAssign_of_isPeelingOrder [DecidableEq K] {H : K → Finset (Fin m)}
    {f : K → BitVec F} {S' : Finset K} {L : List (K × Fin m)}
    (hord : IsPeelingOrder H S' L) (T₀ : Fin m → BitVec F) {x : K} (hx : x ∈ S') :
    xorQuery H f (reverseAssign H f L T₀) x = true := by
  rcases isPeelingOrder_iff.mp hord with ⟨hL, hset⟩
  rw [← hset, List.mem_toFinset] at hx
  rcases List.mem_map.mp hx with ⟨⟨x', v⟩, hp, rfl⟩
  exact xorQuery_eq_true_iff.mpr (xorFold_reverseAssign_of_mem hL T₀ hp)

/-- Standard fuse-peelability condition: every nonempty active subset of `S` admits a degree-1
cell (equivalently, `S` contains no nonempty 2-core, `main.tex:132, 141`). -/
def IsFusePeelable (H : K → Finset (Fin m)) (S : Finset K) : Prop :=
  ∀ R ⊆ S, R.Nonempty → (degOneCells H R).Nonempty

theorem IsFusePeelable.degOneCells_nonempty {H : K → Finset (Fin m)} {S R : Finset K}
    (h : IsFusePeelable H S) (hRS : R ⊆ S) (hRne : R.Nonempty) :
    (degOneCells H R).Nonempty :=
  h R hRS hRne

private theorem exists_first_mem_in_list {α : Type*} {L : List α} {p : α → Prop}
    (hex : ∃ a ∈ L, p a) :
    ∃ (l₁ : List α) (a : α) (l₂ : List α), L = l₁ ++ a :: l₂ ∧ p a ∧ ∀ b ∈ l₁, ¬ p b := by
  classical
  induction L with
  | nil =>
    rcases hex with ⟨_, h, _⟩
    cases h
  | cons hd tl ih =>
    by_cases hhd : p hd
    · exact ⟨[], hd, tl, rfl, hhd, fun _ hb ↦ by cases hb⟩
    · have hex' : ∃ a ∈ tl, p a := by
        rcases hex with ⟨a, ha, hpa⟩
        rcases List.mem_cons.mp ha with rfl | hatl
        · exact absurd hpa hhd
        · exact ⟨a, hatl, hpa⟩
      rcases ih hex' with ⟨l₁, a, l₂, hEq, hpa, hnone⟩
      refine ⟨hd :: l₁, a, l₂, by simp [hEq], hpa, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hbl₁
      · exact hhd
      · exact hnone b hbl₁

private theorem isPeelingList_append_right {H : K → Finset (Fin m)}
    {l₁ l₂ : List (K × Fin m)} (hL : IsPeelingList H (l₁ ++ l₂)) :
    IsPeelingList H l₂ := by
  induction l₁ with
  | nil => simpa using hL
  | cons _ _ ih =>
    cases hL with
    | cons _ _ hrest => exact ih hrest

/-- Every key set admitting a valid peeling order is fuse-peelable (contains no nonempty 2-core). -/
theorem isFusePeelable_of_isPeelingOrder [DecidableEq K] {H : K → Finset (Fin m)}
    {S : Finset K} {L : List (K × Fin m)} (hord : IsPeelingOrder H S L) :
    IsFusePeelable H S := by
  rcases isPeelingOrder_iff.mp hord with ⟨hL, hset⟩
  intro R hRS hRne
  rcases hRne with ⟨x₀, hx₀⟩
  have hx₀L : x₀ ∈ L.map Prod.fst := List.mem_toFinset.mp (hset ▸ hRS hx₀)
  rcases List.mem_map.mp hx₀L with ⟨p₀, hp₀, rfl⟩
  rcases exists_first_mem_in_list (p := fun p : K × Fin m ↦ p.1 ∈ R) ⟨p₀, hp₀, hx₀⟩ with
    ⟨l₁, ⟨x, v⟩, l₂, hEq, hxR, hnone⟩
  have hL₂ : IsPeelingList H ((x, v) :: l₂) := isPeelingList_append_right (hEq ▸ hL)
  cases hL₂ with
  | cons hv hfresh _ =>
    refine ⟨v, mem_degOneCells_iff.mpr (cellDeg_eq_one_iff.mpr ⟨x, ?_⟩)⟩
    ext y
    simp only [mem_incidentKeys_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hyR, hvy⟩
      have hyL : y ∈ L.map Prod.fst := List.mem_toFinset.mp (hset ▸ hRS hyR)
      rcases List.mem_map.mp hyL with ⟨q, hq, rfl⟩
      rw [hEq] at hq
      rcases List.mem_append.mp hq with hq₁ | hq₂
      · exact absurd hyR (hnone q hq₁)
      · rcases List.mem_cons.mp hq₂ with rfl | hqtl
        · rfl
        · exact absurd hvy (hfresh q hqtl)
    · rintro rfl
      exact ⟨hxR, hv⟩

end PeelingOrderProperties

section DeterministicZORPeeling

variable {K : Type*} [DecidableEq K] {m F : ℕ}

private theorem card_sdiff_incidentKeys_lt {H : K → Finset (Fin m)} {R : Finset K}
    {v : Fin m} (hv : v ∈ minDegCells H R) :
    (R \ incidentKeys H R v).card < R.card := by
  have hact : v ∈ activeCells H R := minDegCells_subset_activeCells H R hv
  have hpos : 0 < (incidentKeys H R v).card := by
    rw [← cellDeg_eq_card_incidentKeys]
    exact mem_activeCells_iff.mp hact
  have hsub : incidentKeys H R v ⊆ R := incidentKeys_subset H R v
  rw [Finset.card_sdiff_of_subset hsub]
  have hle : (incidentKeys H R v).card ≤ R.card := Finset.card_le_card hsub
  omega

/-- Always-terminating deterministic ZOR peeling (`main.tex:147–158`):
- Whenever active cells remain, selects a minimal-degree cell `v ∈ minDegCells H R` (which is
  automatically a degree-1 cell whenever any degree-1 cell exists, and a minimal-degree cell
  with `d(v) ≥ 2` on a blocking event), keeps one key `x★ ∈ I_R(v)` linked to `v`, abandons
  `I_R(v) \ {x★}`, and removes all of `I_R(v)` from `R`.
- Terminates unconditionally by strict decrease of `R.card`. -/
def zorPeel (H : K → Finset (Fin m))
    (pickCell : (R : Finset K) → (activeCells H R).Nonempty → Fin m)
    (hCell : ∀ R hne, pickCell R hne ∈ minDegCells H R)
    (pickKey : (R : Finset K) → (v : Fin m) → (incidentKeys H R v).Nonempty → K)
    (R : Finset K) : List (K × Fin m) × Finset K :=
  if hact : (activeCells H R).Nonempty then
    let v := pickCell R hact
    let hv : v ∈ minDegCells H R := hCell R hact
    let hinc : (incidentKeys H R v).Nonempty :=
      cellDeg_pos_iff.mp (mem_activeCells_iff.mp (minDegCells_subset_activeCells H R hv))
    let xStar := pickKey R v hinc
    let ab := (incidentKeys H R v).erase xStar
    let rest := zorPeel H pickCell hCell pickKey (R \ incidentKeys H R v)
    ((xStar, v) :: rest.1, ab ∪ rest.2)
  else
    ([], R)
termination_by R.card
decreasing_by
  exact card_sdiff_incidentKeys_lt hv

/-- Pure ZOR cell array constructed by reverse assignment on the peeled order of `zorPeel`
(`main.tex:134–138, 159–161`). -/
def pureZORTable (H : K → Finset (Fin m)) (f : K → BitVec F)
    (pickCell : (R : Finset K) → (activeCells H R).Nonempty → Fin m)
    (hCell : ∀ R hne, pickCell R hne ∈ minDegCells H R)
    (pickKey : (R : Finset K) → (v : Fin m) → (incidentKeys H R v).Nonempty → K)
    (S : Finset K) : Fin m → BitVec F :=
  reverseAssign H f (zorPeel H pickCell hCell pickKey S).1 (fun _ ↦ 0)

/-- Default policy-driven ZOR peeling using Section 2.3 intervention policy `p` and scan budget
`scanLimit` (`main.tex:198–208`). -/
def zorPeelWithPolicy (p : InterventionPolicy) (scanLimit : ℕ)
    (H : K → Finset (Fin m))
    (pickKey : (R : Finset K) → (v : Fin m) → (incidentKeys H R v).Nonempty → K)
    (S : Finset K) : List (K × Fin m) × Finset K :=
  zorPeel H (selectInterventionCell p scanLimit H) (selectInterventionCell_mem p scanLimit H)
    pickKey S

section ZorPeelTheorems

variable (H : K → Finset (Fin m))
variable (pickCell : (R : Finset K) → (activeCells H R).Nonempty → Fin m)
variable (hCell : ∀ R hne, pickCell R hne ∈ minDegCells H R)
variable (pickKey : (R : Finset K) → (v : Fin m) → (incidentKeys H R v).Nonempty → K)

private theorem zorPeel_spec_aux
    (hKey : ∀ R v hne, pickKey R v hne ∈ incidentKeys H R v) (R : Finset K) :
    let res := zorPeel H pickCell hCell pickKey R
    res.2 ⊆ R ∧ IsPeelingOrder H (R \ res.2) res.1 := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    unfold zorPeel
    split_ifs with hact
    · set v := pickCell R hact
      have hv : v ∈ minDegCells H R := hCell R hact
      have hinc : (incidentKeys H R v).Nonempty :=
        cellDeg_pos_iff.mp (mem_activeCells_iff.mp (minDegCells_subset_activeCells H R hv))
      set xStar := pickKey R v hinc
      have hxStar : xStar ∈ incidentKeys H R v := hKey R v hinc
      set ab := (incidentKeys H R v).erase xStar
      set R' := R \ incidentKeys H R v
      have hlt : R'.card < n := hcard ▸ card_sdiff_incidentKeys_lt hv
      obtain ⟨hA'sub, hord'⟩ := ih R'.card hlt R' rfl
      rcases isPeelingOrder_iff.mp hord' with ⟨hL', hset'⟩
      have hab_sub : ab ⊆ R := (Finset.erase_subset _ _).trans (incidentKeys_subset H R v)
      have hA_sub : ab ∪ (zorPeel H pickCell hCell pickKey R').2 ⊆ R :=
        Finset.union_subset hab_sub (hA'sub.trans Finset.sdiff_subset)
      have hL : IsPeelingList H ((xStar, v) :: (zorPeel H pickCell hCell pickKey R').1) := by
        refine IsPeelingList.cons (mem_incidentKeys_iff.mp hxStar).2 ?_ hL'
        intro p hp hvp
        have hp_mem : p.1 ∈ R' \ (zorPeel H pickCell hCell pickKey R').2 := by
          rw [← hset', List.mem_toFinset]
          exact List.mem_map.mpr ⟨p, hp, rfl⟩
        have hpR' : p.1 ∈ R' := (Finset.mem_sdiff.mp hp_mem).1
        have hpR : p.1 ∈ R := (Finset.mem_sdiff.mp hpR').1
        have hpNotInc : p.1 ∉ incidentKeys H R v := (Finset.mem_sdiff.mp hpR').2
        exact hpNotInc (mem_incidentKeys_iff.mpr ⟨hpR, hvp⟩)
      have hset : (((xStar, v) :: (zorPeel H pickCell hCell pickKey R').1).map
          Prod.fst).toFinset = R \ (ab ∪ (zorPeel H pickCell hCell pickKey R').2) := by
        rw [List.map_cons, List.toFinset_cons, hset']
        ext y
        simp only [R', Finset.mem_insert, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro (rfl | ⟨⟨hyR, hyNotInc⟩, hyNotA'⟩)
          · refine ⟨incidentKeys_subset H R v hxStar, ?_⟩
            rintro (hyab | hyA')
            · exact (Finset.mem_erase.mp hyab).1 rfl
            · exact (Finset.mem_sdiff.mp (hA'sub hyA')).2 hxStar
          · refine ⟨hyR, ?_⟩
            rintro (hyab | hyA')
            · exact hyNotInc (Finset.mem_of_mem_erase hyab)
            · exact hyNotA' hyA'
        · rintro ⟨hyR, hyNot⟩
          by_cases hyx : y = xStar
          · exact Or.inl hyx
          · refine Or.inr ⟨⟨hyR, fun hyInc ↦ hyNot (Or.inl (Finset.mem_erase.mpr ⟨hyx, hyInc⟩))⟩,
              fun hyA' ↦ hyNot (Or.inr hyA')⟩
      exact ⟨hA_sub, isPeelingOrder_iff.mpr ⟨hL, hset⟩⟩
    · refine ⟨Finset.Subset.refl R, isPeelingOrder_iff.mpr ⟨IsPeelingList.nil, ?_⟩⟩
      simp

/-- The abandoned set produced by `zorPeel` is always a subset of `S` (`main.tex:158`). -/
theorem zorPeel_abandoned_subset
    (hKey : ∀ R v hne, pickKey R v hne ∈ incidentKeys H R v) (S : Finset K) :
    (zorPeel H pickCell hCell pickKey S).2 ⊆ S :=
  (zorPeel_spec_aux H pickCell hCell pickKey hKey S).1

/-- Deterministic ZOR peeling always produces a valid peeling order for `S \ A`
(`main.tex:155–160`). -/
theorem zorPeel_isPeelingOrder
    (hKey : ∀ R v hne, pickKey R v hne ∈ incidentKeys H R v) (S : Finset K) :
    IsPeelingOrder H (S \ (zorPeel H pickCell hCell pickKey S).2)
      (zorPeel H pickCell hCell pickKey S).1 :=
  (zorPeel_spec_aux H pickCell hCell pickKey hKey S).2

/-- The peeled list length plus abandoned count equals `|S|` (`main.tex:158–160`). -/
theorem zorPeel_length_add_abandoned
    (hKey : ∀ R v hne, pickKey R v hne ∈ incidentKeys H R v) (S : Finset K) :
    (zorPeel H pickCell hCell pickKey S).1.length +
      (zorPeel H pickCell hCell pickKey S).2.card = S.card := by
  have hsub := zorPeel_abandoned_subset H pickCell hCell pickKey hKey S
  rcases isPeelingOrder_iff.mp (zorPeel_isPeelingOrder H pickCell hCell pickKey hKey S) with
    ⟨hL, hset⟩
  have hlen : (zorPeel H pickCell hCell pickKey S).1.length =
      (S \ (zorPeel H pickCell hCell pickKey S).2).card := by
    rw [← hset, List.toFinset_card_of_nodup hL.nodup_keys, List.length_map]
  rw [hlen, Finset.card_sdiff_add_card_eq_card hsub]

/-- Whenever at least one active cell exists, ZOR peeling keeps at least one key in the main
structure (so `|A| < |S|`, `main.tex:153–156`). -/
theorem zorPeel_kept_pos_of_activeCells_nonempty {S : Finset K}
    (hact : (activeCells H S).Nonempty) :
    0 < (zorPeel H pickCell hCell pickKey S).1.length := by
  unfold zorPeel
  simp [hact]

/-- Whenever at least one active cell exists, the abandoned set is strictly smaller than `S`. -/
theorem zorPeel_abandoned_lt_card_of_activeCells_nonempty
    (hKey : ∀ R v hne, pickKey R v hne ∈ incidentKeys H R v) {S : Finset K}
    (hact : (activeCells H S).Nonempty) :
    (zorPeel H pickCell hCell pickKey S).2.card < S.card := by
  have hpos := zorPeel_kept_pos_of_activeCells_nonempty H pickCell hCell pickKey hact
  have hsum := zorPeel_length_add_abandoned H pickCell hCell pickKey hKey S
  omega

/-- Pure ZOR correctness: every non-abandoned key `x ∈ S \ A` queries `true` on `pureZORTable`,
so false negatives of a pure ZOR filter can occur only on `A` (`main.tex:160, 212`). -/
theorem pureZOR_noFalseNegatives_on_kept
    (hKey : ∀ R v hne, pickKey R v hne ∈ incidentKeys H R v) (f : K → BitVec F) (S : Finset K)
    {x : K} (hx : x ∈ S \ (zorPeel H pickCell hCell pickKey S).2) :
    xorQuery H f (pureZORTable H f pickCell hCell pickKey S) x = true := by
  unfold pureZORTable
  exact xorQuery_reverseAssign_of_isPeelingOrder
    (zorPeel_isPeelingOrder H pickCell hCell pickKey hKey S) (fun _ ↦ 0) hx

/-- Cell-count lower bound on abandonment (`main.tex:166`): since at most `m` keys can be peeled
into distinct cells, at least `|S| - m` keys must be abandoned (so `m < |S|` forces positive
abandonment). -/
theorem zorPeel_abandoned_lower_bound
    (hKey : ∀ R v hne, pickKey R v hne ∈ incidentKeys H R v) (S : Finset K) :
    S.card - m ≤ (zorPeel H pickCell hCell pickKey S).2.card := by
  have hle : (S \ (zorPeel H pickCell hCell pickKey S).2).card ≤ m :=
    (zorPeel_isPeelingOrder H pickCell hCell pickKey hKey S).card_le_cells
  have hsub := zorPeel_abandoned_subset H pickCell hCell pickKey hKey S
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  omega

/-- If `S` is fuse-peelable (has no nonempty 2-core), ZOR peeling abandons zero keys and reduces
to standard fuse construction (`main.tex:140–160`). -/
theorem zorPeel_abandoned_eq_empty_of_isFusePeelable
    (hKey : ∀ R v hne, pickKey R v hne ∈ incidentKeys H R v) {S : Finset K}
    (hpeel : IsFusePeelable H S) :
    (zorPeel H pickCell hCell pickKey S).2 = ∅ := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    unfold zorPeel
    split_ifs with hact
    · set v := pickCell S hact
      have hv : v ∈ minDegCells H S := hCell S hact
      have hSne : S.Nonempty := by
        rcases hact with ⟨u, hu⟩
        rcases cellDeg_pos_iff.mp (mem_activeCells_iff.mp hu) with ⟨x, hx⟩
        exact ⟨x, incidentKeys_subset H S u hx⟩
      have h1ne : (degOneCells H S).Nonempty := hpeel S (Finset.Subset.refl S) hSne
      have hv1 : v ∈ degOneCells H S := by
        rwa [← degOneCells_eq_minDegCells_of_nonempty h1ne]
      have hdeg1 : cellDeg H S v = 1 := mem_degOneCells_iff.mp hv1
      have hinc : (incidentKeys H S v).Nonempty :=
        cellDeg_pos_iff.mp (by omega)
      set xStar := pickKey S v hinc
      have hxStar : xStar ∈ incidentKeys H S v := hKey S v hinc
      have hinc_eq : incidentKeys H S v = {xStar} := by
        rcases cellDeg_eq_one_iff.mp hdeg1 with ⟨y, hy⟩
        rw [hy] at hxStar ⊢
        rw [Finset.mem_singleton.mp hxStar]
      have hab_empty : (incidentKeys H S v).erase xStar = ∅ := by
        simp [hinc_eq]
      have hpeel' : IsFusePeelable H (S \ incidentKeys H S v) :=
        fun R hR hRne ↦ hpeel R (hR.trans Finset.sdiff_subset) hRne
      have hlt : (S \ incidentKeys H S v).card < n := hcard ▸ card_sdiff_incidentKeys_lt hv
      have hA' := ih _ hlt hpeel' rfl
      exact Finset.union_eq_empty.mpr ⟨hab_empty, hA'⟩
    · by_contra hne
      have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      rcases hpeel S (Finset.Subset.refl S) hSne with ⟨u, hu⟩
      exact hact ⟨u, degOneCells_subset_activeCells H S hu⟩

/-- Complete characterization of zero abandonment: ZOR peeling abandons zero keys if and only if
the hypergraph `(S, H)` admits a valid fuse peeling order (`main.tex:140–160`). -/
theorem zorPeel_abandoned_eq_empty_iff
    (hKey : ∀ R v hne, pickKey R v hne ∈ incidentKeys H R v) (S : Finset K) :
    (zorPeel H pickCell hCell pickKey S).2 = ∅ ↔ ∃ L, IsPeelingOrder H S L := by
  constructor
  · intro hA
    refine ⟨(zorPeel H pickCell hCell pickKey S).1, ?_⟩
    have hord := zorPeel_isPeelingOrder H pickCell hCell pickKey hKey S
    rwa [hA, Finset.sdiff_empty] at hord
  · rintro ⟨L, hord⟩
    exact zorPeel_abandoned_eq_empty_of_isFusePeelable H pickCell hCell pickKey hKey
      (isFusePeelable_of_isPeelingOrder hord)

omit pickKey in
/-- Kept-key invariance (`main.tex:173–174`): once the intervention cell policy `pickCell` is
fixed, the number of abandoned keys (and peeled keys) is completely independent of which single
key `x★ ∈ I_R(v)` is kept at each intervention. -/
theorem zorPeel_abandoned_card_indep_of_keptKey
    (pickKey₁ : (R : Finset K) → (v : Fin m) → (incidentKeys H R v).Nonempty → K)
    (hKey₁ : ∀ R v hne, pickKey₁ R v hne ∈ incidentKeys H R v)
    (pickKey₂ : (R : Finset K) → (v : Fin m) → (incidentKeys H R v).Nonempty → K)
    (hKey₂ : ∀ R v hne, pickKey₂ R v hne ∈ incidentKeys H R v)
    (R : Finset K) :
    (zorPeel H pickCell hCell pickKey₁ R).2.card =
      (zorPeel H pickCell hCell pickKey₂ R).2.card := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    unfold zorPeel
    split_ifs with hact
    · set v := pickCell R hact
      have hv : v ∈ minDegCells H R := hCell R hact
      have hinc : (incidentKeys H R v).Nonempty :=
        cellDeg_pos_iff.mp (mem_activeCells_iff.mp (minDegCells_subset_activeCells H R hv))
      set x₁ := pickKey₁ R v hinc
      set x₂ := pickKey₂ R v hinc
      have hx₁ : x₁ ∈ incidentKeys H R v := hKey₁ R v hinc
      have hx₂ : x₂ ∈ incidentKeys H R v := hKey₂ R v hinc
      set R' := R \ incidentKeys H R v
      have hlt : R'.card < n := hcard ▸ card_sdiff_incidentKeys_lt hv
      have hih := ih R'.card hlt R' rfl
      have hdisj₁ : Disjoint ((incidentKeys H R v).erase x₁)
          (zorPeel H pickCell hCell pickKey₁ R').2 := by
        refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
        have hyR' := zorPeel_abandoned_subset H pickCell hCell pickKey₁ hKey₁ R' hy₂
        exact (Finset.mem_sdiff.mp hyR').2 (Finset.mem_of_mem_erase hy₁)
      have hdisj₂ : Disjoint ((incidentKeys H R v).erase x₂)
          (zorPeel H pickCell hCell pickKey₂ R').2 := by
        refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
        have hyR' := zorPeel_abandoned_subset H pickCell hCell pickKey₂ hKey₂ R' hy₂
        exact (Finset.mem_sdiff.mp hyR').2 (Finset.mem_of_mem_erase hy₁)
      rw [Finset.card_union_of_disjoint hdisj₁, Finset.card_union_of_disjoint hdisj₂,
        Finset.card_erase_of_mem hx₁, Finset.card_erase_of_mem hx₂, hih]
    · rfl

end ZorPeelTheorems

end DeterministicZORPeeling

section DegreeEvolutionAndCountXor

variable {K : Type*} {m F : ℕ}

/-- Degree update after intervening at cell `v` (`main.tex:179–183`): removing all active keys
incident to `v` decreases each cell `u`'s degree by the number of active keys shared by `v` and
`u`. -/
theorem cellDeg_after_intervention [DecidableEq K] (H : K → Finset (Fin m)) (R : Finset K)
    (v u : Fin m) :
    cellDeg H (R \ incidentKeys H R v) u =
      cellDeg H R u - (incidentKeys H R u ∩ incidentKeys H R v).card := by
  rw [cellDeg_eq_card_incidentKeys, cellDeg_eq_card_incidentKeys, incidentKeys_sdiff,
    Finset.card_sdiff, Finset.inter_comm]

/-- Unlocking a degree-2 neighbor (`main.tex:183`): if cell `u` has degree 2 and shares exactly
one active key with the intervention cell `v`, then intervening at `v` reduces `u` to degree 1. -/
theorem cellDeg_after_intervention_eq_one [DecidableEq K] {H : K → Finset (Fin m)} {R : Finset K}
    {v u : Fin m} (hu : cellDeg H R u = 2)
    (hshared : (incidentKeys H R u ∩ incidentKeys H R v).card = 1) :
    cellDeg H (R \ incidentKeys H R v) u = 1 := by
  rw [cellDeg_after_intervention, hu, hshared]

/-- Per-cell XOR aggregate `⨁_{x ∈ I_R(v)} keyId(x)` used by fast fuse-filter builders
(`main.tex:310–311`). -/
def xorAgg (keyId : K → BitVec F) (H : K → Finset (Fin m)) (R : Finset K) (v : Fin m) :
    BitVec F :=
  xorFold keyId (incidentKeys H R v)

/-- Degree-1 recovery (`main.tex:311`): when cell `v` has unique incident key `x`, its XOR
aggregate equals `keyId x`. -/
theorem xorAgg_of_incidentKeys_singleton (keyId : K → BitVec F) (H : K → Finset (Fin m))
    (R : Finset K) (v : Fin m) {x : K} (hsingle : incidentKeys H R v = {x}) :
    xorAgg keyId H R v = keyId x := by
  simp [xorAgg, hsingle]

/-- Incremental O(1) XOR-aggregate update on key deletion (`main.tex:310–311`). -/
theorem xorAgg_erase [DecidableEq K] (keyId : K → BitVec F) (H : K → Finset (Fin m)) (R : Finset K)
    (v : Fin m) {x : K} (hx : x ∈ incidentKeys H R v) :
    xorAgg keyId H (R.erase x) v = keyId x ^^^ xorAgg keyId H R v := by
  rw [xorAgg, incidentKeys_erase, xorFold_erase _ hx, xorAgg]

/-- Insufficiency of `(count, xorAgg)` at degree ≥ 2 (`main.tex:315–317`): for any fingerprint/key
width `F ≥ 2`, there exist two completely disjoint pairs of distinct `F`-bit keys with the exact
same cardinality (`2`) and the exact same XOR aggregate, so `(count, xorAgg)` alone cannot
identify any active key incident to a cell of degree `≥ 2`. -/
theorem exists_disjoint_deg_two_same_count_xorAgg {F : ℕ} (hF : 2 ≤ F) :
    ∃ I₁ I₂ : Finset (BitVec F),
      I₁.card = 2 ∧ I₂.card = 2 ∧ Disjoint I₁ I₂ ∧ xorFold id I₁ = xorFold id I₂ := by
  let k₀ : BitVec F := BitVec.ofNat F 0
  let k₁ : BitVec F := BitVec.ofNat F 1
  let k₂ : BitVec F := BitVec.ofNat F 2
  let k₃ : BitVec F := BitVec.ofNat F 3
  have hpow : 4 ≤ 2 ^ F := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ F := Nat.pow_le_pow_right (by omega) hF
  have hk0 : k₀.toNat = 0 := by simp [k₀]
  have hk1 : k₁.toNat = 1 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hk2 : k₂.toNat = 2 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hk3 : k₃.toNat = 3 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have h01 : k₀ ≠ k₁ := fun h ↦ by have := congrArg BitVec.toNat h; omega
  have h02 : k₀ ≠ k₂ := fun h ↦ by have := congrArg BitVec.toNat h; omega
  have h03 : k₀ ≠ k₃ := fun h ↦ by have := congrArg BitVec.toNat h; omega
  have h12 : k₁ ≠ k₂ := fun h ↦ by have := congrArg BitVec.toNat h; omega
  have h13 : k₁ ≠ k₃ := fun h ↦ by have := congrArg BitVec.toNat h; omega
  have h23 : k₂ ≠ k₃ := fun h ↦ by have := congrArg BitVec.toNat h; omega
  refine ⟨{k₀, k₃}, {k₁, k₂}, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_pair h03]
  · rw [Finset.card_pair h12]
  · rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂
    rcases ha₁ with rfl | rfl <;> rcases ha₂ with h | h
    · exact h01 h
    · exact h02 h
    · exact h13 h.symm
    · exact h23 h.symm
  · rw [xorFold_insert id (Finset.notMem_singleton.mpr h03), xorFold_singleton,
      xorFold_insert id (Finset.notMem_singleton.mpr h12), xorFold_singleton]
    apply BitVec.eq_of_toNat_eq
    simp only [id_eq, BitVec.toNat_xor, hk0, hk1, hk2, hk3]
    rfl

end DegreeEvolutionAndCountXor

end Papers.arxiv_2602_03525
