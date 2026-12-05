module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.ShallowCuttingCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional 3D Dominance Epsilon-Nets and Shallow Cuttings

Builds on `ShallowCuttingCore` (`|V_0(R)| ≤ 2 |R| + 1` and the Clarkson–Shor cubic-moment bound)
to establish unconditionally (under standard Lean axioms):

* `exists_dominance_eps_net`: `O(n / r + 1)`-size `ε`-nets for 3D open dominance orthants (zero
  logarithmic factor).
* `exists_shallow_cutting_3d`: `O(n / r + 1)`-size 3D dominance `r`-shallow cuttings with conflict
  list size `≤ 4 * r` covering all `r`-shallow queries (`main.tex:820-831`).

## Main results

* `exists_dominance_eps_net`, `exists_shallow_cutting_3d`.
-/

public section

namespace Papers.arxiv_2603_11898

/-! ### Part 3: Trivial 3D grid net & `O(n / r + 1)`-size `ε`-net for 3D dominance -/

/-- Along a single axis, partition a finite set `S` into `k = S.card / s + 1` slabs of size `≤ s`
using its sorted list of coordinates. -/
private noncomputable def axisSlabIndex {n : ℕ} {α : Type*} [LinearOrder α]
    (P : Fin n → Fin 3 → α) (S : Finset (Fin n)) (ax : Fin 3) (s : ℕ) (i : Fin n) : ℕ :=
  (S.filter fun j ↦ P j ax < P i ax).card / s

/-- Trivial 3D coordinate-grid net inside `S` for open dominance orthants of weight `≥ r`:
picks one representative point per non-empty grid cell of slab width `s = r / 4` (for `r ≥ 4`). -/
private lemma exists_grid_net_3d {n r : ℕ} {α : Type*} [LinearOrder α]
    {P : Fin n → Fin 3 → α} (hdist : CoordDistinct P) (S : Finset (Fin n)) (hr : 4 ≤ r) :
    ∃ N : Finset (Fin n),
      N ⊆ S ∧
      (N.card : ℝ) ≤ 512 * ((S.card : ℝ) / (r : ℝ) + 1) ^ 3 ∧
      ∀ u : OpenCorner α,
        r ≤ (S.filter fun i ↦ inOpenCorner u (P i)).card →
        ∃ i ∈ N, inOpenCorner u (P i) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨i0, _⟩
  · refine ⟨∅, Finset.empty_subset _, by simp, fun u hu ↦ ?_⟩
    simp at hu; omega
  let s : ℕ := r / 4
  have hs_pos : 1 ≤ s := by dsimp only [s]; omega
  let k : ℕ := S.card / s + 1
  -- Assign each `i ∈ S` its 3D grid triple in `(Fin k)^3`.
  have hidx_lt : ∀ (ax : Fin 3) (i : Fin n), i ∈ S → axisSlabIndex P S ax s i < k := by
    intro ax i hi
    have hle : (S.filter fun j ↦ P j ax < P i ax).card ≤ S.card := Finset.card_filter_le _ _
    have hdiv : (S.filter fun j ↦ P j ax < P i ax).card / s ≤ S.card / s :=
      Nat.div_le_div_right hle
    dsimp only [axisSlabIndex, k]; omega
  let cellOf (i : Fin n) : ℕ × ℕ × ℕ :=
    (axisSlabIndex P S 0 s i, axisSlabIndex P S 1 s i, axisSlabIndex P S 2 s i)
  let cells : Finset (ℕ × ℕ × ℕ) := S.image cellOf
  have hcells_sub : cells ⊆ Finset.range k ×ˢ (Finset.range k ×ˢ Finset.range k) := by
    intro c hc
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hidx_lt 0 i hiS),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hidx_lt 1 i hiS),
        Finset.mem_range.mpr (hidx_lt 2 i hiS)⟩⟩
  have hcells_card : cells.card ≤ k ^ 3 := by
    calc cells.card
        ≤ (Finset.range k ×ˢ (Finset.range k ×ˢ Finset.range k)).card :=
          Finset.card_le_card hcells_sub
      _ = k ^ 3 := by simp [pow_succ, mul_assoc]
  -- Pick one representative in `S` from each cell in `cells`.
  have hrep : ∀ c ∈ cells, ∃ i ∈ S, cellOf i = c := fun c hc ↦ Finset.mem_image.mp hc
  let pick : ℕ × ℕ × ℕ → Fin n := fun c ↦
    if h : c ∈ cells then (hrep c h).choose else i0
  let N : Finset (Fin n) := cells.image pick
  have hN_sub : N ⊆ S := by
    intro i hi
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
    simp only [pick, hc, ↓reduceDIte]
    exact (hrep c hc).choose_spec.1
  have hN_card_le : N.card ≤ k ^ 3 := le_trans Finset.card_image_le hcells_card
  have hN_real : (N.card : ℝ) ≤ 512 * ((S.card : ℝ) / (r : ℝ) + 1) ^ 3 := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hs_ge : (r : ℝ) / 8 ≤ (s : ℝ) := by
      have h1 : r ≤ 4 * s + 3 := by dsimp only [s]; omega
      have h2 : 4 * s + 3 ≤ 8 * s := by omega
      have h3 : (r : ℝ) ≤ 8 * (s : ℝ) := by exact_mod_cast (le_trans h1 h2)
      linarith
    have hk_le : (k : ℝ) ≤ 8 * ((S.card : ℝ) / (r : ℝ) + 1) := by
      have hdiv : ((S.card / s : ℕ) : ℝ) ≤ (S.card : ℝ) / (s : ℝ) :=
        Nat.cast_div_le
      have hdiv2 : (S.card : ℝ) / (s : ℝ) ≤ 8 * ((S.card : ℝ) / (r : ℝ)) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (s : ℝ))]
        have := mul_le_mul_of_nonneg_left hs_ge
          (by positivity : (0 : ℝ) ≤ 8 * ((S.card : ℝ) / (r : ℝ)))
        have hEq : 8 * ((S.card : ℝ) / (r : ℝ)) * ((r : ℝ) / 8) = (S.card : ℝ) := by field_simp
        linarith
      have hk_cast : (k : ℝ) = ((S.card / s : ℕ) : ℝ) + 1 := by dsimp only [k]; push_cast; rfl
      linarith
    calc (N.card : ℝ) ≤ (k : ℝ) ^ 3 := by exact_mod_cast hN_card_le
      _ ≤ (8 * ((S.card : ℝ) / (r : ℝ) + 1)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 3
      _ = 512 * ((S.card : ℝ) / (r : ℝ) + 1) ^ 3 := by ring
  refine ⟨N, hN_sub, hN_real, ?_⟩
  intro u hu
  -- Each slab `{i ∈ S | axisSlabIndex P S ax s i = b}` has size `≤ s`.
  have hslab_card : ∀ (ax : Fin 3) (b : ℕ),
      (S.filter fun i ↦ axisSlabIndex P S ax s i = b).card ≤ s := by
    intro ax b
    -- Map `i ↦ (S.filter fun j ↦ P j ax < P i ax).card` injectively into `[b * s, (b + 1) * s)`.
    let rank : Fin n → ℕ := fun i ↦ (S.filter fun j ↦ P j ax < P i ax).card
    have hinj : Set.InjOn rank (S : Set (Fin n)) := by
      intro i hi j hj heq
      by_contra hne
      rcases lt_or_gt_of_ne (hdist ax i j hne) with hlt | hgt
      · have hss : S.filter (fun t ↦ P t ax < P i ax) ⊂ S.filter (fun t ↦ P t ax < P j ax) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ ?_, fun hEq ↦ ?_⟩
          · obtain ⟨htS, htlt⟩ := Finset.mem_filter.mp ht
            exact Finset.mem_filter.mpr ⟨htS, lt_trans htlt hlt⟩
          · have hi_mem : i ∈ S.filter (fun t ↦ P t ax < P j ax) :=
              Finset.mem_filter.mpr ⟨hi, hlt⟩
            rw [← hEq] at hi_mem
            exact lt_irrefl _ (Finset.mem_filter.mp hi_mem).2
        exact ne_of_lt (Finset.card_lt_card hss) heq
      · have hss : S.filter (fun t ↦ P t ax < P j ax) ⊂ S.filter (fun t ↦ P t ax < P i ax) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ ?_, fun hEq ↦ ?_⟩
          · obtain ⟨htS, htlt⟩ := Finset.mem_filter.mp ht
            exact Finset.mem_filter.mpr ⟨htS, lt_trans htlt hgt⟩
          · have hj_mem : j ∈ S.filter (fun t ↦ P t ax < P i ax) :=
              Finset.mem_filter.mpr ⟨hj, hgt⟩
            rw [← hEq] at hj_mem
            exact lt_irrefl _ (Finset.mem_filter.mp hj_mem).2
        exact ne_of_gt (Finset.card_lt_card hss) heq
    let F := S.filter fun i ↦ axisSlabIndex P S ax s i = b
    have hsub : F.image rank ⊆ Finset.Ico (b * s) ((b + 1) * s) := by
      intro m hm
      obtain ⟨i, hiF, rfl⟩ := Finset.mem_image.mp hm
      have hdiv : rank i / s = b := (Finset.mem_filter.mp hiF).2
      rw [Finset.mem_Ico]
      have h1 := Nat.div_mul_le_self (rank i) s
      have h2 := Nat.lt_div_mul_add (a := rank i) (b := s) (by omega)
      rw [hdiv] at h1 h2
      have h3 : (b + 1) * s = b * s + s := by ring
      omega
    have hcard_eq : F.card = (F.image rank).card :=
      (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ S))).symm
    rw [hcard_eq]
    calc (F.image rank).card
        ≤ (Finset.Ico (b * s) ((b + 1) * s)).card := Finset.card_le_card hsub
      _ = (b + 1) * s - b * s := Nat.card_Ico _ _
      _ = s := by
          have : (b + 1) * s = b * s + s := by ring
          omega
  -- If `axisSlabIndex P S ax s i < axisSlabIndex P S ax s j`, then `P i ax < P j ax`.
  have hslab_lt : ∀ (ax : Fin 3) {i j : Fin n},
      axisSlabIndex P S ax s i < axisSlabIndex P S ax s j → P i ax < P j ax := by
    intro ax i j hlt
    by_contra hle; push Not at hle
    have hsub : S.filter (fun t ↦ P t ax < P j ax) ⊆ S.filter (fun t ↦ P t ax < P i ax) := by
      intro t ht
      obtain ⟨htS, htlt⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨htS, lt_of_lt_of_le htlt hle⟩
    have hcard := Finset.card_le_card hsub
    have hdiv := Nat.div_le_div_right (c := s) hcard
    exact not_lt_of_ge hdiv hlt
  -- Find maximum slab index on each axis among `H = S ∩ O(u)`.
  let H := S.filter fun i ↦ inOpenCorner u (P i)
  have hH_card : r ≤ H.card := hu
  have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i0, hi0H, hi0_max⟩ := Finset.exists_max_image H (axisSlabIndex P S 0 s) hH_ne
  obtain ⟨i1, hi1H, hi1_max⟩ := Finset.exists_max_image H (axisSlabIndex P S 1 s) hH_ne
  obtain ⟨i2, hi2H, hi2_max⟩ := Finset.exists_max_image H (axisSlabIndex P S 2 s) hH_ne
  let b0 := axisSlabIndex P S 0 s i0
  let b1 := axisSlabIndex P S 1 s i1
  let b2 := axisSlabIndex P S 2 s i2
  -- The three boundary slabs contain at most `3 * s < r ≤ H.card` points, so some `j ∈ H` has
  -- strictly smaller slab index on all three axes!
  let B0 := S.filter fun i ↦ axisSlabIndex P S 0 s i = b0
  let B1 := S.filter fun i ↦ axisSlabIndex P S 1 s i = b1
  let B2 := S.filter fun i ↦ axisSlabIndex P S 2 s i = b2
  have hB_card : (B0 ∪ B1 ∪ B2).card < H.card := by
    have h1 : B0.card ≤ s := hslab_card 0 b0
    have h2 : B1.card ≤ s := hslab_card 1 b1
    have h3 : B2.card ≤ s := hslab_card 2 b2
    have hu1 := Finset.card_union_le (B0 ∪ B1) B2
    have hu2 := Finset.card_union_le B0 B1
    have h3s : 3 * s < r := by dsimp only [s]; omega
    omega
  obtain ⟨j, hjH, hj_notB⟩ : ∃ j ∈ H, j ∉ B0 ∪ B1 ∪ B2 := by
    by_contra hnone; push Not at hnone
    exact not_le_of_gt hB_card (Finset.card_le_card hnone)
  have hjS : j ∈ S := (Finset.mem_filter.mp hjH).1
  have hc_mem : cellOf j ∈ cells := Finset.mem_image_of_mem cellOf hjS
  let rep := pick (cellOf j)
  have hrep_N : rep ∈ N := Finset.mem_image_of_mem pick hc_mem
  have hrep_cell : cellOf rep = cellOf j := by
    simp only [rep, pick, hc_mem, ↓reduceDIte]
    exact (hrep (cellOf j) hc_mem).choose_spec.2
  refine ⟨rep, hrep_N, fun ax ↦ ?_⟩
  have hj0 : axisSlabIndex P S 0 s j < b0 := by
    have hle := hi0_max j hjH
    have hne : axisSlabIndex P S 0 s j ≠ b0 := fun heq ↦
      hj_notB (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjS, heq⟩)))
    omega
  have hj1 : axisSlabIndex P S 1 s j < b1 := by
    have hle := hi1_max j hjH
    have hne : axisSlabIndex P S 1 s j ≠ b1 := fun heq ↦
      hj_notB (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjS, heq⟩)))
    omega
  have hj2 : axisSlabIndex P S 2 s j < b2 := by
    have hle := hi2_max j hjH
    have hne : axisSlabIndex P S 2 s j ≠ b2 := fun heq ↦
      hj_notB (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjS, heq⟩))
    omega
  fin_cases ax
  · have hlt_rep : P rep 0 < P i0 0 :=
      hslab_lt 0 (by simpa [cellOf] using (congrArg Prod.fst hrep_cell).trans_lt hj0)
    exact lt_trans (WithTop.coe_lt_coe.mpr hlt_rep) ((Finset.mem_filter.mp hi0H).2 0)
  · have hlt_rep : P rep 1 < P i1 1 :=
      hslab_lt 1 (by simpa [cellOf] using (congrArg (fun p ↦ p.2.1) hrep_cell).trans_lt hj1)
    exact lt_trans (WithTop.coe_lt_coe.mpr hlt_rep) ((Finset.mem_filter.mp hi1H).2 1)
  · have hlt_rep : P rep 2 < P i2 2 :=
      hslab_lt 2 (by simpa [cellOf] using (congrArg (fun p ↦ p.2.2) hrep_cell).trans_lt hj2)
    exact lt_trans (WithTop.coe_lt_coe.mpr hlt_rep) ((Finset.mem_filter.mp hi2H).2 2)

/-- **Unconditional `O(n / r + 1)`-size `ε`-net for 3D open dominance orthants** (with zero
logarithmic factor): for any `n` points `P : Fin n → Fin 3 → β` and threshold `r ≥ 4`, there
exists `N ⊆ Fin n` of size `≤ 12591105 * (n / r + 1)` hitting every open dominance orthant `O(u)`
containing at least `r` points of `P`. -/
public theorem exists_dominance_eps_net {n r : ℕ} {β : Type*} [LinearOrder β]
    (P : Fin n → Fin 3 → β) (hr : 4 ≤ r) :
    ∃ N : Finset (Fin n),
      (N.card : ℝ) ≤ 12591105 * ((n : ℝ) / (r : ℝ) + 1) ∧
      ∀ u : OpenCorner β,
        r ≤ (Finset.univ.filter fun i : Fin n ↦ inOpenCorner u (P i)).card →
        ∃ i ∈ N, inOpenCorner u (P i) := by
  classical
  -- Break coordinate ties via `P_lift i ax = toLex (P i ax, i.val)`.
  let P_lift : Fin n → Fin 3 → Lex (β × ℕ) := fun i ax ↦ toLex (P i ax, i.val)
  have hdist : CoordDistinct P_lift := by
    intro ax i j hne heq
    have hval := congrArg (fun x ↦ (ofLex x).2) heq
    exact hne (Fin.ext hval)
  let U : Finset (Fin n) := Finset.univ
  let p : ℝ := 1 / (2 * (r : ℝ))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    linarith
  -- For each heavy corner `γ` (`conf ≥ r`), pick its deterministic grid net `gridNet γ`.
  let gridNet : OpenCorner (Lex (β × ℕ)) → Finset (Fin n) := fun γ ↦
    if r ≤ (cornerConfSet P_lift γ).card then
      (exists_grid_net_3d hdist (cornerConfSet P_lift γ) hr).choose
    else ∅
  have hgrid_spec : ∀ γ : OpenCorner (Lex (β × ℕ)),
      ((gridNet γ).card : ℝ) ≤
        4096 * ((1 : ℝ) + ((cornerConfSet P_lift γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3) ∧
      (r ≤ (cornerConfSet P_lift γ).card →
        ∀ u : OpenCorner (Lex (β × ℕ)),
          r ≤ ((cornerConfSet P_lift γ).filter fun i ↦ inOpenCorner u (P_lift i)).card →
          ∃ i ∈ gridNet γ, inOpenCorner u (P_lift i)) := by
    intro γ
    by_cases hheavy : r ≤ (cornerConfSet P_lift γ).card
    · have hch := (exists_grid_net_3d hdist (cornerConfSet P_lift γ) hr).choose_spec
      simp only [gridNet, hheavy, ↓reduceIte]
      refine ⟨?_, fun _ ↦ hch.2.2⟩
      have h1 := hch.2.1
      have hcube_ineq : ∀ x : ℝ, 0 ≤ x → (x + 1) ^ 3 ≤ 8 * (1 + x ^ 3) := by
        intro x hx
        have : 8 * (1 + x ^ 3) - (x + 1) ^ 3 = 7 * x ^ 3 - 3 * x ^ 2 - 3 * x + 7 := by ring
        have hsq : 0 ≤ (x - 1) ^ 2 * (7 * x + 7) := by positivity
        have hdiff : 7 * x ^ 3 - 3 * x ^ 2 - 3 * x + 7 =
            (x - 1) ^ 2 * (7 * x + 7) + 4 * x ^ 2 + 4 * x := by ring
        nlinarith
      have h2 := hcube_ineq (((cornerConfSet P_lift γ).card : ℝ) / (r : ℝ)) (by positivity)
      rw [div_pow] at h2
      linarith
    · refine ⟨?_, fun h ↦ absurd h hheavy⟩
      simp only [gridNet, hheavy, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
  -- Define `netOf R := R ∪ (maxEmptyCorners P_lift R).biUnion gridNet`.
  let netOf : Finset (Fin n) → Finset (Fin n) :=
    fun R ↦ R ∪ (maxEmptyCorners P_lift R).biUnion gridNet
  -- Expected size bound via `expected_cube_V0_le`.
  have hexp_bound :
      ∑ R ∈ U.powerset, bernoulliWeight p U R * ((netOf R).card : ℝ) ≤
        12591105 * ((n : ℝ) / (r : ℝ) + 1) := by
    have hcard_le : ∀ R : Finset (Fin n),
        ((netOf R).card : ℝ) ≤
          (R.card : ℝ) + 4096 * ∑ γ ∈ maxEmptyCorners P_lift R,
            ((1 : ℝ) + ((cornerConfSet P_lift γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3) := by
      intro R
      have hnat : (netOf R).card ≤ R.card + ∑ γ ∈ maxEmptyCorners P_lift R, (gridNet γ).card :=
        le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add_left Finset.card_biUnion_le _)
      have hR_cast : ((netOf R).card : ℝ) ≤
          (R.card : ℝ) + ∑ γ ∈ maxEmptyCorners P_lift R, ((gridNet γ).card : ℝ) := by
        exact_mod_cast hnat
      have hsum_le : ∑ γ ∈ maxEmptyCorners P_lift R, ((gridNet γ).card : ℝ) ≤
          4096 * ∑ γ ∈ maxEmptyCorners P_lift R,
            ((1 : ℝ) + ((cornerConfSet P_lift γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun γ _ ↦ (hgrid_spec γ).1
      linarith
    have hterm_le := Finset.sum_le_sum fun R (_ : R ∈ U.powerset) ↦
      mul_le_mul_of_nonneg_left (hcard_le R) (bernoulliWeight_nonneg hp0 hp1 U R)
    have hsplit :
        ∑ R ∈ U.powerset, bernoulliWeight p U R *
          ((R.card : ℝ) + 4096 * ∑ γ ∈ maxEmptyCorners P_lift R,
            ((1 : ℝ) + ((cornerConfSet P_lift γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3)) =
        (∑ R ∈ U.powerset, bernoulliWeight p U R * (R.card : ℝ)) +
        4096 * ∑ R ∈ U.powerset, bernoulliWeight p U R *
          (∑ γ ∈ maxEmptyCorners P_lift R,
            ((1 : ℝ) + ((cornerConfSet P_lift γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro R _; ring
    have h1 := sum_bernoulliWeight_card_eq p U
    have hUcard : (U.card : ℝ) = (n : ℝ) := by simp [U, Fintype.card_fin]
    rw [hUcard] at h1
    have h2 := expected_cube_V0_le hdist (show 1 ≤ r by omega)
    have hp_n : p * (n : ℝ) = (n : ℝ) / (2 * (r : ℝ)) := by dsimp only [p]; ring
    have hnn : 0 ≤ (n : ℝ) / (r : ℝ) := by positivity
    have hhalf : (n : ℝ) / (2 * (r : ℝ)) ≤ (n : ℝ) / (r : ℝ) := by
      have : (n : ℝ) / (2 * (r : ℝ)) = ((n : ℝ) / (r : ℝ)) / 2 := by ring
      linarith
    linarith
  -- By probabilistic method (since `∑ bernoulliWeight = 1`), some `R` achieves `≤` expectation.
  have hexists_R : ∃ R ∈ U.powerset,
      ((netOf R).card : ℝ) ≤ 12591105 * ((n : ℝ) / (r : ℝ) + 1) := by
    by_contra hall; push Not at hall
    have hlt : 12591105 * ((n : ℝ) / (r : ℝ) + 1) <
        ∑ R ∈ U.powerset, bernoulliWeight p U R * ((netOf R).card : ℝ) := by
      have h1 : 12591105 * ((n : ℝ) / (r : ℝ) + 1) =
          ∑ R ∈ U.powerset, bernoulliWeight p U R * (12591105 * ((n : ℝ) / (r : ℝ) + 1)) := by
        rw [← Finset.sum_mul, sum_bernoulliWeight_eq_one, one_mul]
      rw [h1]
      apply Finset.sum_lt_sum
      · intro R hR
        exact mul_le_mul_of_nonneg_left (le_of_lt (hall R hR)) (bernoulliWeight_nonneg hp0 hp1 U R)
      · refine ⟨∅, Finset.empty_mem_powerset U, ?_⟩
        have hw_pos : 0 < bernoulliWeight p U ∅ := by
          rw [bernoulliWeight_eq_mul]
          simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero]
          have : 0 < 1 - p := by
            dsimp only [p]; rw [sub_pos, div_lt_one (by positivity)]
            have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
            linarith
          exact pow_pos this _
        exact mul_lt_mul_of_pos_left (hall ∅ (Finset.empty_mem_powerset U)) hw_pos
    linarith
  obtain ⟨R, _, hR_size⟩ := hexists_R
  refine ⟨netOf R, hR_size, ?_⟩
  intro u hu
  -- Lift `u : OpenCorner β` to `u_lift ax = (u ax).map (fun b ↦ toLex (b, 0))`.
  let u_lift : OpenCorner (Lex (β × ℕ)) := fun ax ↦ (u ax).map fun b ↦ toLex (b, 0)
  have hiff : ∀ i : Fin n, inOpenCorner u_lift (P_lift i) ↔ inOpenCorner u (P i) := by
    intro i
    apply forall_congr'; intro ax
    cases hux : u ax with
    | top => simp [u_lift, hux]
    | coe b =>
      simp only [u_lift, hux, WithTop.map_coe, WithTop.coe_lt_coe, Prod.Lex.lt_iff, P_lift,
        ofLex_toLex]
      exact ⟨fun h ↦ h.elim id (fun h2 ↦ absurd h2.2 (Nat.not_lt_zero _)), fun h ↦ Or.inl h⟩
  by_cases hhitR : ∃ i ∈ R, inOpenCorner u_lift (P_lift i)
  · obtain ⟨i, hiR, hi⟩ := hhitR
    exact ⟨i, Finset.mem_union_left _ hiR, (hiff i).mp hi⟩
  · push Not at hhitR
    obtain ⟨γ, hγV, hγ_ge⟩ := exists_maxEmptyCorner_ge P_lift R u_lift hhitR
    have hsub_conf : Finset.univ.filter (fun i ↦ inOpenCorner u (P i)) ⊆
        (cornerConfSet P_lift γ).filter (fun i ↦ inOpenCorner u_lift (P_lift i)) := by
      intro i hi
      have hiu := (hiff i).mpr (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun ax ↦
        lt_of_lt_of_le (hiu ax) (hγ_ge ax)⟩, hiu⟩
    have hconf_ge : r ≤ ((cornerConfSet P_lift γ).filter
        fun i ↦ inOpenCorner u_lift (P_lift i)).card :=
      le_trans hu (Finset.card_le_card hsub_conf)
    have hγ_heavy : r ≤ (cornerConfSet P_lift γ).card :=
      le_trans hconf_ge (Finset.card_filter_le _ _)
    obtain ⟨i, hiG, hi⟩ := (hgrid_spec γ).2 hγ_heavy u_lift hconf_ge
    exact ⟨i, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨γ, hγV, hiG⟩), (hiff i).mp hi⟩

/-! ### Part 4: Fractional `r`-shallow cutting + dual `ε`-net → `exists_shallow_cutting_3d` -/

/-- Trivial 3D grid `r`-shallow cover inside a heavy cell `S`: covers every `r`-shallow corner
`q` (`|S ∩ (-∞, q]| ≤ r`) using `≤ 27 * (|S| / r + 1)^3` open corners of conflict size `≤ 4 * r`. -/
private lemma exists_grid_shallow_cover_3d {n r : ℕ} {α : Type*} [LinearOrder α]
    {P : Fin n → Fin 3 → α} (hdist : CoordDistinct P) (S : Finset (Fin n)) (hr : 1 ≤ r)
    (γ : OpenCorner α) (hS_eq : S = cornerConfSet P γ) :
    ∃ G : Finset (OpenCorner α),
      (G.card : ℝ) ≤ 27 * ((S.card : ℝ) / (r : ℝ) + 1) ^ 3 ∧
      (∀ c ∈ G, (cornerConfSet P c).card ≤ 4 * r) ∧
      (∀ c ∈ G, ∀ (ax : Fin 3) (v : α), c ax = (v : WithTop α) →
        γ ax = (v : WithTop α) ∨ ∃ i ∈ S, P i ax = v) ∧
      (∀ q : Fin 3 → α,
        (∀ ax : Fin 3, (q ax : WithTop α) < γ ax) →
        (Finset.univ.filter fun i : Fin n ↦ ∀ ax, P i ax ≤ q ax).card ≤ r →
        ∃ c ∈ G, inOpenCorner c q) := by
  classical
  -- On each axis, take the breakpoints of `S` at ranks `0, r, 2r, ...` together with `γ ax`.
  let rank (ax : Fin 3) (i : Fin n) : ℕ := (S.filter fun j ↦ P j ax < P i ax).card
  let breaks (ax : Fin 3) : Finset (WithTop α) :=
    insert (γ ax)
      ((S.filter fun i ↦ rank ax i % r = 0).image fun i ↦ (P i ax : WithTop α))
  -- Rank is injective on `S`.
  have hrank_inj : ∀ ax : Fin 3, Set.InjOn (rank ax) (S : Set (Fin n)) := by
    intro ax i hi j hj heq
    by_contra hne
    rcases lt_or_gt_of_ne (hdist ax i j hne) with hlt | hgt
    · have hss : S.filter (fun t ↦ P t ax < P i ax) ⊂ S.filter (fun t ↦ P t ax < P j ax) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ ?_, fun hEq ↦ ?_⟩
        · obtain ⟨htS, htlt⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨htS, lt_trans htlt hlt⟩
        · have hi_m : i ∈ S.filter (fun t ↦ P t ax < P j ax) := Finset.mem_filter.mpr ⟨hi, hlt⟩
          rw [← hEq] at hi_m; exact lt_irrefl _ (Finset.mem_filter.mp hi_m).2
      exact ne_of_lt (Finset.card_lt_card hss) heq
    · have hss : S.filter (fun t ↦ P t ax < P j ax) ⊂ S.filter (fun t ↦ P t ax < P i ax) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ ?_, fun hEq ↦ ?_⟩
        · obtain ⟨htS, htlt⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨htS, lt_trans htlt hgt⟩
        · have hj_m : j ∈ S.filter (fun t ↦ P t ax < P i ax) := Finset.mem_filter.mpr ⟨hj, hgt⟩
          rw [← hEq] at hj_m; exact lt_irrefl _ (Finset.mem_filter.mp hj_m).2
      exact ne_of_gt (Finset.card_lt_card hss) heq
  -- Bound `(breaks ax).card ≤ S.card / r + 2`.
  have hbreaks_card : ∀ ax : Fin 3, (breaks ax).card ≤ S.card / r + 2 := by
    intro ax
    let Mset := S.filter fun i ↦ rank ax i % r = 0
    have hM_le : Mset.card ≤ S.card / r + 1 := by
      have hsub : Mset.image (fun i ↦ rank ax i / r) ⊆ Finset.range (S.card / r + 1) := by
        intro m hm
        obtain ⟨i, hiM, rfl⟩ := Finset.mem_image.mp hm
        have hle : rank ax i ≤ S.card := Finset.card_filter_le _ _
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
      have hinj_div : Set.InjOn (fun i ↦ rank ax i / r) (Mset : Set (Fin n)) := by
        intro i hi j hj heq
        have hmod1 : rank ax i % r = 0 := (Finset.mem_filter.mp hi).2
        have hmod2 : rank ax j % r = 0 := (Finset.mem_filter.mp hj).2
        have hr_eq : rank ax i = rank ax j := by
          have e1 := Nat.div_add_mod (rank ax i) r
          have e2 := Nat.div_add_mod (rank ax j) r
          have hm : r * (rank ax i / r) = r * (rank ax j / r) := congrArg (r * ·) heq
          omega
        exact hrank_inj ax (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hr_eq
      rw [← Finset.card_image_of_injOn hinj_div]
      calc (Mset.image (fun i ↦ rank ax i / r)).card
          ≤ (Finset.range (S.card / r + 1)).card := Finset.card_le_card hsub
        _ = S.card / r + 1 := Finset.card_range _
    calc (breaks ax).card
        ≤ (Mset.image fun i ↦ (P i ax : WithTop α)).card + 1 := Finset.card_insert_le _ _
      _ ≤ Mset.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ S.card / r + 2 := by omega
  -- Grid corners in `Fintype.piFinset breaks` with conflict size `≤ 4 * r`.
  let G : Finset (OpenCorner α) :=
    (Fintype.piFinset breaks).filter fun c ↦ (cornerConfSet P c).card ≤ 4 * r
  have hG_card : (G.card : ℝ) ≤ 27 * ((S.card : ℝ) / (r : ℝ) + 1) ^ 3 := by
    have hnat : G.card ≤ (S.card / r + 2) ^ 3 := by
      calc G.card ≤ (Fintype.piFinset breaks).card := Finset.card_filter_le _ _
        _ = ∏ ax : Fin 3, (breaks ax).card := Fintype.card_piFinset breaks
        _ ≤ ∏ _ax : Fin 3, (S.card / r + 2) :=
            Finset.prod_le_prod fun ax _ ↦ hbreaks_card ax
        _ = (S.card / r + 2) ^ 3 := by simp
    have hdiv : ((S.card / r : ℕ) : ℝ) ≤ (S.card : ℝ) / (r : ℝ) := Nat.cast_div_le
    have hbase : ((S.card / r + 2 : ℕ) : ℝ) ≤ 3 * ((S.card : ℝ) / (r : ℝ) + 1) := by
      have : (0 : ℝ) ≤ (S.card : ℝ) / (r : ℝ) := by positivity
      push_cast; linarith
    calc (G.card : ℝ) ≤ ((S.card / r + 2 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hnat
      _ ≤ (3 * ((S.card : ℝ) / (r : ℝ) + 1)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hbase 3
      _ = 27 * ((S.card : ℝ) / (r : ℝ) + 1) ^ 3 := by ring
  refine ⟨G, hG_card, fun c hc ↦ (Finset.mem_filter.mp hc).2, ?_, ?_⟩
  · intro c hc ax v hcv
    have hc_br := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc).1 ax
    rw [hcv] at hc_br
    rcases Finset.mem_insert.mp hc_br with heq | himg
    · exact Or.inl heq.symm
    · obtain ⟨i, hiM, hpi⟩ := Finset.mem_image.mp himg
      exact Or.inr ⟨i, (Finset.mem_filter.mp hiM).1, WithTop.coe_injective hpi⟩
  intro q hqγ hq_sh
  -- For each axis `ax`, pick the smallest breakpoint `c ax ∈ breaks ax` strictly above `q ax`.
  have hnext : ∀ ax : Fin 3, ∃ b ∈ breaks ax, (q ax : WithTop α) < b ∧ b ≤ γ ax ∧
      (S.filter fun i ↦ q ax < P i ax ∧ (P i ax : WithTop α) < b).card ≤ r := by
    intro ax
    let above := (breaks ax).filter fun b ↦ (q ax : WithTop α) < b
    have habove_ne : above.Nonempty :=
      ⟨γ ax, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hqγ ax⟩⟩
    let b := above.min' habove_ne
    have hb_mem := Finset.mem_filter.mp (Finset.min'_mem above habove_ne)
    have hb_le : b ≤ γ ax :=
      Finset.min'_le above (γ ax) (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hqγ ax⟩)
    refine ⟨b, hb_mem.1, hb_mem.2, hb_le, ?_⟩
    let gap := S.filter fun i ↦ q ax < P i ax ∧ (P i ax : WithTop α) < b
    by_cases hgap : gap.Nonempty
    · -- No element of `gap` has `rank ax i % r = 0` (otherwise it would be in `above` and `< b`!).
      have hnomod : ∀ i ∈ gap, rank ax i % r ≠ 0 := by
        intro i hi hmod
        obtain ⟨hiS, hi_gt, hi_lt⟩ := Finset.mem_filter.mp hi
        have hbr : (P i ax : WithTop α) ∈ breaks ax :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨hiS, hmod⟩, rfl⟩)
        have hab : (P i ax : WithTop α) ∈ above :=
          Finset.mem_filter.mpr ⟨hbr, WithTop.coe_lt_coe.mpr hi_gt⟩
        exact not_lt_of_ge (Finset.min'_le above _ hab) hi_lt
      -- Therefore `gap` lies strictly between two consecutive multiples of `r` in rank!
      obtain ⟨i_min, hi_min, hmin_le⟩ := Finset.exists_min_image gap (rank ax) hgap
      let k0 := rank ax i_min / r
      have hgap_sub : gap.image (rank ax) ⊆ Finset.Ico (k0 * r) ((k0 + 1) * r) := by
        intro m hm
        obtain ⟨j, hj_gap, rfl⟩ := Finset.mem_image.mp hm
        have hle_min : rank ax i_min ≤ rank ax j := hmin_le j hj_gap
        have hge_k0 : k0 * r ≤ rank ax j :=
          le_trans (Nat.div_mul_le_self (rank ax i_min) r) hle_min
        -- Could `rank ax j ≥ (k0 + 1) * r`? Then the element of `S` at rank `(k0 + 1) * r` lies in
        -- `gap` and has `rank % r = 0`, contradicting `hnomod`!
        have hlt_k1 : rank ax j < (k0 + 1) * r := by
          by_contra hge; push Not at hge
          -- The ranks of `S` form `{0, 1, ..., S.card - 1}`!
          have hsurj : (S.image (rank ax)) = Finset.range S.card := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro t ht
              obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp ht
              refine Finset.mem_range.mpr (Finset.card_lt_card ?_)
              refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hEq ↦ ?_⟩
              have hxF : x ∈ S.filter (fun y ↦ P y ax < P x ax) := hEq.symm ▸ hxS
              exact lt_irrefl _ (Finset.mem_filter.mp hxF).2
            · rw [Finset.card_range, Finset.card_image_of_injOn (hrank_inj ax)]
          have hk1_lt_S : (k0 + 1) * r < S.card := by
            have hjS : j ∈ S := (Finset.mem_filter.mp hj_gap).1
            have : rank ax j ∈ Finset.range S.card := hsurj ▸ Finset.mem_image_of_mem _ hjS
            exact lt_of_le_of_lt hge (Finset.mem_range.mp this)
          have hk1_mem : (k0 + 1) * r ∈ S.image (rank ax) :=
            hsurj.symm ▸ Finset.mem_range.mpr hk1_lt_S
          obtain ⟨w, hwS, hw_rank⟩ := Finset.mem_image.mp hk1_mem
          have hrank_mono : ∀ x ∈ S, ∀ y ∈ S, rank ax x < rank ax y → P x ax < P y ax := by
            intro x _ y _ hlt
            by_contra hle; push Not at hle
            have hsub : S.filter (fun t ↦ P t ax < P y ax) ⊆ S.filter (fun t ↦ P t ax < P x ax) :=
              fun t ht ↦ Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp ht).1, lt_of_lt_of_le (Finset.mem_filter.mp ht).2 hle⟩
            exact not_lt_of_ge (Finset.card_le_card hsub) hlt
          have hmin_lt_k1 : rank ax i_min < (k0 + 1) * r := by
            have h1 := Nat.lt_div_mul_add (a := rank ax i_min) (b := r) hr
            have h2 : (k0 + 1) * r = k0 * r + r := by ring
            dsimp only [k0] at h2 ⊢
            omega
          have hw_gt : q ax < P w ax :=
            lt_trans (Finset.mem_filter.mp hi_min).2.1
              (hrank_mono i_min (Finset.mem_filter.mp hi_min).1 w hwS (hw_rank ▸ hmin_lt_k1))
          have hw_le_j : P w ax ≤ P j ax := by
            rcases eq_or_lt_of_le hge with hEq | hLt
            · have : w = j := hrank_inj ax hwS (Finset.mem_filter.mp hj_gap).1 (hw_rank.trans hEq)
              subst this; exact le_rfl
            · exact le_of_lt (hrank_mono w hwS j (Finset.mem_filter.mp hj_gap).1 (hw_rank ▸ hLt))
          have hw_lt : (P w ax : WithTop α) < b :=
            lt_of_le_of_lt (WithTop.coe_le_coe.mpr hw_le_j) (Finset.mem_filter.mp hj_gap).2.2
          have hw_gap : w ∈ gap := Finset.mem_filter.mpr ⟨hwS, hw_gt, hw_lt⟩
          exact hnomod w hw_gap (by rw [hw_rank]; exact Nat.mul_mod_left (k0 + 1) r)
        exact Finset.mem_Ico.mpr ⟨hge_k0, hlt_k1⟩
      rw [← Finset.card_image_of_injOn ((hrank_inj ax).mono (Finset.filter_subset _ S))]
      calc (gap.image (rank ax)).card
          ≤ (Finset.Ico (k0 * r) ((k0 + 1) * r)).card := Finset.card_le_card hgap_sub
        _ = (k0 + 1) * r - k0 * r := Nat.card_Ico _ _
        _ = r := by
            have : (k0 + 1) * r = k0 * r + r := by ring
            omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hgap
      change gap.card ≤ r
      rw [hgap, Finset.card_empty]; exact Nat.zero_le r
  let c : OpenCorner α := fun ax ↦ (hnext ax).choose
  have hc_br : ∀ ax, c ax ∈ breaks ax := fun ax ↦ (hnext ax).choose_spec.1
  have hc_gt : inOpenCorner c q := fun ax ↦ (hnext ax).choose_spec.2.1
  have hc_le : ∀ ax, c ax ≤ γ ax := fun ax ↦ (hnext ax).choose_spec.2.2.1
  have hc_gap : ∀ ax, (S.filter fun i ↦ q ax < P i ax ∧ (P i ax : WithTop α) < c ax).card ≤ r :=
    fun ax ↦ (hnext ax).choose_spec.2.2.2
  -- Show `(cornerConfSet P c).card ≤ 4 * r`.
  have hc_conf : (cornerConfSet P c).card ≤ 4 * r := by
    let Qdom := Finset.univ.filter fun i : Fin n ↦ ∀ ax, P i ax ≤ q ax
    let G0 := S.filter fun i ↦ q 0 < P i 0 ∧ (P i 0 : WithTop α) < c 0
    let G1 := S.filter fun i ↦ q 1 < P i 1 ∧ (P i 1 : WithTop α) < c 1
    let G2 := S.filter fun i ↦ q 2 < P i 2 ∧ (P i 2 : WithTop α) < c 2
    have hsub : cornerConfSet P c ⊆ Qdom ∪ G0 ∪ G1 ∪ G2 := by
      intro i hi
      have hic : inOpenCorner c (P i) := (Finset.mem_filter.mp hi).2
      have hiS : i ∈ S := by
        rw [hS_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun ax ↦ lt_of_lt_of_le (hic ax) (hc_le ax)⟩
      by_cases hdom : ∀ ax, P i ax ≤ q ax
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdom⟩)))
      · push Not at hdom
        obtain ⟨ax, hax⟩ := hdom
        fin_cases ax
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiS, hax, hic 0⟩)))
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiS, hax, hic 1⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiS, hax, hic 2⟩)
    calc (cornerConfSet P c).card
        ≤ (Qdom ∪ G0 ∪ G1 ∪ G2).card := Finset.card_le_card hsub
      _ ≤ (Qdom ∪ G0 ∪ G1).card + G2.card := Finset.card_union_le _ _
      _ ≤ (Qdom ∪ G0).card + G1.card + G2.card := by
          have := Finset.card_union_le (Qdom ∪ G0) G1; omega
      _ ≤ Qdom.card + G0.card + G1.card + G2.card := by
          have := Finset.card_union_le Qdom G0; omega
      _ ≤ r + r + r + r := by
          have hq : Qdom.card ≤ r := hq_sh
          have h0 : G0.card ≤ r := hc_gap 0
          have h1 : G1.card ≤ r := hc_gap 1
          have h2 : G2.card ≤ r := hc_gap 2
          omega
      _ = 4 * r := by ring
  refine ⟨c, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hc_br, hc_conf⟩, hc_gt⟩

/-- Counting list elements satisfying `p` equals counting satisfying indices in `Fin L.length`. -/
private lemma list_filter_length_eq_finset_card {α : Type*} (L : List α)
    (p : α → Prop) [DecidablePred p] :
    (L.filter fun x ↦ decide (p x)).length =
      (Finset.univ.filter fun i : Fin L.length ↦ p L[i]).card := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.filter_cons]
    have hsplit : (Finset.univ.filter fun i : Fin (a :: tl).length ↦ p (a :: tl)[i]).card =
        (if p a then 1 else 0) + (Finset.univ.filter fun i : Fin tl.length ↦ p tl[i]).card := by
      rw [Finset.card_filter, Finset.card_filter]
      exact Fin.sum_univ_succ fun i : Fin (tl.length + 1) ↦ if p (a :: tl)[i] then 1 else 0
    rw [hsplit, ← ih]
    by_cases hpa : p a
    · simp [hpa, add_comm]
    · simp [hpa]

/-- **Unconditional 3D Dominance `r`-Shallow Cutting Theorem** (Afshani–Tsakalidis 2018, invoked
at `main.tex:820-831`):
For any list `P` of `n` points in `β^3` (`[LinearOrder β]`) and any threshold `r ≥ 1`, there
exists a cutting `Ξ : List (OpenCorner β)` such that:
1. **Size**: `Ξ.length ≤ C_cut * (P.length / r + 1)` (with explicit constant `C_cut`),
2. **Conflict bound**: every cell `γ ∈ Ξ` has `openCornerConflictCount P γ ≤ 4 * r`, and
3. **Covering**: every `r`-shallow dominance query corner `q : Fin 3 → β`
   (`domConflictCount P q ≤ r`) satisfies `inOpenCorner γ q` for some `γ ∈ Ξ`. -/
public theorem exists_shallow_cutting_3d {β : Type*} [LinearOrder β]
    (P : List (Fin 3 → β)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ Ξ : List (OpenCorner β),
      Ξ.length ≤ 10 ^ 14 * (P.length / r + 1) ∧
      (∀ γ ∈ Ξ, openCornerConflictCount P γ ≤ 4 * r) ∧
      (∀ q : Fin 3 → β, domConflictCount P q ≤ r → ∃ γ ∈ Ξ, inOpenCorner γ q) := by
  classical
  let n := P.length
  let P_arr : Fin n → Fin 3 → β := fun i ↦ P[i]
  -- Tie-break coordinates to obtain `CoordDistinct P_lift`.
  let P_lift : Fin n → Fin 3 → Lex (β × ℕ) := fun i ax ↦ toLex (P_arr i ax, i.val)
  have hdist : CoordDistinct P_lift := by
    intro ax i j hne heq
    exact hne (Fin.ext (congrArg (fun x ↦ (ofLex x).2) heq))
  let U : Finset (Fin n) := Finset.univ
  let p : ℝ := 1 / (2 * (r : ℝ))
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 / 2 := by
    dsimp only [p]; rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr; linarith
  -- For each `γ ∈ allCandCorners P_lift`, pick its grid `r`-shallow cover `gridCov γ` if heavy.
  let gridCov : OpenCorner (Lex (β × ℕ)) → Finset (OpenCorner (Lex (β × ℕ))) := fun γ ↦
    if (cornerConfSet P_lift γ).card ≤ 4 * r then {γ}
    else (exists_grid_shallow_cover_3d hdist (cornerConfSet P_lift γ) hr γ rfl).choose
  have hgridCov_spec : ∀ γ : OpenCorner (Lex (β × ℕ)),
      ((gridCov γ).card : ℝ) ≤
        216 * ((1 : ℝ) + ((cornerConfSet P_lift γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3) ∧
      (∀ c ∈ gridCov γ, (cornerConfSet P_lift c).card ≤ 4 * r) ∧
      (∀ c ∈ gridCov γ, ∀ (ax : Fin 3) (v : Lex (β × ℕ)), c ax = (v : WithTop _) →
        γ ax = (v : WithTop _) ∨ ∃ i : Fin n, P_lift i ax = v) ∧
      (∀ q : Fin 3 → Lex (β × ℕ),
        (∀ ax, (q ax : WithTop (Lex (β × ℕ))) < γ ax) →
        (Finset.univ.filter fun i : Fin n ↦ ∀ ax, P_lift i ax ≤ q ax).card ≤ r →
        ∃ c ∈ gridCov γ, inOpenCorner c q) := by
    intro γ
    by_cases hlight : (cornerConfSet P_lift γ).card ≤ 4 * r
    · simp only [gridCov, hlight, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hnn : 0 ≤ ((cornerConfSet P_lift γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3 := by positivity
        simp only [Finset.card_singleton, Nat.cast_one]
        linarith
      · intro c hc; rw [Finset.mem_singleton.mp hc]; exact hlight
      · intro c hc ax v hcv; rw [Finset.mem_singleton.mp hc] at hcv; exact Or.inl hcv
      · intro q hq _; exact ⟨γ, Finset.mem_singleton_self γ, hq⟩
    · simp only [gridCov, hlight, ↓reduceIte]
      have hch :=
        (exists_grid_shallow_cover_3d hdist (cornerConfSet P_lift γ) hr γ rfl).choose_spec
      refine ⟨?_, hch.2.1, fun c hc ax v hcv ↦ ?_, hch.2.2.2⟩
      · have hcube_ineq : ∀ x : ℝ, 0 ≤ x → (x + 1) ^ 3 ≤ 8 * (1 + x ^ 3) := by
          intro x hx
          have hsq : 0 ≤ (x - 1) ^ 2 * (7 * x + 7) := by positivity
          nlinarith
        have h2 := hcube_ineq (((cornerConfSet P_lift γ).card : ℝ) / (r : ℝ)) (by positivity)
        rw [div_pow] at h2
        linarith [hch.1]
      · rcases hch.2.2.1 c hc ax v hcv with h1 | ⟨i, _, hpi⟩
        · exact Or.inl h1
        · exact Or.inr ⟨i, hpi⟩
  -- Define `cutOf R := (maxEmptyCorners P_lift R).biUnion gridCov`.
  let cutOf : Finset (Fin n) → Finset (OpenCorner (Lex (β × ℕ))) :=
    fun R ↦ (maxEmptyCorners P_lift R).biUnion gridCov
  -- Finite universe `F` of all cells ever produced by `cutOf R` over `R ⊆ U`.
  let F : Finset (OpenCorner (Lex (β × ℕ))) := U.powerset.biUnion cutOf
  have hF_conf : ∀ c ∈ F, (cornerConfSet P_lift c).card ≤ 4 * r := by
    intro c hc
    obtain ⟨R, _, hcR⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨γ, _, hcg⟩ := Finset.mem_biUnion.mp hcR
    exact (hgridCov_spec γ).2.1 c hcg
  -- Integer Bernoulli weights: multiply `bernoulliWeight p U R` by `D = 8 * (2 * r)^n`!
  -- Specifically, `wInt R = 8 * (2 * r - 1)^(n - |R|)` gives `(wInt R : ℝ) / D = bernoulliWeight`.
  let D : ℕ := 8 * (2 * r) ^ n
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  let wInt : Finset (Fin n) → ℕ := fun R ↦ 8 * (2 * r - 1) ^ (n - R.card)
  have hwInt_eq : ∀ R ∈ U.powerset, (wInt R : ℝ) = (D : ℝ) * bernoulliWeight p U R := by
    intro R hR
    have hcardR : R.card ≤ n := by
      have := Finset.card_le_card (Finset.mem_powerset.mp hR)
      simpa [U, Fintype.card_fin] using this
    have h1mp : 1 - p = ((2 * r - 1 : ℕ) : ℝ) / (2 * (r : ℝ)) := by
      dsimp only [p]
      have hsub : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub]; field_simp
    have hpow_split : (2 * (r : ℝ)) ^ n =
        (2 * (r : ℝ)) ^ R.card * (2 * (r : ℝ)) ^ (n - R.card) := by
      rw [← pow_add, Nat.add_sub_of_le hcardR]
    have hUcard : U.card = n := by simp [U, Fintype.card_fin]
    dsimp only [wInt, D, p]
    rw [bernoulliWeight_eq_mul, hUcard, h1mp]
    push_cast
    rw [hpow_split, one_div, inv_pow, div_pow]
    have h2r_ne : (2 * (r : ℝ)) ^ R.card ≠ 0 := by positivity
    have h2r_ne2 : (2 * (r : ℝ)) ^ (n - R.card) ≠ 0 := by positivity
    field_simp
  -- Multiplicity `mult c := ∑ R ∈ U.powerset with c ∈ cutOf R, wInt R`.
  let mult : OpenCorner (Lex (β × ℕ)) → ℕ := fun c ↦
    ∑ R ∈ U.powerset.filter (fun R ↦ c ∈ cutOf R), wInt R
  let M : ℕ := ∑ c ∈ F, mult c
  -- Upper bound on `M / D = 𝔼_p [|cutOf R|] ≤ 663984 * (n / (2 * r) + 1)`.
  have hM_le : (M : ℝ) ≤ (D : ℝ) * (663984 * ((n : ℝ) / (2 * (r : ℝ)) + 1)) := by
    have hM_eq : (M : ℝ) = (D : ℝ) *
        ∑ R ∈ U.powerset, bernoulliWeight p U R * ((cutOf R).card : ℝ) := by
      have hswapM : M = ∑ R ∈ U.powerset, wInt R * (cutOf R).card := by
        dsimp only [M, mult]
        calc ∑ c ∈ F, ∑ R ∈ U.powerset.filter (fun R ↦ c ∈ cutOf R), wInt R
            = ∑ R ∈ U.powerset, ∑ _c ∈ cutOf R, wInt R := by
              refine Finset.sum_comm' fun c R ↦ ?_
              simp only [Finset.mem_filter]
              exact ⟨fun ⟨_, hRU, hcR⟩ ↦ ⟨hcR, hRU⟩,
                fun ⟨hcR, hRU⟩ ↦ ⟨Finset.mem_biUnion.mpr ⟨R, hRU, hcR⟩, hRU, hcR⟩⟩
          _ = ∑ R ∈ U.powerset, wInt R * (cutOf R).card := by
              apply Finset.sum_congr rfl; intro R _
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hswapM, Finset.mul_sum]
      push_cast
      apply Finset.sum_congr rfl; intro R hR
      rw [hwInt_eq R hR]; ring
    rw [hM_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg D)
    have hcut_le : ∀ R : Finset (Fin n),
        ((cutOf R).card : ℝ) ≤
          216 * ∑ γ ∈ maxEmptyCorners P_lift R,
            ((1 : ℝ) + ((cornerConfSet P_lift γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3) := by
      intro R
      have hnat : (cutOf R).card ≤ ∑ γ ∈ maxEmptyCorners P_lift R, (gridCov γ).card :=
        Finset.card_biUnion_le
      have hcast : ((cutOf R).card : ℝ) ≤
          ∑ γ ∈ maxEmptyCorners P_lift R, ((gridCov γ).card : ℝ) := by exact_mod_cast hnat
      have hsum := Finset.sum_le_sum fun γ (_ : γ ∈ maxEmptyCorners P_lift R) ↦
        (hgridCov_spec γ).1
      rw [← Finset.mul_sum] at hsum
      linarith
    calc ∑ R ∈ U.powerset, bernoulliWeight p U R * ((cutOf R).card : ℝ)
        ≤ ∑ R ∈ U.powerset, bernoulliWeight p U R *
            (216 * ∑ γ ∈ maxEmptyCorners P_lift R,
              ((1 : ℝ) + ((cornerConfSet P_lift γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3)) :=
          Finset.sum_le_sum fun R _ ↦
            mul_le_mul_of_nonneg_left (hcut_le R) (bernoulliWeight_nonneg hp0 (by linarith) U R)
      _ = 216 * ∑ R ∈ U.powerset, bernoulliWeight p U R *
            (∑ γ ∈ maxEmptyCorners P_lift R,
              ((1 : ℝ) + ((cornerConfSet P_lift γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro R _; ring
      _ ≤ 216 * (3074 * ((n : ℝ) / (2 * (r : ℝ)) + 1)) :=
          mul_le_mul_of_nonneg_left (expected_cube_V0_le hdist hr) (by norm_num)
      _ = 663984 * ((n : ℝ) / (2 * (r : ℝ)) + 1) := by ring
  -- Replicate each `c ∈ F` `mult c` times into a list `Xlist` of length `M` in the DUAL order!
  let Xlist : List (OpenCorner (Lex (β × ℕ))) :=
    F.toList.flatMap fun c ↦ List.replicate (mult c) c
  have hX_len : Xlist.length = M := by
    dsimp only [Xlist, M]
    rw [List.length_flatMap]
    simp only [List.length_replicate]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  let r' : ℕ := D / 2
  have hr'_ge4 : 4 ≤ r' := by
    dsimp only [r', D]
    have hpow : 1 ≤ (2 * r) ^ n := Nat.one_le_pow n (2 * r) (by omega)
    omega
  have hD_even : 2 * r' = D := by dsimp only [r', D]; omega
  -- Apply `exists_dominance_eps_net` to dual points `X_dual`.
  let X_dual : Fin Xlist.length → Fin 3 → OrderDual (WithTop (Lex (β × ℕ))) :=
    fun idx ax ↦ OrderDual.toDual (Xlist[idx] ax)
  obtain ⟨N, hN_card, hN_hit⟩ := exists_dominance_eps_net X_dual hr'_ge4
  -- Project `N` back to `OpenCorner β` by taking `(ofLex _).1` on each coordinate.
  let projCorner : OpenCorner (Lex (β × ℕ)) → OpenCorner β :=
    fun c ax ↦ (c ax).map fun x ↦ (ofLex x).1
  let Ξ : List (OpenCorner β) := N.toList.map fun idx ↦ projCorner Xlist[idx]
  refine ⟨Ξ, ?_, ?_, ?_⟩
  · -- Size bound: `Ξ.length = N.card ≤ 10^12 * (n / r + 1)`.
    have hlen : Ξ.length = N.card := by simp [Ξ]
    have hM_div : (Xlist.length : ℝ) / (r' : ℝ) ≤
        2 * (663984 * ((n : ℝ) / (2 * (r : ℝ)) + 1)) := by
      rw [hX_len]
      have hr'_pos : (0 : ℝ) < (r' : ℝ) := by positivity
      have hDr' : (D : ℝ) = 2 * (r' : ℝ) := by exact_mod_cast hD_even.symm
      rw [div_le_iff₀ hr'_pos]
      have hM_le' := hM_le
      rw [hDr'] at hM_le'
      linarith only [hM_le']
    have hdiv_nat : (n : ℝ) / (2 * (r : ℝ)) ≤ ((n / r : ℕ) : ℝ) + 1 := by
      have h1 : n < (n / r + 1) * r := by
        have := Nat.lt_div_mul_add (a := n) (b := r) hr
        have h2 : (n / r + 1) * r = n / r * r + r := by ring
        omega
      have h2 : (n : ℝ) ≤ (((n / r : ℕ) : ℝ) + 1) * (r : ℝ) := by
        have : (n : ℝ) < (((n / r + 1) * r : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at this; linarith
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ ((n / r : ℕ) : ℝ) + 1 := by positivity
      nlinarith
    have hreal : (Ξ.length : ℝ) ≤ (10 ^ 14 * (n / r + 1) : ℕ) := by
      rw [hlen]
      push_cast
      have h1 := hN_card
      have h2 : (Xlist.length : ℝ) / (r' : ℝ) + 1 ≤
          1327968 * (((n / r : ℕ) : ℝ) + 1) + 1327969 := by
        linarith only [hM_div, hdiv_nat]
      have h3 : (1 : ℝ) ≤ ((n / r : ℕ) : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (n / r)]
      nlinarith
    exact_mod_cast hreal
  · -- Conflict bound: every `γ ∈ Ξ` has `openCornerConflictCount P γ ≤ 4 * r`.
    intro γ hγ
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hγ
    have hc_mem_X : Xlist[idx] ∈ Xlist := List.getElem_mem _
    have hc_mem_F : Xlist[idx] ∈ F := by
      obtain ⟨c', hc'L, hrep⟩ := List.mem_flatMap.mp hc_mem_X
      have heq := List.eq_of_mem_replicate hrep
      exact heq ▸ Finset.mem_toList.mp hc'L
    have hconf_lift := hF_conf Xlist[idx] hc_mem_F
    -- Map `P` indices with `inOpenCorner (projCorner c) P[i]` into `cornerConfSet P_lift c`.
    have hcount_eq : openCornerConflictCount P (projCorner Xlist[idx]) =
        (Finset.univ.filter fun i : Fin n ↦ inOpenCorner (projCorner Xlist[idx]) (P_arr i)).card :=
      list_filter_length_eq_finset_card P (inOpenCorner (projCorner Xlist[idx]))
    rw [hcount_eq]
    refine le_trans (Finset.card_le_card ?_) hconf_lift
    intro i hi
    have hin := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun ax ↦ ?_⟩
    have hax := hin ax
    cases hcx : Xlist[idx] ax with
    | top => exact WithTop.coe_lt_top _
    | coe v =>
      simp only [projCorner, hcx, WithTop.map_coe, WithTop.coe_lt_coe] at hax
      exact WithTop.coe_lt_coe.mpr (Prod.Lex.lt_iff.mpr (Or.inl hax))
  · -- Covering: every `r`-shallow `q : Fin 3 → β` is covered by some `γ ∈ Ξ`.
    intro q hq_sh
    -- Lift `q` to `q_lift ax = toLex (q ax, n)`.
    let q_lift : Fin 3 → Lex (β × ℕ) := fun ax ↦ toLex (q ax, n)
    have hdom_eq : (Finset.univ.filter fun i : Fin n ↦ ∀ ax, P_lift i ax ≤ q_lift ax).card =
        domConflictCount P q := by
      have hiff : ∀ i : Fin n, (∀ ax, P_lift i ax ≤ q_lift ax) ↔ (∀ ax, P_arr i ax ≤ q ax) := by
        intro i
        apply forall_congr'; intro ax
        simp only [P_lift, q_lift, Prod.Lex.le_iff, ofLex_toLex]
        constructor
        · rintro (hlt | ⟨heq, _⟩)
          · exact le_of_lt hlt
          · exact le_of_eq heq
        · intro hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, le_of_lt i.isLt⟩
      have hfilt_eq : (Finset.univ.filter fun i : Fin n ↦ ∀ ax, P_lift i ax ≤ q_lift ax) =
          Finset.univ.filter fun i : Fin n ↦ ∀ ax, P_arr i ax ≤ q ax := by
        ext i; simp [hiff i]
      rw [hfilt_eq]
      exact (list_filter_length_eq_finset_card P (fun p ↦ ∀ ax, p ax ≤ q ax)).symm
    let Qdom := Finset.univ.filter fun i : Fin n ↦ ∀ ax, P_lift i ax ≤ q_lift ax
    have hQdom_card : Qdom.card ≤ r := hdom_eq ▸ hq_sh
    -- Dual query `u_dual ax = some (toDual (some (q_lift ax)))`:
    -- `inOpenCorner u_dual (X_dual idx)` iff `inOpenCorner Xlist[idx] q_lift`!
    let u_dual : OpenCorner (OrderDual (WithTop (Lex (β × ℕ)))) :=
      fun ax ↦ WithTop.some (OrderDual.toDual (WithTop.some (q_lift ax)))
    have hdual_iff : ∀ idx : Fin Xlist.length,
        inOpenCorner u_dual (X_dual idx) ↔ inOpenCorner Xlist[idx] q_lift := by
      intro idx
      apply forall_congr'; intro ax
      simp only [u_dual, X_dual]
      exact WithTop.coe_lt_coe.trans OrderDual.toDual_lt_toDual
    -- Show `u_dual` contains at least `r' = D / 2` points of `X_dual`.
    have hu_dual_cnt : r' ≤ (Finset.univ.filter fun idx : Fin Xlist.length ↦
        inOpenCorner u_dual (X_dual idx)).card := by
      -- Count of `idx` with `inOpenCorner Xlist[idx] q_lift` equals `∑_{c ∈ F, ...} mult c`.
      have hcnt_eq : (Finset.univ.filter fun idx : Fin Xlist.length ↦
            inOpenCorner u_dual (X_dual idx)).card =
          ∑ c ∈ F.filter (fun c ↦ inOpenCorner c q_lift), mult c := by
        have h1 : (Finset.univ.filter fun idx : Fin Xlist.length ↦
              inOpenCorner u_dual (X_dual idx)).card =
            (Xlist.filter fun c ↦ decide (inOpenCorner c q_lift)).length := by
          have hfeq : (Finset.univ.filter fun idx : Fin Xlist.length ↦
                inOpenCorner u_dual (X_dual idx)) =
              Finset.univ.filter fun idx : Fin Xlist.length ↦ inOpenCorner Xlist[idx] q_lift := by
            ext idx; simp [hdual_iff idx]
          rw [hfeq]
          exact (list_filter_length_eq_finset_card Xlist (fun c ↦ inOpenCorner c q_lift)).symm
        rw [h1]
        dsimp only [Xlist]
        rw [List.filter_flatMap, List.length_flatMap]
        have hmap : ∀ c : OpenCorner (Lex (β × ℕ)),
            ((List.replicate (mult c) c).filter fun x ↦ decide (inOpenCorner x q_lift)).length =
              if inOpenCorner c q_lift then mult c else 0 := by
          intro c
          by_cases h : inOpenCorner c q_lift
          · simp [h]
          · simp [h]
        have hmap2 : (F.toList.map fun c ↦
            ((List.replicate (mult c) c).filter fun x ↦ decide (inOpenCorner x q_lift)).length) =
            F.toList.map fun c ↦ if inOpenCorner c q_lift then mult c else 0 := by
          apply List.map_congr_left; intro c _; exact hmap c
        change (F.toList.map fun c ↦
            ((List.replicate (mult c) c).filter
              fun x ↦ decide (inOpenCorner x q_lift)).length).sum = _
        rw [hmap2, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        change ∑ c ∈ F, (if inOpenCorner c q_lift then mult c else 0) = _
        rw [Finset.sum_filter]
      rw [hcnt_eq]
      -- Whenever `Disjoint Qdom R`, `q_lift` is covered by `cutOf R`, so `wInt R` is counted!
      have hge_disj : ∑ R ∈ U.powerset.filter (fun R ↦ Disjoint Qdom R), wInt R ≤
          ∑ c ∈ F.filter (fun c ↦ inOpenCorner c q_lift), mult c := by
        calc ∑ R ∈ U.powerset.filter (fun R ↦ Disjoint Qdom R), wInt R
            ≤ ∑ R ∈ U.powerset.filter (fun R ↦ ∃ c ∈ cutOf R, inOpenCorner c q_lift), wInt R := by
              refine Finset.sum_le_sum_of_subset ?_
              intro R hR
              obtain ⟨hRU, hdisj⟩ := Finset.mem_filter.mp hR
              refine Finset.mem_filter.mpr ⟨hRU, ?_⟩
              -- `q_lift` is `R`-empty (`∀ i ∈ R, ¬ inOpenCorner q_lift (P_lift i)`).
              have hq_empty : ∀ i ∈ R,
                  ¬ inOpenCorner (fun ax ↦ (q_lift ax : WithTop _)) (P_lift i) := by
                intro i hiR hin
                have hiQ : i ∈ Qdom := Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun ax ↦
                  le_of_lt (WithTop.coe_lt_coe.mp (hin ax))⟩
                exact Finset.disjoint_left.mp hdisj hiQ hiR
              obtain ⟨γ, hγV, hγ_ge⟩ :=
                exists_maxEmptyCorner_ge P_lift R (fun ax ↦ (q_lift ax : WithTop _)) hq_empty
              have hq_lt_γ : ∀ ax, (q_lift ax : WithTop (Lex (β × ℕ))) < γ ax := by
                intro ax
                refine lt_of_le_of_ne (hγ_ge ax) ?_
                intro heq
                have htight := ((mem_maxEmptyCorners P_lift R γ).mp hγV).2 ax (q_lift ax) heq.symm
                obtain ⟨j, _, hj_eq, _⟩ := htight
                have hval : j.val = n := congrArg (fun x ↦ (ofLex x).2) hj_eq
                exact ne_of_lt j.isLt hval
              obtain ⟨c, hcG, hcq⟩ := (hgridCov_spec γ).2.2.2 q_lift hq_lt_γ hQdom_card
              exact ⟨c, Finset.mem_biUnion.mpr ⟨γ, hγV, hcG⟩, hcq⟩
          _ ≤ ∑ R ∈ U.powerset,
                wInt R * ((cutOf R).filter fun c ↦ inOpenCorner c q_lift).card := by
              refine le_trans ?_ (Finset.sum_le_sum_of_subset
                (Finset.filter_subset (fun R ↦ ∃ c ∈ cutOf R, inOpenCorner c q_lift) U.powerset))
              apply Finset.sum_le_sum; intro R hR
              obtain ⟨c, hcR, hcq⟩ := (Finset.mem_filter.mp hR).2
              have hpos : 1 ≤ ((cutOf R).filter fun c ↦ inOpenCorner c q_lift).card :=
                Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcR, hcq⟩⟩
              exact Nat.le_mul_of_pos_right _ hpos
          _ = ∑ c ∈ F.filter (fun c ↦ inOpenCorner c q_lift), mult c := by
              dsimp only [mult]
              calc ∑ R ∈ U.powerset,
                    wInt R * ((cutOf R).filter fun c ↦ inOpenCorner c q_lift).card
                  = ∑ R ∈ U.powerset,
                      ∑ _c ∈ (cutOf R).filter (fun c ↦ inOpenCorner c q_lift), wInt R := by
                    apply Finset.sum_congr rfl; intro R _
                    rw [Finset.sum_const, smul_eq_mul, mul_comm]
                _ = ∑ c ∈ F.filter (fun c ↦ inOpenCorner c q_lift),
                      ∑ R ∈ U.powerset.filter (fun R ↦ c ∈ cutOf R), wInt R := by
                    refine Finset.sum_comm' fun R c ↦ ?_
                    simp only [Finset.mem_filter]
                    exact ⟨fun ⟨hRU, hcR, hcq⟩ ↦
                        ⟨⟨hRU, hcR⟩, Finset.mem_biUnion.mpr ⟨R, hRU, hcR⟩, hcq⟩,
                      fun ⟨⟨hRU, hcR⟩, _, hcq⟩ ↦ ⟨hRU, hcR, hcq⟩⟩
      -- Lower bound `∑_{Disjoint Qdom R} wInt R = D * (1 - p)^|Qdom| ≥ D / 2 = r'` via Bernoulli!
      have hdisj_ge : (r' : ℝ) ≤
          ((∑ R ∈ U.powerset.filter (fun R ↦ Disjoint Qdom R), wInt R : ℕ) : ℝ) := by
        have heq_real :
            ((∑ R ∈ U.powerset.filter (fun R ↦ Disjoint Qdom R), wInt R : ℕ) : ℝ) =
            (D : ℝ) * (1 - p) ^ Qdom.card := by
          push_cast
          have h1 : ∑ R ∈ U.powerset.filter (fun R ↦ Disjoint Qdom R), (wInt R : ℝ) =
              (D : ℝ) * ∑ R ∈ U.powerset.filter (fun R ↦ ∅ ⊆ R ∧ Disjoint Qdom R),
                bernoulliWeight p U R := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr (by ext R; simp) fun R hR ↦ ?_
            exact hwInt_eq R (Finset.mem_filter.mp hR).1
          rw [h1, sum_bernoulliWeight_filter_eq p U ∅ Qdom (Finset.empty_subset _)
            (Finset.subset_univ _) (Finset.disjoint_empty_left _)]
          simp
        rw [heq_real]
        have hbern : (1 / 2 : ℝ) ≤ (1 - p) ^ Qdom.card := by
          have h1 : 1 + (Qdom.card : ℝ) * (-p) ≤ (1 + (-p)) ^ Qdom.card :=
            one_add_mul_le_pow (by linarith) Qdom.card
          have h2 : (Qdom.card : ℝ) * p ≤ 1 / 2 := by
            have hQle : (Qdom.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hQdom_card
            dsimp only [p]
            have := mul_le_mul_of_nonneg_right hQle (by positivity : (0 : ℝ) ≤ 1 / (2 * (r : ℝ)))
            have hEq : (r : ℝ) * (1 / (2 * (r : ℝ))) = 1 / 2 := by field_simp
            linarith
          rw [sub_eq_add_neg]; linarith
        have hDr' : (r' : ℝ) = (D : ℝ) * (1 / 2) := by
          have : (D : ℝ) = 2 * (r' : ℝ) := by exact_mod_cast hD_even.symm
          linarith
        rw [hDr']
        exact mul_le_mul_of_nonneg_left hbern (Nat.cast_nonneg D)
      have hdisj_nat : r' ≤ ∑ R ∈ U.powerset.filter (fun R ↦ Disjoint Qdom R), wInt R := by
        exact_mod_cast hdisj_ge
      exact le_trans hdisj_nat hge_disj
    -- Invoke the `ε`-net `N`!
    obtain ⟨idx, hidxN, hidx_hit⟩ := hN_hit u_dual hu_dual_cnt
    have hhit_lift : inOpenCorner Xlist[idx] q_lift := (hdual_iff idx).mp hidx_hit
    refine ⟨projCorner Xlist[idx], List.mem_map.mpr ⟨idx, Finset.mem_toList.mpr hidxN, rfl⟩, ?_⟩
    -- Project `q_lift ax = (q ax, n) < Xlist[idx] ax` back to `(q ax : WithTop β) < projCorner`.
    -- Wait: what if `Xlist[idx] ax = some (q ax, k)` with `k > n`? Impossible because every finite
    -- coordinate of every `c ∈ F` is `P_lift j ax = (P_arr j ax, j.val)` with `j.val < n`!
    have hF_coord_lt : ∀ c ∈ F, ∀ (ax : Fin 3) (v : Lex (β × ℕ)),
        c ax = (v : WithTop (Lex (β × ℕ))) → (ofLex v).2 < n := by
      intro c hc ax v hcv
      obtain ⟨R, _, hcR⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨γ, hγV, hcg⟩ := Finset.mem_biUnion.mp hcR
      -- Every finite coordinate of `γ ∈ V_0(R)` has `.2 < n`.
      have hγ_lt : ∀ (w : Lex (β × ℕ)), γ ax = (w : WithTop _) → (ofLex w).2 < n := by
        intro w hγw
        obtain ⟨j, _, hjp, _⟩ := ((mem_maxEmptyCorners P_lift R γ).mp hγV).2 ax w hγw
        rw [← hjp]; exact j.isLt
      rcases (hgridCov_spec γ).2.2.1 c hcg ax v hcv with h1 | ⟨i, hpi⟩
      · exact hγ_lt v h1
      · rw [← hpi]; exact i.isLt
    intro ax
    have hlt := hhit_lift ax
    cases hcx : Xlist[idx] ax with
    | top =>
      dsimp only [projCorner]; rw [hcx]; exact WithTop.coe_lt_top _
    | coe v =>
      rw [hcx, WithTop.coe_lt_coe, Prod.Lex.lt_iff] at hlt
      have hc_mem_F : Xlist[idx] ∈ F := by
        obtain ⟨c', hc'L, hrep⟩ := List.mem_flatMap.mp (List.getElem_mem idx.isLt)
        exact List.eq_of_mem_replicate hrep ▸ Finset.mem_toList.mp hc'L
      have hv_lt : (ofLex v).2 < n := hF_coord_lt Xlist[idx] hc_mem_F ax v hcx
      dsimp only [projCorner]; rw [hcx, WithTop.map_coe, WithTop.coe_lt_coe]
      rcases hlt with h1 | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 (not_lt_of_ge (le_of_lt hv_lt))

end Papers.arxiv_2603_11898
