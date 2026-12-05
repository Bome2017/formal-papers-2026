module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ömer Eğecioğlu, Collier Gaiser, Mei Yin,
   "Pattern avoidance in permutations and their rotations", arXiv:2607.20750 (v1),
   https://arxiv.org/abs/2607.20750v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20750.Defs
import Papers.arxiv_2607_20750.ClassicalAvoidance
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Common Single-Pattern Rotational Avoidance for Length-3 Patterns

Complete formalization under standard Lean axioms of Section 3 (`k` Rotations Avoiding a Common
Pattern) of Ömer Eğecioğlu, Collier Gaiser, and Mei Yin, *Pattern avoidance in permutations and
their rotations* (`arXiv:2607.20750v1`), on `Equiv.Perm (Fin n)` and `PatternPerm`:

1. **Monotone length-3 patterns (`123` and `321`)**:
   - Structural characterization of `S_{m+1}^{(2)}(123)` as the family of permutations whose entries
     above `p 0` appear in decreasing order and whose entries at or below `p 0` appear in
     decreasing order (`mem_posRotCommonFinset_two_perm123_iff`).
   - Exact leading-entry fiber decomposition for `k ≥ 2` into unique rotations of `Fin.revPerm`
     when `(p 0).val + 2 ≤ k`, the unique decreasing permutation `Fin.revPerm` when
     `p 0 = Fin.last m`, and binomial two-block interleavings counted by
     `Nat.choose (n - k + 1) ((p 0).val - (k - 2))` when `k - 2 ≤ (p 0).val`, yielding
     `|S_n^{(k)}(123)| = |S_n^{(k)}(321)| = 2 ^ (n - k + 1) + k - 2` for `2 ≤ k ≤ n`.
2. **Non-monotone length-3 patterns (`213`, `231`, `312`, and `132`)**:
   - Structural characterization of `S_{m+1}^{(2)}(213)` by fixing `p 0 = l`: entries above `l`
     precede entries below `l`, the entries above `l` form a `213`-avoiding block, and the entries
     below `l` form the ascending suffix `0, 1, ..., l.val - 1`
     (`mem_posRotCommonFinset_two_perm213_iff`).
   - Exact leading-entry fiber decomposition for `k ≥ 2` into `k - 1` unique rotations of `1` when
     `n - 1 - (p 0).val ≤ k - 2` and Catalan-many `213`-avoiding middle blocks after the forced
     ascending prefix `(l, l + 1, ..., l + k - 2)` when `k - 1 ≤ n - 1 - (p 0).val`, yielding
     `|S_n^{(k)}(q)| = k - 2 + ∑ i ∈ Finset.range (n - k + 2), catalan i` for all four
     non-monotone patterns `q` of size `3` and `2 ≤ k ≤ n`.
3. **Corollaries and rotational Wilf-equivalence classification**:
   - Sum of the first `n` Catalan numbers for `|S_n^{(2)}(q)|` when `q` is non-monotone (`2 ≤ n`).
   - Full-orbit specialization `|S_n^{(n)}(q)| = n` and `|Av_n[q]| = 1` for all `1 ≤ n` and every
     pattern `q` of size `3`.
   - Exact classification of the two rotational Wilf-equivalence classes for `S_n^{(k)}(q)`
     (`2 ≤ k`, `q.size = 3`), separating monotone from non-monotone patterns at `n = k + 2`
     (`k + 6` vs `k + 7`) and showing equivalence is determined by complements and reverses.

## Main declarations

- `Papers.arxiv_2607_20750.mem_posRotCommonFinset_two_perm123_iff`,
  `Papers.arxiv_2607_20750.card_posRotCommonFinset_perm123`,
  `Papers.arxiv_2607_20750.card_posRotCommonFinset_perm321`: structural characterization and
  `2 ^ (n - k + 1) + k - 2` enumeration for monotone patterns.
- `Papers.arxiv_2607_20750.mem_posRotCommonFinset_two_perm213_iff`,
  `Papers.arxiv_2607_20750.card_posRotCommonFinset_perm213`,
  `Papers.arxiv_2607_20750.card_posRotCommonFinset_perm231`,
  `Papers.arxiv_2607_20750.card_posRotCommonFinset_perm312`,
  `Papers.arxiv_2607_20750.card_posRotCommonFinset_perm132`: structural characterization and
  Catalan-sum enumeration for non-monotone patterns.
- `Papers.arxiv_2607_20750.card_posRotCommonFinset_two_nonmonotone`,
  `Papers.arxiv_2607_20750.card_posRotCommonFinset_self_of_size_three`,
  `Papers.arxiv_2607_20750.card_circularAvoidsFinset_of_size_three`,
  `Papers.arxiv_2607_20750.posRotCommon_wilfEquiv_iff_of_size_three`,
  `Papers.arxiv_2607_20750.posRotCommon_wilfEquiv_iff_compRev_of_size_three`,
  `Papers.arxiv_2607_20750.benchmark_posRotCommonFinset_fin4`: corollaries, Wilf-equivalence
  classifications, and concrete `Fin 4` benchmarks.

## Source correspondence

Section 3 (`\label{Section:SinglePattern3}`, lines 254–363) of
`Rotations_7-22-2026.tex` (`arXiv:2607.20750v1`):
- Theorem 3.1 (`\label{Theorem:MonotonePatterns}`, lines 257–307):
  `mem_posRotCommonFinset_two_perm123_iff`, `card_posRotCommonFinset_perm123`,
  `card_posRotCommonFinset_perm321`.
- Theorem 3.2 (`\label{Theorem:NonMonotonePatterns}`, lines 309–360):
  `mem_posRotCommonFinset_two_perm213_iff`, `card_posRotCommonFinset_perm213`,
  `card_posRotCommonFinset_perm231`, `card_posRotCommonFinset_perm312`,
  `card_posRotCommonFinset_perm132`.
- Concluding remarks and corollaries (lines 361–363):
  `card_posRotCommonFinset_two_nonmonotone`, `card_posRotCommonFinset_self_of_size_three`,
  `card_circularAvoidsFinset_of_size_three`, `posRotCommon_wilfEquiv_iff_of_size_three`,
  `posRotCommon_wilfEquiv_iff_compRev_of_size_three`, `benchmark_posRotCommonFinset_fin4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_20750

/-! ### 1. Monotone length-3 patterns (`123` and `321`) -/

section MonotonePatterns

private lemma strictAnti_fin_val_le {k : ℕ} {g : Fin k → Fin k} (hg : StrictAnti g) :
    ∀ a : ℕ, (ha : a < k) → (g ⟨a, ha⟩).val ≤ k - 1 - a
  | 0, ha => by have := (g ⟨0, ha⟩).isLt; omega
  | a + 1, ha => by
    have hprev := strictAnti_fin_val_le hg a (by omega)
    have hlt : (g ⟨a + 1, ha⟩).val < (g ⟨a, by omega⟩).val := hg (Fin.lt_def.mpr (by dsimp; omega))
    omega

private lemma strictAnti_fin_eq {k : ℕ} {g : Fin k → Fin k} (hg : StrictAnti g) (i : Fin k) :
    (g i).val = k - 1 - i.val := by
  have h1 := strictAnti_fin_val_le hg i.val i.isLt
  rw [Fin.eta] at h1
  let g' : Fin k → Fin k := fun j ↦ (g j.rev).rev
  have hg' : StrictAnti g' := fun a b hab ↦ Fin.rev_lt_rev.mpr (hg (Fin.rev_lt_rev.mpr hab))
  have h2 := strictAnti_fin_val_le hg' i.rev.val i.rev.isLt
  rw [Fin.eta] at h2
  dsimp only [g'] at h2
  rw [Fin.rev_rev, Fin.val_rev, Fin.val_rev] at h2
  have := i.isLt; have := (g i).isLt; omega

/-- Any permutation whose values split via a downward-closed predicate `P` into two strictly
antitone parts avoids `123`. -/
private lemma avoidsPattern_perm123_of_partition_anti {N : ℕ} (q : Equiv.Perm (Fin N))
    (P : Fin N → Prop)
    (h_true : ∀ a b : Fin N, a < b → P (q a) → P (q b) → q b < q a)
    (h_false : ∀ a b : Fin N, a < b → ¬ P (q a) → ¬ P (q b) → q b < q a)
    (h_low : ∀ x y : Fin N, x < y → P y → P x) :
    q.AvoidsPattern PatternPerm.perm123 := by
  rw [Equiv.Perm.avoidsPattern_perm123_iff]
  intro a b c hab hbc ⟨hqab, hqbc⟩
  by_cases hb : P (q b)
  · exact (h_true a b hab (h_low (q a) (q b) hqab hb) hb).asymm hqab
  · have hc : ¬ P (q c) := fun hcP ↦ hb (h_low (q b) (q c) hqbc hcP)
    exact (h_false b c hbc hb hc).asymm hqbc

/-- Structural characterization of `S_{m+1}^{(2)}(123)`: for `1 ≤ m`, a permutation `p` of
`Fin (m + 1)` has its first two positive rotations avoiding `123` if and only if both the entries
strictly above `p 0` and the entries at or below `p 0` appear in strictly decreasing order. -/
theorem mem_posRotCommonFinset_two_perm123_iff {m : ℕ} (hm : 1 ≤ m)
    (p : Equiv.Perm (Fin (m + 1))) :
    p ∈ posRotCommonFinset (m + 1) 2 PatternPerm.perm123 ↔
      (∀ i j : Fin (m + 1), i < j → p 0 < p i → p 0 < p j → p j < p i) ∧
      (∀ i j : Fin (m + 1), i < j → p i ≤ p 0 → p j ≤ p 0 → p j < p i) := by
  rw [mem_posRotCommonFinset_iff_forall_le]
  constructor
  · intro hp
    have hp1 : p.AvoidsPattern PatternPerm.perm123 := by
      simpa only [posRot_one] using hp 1 le_rfl (by omega)
    have hp2 : (posRot p 2).AvoidsPattern PatternPerm.perm123 := hp 2 (by omega) le_rfl
    refine ⟨fun i j hij hpi hpj ↦ ?_, fun i j hij hpi hpj ↦ ?_⟩
    · have hi0 : 0 < i := Fin.pos_iff_ne_zero.mpr fun h0 ↦ (h0 ▸ hpi).false
      by_contra hge
      have hpij : p i < p j :=
        lt_of_le_of_ne (not_lt.mp hge) fun heq ↦ hij.ne (p.injective heq)
      exact (Equiv.Perm.avoidsPattern_perm123_iff p).mp hp1 0 i j hi0 hij ⟨hpi, hpij⟩
    · by_cases hi0 : i = 0
      · subst hi0
        exact lt_of_le_of_ne hpj fun heq ↦ hij.ne' (p.injective heq)
      · have hipos : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi0
        have hjpos : 0 < j.val := hipos.trans hij
        let a : Fin (m + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
        let b : Fin (m + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
        let c : Fin (m + 1) := Fin.last m
        have hab : a < b := Fin.lt_def.mpr (by have : i.val < j.val := hij; dsimp [a, b]; omega)
        have hbc : b < c := Fin.lt_def.mpr (by have := j.isLt; dsimp [b, c]; omega)
        have hqa : posRot p 2 a = p i := by
          rw [posRot_apply_of_lt p (by have := i.isLt; dsimp [a]; omega)]
          exact congrArg p (Fin.ext (by dsimp [a]; omega))
        have hqb : posRot p 2 b = p j := by
          rw [posRot_apply_of_lt p (by have := j.isLt; dsimp [b]; omega)]
          exact congrArg p (Fin.ext (by dsimp [b]; omega))
        have hqc : posRot p 2 c = p 0 := by
          rw [posRot_apply_of_ge p (by omega) (by dsimp [c]; omega)]
          exact congrArg p (Fin.ext (by dsimp [c]; omega))
        have hpj0 : p j < p 0 :=
          lt_of_le_of_ne hpj fun heq ↦ (Fin.pos_iff_ne_zero.mp hjpos) (p.injective heq)
        by_contra hge
        have hpij : p i < p j :=
          lt_of_le_of_ne (not_lt.mp hge) fun heq ↦ hij.ne (p.injective heq)
        refine (Equiv.Perm.avoidsPattern_perm123_iff (posRot p 2)).mp hp2 a b c hab hbc ?_
        rw [hqa, hqb, hqc]
        exact ⟨hpij, hpj0⟩
  · rintro ⟨hgt, hle⟩ j hj1 hj2
    have hp1 : p.AvoidsPattern PatternPerm.perm123 :=
      avoidsPattern_perm123_of_partition_anti p (fun y ↦ y ≤ p 0) hle
        (fun a b hab ha hb ↦ hgt a b hab (not_le.mp ha) (not_le.mp hb))
        (fun _ _ hxy hy ↦ hxy.le.trans hy)
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · simpa only [posRot_one] using hp1
    · rw [Equiv.Perm.avoidsPattern_perm123_iff]
      intro a b c hab hbc ⟨hqab, hqbc⟩
      have ha_lt : a.val < m + 1 - (2 - 1) := by
        have : a.val < b.val := hab; have : b.val < c.val := hbc; have := c.isLt; omega
      have hb_lt : b.val < m + 1 - (2 - 1) := by
        have : b.val < c.val := hbc; have := c.isLt; omega
      rw [posRot_apply_of_lt p ha_lt] at hqab
      rw [posRot_apply_of_lt p hb_lt] at hqab hqbc
      by_cases hc_lt : c.val < m + 1 - (2 - 1)
      · rw [posRot_apply_of_lt p hc_lt] at hqbc
        exact (Equiv.Perm.avoidsPattern_perm123_iff p).mp hp1
          ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩
          (Fin.lt_def.mpr (by have : a.val < b.val := hab; dsimp; omega))
          (Fin.lt_def.mpr (by have : b.val < c.val := hbc; dsimp; omega))
          ⟨hqab, hqbc⟩
      · have hc_ge : m + 1 - (2 - 1) ≤ c.val := not_lt.mp hc_lt
        rw [posRot_apply_of_ge p (by omega) hc_ge] at hqbc
        have hc0 : (⟨c.val - (m + 1 - (2 - 1)), by have := c.isLt; omega⟩ : Fin (m + 1)) = 0 :=
          Fin.ext (by have := c.isLt; dsimp; omega)
        rw [hc0] at hqbc
        have hlt_anti := hle ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩
          (Fin.lt_def.mpr (by have : a.val < b.val := hab; dsimp; omega))
          (hqab.trans hqbc).le hqbc.le
        exact hlt_anti.asymm hqab

private lemma card_filter_gt_lt {N : ℕ} (T : Finset (Fin N)) {u v : Fin N}
    (hv : v ∈ T) (huv : u < v) :
    (T.filter (v < ·)).card < (T.filter (u < ·)).card :=
  Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
    ⟨fun x hx ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, huv.trans (Finset.mem_filter.mp hx).2⟩,
     fun heq ↦ by
       have hmem : v ∈ T.filter (v < ·) := heq ▸ Finset.mem_filter.mpr ⟨hv, huv⟩
       exact (Finset.mem_filter.mp hmem).2.false⟩

private lemma card_filter_gt_le_pred {N : ℕ} (T : Finset (Fin N)) {u : Fin N} (hu : u ∈ T) :
    (T.filter (u < ·)).card ≤ T.card - 1 := by
  have hsub : T.filter (u < ·) ⊆ T.erase u := fun x hx ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.ne', (Finset.mem_filter.mp hx).1⟩
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hu)

/-- Forced descending prefix for `p ∈ S_{m+1}^{(k)}(123)`: for every `r < k - 1` with
`r ≤ (p 0).val`, `(p ⟨r, _⟩).val = (p 0).val - r`. -/
private lemma prefix_val_of_mem_posRotCommonFinset_perm123 {m k : ℕ} (hk : 2 ≤ k)
    (hkm : k ≤ m + 1) {p : Equiv.Perm (Fin (m + 1))}
    (hp : p ∈ posRotCommonFinset (m + 1) k PatternPerm.perm123) :
    ∀ r : ℕ, (hr_lt : r < k - 1) → r ≤ (p 0).val →
      (p ⟨r, by omega⟩).val = (p 0).val - r
  | 0, _, _ => by simp
  | r + 1, hr_lt, hr_le => by
    have hm : 1 ≤ m := by omega
    have hp2 := (mem_posRotCommonFinset_two_perm123_iff hm p).mp
      (posRotCommonFinset_subset_of_le hk PatternPerm.perm123 hp)
    have hprev : ∀ t : ℕ, (ht : t < r + 1) → (p ⟨t, by omega⟩).val = (p 0).val - t :=
      fun t ht ↦ prefix_val_of_mem_posRotCommonFinset_perm123 hk hkm hp t (by omega) (by omega)
    let y : Fin (m + 1) := ⟨(p 0).val - (r + 1), by have := (p 0).isLt; omega⟩
    let idx := p.symm y
    have hy_val : (p idx).val = (p 0).val - (r + 1) := by simp [idx, y]
    have hidx_ge : r + 1 ≤ idx.val := by
      by_contra hlt
      push Not at hlt
      have heq := hprev idx.val hlt
      rw [Fin.eta, hy_val] at heq
      omega
    by_cases hpr_le : p ⟨r + 1, by omega⟩ ≤ p 0
    · have hne : ∀ t : ℕ, (ht : t < r + 1) → (p ⟨r + 1, by omega⟩).val ≠ (p 0).val - t := by
        intro t ht heq
        have hp_eq : p ⟨r + 1, by omega⟩ = p ⟨t, by omega⟩ :=
          Fin.ext (heq.trans (hprev t ht).symm)
        have : r + 1 = t := congrArg Fin.val (p.injective hp_eq)
        omega
      have hupper : (p ⟨r + 1, by omega⟩).val ≤ (p 0).val - (r + 1) := by
        have hle0 : (p ⟨r + 1, by omega⟩).val ≤ (p 0).val := hpr_le
        by_contra hgt
        push Not at hgt
        have ht_lt : (p 0).val - (p ⟨r + 1, by omega⟩).val < r + 1 := by omega
        refine hne ((p 0).val - (p ⟨r + 1, by omega⟩).val) ht_lt ?_
        omega
      rcases eq_or_lt_of_le hidx_ge with hidx_eq | hidx_gt
      · have hfin : (⟨r + 1, by omega⟩ : Fin (m + 1)) = idx := Fin.ext hidx_eq
        rw [hfin, hy_val]
      · have hanti := hp2.2 ⟨r + 1, by omega⟩ idx (Fin.lt_def.mpr hidx_gt) hpr_le
          (Fin.le_def.mpr (by rw [hy_val]; omega))
        have : (p idx).val < (p ⟨r + 1, by omega⟩).val := hanti
        omega
    · exfalso
      push Not at hpr_le
      have hidx_gt : r + 1 < idx.val := lt_of_le_of_ne hidx_ge fun h_eq ↦ by
        have hfin : (⟨r + 1, by omega⟩ : Fin (m + 1)) = idx := Fin.ext h_eq
        have : (p 0).val < (p idx).val := hfin ▸ hpr_le
        omega
      have hrot_av := (mem_posRotCommonFinset_iff_forall_le.mp hp) (r + 3) (by omega) (by omega)
      let a : Fin (m + 1) := ⟨idx.val - (r + 2), by have := idx.isLt; omega⟩
      let b : Fin (m + 1) := ⟨m - (r + 1), by omega⟩
      let c : Fin (m + 1) := Fin.last m
      have hab : a < b := Fin.lt_def.mpr (by have := idx.isLt; dsimp [a, b]; omega)
      have hbc : b < c := Fin.lt_def.mpr (by dsimp [b, c]; omega)
      have hqa : posRot p (r + 3) a = p idx := by
        rw [posRot_apply_of_lt p (by have := idx.isLt; dsimp [a]; omega)]
        exact congrArg p (Fin.ext (by dsimp [a]; omega))
      have hqb : posRot p (r + 3) b = p 0 := by
        rw [posRot_apply_of_ge p (by omega) (by dsimp [b]; omega)]
        exact congrArg p (Fin.ext (by dsimp [b]; omega))
      have hqc : posRot p (r + 3) c = p ⟨r + 1, by omega⟩ := by
        rw [posRot_apply_of_ge p (by omega) (by dsimp [c]; omega)]
        exact congrArg p (Fin.ext (by dsimp [c]; omega))
      have hya_lt : p idx < p 0 := Fin.lt_def.mpr (by rw [hy_val]; omega)
      refine (Equiv.Perm.avoidsPattern_perm123_iff (posRot p (r + 3))).mp hrot_av a b c hab hbc ?_
      rw [hqa, hqb, hqc]
      exact ⟨hya_lt, hpr_le⟩

/-- In Case 1 (`(p 0).val < k - 2`), the fiber of `S_{m+1}^{(k)}(123)` over `p 0 = l` is the
singleton `{posRot Fin.revPerm (m + 1 - l.val)}`. -/
private lemma card_fiber_perm123_of_lt {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m + 1)
    (l : Fin (m + 1)) (hl : l.val < k - 2) :
    ((posRotCommonFinset (m + 1) k PatternPerm.perm123).filter (fun p ↦ p 0 = l)).card = 1 := by
  let p₀ : Equiv.Perm (Fin (m + 1)) := posRot Fin.revPerm (m + 1 - l.val)
  suffices h_eq :
      (posRotCommonFinset (m + 1) k PatternPerm.perm123).filter (fun p ↦ p 0 = l) = {p₀} by
    rw [h_eq, Finset.card_singleton]
  ext p
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hp0⟩
    have hm : 1 ≤ m := by omega
    have hp2 := (mem_posRotCommonFinset_two_perm123_iff hm p).mp
      (posRotCommonFinset_subset_of_le hk PatternPerm.perm123 hp)
    have hpref : ∀ r : ℕ, (hr : r ≤ l.val) → (p ⟨r, by have := l.isLt; omega⟩).val = l.val - r :=
      fun r hr ↦ by
        have h := prefix_val_of_mem_posRotCommonFinset_perm123 hk hkm hp r (by omega) (hp0 ▸ hr)
        simpa [hp0] using h
    have hgt_l : ∀ i : Fin (m + 1), l.val < i.val → l.val < (p i).val := by
      intro i hi
      by_contra hle
      push Not at hle
      have hp_eq : p i = p ⟨l.val - (p i).val, by have := l.isLt; omega⟩ :=
        Fin.ext (by rw [hpref (l.val - (p i).val) (by omega)]; omega)
      have hi_eq : i.val = l.val - (p i).val := congrArg Fin.val (p.injective hp_eq)
      omega
    let g : Fin (m - l.val) → Fin (m - l.val) := fun u ↦
      ⟨(p ⟨l.val + 1 + u.val, by have := u.isLt; omega⟩).val - (l.val + 1), by
        have hgt := hgt_l ⟨l.val + 1 + u.val, by have := u.isLt; omega⟩ (by dsimp; omega)
        have := (p ⟨l.val + 1 + u.val, by have := u.isLt; omega⟩).isLt
        omega⟩
    have hg : StrictAnti g := fun u₁ u₂ hu ↦ by
      let i₁ : Fin (m + 1) := ⟨l.val + 1 + u₁.val, by have := u₁.isLt; omega⟩
      let i₂ : Fin (m + 1) := ⟨l.val + 1 + u₂.val, by have := u₂.isLt; omega⟩
      have hi1 : l.val < (p i₁).val := hgt_l i₁ (by dsimp [i₁]; omega)
      have hi2 : l.val < (p i₂).val := hgt_l i₂ (by dsimp [i₂]; omega)
      have hanti : (p i₂).val < (p i₁).val :=
        hp2.1 i₁ i₂ (Fin.lt_def.mpr (by have : u₁.val < u₂.val := hu; dsimp [i₁, i₂]; omega))
          (hp0 ▸ Fin.lt_def.mpr hi1) (hp0 ▸ Fin.lt_def.mpr hi2)
      exact Fin.lt_def.mpr (by dsimp [g, i₁, i₂] at *; omega)
    ext i
    by_cases hi : i.val ≤ l.val
    · have hp_i : (p i).val = l.val - i.val := by simpa [Fin.eta] using hpref i.val hi
      have hp₀_i : (p₀ i).val = l.val - i.val := by
        dsimp only [p₀]
        rw [posRot_apply_of_lt Fin.revPerm (by have := l.isLt; omega)]
        simp only [Fin.revPerm_apply, Fin.val_rev]
        have := l.isLt; omega
      exact hp_i.trans hp₀_i.symm
    · push Not at hi
      let u : Fin (m - l.val) := ⟨i.val - (l.val + 1), by have := i.isLt; omega⟩
      have hu_eq : (⟨l.val + 1 + u.val, by have := u.isLt; omega⟩ : Fin (m + 1)) = i :=
        Fin.ext (by dsimp [u]; omega)
      have hgu := strictAnti_fin_eq hg u
      dsimp only [g] at hgu
      rw [hu_eq] at hgu
      have hpi_gt : l.val < (p i).val := hgt_l i hi
      have hp_i : (p i).val = m + l.val + 1 - i.val := by
        dsimp [u] at hgu; have := i.isLt; omega
      have hp₀_i : (p₀ i).val = m + l.val + 1 - i.val := by
        dsimp only [p₀]
        rw [posRot_apply_of_ge Fin.revPerm (by omega) (by have := l.isLt; omega)]
        simp only [Fin.revPerm_apply, Fin.val_rev]
        have := i.isLt; have := l.isLt; omega
      exact hp_i.trans hp₀_i.symm
  · rintro rfl
    refine ⟨mem_posRotCommonFinset_iff_forall_le.mpr fun j hj1 _ ↦ ?_, ?_⟩
    · dsimp only [p₀]
      rw [posRot_add_shift Fin.revPerm (by have := l.isLt; omega) hj1]
      exact posRot_revPerm_avoidsPattern_perm123 (m + 1) _
    · dsimp only [p₀]
      rw [posRot_apply_of_lt Fin.revPerm (by have := l.isLt; simp only [Fin.val_zero]; omega)]
      ext
      simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_zero]
      have := l.isLt; omega

private lemma card_filter_gt_lt_card {N : ℕ} (T : Finset (Fin N)) {u : Fin N} (hu : u ∈ T) :
    (T.filter (u < ·)).card < T.card := by
  have hle := card_filter_gt_le_pred T hu
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨u, hu⟩
  omega

/-- Construct the Case 3 (`k - 2 ≤ l.val`) permutation on `Fin (m + 1)` with descending prefix
`(l.val, ..., l.val - (k - 2))` of length `d = k - 1` and tail interleaving determined by
`S ⊆ Fin (m + 1 - d)` of cardinality `c = l.val + 1 - d`. -/
private noncomputable def buildMonotoneInterleave {m : ℕ} (l : Fin (m + 1)) (d : ℕ)
    (hd1 : 1 ≤ d) (hdl : d ≤ l.val + 1) (S : Finset (Fin (m + 1 - d)))
    (hS : S.card = l.val + 1 - d) : Equiv.Perm (Fin (m + 1)) :=
  let c := l.val + 1 - d
  let toF : Fin (m + 1) → Fin (m + 1) := fun i ↦
    if hi : i.val < d then
      ⟨l.val - i.val, by have := l.isLt; omega⟩
    else
      let u : Fin (m + 1 - d) := ⟨i.val - d, by have := i.isLt; omega⟩
      if hu : u ∈ S then
        ⟨(S.filter (u < ·)).card, by
          have := hS ▸ card_filter_gt_lt_card S hu; have := l.isLt; omega⟩
      else
        ⟨l.val + 1 + (Sᶜ.filter (u < ·)).card, by
          have hlt := card_filter_gt_lt_card Sᶜ (Finset.mem_compl.mpr hu)
          rw [Finset.card_compl, Fintype.card_fin, hS] at hlt
          have := l.isLt; omega⟩
  have htoF_inj : Function.Injective toF := by
    have hstep : ∀ i j : Fin (m + 1), i < j → toF i ≠ toF j := by
      intro i j hij heq
      have hval : (toF i).val = (toF j).val := congrArg Fin.val heq
      have hij_val : i.val < j.val := hij
      dsimp only [toF] at hval
      by_cases hi : i.val < d
      · rw [dite_eq_left hi] at hval
        by_cases hj : j.val < d
        · rw [dite_eq_left hj] at hval; dsimp at hval; omega
        · rw [dite_eq_right hj] at hval
          split_ifs at hval with hjS
          · have hlt := hS ▸ card_filter_gt_lt_card S hjS; dsimp at hval; omega
          · dsimp at hval; omega
      · rw [dite_eq_right hi] at hval
        have hj : ¬ j.val < d := by omega
        rw [dite_eq_right hj] at hval
        by_cases hiS : (⟨i.val - d, by have := i.isLt; omega⟩ : Fin (m + 1 - d)) ∈ S <;>
          by_cases hjS : (⟨j.val - d, by have := j.isLt; omega⟩ : Fin (m + 1 - d)) ∈ S
        · rw [dite_eq_left hiS, dite_eq_left hjS] at hval
          have hlt := card_filter_gt_lt S (u := ⟨i.val - d, by have := i.isLt; omega⟩) hjS
            (Fin.lt_def.mpr (by dsimp; omega))
          dsimp at hval; omega
        · rw [dite_eq_left hiS, dite_eq_right hjS] at hval
          have hlt := hS ▸ card_filter_gt_lt_card S hiS; dsimp at hval; omega
        · rw [dite_eq_right hiS, dite_eq_left hjS] at hval
          have hlt := hS ▸ card_filter_gt_lt_card S hjS; dsimp at hval; omega
        · rw [dite_eq_right hiS, dite_eq_right hjS] at hval
          have hlt := card_filter_gt_lt Sᶜ (u := ⟨i.val - d, by have := i.isLt; omega⟩)
            (Finset.mem_compl.mpr hjS) (Fin.lt_def.mpr (by dsimp; omega))
          dsimp at hval; omega
    intro i j heq
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd heq (hstep i j hij)
    · rfl
    · exact absurd heq.symm (hstep j i hji)
  Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨htoF_inj, rfl⟩)

private lemma val_buildMonotoneInterleave_lt {m : ℕ} (l : Fin (m + 1)) {d : ℕ}
    (hd1 : 1 ≤ d) (hdl : d ≤ l.val + 1) (S : Finset (Fin (m + 1 - d)))
    (hS : S.card = l.val + 1 - d) (i : Fin (m + 1)) (hi : i.val < d) :
    (buildMonotoneInterleave l d hd1 hdl S hS i).val = l.val - i.val := by
  dsimp only [buildMonotoneInterleave]; rw [Equiv.ofBijective_apply, dite_eq_left hi]

private lemma buildMonotoneInterleave_tail_mem_iff {m : ℕ} (l : Fin (m + 1)) {d : ℕ}
    (hd1 : 1 ≤ d) (hdl : d ≤ l.val + 1) (S : Finset (Fin (m + 1 - d)))
    (hS : S.card = l.val + 1 - d) (u : Fin (m + 1 - d)) :
    (buildMonotoneInterleave l d hd1 hdl S hS ⟨d + u.val, by have := u.isLt; omega⟩).val <
        l.val + 1 - d ↔ u ∈ S := by
  dsimp only [buildMonotoneInterleave]
  have hnot : ¬ (⟨d + u.val, by have := u.isLt; omega⟩ : Fin (m + 1)).val < d := by dsimp; omega
  rw [Equiv.ofBijective_apply, dite_eq_right hnot]
  have hu_eq : (⟨(⟨d + u.val, by have := u.isLt; omega⟩ : Fin (m + 1)).val - d,
      by omega⟩ : Fin (m + 1 - d)) = u := Fin.ext (by dsimp; omega)
  split_ifs with huS
  · simp only [hu_eq ▸ huS, iff_true]; exact hS ▸ card_filter_gt_lt_card S huS
  · have huS' : u ∉ S := fun h ↦ huS (hu_eq.symm ▸ h)
    simp only [huS', iff_false, not_lt]; omega

private lemma buildMonotoneInterleave_tail_spec {m : ℕ} (l : Fin (m + 1)) {d : ℕ}
    (hd1 : 1 ≤ d) (hdl : d ≤ l.val + 1) (S : Finset (Fin (m + 1 - d)))
    (hS : S.card = l.val + 1 - d) :
    let p := buildMonotoneInterleave l d hd1 hdl S hS
    (∀ i : Fin (m + 1), d ≤ i.val → (p i).val < l.val + 1 - d ∨ l.val < (p i).val) ∧
    (∀ i j : Fin (m + 1), d ≤ i.val → i < j →
      (p i).val < l.val + 1 - d → (p j).val < l.val + 1 - d → p j < p i) ∧
    (∀ i j : Fin (m + 1), d ≤ i.val → i < j →
      l.val < (p i).val → l.val < (p j).val → p j < p i) := by
  have hval_ge : ∀ i : Fin (m + 1), (hi : d ≤ i.val) →
      let u : Fin (m + 1 - d) := ⟨i.val - d, by have := i.isLt; omega⟩
      (u ∈ S → (buildMonotoneInterleave l d hd1 hdl S hS i).val = (S.filter (u < ·)).card ∧
        (S.filter (u < ·)).card < l.val + 1 - d) ∧
      (u ∉ S → (buildMonotoneInterleave l d hd1 hdl S hS i).val =
        l.val + 1 + (Sᶜ.filter (u < ·)).card) := fun i hi ↦ by
    dsimp only [buildMonotoneInterleave]
    rw [Equiv.ofBijective_apply, dite_eq_right (not_lt.mpr hi)]
    refine ⟨fun hu ↦ ⟨by rw [dite_eq_left hu], hS ▸ card_filter_gt_lt_card S hu⟩,
      fun hu ↦ by rw [dite_eq_right hu]⟩
  refine ⟨fun i hi ↦ ?_, fun i j hi hij hpi hpj ↦ ?_, fun i j hi hij hpi hpj ↦ ?_⟩
  · by_cases hu : (⟨i.val - d, by have := i.isLt; omega⟩ : Fin (m + 1 - d)) ∈ S
    · obtain ⟨heq, hlt⟩ := (hval_ge i hi).1 hu; exact Or.inl (heq ▸ hlt)
    · have heq := (hval_ge i hi).2 hu; exact Or.inr (by omega)
  · have hj : d ≤ j.val := hi.trans (Fin.lt_def.mp hij).le
    have hui : (⟨i.val - d, by have := i.isLt; omega⟩ : Fin (m + 1 - d)) ∈ S := by
      by_contra hnot; have heq := (hval_ge i hi).2 hnot; omega
    have huj : (⟨j.val - d, by have := j.isLt; omega⟩ : Fin (m + 1 - d)) ∈ S := by
      by_contra hnot; have heq := (hval_ge j hj).2 hnot; omega
    rw [Fin.lt_def, ((hval_ge j hj).1 huj).1, ((hval_ge i hi).1 hui).1]
    exact card_filter_gt_lt S (u := ⟨i.val - d, by have := i.isLt; omega⟩) huj
      (Fin.lt_def.mpr (by have : i.val < j.val := hij; dsimp; omega))
  · have hj : d ≤ j.val := hi.trans (Fin.lt_def.mp hij).le
    have hui : (⟨i.val - d, by have := i.isLt; omega⟩ : Fin (m + 1 - d)) ∉ S := fun hm' ↦ by
      obtain ⟨heq, hlt⟩ := (hval_ge i hi).1 hm'; omega
    have huj : (⟨j.val - d, by have := j.isLt; omega⟩ : Fin (m + 1 - d)) ∉ S := fun hm' ↦ by
      obtain ⟨heq, hlt⟩ := (hval_ge j hj).1 hm'; omega
    rw [Fin.lt_def, (hval_ge j hj).2 huj, (hval_ge i hi).2 hui]
    have hlt := card_filter_gt_lt Sᶜ (u := ⟨i.val - d, by have := i.isLt; omega⟩)
      (Finset.mem_compl.mpr huj) (Fin.lt_def.mpr (by have : i.val < j.val := hij; dsimp; omega))
    omega

private lemma buildMonotoneInterleave_mem_posRotCommonFinset {m k : ℕ} (hk : 2 ≤ k)
    (hkm : k ≤ m + 1) (l : Fin (m + 1)) (hl : k - 2 ≤ l.val)
    (S : Finset (Fin (m + 1 - (k - 1)))) (hS : S.card = l.val + 1 - (k - 1)) :
    buildMonotoneInterleave l (k - 1) (by omega) (by omega) S hS ∈
      posRotCommonFinset (m + 1) k PatternPerm.perm123 := by
  let d := k - 1
  have hd1 : 1 ≤ d := by omega
  have hdl : d ≤ l.val + 1 := by omega
  let p := buildMonotoneInterleave l d hd1 hdl S hS
  obtain ⟨htail_dich, htail_sm, htail_lg⟩ := buildMonotoneInterleave_tail_spec l hd1 hdl S hS
  rw [mem_posRotCommonFinset_iff_forall_le]
  intro j hj1 hjk
  let s := j - 1
  have hs_le : s ≤ d := by omega
  let q := posRot p j
  change q.AvoidsPattern PatternPerm.perm123
  refine avoidsPattern_perm123_of_partition_anti q (fun y ↦ y.val + s < l.val + 1) ?_ ?_
    (fun x y hxy hy ↦ by have : x.val < y.val := hxy; omega)
  · intro a b hab haP hbP
    have hab_val : a.val < b.val := hab
    have hnot_wrap : ∀ x : Fin (m + 1), (q x).val + s < l.val + 1 → x.val < m + 1 - s := by
      intro x hxP
      by_contra hx_ge; push Not at hx_ge
      have hqx : q x = p ⟨x.val - (m + 1 - s), by have := x.isLt; omega⟩ :=
        posRot_apply_of_ge p (by omega) (by omega)
      have hpx := val_buildMonotoneInterleave_lt l hd1 hdl S hS
        ⟨x.val - (m + 1 - s), by have := x.isLt; omega⟩ (by dsimp; have := x.isLt; omega)
      dsimp at hpx; rw [hqx, hpx] at hxP; have := x.isLt; omega
    have ha_lt : a.val < m + 1 - s := hnot_wrap a haP
    have hb_lt : b.val < m + 1 - s := hnot_wrap b hbP
    have hqa : q a = p ⟨a.val + s, by omega⟩ := posRot_apply_of_lt p (by omega)
    have hqb : q b = p ⟨b.val + s, by omega⟩ := posRot_apply_of_lt p (by omega)
    rw [hqb, hqa]
    by_cases hb_pref : b.val + s < d
    · have ha_pref : a.val + s < d := by omega
      rw [Fin.lt_def, val_buildMonotoneInterleave_lt l hd1 hdl S hS ⟨b.val + s, by omega⟩ hb_pref,
        val_buildMonotoneInterleave_lt l hd1 hdl S hS ⟨a.val + s, by omega⟩ ha_pref]
      dsimp; omega
    · have hb_ge : d ≤ b.val + s := not_lt.mp hb_pref
      have hvb_sm : (p ⟨b.val + s, by omega⟩).val < l.val + 1 - d :=
        (htail_dich ⟨b.val + s, by omega⟩ hb_ge).resolve_right
          (fun hlg ↦ by rw [hqb] at hbP; dsimp only [p] at hbP; omega)
      by_cases ha_pref : a.val + s < d
      · rw [Fin.lt_def, val_buildMonotoneInterleave_lt l hd1 hdl S hS ⟨a.val + s, by omega⟩ ha_pref]
        dsimp; omega
      · have ha_ge : d ≤ a.val + s := not_lt.mp ha_pref
        have hva_sm : (p ⟨a.val + s, by omega⟩).val < l.val + 1 - d :=
          (htail_dich ⟨a.val + s, by omega⟩ ha_ge).resolve_right
            (fun hlg ↦ by rw [hqa] at haP; dsimp only [p] at haP; omega)
        exact htail_sm ⟨a.val + s, by omega⟩ ⟨b.val + s, by omega⟩ ha_ge
          (Fin.lt_def.mpr (by dsimp; omega)) hva_sm hvb_sm
  · intro a b hab haP hbP
    have hab_val : a.val < b.val := hab
    by_cases hb_lt : b.val < m + 1 - s
    · have ha_lt : a.val < m + 1 - s := hab_val.trans hb_lt
      have hqa : q a = p ⟨a.val + s, by omega⟩ := posRot_apply_of_lt p (by omega)
      have hqb : q b = p ⟨b.val + s, by omega⟩ := posRot_apply_of_lt p (by omega)
      have ha_ge : d ≤ a.val + s := by
        by_contra hlt; push Not at hlt
        have hva := val_buildMonotoneInterleave_lt l hd1 hdl S hS ⟨a.val + s, by omega⟩ hlt
        dsimp at hva; exact haP (by rw [hqa, hva]; omega)
      have hb_ge : d ≤ b.val + s := by omega
      have hva_lg : l.val < (p ⟨a.val + s, by omega⟩).val :=
        (htail_dich ⟨a.val + s, by omega⟩ ha_ge).resolve_left
          (fun hsm ↦ haP (by rw [hqa]; dsimp only [p]; omega))
      have hvb_lg : l.val < (p ⟨b.val + s, by omega⟩).val :=
        (htail_dich ⟨b.val + s, by omega⟩ hb_ge).resolve_left
          (fun hsm ↦ hbP (by rw [hqb]; dsimp only [p]; omega))
      rw [hqb, hqa]
      exact htail_lg ⟨a.val + s, by omega⟩ ⟨b.val + s, by omega⟩ ha_ge
        (Fin.lt_def.mpr (by dsimp; omega)) hva_lg hvb_lg
    · have hb_ge : m + 1 - s ≤ b.val := not_lt.mp hb_lt
      have hqb : q b = p ⟨b.val - (m + 1 - s), by have := b.isLt; omega⟩ :=
        posRot_apply_of_ge p (by omega) (by omega)
      have hvb := val_buildMonotoneInterleave_lt l hd1 hdl S hS
        ⟨b.val - (m + 1 - s), by have := b.isLt; omega⟩ (by dsimp; have := b.isLt; omega)
      dsimp at hvb
      by_cases ha_lt : a.val < m + 1 - s
      · have hqa : q a = p ⟨a.val + s, by omega⟩ := posRot_apply_of_lt p (by omega)
        have ha_ge : d ≤ a.val + s := by
          by_contra hlt; push Not at hlt
          have hva := val_buildMonotoneInterleave_lt l hd1 hdl S hS ⟨a.val + s, by omega⟩ hlt
          dsimp at hva; exact haP (by rw [hqa, hva]; omega)
        have hva_lg : l.val < (p ⟨a.val + s, by omega⟩).val :=
          (htail_dich ⟨a.val + s, by omega⟩ ha_ge).resolve_left
            (fun hsm ↦ haP (by rw [hqa]; dsimp only [p]; omega))
        rw [Fin.lt_def, hqb, hvb, hqa]; omega
      · have ha_ge : m + 1 - s ≤ a.val := not_lt.mp ha_lt
        have hqa : q a = p ⟨a.val - (m + 1 - s), by have := a.isLt; omega⟩ :=
          posRot_apply_of_ge p (by omega) (by omega)
        have hva := val_buildMonotoneInterleave_lt l hd1 hdl S hS
          ⟨a.val - (m + 1 - s), by have := a.isLt; omega⟩ (by dsimp; have := a.isLt; omega)
        dsimp at hva; rw [Fin.lt_def, hqb, hvb, hqa, hva]
        have := b.isLt; omega

/-- In Case 2 and Case 3 (`k - 2 ≤ l.val`), the fiber of `S_{m+1}^{(k)}(123)` over `p 0 = l` has
cardinality `Nat.choose (m + 2 - k) (l.val + 2 - k)` (in particular `1` when `l = Fin.last m`). -/
private lemma card_fiber_perm123_of_ge {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m + 1)
    (l : Fin (m + 1)) (hl : k - 2 ≤ l.val) :
    ((posRotCommonFinset (m + 1) k PatternPerm.perm123).filter (fun p ↦ p 0 = l)).card =
      Nat.choose (m + 2 - k) (l.val + 2 - k) := by
  let d := k - 1
  let N := m + 1 - d
  let c := l.val + 1 - d
  have hd1 : 1 ≤ d := by omega
  have hdl : d ≤ l.val + 1 := by omega
  have hcN : c ≤ N := by have := l.isLt; omega
  have hpow : ((Finset.univ : Finset (Fin N)).powersetCard c).card =
      Nat.choose (m + 2 - k) (l.val + 2 - k) := by
    rw [Finset.card_powersetCard, Finset.card_fin]
    congr 1 <;> omega
  rw [← hpow]
  let φ : Equiv.Perm (Fin (m + 1)) → Finset (Fin N) := fun p ↦
    Finset.univ.filter (fun u : Fin N ↦ (p ⟨d + u.val, by have := u.isLt; omega⟩).val < c)
  have hm : 1 ≤ m := by omega
  refine Finset.card_bij (fun p _ ↦ φ p) ?_ ?_ ?_
  · intro p hp_mem
    obtain ⟨hp, hp0⟩ := Finset.mem_filter.mp hp_mem
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hpref : ∀ t : ℕ, (ht : t < d) → (p ⟨t, by omega⟩).val = l.val - t := fun t ht ↦ by
      have h := prefix_val_of_mem_posRotCommonFinset_perm123 hk hkm hp t ht (by omega)
      simpa [hp0] using h
    have hbij : (φ p).card = (Finset.range c).card :=
      Finset.card_bij (fun (u : Fin N) _ ↦ (p ⟨d + u.val, by have := u.isLt; omega⟩).val)
        (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
        (fun u₁ _ u₂ _ h ↦ by
          have hinj := congrArg Fin.val (p.injective (Fin.ext h))
          exact Fin.ext (by dsimp at hinj; omega))
        (fun val hval ↦ by
          have hval_c : val < c := Finset.mem_range.mp hval
          let y : Fin (m + 1) := ⟨val, by have := l.isLt; omega⟩
          let idx := p.symm y
          have hidx_ge : d ≤ idx.val := by
            by_contra hlt; push Not at hlt
            have hpy := hpref idx.val hlt
            rw [Fin.eta, p.apply_symm_apply] at hpy
            dsimp [y] at hpy; omega
          let u : Fin N := ⟨idx.val - d, by have := idx.isLt; omega⟩
          have hu_eq : (⟨d + u.val, by have := u.isLt; omega⟩ : Fin (m + 1)) = idx :=
            Fin.ext (by dsimp [u]; omega)
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [hu_eq, p.apply_symm_apply]; exact hval_c⟩,
            by rw [hu_eq, p.apply_symm_apply]⟩)
    simpa using hbij
  · intro p₁ hp₁_mem p₂ hp₂_mem hφ
    obtain ⟨hp₁, hp₁0⟩ := Finset.mem_filter.mp hp₁_mem
    obtain ⟨hp₂, hp₂0⟩ := Finset.mem_filter.mp hp₂_mem
    by_contra hne
    let W : Finset (Fin (m + 1)) := Finset.univ.filter (fun x ↦ p₁ x ≠ p₂ x)
    have hW : W.Nonempty := by
      by_contra hW_emp
      rw [Finset.not_nonempty_iff_eq_empty] at hW_emp
      refine hne (Equiv.ext fun x ↦ not_not.mp fun hx ↦ ?_)
      have : x ∈ (∅ : Finset (Fin (m + 1))) :=
        hW_emp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      exact Finset.notMem_empty x this
    let i := W.min' hW
    have hi_ne : p₁ i ≠ p₂ i := (Finset.mem_filter.mp (Finset.min'_mem W hW)).2
    have hlt_eq : ∀ t : Fin (m + 1), t < i → p₁ t = p₂ t := fun t ht ↦
      not_not.mp fun hne_t ↦
        (Finset.min'_le W t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne_t⟩)).not_gt ht
    have hi_ge : d ≤ i.val := by
      by_contra hi_lt; push Not at hi_lt
      have h1 := prefix_val_of_mem_posRotCommonFinset_perm123 hk hkm hp₁ i.val hi_lt (by omega)
      have h2 := prefix_val_of_mem_posRotCommonFinset_perm123 hk hkm hp₂ i.val hi_lt (by omega)
      simp only [Fin.eta, hp₁0] at h1
      simp only [Fin.eta, hp₂0] at h2
      exact hi_ne (Fin.ext (h1.trans h2.symm))
    have hstep : ∀ q₁ q₂ : Equiv.Perm (Fin (m + 1)),
        q₁ ∈ posRotCommonFinset (m + 1) k PatternPerm.perm123 → q₁ 0 = l →
        q₂ ∈ posRotCommonFinset (m + 1) k PatternPerm.perm123 → q₂ 0 = l →
        φ q₁ = φ q₂ → (∀ t : Fin (m + 1), t < i → q₁ t = q₂ t) → ¬ q₁ i < q₂ i := by
      intro q₁ q₂ hq₁ hq₁0 hq₂ hq₂0 hφq hpre hlt_q
      have hq₁_two := (mem_posRotCommonFinset_two_perm123_iff hm q₁).mp
        (posRotCommonFinset_subset_of_le hk PatternPerm.perm123 hq₁)
      let j := q₁.symm (q₂ i)
      have hij : i < j := by
        rcases lt_trichotomy j i with hji | hjeq | hij'
        · have heq := hpre j hji
          have hj_eq : q₂ j = q₂ i := heq.symm.trans (q₁.apply_symm_apply (q₂ i))
          exact absurd (q₂.injective hj_eq) hji.ne
        · have hqi : q₁ j = q₂ i := q₁.apply_symm_apply (q₂ i)
          rw [hjeq] at hqi; exact absurd hqi hlt_q.ne
        · exact hij'
      let u : Fin N := ⟨i.val - d, by have := i.isLt; omega⟩
      have hu_eq : (⟨d + u.val, by have := u.isLt; omega⟩ : Fin (m + 1)) = i :=
        Fin.ext (by dsimp [u]; omega)
      by_cases hu : u ∈ φ q₂
      · have hq₂_c : (q₂ i).val < c := by
          have hm' := (Finset.mem_filter.mp hu).2; rwa [hu_eq] at hm'
        have h1_le : q₁ i ≤ q₁ 0 := Fin.le_def.mpr (by
          have : (q₁ i).val < (q₂ i).val := hlt_q; rw [hq₁0]; omega)
        have h2_le : q₁ j ≤ q₁ 0 := Fin.le_def.mpr (by
          rw [q₁.apply_symm_apply, hq₁0]; omega)
        have hanti := hq₁_two.2 i j hij h1_le h2_le
        rw [q₁.apply_symm_apply] at hanti
        exact hanti.asymm hlt_q
      · have hu1 : u ∉ φ q₁ := hφq ▸ hu
        have hq₁_ge_c : c ≤ (q₁ i).val := by
          by_contra hlt_c; push Not at hlt_c
          exact hu1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by rwa [hu_eq]⟩)
        have hq₁_gt_l : l.val < (q₁ i).val := by
          by_contra hle_l; push Not at hle_l
          have ht_lt : l.val - (q₁ i).val < d := by omega
          have hpref := prefix_val_of_mem_posRotCommonFinset_perm123 hk hkm hq₁
            (l.val - (q₁ i).val) ht_lt (by omega)
          rw [hq₁0] at hpref
          have hq_eq : q₁ i = q₁ ⟨l.val - (q₁ i).val, by omega⟩ := Fin.ext (by omega)
          have hidx := congrArg Fin.val (q₁.injective hq_eq)
          dsimp at hidx; omega
        have h1_gt : q₁ 0 < q₁ i := by rw [hq₁0]; exact Fin.lt_def.mpr hq₁_gt_l
        have h2_gt : q₁ 0 < q₁ j := by rw [q₁.apply_symm_apply]; exact h1_gt.trans hlt_q
        have hanti := hq₁_two.1 i j hij h1_gt h2_gt
        rw [q₁.apply_symm_apply] at hanti
        exact hanti.asymm hlt_q
    rcases lt_or_gt_of_ne hi_ne with hlt12 | hlt21
    · exact hstep p₁ p₂ hp₁ hp₁0 hp₂ hp₂0 hφ hlt_eq hlt12
    · exact hstep p₂ p₁ hp₂ hp₂0 hp₁ hp₁0 hφ.symm (fun t ht ↦ (hlt_eq t ht).symm) hlt21
  · intro S hS_mem
    have hS_card : S.card = c := (Finset.mem_powersetCard.mp hS_mem).2
    let p := buildMonotoneInterleave l d hd1 hdl S hS_card
    refine ⟨p, Finset.mem_filter.mpr ⟨buildMonotoneInterleave_mem_posRotCommonFinset hk hkm l hl
      S hS_card, ?_⟩, ?_⟩
    · ext
      simpa using val_buildMonotoneInterleave_lt l hd1 hdl S hS_card 0
        (by simp only [Fin.val_zero]; omega)
    · ext u
      simpa only [φ, Finset.mem_filter, Finset.mem_univ, true_and] using
        buildMonotoneInterleave_tail_mem_iff l hd1 hdl S hS_card u

/-- For `2 ≤ k ≤ n`, the number of permutations in `Equiv.Perm (Fin n)` whose first `k` positive
rotations all avoid `123` is `2 ^ (n - k + 1) + k - 2`. -/
theorem card_posRotCommonFinset_perm123 {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (posRotCommonFinset n k PatternPerm.perm123).card = 2 ^ (n - k + 1) + k - 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p ↦ p 0) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ l : Fin (m + 1),
      ((posRotCommonFinset (m + 1) k PatternPerm.perm123).filter (fun p ↦ p 0 = l)).card =
        if l.val < k - 2 then 1 else Nat.choose (m + 2 - k) (l.val + 2 - k) := fun l ↦ by
    split_ifs with hl
    · exact card_fiber_perm123_of_lt hk hkn l hl
    · exact card_fiber_perm123_of_ge hk hkn l (not_lt.mp hl)
  simp_rw [hfib]
  rw [Fin.sum_univ_eq_sum_range
    (fun x ↦ if x < k - 2 then 1 else Nat.choose (m + 2 - k) (x + 2 - k))]
  have hsplit : m + 1 = (k - 2) + (m + 2 - k + 1) := by omega
  conv_lhs => rw [hsplit, Finset.sum_range_add]
  have h1 : (∑ x ∈ Finset.range (k - 2),
      if x < k - 2 then 1 else Nat.choose (m + 2 - k) (x + 2 - k)) = k - 2 := by
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_left (Finset.mem_range.mp hx)]
    simp
  have h2 : (∑ x ∈ Finset.range (m + 2 - k + 1),
      if k - 2 + x < k - 2 then 1 else Nat.choose (m + 2 - k) (k - 2 + x + 2 - k)) =
      2 ^ (m + 2 - k) := by
    have hcongr : ∀ x ∈ Finset.range (m + 2 - k + 1),
        (if k - 2 + x < k - 2 then 1 else Nat.choose (m + 2 - k) (k - 2 + x + 2 - k)) =
          Nat.choose (m + 2 - k) x := fun x _ ↦ by
      rw [ite_eq_right (by omega), show k - 2 + x + 2 - k = x by omega]
    rw [Finset.sum_congr rfl hcongr, Nat.sum_range_choose]
  rw [h1, h2, show m + 1 - k + 1 = m + 2 - k by omega]
  omega

/-- For `2 ≤ k ≤ n`, the number of permutations in `Equiv.Perm (Fin n)` whose first `k` positive
rotations all avoid `321` is `2 ^ (n - k + 1) + k - 2`. -/
theorem card_posRotCommonFinset_perm321 {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (posRotCommonFinset n k PatternPerm.perm321).card = 2 ^ (n - k + 1) + k - 2 := by
  rw [← PatternPerm.reverse_perm123, card_posRotCommonFinset_reverse]
  exact card_posRotCommonFinset_perm123 hk hkn

end MonotonePatterns

/-! ### 2. Non-monotone length-3 patterns (`213`, `231`, `312`, and `132`) -/

section NonMonotonePatterns

private lemma strictMono_fin_val_ge {k : ℕ} {g : Fin k → Fin k} (hg : StrictMono g) :
    ∀ a : ℕ, (ha : a < k) → a ≤ (g ⟨a, ha⟩).val
  | 0, _ => Nat.zero_le _
  | a + 1, ha => by
    have hprev := strictMono_fin_val_ge hg a (by omega)
    have hlt : (g ⟨a, by omega⟩).val < (g ⟨a + 1, ha⟩).val := hg (Fin.lt_def.mpr (by dsimp; omega))
    omega

private lemma strictMono_fin_eq {k : ℕ} {g : Fin k → Fin k} (hg : StrictMono g) (i : Fin k) :
    (g i).val = i.val := by
  have h1 := strictMono_fin_val_ge hg i.val i.isLt
  rw [Fin.eta] at h1
  let g' : Fin k → Fin k := fun j ↦ (g j.rev).rev
  have hg' : StrictMono g' := fun a b hab ↦ Fin.rev_lt_rev.mpr (hg (Fin.rev_lt_rev.mpr hab))
  have h2 := strictMono_fin_val_ge hg' i.rev.val i.rev.isLt
  rw [Fin.eta] at h2
  dsimp only [g'] at h2
  rw [Fin.rev_rev, Fin.val_rev, Fin.val_rev] at h2
  have := i.isLt; have := (g i).isLt; omega

/-- Any permutation on `Fin (m + 1)` consisting of an ascending prefix `[L, L + r')` of length
`r'`, a `213`-avoiding middle block on `[L + r', m + 1)` of length `M`, and an ascending suffix
`[0, L)` of length `L` avoids `213`. -/
private lemma avoidsPattern_perm213_of_three_blocks {m r' M L : ℕ} (hsum : r' + M + L = m + 1)
    {q : Equiv.Perm (Fin (m + 1))} {α : Equiv.Perm (Fin M)}
    (hα : α.AvoidsPattern PatternPerm.perm213)
    (h1 : ∀ x : Fin (m + 1), x.val < r' → (q x).val = L + x.val)
    (h2 : ∀ x : Fin (m + 1), (hx1 : r' ≤ x.val) → (hx2 : x.val < r' + M) →
      (q x).val = L + r' + (α ⟨x.val - r', by omega⟩).val)
    (h3 : ∀ x : Fin (m + 1), r' + M ≤ x.val → (q x).val = x.val - (r' + M)) :
    q.AvoidsPattern PatternPerm.perm213 := by
  rw [Equiv.Perm.avoidsPattern_perm213_iff]
  intro a b c hab hbc ⟨hqba, hqac⟩
  have hab_val : a.val < b.val := hab
  have hbc_val : b.val < c.val := hbc
  have hqba_val : (q b).val < (q a).val := hqba
  have hqac_val : (q a).val < (q c).val := hqac
  by_cases hc3 : r' + M ≤ c.val
  · have hvc := h3 c hc3
    have hqc_lt : (q c).val < L := by have := c.isLt; omega
    have ha3 : r' + M ≤ a.val := by
      by_contra hlt; push Not at hlt
      by_cases ha1 : a.val < r'
      · have hva := h1 a ha1; omega
      · have hva := h2 a (not_lt.mp ha1) hlt; omega
    have hb3 : r' + M ≤ b.val := ha3.trans hab_val.le
    have hva := h3 a ha3
    have hvb := h3 b hb3
    omega
  · have hc12 : c.val < r' + M := not_le.mp hc3
    have hb12 : b.val < r' + M := hbc_val.trans hc12
    have ha12 : a.val < r' + M := hab_val.trans hb12
    by_cases ha1 : a.val < r'
    · have hva := h1 a ha1
      by_cases hb1 : b.val < r'
      · have hvb := h1 b hb1; omega
      · have hvb := h2 b (not_lt.mp hb1) hb12; omega
    · have ha2 : r' ≤ a.val := not_lt.mp ha1
      have hb2 : r' ≤ b.val := ha2.trans hab_val.le
      have hc2 : r' ≤ c.val := hb2.trans hbc_val.le
      have hva := h2 a ha2 ha12
      have hvb := h2 b hb2 hb12
      have hvc := h2 c hc2 hc12
      exact (Equiv.Perm.avoidsPattern_perm213_iff α).mp hα
        ⟨a.val - r', by omega⟩ ⟨b.val - r', by omega⟩ ⟨c.val - r', by omega⟩
        (Fin.lt_def.mpr (by dsimp; omega))
        (Fin.lt_def.mpr (by dsimp; omega))
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

/-- Construct `(l, l + 1, ..., l + r - 1, α_shifted, 0, 1, ..., l - 1)` on `Fin (m + 1)`. -/
private noncomputable def build213Perm {m : ℕ} (l : Fin (m + 1)) (r : ℕ) (hr1 : 1 ≤ r)
    (hr : l.val + r ≤ m + 1) (α : Equiv.Perm (Fin (m + 1 - (l.val + r)))) :
    Equiv.Perm (Fin (m + 1)) :=
  let M := m + 1 - (l.val + r)
  let toF : Fin (m + 1) → Fin (m + 1) := fun i ↦
    if hi1 : i.val < r then
      ⟨l.val + i.val, by omega⟩
    else if hi2 : i.val < r + M then
      ⟨l.val + r + (α ⟨i.val - r, by omega⟩).val, by
        have := (α ⟨i.val - r, by omega⟩).isLt; omega⟩
    else
      ⟨i.val - (r + M), by have := i.isLt; omega⟩
  have htoF_inj : Function.Injective toF := fun i j heq ↦ by
    have hval : (toF i).val = (toF j).val := congrArg Fin.val heq
    dsimp only [toF] at hval
    by_cases hi1 : i.val < r <;> by_cases hj1 : j.val < r
    · rw [dite_eq_left hi1, dite_eq_left hj1] at hval
      exact Fin.ext (by dsimp at hval; omega)
    · rw [dite_eq_left hi1, dite_eq_right hj1] at hval
      by_cases hj2 : j.val < r + M
      · rw [dite_eq_left hj2] at hval; dsimp at hval; omega
      · rw [dite_eq_right hj2] at hval; have := j.isLt; dsimp [M] at hval; omega
    · rw [dite_eq_right hi1, dite_eq_left hj1] at hval
      by_cases hi2 : i.val < r + M
      · rw [dite_eq_left hi2] at hval; dsimp at hval; omega
      · rw [dite_eq_right hi2] at hval; have := i.isLt; dsimp [M] at hval; omega
    · rw [dite_eq_right hi1, dite_eq_right hj1] at hval
      by_cases hi2 : i.val < r + M <;> by_cases hj2 : j.val < r + M
      · rw [dite_eq_left hi2, dite_eq_left hj2] at hval
        dsimp at hval
        have hαeq : α ⟨i.val - r, by omega⟩ = α ⟨j.val - r, by omega⟩ := Fin.ext (by omega)
        have hinj := congrArg Fin.val (α.injective hαeq)
        exact Fin.ext (by dsimp at hinj; omega)
      · rw [dite_eq_left hi2, dite_eq_right hj2] at hval
        have := j.isLt; dsimp [M] at hval; omega
      · rw [dite_eq_right hi2, dite_eq_left hj2] at hval
        have := i.isLt; dsimp [M] at hval; omega
      · rw [dite_eq_right hi2, dite_eq_right hj2] at hval
        exact Fin.ext (by dsimp [M] at hval hi2 hj2; omega)
  Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨htoF_inj, rfl⟩)

private lemma val_build213Perm_prefix {m : ℕ} (l : Fin (m + 1)) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : l.val + r ≤ m + 1) (α : Equiv.Perm (Fin (m + 1 - (l.val + r)))) (i : Fin (m + 1))
    (hi : i.val < r) :
    (build213Perm l r hr1 hr α i).val = l.val + i.val := by
  dsimp only [build213Perm]
  rw [Equiv.ofBijective_apply, dite_eq_left hi]

private lemma val_build213Perm_mid {m : ℕ} (l : Fin (m + 1)) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : l.val + r ≤ m + 1) (α : Equiv.Perm (Fin (m + 1 - (l.val + r)))) (i : Fin (m + 1))
    (hi1 : r ≤ i.val) (hi2 : i.val < m + 1 - l.val) :
    (build213Perm l r hr1 hr α i).val = l.val + r + (α ⟨i.val - r, by omega⟩).val := by
  dsimp only [build213Perm]
  have hi2' : i.val < r + (m + 1 - (l.val + r)) := by omega
  rw [Equiv.ofBijective_apply, dite_eq_right (not_lt.mpr hi1), dite_eq_left hi2']

private lemma val_build213Perm_suffix {m : ℕ} (l : Fin (m + 1)) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : l.val + r ≤ m + 1) (α : Equiv.Perm (Fin (m + 1 - (l.val + r)))) (i : Fin (m + 1))
    (hi : m + 1 - l.val ≤ i.val) :
    (build213Perm l r hr1 hr α i).val = i.val - (m + 1 - l.val) := by
  dsimp only [build213Perm]
  have hi1 : ¬ i.val < r := by omega
  have hi2 : ¬ i.val < r + (m + 1 - (l.val + r)) := by omega
  rw [Equiv.ofBijective_apply, dite_eq_right hi1, dite_eq_right hi2]
  dsimp; omega

private lemma build213Perm_mem_posRotCommonFinset {m : ℕ} (l : Fin (m + 1)) {r : ℕ}
    (hr1 : 1 ≤ r) (hrm : r ≤ m) (hr : l.val + r ≤ m + 1)
    {α : Equiv.Perm (Fin (m + 1 - (l.val + r)))}
    (hα : α.AvoidsPattern PatternPerm.perm213) :
    build213Perm l r hr1 hr α ∈ posRotCommonFinset (m + 1) (r + 1) PatternPerm.perm213 := by
  let p := build213Perm l r hr1 hr α
  let M := m + 1 - (l.val + r)
  rw [mem_posRotCommonFinset_iff_forall_le]
  intro j hj1 hjr
  let s := j - 1
  have hs_le : s ≤ r := by omega
  refine avoidsPattern_perm213_of_three_blocks (r' := r - s) (M := M) (L := l.val + s)
    (by omega) hα ?_ ?_ ?_
  · intro x hx
    rw [posRot_apply_of_lt p (by omega)]
    rw [val_build213Perm_prefix l hr1 hr α _ (by dsimp; omega)]
    dsimp; omega
  · intro x hx1 hx2
    rw [posRot_apply_of_lt p (by omega)]
    rw [val_build213Perm_mid l hr1 hr α _ (by dsimp; omega) (by dsimp; omega)]
    have hidx : (⟨x.val + (j - 1) - r, by omega⟩ : Fin M) = ⟨x.val - (r - s), by omega⟩ :=
      Fin.ext (by dsimp [s]; omega)
    rw [hidx]; omega
  · intro x hx
    by_cases hx_lt : x.val < m + 1 - s
    · rw [posRot_apply_of_lt p (by omega)]
      rw [val_build213Perm_suffix l hr1 hr α _ (by dsimp; omega)]
      dsimp; omega
    · have hx_ge : m + 1 - s ≤ x.val := not_lt.mp hx_lt
      rw [posRot_apply_of_ge p (by omega) (by omega)]
      rw [val_build213Perm_prefix l hr1 hr α _ (by have := x.isLt; dsimp; omega)]
      dsimp; omega

/-- Extract the unique `213`-avoiding middle block `α` from a permutation `p` matching the three
blocks of `build213Perm l r`. -/
private lemma exists_build213Perm_of_blocks {m : ℕ} (l : Fin (m + 1)) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : l.val + r ≤ m + 1) {p : Equiv.Perm (Fin (m + 1))}
    (hp1 : p.AvoidsPattern PatternPerm.perm213)
    (hpref : ∀ t : ℕ, (ht : t < r) → (p ⟨t, by omega⟩).val = l.val + t)
    (hmid : ∀ u : Fin (m + 1 - (l.val + r)),
      l.val + r ≤ (p ⟨r + u.val, by have := u.isLt; omega⟩).val)
    (hsuf : ∀ i : Fin (m + 1), m + 1 - l.val ≤ i.val → (p i).val = i.val - (m + 1 - l.val)) :
    ∃ α ∈ Equiv.Perm.avoidsFinset (m + 1 - (l.val + r)) PatternPerm.perm213,
      build213Perm l r hr1 hr α = p := by
  let M := m + 1 - (l.val + r)
  let toA : Fin M → Fin M := fun u ↦
    ⟨(p ⟨r + u.val, by have := u.isLt; omega⟩).val - (l.val + r), by
      have := hmid u; have := (p ⟨r + u.val, by have := u.isLt; omega⟩).isLt
      dsimp [M]; omega⟩
  have htoA_inj : Function.Injective toA := fun u₁ u₂ h ↦ by
    have h1 := hmid u₁; have h2 := hmid u₂
    have hval : (toA u₁).val = (toA u₂).val := congrArg Fin.val h
    dsimp only [toA] at hval
    have hp_eq : p ⟨r + u₁.val, by have := u₁.isLt; omega⟩ =
        p ⟨r + u₂.val, by have := u₂.isLt; omega⟩ := Fin.ext (by omega)
    have hinj := congrArg Fin.val (p.injective hp_eq)
    exact Fin.ext (by dsimp at hinj; omega)
  let α : Equiv.Perm (Fin M) :=
    Equiv.ofBijective toA ((Fintype.bijective_iff_injective_and_card toA).mpr ⟨htoA_inj, rfl⟩)
  have hα_val : ∀ u : Fin M, (α u).val =
      (p ⟨r + u.val, by have := u.isLt; omega⟩).val - (l.val + r) := fun u ↦ by
    dsimp only [α]; rw [Equiv.ofBijective_apply]
  have hα_av : α.AvoidsPattern PatternPerm.perm213 := by
    rw [Equiv.Perm.avoidsPattern_perm213_iff]
    intro a b c hab hbc ⟨hba, hac⟩
    have h1 := hmid a; have h2 := hmid b; have h3 := hmid c
    rw [Fin.lt_def, hα_val, hα_val] at hba hac
    exact (Equiv.Perm.avoidsPattern_perm213_iff p).mp hp1
      ⟨r + a.val, by have := a.isLt; omega⟩ ⟨r + b.val, by have := b.isLt; omega⟩
      ⟨r + c.val, by have := c.isLt; omega⟩
      (Fin.lt_def.mpr (by have : a.val < b.val := hab; dsimp; omega))
      (Fin.lt_def.mpr (by have : b.val < c.val := hbc; dsimp; omega))
      ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  refine ⟨α, Equiv.Perm.mem_avoidsFinset.mpr hα_av, ?_⟩
  ext i
  by_cases hi1 : i.val < r
  · rw [val_build213Perm_prefix l hr1 hr α i hi1]
    symm
    simpa [Fin.eta] using hpref i.val hi1
  · by_cases hi2 : i.val < m + 1 - l.val
    · rw [val_build213Perm_mid l hr1 hr α i (not_lt.mp hi1) hi2, hα_val]
      have hge := hmid ⟨i.val - r, by omega⟩
      have hidx : (⟨r + (i.val - r), by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
      rw [hidx] at hge ⊢; omega
    · rw [val_build213Perm_suffix l hr1 hr α i (not_lt.mp hi2), hsuf i (not_lt.mp hi2)]

/-- Structural characterization of `S_{m+1}^{(2)}(213)`: for `1 ≤ m`, `p` has its first two
positive rotations avoiding `213` if and only if `p` avoids `213`, all entries on
`1 ≤ i.val < m + 1 - (p 0).val` lie strictly above `p 0`, and the suffix
`m + 1 - (p 0).val ≤ i.val` equals the ascending sequence `0, 1, ..., (p 0).val - 1`. -/
theorem mem_posRotCommonFinset_two_perm213_iff {m : ℕ} (hm : 1 ≤ m)
    (p : Equiv.Perm (Fin (m + 1))) :
    p ∈ posRotCommonFinset (m + 1) 2 PatternPerm.perm213 ↔
      p.AvoidsPattern PatternPerm.perm213 ∧
      (∀ i : Fin (m + 1), 1 ≤ i.val → i.val < m + 1 - (p 0).val → p 0 < p i) ∧
      (∀ i : Fin (m + 1), m + 1 - (p 0).val ≤ i.val →
        (p i).val = i.val - (m + 1 - (p 0).val)) := by
  let l := p 0
  constructor
  · intro hp
    have hp1 : p.AvoidsPattern PatternPerm.perm213 := by
      simpa only [posRot_one] using (mem_posRotCommonFinset_iff_forall_le.mp hp) 1 le_rfl (by omega)
    have hp2 : (posRot p 2).AvoidsPattern PatternPerm.perm213 :=
      (mem_posRotCommonFinset_iff_forall_le.mp hp) 2 (by omega) le_rfl
    have hno_lt_gt : ∀ i j : Fin (m + 1), 0 < i → i < j → ¬ (p i < l ∧ l < p j) :=
      fun i j hi0 hij h ↦ (Equiv.Perm.avoidsPattern_perm213_iff p).mp hp1 0 i j hi0 hij h
    have hmid_gt : ∀ i : Fin (m + 1), 1 ≤ i.val → i.val < m + 1 - l.val → l < p i := by
      intro i hi1 hi2
      by_contra hle
      have hpi_lt : p i < l := lt_of_le_of_ne (not_lt.mp hle) fun heq ↦
        (by omega : i.val ≠ 0) (congrArg Fin.val (p.injective heq))
      have hall_lt : ∀ t : Fin (m + 1), i.val ≤ t.val → (p t).val < l.val := by
        intro t ht
        rcases eq_or_lt_of_le (Fin.le_def.mpr ht) with rfl | hit
        · exact hpi_lt
        · have ht_ne : p t ≠ l := fun heq ↦
            (by omega : t.val ≠ 0) (congrArg Fin.val (p.injective heq))
          by_contra hge
          have hgt : l < p t := lt_of_le_of_ne (not_lt.mp hge) ht_ne.symm
          exact hno_lt_gt i t (Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)) hit ⟨hpi_lt, hgt⟩
      let f : Fin (m + 1 - i.val) → Fin l.val := fun u ↦
        ⟨(p ⟨i.val + u.val, by have := u.isLt; omega⟩).val,
          hall_lt ⟨i.val + u.val, by have := u.isLt; omega⟩ (by dsimp; omega)⟩
      have hf_inj : Function.Injective f := fun u₁ u₂ h ↦ by
        have hval : (f u₁).val = (f u₂).val := congrArg Fin.val h
        dsimp only [f] at hval
        have hinj := congrArg Fin.val (p.injective (Fin.ext hval))
        exact Fin.ext (by dsimp at hinj; omega)
      have hcard : m + 1 - i.val ≤ l.val := by simpa using Fintype.card_le_of_injective f hf_inj
      omega
    have hsuf_lt : ∀ i : Fin (m + 1), m + 1 - l.val ≤ i.val → (p i).val < l.val := by
      intro i hi
      by_contra hge; push Not at hge
      have hi_gt : l.val < (p i).val := lt_of_le_of_ne hge fun heq ↦ by
        have h0 : i = 0 := p.injective (Fin.ext heq.symm)
        have : i.val = 0 := congrArg Fin.val h0
        have := l.isLt; omega
      let idxMap : Fin (m + 1 - l.val) → Fin (m + 1) := fun t ↦
        if ht : t.val = 0 then i else ⟨t.val, by have := t.isLt; omega⟩
      have hidx_gt : ∀ t : Fin (m + 1 - l.val), l.val < (p (idxMap t)).val := fun t ↦ by
        dsimp only [idxMap]
        split_ifs with ht
        · exact hi_gt
        · exact Fin.lt_def.mp (hmid_gt ⟨t.val, by have := t.isLt; omega⟩
            (by dsimp; omega) (by dsimp; exact t.isLt))
      let g_gt : Fin (m + 1 - l.val) → Fin (m - l.val) := fun t ↦
        ⟨(p (idxMap t)).val - (l.val + 1), by
          have := hidx_gt t; have := (p (idxMap t)).isLt; omega⟩
      have hg_inj : Function.Injective g_gt := fun t₁ t₂ h ↦ by
        have h1 := hidx_gt t₁; have h2 := hidx_gt t₂
        have hv : (g_gt t₁).val = (g_gt t₂).val := congrArg Fin.val h
        dsimp only [g_gt] at hv
        have hinj : idxMap t₁ = idxMap t₂ := p.injective (Fin.ext (by omega))
        dsimp only [idxMap] at hinj
        split_ifs at hinj with ht1 ht2
        · exact Fin.ext (ht1.trans ht2.symm)
        · exfalso
          have hval := congrArg Fin.val hinj
          dsimp at hval; have := t₂.isLt; omega
        · exfalso
          have hval := congrArg Fin.val hinj
          dsimp at hval; have := t₁.isLt; omega
        · have hval := congrArg Fin.val hinj
          dsimp at hval; exact Fin.ext hval
      have hcard : m + 1 - l.val ≤ m - l.val :=
        by simpa using Fintype.card_le_of_injective g_gt hg_inj
      have := l.isLt; omega
    let g : Fin l.val → Fin l.val := fun u ↦
      ⟨(p ⟨m + 1 - l.val + u.val, by have := u.isLt; have := l.isLt; omega⟩).val,
        hsuf_lt ⟨m + 1 - l.val + u.val, by have := u.isLt; have := l.isLt; omega⟩
          (by dsimp; omega)⟩
    have hg : StrictMono g := fun u₁ u₂ hu ↦ by
      let i₁ : Fin (m + 1) := ⟨m + 1 - l.val + u₁.val, by have := u₁.isLt; have := l.isLt; omega⟩
      let i₂ : Fin (m + 1) := ⟨m + 1 - l.val + u₂.val, by have := u₂.isLt; have := l.isLt; omega⟩
      have hi12 : i₁ < i₂ := Fin.lt_def.mpr (by have : u₁.val < u₂.val := hu; dsimp [i₁, i₂]; omega)
      have hi1_pos : 1 ≤ i₁.val := by have := l.isLt; dsimp [i₁]; omega
      let a : Fin (m + 1) := ⟨i₁.val - 1, by have := i₁.isLt; omega⟩
      let b : Fin (m + 1) := ⟨i₂.val - 1, by have := i₂.isLt; omega⟩
      let c : Fin (m + 1) := Fin.last m
      have hab : a < b := Fin.lt_def.mpr (by have : i₁.val < i₂.val := hi12; dsimp [a, b]; omega)
      have hbc : b < c := Fin.lt_def.mpr (by have := i₂.isLt; dsimp [b, c]; omega)
      have hqa : posRot p 2 a = p i₁ := by
        rw [posRot_apply_of_lt p (by have := i₁.isLt; dsimp [a]; omega)]
        exact congrArg p (Fin.ext (by dsimp [a]; omega))
      have hqb : posRot p 2 b = p i₂ := by
        rw [posRot_apply_of_lt p (by have := i₂.isLt; dsimp [b]; omega)]
        exact congrArg p (Fin.ext (by dsimp [b]; omega))
      have hqc : posRot p 2 c = l := by
        rw [posRot_apply_of_ge p (by omega) (by dsimp [c]; omega)]
        exact congrArg p (Fin.ext (by dsimp [c]; omega))
      have hpi1_lt : p i₁ < l := Fin.lt_def.mpr (hsuf_lt i₁ (by dsimp [i₁]; omega))
      by_contra hge
      have hp21 : p i₂ < p i₁ := lt_of_le_of_ne (not_lt.mp hge) fun heq ↦
        hi12.ne (p.injective (Fin.ext (congrArg Fin.val heq)).symm)
      refine (Equiv.Perm.avoidsPattern_perm213_iff (posRot p 2)).mp hp2 a b c hab hbc ?_
      rw [hqa, hqb, hqc]
      exact ⟨hp21, hpi1_lt⟩
    refine ⟨hp1, hmid_gt, fun i hi ↦ ?_⟩
    let u : Fin l.val := ⟨i.val - (m + 1 - l.val), by have := i.isLt; omega⟩
    have hu_eq : (⟨m + 1 - l.val + u.val, by have := u.isLt; have := l.isLt; omega⟩ :
        Fin (m + 1)) = i := Fin.ext (by dsimp [u]; omega)
    have hgu := strictMono_fin_eq hg u
    dsimp only [g] at hgu
    rwa [hu_eq] at hgu
  · rintro ⟨hp1, hmid_gt, hsuf_eq⟩
    obtain ⟨α, hα, hp_eq⟩ := exists_build213Perm_of_blocks l (r := 1) le_rfl
      (by have := l.isLt; omega) hp1
      (fun t ht ↦ by
        have h0 : (⟨t, by omega⟩ : Fin (m + 1)) = 0 :=
          Fin.ext (by rw [Fin.val_zero]; dsimp; omega)
        rw [h0]; omega)
      (fun u ↦ by
        have hgt := Fin.lt_def.mp (hmid_gt ⟨1 + u.val, by have := u.isLt; omega⟩
          (by dsimp; omega) (by have := u.isLt; dsimp; omega))
        omega)
      hsuf_eq
    rw [← hp_eq]
    exact build213Perm_mem_posRotCommonFinset l le_rfl hm _ (Equiv.Perm.mem_avoidsFinset.mp hα)

/-- Forced ascending prefix for `p ∈ S_{m+1}^{(k)}(213)`: for every `t < k - 1` with
`t ≤ m - (p 0).val`, `(p ⟨t, _⟩).val = (p 0).val + t`. -/
private lemma prefix_val_of_mem_posRotCommonFinset_perm213 {m k : ℕ} (hk : 2 ≤ k)
    (hkm : k ≤ m + 1) {p : Equiv.Perm (Fin (m + 1))}
    (hp : p ∈ posRotCommonFinset (m + 1) k PatternPerm.perm213) :
    ∀ t : ℕ, (ht_lt : t < k - 1) → t ≤ m - (p 0).val →
      (p ⟨t, by omega⟩).val = (p 0).val + t
  | 0, _, _ => by simp
  | t + 1, ht_lt, ht_le => by
    have hm : 1 ≤ m := by omega
    obtain ⟨_, hmid_gt, hsuf_eq⟩ := (mem_posRotCommonFinset_two_perm213_iff hm p).mp
      (posRotCommonFinset_subset_of_le hk PatternPerm.perm213 hp)
    have hprev : ∀ s : ℕ, (hs : s < t + 1) → (p ⟨s, by omega⟩).val = (p 0).val + s :=
      fun s hs ↦ prefix_val_of_mem_posRotCommonFinset_perm213 hk hkm hp s (by omega) (by omega)
    have hpt_ge : (p 0).val + (t + 1) ≤ (p ⟨t + 1, by omega⟩).val := by
      have hgt0 : (p 0).val < (p ⟨t + 1, by omega⟩).val :=
        Fin.lt_def.mp (hmid_gt ⟨t + 1, by omega⟩ (by dsimp; omega)
          (by have := (p 0).isLt; dsimp; omega))
      by_contra hlt; push Not at hlt
      have hs_lt : (p ⟨t + 1, by omega⟩).val - (p 0).val < t + 1 := by omega
      have hp_eq : p ⟨t + 1, by omega⟩ = p ⟨(p ⟨t + 1, by omega⟩).val - (p 0).val, by omega⟩ :=
        Fin.ext (by rw [hprev ((p ⟨t + 1, by omega⟩).val - (p 0).val) hs_lt]; omega)
      have hidx := congrArg Fin.val (p.injective hp_eq)
      dsimp at hidx; omega
    rcases eq_or_lt_of_le hpt_ge with heq | hpt_gt
    · exact heq.symm
    · exfalso
      let y : Fin (m + 1) := ⟨(p 0).val + (t + 1), by have := (p 0).isLt; omega⟩
      let idx := p.symm y
      have hy_val : (p idx).val = (p 0).val + (t + 1) := by simp [idx, y]
      have hidx_lt : idx.val < m + 1 - (p 0).val := by
        by_contra hge; push Not at hge
        have hsuf := hsuf_eq idx hge
        rw [hy_val] at hsuf
        have := idx.isLt; omega
      have hidx_gt : t + 1 < idx.val := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with h_eq | h_lt
        · have hfin : (⟨t + 1, by omega⟩ : Fin (m + 1)) = idx := Fin.ext h_eq.symm
          rw [hfin, hy_val] at hpt_gt
          exact lt_irrefl _ hpt_gt
        · have hp_s := hprev idx.val h_lt
          rw [Fin.eta, hy_val] at hp_s; omega
      have hrot_av := (mem_posRotCommonFinset_iff_forall_le.mp hp) (t + 3) (by omega) (by omega)
      let a : Fin (m + 1) := ⟨idx.val - (t + 2), by have := idx.isLt; omega⟩
      let b : Fin (m + 1) := ⟨m - (t + 1), by omega⟩
      let c : Fin (m + 1) := Fin.last m
      have hab : a < b := Fin.lt_def.mpr (by have := (p 0).isLt; dsimp [a, b]; omega)
      have hbc : b < c := Fin.lt_def.mpr (by dsimp [b, c]; omega)
      have hqa : posRot p (t + 3) a = p idx := by
        rw [posRot_apply_of_lt p (by have := idx.isLt; dsimp [a]; omega)]
        exact congrArg p (Fin.ext (by dsimp [a]; omega))
      have hqb : posRot p (t + 3) b = p 0 := by
        rw [posRot_apply_of_ge p (by omega) (by dsimp [b]; omega)]
        exact congrArg p (Fin.ext (by dsimp [b]; omega))
      have hqc : posRot p (t + 3) c = p ⟨t + 1, by omega⟩ := by
        rw [posRot_apply_of_ge p (by omega) (by dsimp [c]; omega)]
        exact congrArg p (Fin.ext (by dsimp [c]; omega))
      refine (Equiv.Perm.avoidsPattern_perm213_iff (posRot p (t + 3))).mp hrot_av a b c hab hbc ?_
      rw [hqa, hqb, hqc]
      exact ⟨Fin.lt_def.mpr (by rw [hy_val]; omega), Fin.lt_def.mpr (by rw [hy_val]; exact hpt_gt)⟩

/-- In Case 1 (`m + 1 - l.val < k`), the fiber of `S_{m+1}^{(k)}(213)` over `p 0 = l` is the
singleton `{posRot 1 (l.val + 1)}`. -/
private lemma card_fiber_perm213_of_gt {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m + 1)
    (l : Fin (m + 1)) (hl : m + 1 - l.val < k) :
    ((posRotCommonFinset (m + 1) k PatternPerm.perm213).filter (fun p ↦ p 0 = l)).card = 1 := by
  let p₀ : Equiv.Perm (Fin (m + 1)) := posRot 1 (l.val + 1)
  suffices h_eq :
      (posRotCommonFinset (m + 1) k PatternPerm.perm213).filter (fun p ↦ p 0 = l) = {p₀} by
    rw [h_eq, Finset.card_singleton]
  ext p
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hp0⟩
    have hm : 1 ≤ m := by omega
    obtain ⟨_, _, hsuf_eq⟩ := (mem_posRotCommonFinset_two_perm213_iff hm p).mp
      (posRotCommonFinset_subset_of_le hk PatternPerm.perm213 hp)
    ext i
    by_cases hi : i.val < m + 1 - l.val
    · have hp_i := prefix_val_of_mem_posRotCommonFinset_perm213 hk hkm hp i.val (by omega)
        (by rw [hp0]; omega)
      simp only [Fin.eta, hp0] at hp_i
      have hp₀_i : (p₀ i).val = l.val + i.val := by
        dsimp only [p₀]
        rw [posRot_apply_of_lt 1 (by dsimp; omega)]
        simp [Nat.add_comm]
      exact hp_i.trans hp₀_i.symm
    · have hi_ge : m + 1 - l.val ≤ i.val := not_lt.mp hi
      have hp_i : (p i).val = i.val - (m + 1 - l.val) := by
        simpa only [hp0] using hsuf_eq i (hp0 ▸ hi_ge)
      have hp₀_i : (p₀ i).val = i.val - (m + 1 - l.val) := by
        dsimp only [p₀]
        rw [posRot_apply_of_ge 1 (by have := l.isLt; omega) (by dsimp; omega)]
        simp
      exact hp_i.trans hp₀_i.symm
  · rintro rfl
    refine ⟨mem_posRotCommonFinset_iff_forall_le.mpr fun j hj1 _ ↦ ?_, ?_⟩
    · dsimp only [p₀]
      rw [posRot_add_shift 1 (by omega) hj1]
      exact posRot_one_avoidsPattern_perm213 (m + 1) _
    · dsimp only [p₀]
      rw [posRot_apply_of_lt 1 (by have := l.isLt; simp only [Fin.val_zero]; omega)]
      ext; simp

/-- When `l.val + (k - 1) ≤ m + 1` (covering all `l` for `k = 2` and Case 2 for `k ≥ 3`), the
fiber of `S_{m+1}^{(k)}(213)` over `p 0 = l` has cardinality `catalan (m + 2 - k - l.val)`. -/
private lemma card_fiber_perm213_of_le {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m + 1)
    (l : Fin (m + 1)) (hl : l.val + (k - 1) ≤ m + 1) :
    ((posRotCommonFinset (m + 1) k PatternPerm.perm213).filter (fun p ↦ p 0 = l)).card =
      catalan (m + 2 - k - l.val) := by
  let r := k - 1
  let M := m + 1 - (l.val + r)
  have hr1 : 1 ≤ r := by omega
  have hrm : r ≤ m := by omega
  have hM_eq : M = m + 2 - k - l.val := by omega
  rw [← hM_eq, ← Equiv.Perm.card_avoidsFinset_perm213]
  symm
  refine Finset.card_bij (fun (α : Equiv.Perm (Fin M)) _ ↦ build213Perm l r hr1 hl α) ?_ ?_ ?_
  · intro α hα
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · simpa only [show r + 1 = k by omega] using
        build213Perm_mem_posRotCommonFinset l hr1 hrm hl (Equiv.Perm.mem_avoidsFinset.mp hα)
    · ext
      simpa using val_build213Perm_prefix l hr1 hl α 0 (by simp only [Fin.val_zero]; omega)
  · intro α₁ _ α₂ _ heq
    ext u
    have hi : (⟨r + u.val, by have := u.isLt; omega⟩ : Fin (m + 1)).val < m + 1 - l.val := by
      have := u.isLt; dsimp [M] at *; omega
    have hval := congrArg (fun p : Equiv.Perm (Fin (m + 1)) ↦
      (p ⟨r + u.val, by have := u.isLt; omega⟩).val) heq
    rw [val_build213Perm_mid l hr1 hl α₁ _ (by dsimp; omega) hi,
      val_build213Perm_mid l hr1 hl α₂ _ (by dsimp; omega) hi] at hval
    have hidx : (⟨r + u.val - r, by omega⟩ : Fin M) = u := Fin.ext (by dsimp; omega)
    rw [hidx] at hval; omega
  · intro p hp_mem
    obtain ⟨hp, hp0⟩ := Finset.mem_filter.mp hp_mem
    have hm : 1 ≤ m := by omega
    obtain ⟨hp1, hmid_gt, hsuf_eq⟩ := (mem_posRotCommonFinset_two_perm213_iff hm p).mp
      (posRotCommonFinset_subset_of_le hk PatternPerm.perm213 hp)
    have hpref : ∀ t : ℕ, (ht : t < r) → (p ⟨t, by omega⟩).val = l.val + t := fun t ht ↦ by
      have h := prefix_val_of_mem_posRotCommonFinset_perm213 hk hkm hp t ht (by rw [hp0]; omega)
      simpa [hp0] using h
    have hmid_ge : ∀ u : Fin M,
        l.val + r ≤ (p ⟨r + u.val, by have := u.isLt; omega⟩).val := by
      intro u
      have hgt0 : l.val < (p ⟨r + u.val, by have := u.isLt; omega⟩).val := by
        have hlt := hmid_gt ⟨r + u.val, by have := u.isLt; omega⟩ (by dsimp; omega)
          (by have := u.isLt; rw [hp0]; dsimp [M] at *; omega)
        rw [hp0] at hlt
        exact Fin.lt_def.mp hlt
      by_contra hlt; push Not at hlt
      have ht_lt : (p ⟨r + u.val, by have := u.isLt; omega⟩).val - l.val < r := by omega
      have hp_eq : p ⟨r + u.val, by have := u.isLt; omega⟩ =
          p ⟨(p ⟨r + u.val, by have := u.isLt; omega⟩).val - l.val, by omega⟩ :=
        Fin.ext (by rw [hpref ((p ⟨r + u.val, by have := u.isLt; omega⟩).val - l.val) ht_lt]; omega)
      have hinj := congrArg Fin.val (p.injective hp_eq)
      dsimp at hinj; omega
    obtain ⟨α, hα, heq⟩ := exists_build213Perm_of_blocks l hr1 hl hp1 hpref hmid_ge
      (fun i hi ↦ by simpa only [hp0] using hsuf_eq i (hp0 ▸ hi))
    exact ⟨α, hα, heq⟩

/-- For `2 ≤ k ≤ n`, the number of permutations in `Equiv.Perm (Fin n)` whose first `k` positive
rotations all avoid `213` is `k - 2 + ∑ i ∈ Finset.range (n - k + 2), catalan i`. -/
theorem card_posRotCommonFinset_perm213 {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (posRotCommonFinset n k PatternPerm.perm213).card =
      k - 2 + ∑ i ∈ Finset.range (n - k + 2), catalan i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p ↦ p 0) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hfib : ∀ l : Fin (m + 1),
        ((posRotCommonFinset (m + 1) 2 PatternPerm.perm213).filter (fun p ↦ p 0 = l)).card =
          catalan (m - l.val) := fun l ↦ by
      simpa using card_fiber_perm213_of_le le_rfl hkn l (by have := l.isLt; omega)
    simp_rw [hfib]
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ catalan (m - x))]
    have href := Finset.sum_range_reflect catalan (m + 1)
    simp only [Nat.add_sub_cancel] at href
    rw [href, show m + 1 - 2 + 2 = m + 1 by omega]
    simp
  · have hfib : ∀ l : Fin (m + 1),
        ((posRotCommonFinset (m + 1) k PatternPerm.perm213).filter (fun p ↦ p 0 = l)).card =
          if l.val < m + 2 - k then catalan (m + 2 - k - l.val) else 1 := fun l ↦ by
      split_ifs with hl
      · exact card_fiber_perm213_of_le hk hkn l (by omega)
      · exact card_fiber_perm213_of_gt hk hkn l (by omega)
    simp_rw [hfib]
    rw [Fin.sum_univ_eq_sum_range
      (fun x ↦ if x < m + 2 - k then catalan (m + 2 - k - x) else 1)]
    have hsplit : m + 1 = (m + 2 - k) + (k - 1) := by omega
    conv_lhs => rw [hsplit, Finset.sum_range_add]
    have h1 : (∑ x ∈ Finset.range (m + 2 - k),
        if x < m + 2 - k then catalan (m + 2 - k - x) else 1) =
        ∑ j ∈ Finset.range (m + 2 - k), catalan (j + 1) := by
      rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_left (Finset.mem_range.mp hx)]
      rw [← Finset.sum_range_reflect (fun j ↦ catalan (j + 1)) (m + 2 - k)]
      refine Finset.sum_congr rfl fun x hx ↦ congrArg catalan ?_
      have := Finset.mem_range.mp hx; omega
    have h2 : (∑ x ∈ Finset.range (k - 1),
        if m + 2 - k + x < m + 2 - k then catalan (m + 2 - k - (m + 2 - k + x)) else 1) =
        k - 1 := by
      rw [Finset.sum_congr rfl fun x _ ↦ ite_eq_right (by omega)]
      simp
    rw [h1, h2, show m + 1 - k + 2 = m + 2 - k + 1 by omega, Finset.sum_range_succ',
      catalan_zero]
    omega

/-- For `2 ≤ k ≤ n`, the number of permutations in `Equiv.Perm (Fin n)` whose first `k` positive
rotations all avoid `231` is `k - 2 + ∑ i ∈ Finset.range (n - k + 2), catalan i`. -/
theorem card_posRotCommonFinset_perm231 {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (posRotCommonFinset n k PatternPerm.perm231).card =
      k - 2 + ∑ i ∈ Finset.range (n - k + 2), catalan i := by
  rw [← PatternPerm.complement_perm213, card_posRotCommonFinset_complement]
  exact card_posRotCommonFinset_perm213 hk hkn

/-- For `2 ≤ k ≤ n`, the number of permutations in `Equiv.Perm (Fin n)` whose first `k` positive
rotations all avoid `312` is `k - 2 + ∑ i ∈ Finset.range (n - k + 2), catalan i`. -/
theorem card_posRotCommonFinset_perm312 {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (posRotCommonFinset n k PatternPerm.perm312).card =
      k - 2 + ∑ i ∈ Finset.range (n - k + 2), catalan i := by
  rw [← PatternPerm.reverse_perm213, card_posRotCommonFinset_reverse]
  exact card_posRotCommonFinset_perm213 hk hkn

/-- For `2 ≤ k ≤ n`, the number of permutations in `Equiv.Perm (Fin n)` whose first `k` positive
rotations all avoid `132` is `k - 2 + ∑ i ∈ Finset.range (n - k + 2), catalan i`. -/
theorem card_posRotCommonFinset_perm132 {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (posRotCommonFinset n k PatternPerm.perm132).card =
      k - 2 + ∑ i ∈ Finset.range (n - k + 2), catalan i := by
  rw [← PatternPerm.complement_perm312, card_posRotCommonFinset_complement]
  exact card_posRotCommonFinset_perm312 hk hkn

end NonMonotonePatterns

/-! ### 3. Corollaries, rotational Wilf-equivalence classes, and benchmarks -/

section CorollariesAndWilf

private lemma card_posRotCommonFinset_of_size_three_split {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {q : PatternPerm} (hq : q.size = 3) :
    (posRotCommonFinset n k q).card =
      if q = PatternPerm.perm123 ∨ q = PatternPerm.perm321 then
        2 ^ (n - k + 1) + k - 2
      else
        k - 2 + ∑ i ∈ Finset.range (n - k + 2), catalan i := by
  rcases PatternPerm.eq_of_size_eq_three hq with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [card_posRotCommonFinset_perm123 hk hkn]
  · rw [ite_eq_right (by decide)]; exact card_posRotCommonFinset_perm132 hk hkn
  · rw [ite_eq_right (by decide)]; exact card_posRotCommonFinset_perm213 hk hkn
  · rw [ite_eq_right (by decide)]; exact card_posRotCommonFinset_perm231 hk hkn
  · rw [ite_eq_right (by decide)]; exact card_posRotCommonFinset_perm312 hk hkn
  · simp [card_posRotCommonFinset_perm321 hk hkn]

/-- For `2 ≤ n` and any non-monotone length-3 pattern `q ∈ {213, 231, 312, 132}`, `|S_n^{(2)}(q)|`
equals the sum of the first `n` Catalan numbers `∑ i ∈ Finset.range n, catalan i`. -/
theorem card_posRotCommonFinset_two_nonmonotone {n : ℕ} (hn : 2 ≤ n) {q : PatternPerm}
    (hq : q ∈ ({PatternPerm.perm213, PatternPerm.perm231, PatternPerm.perm312,
      PatternPerm.perm132} : Finset PatternPerm)) :
    (posRotCommonFinset n 2 q).card = ∑ i ∈ Finset.range n, catalan i := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  have hn' : n - 2 + 2 = n := by omega
  rcases hq with rfl | rfl | rfl | rfl <;>
    rw [card_posRotCommonFinset_of_size_three_split le_rfl hn rfl, ite_eq_right (by decide),
      Nat.sub_self, zero_add, hn']

/-- For `1 ≤ n` and every pattern `q` of size `3`, `|S_n^{(n)}(q)| = n`. -/
theorem card_posRotCommonFinset_self_of_size_three {n : ℕ} (hn : 1 ≤ n) {q : PatternPerm}
    (hq : q.size = 3) :
    (posRotCommonFinset n n q).card = n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [posRotCommonFinset_one, card_avoidsFinset_of_size_three 1 hq, catalan_one]
  · rw [card_posRotCommonFinset_of_size_three_split hn2 le_rfl hq, Nat.sub_self, zero_add,
      Finset.sum_range_succ, Finset.sum_range_one, catalan_zero, catalan_one]
    split_ifs <;> omega

/-- For `1 ≤ n` and every pattern `q` of size `3`, there is a unique circular permutation in
`Av_n[q]` (`|Av_n[q]| = 1`). -/
theorem card_circularAvoidsFinset_of_size_three {n : ℕ} (hn : 1 ≤ n) {q : PatternPerm}
    (hq : q.size = 3) :
    (circularAvoidsFinset n q).card = 1 := by
  have h := card_posRotCommonFinset_self hn q
  rw [card_posRotCommonFinset_self_of_size_three hn hq] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by omega)

/-- For `2 ≤ k` and patterns `q₁, q₂` of size `3`, `S_n^{(k)}(q₁)` and `S_n^{(k)}(q₂)` are
Wilf-equivalent across all `n ≥ k` if and only if both patterns are monotone (`123` or `321`) or
both patterns are non-monotone (separated at `n = k + 2`, where `k + 6 ≠ k + 7`). -/
theorem posRotCommon_wilfEquiv_iff_of_size_three {k : ℕ} (hk : 2 ≤ k) {q₁ q₂ : PatternPerm}
    (hq₁ : q₁.size = 3) (hq₂ : q₂.size = 3) :
    (∀ n, k ≤ n → (posRotCommonFinset n k q₁).card = (posRotCommonFinset n k q₂).card) ↔
      ((q₁ = PatternPerm.perm123 ∨ q₁ = PatternPerm.perm321) ↔
        (q₂ = PatternPerm.perm123 ∨ q₂ = PatternPerm.perm321)) := by
  constructor
  · intro h
    have hsep := h (k + 2) (by omega)
    rw [card_posRotCommonFinset_of_size_three_split hk (by omega) hq₁,
      card_posRotCommonFinset_of_size_three_split hk (by omega) hq₂] at hsep
    have hsub1 : k + 2 - k + 1 = 3 := by omega
    have hsub2 : k + 2 - k + 2 = 4 := by omega
    have hcat4 : ∑ i ∈ Finset.range 4, catalan i = 9 := by
      have hc := Equiv.Perm.card_avoidsFinset_perm213_small
      have hc2 : catalan 2 = 2 := (Equiv.Perm.card_avoidsFinset_perm213 2).symm.trans hc.2.2.1
      have hc3 : catalan 3 = 5 := (Equiv.Perm.card_avoidsFinset_perm213 3).symm.trans hc.2.2.2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, catalan_zero, catalan_one, hc2, hc3]
    rw [hsub1, hsub2, hcat4] at hsep
    by_cases h1 : q₁ = PatternPerm.perm123 ∨ q₁ = PatternPerm.perm321 <;>
      by_cases h2 : q₂ = PatternPerm.perm123 ∨ q₂ = PatternPerm.perm321
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · rw [ite_eq_left h1, ite_eq_right h2] at hsep; omega
    · rw [ite_eq_right h1, ite_eq_left h2] at hsep; omega
    · exact ⟨fun h' ↦ absurd h' h1, fun h' ↦ absurd h' h2⟩
  · intro heqv n hkn
    rw [card_posRotCommonFinset_of_size_three_split hk hkn hq₁,
      card_posRotCommonFinset_of_size_three_split hk hkn hq₂]
    by_cases h1 : q₁ = PatternPerm.perm123 ∨ q₁ = PatternPerm.perm321
    · rw [ite_eq_left h1, ite_eq_left (heqv.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 (heqv.mpr h2))]

/-- For `2 ≤ k` and patterns `q₁, q₂` of size `3`, `S_n^{(k)}(q₁)` and `S_n^{(k)}(q₂)` are
Wilf-equivalent across all `n ≥ k` if and only if `q₂` lies in the dihedral complement/reverse
orbit `{q₁, q₁.complement, q₁.reverse, q₁.revComplement}` of `q₁`. -/
theorem posRotCommon_wilfEquiv_iff_compRev_of_size_three {k : ℕ} (hk : 2 ≤ k)
    {q₁ q₂ : PatternPerm} (hq₁ : q₁.size = 3) (hq₂ : q₂.size = 3) :
    (∀ n, k ≤ n → (posRotCommonFinset n k q₁).card = (posRotCommonFinset n k q₂).card) ↔
      (q₂ = q₁ ∨ q₂ = q₁.complement ∨ q₂ = q₁.reverse ∨ q₂ = q₁.revComplement) := by
  rw [posRotCommon_wilfEquiv_iff_of_size_three hk hq₁ hq₂]
  rcases PatternPerm.eq_of_size_eq_three hq₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases PatternPerm.eq_of_size_eq_three hq₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- Concrete `Fin 4` benchmark verification of `|S_4^{(k)}(123)|` (`8, 5, 4` for `k = 2, 3, 4`) and
`|S_4^{(k)}(213)|` (`9, 5, 4` for `k = 2, 3, 4`), witnessing the `k + 6 = 8` vs `k + 7 = 9`
separation of monotone and non-monotone classes at `(n, k) = (4, 2)`. -/
theorem benchmark_posRotCommonFinset_fin4 :
    (posRotCommonFinset 4 2 PatternPerm.perm123).card = 8 ∧
    (posRotCommonFinset 4 3 PatternPerm.perm123).card = 5 ∧
    (posRotCommonFinset 4 4 PatternPerm.perm123).card = 4 ∧
    (posRotCommonFinset 4 2 PatternPerm.perm213).card = 9 ∧
    (posRotCommonFinset 4 3 PatternPerm.perm213).card = 5 ∧
    (posRotCommonFinset 4 4 PatternPerm.perm213).card = 4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end CorollariesAndWilf

end Papers.arxiv_2607_20750

end
