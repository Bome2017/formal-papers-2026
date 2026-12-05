module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, Wei Ji, "Every countable
   meet-continuous lattice is Scott sober", arXiv:2609.19612, https://arxiv.org/abs/2609.19612v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.MeetContinuous
public import Mathlib.Order.Zorn
public import Mathlib.Topology.Order.ScottTopology
public import Papers.arxiv_2609_19612.CofinalChains

/-!
# Countable Directed Test Families Detecting Scott Openness

This module formalizes Section 3 of Xiaoquan Xu and Wei Ji,
*"Every countable meet-continuous lattice is Scott sober"* (`arXiv:2609.19612v1`), proving the
isolation lemma by meet coordinates (`lem:isolation`), extraction of directed punctured intervals
in nonprincipal ideals (`lem:puncture`), and the countable family of join-translated directed
test sets characterizing Scott-open upper sets (`prop:tests`).

## Main declarations

- `Papers.arxiv_2609_19612.eq_iSup_inf_of_monotone`,
  `Papers.arxiv_2609_19612.inf_eq_of_inf_le_eq`,
  `Papers.arxiv_2609_19612.exists_meet_coordinate_isolation`: recovery from meet coordinates and
  the diagonal isolation lemma (`lem:isolation`).
- `Papers.arxiv_2609_19612.exists_directed_punctured_interval_of_not_isPrincipal`:
  existence of a directed punctured interval `[s, t)` below a nonprincipal ideal with
  `lowerClosure [s, t) ⊆ J` and `sSup [s, t) = t ∉ J` (`lem:puncture`).
- `Papers.arxiv_2609_19612.scottTestPairs`, `Papers.arxiv_2609_19612.scottTestSet`,
  `Papers.arxiv_2609_19612.scottTestFamily`, `Papers.arxiv_2609_19612.scottTestSet_nonempty`,
  `Papers.arxiv_2609_19612.scottTestSet_directedOn`,
  `Papers.arxiv_2609_19612.sSup_scottTestSet`,
  `Papers.arxiv_2609_19612.countable_scottTestFamily`,
  `Papers.arxiv_2609_19612.scottTestPairs_eq_empty_of_finite`,
  `Papers.arxiv_2609_19612.isOpen_scott_iff_forall_scottTestPairs`: the countable directed test
  family, its collapse on finite lattices, and its Scott-openness criterion (`prop:tests`).

## Source correspondence

- `Every_countable_meet_continuous_lattice_is_Scott_sober.tex`:
  - `\label{lem:isolation}` / `\label{eq:isolate}` / `\label{eq:recover}` /
    `\label{eq:compatibility}` / `\label{eq:limitrecover}` (lines 162--204):
    `eq_iSup_inf_of_monotone`, `inf_eq_of_inf_le_eq`, `exists_meet_coordinate_isolation`
  - `\label{lem:puncture}` / `\label{eq:puncture}` (lines 209--230):
    `exists_directed_punctured_interval_of_not_isPrincipal`
  - `\label{eq:pairs}`, `\label{eq:testsup}` (lines 236--248, 296):
    `scottTestPairs`, `scottTestSet`, `scottTestFamily`, `scottTestSet_nonempty`,
    `scottTestSet_directedOn`, `sSup_scottTestSet`, `countable_scottTestFamily`,
    `scottTestPairs_eq_empty_of_finite`
  - `\label{prop:tests}` / `\label{eq:testcriterion}` / `\label{eq:translate}` (lines 250--294):
    `isOpen_scott_iff_forall_scottTestPairs`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19612

open Set Order Topology
open CompleteLattice (IsMeetContinuous)

/-! ### Separation by Meet Coordinates (Lemma `lem:isolation`) -/

/-- **Meet-Coordinate Recovery (`eq:recover`)**: in a meet-continuous complete lattice `K`, if
`p : ℕ → K` is monotone and `x ≤ ⨆ n, p n`, then `x = ⨆ n, x ⊓ p n`. -/
theorem eq_iSup_inf_of_monotone {K : Type*} [CompleteLattice K] [IsMeetContinuous K]
    {p : ℕ → K} (hp : Monotone p) {x : K} (hx : x ≤ ⨆ n, p n) :
    x = ⨆ n, x ⊓ p n := by
  calc
    x = x ⊓ ⨆ n, p n := (inf_eq_left.mpr hx).symm
    _ = ⨆ n, x ⊓ p n := IsMeetContinuous.inf_iSup_eq x hp.directed_le

/-- Persistence of meet-coordinate equality: if `p` is monotone, `k ≤ m`, and `x ⊓ p m = y ⊓ p m`,
then `x ⊓ p k = y ⊓ p k`. -/
theorem inf_eq_of_inf_le_eq {K : Type*} [CompleteLattice K] {p : ℕ → K} (hp : Monotone p)
    {k m : ℕ} (hkm : k ≤ m) {x y : K} (h : x ⊓ p m = y ⊓ p m) :
    x ⊓ p k = y ⊓ p k := by
  have hpk : p m ⊓ p k = p k := inf_eq_right.mpr (hp hkm)
  calc
    x ⊓ p k = x ⊓ (p m ⊓ p k) := by rw [hpk]
    _ = (x ⊓ p m) ⊓ p k := (inf_assoc x (p m) (p k)).symm
    _ = (y ⊓ p m) ⊓ p k := by rw [h]
    _ = y ⊓ (p m ⊓ p k) := inf_assoc y (p m) (p k)
    _ = y ⊓ p k := by rw [hpk]

/-- **Isolation by Meet Coordinates (`lem:isolation`)**: in a countable meet-continuous complete
lattice `K`, given an ascending sequence `p : ℕ → K` with supremum `r = ⨆ n, p n` and a nonempty
subset `S ⊆ Set.Iic r`, there exist `t ∈ S` and `m : ℕ` such that
`{y ∈ S | y ⊓ p m = t ⊓ p m} = {t}`. -/
theorem exists_meet_coordinate_isolation {K : Type*} [CompleteLattice K] [IsMeetContinuous K]
    [Countable K] {p : ℕ → K} (hp : Monotone p) {S : Set K} (hSne : S.Nonempty)
    (hSr : S ⊆ Set.Iic (⨆ n, p n)) :
    ∃ t ∈ S, ∃ m : ℕ, {y ∈ S | y ⊓ p m = t ⊓ p m} = {t} := by
  by_contra hno
  push Not at hno
  have hfibre : ∀ t ∈ S, ∀ m : ℕ, ∃ y ∈ S, y ⊓ p m = t ⊓ p m ∧ y ≠ t := by
    intro t ht m
    by_contra hall
    push Not at hall
    apply hno t ht m
    ext y
    simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨hyS, hym⟩ ↦ hall y hyS hym, fun hyt ↦ ⟨hyt ▸ ht, hyt ▸ rfl⟩⟩
  let r : K := ⨆ n, p n
  have : Nonempty (Set.Iic r) := ⟨⟨r, le_rfl⟩⟩
  obtain ⟨e, he_surj⟩ := exists_surjective_nat (Set.Iic r)
  have hstep : ∀ (n : ℕ) (st : ℕ × K),
      (∃ w ∈ S, w ⊓ p st.1 = st.2) →
      ∃ st' : ℕ × K,
        st.1 < st'.1 ∧ st'.2 ⊓ p st.1 = st.2 ∧ st.2 ≤ st'.2 ∧
        st'.2 ≠ (e n : K) ⊓ p st'.1 ∧ (∃ w ∈ S, w ⊓ p st'.1 = st'.2) := by
    rintro n ⟨m, b⟩ ⟨w₁, hw₁S, hw₁b⟩
    obtain ⟨w₂, hw₂S, hw₂m, hw₂ne⟩ := hfibre w₁ hw₁S m
    have hy_ex : ∃ y ∈ S, y ⊓ p m = b ∧ y ≠ (e n : K) := by
      by_cases hw₁e : w₁ = (e n : K)
      · exact ⟨w₂, hw₂S, hw₂m.trans hw₁b, fun h ↦ hw₂ne (h.trans hw₁e.symm)⟩
      · exact ⟨w₁, hw₁S, hw₁b, hw₁e⟩
    obtain ⟨y, hyS, hym, hye⟩ := hy_ex
    have hk_ex : ∃ k : ℕ, y ⊓ p k ≠ (e n : K) ⊓ p k := by
      by_contra hall
      push Not at hall
      apply hye
      rw [eq_iSup_inf_of_monotone hp (hSr hyS), eq_iSup_inf_of_monotone hp (e n).2]
      exact iSup_congr hall
    obtain ⟨k, hky⟩ := hk_ex
    let m' : ℕ := max (m + 1) k
    have hmm' : m < m' := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _)
    have hkm' : k ≤ m' := le_max_right _ _
    have hm'ne : y ⊓ p m' ≠ (e n : K) ⊓ p m' :=
      fun heq ↦ hky (inf_eq_of_inf_le_eq hp hkm' heq)
    let b' : K := y ⊓ p m'
    have hb'_compat : b' ⊓ p m = b := by
      calc
        (y ⊓ p m') ⊓ p m = y ⊓ (p m' ⊓ p m) := inf_assoc y (p m') (p m)
        _ = y ⊓ p m := by rw [inf_eq_right.mpr (hp hmm'.le)]
        _ = b := hym
    exact ⟨(m', b'), hmm', hb'_compat, hb'_compat ▸ inf_le_left, hm'ne, ⟨y, hyS, rfl⟩⟩
  let st0 : ℕ × K := (0, hSne.some ⊓ p 0)
  have hst0 : ∃ w ∈ S, w ⊓ p st0.1 = st0.2 := ⟨hSne.some, hSne.some_mem, rfl⟩
  let P : ℕ → ℕ × K → Prop := fun n st ↦ ∃ w ∈ S, w ⊓ p st.1 = st.2
  let seq : ∀ n, Σ' st : ℕ × K, P n st :=
    Nat.rec ⟨st0, hst0⟩ fun n ih ↦
      let h := hstep n ih.1 ih.2
      ⟨Classical.choose h, (Classical.choose_spec h).2.2.2.2⟩
  have hseq_prop : ∀ n,
      (seq n).1.1 < (seq (n + 1)).1.1 ∧
      (seq (n + 1)).1.2 ⊓ p (seq n).1.1 = (seq n).1.2 ∧
      (seq n).1.2 ≤ (seq (n + 1)).1.2 ∧
      (seq (n + 1)).1.2 ≠ (e n : K) ⊓ p (seq (n + 1)).1.1 :=
    fun n ↦
      let h := Classical.choose_spec (hstep n (seq n).1 (seq n).2)
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  let m : ℕ → ℕ := fun n ↦ (seq n).1.1
  let b : ℕ → K := fun n ↦ (seq n).1.2
  have hm_strict : StrictMono m := strictMono_nat_of_lt_succ fun n ↦ (hseq_prop n).1
  have hb_mono : Monotone b := monotone_nat_of_le_succ fun n ↦ (hseq_prop n).2.2.1
  have hb_le_p : ∀ n, b n ≤ p (m n) := by
    intro n
    obtain ⟨w, _, hw⟩ := (seq n).2
    change (seq n).1.2 ≤ p (seq n).1.1
    rw [← hw]
    exact inf_le_right
  have hb_compat : ∀ n k, n ≤ k → b k ⊓ p (m n) = b n := by
    intro n k hnk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
    induction d with
    | zero => exact inf_eq_left.mpr (hb_le_p n)
    | succ d ih =>
      calc
        b (n + d + 1) ⊓ p (m n) = (b (n + d + 1) ⊓ p (m (n + d))) ⊓ p (m n) := by
          rw [inf_assoc, inf_eq_right.mpr (hp (hm_strict.monotone (Nat.le_add_right n d)))]
        _ = b (n + d) ⊓ p (m n) := by rw [(hseq_prop (n + d)).2.1]
        _ = b n := ih (Nat.le_add_right n d)
  let bLim : K := ⨆ n, b n
  have hbLim_le : bLim ≤ r := by
    refine iSup_le fun n ↦ le_trans (hb_le_p n) (le_iSup p (m n))
  obtain ⟨n₀, hn₀⟩ := he_surj ⟨bLim, hbLim_le⟩
  have hlim_coord : bLim ⊓ p (m (n₀ + 1)) = b (n₀ + 1) := by
    change (⨆ n, b n) ⊓ p (m (n₀ + 1)) = b (n₀ + 1)
    rw [IsMeetContinuous.iSup_inf_eq hb_mono.directed_le (p (m (n₀ + 1)))]
    refine le_antisymm (iSup_le fun k ↦ ?_) ?_
    · rcases le_or_gt (n₀ + 1) k with hle | hlt
      · rw [hb_compat (n₀ + 1) k hle]
      · exact le_trans inf_le_left (hb_mono hlt.le)
    · rw [← inf_eq_left.mpr (hb_le_p (n₀ + 1))]
      exact le_iSup (fun k ↦ b k ⊓ p (m (n₀ + 1))) (n₀ + 1)
  have hcontra : b (n₀ + 1) = (e n₀ : K) ⊓ p (m (n₀ + 1)) := by
    calc
      b (n₀ + 1) = bLim ⊓ p (m (n₀ + 1)) := hlim_coord.symm
      _ = (e n₀ : K) ⊓ p (m (n₀ + 1)) :=
        congrArg (fun z : Set.Iic r ↦ (z : K) ⊓ p (m (n₀ + 1))) hn₀.symm
  exact (hseq_prop n₀).2.2.2 hcontra

/-! ### Punctured Intervals in Nonprincipal Ideals (Lemma `lem:puncture`) -/

/-- **Punctured Interval Lemma (`lem:puncture`)**: if `J` is a nonprincipal ideal in a countable
meet-continuous complete lattice `K`, then there exist `s < t ≤ sSup J` such that `Set.Ico s t`
is upward-directed, `(lowerClosure (Set.Ico s t) : Set K) ⊆ J`, `sSup (Set.Ico s t) = t`, and
`t ∉ J`. -/
theorem exists_directed_punctured_interval_of_not_isPrincipal {K : Type*} [CompleteLattice K]
    [IsMeetContinuous K] [Countable K] (J : Ideal K) (hnp : ¬ J.IsPrincipal) :
    ∃ s t : K, s < t ∧ t ≤ sSup (J : Set K) ∧ DirectedOn (· ≤ ·) (Set.Ico s t) ∧
      (lowerClosure (Set.Ico s t) : Set K) ⊆ (J : Set K) ∧ sSup (Set.Ico s t) = t ∧ t ∉ J := by
  let r : K := sSup (J : Set K)
  obtain ⟨p, hp_strict, hpJ, _, hsup_p, hr_notMem⟩ :=
    nonprincipal_countable_ideal_strict_exhaustion J (Set.to_countable _) hnp
  let S : Set K := Set.Iic r \ (J : Set K)
  have hSne : S.Nonempty := ⟨r, le_rfl, hr_notMem⟩
  have hSr : S ⊆ Set.Iic (⨆ n, p n) := by
    rw [hsup_p]
    exact sdiff_subset
  obtain ⟨t, htS, m, hiso⟩ := exists_meet_coordinate_isolation hp_strict.monotone hSne hSr
  rcases htS with ⟨htr, htJ⟩
  let s : K := t ⊓ p m
  have hsJ : s ∈ J := J.lower inf_le_right (hpJ m)
  have hst : s < t := lt_of_le_of_ne inf_le_left fun heq ↦ htJ (heq ▸ hsJ)
  have hIco_sub : Set.Ico s t ⊆ (J : Set K) := by
    intro x ⟨hsx, hxt⟩
    by_contra hxJ
    have hxm : x ⊓ p m = t ⊓ p m := by
      refine le_antisymm (inf_le_inf_right (p m) hxt.le) ?_
      exact le_inf hsx (inf_le_right : s ≤ p m)
    have hxS : x ∈ S := ⟨le_trans hxt.le htr, hxJ⟩
    have hmem : x ∈ ({y ∈ S | y ⊓ p m = t ⊓ p m} : Set K) := ⟨hxS, hxm⟩
    rw [hiso, mem_singleton_iff] at hmem
    exact hxt.ne hmem
  have hlc_sub : (lowerClosure (Set.Ico s t) : Set K) ⊆ (J : Set K) := by
    intro x hx
    rw [SetLike.mem_coe, mem_lowerClosure] at hx
    rcases hx with ⟨y, hy, hxy⟩
    exact J.lower hxy (hIco_sub hy)
  have hdir : DirectedOn (· ≤ ·) (Set.Ico s t) := by
    intro x hx y hy
    obtain ⟨z, hzJ, hxz, hyz⟩ := J.directed x (hIco_sub hx) y (hIco_sub hy)
    have hxy_le : x ⊔ y ≤ z := sup_le hxz hyz
    have hxyJ : x ⊔ y ∈ J := J.lower hxy_le hzJ
    refine ⟨x ⊔ y, ⟨le_trans hx.1 le_sup_left, lt_of_le_of_ne (sup_le hx.2.le hy.2.le) ?_⟩,
      le_sup_left, le_sup_right⟩
    rintro rfl
    exact htJ hxyJ
  have hsup_Ico : sSup (Set.Ico s t) = t := by
    refine le_antisymm (sSup_le fun x hx ↦ hx.2.le) ?_
    have htr' : t ≤ ⨆ n, p n := hsup_p ▸ htr
    have hrec : t = ⨆ n, t ⊓ p n := eq_iSup_inf_of_monotone hp_strict.monotone htr'
    calc
      t = ⨆ n, t ⊓ p n := hrec
      _ ≤ sSup (Set.Ico s t) := by
        refine iSup_le fun n ↦ ?_
        rcases le_or_gt m n with hmn | hnm
        · have hmem : t ⊓ p n ∈ Set.Ico s t := by
            refine ⟨inf_le_inf_left t (hp_strict.monotone hmn),
              lt_of_le_of_ne inf_le_left fun heq ↦ htJ ?_⟩
            rw [← heq]
            exact J.lower inf_le_right (hpJ n)
          exact le_sSup hmem
        · have hle_s : t ⊓ p n ≤ s := inf_le_inf_left t (hp_strict.monotone hnm.le)
          exact le_trans hle_s (le_sSup ⟨le_rfl, hst⟩)
  exact ⟨s, t, hst, htr, hdir, hlc_sub, hsup_Ico, htJ⟩

/-! ### The Countable Family of Directed Tests (`eq:pairs`, `eq:tests`, `prop:tests`) -/

/-- The set of pairs `(t, d) ∈ K × K` for which `t ≰ d` and the punctured interval `[t ⊓ d, t)`
is upward-directed with supremum `t` (`eq:pairs`). -/
def scottTestPairs (K : Type*) [CompleteLattice K] : Set (K × K) :=
  {p : K × K | ¬ (p.1 ≤ p.2) ∧
    DirectedOn (· ≤ ·) (Set.Ico (p.1 ⊓ p.2) p.1) ∧
    sSup (Set.Ico (p.1 ⊓ p.2) p.1) = p.1}

/-- Characterization of membership in `scottTestPairs`. -/
@[simp, grind =]
theorem mem_scottTestPairs_iff {K : Type*} [CompleteLattice K] {p : K × K} :
    p ∈ scottTestPairs K ↔
      ¬ (p.1 ≤ p.2) ∧
        DirectedOn (· ≤ ·) (Set.Ico (p.1 ⊓ p.2) p.1) ∧
        sSup (Set.Ico (p.1 ⊓ p.2) p.1) = p.1 :=
  Iff.rfl

/-- Unfolding equation for `scottTestPairs`. -/
theorem scottTestPairs_def (K : Type*) [CompleteLattice K] :
    scottTestPairs K =
      {p : K × K | ¬ (p.1 ≤ p.2) ∧
        DirectedOn (· ≤ ·) (Set.Ico (p.1 ⊓ p.2) p.1) ∧
        sSup (Set.Ico (p.1 ⊓ p.2) p.1) = p.1} :=
  Set.ext fun _ ↦ mem_scottTestPairs_iff

/-- The join-translated punctured interval `D_{t,d} = {x ⊔ d | t ⊓ d ≤ x < t}` (`eq:tests`). -/
def scottTestSet {K : Type*} [CompleteLattice K] (t d : K) : Set K :=
  (fun x : K ↦ x ⊔ d) '' Set.Ico (t ⊓ d) t

/-- Characterization of membership in `scottTestSet`. -/
@[simp, grind =]
theorem mem_scottTestSet_iff {K : Type*} [CompleteLattice K] {t d y : K} :
    y ∈ scottTestSet t d ↔ ∃ x ∈ Set.Ico (t ⊓ d) t, x ⊔ d = y :=
  Iff.rfl

/-- Unfolding equation for `scottTestSet`. -/
theorem scottTestSet_def {K : Type*} [CompleteLattice K] (t d : K) :
    scottTestSet t d = (fun x : K ↦ x ⊔ d) '' Set.Ico (t ⊓ d) t :=
  Set.ext fun _ ↦ mem_scottTestSet_iff

/-- The countable family `{D_{t,d} | (t, d) ∈ scottTestPairs K}` of directed test sets. -/
def scottTestFamily (K : Type*) [CompleteLattice K] : Set (Set K) :=
  (fun p : K × K ↦ scottTestSet p.1 p.2) '' scottTestPairs K

/-- Characterization of membership in `scottTestFamily`. -/
@[simp, grind =]
theorem mem_scottTestFamily_iff {K : Type*} [CompleteLattice K] {D : Set K} :
    D ∈ scottTestFamily K ↔ ∃ p ∈ scottTestPairs K, scottTestSet p.1 p.2 = D :=
  Iff.rfl

/-- Unfolding equation for `scottTestFamily`. -/
theorem scottTestFamily_def (K : Type*) [CompleteLattice K] :
    scottTestFamily K = (fun p : K × K ↦ scottTestSet p.1 p.2) '' scottTestPairs K :=
  Set.ext fun _ ↦ mem_scottTestFamily_iff

/-- For every `(t, d) ∈ scottTestPairs K`, the test set `scottTestSet t d` is nonempty. -/
theorem scottTestSet_nonempty {K : Type*} [CompleteLattice K] {p : K × K}
    (hp : p ∈ scottTestPairs K) : (scottTestSet p.1 p.2).Nonempty := by
  have hlt : p.1 ⊓ p.2 < p.1 := lt_of_le_of_ne inf_le_left fun heq ↦ hp.1 (inf_eq_left.mp heq)
  exact ⟨(p.1 ⊓ p.2) ⊔ p.2, p.1 ⊓ p.2, ⟨le_rfl, hlt⟩, rfl⟩

/-- For every `(t, d) ∈ scottTestPairs K`, the test set `scottTestSet t d` is upward-directed. -/
theorem scottTestSet_directedOn {K : Type*} [CompleteLattice K] {p : K × K}
    (hp : p ∈ scottTestPairs K) : DirectedOn (· ≤ ·) (scottTestSet p.1 p.2) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hxz, hyz⟩ := hp.2.1 x hx y hy
  exact ⟨z ⊔ p.2, ⟨z, hz, rfl⟩, sup_le_sup_right hxz p.2, sup_le_sup_right hyz p.2⟩

/-- **Supremum of Test Sets (`eq:testsup`)**: for every `(t, d) ∈ scottTestPairs K`,
`sSup (scottTestSet t d) = t ⊔ d`. -/
theorem sSup_scottTestSet {K : Type*} [CompleteLattice K] {p : K × K}
    (hp : p ∈ scottTestPairs K) : sSup (scottTestSet p.1 p.2) = p.1 ⊔ p.2 := by
  have h1 : sSup (scottTestSet p.1 p.2) = sSup (Set.Ico (p.1 ⊓ p.2) p.1) ⊔ p.2 := by
    refine le_antisymm (sSup_le ?_) (sup_le (sSup_le fun x hx ↦ ?_) ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact sup_le_sup_right (le_sSup hx) p.2
    · exact le_trans le_sup_left (le_sSup ⟨x, hx, rfl⟩)
    · obtain ⟨_, x, hx, rfl⟩ := scottTestSet_nonempty hp
      exact le_trans le_sup_right (le_sSup ⟨x, hx, rfl⟩)
  rw [h1, hp.2.2]

/-- When `K` is countable, `scottTestFamily K` is a countable family of subsets of `K`. -/
theorem countable_scottTestFamily (K : Type*) [CompleteLattice K] [Countable K] :
    (scottTestFamily K).Countable :=
  (Set.to_countable _).image _

/-- In a finite complete lattice `K`, no punctured interval is directed with supremum equal to its
removed upper endpoint, so `scottTestPairs K = ∅` (Section 3.3 Remark). -/
theorem scottTestPairs_eq_empty_of_finite (K : Type*) [CompleteLattice K] [Finite K] :
    scottTestPairs K = ∅ := by
  ext p
  simp only [mem_scottTestPairs_iff, mem_empty_iff_false, iff_false]
  rintro ⟨hnotle, hdir, hsup⟩
  have hlt : p.1 ⊓ p.2 < p.1 := lt_of_le_of_ne inf_le_left fun heq ↦ hnotle (inf_eq_left.mp heq)
  have hne : (Set.Ico (p.1 ⊓ p.2) p.1).Nonempty := ⟨p.1 ⊓ p.2, le_rfl, hlt⟩
  obtain ⟨m, hm, hm_ub⟩ :=
    exists_greatest_of_finite_directedOn (Set.toFinite _) hne hdir
  have hsup_le : sSup (Set.Ico (p.1 ⊓ p.2) p.1) ≤ m := sSup_le fun _ hx ↦ hm_ub hx
  rw [hsup] at hsup_le
  exact not_lt_of_ge hsup_le hm.2

/-- **Scott Openness Test Criterion (`prop:tests`, `eq:testcriterion`)**: an upper set `U` in a
countable meet-continuous complete lattice `K` is Scott open if and only if for every
`(t, d) ∈ scottTestPairs K` with `t ⊔ d ∈ U`, the test set `scottTestSet t d` meets `U`. -/
theorem isOpen_scott_iff_forall_scottTestPairs {K : Type*} [CompleteLattice K]
    [IsMeetContinuous K] [Countable K] {U : Set K} (hU : IsUpperSet U) :
    IsOpen[scott K univ] U ↔
      ∀ p ∈ scottTestPairs K, p.1 ⊔ p.2 ∈ U → (scottTestSet p.1 p.2 ∩ U).Nonempty := by
  let _ : TopologicalSpace K := scott K univ
  have : IsScott K univ := ⟨rfl⟩
  constructor
  · intro hUopen p hp hsupU
    have hdir := scottTestSet_directedOn hp
    have hne := scottTestSet_nonempty hp
    rw [← sSup_scottTestSet hp] at hsupU
    have hdirInacc := (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp hUopen).2
    exact hdirInacc trivial hne hdir (isLUB_sSup _) hsupU
  · intro htest
    by_contra hnotOpen
    rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)] at hnotOpen
    have hnotInacc : ¬ DirSupInaccOn univ U := fun h ↦ hnotOpen ⟨hU, h⟩
    simp only [DirSupInaccOn, mem_univ, forall_true_left, not_forall] at hnotInacc
    obtain ⟨D, hDne, hDdir, r, hrLUB, hrU, hDU⟩ := hnotInacc
    have hr_eq : sSup D = r := hrLUB.sSup_eq
    have hD_avoid : D ⊆ Set.Iic r \ U := by
      intro x hxD
      refine ⟨hrLUB.1 hxD, fun hxU ↦ hDU ⟨x, hxD, hxU⟩⟩
    let I₀ : Ideal K :=
      { toLowerSet := lowerClosure D
        nonempty' := ⟨hDne.some, subset_lowerClosure hDne.some_mem⟩
        directed' := by
          intro x hx y hy
          change x ∈ lowerClosure D at hx
          change y ∈ lowerClosure D at hy
          rw [mem_lowerClosure] at hx hy
          rcases hx with ⟨d₁, hd₁, hxd₁⟩
          rcases hy with ⟨d₂, hd₂, hyd₂⟩
          obtain ⟨d₃, hd₃, hd₁₃, hd₂₃⟩ := hDdir d₁ hd₁ d₂ hd₂
          exact ⟨d₃, subset_lowerClosure hd₃, le_trans hxd₁ hd₁₃, le_trans hyd₂ hd₂₃⟩ }
    have hI₀_sub : (I₀ : Set K) ⊆ Set.Iic r \ U := by
      intro x hx
      change x ∈ lowerClosure D at hx
      rw [mem_lowerClosure] at hx
      rcases hx with ⟨d, hdD, hxd⟩
      exact ⟨le_trans hxd (hD_avoid hdD).1, fun hxU ↦ (hD_avoid hdD).2 (hU hxd hxU)⟩
    let ℐ : Set (Ideal K) :=
      {I : Ideal K | I₀ ≤ I ∧ (I : Set K) ⊆ Set.Iic r \ U}
    have hzorn : ∃ J ∈ ℐ, ∀ I ∈ ℐ, J ≤ I → I = J := by
      have hzorn_raw := zorn_le_nonempty₀ ℐ (fun c hcℐ hchain y hyc ↦ ?_) I₀ ⟨le_rfl, hI₀_sub⟩
      · obtain ⟨J, _, hJmax⟩ := hzorn_raw
        exact ⟨J, hJmax.1, fun I hI hle ↦ le_antisymm (hJmax.2 hI hle) hle⟩
      · let S_c : Set K := ⋃ I ∈ c, (I : Set K)
        have hS_c_ideal : IsIdeal S_c := by
          refine
            { IsLowerSet := by
                intro x z hzx hx
                simp only [S_c, mem_iUnion] at hx ⊢
                obtain ⟨I, hIc, hxI⟩ := hx
                exact ⟨I, hIc, I.lower hzx hxI⟩
              Nonempty := by
                obtain ⟨x, hxI⟩ := y.nonempty
                exact ⟨x, Set.mem_biUnion hyc hxI⟩
              Directed := by
                intro x hx z hz
                simp only [S_c, mem_iUnion] at hx hz ⊢
                obtain ⟨I₁, hI₁c, hxI₁⟩ := hx
                obtain ⟨I₂, hI₂c, hzI₂⟩ := hz
                rcases hchain.total hI₁c hI₂c with h12 | h21
                · obtain ⟨w, hwI₂, hxw, hzw⟩ := I₂.directed x (h12 hxI₁) z hzI₂
                  exact ⟨w, ⟨I₂, hI₂c, hwI₂⟩, hxw, hzw⟩
                · obtain ⟨w, hwI₁, hxw, hzw⟩ := I₁.directed x hxI₁ z (h21 hzI₂)
                  exact ⟨w, ⟨I₁, hI₁c, hwI₁⟩, hxw, hzw⟩ }
        refine ⟨hS_c_ideal.toIdeal, ⟨?_, ?_⟩, fun I hIc x hxI ↦ Set.mem_biUnion hIc hxI⟩
        · exact le_trans (hcℐ hyc).1 fun x hxI ↦ Set.mem_biUnion hyc hxI
        · intro x hx
          change x ∈ S_c at hx
          simp only [S_c, mem_iUnion] at hx
          obtain ⟨I, hIc, hxI⟩ := hx
          exact (hcℐ hIc).2 hxI
    obtain ⟨J, ⟨hI₀J, hJ_sub⟩, hJmax⟩ := hzorn
    have hsupJ : sSup (J : Set K) = r := by
      refine le_antisymm (sSup_le fun x hxJ ↦ (hJ_sub hxJ).1) ?_
      rw [← hr_eq]
      exact sSup_le fun d hdD ↦ le_sSup (hI₀J (subset_lowerClosure hdD))
    have hrJ : r ∉ J := fun hrJ_mem ↦ (hJ_sub hrJ_mem).2 hrU
    have hJ_np : ¬ J.IsPrincipal := by
      intro hp
      rw [Ideal.isPrincipal_iff] at hp
      rcases hp with ⟨x, rfl⟩
      have hsup_px : sSup ((Ideal.principal x : Ideal K) : Set K) = x :=
        le_antisymm (sSup_le fun _ hy ↦ hy) (le_sSup Ideal.mem_principal_self)
      rw [← hsupJ, hsup_px] at hrJ
      exact hrJ Ideal.mem_principal_self
    obtain ⟨s, t, hst, htr, hdir_st, hlc_st, hsup_st, htJ⟩ :=
      exists_directed_punctured_interval_of_not_isPrincipal J hJ_np
    have hd₀_ex : ∃ d₀ ∈ J, t ⊔ d₀ ∈ U := by
      by_contra hall
      push Not at hall
      let J' : Ideal K := J ⊔ Ideal.principal t
      have hJ'_sub : (J' : Set K) ⊆ Set.Iic r \ U := by
        intro x hxJ'
        rw [ideal_sup_principal_coe, SetLike.mem_coe, mem_lowerClosure] at hxJ'
        rcases hxJ' with ⟨_, ⟨j, hjJ, rfl⟩, hxj⟩
        have hjr : j ≤ r := (hJ_sub hjJ).1
        have htr' : t ≤ r := hsupJ ▸ htr
        refine ⟨le_trans hxj (sup_le hjr htr'), fun hxU ↦ hall j hjJ ?_⟩
        rw [sup_comm]
        exact hU hxj hxU
      have hJ'_eq : J' = J := hJmax J' ⟨le_trans hI₀J le_sup_left, hJ'_sub⟩ le_sup_left
      have ht_mem : t ∈ J' :=
        (le_sup_right : Ideal.principal t ≤ J') Ideal.mem_principal_self
      rw [hJ'_eq] at ht_mem
      exact htJ ht_mem
    obtain ⟨d₀, hd₀J, htd₀U⟩ := hd₀_ex
    let d : K := s ⊔ d₀
    have hsJ : s ∈ J := hlc_st (subset_lowerClosure ⟨le_rfl, hst⟩)
    have hdJ : d ∈ J := by
      obtain ⟨u, huJ, hsu, hd₀u⟩ := J.directed s hsJ d₀ hd₀J
      exact J.lower (sup_le hsu hd₀u) huJ
    have ht_not_le_d : ¬ (t ≤ d) := fun htd ↦ htJ (J.lower htd hdJ)
    let a : K := t ⊓ d
    have hsa : s ≤ a := le_inf hst.le le_sup_left
    have hat : a < t := lt_of_le_of_ne inf_le_left fun heq ↦ ht_not_le_d (inf_eq_left.mp heq)
    have hIco_at_dir : DirectedOn (· ≤ ·) (Set.Ico a t) := by
      intro x hx y hy
      obtain ⟨z, hz, hxz, hyz⟩ := hdir_st x ⟨le_trans hsa hx.1, hx.2⟩ y ⟨le_trans hsa hy.1, hy.2⟩
      exact ⟨z, ⟨le_trans hx.1 hxz, hz.2⟩, hxz, hyz⟩
    have hIco_at_sup : sSup (Set.Ico a t) = t := by
      refine le_antisymm (sSup_le fun x hx ↦ hx.2.le) ?_
      conv_lhs => rw [← hsup_st]
      refine sSup_le fun x hx ↦ ?_
      obtain ⟨z, hz, hxz, haz⟩ := hdir_st x hx a ⟨hsa, hat⟩
      exact le_trans hxz (le_sSup ⟨haz, hz.2⟩)
    have hpair : (t, d) ∈ scottTestPairs K := ⟨ht_not_le_d, hIco_at_dir, hIco_at_sup⟩
    have htd_eq : t ⊔ d = t ⊔ d₀ := by
      calc
        t ⊔ (s ⊔ d₀) = (t ⊔ s) ⊔ d₀ := (sup_assoc t s d₀).symm
        _ = t ⊔ d₀ := by rw [sup_eq_left.mpr hst.le]
    have htdU : t ⊔ d ∈ U := htd_eq ▸ htd₀U
    obtain ⟨z, ⟨x, hx, rfl⟩, hzU⟩ := htest (t, d) hpair htdU
    have hxJ : x ∈ J := hlc_st (subset_lowerClosure ⟨le_trans hsa hx.1, hx.2⟩)
    obtain ⟨u, huJ, hxu, hdu⟩ := J.directed x hxJ d hdJ
    have hxdJ : x ⊔ d ∈ J := J.lower (sup_le hxu hdu) huJ
    exact (hJ_sub hxdJ).2 hzU

end Papers.arxiv_2609_19612
