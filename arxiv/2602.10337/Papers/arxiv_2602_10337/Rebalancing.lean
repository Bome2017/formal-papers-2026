module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Basiak, Marcin Bienkowski, Guy
   Even, Agnieszka Tatarczuk, "Online Bisection with Ring Demands", arXiv:2602.10337,
   https://arxiv.org/abs/2602.10337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10337.CycleBisection

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Global Rebalancing Procedure

Formalization of the deterministic global rebalancing procedure from Section 3.1
(`sec:global_rebalancing`, `main.tex:244-247, 322-350`) of
*Online Bisection with Ring Demands* (`arXiv:2602.10337`).

Given a valid $1$-balanced set of cut-edges $\mathcal{C}$ and an integer $k \ge 1$, the procedure
iteratively removes pairs of consecutive cut-edges bounding a smallest arc of the more frequent
color until at most $2k$ cut-edges remain, maintaining the invariant
$\mathrm{less}(\mathcal{C}_{2j}) \ge n/2 - n/(2j)$ for every $j \in \{k, \dots, m\}$.

## Main definitions

* `Papers.arxiv_2602_10337.sortedCutEdges`: deterministic clockwise enumeration of a cut-edge set.
* `Papers.arxiv_2602_10337.rebalanceStep`: one deterministic reduction step removing two
  consecutive cut-edges of a smallest arc of the majority color.
* `Papers.arxiv_2602_10337.globalRebalance`: deterministic global rebalancing procedure computing
  $\mathcal{C}_{2k} \subseteq \mathcal{C}$ of size $\min(2k, |\mathcal{C}|)$.

## Main results

* `Papers.arxiv_2602_10337.lem_rebalancing`: Lemma `lem:rebalancing` (`main.tex:244-247`):
  for every valid $1$-balanced cut-edge set $\mathcal{C}$ and $k \ge 1$, `globalRebalance k C` is
  a valid subset of $\mathcal{C}$ of cardinality $\min(2k, |\mathcal{C}|)$ that is
  $(1 + 1/k)$-balanced.
-/

public section

namespace Papers.arxiv_2602_10337

section ArcDecomposition

variable {n : ℕ} [NeZero n]

/-- Clockwise-sorted list of elements of a `Finset (ZMod n)`, ordered by `ZMod.val`. -/
def sortedCutEdges (C : Finset (ZMod n)) : List (ZMod n) :=
  ((C.image ZMod.val).sort (· ≤ ·)).map (fun k : ℕ ↦ (k : ZMod n))

theorem length_sortedCutEdges (C : Finset (ZMod n)) :
    (sortedCutEdges C).length = C.card := by
  unfold sortedCutEdges
  rw [List.length_map, Finset.length_sort, Finset.card_image_of_injective _ (ZMod.val_injective n)]

theorem mem_sortedCutEdges_iff (C : Finset (ZMod n)) (e : ZMod n) :
    e ∈ sortedCutEdges C ↔ e ∈ C := by
  unfold sortedCutEdges
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨k, ⟨e', he', rfl⟩, rfl⟩
    simpa [ZMod.natCast_zmod_val] using he'
  · intro he
    exact ⟨e.val, ⟨e, he, rfl⟩, ZMod.natCast_zmod_val e⟩

theorem sortedCutEdges_val_strictMono (C : Finset (ZMod n)) :
    ∀ {i j : ℕ} (hi : i < (sortedCutEdges C).length) (hj : j < (sortedCutEdges C).length),
      i < j → ((sortedCutEdges C)[i]'hi).val < ((sortedCutEdges C)[j]'hj).val := by
  intro i j hi hj hij
  have hlen : (sortedCutEdges C).length = ((C.image ZMod.val).sort (· ≤ ·)).length := by
    simp [sortedCutEdges]
  have hi' : i < ((C.image ZMod.val).sort (· ≤ ·)).length := hlen ▸ hi
  have hj' : j < ((C.image ZMod.val).sort (· ≤ ·)).length := hlen ▸ hj
  have hlt_sorted :
      ((C.image ZMod.val).sort (· ≤ ·))[i]'hi' < ((C.image ZMod.val).sort (· ≤ ·))[j]'hj' :=
    Finset.pairwise_sort (C.image ZMod.val) (· ≤ ·) |>.rel_get_of_lt hij
      |> fun hle ↦ lt_of_le_of_ne hle (fun heq ↦ by
        have hnd := Finset.sort_nodup (C.image ZMod.val) (· ≤ ·)
        exact absurd ((List.Nodup.getElem_inj_iff hnd).mp heq) (ne_of_lt hij))
  have hmem_i : ((C.image ZMod.val).sort (· ≤ ·))[i]'hi' ∈ C.image ZMod.val :=
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi')
  have hmem_j : ((C.image ZMod.val).sort (· ≤ ·))[j]'hj' ∈ C.image ZMod.val :=
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj')
  rcases Finset.mem_image.mp hmem_i with ⟨ei, _, hei⟩
  rcases Finset.mem_image.mp hmem_j with ⟨ej, _, hej⟩
  have hni : ((C.image ZMod.val).sort (· ≤ ·))[i]'hi' < n := hei ▸ ZMod.val_lt ei
  have hnj : ((C.image ZMod.val).sort (· ≤ ·))[j]'hj' < n := hej ▸ ZMod.val_lt ej
  simp only [sortedCutEdges, List.getElem_map]
  rw [ZMod.val_natCast_of_lt hni, ZMod.val_natCast_of_lt hnj]
  exact hlt_sorted

theorem sortedCutEdges_nodup (C : Finset (ZMod n)) : (sortedCutEdges C).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (sortedCutEdges_val_strictMono C hi hj hlt).ne (congrArg ZMod.val heq)
  · exact (sortedCutEdges_val_strictMono C hj hi hgt).ne (congrArg ZMod.val heq).symm

/-- The `i`-th sorted cut-edge of `C` (indexed modulo `C.card`). -/
def nthCutEdge (C : Finset (ZMod n)) (hpos : 0 < C.card) (i : ℕ) : ZMod n :=
  (sortedCutEdges C)[i % C.card]'(by
    rw [length_sortedCutEdges]; exact Nat.mod_lt i hpos)

theorem nthCutEdge_mem (C : Finset (ZMod n)) (hpos : 0 < C.card) (i : ℕ) :
    nthCutEdge C hpos i ∈ C := by
  rw [← mem_sortedCutEdges_iff]
  exact List.getElem_mem _

theorem nthCutEdge_eq_getElem (C : Finset (ZMod n)) (hpos : 0 < C.card) (i : ℕ) :
    nthCutEdge C hpos i =
      (sortedCutEdges C)[i % C.card]'(by rw [length_sortedCutEdges]; exact Nat.mod_lt i hpos) := by
  rfl

theorem nthCutEdge_congr_mod (C : Finset (ZMod n)) (hpos : 0 < C.card) {i j : ℕ}
    (h : i % C.card = j % C.card) :
    nthCutEdge C hpos i = nthCutEdge C hpos j := by
  simp only [nthCutEdge, h]

theorem nthCutEdge_val_lt (C : Finset (ZMod n)) (hpos : 0 < C.card)
    {i j : ℕ} (hij : i < j) (hj : j < C.card) :
    (nthCutEdge C hpos i).val < (nthCutEdge C hpos j).val := by
  unfold nthCutEdge
  have hi : i < C.card := lt_trans hij hj
  simp only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
  exact sortedCutEdges_val_strictMono C (by rw [length_sortedCutEdges]; exact hi)
    (by rw [length_sortedCutEdges]; exact hj) hij

theorem nthCutEdge_ne_succ (C : Finset (ZMod n)) (h2 : 2 ≤ C.card) (i : ℕ) :
    nthCutEdge C (by omega) i ≠ nthCutEdge C (by omega) (i + 1) := by
  intro heq
  have hpos : 0 < C.card := by omega
  have h1 : i % C.card < C.card := Nat.mod_lt i hpos
  have h2' : (i + 1) % C.card < C.card := Nat.mod_lt (i + 1) hpos
  have hne : i % C.card ≠ (i + 1) % C.card := by
    by_cases hlast : i % C.card + 1 < C.card
    · have hmod : (i + 1) % C.card = i % C.card + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < C.card), Nat.mod_eq_of_lt hlast]
      omega
    · have hmod : (i + 1) % C.card = 0 := by
        have : i % C.card + 1 = C.card := by omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < C.card), this, Nat.mod_self]
      omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := sortedCutEdges_val_strictMono C
      (by rw [length_sortedCutEdges]; exact h1) (by rw [length_sortedCutEdges]; exact h2') hlt
    exact this.ne (congrArg ZMod.val heq)
  · have := sortedCutEdges_val_strictMono C
      (by rw [length_sortedCutEdges]; exact h2') (by rw [length_sortedCutEdges]; exact h1) hgt
    exact this.ne (congrArg ZMod.val heq).symm

/-- The `i`-th clockwise arc between consecutive cut-edges of `C`. -/
def cutArc (C : Finset (ZMod n)) (hpos : 0 < C.card) (i : ℕ) : Finset (ZMod n) :=
  cwArc (nthCutEdge C hpos i) (nthCutEdge C hpos (i + 1))

theorem cutArc_eq_cwArc (C : Finset (ZMod n)) (hpos : 0 < C.card) (i : ℕ) :
    cutArc C hpos i = cwArc (nthCutEdge C hpos i) (nthCutEdge C hpos (i + 1)) := by
  rfl

private lemma mem_cwArc_of_val_lt {e₁ e₂ : ZMod n} (h : e₁.val < e₂.val) (v : ZMod n) :
    v ∈ cwArc e₁ e₂ ↔ e₁.val < v.val ∧ v.val ≤ e₂.val := by
  rw [mem_cwArc_iff]
  have hlt1 : e₁.val < n := ZMod.val_lt e₁
  have hlt2 : e₂.val < n := ZMod.val_lt e₂
  have hvlt : v.val < n := ZMod.val_lt v
  have he21 : (e₂ - e₁).val = e₂.val - e₁.val := by
    have hsum : (e₂ - e₁) + e₁ = e₂ := by ring
    have hval := ZMod.val_add (e₂ - e₁) e₁
    rw [hsum] at hval
    have hdlt : (e₂ - e₁).val < n := ZMod.val_lt _
    by_cases hlt_s : (e₂ - e₁).val + e₁.val < n
    · rw [Nat.mod_eq_of_lt hlt_s] at hval; omega
    · have hmod : ((e₂ - e₁).val + e₁.val) % n = (e₂ - e₁).val + e₁.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hval; omega
  have hv1 : (v - e₁).val =
      if e₁.val ≤ v.val then v.val - e₁.val else v.val + n - e₁.val := by
    have hsum : (v - e₁) + e₁ = v := by ring
    have hval := ZMod.val_add (v - e₁) e₁
    rw [hsum] at hval
    have hdlt : (v - e₁).val < n := ZMod.val_lt _
    by_cases hlt_s : (v - e₁).val + e₁.val < n
    · rw [Nat.mod_eq_of_lt hlt_s] at hval
      split_ifs <;> omega
    · have hmod : ((v - e₁).val + e₁.val) % n = (v - e₁).val + e₁.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hval
      split_ifs <;> omega
  rw [he21, hv1]
  split_ifs with hle <;> omega

private lemma mem_cwArc_of_val_gt {e₁ e₂ : ZMod n} (h : e₂.val < e₁.val) (v : ZMod n) :
    v ∈ cwArc e₁ e₂ ↔ e₁.val < v.val ∨ v.val ≤ e₂.val := by
  have hne : e₂ ≠ e₁ := fun heq ↦ h.ne (congrArg ZMod.val heq)
  have hcompl := cwArc_compl hne
  have hmem : v ∈ cwArc e₁ e₂ ↔ v ∉ cwArc e₂ e₁ := by
    rw [← hcompl, Finset.mem_compl]
  rw [hmem, mem_cwArc_of_val_lt h]
  omega

theorem mem_cutArc_of_lt (C : Finset (ZMod n)) (h2 : 2 ≤ C.card) {i : ℕ}
    (hi : i + 1 < C.card) (v : ZMod n) :
    v ∈ cutArc C (by omega) i ↔
      (nthCutEdge C (by omega) i).val < v.val ∧
        v.val ≤ (nthCutEdge C (by omega) (i + 1)).val := by
  unfold cutArc
  exact mem_cwArc_of_val_lt (nthCutEdge_val_lt C (by omega) (Nat.lt_succ_self i) hi) v

theorem mem_cutArc_last (C : Finset (ZMod n)) (h2 : 2 ≤ C.card) (v : ZMod n) :
    v ∈ cutArc C (by omega) (C.card - 1) ↔
      (nthCutEdge C (by omega) (C.card - 1)).val < v.val ∨
        v.val ≤ (nthCutEdge C (by omega) 0).val := by
  unfold cutArc
  have hpos : 0 < C.card := by omega
  have hwrap : nthCutEdge C hpos (C.card - 1 + 1) = nthCutEdge C hpos 0 := by
    unfold nthCutEdge
    have : C.card - 1 + 1 = C.card := by omega
    simp [this]
  rw [hwrap]
  exact mem_cwArc_of_val_gt (nthCutEdge_val_lt C hpos (by omega) (by omega)) v

/-- The clockwise arcs between consecutive cut-edges of `C` are pairwise disjoint. -/
theorem cutArc_pairwiseDisjoint (C : Finset (ZMod n)) (h2 : 2 ≤ C.card) :
    Set.PairwiseDisjoint (↑(Finset.range C.card) : Set ℕ) (cutArc C (by omega)) := by
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  change Disjoint (cutArc C (by omega) i) (cutArc C (by omega) j)
  rw [Finset.disjoint_left]
  intro v hvi hvj
  wlog hlt : i < j generalizing i j
  · exact this hj hi hij.symm hvj hvi (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij.symm)
  have hi_lt : i + 1 < C.card := by omega
  rw [mem_cutArc_of_lt C h2 hi_lt] at hvi
  by_cases hj_lt : j + 1 < C.card
  · rw [mem_cutArc_of_lt C h2 hj_lt] at hvj
    have hle : (nthCutEdge C (by omega) (i + 1)).val ≤ (nthCutEdge C (by omega) j).val := by
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with h' | h'
      · exact (nthCutEdge_val_lt C (by omega) h' hj).le
      · have h'' : i + 1 = j := h'
        rw [h'']
    omega
  · have hjeq : j = C.card - 1 := by omega
    rw [hjeq, mem_cutArc_last C h2] at hvj
    have h0 : (nthCutEdge C (by omega) 0).val ≤ (nthCutEdge C (by omega) i).val := by
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact le_rfl
      · exact (nthCutEdge_val_lt C (by omega) hpos hi).le
    have hlast : (nthCutEdge C (by omega) (i + 1)).val ≤
        (nthCutEdge C (by omega) (C.card - 1)).val := by
      rcases Nat.lt_or_eq_of_le (by omega : i + 1 ≤ C.card - 1) with h' | h'
      · exact (nthCutEdge_val_lt C (by omega) h' (by omega)).le
      · rw [h']
    omega

/-- The clockwise arcs between consecutive cut-edges of `C` cover every vertex of the cycle. -/
theorem cutArc_biUnion_eq_univ (C : Finset (ZMod n)) (h2 : 2 ≤ C.card) :
    (Finset.range C.card).biUnion (cutArc C (by omega)) = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true]
  by_cases hwrap : (nthCutEdge C (by omega) (C.card - 1)).val < v.val ∨
      v.val ≤ (nthCutEdge C (by omega) 0).val
  · exact ⟨C.card - 1, by omega, (mem_cutArc_last C h2 v).mpr hwrap⟩
  · push Not at hwrap
    obtain ⟨h1, h2'⟩ := hwrap
    let S := (Finset.range C.card).filter fun i ↦ (nthCutEdge C (by omega) i).val < v.val
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2'⟩⟩
    let i := S.max' hSne
    have hiS : i ∈ S := Finset.max'_mem S hSne
    have hi_range : i < C.card := Finset.mem_range.mp (Finset.mem_filter.mp hiS).1
    have hi_lt : (nthCutEdge C (by omega) i).val < v.val := (Finset.mem_filter.mp hiS).2
    have hi_ne_last : i ≠ C.card - 1 := fun heq ↦ by rw [heq] at hi_lt; omega
    have hi1 : i + 1 < C.card := by omega
    have hv_le : v.val ≤ (nthCutEdge C (by omega) (i + 1)).val := by
      by_contra hgt
      push Not at hgt
      have hmem : i + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1, hgt⟩
      have hle : i + 1 ≤ i := Finset.le_max' S (i + 1) hmem
      omega
    exact ⟨i, hi_range, (mem_cutArc_of_lt C h2 hi1 v).mpr ⟨hi_lt, hv_le⟩⟩

/-- No cut-edge of `C` lies strictly inside `cutArc C _ i` (its endpoint `nthCutEdge _ (i + 1)`
is the only element of `C` in `cutArc C _ i`). -/
theorem not_mem_cutEdges_of_mem_cutArc (C : Finset (ZMod n)) (h2 : 2 ≤ C.card)
    {i : ℕ} (hi : i < C.card) {v : ZMod n} (hv : v ∈ cutArc C (by omega) i)
    (hne : v ≠ nthCutEdge C (by omega) (i + 1)) : v ∉ C := by
  intro hvC
  rw [← mem_sortedCutEdges_iff] at hvC
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvC
  rw [length_sortedCutEdges] at hj
  have hjeq : (sortedCutEdges C)[j]'(by rw [length_sortedCutEdges]; exact hj) =
      nthCutEdge C (by omega) j := by
    simp [nthCutEdge, Nat.mod_eq_of_lt hj]
  rw [hjeq] at hv hne
  by_cases hi1 : i + 1 < C.card
  · rw [mem_cutArc_of_lt C h2 hi1] at hv
    have hji : i < j := by
      by_contra hle; push Not at hle
      rcases Nat.lt_or_eq_of_le hle with h | rfl
      · exact absurd (nthCutEdge_val_lt C (by omega) h hi) (not_lt.mpr hv.1.le)
      · exact lt_irrefl _ hv.1
    have hj_le : j ≤ i + 1 := by
      by_contra hgt; push Not at hgt
      exact absurd (nthCutEdge_val_lt C (by omega) hgt hj) (not_lt.mpr hv.2)
    have : j = i + 1 := by omega
    exact hne (congrArg (nthCutEdge C (by omega)) this)
  · have hieq : i = C.card - 1 := by omega
    rw [hieq] at hv hne
    rw [mem_cutArc_last C h2] at hv
    have hwrap : nthCutEdge C (by omega) (C.card - 1 + 1) = nthCutEdge C (by omega) 0 := by
      unfold nthCutEdge
      have : C.card - 1 + 1 = C.card := by omega
      simp [this]
    rw [hwrap] at hne
    rcases hv with hgt | hle
    · have : j ≤ C.card - 1 := by omega
      rcases Nat.lt_or_eq_of_le this with h | rfl
      · exact absurd (nthCutEdge_val_lt C (by omega) h (by omega)) (not_lt.mpr hgt.le)
      · exact lt_irrefl _ hgt
    · rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact hne rfl
      · exact absurd (nthCutEdge_val_lt C (by omega) hpos hj) (not_lt.mpr hle)

/-- Every arc `cutArc (cutEdges c) _ i` is monochromatic in `c`: every vertex in it has the same
color as its right endpoint `nthCutEdge (cutEdges c) _ (i + 1)`. -/
theorem cutArc_monochromatic (c : Coloring n) (h2 : 2 ≤ (cutEdges c).card)
    {i : ℕ} (hi : i < (cutEdges c).card) {v : ZMod n}
    (hv : v ∈ cutArc (cutEdges c) (by omega) i) :
    c v = c (nthCutEdge (cutEdges c) (by omega) (i + 1)) := by
  set C := cutEdges c
  set e₁ := nthCutEdge C (by omega) i
  set e₂ := nthCutEdge C (by omega) (i + 1)
  have hdist : ∀ d : ℕ, ∀ w : ZMod n,
      w ∈ cutArc C (by omega) i → (e₂ - w).val = d → c w = c e₂ := by
    intro d
    induction d with
    | zero =>
      intro w _ hd
      have : e₂ - w = 0 := (ZMod.val_eq_zero _).mp hd
      have : w = e₂ := (sub_eq_zero.mp this).symm
      rw [this]
    | succ d ih =>
      intro w hw hd
      have hne : w ≠ e₂ := by
        intro heq; subst heq; simp at hd
      have hnotC : w ∉ C := not_mem_cutEdges_of_mem_cutArc C h2 hi hw hne
      have hcw : c w = c (w + 1) := by
        by_contra hdiff
        exact hnotC ((mem_cutEdges_iff c w).mpr hdiff)
      have hne12 : e₁ ≠ e₂ := nthCutEdge_ne_succ C h2 i
      have hne_w : w ≠ e₁ := by
        intro heq
        subst heq
        have := (mem_cwArc_iff e₁ e₂ e₁).mp hw
        simp at this
      have hw1_mem : w + 1 ∈ cutArc C (by omega) i := by
        have hbd := cwArc_boundary_iff hne12 w
        have hnotbd : ¬(w = e₁ ∨ w = e₂) := by tauto
        have hiff := hbd.not.mpr hnotbd
        by_contra hnot
        exact hiff ⟨fun _ ↦ hnot, fun _ ↦ hw⟩
      have hd1 : (e₂ - (w + 1)).val = d := by
        have hn2 : 2 ≤ n := by
          have : C.card ≤ n := by
            calc C.card ≤ (Finset.univ : Finset (ZMod n)).card := Finset.card_le_univ C
              _ = n := by rw [Finset.card_univ, ZMod.card]
          omega
        have h1val : (1 : ZMod n).val = 1 := by
          simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using ZMod.val_one'' (by omega : n ≠ 1)
        have hsum : (e₂ - (w + 1)) + 1 = e₂ - w := by ring
        have hval := ZMod.val_add (e₂ - (w + 1)) 1
        rw [hsum, hd, h1val] at hval
        have hlt : (e₂ - (w + 1)).val < n := ZMod.val_lt _
        by_cases hlt1 : (e₂ - (w + 1)).val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt1] at hval; omega
        · have heq : (e₂ - (w + 1)).val + 1 = n := by omega
          rw [heq, Nat.mod_self] at hval; omega
      rw [hcw, ih (w + 1) hw1_mem hd1]
  exact hdist (e₂ - v).val v hv rfl

/-- Consecutive arcs `cutArc (cutEdges c) _ i` and `cutArc (cutEdges c) _ (i + 1)` have opposite
colors. -/
theorem cutArc_color_alternating (c : Coloring n) (h2 : 2 ≤ (cutEdges c).card) (i : ℕ) :
    c (nthCutEdge (cutEdges c) (by omega) (i + 2)) =
      !c (nthCutEdge (cutEdges c) (by omega) (i + 1)) := by
  set C := cutEdges c
  have hpos : 0 < C.card := by omega
  have he_mem : nthCutEdge C hpos (i + 1) ∈ C := nthCutEdge_mem C hpos (i + 1)
  have hdiff : c (nthCutEdge C hpos (i + 1)) ≠ c (nthCutEdge C hpos (i + 1) + 1) :=
    (mem_cutEdges_iff c _).mp he_mem
  have hne : nthCutEdge C hpos (i + 1) ≠ nthCutEdge C hpos (i + 2) :=
    nthCutEdge_ne_succ C h2 (i + 1)
  have hmem_next : nthCutEdge C hpos (i + 1) + 1 ∈ cutArc C hpos ((i + 1) % C.card) := by
    have heq1 : nthCutEdge C hpos ((i + 1) % C.card) = nthCutEdge C hpos (i + 1) := by
      simp [nthCutEdge]
    have heq2 : nthCutEdge C hpos ((i + 1) % C.card + 1) = nthCutEdge C hpos (i + 2) := by
      simp only [nthCutEdge]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    unfold cutArc
    rw [heq1, heq2, mem_cwArc_iff]
    have hn2 : 2 ≤ n := by
      have : C.card ≤ n := by
        calc C.card ≤ (Finset.univ : Finset (ZMod n)).card := Finset.card_le_univ C
          _ = n := by rw [Finset.card_univ, ZMod.card]
      omega
    have h1val : (1 : ZMod n).val = 1 := by
      simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using ZMod.val_one'' (by omega : n ≠ 1)
    have hsub : nthCutEdge C hpos (i + 1) + 1 - nthCutEdge C hpos (i + 1) = (1 : ZMod n) := by
      ring
    rw [hsub, h1val]
    have hpos_d : 0 < (nthCutEdge C hpos (i + 2) - nthCutEdge C hpos (i + 1)).val :=
      Nat.pos_of_ne_zero fun h0 ↦ hne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).symm
    exact ⟨Nat.zero_lt_one, hpos_d⟩
  have hmono := cutArc_monochromatic c h2 (Nat.mod_lt (i + 1) hpos) hmem_next
  have heq2 : nthCutEdge C hpos ((i + 1) % C.card + 1) = nthCutEdge C hpos (i + 2) := by
    simp only [nthCutEdge]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [heq2] at hmono
  rw [← hmono]
  cases h1 : c (nthCutEdge C hpos (i + 1)) <;>
    cases h2' : c (nthCutEdge C hpos (i + 1) + 1) <;> simp_all

/-- Alternating arc color formula by parity of the arc index. -/
theorem cutArc_color_eq (c : Coloring n) (h2 : 2 ≤ (cutEdges c).card) (i : ℕ) :
    c (nthCutEdge (cutEdges c) (by omega) (i + 1)) =
      if Even i then c (nthCutEdge (cutEdges c) (by omega) 1)
      else !c (nthCutEdge (cutEdges c) (by omega) 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [cutArc_color_alternating c h2 i, ih]
    by_cases hev : Even i
    · have hnot : ¬Even (i + 1) := Nat.not_even_iff_odd.mpr hev.add_one
      simp [hev, hnot]
    · have hodd : Odd i := Nat.not_even_iff_odd.mp hev
      have hev1 : Even (i + 1) := hodd.add_one
      simp [hev, hev1]

/-! ### Deterministic rebalancing step and procedure -/

/-- The canonical coloring of `C` oriented so that red (`true`) is at least as frequent as blue. -/
def majorityRedColoring (C : Finset (ZMod n)) : Coloring n :=
  let c := coloringOfCutSet C false
  if blueCount c ≤ redCount c then c else flipColoring c

theorem cutEdges_majorityRedColoring {C : Finset (ZMod n)} (hC : IsValidCutSet C) :
    cutEdges (majorityRedColoring C) = C := by
  unfold majorityRedColoring
  dsimp only
  split_ifs
  · exact cutEdges_coloringOfCutSet hC false
  · rw [cutEdges_flipColoring, cutEdges_coloringOfCutSet hC false]

theorem blueCount_le_redCount_majorityRedColoring (C : Finset (ZMod n)) :
    blueCount (majorityRedColoring C) ≤ redCount (majorityRedColoring C) := by
  unfold majorityRedColoring
  dsimp only
  split_ifs with h
  · exact h
  · rw [blueCount_flipColoring, redCount_flipColoring]; omega

theorem lessCount_majorityRedColoring (C : Finset (ZMod n)) :
    lessCount (majorityRedColoring C) = lessCut C := by
  rw [lessCut_eq_lessCount]
  unfold majorityRedColoring
  dsimp only
  split_ifs
  · rfl
  · exact lessCount_flipColoring _

/-- Set of arc indices `i < C.card` whose arc is colored red in `majorityRedColoring C`. -/
def redArcIndices (C : Finset (ZMod n)) (hpos : 0 < C.card) : Finset ℕ :=
  (Finset.range C.card).filter fun i ↦
    majorityRedColoring C (nthCutEdge C hpos (i + 1)) = true

theorem card_redArcIndices {C : Finset (ZMod n)} (hC : IsValidCutSet C) (h2 : 2 ≤ C.card) :
    (redArcIndices C (by omega)).card = C.card / 2 := by
  rcases (isValidCutSet_iff C).mp hC with ⟨m, hm⟩
  have hpos : 0 < C.card := by omega
  set c := majorityRedColoring C
  have hcut : cutEdges c = C := cutEdges_majorityRedColoring hC
  have h2' : 2 ≤ (cutEdges c).card := hcut.symm ▸ h2
  have hcol : ∀ i, majorityRedColoring C (nthCutEdge C hpos (i + 1)) =
      if Even i then majorityRedColoring C (nthCutEdge C hpos 1)
      else !majorityRedColoring C (nthCutEdge C hpos 1) := by
    intro i
    have := cutArc_color_eq c h2' i
    simpa only [hcut] using this
  have hhalf : C.card / 2 = m := by omega
  rw [hhalf]
  cases hc1 : majorityRedColoring C (nthCutEdge C hpos 1)
  · -- odd indices are red
    have hbij : (redArcIndices C hpos).card = (Finset.range m).card := by
      refine Finset.card_bij (fun i _ ↦ i / 2) ?_ ?_ ?_
      · intro i hi
        simp only [redArcIndices, Finset.mem_filter, Finset.mem_range] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [redArcIndices, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
        have h1 := hi₁.2; rw [hcol i₁, hc1] at h1
        have h2' := hi₂.2; rw [hcol i₂, hc1] at h2'
        have hodd1 : ¬Even i₁ := fun h ↦ by simp [h] at h1
        have hodd2 : ¬Even i₂ := fun h ↦ by simp [h] at h2'
        rcases Nat.not_even_iff_odd.mp hodd1 with ⟨k₁, rfl⟩
        rcases Nat.not_even_iff_odd.mp hodd2 with ⟨k₂, rfl⟩
        omega
      · intro t ht
        rw [Finset.mem_range] at ht
        refine ⟨2 * t + 1, ?_, by omega⟩
        simp only [redArcIndices, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [hcol (2 * t + 1), hc1]
        have hnot : ¬Even (2 * t + 1) := Nat.not_even_iff_odd.mpr ⟨t, rfl⟩
        simp [hnot]
    rw [hbij, Finset.card_range]
  · -- even indices are red
    have hbij : (redArcIndices C hpos).card = (Finset.range m).card := by
      refine Finset.card_bij (fun i _ ↦ i / 2) ?_ ?_ ?_
      · intro i hi
        simp only [redArcIndices, Finset.mem_filter, Finset.mem_range] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [redArcIndices, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
        have h1 := hi₁.2; rw [hcol i₁, hc1] at h1
        have h2' := hi₂.2; rw [hcol i₂, hc1] at h2'
        have hev1 : Even i₁ := by by_contra h; simp [h] at h1
        have hev2 : Even i₂ := by by_contra h; simp [h] at h2'
        rcases hev1 with ⟨k₁, rfl⟩
        rcases hev2 with ⟨k₂, rfl⟩
        omega
      · intro t ht
        rw [Finset.mem_range] at ht
        refine ⟨2 * t, ?_, by omega⟩
        simp only [redArcIndices, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [hcol (2 * t), hc1]
        have hev : Even (2 * t) := ⟨t, by omega⟩
        simp [hev]
    rw [hbij, Finset.card_range]

theorem sum_redArcIndices_card {C : Finset (ZMod n)} (hC : IsValidCutSet C) (h2 : 2 ≤ C.card) :
    ∑ i ∈ redArcIndices C (by omega), (cutArc C (by omega) i).card =
      redCount (majorityRedColoring C) := by
  have hpos : 0 < C.card := by omega
  set c := majorityRedColoring C
  have hcut : cutEdges c = C := cutEdges_majorityRedColoring hC
  have h2' : 2 ≤ (cutEdges c).card := hcut.symm ▸ h2
  have hunion : (redArcIndices C hpos).biUnion (cutArc C hpos) =
      Finset.univ.filter (fun v : ZMod n ↦ c v = true) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, hv⟩
      simp only [redArcIndices, Finset.mem_filter, Finset.mem_range] at hi
      have hmono := cutArc_monochromatic c h2' (hcut.symm ▸ hi.1) (by simpa [hcut] using hv)
      have hmono' : c v = c (nthCutEdge C hpos (i + 1)) := by simpa [hcut] using hmono
      rw [hmono']
      exact hi.2
    · intro hcv
      have hv_all : v ∈ (Finset.range C.card).biUnion (cutArc C hpos) := by
        rw [cutArc_biUnion_eq_univ C h2]; exact Finset.mem_univ v
      rcases Finset.mem_biUnion.mp hv_all with ⟨i, hi, hv⟩
      rw [Finset.mem_range] at hi
      have hmono := cutArc_monochromatic c h2' (hcut.symm ▸ hi) (by simpa [hcut] using hv)
      refine ⟨i, ?_, hv⟩
      simp only [redArcIndices, Finset.mem_filter, Finset.mem_range]
      refine ⟨hi, ?_⟩
      have hmono' : c v = c (nthCutEdge C hpos (i + 1)) := by simpa [hcut] using hmono
      change c (nthCutEdge C hpos (i + 1)) = true
      rw [← hmono', hcv]
  rw [← Finset.card_biUnion]
  · rw [hunion, redCount_eq_card]
  · intro i hi j hj hij
    exact cutArc_pairwiseDisjoint C h2
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hi).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1) hij

/-- Deterministically select the smallest-cardinality red arc index (breaking ties by smallest
index). -/
def minRedArcIndex (C : Finset (ZMod n)) (hpos : 0 < C.card) : ℕ :=
  let idxs := (redArcIndices C hpos).sort (· ≤ ·)
  idxs.foldl (fun best i ↦
    if (cutArc C hpos i).card < (cutArc C hpos best).card then i else best)
    (idxs.headD 0)

private lemma foldl_min_spec {f : ℕ → ℕ} :
    ∀ (l : List ℕ) (acc : ℕ),
      (l.foldl (fun best i ↦ if f i < f best then i else best) acc = acc ∨
        l.foldl (fun best i ↦ if f i < f best then i else best) acc ∈ l) ∧
      f (l.foldl (fun best i ↦ if f i < f best then i else best) acc) ≤ f acc ∧
      ∀ x ∈ l, f (l.foldl (fun best i ↦ if f i < f best then i else best) acc) ≤ f x := by
  intro l
  induction l with
  | nil =>
    intro acc
    exact ⟨Or.inl rfl, le_rfl, fun _ h ↦ absurd h (List.not_mem_nil)⟩
  | cons a t ih =>
    intro acc
    simp only [List.foldl_cons]
    set acc' := if f a < f acc then a else acc
    obtain ⟨hmem, hle_acc', hle_t⟩ := ih acc'
    have hacc'_le_acc : f acc' ≤ f acc := by
      dsimp only [acc']; split_ifs with h <;> omega
    have hacc'_le_a : f acc' ≤ f a := by
      dsimp only [acc']; split_ifs with h <;> omega
    refine ⟨?_, le_trans hle_acc' hacc'_le_acc, ?_⟩
    · rcases hmem with h | h
      · rw [h]
        dsimp only [acc']
        split_ifs
        · exact Or.inr List.mem_cons_self
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem a h)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans hle_acc' hacc'_le_a
      · exact hle_t x hx'

theorem minRedArcIndex_mem {C : Finset (ZMod n)} (hC : IsValidCutSet C) (h2 : 2 ≤ C.card) :
    minRedArcIndex C (by omega) ∈ redArcIndices C (by omega) := by
  have hpos : 0 < C.card := by omega
  have hcard : 0 < (redArcIndices C hpos).card := by
    rw [card_redArcIndices hC h2]; omega
  set l := (redArcIndices C hpos).sort (· ≤ ·) with hl_def
  have hl_ne : l ≠ [] := by
    intro hnil
    have hlen : l.length = (redArcIndices C hpos).card := Finset.length_sort (· ≤ ·)
    rw [hnil] at hlen
    simp at hlen
    omega
  cases hl : l with
  | nil => exact absurd hl hl_ne
  | cons a t =>
    unfold minRedArcIndex
    dsimp only
    rw [← hl_def, hl, List.headD_cons]
    have hspec := foldl_min_spec (f := fun i ↦ (cutArc C hpos i).card) (a :: t) a
    have hmem_l : (a :: t).foldl
        (fun best i ↦ if (cutArc C hpos i).card < (cutArc C hpos best).card then i else best)
        a ∈ a :: t := by
      rcases hspec.1 with h | h
      · rw [h]; exact List.mem_cons_self
      · exact h
    have hmem_sort : (a :: t).foldl
        (fun best i ↦ if (cutArc C hpos i).card < (cutArc C hpos best).card then i else best)
        a ∈ (redArcIndices C hpos).sort (· ≤ ·) := by
      rw [← hl_def, hl]; exact hmem_l
    exact (Finset.mem_sort (· ≤ ·)).mp hmem_sort

theorem minRedArcIndex_le {C : Finset (ZMod n)} (h2 : 2 ≤ C.card)
    {i : ℕ} (hi : i ∈ redArcIndices C (by omega)) :
    (cutArc C (by omega) (minRedArcIndex C (by omega))).card ≤
      (cutArc C (by omega) i).card := by
  have hpos : 0 < C.card := by omega
  unfold minRedArcIndex
  dsimp only
  have hspec := foldl_min_spec (f := fun j ↦ (cutArc C hpos j).card)
    ((redArcIndices C hpos).sort (· ≤ ·)) (((redArcIndices C hpos).sort (· ≤ ·)).headD 0)
  exact hspec.2.2 i ((Finset.mem_sort (· ≤ ·)).mpr hi)

theorem card_minRedArc_mul_le {C : Finset (ZMod n)} (hC : IsValidCutSet C) (h2 : 2 ≤ C.card) :
    (C.card / 2) * (cutArc C (by omega) (minRedArcIndex C (by omega))).card ≤
      redCount (majorityRedColoring C) := by
  have hpos : 0 < C.card := by omega
  calc (C.card / 2) * (cutArc C hpos (minRedArcIndex C hpos)).card
      = (redArcIndices C hpos).card * (cutArc C hpos (minRedArcIndex C hpos)).card := by
        rw [card_redArcIndices hC h2]
    _ = ∑ _i ∈ redArcIndices C hpos, (cutArc C hpos (minRedArcIndex C hpos)).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ redArcIndices C hpos, (cutArc C hpos i).card :=
        Finset.sum_le_sum fun i hi ↦ minRedArcIndex_le h2 hi
    _ = redCount (majorityRedColoring C) := sum_redArcIndices_card hC h2

/-- One deterministic step of global rebalancing: remove the two cut-edges bounding the
selected smallest red arc. -/
def rebalanceStep (C : Finset (ZMod n)) : Finset (ZMod n) :=
  if h : 2 ≤ C.card then
    let i := minRedArcIndex C (by omega)
    C \ {nthCutEdge C (by omega) i, nthCutEdge C (by omega) (i + 1)}
  else C

theorem rebalanceStep_subset (C : Finset (ZMod n)) : rebalanceStep C ⊆ C := by
  unfold rebalanceStep
  split_ifs
  · exact Finset.sdiff_subset
  · exact Finset.Subset.rfl

theorem card_rebalanceStep {C : Finset (ZMod n)} (h2 : 2 ≤ C.card) :
    (rebalanceStep C).card = C.card - 2 := by
  unfold rebalanceStep
  simp only [h2, ↓reduceDIte]
  set i := minRedArcIndex C (by omega)
  have he1 : nthCutEdge C (by omega) i ∈ C := nthCutEdge_mem C (by omega) i
  have he2 : nthCutEdge C (by omega) (i + 1) ∈ C := nthCutEdge_mem C (by omega) (i + 1)
  have hne : nthCutEdge C (by omega) i ≠ nthCutEdge C (by omega) (i + 1) :=
    nthCutEdge_ne_succ C h2 i
  have hsub : {nthCutEdge C (by omega) i, nthCutEdge C (by omega) (i + 1)} ⊆ C := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hne]

theorem isValidCutSet_rebalanceStep {C : Finset (ZMod n)} (hC : IsValidCutSet C)
    (h2 : 2 ≤ C.card) : IsValidCutSet (rebalanceStep C) := by
  rw [isValidCutSet_iff, card_rebalanceStep h2]
  rcases (isValidCutSet_iff C).mp hC with ⟨m, hm⟩
  exact ⟨m - 1, by omega⟩

/-- Key invariant preservation for one rebalancing step (`main.tex:334-349`):
if $|C| = 2j$ with $j \ge 2$ and $\mathrm{less}(C) \ge n/2 - n/(2j)$, then
$\mathrm{less}(\mathrm{rebalanceStep}(C)) \ge n/2 - n/(2j - 2)$. -/
theorem lessCut_rebalanceStep_ge {C : Finset (ZMod n)} (hC : IsValidCutSet C)
    {j : ℕ} (hj : 2 ≤ j) (hcard : C.card = 2 * j)
    (hinv : (n : ℝ) / 2 - (n : ℝ) / (2 * (j : ℝ)) ≤ (lessCut C : ℝ)) :
    (n : ℝ) / 2 - (n : ℝ) / (2 * ((j - 1 : ℕ) : ℝ)) ≤ (lessCut (rebalanceStep C) : ℝ) := by
  have h2 : 2 ≤ C.card := by omega
  have hpos : 0 < C.card := by omega
  set c := majorityRedColoring C
  set i := minRedArcIndex C hpos
  set A := cutArc C hpos i
  set c' := flipSet c A
  have hcut_c : cutEdges c = C := cutEdges_majorityRedColoring hC
  have hne : nthCutEdge C hpos i ≠ nthCutEdge C hpos (i + 1) := nthCutEdge_ne_succ C h2 i
  have hcut_c' : cutEdges c' = rebalanceStep C := by
    have hsym := cutEdges_flipSet_cwArc c hne
    rw [hcut_c] at hsym
    have he1 : nthCutEdge C hpos i ∈ C := nthCutEdge_mem C hpos i
    have he2 : nthCutEdge C hpos (i + 1) ∈ C := nthCutEdge_mem C hpos (i + 1)
    change cutEdges (flipSet c (cwArc (nthCutEdge C hpos i) (nthCutEdge C hpos (i + 1)))) = _
    rw [hsym]
    unfold rebalanceStep
    simp only [h2, ↓reduceDIte]
    ext e
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨heC, hnot⟩ | ⟨hmem, hnotC⟩)
      · exact ⟨heC, hnot⟩
      · rcases hmem with rfl | rfl <;> exact absurd (by assumption) hnotC
    · rintro ⟨heC, hnot⟩
      exact Or.inl ⟨heC, hnot⟩
  have hless_eq : lessCut (rebalanceStep C) = lessCount c' := by
    rw [← hcut_c', lessCount_eq_lessCut]
  -- Every vertex in A is colored red in c, so flipping A increases blueCount by A.card.
  have hA_red : ∀ v ∈ A, c v = true := by
    intro v hv
    have hi_mem := minRedArcIndex_mem hC h2
    simp only [redArcIndices, Finset.mem_filter, Finset.mem_range] at hi_mem
    have h2' : 2 ≤ (cutEdges c).card := hcut_c.symm ▸ h2
    have hi_lt : i < (cutEdges c).card := hcut_c.symm ▸ hi_mem.1
    have hmono := cutArc_monochromatic c h2' hi_lt (by simpa [hcut_c] using hv)
    have hmono' : c v = c (nthCutEdge C hpos (i + 1)) := by simpa [hcut_c] using hmono
    rw [hmono']
    exact hi_mem.2
  have hblue_c' : blueCount c' = blueCount c + A.card := by
    have hdisj : Disjoint (Finset.univ.filter fun v : ZMod n ↦ c v = false) A := by
      rw [Finset.disjoint_left]
      intro v hv hvA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have := hA_red v hvA
      simp [hv] at this
    have hunion : (Finset.univ.filter fun v : ZMod n ↦ c' v = false) =
        (Finset.univ.filter fun v : ZMod n ↦ c v = false) ∪ A := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, c',
        flipSet_apply]
      by_cases hvA : v ∈ A
      · simp [hvA, hA_red v hvA]
      · simp [hvA]
    rw [blueCount_eq_card, blueCount_eq_card, hunion, Finset.card_union_of_disjoint hdisj]
  have hblue_eq_less : blueCount c = lessCut C := by
    rw [← lessCount_majorityRedColoring C, lessCount_eq_min]
    exact (min_eq_right (blueCount_le_redCount_majorityRedColoring C)).symm
  have hred_c : redCount c + lessCut C = n := by
    rw [← hblue_eq_less, redCount_add_blueCount]
  have hred_c' : redCount c' + blueCount c' = n := redCount_add_blueCount c'
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
  have hj1_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
  -- Upper bound on A.card: j * A.card ≤ redCount c ≤ n/2 + n/(2j)
  have hmul_le : (j : ℝ) * (A.card : ℝ) ≤ (redCount c : ℝ) := by
    have hnat := card_minRedArc_mul_le hC h2
    have hdiv : C.card / 2 = j := by omega
    rw [hdiv] at hnat
    exact_mod_cast hnat
  have hred_le : (redCount c : ℝ) ≤ (n : ℝ) / 2 + (n : ℝ) / (2 * (j : ℝ)) := by
    have hsum_r : (redCount c : ℝ) + (lessCut C : ℝ) = (n : ℝ) := by exact_mod_cast hred_c
    linarith
  have hd_le : (A.card : ℝ) ≤ (n : ℝ) / (2 * (j : ℝ)) + (n : ℝ) / (2 * (j : ℝ) ^ 2) := by
    have h1 : (j : ℝ) * (A.card : ℝ) ≤
        (j : ℝ) * ((n : ℝ) / (2 * (j : ℝ)) + (n : ℝ) / (2 * (j : ℝ) ^ 2)) := by
      calc (j : ℝ) * (A.card : ℝ) ≤ (redCount c : ℝ) := hmul_le
        _ ≤ (n : ℝ) / 2 + (n : ℝ) / (2 * (j : ℝ)) := hred_le
        _ = (j : ℝ) * ((n : ℝ) / (2 * (j : ℝ)) + (n : ℝ) / (2 * (j : ℝ) ^ 2)) := by
          field_simp
    exact le_of_mul_le_mul_left h1 hj_pos
  have hless_le_half : (lessCut C : ℝ) ≤ (n : ℝ) / 2 := by
    have h2l : 2 * lessCut C ≤ n := by
      rw [← lessCount_majorityRedColoring C]
      exact two_mul_lessCount_le c
    have : (2 : ℝ) * (lessCut C : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2l
    linarith
  have hfrac_mono : (n : ℝ) / (2 * (j : ℝ)) ≤ (n : ℝ) / (2 * ((j - 1 : ℕ) : ℝ)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [hj1_cast]
    linarith
  have hfrac_alg : (n : ℝ) / (2 * (j : ℝ)) + (n : ℝ) / (2 * (j : ℝ) ^ 2) ≤
      (n : ℝ) / (2 * ((j - 1 : ℕ) : ℝ)) := by
    rw [hj1_cast]
    have hjm1 : (0 : ℝ) < (j : ℝ) - 1 := by linarith [hj1_cast]
    have hdiff : (n : ℝ) / (2 * ((j : ℝ) - 1)) -
        ((n : ℝ) / (2 * (j : ℝ)) + (n : ℝ) / (2 * (j : ℝ) ^ 2)) =
        (n : ℝ) / (2 * ((j : ℝ) - 1) * (j : ℝ) ^ 2) := by
      field_simp
      ring
    have hnonneg : (0 : ℝ) ≤ (n : ℝ) / (2 * ((j : ℝ) - 1) * (j : ℝ) ^ 2) := by positivity
    linarith
  rw [hless_eq, lessCount_eq_min]
  push_cast
  apply le_min
  · -- Case where redCount c' is the minimum
    have hred_eq : (redCount c' : ℝ) = (n : ℝ) - (lessCut C : ℝ) - (A.card : ℝ) := by
      have h1 : (redCount c' : ℝ) + (blueCount c' : ℝ) = (n : ℝ) := by exact_mod_cast hred_c'
      have h2' : (blueCount c' : ℝ) = (lessCut C : ℝ) + (A.card : ℝ) := by
        rw [hblue_c', hblue_eq_less]; push_cast; rfl
      linarith
    linarith
  · -- Case where blueCount c' is the minimum
    have h2' : (blueCount c' : ℝ) = (lessCut C : ℝ) + (A.card : ℝ) := by
      rw [hblue_c', hblue_eq_less]; push_cast; rfl
    have hAnonneg : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
    linarith

/-- Deterministic global rebalancing procedure: iteratively applies `rebalanceStep` until at most
`2 * k` cut-edges remain. -/
def globalRebalance (k : ℕ) (C : Finset (ZMod n)) : Finset (ZMod n) :=
  if _h : 2 * k < C.card ∧ 2 ≤ C.card then
    globalRebalance k (rebalanceStep C)
  else C
termination_by C.card
decreasing_by
  rw [card_rebalanceStep (by omega)]
  omega

theorem globalRebalance_subset (k : ℕ) (C : Finset (ZMod n)) :
    globalRebalance k C ⊆ C := by
  unfold globalRebalance
  split_ifs with h
  · exact (globalRebalance_subset k (rebalanceStep C)).trans (rebalanceStep_subset C)
  · exact Finset.Subset.rfl
termination_by C.card
decreasing_by
  rw [card_rebalanceStep h.2]
  omega

private theorem globalRebalance_spec_aux (k : ℕ) (hk : 1 ≤ k) :
    ∀ (m : ℕ) (C : Finset (ZMod n)),
      IsValidCutSet C → C.card = 2 * m →
      (k ≤ m → (n : ℝ) / 2 - (n : ℝ) / (2 * (m : ℝ)) ≤ (lessCut C : ℝ)) →
      globalRebalance k C ⊆ C ∧
        IsValidCutSet (globalRebalance k C) ∧
        (globalRebalance k C).card = min (2 * k) C.card ∧
        (k ≤ m → (n : ℝ) / 2 - (n : ℝ) / (2 * (k : ℝ)) ≤ (lessCut (globalRebalance k C) : ℝ)) := by
  intro m
  induction m with
  | zero =>
    intro C hC hcard _
    have h0 : ¬(2 * k < C.card ∧ 2 ≤ C.card) := by omega
    unfold globalRebalance
    simp only [h0, ↓reduceDIte]
    refine ⟨Finset.Subset.rfl, hC, by omega, fun hkm ↦ by omega⟩
  | succ m ih =>
    intro C hC hcard hinv
    by_cases hgt : k < m + 1
    · have hcond : 2 * k < C.card ∧ 2 ≤ C.card := by omega
      have hm2 : 2 ≤ m + 1 := by omega
      have hC' : IsValidCutSet (rebalanceStep C) := isValidCutSet_rebalanceStep hC hcond.2
      have hcard' : (rebalanceStep C).card = 2 * m := by
        rw [card_rebalanceStep hcond.2]; omega
      have hinv' : k ≤ m → (n : ℝ) / 2 - (n : ℝ) / (2 * (m : ℝ)) ≤
          (lessCut (rebalanceStep C) : ℝ) := fun _ ↦ by
        have hstep := lessCut_rebalanceStep_ge hC hm2 hcard (hinv (by omega))
        simpa only [Nat.add_sub_cancel] using hstep
      obtain ⟨hsub, hval, hsz, hless⟩ := ih (rebalanceStep C) hC' hcard' hinv'
      unfold globalRebalance
      simp only [hcond.1, hcond.2, and_self, ↓reduceDIte]
      refine ⟨hsub.trans (rebalanceStep_subset C), hval, ?_, fun _ ↦ hless (by omega)⟩
      rw [hsz, hcard', hcard]
      omega
    · have hcond : ¬(2 * k < C.card ∧ 2 ≤ C.card) := by omega
      unfold globalRebalance
      simp only [hcond, ↓reduceDIte]
      refine ⟨Finset.Subset.rfl, hC, by omega, fun hkm ↦ ?_⟩
      have heq : m + 1 = k := by omega
      rw [heq] at hinv
      exact hinv le_rfl

/-- **Lemma `lem:rebalancing`** (Global rebalancing procedure, `main.tex:244-247, 327-350`):
for any valid $1$-balanced set of cut-edges $\mathcal{C}$ (on a cycle with even $n$ nodes) and any
integer $k \ge 1$, the deterministic procedure `globalRebalance k C` computes a valid subset
$\mathcal{C}_{2k} \subseteq \mathcal{C}$ of size $\min\{2k, |\mathcal{C}|\}$ that is
$(1 + 1/k)$-balanced. -/
theorem lem_rebalancing (hn : Even n) {k : ℕ} (hk : 1 ≤ k)
    {C : Finset (ZMod n)} (hC : IsValidCutSet C) (hbal : IsBalancedCut 1 C) :
    globalRebalance k C ⊆ C ∧
      IsValidCutSet (globalRebalance k C) ∧
      (globalRebalance k C).card = min (2 * k) C.card ∧
      IsBalancedCut (1 + 1 / (k : ℝ)) (globalRebalance k C) := by
  rcases (isValidCutSet_iff C).mp hC with ⟨m, hm⟩
  have hcard : C.card = 2 * m := by omega
  have hlessC : (lessCut C : ℝ) = (n : ℝ) / 2 := by
    have h1 := lessCount_of_isBalanced_one hn ((isBalancedCut_iff_isBalanced 1 C).mp hbal)
    rcases hn with ⟨r, hr⟩
    have hdiv : n / 2 = r := by omega
    rw [lessCut_eq_lessCount, h1, hdiv, hr]
    push_cast
    ring
  have hinv : k ≤ m → (n : ℝ) / 2 - (n : ℝ) / (2 * (m : ℝ)) ≤ (lessCut C : ℝ) := fun _ ↦ by
    rw [hlessC]
    have hnonneg : (0 : ℝ) ≤ (n : ℝ) / (2 * (m : ℝ)) := by positivity
    linarith
  obtain ⟨hsub, hval, hsz, hless⟩ :=
    globalRebalance_spec_aux k hk m C hC hcard hinv
  refine ⟨hsub, hval, hsz, ?_⟩
  rw [isBalancedCut_iff_lessCut]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hrhs : (n : ℝ) - (1 + 1 / (k : ℝ)) * ((n : ℝ) / 2) =
      (n : ℝ) / 2 - (n : ℝ) / (2 * (k : ℝ)) := by
    field_simp
    ring
  rw [hrhs]
  by_cases hkm : k ≤ m
  · exact hless hkm
  · have hcond : ¬(2 * k < C.card ∧ 2 ≤ C.card) := by omega
    unfold globalRebalance
    simp only [hcond, ↓reduceDIte]
    rw [hlessC]
    have hnonneg : (0 : ℝ) ≤ (n : ℝ) / (2 * (k : ℝ)) := by positivity
    linarith

/-- Deterministic coloring-level global rebalancing: returns a coloring whose cut-edges are
`globalRebalance k (cutEdges c)`. -/
def rebalanceColoring (k : ℕ) (c : Coloring n) : Coloring n :=
  coloringOfCutSet (globalRebalance k (cutEdges c)) false

theorem rebalanceColoring_spec (hn : Even n) {k : ℕ} (hk : 1 ≤ k)
    {c : Coloring n} (hbal : IsBalanced 1 c) :
    cutEdges (rebalanceColoring k c) = globalRebalance k (cutEdges c) ∧
      cutEdges (rebalanceColoring k c) ⊆ cutEdges c ∧
      (cutEdges (rebalanceColoring k c)).card = min (2 * k) (cutEdges c).card ∧
      IsBalanced (1 + 1 / (k : ℝ)) (rebalanceColoring k c) := by
  have hbalC : IsBalancedCut 1 (cutEdges c) := (isBalanced_iff_isBalancedCut 1 c).mp hbal
  obtain ⟨hsub, hval, hsz, hbal'⟩ := lem_rebalancing hn hk (cutEdges_even c) hbalC
  have hcut : cutEdges (rebalanceColoring k c) = globalRebalance k (cutEdges c) :=
    cutEdges_coloringOfCutSet hval false
  refine ⟨hcut, hcut ▸ hsub, hcut ▸ hsz, ?_⟩
  exact (isBalanced_iff_isBalancedCut _ _).mpr (hcut ▸ hbal')

end ArcDecomposition

end Papers.arxiv_2602_10337

end
