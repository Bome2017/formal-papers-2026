module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Yamano, Tetsuo Shibuya, "Improved
   Approximation Ratios for the Shortest Common Superstring Problem with Reverse Complements",
   arXiv:2601.15814, https://arxiv.org/abs/2601.15814, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2026.15. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15814.CycleCover
public import Papers.arxiv_2601_15814.OverlapRotation

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Cycle Periodicity and Inequivalence (`arXiv:2601.15814`)

Cycle-level periodicity, rotation equivalence, cycle merging, and inequivalence lemmas for
Section 2.2 of Ryosuke Yamano and Tetsuo Shibuya, *"Improved Approximation Ratios for the Shortest
Common Superstring Problem with Reverse Complements"* (`arXiv:2601.15814`, `main.tex`
lines 316–361).

## Main definitions

* `OccursInSemiInf`: occurrence of a finite string at a given offset in a semi-infinite string.

## Main results

* `exists_cycle_of_occurs_in_repeat`: any substring-free set of strings occurring in `u^∞`
  admits a cycle of weight at most `|u|`.
* `optimalCycle_factor_and_period`: Lemma 3 (Blum et al., `main.tex` lines 316–325).
* `cycleMerge_rotate_equiv`: Lemma 4 (`lm:rotation of cycle are equivalent`, `main.tex`
  lines 327–336).
* `equivalent_cycles_merge_le`, `equivalent_cycles_merge_eq`: Lemma 5
  (`lm:equivalent cycle mergable`, `main.tex` lines 338–346).
* `optimalCycleCover_cycles_inequiv`: Lemma 6 (`lm:cycles are inequivalent`, `main.tex`
  lines 350–361).
-/

namespace Papers.arxiv_2601_15814

public section

variable {α : Type*} [DecidableEq α]

/-! ### Cycle occurrences in periodic semi-infinite words -/

/-- A finite string `s` occurs at offset `r` in a semi-infinite string `σ`. -/
def OccursInSemiInf (s : List α) (σ : ℕ → α) (r : ℕ) : Prop :=
  ∀ i (hi : i < s.length), s[i] = σ (r + i)

omit [DecidableEq α] in
theorem occursInSemiInf_iff {s : List α} {σ : ℕ → α} {r : ℕ} :
    OccursInSemiInf s σ r ↔ ∀ i (hi : i < s.length), s[i] = σ (r + i) :=
  Iff.rfl

/-- Distance bound between two substring-free strings occurring at `r₁ < r₂` in `σ`. -/
theorem dist_le_sub_of_occursInSemiInf {s₁ s₂ : List α} {σ : ℕ → α} {r₁ r₂ : ℕ}
    (h₁ : OccursInSemiInf s₁ σ r₁) (h₂ : OccursInSemiInf s₂ σ r₂)
    (hlt : r₁ < r₂) (hn21 : ¬ s₂ <:+: s₁) :
    dist s₁ s₂ ≤ r₂ - r₁ := by
  by_cases hdisj : r₁ + s₁.length ≤ r₂
  · have := dist_add_ov s₁ s₂
    omega
  · push Not at hdisj
    have hend : r₁ + s₁.length < r₂ + s₂.length := by
      by_contra hge
      push Not at hge
      apply hn21
      rw [occursAt_iff_infix]
      refine ⟨r₂ - r₁, ⟨by omega, ?_⟩⟩
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        rw [List.getElem_take, List.getElem_drop, h₁ (r₂ - r₁ + i) (by omega), h₂ i hi2]
        congr 1; omega
    set k := r₁ + s₁.length - r₂
    have hk1 : k < s₁.length := by omega
    have hk2 : k < s₂.length := by omega
    have hmatch : s₁.drop (s₁.length - k) = s₂.take k := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        simp only [List.length_drop, List.length_take] at hi1 hi2
        rw [List.getElem_drop, List.getElem_take, h₁ (s₁.length - k + i) (by omega),
          h₂ i (by omega)]
        congr 1; omega
    have hle := le_ov_of_drop_take hk1 hk2 hmatch
    have := dist_add_ov s₁ s₂
    omega

theorem pathDist_append_pair (u : List (List α)) (x y : List α) :
    pathDist (u ++ [x, y]) = pathDist (u ++ [x]) + dist x y := by
  induction u with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      simp only [List.cons_append, pathDist_cons_cons] at ih ⊢
      omega

/-- Key circular-ordering lemma: if a nonempty, `Nodup`, pairwise substring-free list of nonempty
strings `verts` all occur in `repeatSemiInf u hu`, then some permutation `e` of `verts` satisfies
`cycleWeight e ≤ u.length`. -/
theorem exists_cycle_of_occurs_in_repeat {u : List α} (hu : u ≠ [])
    {verts : List (List α)} (hv_ne : verts ≠ []) (hv_nodup : verts.Nodup)
    (hv_sf : ∀ x ∈ verts, ∀ y ∈ verts, x <:+: y → x = y)
    (hocc : ∀ s ∈ verts, ∃ r < u.length, OccursInSemiInf s (repeatSemiInf u hu) r) :
    ∃ e : List (List α), e.Perm verts ∧ cycleWeight e ≤ u.length := by
  classical
  have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu
  have hrep_per : ∀ n, repeatSemiInf u hu (n + u.length) = repeatSemiInf u hu n :=
    repeatSemiInf_add_length u hu
  cases hvs : verts with
  | nil => exact absurd hvs hv_ne
  | cons v₀ vs =>
    cases vs with
    | nil =>
      refine ⟨[v₀], List.Perm.refl _, ?_⟩
      rw [cycleWeight_cons, pathDist_singleton, List.getLast_singleton, Nat.zero_add]
      have hv0_mem : v₀ ∈ verts := by rw [hvs]; exact List.mem_cons_self
      obtain ⟨r, hr, hrocc⟩ := hocc v₀ hv0_mem
      by_cases hlen : u.length ≤ v₀.length
      · have hv0_per : HasPeriod v₀ u.length := hasPeriod_mk hu_pos fun i hi ↦ by
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi]
          congr 1
          rw [hrocc i (by omega), hrocc (i + u.length) hi, ← Nat.add_assoc, hrep_per]
        have hple := period_le_of_hasPeriod hv0_per hlen
        rwa [period_eq_dist] at hple
      · have := dist_add_ov v₀ v₀
        omega
    | cons v₁ vs' =>
      rw [← hvs]
      let pickR : List α → ℕ := fun s ↦
        if hs : s ∈ verts then Classical.choose (hocc s hs) else 0
      have hpick_spec : ∀ s ∈ verts,
          pickR s < u.length ∧ OccursInSemiInf s (repeatSemiInf u hu) (pickR s) := by
        intro s hs
        simp only [pickR, hs, ↓reduceDIte]
        exact Classical.choose_spec (hocc s hs)
      let e := verts.mergeSort (fun x y ↦ decide (pickR x ≤ pickR y))
      have hperm : e.Perm verts := List.mergeSort_perm _ _
      have hnodup_e : e.Nodup := hperm.nodup_iff.mpr hv_nodup
      have hsorted : e.Pairwise (fun x y ↦ pickR x ≤ pickR y) := by
        refine List.Pairwise.imp (fun {a b} h ↦ of_decide_eq_true h) ?_
        exact List.pairwise_mergeSort (le := fun x y : List α ↦ decide (pickR x ≤ pickR y))
          (fun a b c hab hbc ↦ by simp_all; omega)
          (fun a b ↦ by simp; omega)
          verts
      have hstrict : ∀ i j (hi : i < e.length) (hj : j < e.length),
          i < j → pickR e[i] < pickR e[j] := by
        intro i j hi hj hij
        have hle : pickR e[i] ≤ pickR e[j] :=
          List.pairwise_iff_getElem.mp hsorted i j hi hj hij
        have hne_elem : e[i] ≠ e[j] := by
          intro heq
          have hinj := List.nodup_iff_injective_getElem.mp hnodup_e
          have hfin : (⟨i, hi⟩ : Fin e.length) = ⟨j, hj⟩ := hinj heq
          have : i = j := congrArg Fin.val hfin
          omega
        have hne_r : pickR e[i] ≠ pickR e[j] := by
          intro hr_eq
          have hi_mem : e[i] ∈ verts := hperm.subset (List.getElem_mem hi)
          have hj_mem : e[j] ∈ verts := hperm.subset (List.getElem_mem hj)
          have h1 := (hpick_spec _ hi_mem).2
          have h2 := (hpick_spec _ hj_mem).2
          by_cases hlen : e[i].length ≤ e[j].length
          · have hpref : e[i] <+: e[j] := by
              refine ⟨e[j].drop e[i].length, ?_⟩
              have ht : e[j].take e[i].length = e[i] := by
                apply List.ext_getElem
                · simp; omega
                · intro k hk1 hk2
                  rw [List.getElem_take, h2 k (by omega), ← hr_eq, h1 k hk2]
              conv_rhs => rw [← List.take_append_drop e[i].length e[j]]
              rw [ht]
            exact hne_elem (hv_sf _ hi_mem _ hj_mem hpref.isInfix)
          · push Not at hlen
            have hpref : e[j] <+: e[i] := by
              refine ⟨e[i].drop e[j].length, ?_⟩
              have ht : e[i].take e[j].length = e[j] := by
                apply List.ext_getElem
                · simp; omega
                · intro k hk1 hk2
                  rw [List.getElem_take, h1 k (by omega), hr_eq, h2 k hk2]
              conv_rhs => rw [← List.take_append_drop e[j].length e[i]]
              rw [ht]
            exact hne_elem (hv_sf _ hj_mem _ hi_mem hpref.isInfix).symm
        omega
      have he_len : 2 ≤ e.length := by
        rw [hperm.length_eq, hvs]; simp
      have he_ne : e ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine ⟨e, hperm, ?_⟩
      have htel : ∀ k (hk : k < e.length),
          pickR (e[0]'(by omega)) + pathDist (e.take (k + 1)) ≤ pickR e[k] := by
        intro k
        induction k with
        | zero =>
          intro hk
          have htake1 : e.take 1 = [e[0]'hk] := by
            rw [show (1 : ℕ) = 0 + 1 from rfl, List.take_succ_eq_append_getElem hk,
              List.take_zero, List.nil_append]
          rw [htake1, pathDist_singleton]
          omega
        | succ m ih =>
          intro hm
          have hm_lt : m < e.length := Nat.lt_of_succ_lt hm
          have ihm := ih hm_lt
          have hpd : pathDist (e.take (m + 2)) =
              pathDist (e.take (m + 1)) + dist (e[m]'hm_lt) (e[m + 1]'hm) := by
            rw [List.take_succ_eq_append_getElem hm, List.take_succ_eq_append_getElem hm_lt,
              List.append_assoc, List.singleton_append, pathDist_append_pair]
          have hstep : dist (e[m]'hm_lt) (e[m + 1]'hm) ≤ pickR e[m + 1] - pickR e[m] := by
            refine dist_le_sub_of_occursInSemiInf
              (hpick_spec _ (hperm.subset (List.getElem_mem hm_lt))).2
              (hpick_spec _ (hperm.subset (List.getElem_mem hm))).2
              (hstrict m (m + 1) hm_lt hm (Nat.lt_succ_self m)) ?_
            intro hinf
            have heq := hv_sf _ (hperm.subset (List.getElem_mem hm))
              _ (hperm.subset (List.getElem_mem hm_lt)) hinf
            have hinj := List.nodup_iff_injective_getElem.mp hnodup_e
            have hfin : (⟨m + 1, hm⟩ : Fin e.length) = ⟨m, hm_lt⟩ := hinj heq
            have : m + 1 = m := congrArg Fin.val hfin
            omega
          have hlt_m := hstrict m (m + 1) hm_lt hm (Nat.lt_succ_self m)
          rw [hpd]
          omega
      have hlast_lt : e.length - 1 < e.length := by omega
      have htel_all := htel (e.length - 1) hlast_lt
      have htake_all : e.take (e.length - 1 + 1) = e := by
        rw [Nat.sub_add_cancel (by omega), List.take_length]
      rw [htake_all] at htel_all
      have hocc_0_shift : OccursInSemiInf (e[0]'(by omega)) (repeatSemiInf u hu)
          (u.length + pickR (e[0]'(by omega))) := by
        intro i hi
        have h0 :=
          (hpick_spec _ (hperm.subset (List.getElem_mem (show 0 < e.length by omega)))).2 i hi
        rw [h0, show u.length + pickR (e[0]'(by omega)) + i =
          (pickR (e[0]'(by omega)) + i) + u.length by omega, hrep_per]
      have hlast_r_lt : pickR (e[e.length - 1]'hlast_lt) < u.length :=
        (hpick_spec _ (hperm.subset (List.getElem_mem hlast_lt))).1
      have hclose : dist (e[e.length - 1]'hlast_lt) (e[0]'(by omega)) ≤
          u.length + pickR (e[0]'(by omega)) - pickR (e[e.length - 1]'hlast_lt) := by
        refine dist_le_sub_of_occursInSemiInf
          (hpick_spec _ (hperm.subset (List.getElem_mem hlast_lt))).2
          hocc_0_shift (by omega) ?_
        intro hinf
        have heq := hv_sf _ (hperm.subset (List.getElem_mem (show 0 < e.length by omega)))
          _ (hperm.subset (List.getElem_mem hlast_lt)) hinf
        have hinj := List.nodup_iff_injective_getElem.mp hnodup_e
        have hfin : (⟨0, by omega⟩ : Fin e.length) = ⟨e.length - 1, hlast_lt⟩ := hinj heq
        have : 0 = e.length - 1 := congrArg Fin.val hfin
        omega
      cases heq_e : e with
      | nil => exact absurd heq_e he_ne
      | cons hd tl =>
        rw [cycleWeight_cons]
        have hhd : e[0]'(by omega) = hd := by simp [heq_e]
        have hgl : (hd :: tl).getLast (List.cons_ne_nil hd tl) = e[e.length - 1]'hlast_lt := by
          have := List.getLast_eq_getElem he_ne
          simpa [heq_e] using this
        have hpd_eq : pathDist (hd :: tl) = pathDist e := by rw [heq_e]
        rw [hpd_eq, hgl, ← hhd]
        have h0_lt_last : pickR (e[0]'(by omega)) < pickR (e[e.length - 1]'hlast_lt) :=
          hstrict 0 (e.length - 1) (by omega) hlast_lt (by omega)
        omega

/-! ### Cycle factor periodicity and Lemma 3 (Blum et al. 1994) -/

/-- For any nonempty cycle `c` of nonempty strings, `cycleClosedMerge c` has period
`cycleWeight c`. -/
theorem hasPeriod_cycleClosedMerge {c : List (List α)} (hc : c ≠ []) (hne : ∀ s ∈ c, s ≠ []) :
    HasPeriod (cycleClosedMerge c) (cycleWeight c) := by
  cases c with
  | nil => exact absurd rfl hc
  | cons x rest =>
    have hw_pos : 0 < cycleWeight (x :: rest) := cycleWeight_pos hc hne
    have hcm := cycleClosedMerge_eq_cycleFactor_append x rest
    have hlen : (cycleClosedMerge (x :: rest)).length = cycleWeight (x :: rest) + x.length := by
      rw [hcm, List.length_append, cycleFactor_length]
    rw [hasPeriod_iff_drop_eq_take hw_pos (by omega)]
    have hsub : (cycleClosedMerge (x :: rest)).length - cycleWeight (x :: rest) = x.length := by
      omega
    rw [hsub, hcm]
    have hdrop : (cycleFactor (x :: rest) ++ x).drop (cycleWeight (x :: rest)) = x := by
      rw [← cycleFactor_length (x :: rest), List.drop_left]
    rw [hdrop]
    have hpref : x <+: cycleFactor (x :: rest) ++ x := by
      rw [← hcm, cycleClosedMerge_cons]
      simpa only [List.cons_append] using head_isPrefix_mergeList x (rest ++ [x])
    obtain ⟨u, hu⟩ := hpref
    have ht := congrArg (List.take x.length) hu
    rw [List.take_left] at ht
    exact ht.symm

/-- `cycleMerge c` is a prefix of `cycleClosedMerge c`. -/
theorem cycleMerge_isPrefix_cycleClosedMerge (c : List (List α)) :
    cycleMerge c <+: cycleClosedMerge c := by
  cases c with
  | nil => simp
  | cons x rest =>
    rw [cycleMerge_eq_cycleFactor_append_ovStr, cycleClosedMerge_eq_cycleFactor_append]
    refine ⟨suff ((x :: rest).getLast (List.cons_ne_nil _ _)) x, ?_⟩
    rw [List.append_assoc, ovStr_append_suff]

/-- For any nonempty cycle `c` of nonempty strings, `cycleMerge c` has period `cycleWeight c`. -/
theorem hasPeriod_cycleMerge {c : List (List α)} (hc : c ≠ []) (hne : ∀ s ∈ c, s ≠ []) :
    HasPeriod (cycleMerge c) (cycleWeight c) :=
  hasPeriod_of_infix (hasPeriod_cycleClosedMerge hc hne)
    (cycleMerge_isPrefix_cycleClosedMerge c).isInfix

omit [DecidableEq α] in
/-- Any string `w` with `IsFactor w u` has every substring `s <:+: w` occurring in
`repeatSemiInf u`. -/
theorem occursInSemiInf_of_infix_of_isFactor {w u s : List α} (hw : w ≠ [])
    (hu : IsFactor w u) (hs : s <:+: w) :
    ∃ r < u.length,
      OccursInSemiInf s (repeatSemiInf u ((isFactor_iff_hasPeriod hw).mp hu).1) r := by
  have hu_spec := (isFactor_iff_hasPeriod hw).mp hu
  have hu_ne : u ≠ [] := hu_spec.1
  have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu_ne
  obtain ⟨pos, hpos⟩ := occursAt_iff_infix.mp hs
  have hpos_le := hpos.le_length
  have hpos_eq := hpos.take_drop_eq
  refine ⟨pos % u.length, Nat.mod_lt pos hu_pos, fun i hi ↦ ?_⟩
  have hget_w : ∀ k < w.length, w[k]? = some (repeatSemiInf u hu_ne k) := by
    intro k hk
    have hmod_lt : k % u.length < u.length := Nat.mod_lt k hu_pos
    have h1 := hasPeriod_mod hu_spec.2.2 hk (lt_of_lt_of_le hmod_lt hu_spec.2.1.length_le)
      (Nat.mod_mod k u.length).symm
    rw [h1, repeatSemiInf_apply]
    obtain ⟨v, rfl⟩ := hu_spec.2.1
    rw [List.getElem?_append_left hmod_lt, List.getElem?_eq_getElem hmod_lt]
  have hs_get : s[i]? = w[pos + i]? := by
    rw [← hpos_eq, List.getElem?_take_of_lt hi, List.getElem?_drop]
  have hw_get := hget_w (pos + i) (by omega)
  have heq : s[i] = repeatSemiInf u hu_ne (pos + i) := by
    have : some s[i] = some (repeatSemiInf u hu_ne (pos + i)) := by
      rw [← List.getElem?_eq_getElem hi, hs_get, hw_get]
    exact Option.some.inj this
  rw [heq, repeatSemiInf_apply, repeatSemiInf_apply]
  congr 1
  rw [Nat.add_mod pos i, Nat.add_mod (pos % u.length) i, Nat.mod_mod]

private theorem list_split_one {β : Type*} (l : List β) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  have h1 := List.take_append_drop i l
  rw [← List.cons_getElem_drop_succ (h := hi)] at h1
  exact h1.symm

private theorem list_set_split {β : Type*} (l : List β) {i : ℕ} (hi : i < l.length) (x : β) :
    l.set i x = l.take i ++ x :: l.drop (i + 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro k hk1 hk2
    by_cases hlt : k < i
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by simp; omega),
        List.getElem_take]
    · by_cases heq : k = i
      · subst heq
        rw [List.getElem_set_self, List.getElem_append_right (by simp)]
        simp [Nat.min_eq_left (le_of_lt hi)]
      · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by simp; omega)]
        have hsub : k - (l.take i).length = (k - i - 1) + 1 := by simp; omega
        simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
        congr 1; omega

private theorem list_split_two {β : Type*} (l : List β) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    l = l.take i ++ l[i] :: ((l.drop (i + 1)).take (j - i - 1) ++ l[j] :: l.drop (j + 1)) := by
  have h1 := list_split_one l hi
  have hidx : j - i - 1 < (l.drop (i + 1)).length := by simp; omega
  have h2 := list_split_one (l.drop (i + 1)) hidx
  have hget : (l.drop (i + 1))[j - i - 1]'hidx = l[j]'hj := by
    rw [List.getElem_drop]; congr 1; omega
  have hdrop : (l.drop (i + 1)).drop (j - i - 1 + 1) = l.drop (j + 1) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hget, hdrop] at h2
  conv_lhs => rw [h1, h2]

/-- Replacing one cycle `c` in a cycle cover `C` by a permutation `c'` preserves `IsCycleCover`. -/
theorem isCycleCover_replace_perm {comp : α → α} {S : Finset (List α)}
    {C : List (List (List α))} (hC : IsCycleCover comp S C)
    {i : ℕ} (hi : i < C.length) {c' : List (List α)} (hperm : c'.Perm C[i]) :
    IsCycleCover comp S (C.set i c') := by
  have hc'_ne : c' ≠ [] := by
    intro h; subst h
    exact hC.nonempty_cycles C[i] (List.getElem_mem hi) (List.Perm.nil_eq hperm).symm
  have hsplit := list_split_one C hi
  have hset := list_set_split C hi c'
  have hflat_perm : (C.set i c').flatten.Perm C.flatten := by
    rw [hset]
    conv_rhs => rw [hsplit]
    simp only [List.flatten_append, List.flatten_cons]
    exact List.Perm.append_left _ (List.Perm.append_right _ hperm)
  refine ⟨fun c hc ↦ ?_, ⟨?_, ?_, ?_⟩⟩
  · rw [hset] at hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with h1 | rfl | h2
    · exact hC.nonempty_cycles c (List.mem_of_mem_take h1)
    · exact hc'_ne
    · exact hC.nonempty_cycles c (List.mem_of_mem_drop h2)
  · rw [hflat_perm.length_eq, hC.oriented.length_eq]
  · rw [(hflat_perm.map (rcClass comp)).nodup_iff]
    exact hC.oriented.nodup_rcClass
  · intro x hx
    exact hC.oriented.mem_rcSet x (hflat_perm.subset hx)

/-- Replacing one cycle `C[i]` in a cycle cover `C` by `rcCycle comp C[i]` preserves `IsCycleCover`
and `coverWeight`. -/
theorem isCycleCover_replace_rcCycle {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} {C : List (List (List α))} (hC : IsCycleCover comp S C)
    {i : ℕ} (hi : i < C.length) :
    IsCycleCover comp S (C.set i (rcCycle comp C[i])) ∧
    coverWeight (C.set i (rcCycle comp C[i])) = coverWeight C := by
  have hc_ne : C[i] ≠ [] := hC.nonempty_cycles C[i] (List.getElem_mem hi)
  have hrc_ne : rcCycle comp C[i] ≠ [] := (rcCycle_ne_nil_iff comp _).mpr hc_ne
  have hsplit := list_split_one C hi
  have hset := list_set_split C hi (rcCycle comp C[i])
  have hperm_rc : ((C.set i (rcCycle comp C[i])).flatten.map (rcClass comp)).Perm
      (C.flatten.map (rcClass comp)) := by
    rw [hset]
    conv_rhs => rw [hsplit]
    simp only [List.flatten_append, List.flatten_cons, List.map_append]
    refine List.Perm.append_left _ (List.Perm.append_right _ ?_)
    rw [rcCycle_eq, List.map_map]
    have hfun : rcClass comp ∘ rc comp = rcClass comp := funext (rcClass_rc hcomp)
    rw [hfun, List.map_reverse]
    exact List.reverse_perm _
  refine ⟨⟨fun c hc ↦ ?_, ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · rw [hset] at hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with h1 | rfl | h2
    · exact hC.nonempty_cycles c (List.mem_of_mem_take h1)
    · exact hrc_ne
    · exact hC.nonempty_cycles c (List.mem_of_mem_drop h2)
  · have := hperm_rc.length_eq
    simp only [List.length_map] at this
    rw [this, hC.oriented.length_eq]
  · rw [hperm_rc.nodup_iff]; exact hC.oriented.nodup_rcClass
  · intro x hx
    rw [hset, List.flatten_append, List.flatten_cons, List.mem_append, List.mem_append] at hx
    rcases hx with h1 | h2 | h3
    · rw [List.mem_flatten] at h1
      obtain ⟨l, hl, hxl⟩ := h1
      exact hC.oriented.mem_rcSet x (List.mem_flatten.mpr ⟨l, List.mem_of_mem_take hl, hxl⟩)
    · rw [rcCycle_eq, List.mem_map] at h2
      obtain ⟨y, hy, rfl⟩ := h2
      exact (rc_mem_rcSet_iff hcomp).mpr
        (hC.oriented.mem_rcSet y
          (List.mem_flatten.mpr ⟨C[i], List.getElem_mem hi, List.mem_reverse.mp hy⟩))
    · rw [List.mem_flatten] at h3
      obtain ⟨l, hl, hxl⟩ := h3
      exact hC.oriented.mem_rcSet x (List.mem_flatten.mpr ⟨l, List.mem_of_mem_drop hl, hxl⟩)
  · rw [hset]
    conv_rhs => rw [hsplit]
    simp only [coverWeight_append, coverWeight_cons, cycleWeight_rcCycle hcomp]

/-- Every cycle `C[i]` in an optimal cycle cover `C` has minimum weight among all permutations of
its vertex set. -/
theorem IsOptimalCycleCover.cycle_min_weight {comp : α → α} {S : Finset (List α)}
    {C : List (List (List α))} (hC : IsOptimalCycleCover comp S C)
    {i : ℕ} (hi : i < C.length) {c' : List (List α)} (hperm : c'.Perm C[i]) :
    cycleWeight C[i] ≤ cycleWeight c' := by
  have hcov' := isCycleCover_replace_perm hC.isCover hi hperm
  have hle := hC.min_weight (C.set i c') hcov'
  have hsplit := list_split_one C hi
  have hset := list_set_split C hi c'
  rw [hset] at hle
  conv_lhs at hle => rw [hsplit]
  simp only [coverWeight_append, coverWeight_cons] at hle
  omega

/-- Every cycle `c ∈ C` in a cycle cover is `Nodup`. -/
theorem IsCycleCover.cycle_nodup {comp : α → α} {S : Finset (List α)}
    {C : List (List (List α))} (hC : IsCycleCover comp S C) {c : List (List α)} (hc : c ∈ C) :
    c.Nodup := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
  have hnd := hC.oriented.nodup
  simp only [List.flatten_append, List.flatten_cons, List.nodup_append] at hnd
  exact hnd.2.1.1

theorem IsCycleCover.mem_rcSet_of_mem_cycle {comp : α → α} {S : Finset (List α)}
    {C : List (List (List α))} (hC : IsCycleCover comp S C) {c : List (List α)} (hc : c ∈ C)
    {s : List α} (hs : s ∈ c) : s ∈ rcSet comp S :=
  hC.oriented.mem_rcSet s (List.mem_flatten.mpr ⟨c, hc, hs⟩)

/-- **Lemma 3 (Blum et al. 1994, `main.tex` lines 316–325)**:
for any cycle `c = [s₁', ..., sₖ']` in an optimal cycle cover `C = CYC(G_S)`:
1. `factor (cycleMerge c) = cycleFactor c`
2. `factor (cycleClosedMerge c) = cycleFactor c`
3. `period (cycleMerge c) = cycleWeight c`
4. `cycleClosedMerge c = factor (cycleMerge c) ++ c.head hc`
5. `IsPrimitive (cycleFactor c)` -/
theorem optimalCycle_factor_and_period {comp : α → α} {S : Finset (List α)}
    (hS : IsValidInstance comp S) {C : List (List (List α))} (hC : IsOptimalCycleCover comp S C)
    {c : List (List α)} (hc : c ∈ C) :
    let hne : c ≠ [] := hC.isCover.nonempty_cycles c hc
    factor (cycleMerge c) = cycleFactor c ∧
    factor (cycleClosedMerge c) = cycleFactor c ∧
    period (cycleMerge c) = cycleWeight c ∧
    cycleClosedMerge c = factor (cycleMerge c) ++ c.head hne ∧
    IsPrimitive (cycleFactor c) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hne : C[i] ≠ [] := hC.isCover.nonempty_cycles C[i] (List.getElem_mem hi)
  have hmem_ne : ∀ s ∈ C[i], s ≠ [] := fun s hs ↦
    hS.ne_nil_of_mem_rcSet (hC.isCover.mem_rcSet_of_mem_cycle (List.getElem_mem hi) hs)
  have hcm_ne : cycleMerge C[i] ≠ [] := by
    cases hci : C[i] with
    | nil => exact absurd hci hne
    | cons x rest =>
      have hx : x ≠ [] := hmem_ne x (by rw [hci]; exact List.mem_cons_self)
      have hp : x <+: cycleMerge (x :: rest) := by
        rw [cycleMerge_eq]; exact head_isPrefix_mergeList x rest
      intro h0; rw [h0] at hp; exact hx (List.prefix_nil.mp hp)
  have hccm_ne : cycleClosedMerge C[i] ≠ [] := by
    have hp := cycleMerge_isPrefix_cycleClosedMerge C[i]
    intro h0; rw [h0] at hp; exact hcm_ne (List.prefix_nil.mp hp)
  have hper_cm : HasPeriod (cycleMerge C[i]) (cycleWeight C[i]) :=
    hasPeriod_cycleMerge hne hmem_ne
  have hw_le_len : cycleWeight C[i] ≤ (cycleMerge C[i]).length := by
    cases hci : C[i] with
    | nil => exact absurd hci hne
    | cons x rest =>
      rw [cycleMerge_length]; omega
  have hp_le_w : period (cycleMerge C[i]) ≤ cycleWeight C[i] :=
    period_le_of_hasPeriod hper_cm hw_le_len
  have hw_le_p : cycleWeight C[i] ≤ period (cycleMerge C[i]) := by
    have hfac := isFactor_factor hcm_ne
    have hocc : ∀ s ∈ C[i], ∃ r < (factor (cycleMerge C[i])).length,
        OccursInSemiInf s (repeatSemiInf (factor (cycleMerge C[i])) (factor_ne_nil hcm_ne)) r := by
      intro s hs
      have hinf : s <:+: cycleMerge C[i] := by rw [cycleMerge_eq]; exact mem_isInfix_mergeList hs
      exact occursInSemiInf_of_infix_of_isFactor hcm_ne hfac hinf
    obtain ⟨e, he_perm, he_wt⟩ := exists_cycle_of_occurs_in_repeat (factor_ne_nil hcm_ne)
      hne (hC.isCover.cycle_nodup (List.getElem_mem hi))
      (fun x hx y hy hxy ↦ hS.eq_of_infix
        (hC.isCover.mem_rcSet_of_mem_cycle (List.getElem_mem hi) hx)
        (hC.isCover.mem_rcSet_of_mem_cycle (List.getElem_mem hi) hy) hxy)
      hocc
    have hmin := hC.cycle_min_weight hi he_perm
    rw [factor_length] at he_wt
    omega
  have hp_eq_w : period (cycleMerge C[i]) = cycleWeight C[i] := le_antisymm hp_le_w hw_le_p
  have hcf_fac_cm : IsFactor (cycleMerge C[i]) (cycleFactor C[i]) := by
    rw [isFactor_iff_hasPeriod hcm_ne]
    refine ⟨List.ne_nil_of_length_pos
      (by rw [cycleFactor_length]; exact cycleWeight_pos hne hmem_ne),
      ?_, by rw [cycleFactor_length]; exact hper_cm⟩
    cases hci : C[i] with
    | nil => exact absurd hci hne
    | cons x rest =>
      rw [cycleMerge_eq_cycleFactor_append_ovStr]
      exact List.prefix_append _ _
  have hfac_cm : factor (cycleMerge C[i]) = cycleFactor C[i] :=
    (factor_eq_of_isFactor_of_length hcm_ne hcf_fac_cm
      (by rw [cycleFactor_length, hp_eq_w])).symm
  have hp_ccm_eq : period (cycleClosedMerge C[i]) = cycleWeight C[i] := by
    have hp_le_w' : period (cycleClosedMerge C[i]) ≤ cycleWeight C[i] := by
      have hper_ccm := hasPeriod_cycleClosedMerge hne hmem_ne
      have hle_ccm : cycleWeight C[i] ≤ (cycleClosedMerge C[i]).length :=
        le_trans hw_le_len (cycleMerge_isPrefix_cycleClosedMerge C[i]).length_le
      exact period_le_of_hasPeriod hper_ccm hle_ccm
    apply le_antisymm hp_le_w'
    have hper_cm_of_ccm : HasPeriod (cycleMerge C[i]) (period (cycleClosedMerge C[i])) :=
      hasPeriod_of_infix (hasPeriod_period hccm_ne)
        (cycleMerge_isPrefix_cycleClosedMerge C[i]).isInfix
    have hle := period_le_of_hasPeriod hper_cm_of_ccm (le_trans hp_le_w' hw_le_len)
    omega
  have hcf_fac_ccm : IsFactor (cycleClosedMerge C[i]) (cycleFactor C[i]) := by
    rw [isFactor_iff_hasPeriod hccm_ne]
    refine ⟨List.ne_nil_of_length_pos
      (by rw [cycleFactor_length]; exact cycleWeight_pos hne hmem_ne),
      ?_, by rw [cycleFactor_length]; exact hasPeriod_cycleClosedMerge hne hmem_ne⟩
    cases hci : C[i] with
    | nil => exact absurd hci hne
    | cons x rest =>
      rw [cycleClosedMerge_eq_cycleFactor_append]
      exact List.prefix_append _ _
  have hfac_ccm : factor (cycleClosedMerge C[i]) = cycleFactor C[i] :=
    (factor_eq_of_isFactor_of_length hccm_ne hcf_fac_ccm
      (by rw [cycleFactor_length, hp_ccm_eq])).symm
  have hccm_eq : cycleClosedMerge C[i] = factor (cycleMerge C[i]) ++ C[i].head hne := by
    rw [hfac_cm]
    have hgen : ∀ (l : List (List α)) (hl : l ≠ []),
        cycleClosedMerge l = cycleFactor l ++ l.head hl := by
      intro l hl
      cases l with
      | nil => exact absurd rfl hl
      | cons x rest => rw [cycleClosedMerge_eq_cycleFactor_append, List.head_cons]
    exact hgen C[i] hne
  have hprim : IsPrimitive (cycleFactor C[i]) := by
    rw [← hfac_cm]
    exact isPrimitive_factor hcm_ne
  exact ⟨hfac_cm, hfac_ccm, hp_eq_w, hccm_eq, hprim⟩

/-! ### Lemmas 4, 5, 6 (Rotation equivalence, cycle merging, cycle inequivalence) -/

/-- `cycleFactor` undergoes a cyclic shift under arbitrary `List.rotate k`. -/
theorem isCyclicShift_cycleFactor_rotate (c : List (List α)) (k : ℕ) :
    IsCyclicShift (cycleFactor c) (cycleFactor (c.rotate k)) := by
  induction k generalizing c with
  | zero => simpa using isCyclicShift_refl (cycleFactor c)
  | succ m ih =>
    cases c with
    | nil => simpa using isCyclicShift_refl (cycleFactor ([] : List (List α)))
    | cons x rest =>
      obtain ⟨mid, h1, h2⟩ := cycleFactor_rotate_one_split x rest
      have hstep : IsCyclicShift (cycleFactor (x :: rest))
          (cycleFactor ((x :: rest).rotate 1)) := by
        rw [isCyclicShift_iff_exists_rotate]
        refine ⟨(pref x (((x :: rest).rotate 1).head (by simp))).length, ?_⟩
        rw [h1, h2, List.rotate_append_length_eq]
      have hrot : (x :: rest).rotate (m + 1) = ((x :: rest).rotate 1).rotate m := by
        rw [List.rotate_rotate, Nat.add_comm]
      rw [hrot]
      exact isCyclicShift_trans hstep (ih ((x :: rest).rotate 1))

/-- Rotating a cycle inside an optimal cycle cover yields another optimal cycle cover. -/
theorem IsOptimalCycleCover.rotate_cycle {comp : α → α} {S : Finset (List α)}
    {C : List (List (List α))} (hC : IsOptimalCycleCover comp S C)
    {i : ℕ} (hi : i < C.length) (k : ℕ) :
    IsOptimalCycleCover comp S (C.set i (C[i].rotate k)) := by
  have hperm : (C[i].rotate k).Perm C[i] := List.rotate_perm C[i] k
  have hcov := isCycleCover_replace_perm hC.isCover hi hperm
  have hw : coverWeight (C.set i (C[i].rotate k)) = coverWeight C := by
    have hsplit := list_split_one C hi
    have hset := list_set_split C hi (C[i].rotate k)
    rw [hset]
    conv_rhs => rw [hsplit]
    simp only [coverWeight_append, coverWeight_cons, cycleWeight_rotate]
  exact ⟨hcov, fun C' hC' ↦ by rw [hw]; exact hC.min_weight C' hC'⟩

/-- **Lemma 4 (Blum et al. 1994, `lm:rotation of cycle are equivalent`, `main.tex` lines 327–336)**:
all cyclic rotations of a cycle `c ∈ CYC(G_S)` produce equivalent `cycleMerge` strings. -/
theorem cycleMerge_rotate_equiv {comp : α → α} {S : Finset (List α)}
    (hS : IsValidInstance comp S) {C : List (List (List α))} (hC : IsOptimalCycleCover comp S C)
    {c : List (List α)} (hc : c ∈ C) (k : ℕ) :
    StringsEquiv (cycleMerge c) (cycleMerge (c.rotate k)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hopt' := hC.rotate_cycle hi k
  have hmem' : C[i].rotate k ∈ C.set i (C[i].rotate k) := by
    have hm := List.getElem_mem (show i < (C.set i (C[i].rotate k)).length by simp [hi])
    rwa [List.getElem_set_self] at hm
  have h1 := (optimalCycle_factor_and_period hS hC (List.getElem_mem hi)).1
  have h2 := (optimalCycle_factor_and_period hS hopt' hmem').1
  rw [stringsEquiv_iff, h1, h2]
  exact isCyclicShift_cycleFactor_rotate C[i] k

/-- **Lemma 5 (Blum et al. 1994, `lm:equivalent cycle mergable`, `main.tex` lines 338–346)**,
general upper bound: two vertex-disjoint cycles `c` and `d` in `G_S` with equivalent
`cycleMerge` strings can be merged into a single cycle `e` on `c ++ d` with
`cycleWeight e ≤ period (cycleMerge c) ≤ cycleWeight c`. -/
theorem equivalent_cycles_merge_le {comp : α → α} {S : Finset (List α)}
    (hS : IsValidInstance comp S)
    {c d : List (List α)} (hc_ne : c ≠ []) (hd_ne : d ≠ [])
    (hc_nd : c.Nodup) (hd_nd : d.Nodup) (hdisj : c.Disjoint d)
    (hc_sub : ∀ s ∈ c, s ∈ rcSet comp S) (hd_sub : ∀ s ∈ d, s ∈ rcSet comp S)
    (heq : StringsEquiv (cycleMerge c) (cycleMerge d)) :
    ∃ e : List (List α), e.Perm (c ++ d) ∧
      cycleWeight e ≤ period (cycleMerge c) ∧ cycleWeight e ≤ cycleWeight c := by
  have hc_nonempty : ∀ s ∈ c, s ≠ [] := fun s hs ↦ hS.ne_nil_of_mem_rcSet (hc_sub s hs)
  have hd_nonempty : ∀ s ∈ d, s ≠ [] := fun s hs ↦ hS.ne_nil_of_mem_rcSet (hd_sub s hs)
  have hcm_ne : cycleMerge c ≠ [] := by
    cases c with
    | nil => exact absurd rfl hc_ne
    | cons x rest =>
      have hp : x <+: cycleMerge (x :: rest) := by
        rw [cycleMerge_eq]; exact head_isPrefix_mergeList x rest
      intro h0; rw [h0] at hp
      exact hc_nonempty x List.mem_cons_self (List.prefix_nil.mp hp)
  have hdm_ne : cycleMerge d ≠ [] := by
    cases d with
    | nil => exact absurd rfl hd_ne
    | cons x rest =>
      have hp : x <+: cycleMerge (x :: rest) := by
        rw [cycleMerge_eq]; exact head_isPrefix_mergeList x rest
      intro h0; rw [h0] at hp
      exact hd_nonempty x List.mem_cons_self (List.prefix_nil.mp hp)
  set u := factor (cycleMerge c)
  have hu_ne : u ≠ [] := factor_ne_nil hcm_ne
  have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu_ne
  have hocc : ∀ s ∈ c ++ d, ∃ r < u.length, OccursInSemiInf s (repeatSemiInf u hu_ne) r := by
    intro s hs
    rw [List.mem_append] at hs
    rcases hs with hsc | hsd
    · have hsc_inf : s <:+: cycleMerge c := by rw [cycleMerge_eq]; exact mem_isInfix_mergeList hsc
      exact occursInSemiInf_of_infix_of_isFactor hcm_ne (isFactor_factor hcm_ne) hsc_inf
    · obtain ⟨k, hrot⟩ := isCyclicShift_iff_exists_rotate.mp (stringsEquiv_iff.mp heq)
      have hsd_inf : s <:+: cycleMerge d := by rw [cycleMerge_eq]; exact mem_isInfix_mergeList hsd
      obtain ⟨r, hr, hrocc⟩ := occursInSemiInf_of_infix_of_isFactor hdm_ne
        (isFactor_factor hdm_ne) hsd_inf
      refine ⟨(r + k) % u.length, Nat.mod_lt _ hu_pos, fun i hi ↦ ?_⟩
      have h1 := hrocc i hi
      rw [h1, repeatSemiInf_apply, repeatSemiInf_apply]
      have hidx : ((r + i) % u.length + k) % u.length =
          ((r + k) % u.length + i) % u.length := by
        rw [Nat.add_mod ((r + i) % u.length) k, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((r + k) % u.length) i, Nat.mod_mod, ← Nat.add_mod,
          show r + i + k = r + k + i by omega]
      simp only [hrot, List.length_rotate, List.getElem_rotate]
      congr 1
  have hnd_cd : (c ++ d).Nodup :=
    List.nodup_append.mpr ⟨hc_nd, hd_nd, fun a ha b hb hab ↦ hdisj ha (hab ▸ hb)⟩
  have hcd_ne : c ++ d ≠ [] := List.append_ne_nil_of_left_ne_nil hc_ne d
  obtain ⟨e, he_perm, he_wt⟩ := exists_cycle_of_occurs_in_repeat hu_ne hcd_ne hnd_cd
    (fun x hx y hy hxy ↦ by
      have hx' : x ∈ rcSet comp S := by
        rw [List.mem_append] at hx
        rcases hx with h | h <;> [exact hc_sub x h; exact hd_sub x h]
      have hy' : y ∈ rcSet comp S := by
        rw [List.mem_append] at hy
        rcases hy with h | h <;> [exact hc_sub y h; exact hd_sub y h]
      exact hS.eq_of_infix hx' hy' hxy)
    hocc
  have hp_le_wc : period (cycleMerge c) ≤ cycleWeight c := by
    have hw_le_len : cycleWeight c ≤ (cycleMerge c).length := by
      cases c with
      | nil => exact absurd rfl hc_ne
      | cons x rest => rw [cycleMerge_length]; omega
    exact period_le_of_hasPeriod (hasPeriod_cycleMerge hc_ne hc_nonempty) hw_le_len
  rw [factor_length] at he_wt
  exact ⟨e, he_perm, he_wt, le_trans he_wt hp_le_wc⟩

/-- **Lemma 5 (exact-weight refinement, `lm:equivalent cycle mergable`, `main.tex` lines 338–346)**:
when `c` has minimum weight on its vertex set, the merged cycle `e` on `c ++ d` has exact weight
`cycleWeight e = cycleWeight c`. -/
theorem equivalent_cycles_merge_eq {comp : α → α} {S : Finset (List α)}
    (hS : IsValidInstance comp S)
    {c d : List (List α)} (hc_ne : c ≠ []) (hd_ne : d ≠ [])
    (hc_nd : c.Nodup) (hd_nd : d.Nodup) (hdisj : c.Disjoint d)
    (hc_sub : ∀ s ∈ c, s ∈ rcSet comp S) (hd_sub : ∀ s ∈ d, s ∈ rcSet comp S)
    (hc_min : ∀ c', c'.Perm c → cycleWeight c ≤ cycleWeight c')
    (heq : StringsEquiv (cycleMerge c) (cycleMerge d)) :
    ∃ e : List (List α), e.Perm (c ++ d) ∧ cycleWeight e = cycleWeight c := by
  obtain ⟨e, he_perm, _, he_le⟩ :=
    equivalent_cycles_merge_le hS hc_ne hd_ne hc_nd hd_nd hdisj hc_sub hd_sub heq
  refine ⟨e, he_perm, le_antisymm he_le ?_⟩
  have he_ne : e ≠ [] := by
    intro h; subst h
    have := List.Perm.nil_eq he_perm
    exact List.append_ne_nil_of_left_ne_nil hc_ne d this.symm
  have he_nonempty : ∀ s ∈ e, s ≠ [] := fun s hs ↦ by
    have hmem := he_perm.subset hs
    rw [List.mem_append] at hmem
    rcases hmem with h | h
    · exact hS.ne_nil_of_mem_rcSet (hc_sub s h)
    · exact hS.ne_nil_of_mem_rcSet (hd_sub s h)
  have hem_ne : cycleMerge e ≠ [] := by
    cases e with
    | nil => exact absurd rfl he_ne
    | cons x rest =>
      have hp : x <+: cycleMerge (x :: rest) := by
        rw [cycleMerge_eq]; exact head_isPrefix_mergeList x rest
      intro h0; rw [h0] at hp
      exact he_nonempty x List.mem_cons_self (List.prefix_nil.mp hp)
  have hcf_fac : IsFactor (cycleMerge e) (cycleFactor e) := by
    rw [isFactor_iff_hasPeriod hem_ne]
    refine ⟨List.ne_nil_of_length_pos
      (by rw [cycleFactor_length]; exact cycleWeight_pos he_ne he_nonempty),
      ?_, by rw [cycleFactor_length]; exact hasPeriod_cycleMerge he_ne he_nonempty⟩
    cases e with
    | nil => exact absurd rfl he_ne
    | cons x rest =>
      rw [cycleMerge_eq_cycleFactor_append_ovStr]
      exact List.prefix_append _ _
  have hcf_ne : cycleFactor e ≠ [] := ((isFactor_iff_hasPeriod hem_ne).mp hcf_fac).1
  have hocc_c : ∀ s ∈ c, ∃ r < (cycleFactor e).length,
      OccursInSemiInf s (repeatSemiInf (cycleFactor e) hcf_ne) r := by
    intro s hs
    have hse : s ∈ e := he_perm.symm.subset (List.mem_append_left d hs)
    have hse_inf : s <:+: cycleMerge e := by rw [cycleMerge_eq]; exact mem_isInfix_mergeList hse
    exact occursInSemiInf_of_infix_of_isFactor hem_ne hcf_fac hse_inf
  obtain ⟨c', hc'_perm, hc'_wt⟩ := exists_cycle_of_occurs_in_repeat hcf_ne hc_ne hc_nd
    (fun x hx y hy hxy ↦ hS.eq_of_infix (hc_sub x hx) (hc_sub y hy) hxy)
    hocc_c
  rw [cycleFactor_length] at hc'_wt
  exact le_trans (hc_min c' hc'_perm) hc'_wt

/-- Merging two distinct cycles `C[i]` and `C[j]` of a cycle cover into a single cycle `e`
with `e.Perm (C[i] ++ C[j])` produces a valid cycle cover of weight
`coverWeight C - cycleWeight C[i] - cycleWeight C[j] + cycleWeight e`. -/
theorem isCycleCover_merge_two {comp : α → α} {S : Finset (List α)}
    {C : List (List (List α))} (hC : IsCycleCover comp S C)
    {i j : ℕ} (hi : i < C.length) (hj : j < C.length) (hij : i < j)
    {e : List (List α)} (he_perm : e.Perm (C[i] ++ C[j])) :
    ∃ C' : List (List (List α)),
      IsCycleCover comp S C' ∧
      coverWeight C' + cycleWeight C[i] + cycleWeight C[j] = coverWeight C + cycleWeight e := by
  let A := C.take i
  let B := (C.drop (i + 1)).take (j - i - 1)
  let D := C.drop (j + 1)
  have hsplit : C = A ++ C[i] :: (B ++ C[j] :: D) := list_split_two C hi hj hij
  let C' := A ++ e :: (B ++ D)
  have he_ne : e ≠ [] := by
    intro h; subst h
    have := List.Perm.nil_eq he_perm
    exact List.append_ne_nil_of_left_ne_nil
      (hC.nonempty_cycles C[i] (List.getElem_mem hi)) C[j] this.symm
  have hflat_perm : C'.flatten.Perm C.flatten := by
    dsimp [C']
    conv_rhs => rw [hsplit]
    simp only [List.flatten_append, List.flatten_cons]
    refine List.Perm.append_left _ ?_
    have hp1 : (e ++ (B.flatten ++ D.flatten)).Perm
        ((C[i] ++ C[j]) ++ (B.flatten ++ D.flatten)) := he_perm.append_right _
    have hp2 : (C[j] ++ (B.flatten ++ D.flatten)).Perm (B.flatten ++ (C[j] ++ D.flatten)) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    exact hp1.trans (by rw [List.append_assoc]; exact List.Perm.append_left _ hp2)
  refine ⟨C', ⟨fun c hc ↦ ?_, ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · dsimp [C'] at hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hA | rfl | hB | hD
    · exact hC.nonempty_cycles c (List.mem_of_mem_take hA)
    · exact he_ne
    · exact hC.nonempty_cycles c (List.mem_of_mem_drop (List.mem_of_mem_take hB))
    · exact hC.nonempty_cycles c (List.mem_of_mem_drop hD)
  · rw [hflat_perm.length_eq, hC.oriented.length_eq]
  · rw [(hflat_perm.map (rcClass comp)).nodup_iff]; exact hC.oriented.nodup_rcClass
  · intro x hx; exact hC.oriented.mem_rcSet x (hflat_perm.subset hx)
  · dsimp [C']
    conv_rhs => rw [hsplit]
    simp only [coverWeight_append, coverWeight_cons]
    omega

/-- Two distinct cycles `C[i]` and `C[j]` (`i ≠ j`) in a cycle cover are vertex-disjoint. -/
theorem IsCycleCover.disjoint_cycles {comp : α → α} {S : Finset (List α)}
    {C : List (List (List α))} (hC : IsCycleCover comp S C)
    {i j : ℕ} (hi : i < C.length) (hj : j < C.length) (hne : i ≠ j) :
    C[i].Disjoint C[j] := by
  wlog hij : i < j generalizing i j
  · exact (this hj hi hne.symm (by omega)).symm
  let A := C.take i
  let B := (C.drop (i + 1)).take (j - i - 1)
  let D := C.drop (j + 1)
  have hsplit : C = A ++ C[i] :: (B ++ C[j] :: D) := list_split_two C hi hj hij
  have hnd := hC.oriented.nodup
  rw [hsplit] at hnd
  simp only [List.flatten_append, List.flatten_cons, List.nodup_append] at hnd
  intro x hxi hxj
  exact hnd.2.1.2.2 x hxi x (List.mem_append_right _ (List.mem_append_left _ hxj)) rfl

/-- **Lemma 6 (`lm:cycles are inequivalent`, `main.tex` lines 350–361)**:
for any two distinct cycles `C[i]` and `C[j]` (`i ≠ j`) in an optimal cycle cover `C = CYC(G_S)`,
letting `e = cycleMerge C[i]` and `f = cycleMerge C[j]`, all four pairs
`(e, f)`, `(e, rc f)`, `(rc e, f)`, `(rc e, rc f)` are inequivalent. -/
theorem optimalCycleCover_cycles_inequiv {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {C : List (List (List α))} (hC : IsOptimalCycleCover comp S C)
    {i j : ℕ} (hi : i < C.length) (hj : j < C.length) (hne : i ≠ j) :
    let e := cycleMerge C[i]
    let f := cycleMerge C[j]
    ¬ StringsEquiv e f ∧ ¬ StringsEquiv e (rc comp f) ∧
    ¬ StringsEquiv (rc comp e) f ∧ ¬ StringsEquiv (rc comp e) (rc comp f) := by
  have base : ∀ {C₀ : List (List (List α))}, IsOptimalCycleCover comp S C₀ →
      ∀ {a b : ℕ} (ha : a < C₀.length) (hb : b < C₀.length), a ≠ b →
        ¬ StringsEquiv (cycleMerge C₀[a]) (cycleMerge C₀[b]) := by
    intro C₀ hC₀ a b ha hb hab heq
    wlog hlt : a < b generalizing a b
    · exact this hb ha hab.symm (stringsEquiv_symm heq) (by omega)
    have hdisj := hC₀.isCover.disjoint_cycles ha hb hab
    obtain ⟨e, he_perm, _, he_le⟩ := equivalent_cycles_merge_le hS
      (hC₀.isCover.nonempty_cycles _ (List.getElem_mem ha))
      (hC₀.isCover.nonempty_cycles _ (List.getElem_mem hb))
      (hC₀.isCover.cycle_nodup (List.getElem_mem ha))
      (hC₀.isCover.cycle_nodup (List.getElem_mem hb))
      hdisj
      (fun s hs ↦ hC₀.isCover.mem_rcSet_of_mem_cycle (List.getElem_mem ha) hs)
      (fun s hs ↦ hC₀.isCover.mem_rcSet_of_mem_cycle (List.getElem_mem hb) hs)
      heq
    obtain ⟨C', hC'_cov, hC'_wt⟩ := isCycleCover_merge_two hC₀.isCover ha hb hlt he_perm
    have hopt := hC₀.min_weight C' hC'_cov
    have hwb_pos : 0 < cycleWeight C₀[b] :=
      cycleWeight_pos (hC₀.isCover.nonempty_cycles _ (List.getElem_mem hb))
        (fun s hs ↦ hS.ne_nil_of_mem_rcSet
          (hC₀.isCover.mem_rcSet_of_mem_cycle (List.getElem_mem hb) hs))
    omega
  have h1 : ¬ StringsEquiv (cycleMerge C[i]) (cycleMerge C[j]) := base hC hi hj hne
  have hCj_opt : IsOptimalCycleCover comp S (C.set j (rcCycle comp C[j])) := by
    obtain ⟨hcov, hwt⟩ := isCycleCover_replace_rcCycle hcomp hC.isCover hj
    exact ⟨hcov, fun C' hC' ↦ by rw [hwt]; exact hC.min_weight C' hC'⟩
  have h2 : ¬ StringsEquiv (cycleMerge C[i]) (rc comp (cycleMerge C[j])) := by
    have hb := base hCj_opt (a := i) (b := j) (by simp [hi]) (by simp [hj]) hne
    have hgi : (C.set j (rcCycle comp C[j]))[i]'(by simp [hi]) = C[i] := by
      simp [List.getElem_set_ne hne.symm]
    have hgj : (C.set j (rcCycle comp C[j]))[j]'(by simp [hj]) = rcCycle comp C[j] := by simp
    rw [hgi, hgj, cycleMerge_eq, cycleMerge_eq, rcCycle_eq, ← rc_mergeList hcomp] at hb
    rwa [cycleMerge_eq, cycleMerge_eq]
  have hCi_opt : IsOptimalCycleCover comp S (C.set i (rcCycle comp C[i])) := by
    obtain ⟨hcov, hwt⟩ := isCycleCover_replace_rcCycle hcomp hC.isCover hi
    exact ⟨hcov, fun C' hC' ↦ by rw [hwt]; exact hC.min_weight C' hC'⟩
  have h3 : ¬ StringsEquiv (rc comp (cycleMerge C[i])) (cycleMerge C[j]) := by
    have hb := base hCi_opt (a := i) (b := j) (by simp [hi]) (by simp [hj]) hne
    have hgi : (C.set i (rcCycle comp C[i]))[i]'(by simp [hi]) = rcCycle comp C[i] := by simp
    have hgj : (C.set i (rcCycle comp C[i]))[j]'(by simp [hj]) = C[j] := by
      simp [List.getElem_set_ne hne]
    rw [hgi, hgj, cycleMerge_eq, cycleMerge_eq, rcCycle_eq, ← rc_mergeList hcomp] at hb
    rwa [cycleMerge_eq, cycleMerge_eq]
  have h4 : ¬ StringsEquiv (rc comp (cycleMerge C[i])) (rc comp (cycleMerge C[j])) := by
    intro h
    have hcm_i : cycleMerge C[i] ≠ [] := by
      cases hci : C[i] with
      | nil => exact absurd hci (hC.isCover.nonempty_cycles _ (List.getElem_mem hi))
      | cons x rest =>
        have hp : x <+: cycleMerge (x :: rest) := by
          rw [cycleMerge_eq]; exact head_isPrefix_mergeList x rest
        intro h0; rw [h0] at hp
        exact hS.ne_nil_of_mem_rcSet
          (hC.isCover.mem_rcSet_of_mem_cycle (List.getElem_mem hi)
            (by rw [hci]; exact List.mem_cons_self))
          (List.prefix_nil.mp hp)
    have hcm_j : cycleMerge C[j] ≠ [] := by
      cases hcj : C[j] with
      | nil => exact absurd hcj (hC.isCover.nonempty_cycles _ (List.getElem_mem hj))
      | cons x rest =>
        have hp : x <+: cycleMerge (x :: rest) := by
          rw [cycleMerge_eq]; exact head_isPrefix_mergeList x rest
        intro h0; rw [h0] at hp
        exact hS.ne_nil_of_mem_rcSet
          (hC.isCover.mem_rcSet_of_mem_cycle (List.getElem_mem hj)
            (by rw [hcj]; exact List.mem_cons_self))
          (List.prefix_nil.mp hp)
    have hback := stringsEquiv_rc hcomp ((rc_ne_nil_iff comp _).mpr hcm_i)
      ((rc_ne_nil_iff comp _).mpr hcm_j) h
    rw [rc_rc hcomp, rc_rc hcomp] at hback
    exact h1 hback
  exact ⟨h1, h2, h3, h4⟩

end

end Papers.arxiv_2601_15814
