module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhicong Lin, Yongzhou Wen, Sherry H. F. Yan, "Bijective proofs of several conjectures on
   Jacobi permutations", arXiv:2608.11771, https://arxiv.org/abs/2608.11771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2608_11771.Defs
public import Papers.arxiv_2608_11771.MainBijectionOmega

import Mathlib.Data.List.TakeWhile

/-!
# Left-to-Right Minima Factorization and Foata–Han Involution `g` (`arXiv:2608.11771`)

Formalization of the canonical left-to-right minima factorization `ltrFactor`, the spike statistic
`spike`, the forbidden-interval characterization of André I permutations, and the Foata–Han
involution `g` (`foataHanG`) together with its statistic-tracking identities for `spike` and `des`
in Zhicong Lin, Yongzhou Wen, and Sherry H. F. Yan, *Bijective proofs of several conjectures on
Jacobi permutations* (`Jacobi-V0804.tex`, Section 4.2, lines
2806–2851, 2914, and 2924–2930), proved under standard Lean axioms.

## Main declarations

- **Left-to-right minima factorization and spike**: `ltrFactor`, `ltrFactor_nil`, `ltrFactor_cons`,
  `ltrFactor_ne_nil`, `ltrFactor_flatten`, `ne_nil_of_mem_ltrFactor`, `head_le_of_mem_ltrFactor`,
  `ltrFactor_heads_pairwise_gt`, `spike`, `spike?`, `spike?_nil`, `spike?_eq_some_spike`,
  `spike_eq_lastLetter_head_ltrFactor`, `spike_spec`.
- **Foata–Han involution `g`**: `revCompWord`, `foataHanG`, `foataHanG_example_eleven`,
  `HasBadInterval`, `isAndreIPerm_iff_max_last_and_not_hasBadInterval`, `ltrFactor_foataHanG`,
  `foataHanG_involutive`, `foataHanG_mem_andreIPermsN`, `foataHanGEquiv`,
  `foataHanGEquiv_apply_coe`, `foataHanGEquiv_symm_apply_coe`, `spike_foataHanG`, `des_foataHanG`.

## Source correspondence

`Jacobi-V0804.tex`:
- Section 4.2, lines 2809–2831 (left-to-right minima canonical factorization and $\mathrm{spi}$):
  `ltrFactor`, `spike`, `spike_eq_lastLetter_head_ltrFactor`, `spike_spec`.
- Section 4.2, lines 2819–2851, 2914, 2924–2930 (map $g$, $n = 11$ example, involution and
  statistics): `revCompWord`, `foataHanG`, `foataHanG_example_eleven`, `foataHanGEquiv`,
  `spike_foataHanG`, `des_foataHanG`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_11771

private lemma subtype_list_ext {P : List ℕ → Prop} {x y : Subtype P} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

private lemma headD_eq_firstLetter {v : List ℕ} (hv : v ≠ []) :
    v.headD 0 = firstLetter v hv := by
  cases v with
  | nil => exact absurd rfl hv
  | cons => rfl

private lemma getLastD_eq_lastLetter :
    ∀ {u : List ℕ} (hu : u ≠ []) (d : ℕ), u.getLastD d = lastLetter u hu
  | [], hu, _ => absurd rfl hu
  | [_], _, _ => rfl
  | a :: b :: bs, _, _ => by
    rw [List.getLastD_cons, getLastD_eq_lastLetter (List.cons_ne_nil b bs) a,
      lastLetter_def, lastLetter_def, List.getLast_cons (List.cons_ne_nil b bs)]

/-! ### 1. Left-to-Right Minima Factorization and Spike (`Jacobi-V0804.tex`, lines 2809–2831) -/

section LtrFactorAndSpike

/-- Canonical factorization of `w : List ℕ` into nonempty contiguous blocks starting at each
left-to-right minimum. -/
@[expose] def ltrFactor : List ℕ → List (List ℕ)
  | [] => []
  | a :: rest =>
    let p := rest.span (fun x ↦ decide (a ≤ x))
    (a :: p.1) :: ltrFactor p.2
termination_by w => w.length
decreasing_by
  have hle : (rest.span (fun x ↦ decide (a ≤ x))).2.length ≤ rest.length := by
    simp only [List.span_eq_takeWhile_dropWhile]
    exact List.length_dropWhile_le _ _
  exact Nat.lt_succ_of_le hle

@[simp] theorem ltrFactor_nil : ltrFactor [] = [] := by rw [ltrFactor]

theorem ltrFactor_cons (a : ℕ) (rest : List ℕ) :
    ltrFactor (a :: rest) =
      (a :: (rest.span (fun x ↦ decide (a ≤ x))).1) ::
        ltrFactor (rest.span (fun x ↦ decide (a ≤ x))).2 := by
  conv_lhs => rw [ltrFactor]

private lemma ltrFactor_singleton (a : ℕ) : ltrFactor [a] = [[a]] := by
  rw [ltrFactor_cons]; simp

theorem ltrFactor_ne_nil {w : List ℕ} (hw : w ≠ []) : ltrFactor w ≠ [] := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a rest => rw [ltrFactor_cons]; exact List.cons_ne_nil _ _

private lemma span_ge_length_drop_lt (a : ℕ) (rest : List ℕ) :
    (rest.span (fun x ↦ decide (a ≤ x))).2.length < (a :: rest).length := by
  simp only [List.span_eq_takeWhile_dropWhile]
  exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

/-- Flattening `ltrFactor w` recovers `w`. -/
@[simp] theorem ltrFactor_flatten (w : List ℕ) : (ltrFactor w).flatten = w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    subst hn
    cases w with
    | nil => simp
    | cons a rest =>
      rw [ltrFactor_cons, List.flatten_cons,
        ih _ (span_ge_length_drop_lt a rest) _ rfl, List.cons_append,
        List.span_eq_takeWhile_dropWhile, List.takeWhile_append_dropWhile]

/-- Every factor in `ltrFactor w` is nonempty. -/
theorem ne_nil_of_mem_ltrFactor {w u : List ℕ} (hu : u ∈ ltrFactor w) : u ≠ [] := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    subst hn
    cases w with
    | nil => simp at hu
    | cons a rest =>
      rw [ltrFactor_cons, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact List.cons_ne_nil _ _
      · exact ih _ (span_ge_length_drop_lt a rest) hu' rfl

/-- Every entry of each factor `u ∈ ltrFactor w` is at least its leading entry `u.head hu`. -/
theorem head_le_of_mem_ltrFactor {w u : List ℕ} (hu_mem : u ∈ ltrFactor w) (hu : u ≠ []) :
    ∀ x ∈ u, u.head hu ≤ x := by
  induction hn : w.length using Nat.strong_induction_on generalizing w u with
  | ind k ih =>
    subst hn
    cases w with
    | nil => simp at hu_mem
    | cons a rest =>
      rw [ltrFactor_cons, List.mem_cons] at hu_mem
      rcases hu_mem with rfl | hu'
      · intro x hx
        simp only [List.head_cons]
        rcases List.mem_cons.mp hx with rfl | hseg
        · exact le_rfl
        · simp only [List.span_eq_takeWhile_dropWhile] at hseg
          have htw := List.mem_takeWhile_imp hseg
          exact of_decide_eq_true htw
      · exact ih _ (span_ge_length_drop_lt a rest) hu' hu rfl

private lemma dropWhile_head_lt (a : ℕ) :
    ∀ (rest : List ℕ) (b : ℕ) (rem : List ℕ),
      rest.dropWhile (fun x ↦ decide (a ≤ x)) = b :: rem → b < a
  | [], _, _, h => by simp at h
  | c :: cs, b, rem, h => by
    rw [List.dropWhile_cons] at h
    split_ifs at h with hc
    · exact dropWhile_head_lt a cs b rem h
    · injection h with hcb _; subst hcb
      simp only [decide_eq_true_eq, not_le] at hc; exact hc

/-- The leading entries `(ltrFactor w).map (fun u ↦ u.headD 0)` strictly decrease from left to
right. -/
theorem ltrFactor_heads_pairwise_gt (w : List ℕ) :
    ((ltrFactor w).map (fun u ↦ u.headD 0)).Pairwise (· > ·) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    subst hn
    cases w with
    | nil => simp
    | cons a rest =>
      rw [ltrFactor_cons, List.map_cons, List.pairwise_cons]
      have hih := ih _ (span_ge_length_drop_lt a rest) _ rfl
      refine ⟨?_, hih⟩
      intro y hy
      rw [List.span_eq_takeWhile_dropWhile] at hy hih
      generalize hd : rest.dropWhile (fun x ↦ decide (a ≤ x)) = rem at hy hih
      cases rem with
      | nil => simp at hy
      | cons b rem' =>
        have hba : b < a := dropWhile_head_lt a rest b rem' hd
        rw [ltrFactor_cons, List.map_cons] at hih hy
        simp only [List.headD_cons] at hih hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hba
        · exact lt_trans ((List.pairwise_cons.mp hih).1 y hy') hba

private lemma span_append_of_all_ge_and_head_lt {a b : ℕ} {seg tail : List ℕ}
    (hseg : ∀ x ∈ seg, a ≤ x) (hba : b < a) :
    (seg ++ b :: tail).span (fun x ↦ decide (a ≤ x)) = (seg, b :: tail) := by
  induction seg with
  | nil =>
    have hf : decide (a ≤ b) = false := decide_eq_false (not_le_of_gt hba)
    simp [List.span_eq_takeWhile_dropWhile, hf]
  | cons c cs ih =>
    have hc : decide (a ≤ c) = true := decide_eq_true (hseg c List.mem_cons_self)
    have hcs : ∀ x ∈ cs, a ≤ x := fun x hx ↦ hseg x (List.mem_cons_of_mem c hx)
    have hih := ih hcs
    rw [List.span_eq_takeWhile_dropWhile] at hih ⊢
    have ht : ((c :: cs) ++ b :: tail).takeWhile (fun x ↦ decide (a ≤ x)) = c :: cs := by
      rw [List.cons_append, List.takeWhile_cons, hc]
      exact congrArg (c :: ·) (congrArg Prod.fst hih)
    have hd : ((c :: cs) ++ b :: tail).dropWhile (fun x ↦ decide (a ≤ x)) = b :: tail := by
      rw [List.cons_append, List.dropWhile_cons, hc]
      exact congrArg Prod.snd hih
    exact Prod.ext ht hd

/-- Uniqueness of `ltrFactor`: any list of nonempty blocks bounded below by their heads whose
heads strictly decrease is `ltrFactor` of its flattening. -/
private lemma ltrFactor_eq_of_blocks {blocks : List (List ℕ)}
    (hne : ∀ u ∈ blocks, u ≠ [])
    (hge : ∀ u ∈ blocks, ∀ (hu : u ≠ []), ∀ x ∈ u, u.head hu ≤ x)
    (hdec : (blocks.map (fun u ↦ u.headD 0)).Pairwise (· > ·)) :
    ltrFactor blocks.flatten = blocks := by
  induction blocks with
  | nil => simp
  | cons u bs ih =>
    have hu : u ≠ [] := hne u List.mem_cons_self
    cases u with
    | nil => exact absurd rfl hu
    | cons a seg =>
      have hseg : ∀ x ∈ seg, a ≤ x := fun x hx ↦
        hge (a :: seg) List.mem_cons_self (List.cons_ne_nil a seg) x (List.mem_cons_of_mem a hx)
      rw [List.map_cons, List.pairwise_cons] at hdec
      cases bs with
      | nil =>
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ltrFactor_cons]
        have hsp : seg.span (fun x ↦ decide (a ≤ x)) = (seg, []) := by
          rw [List.span_eq_takeWhile_dropWhile]
          have ht : seg.takeWhile (fun x ↦ decide (a ≤ x)) = seg :=
            List.takeWhile_eq_self_iff.mpr fun x hx ↦ decide_eq_true (hseg x hx)
          have hd : seg.dropWhile (fun x ↦ decide (a ≤ x)) = [] :=
            List.dropWhile_eq_nil_iff.mpr fun x hx ↦ decide_eq_true (hseg x hx)
          exact Prod.ext ht hd
        rw [hsp]; simp
      | cons v bs' =>
        have hv : v ≠ [] := hne v (List.mem_cons_of_mem _ List.mem_cons_self)
        cases v with
        | nil => exact absurd rfl hv
        | cons b vseg =>
          have hba : b < a := hdec.1 b (by simp)
          have hflat : ((a :: seg) :: (b :: vseg) :: bs').flatten =
              a :: (seg ++ b :: (vseg ++ bs'.flatten)) := by simp
          rw [hflat, ltrFactor_cons, span_append_of_all_ge_and_head_lt hseg hba]; dsimp only
          have hbs_eq : b :: (vseg ++ bs'.flatten) = ((b :: vseg) :: bs').flatten := by simp
          rw [hbs_eq, ih (fun z hz ↦ hne z (List.mem_cons_of_mem _ hz))
            (fun z hz ↦ hge z (List.mem_cons_of_mem _ hz)) hdec.2]

private lemma ltrFactor_split_min_append {α β : List ℕ} {m : ℕ}
    (ha : ∀ a ∈ α, m < a) (hb : ∀ b ∈ β, m ≤ b) :
    ltrFactor (α ++ m :: β) = ltrFactor α ++ [m :: β] := by
  have hflat : (ltrFactor α ++ [m :: β]).flatten = α ++ m :: β := by
    rw [List.flatten_append, ltrFactor_flatten, List.flatten_singleton]
  rw [← hflat]
  refine ltrFactor_eq_of_blocks ?_ ?_ ?_
  · intro u hu
    rcases List.mem_append.mp hu with huα | hum
    · exact ne_nil_of_mem_ltrFactor huα
    · simp only [List.mem_singleton] at hum; subst hum; exact List.cons_ne_nil m β
  · intro u hu hune x hx
    rcases List.mem_append.mp hu with huα | hum
    · exact head_le_of_mem_ltrFactor huα hune x hx
    · simp only [List.mem_singleton] at hum; subst hum
      rcases List.mem_cons.mp hx with rfl | hxβ
      · exact le_rfl
      · exact hb x hxβ
  · rw [List.map_append, List.pairwise_append]
    refine ⟨ltrFactor_heads_pairwise_gt α, by simp, ?_⟩
    intro x hx y hy
    simp only [List.map_singleton, List.headD_cons, List.mem_singleton] at hy; subst hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    have hune := ne_nil_of_mem_ltrFactor hu
    have huhead_mem_α : u.head hune ∈ α := by
      rw [← ltrFactor_flatten α, List.mem_flatten]; exact ⟨u, hu, List.head_mem hune⟩
    rw [headD_eq_firstLetter hune, firstLetter_def]
    exact ha _ huhead_mem_α

/-- The spike `spi(w)` of a nonempty word `w : List ℕ`, equal to the last entry of the maximal
leading prefix of entries at least `firstLetter w hw`. -/
@[expose] def spike (w : List ℕ) (hw : w ≠ []) : ℕ :=
  match w with
  | a :: rest => (a :: (rest.span (fun x ↦ decide (a ≤ x))).1).getLast (List.cons_ne_nil _ _)

/-- Safe optional spike of `w : List ℕ` (`none` on `[]`). -/
@[expose] def spike? (w : List ℕ) : Option ℕ :=
  match w with
  | [] => none
  | a :: rest => some (spike (a :: rest) (List.cons_ne_nil a rest))

@[simp] theorem spike?_nil : spike? [] = none := rfl

theorem spike?_eq_some_spike {w : List ℕ} (hw : w ≠ []) :
    spike? w = some (spike w hw) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a rest => rfl

/-- `spike w hw` equals `lastLetter` of the leading factor of `ltrFactor w`. -/
theorem spike_eq_lastLetter_head_ltrFactor (w : List ℕ) (hw : w ≠ []) :
    spike w hw =
      lastLetter ((ltrFactor w).head (ltrFactor_ne_nil hw))
        (ne_nil_of_mem_ltrFactor (List.head_mem (ltrFactor_ne_nil hw))) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a rest => simp [spike, ltrFactor_cons, lastLetter_def]

private lemma getLast_cons_eq_getElem_append (a : ℕ) (seg rem : List ℕ) :
    (a :: seg).getLast (List.cons_ne_nil a seg) =
      (a :: (seg ++ rem))[seg.length]'(by simp) := by
  induction seg generalizing a with
  | nil => simp
  | cons b _ ih => simpa using ih b

/-- Exact index characterization of `spike w hw`: `spike w hw = w[i]` where `w[0] ≤ w[j]` for all
`j ≤ i` and either `i + 1 = w.length` or `w[i + 1] < w[0]`. -/
theorem spike_spec (w : List ℕ) (hw : w ≠ []) :
    ∃ (i : ℕ) (hi : i < w.length),
      spike w hw = w[i] ∧
      (∀ (j : ℕ) (hj : j ≤ i),
        w[0]'(List.length_pos_of_ne_nil hw) ≤ w[j]'(Nat.lt_of_le_of_lt hj hi)) ∧
      (i + 1 = w.length ∨
        ∃ h1 : i + 1 < w.length, w[i + 1] < w[0]'(List.length_pos_of_ne_nil hw)) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a rest =>
    let seg := rest.takeWhile (fun x ↦ decide (a ≤ x))
    let rem := rest.dropWhile (fun x ↦ decide (a ≤ x))
    have happ : seg ++ rem = rest := List.takeWhile_append_dropWhile
    have hlen_app : seg.length + rem.length = rest.length := by
      simpa using congrArg List.length happ
    have hlen : seg.length < (a :: rest).length := by simp; omega
    refine ⟨seg.length, hlen, ?_, ?_, ?_⟩
    · simp only [spike, List.span_eq_takeWhile_dropWhile]
      have h1 := getLast_cons_eq_getElem_append a seg rem
      simp only [happ] at h1; exact h1
    · intro j hj
      cases j with
      | zero => simp
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hj' : j' < seg.length := by omega
        have heq : rest[j']'(by omega) = seg[j']'hj' := by
          conv_lhs => simp only [← happ]
          exact List.getElem_append_left hj'
        rw [heq]
        have hmem : seg[j']'hj' ∈ rest.takeWhile (fun x ↦ decide (a ≤ x)) :=
          List.getElem_mem hj'
        have htw := List.mem_takeWhile_imp hmem
        exact of_decide_eq_true htw
    · cases hrem : rem with
      | nil => left; rw [hrem] at hlen_app; simp at hlen_app ⊢; omega
      | cons b rem' =>
        right
        have hlt_len : seg.length + 1 < (a :: rest).length := by
          rw [hrem] at hlen_app; simp at hlen_app ⊢; omega
        refine ⟨hlt_len, ?_⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have heq : rest[seg.length]'(by rw [hrem] at hlen_app; simp at hlen_app; omega) = b := by
          have hr : rest = seg ++ b :: rem' := happ.symm.trans (by rw [hrem])
          simp [hr]
        rw [heq]; exact dropWhile_head_lt a rest b rem' hrem

end LtrFactorAndSpike

/-! ### 2. Foata–Han Involution `g` (`Jacobi-V0804.tex`, lines 2819–2851, 2914, 2924–2930) -/

section FoataHanG

/-- Reversal-complementation `\tilde{u}` mapping `[x_1, ..., x_m]` to
`[n + 1 - x_m, ..., n + 1 - x_1]`. -/
@[expose] def revCompWord (n : ℕ) (u : List ℕ) : List ℕ :=
  u.reverse.map (fun x ↦ n + 1 - x)

/-- Foata–Han involution `g` applying `revCompWord n` to each factor of `ltrFactor w`. -/
@[expose] def foataHanG (n : ℕ) (w : List ℕ) : List ℕ :=
  ((ltrFactor w).map (revCompWord n)).flatten

/-- Concrete evaluation at `n = 11` for `π = [6, 5, 8, 7, 10, 1, 3, 2, 9, 4, 11]`. -/
theorem foataHanG_example_eleven :
    let π := [6, 5, 8, 7, 10, 1, 3, 2, 9, 4, 11]
    π ∈ andreIPermsN 11 ∧
      ltrFactor π = [[6], [5, 8, 7, 10], [1, 3, 2, 9, 4, 11]] ∧
      foataHanG 11 π = [6, 2, 5, 4, 7, 1, 8, 3, 10, 9, 11] ∧
      foataHanG 11 π ∈ andreIPermsN 11 := by
  have hltr : ltrFactor [6, 5, 8, 7, 10, 1, 3, 2, 9, 4, 11] =
      [[6], [5, 8, 7, 10], [1, 3, 2, 9, 4, 11]] := by
    refine ltrFactor_eq_of_blocks (blocks := [[6], [5, 8, 7, 10], [1, 3, 2, 9, 4, 11]])
      (by decide) ?_ (by decide)
    rintro u hu hune x hx
    rcases List.mem_cons.mp hu with rfl | hu
    · simp at hx ⊢; omega
    · rcases List.mem_cons.mp hu with rfl | hu
      · simp at hx ⊢; omega
      · simp only [List.mem_singleton] at hu; subst hu; simp at hx ⊢; omega
  dsimp only
  rw [foataHanG, hltr]
  simp only [mem_andreIPermsN_iff]
  decide

/-- Forbidden interval condition `(p, r)` (`p + 2 ≤ r < w.length`) with `w[r] < w[p]` and every
intermediate entry `w[t]` (`p < t < r`) strictly between `w[r]` and `w[p]`. -/
def HasBadInterval (w : List ℕ) : Prop :=
  ∃ (p r : ℕ) (hr : r < w.length) (hpr : p + 2 ≤ r),
    w[r] < w[p]'(by omega) ∧
    ∀ (t : ℕ) (ht : t < w.length), p < t → t < r →
      w[r] < w[t] ∧ w[t] < w[p]'(by omega)

private lemma foldr_max_mem : ∀ {l : List ℕ}, l ≠ [] → l.foldr max 0 ∈ l
  | [], h => absurd rfl h
  | [_], _ => by simp
  | x :: y :: ys, _ => by
    rw [List.foldr_cons]
    rcases max_choice x ((y :: ys).foldr max 0) with h | h
    · rw [h]; exact List.mem_cons_self
    · rw [h]; exact List.mem_cons_of_mem x (foldr_max_mem (List.cons_ne_nil y ys))

private lemma le_foldr_max : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], _, hx => by simp at hx
  | a :: as, x, hx => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_max_left _ _
    · exact (le_foldr_max hx').trans (le_max_right _ _)

private lemma lastLetter_append_right {u v : List ℕ} (hv : v ≠ []) (huv : u ++ v ≠ []) :
    lastLetter (u ++ v) huv = lastLetter v hv := by
  simp [lastLetter_def, List.getLast_append_of_ne_nil _ hv]

/-- Interval characterization of nonempty duplicate-free André I words: `IsAndreIPerm w` holds iff
`lastLetter w hw` is the maximum of `w` and `w` has no forbidden interval `HasBadInterval w`. -/
theorem isAndreIPerm_iff_max_last_and_not_hasBadInterval {w : List ℕ} (hw : w ≠ [])
    (hnd : w.Nodup) :
    IsAndreIPerm w ↔ (∀ x ∈ w, x ≤ lastLetter w hw) ∧ ¬ HasBadInterval w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    subst hn
    by_cases hlen1 : w.length ≤ 1
    · cases w with
      | nil => exact absurd rfl hw
      | cons a rest =>
        have hrest : rest = [] :=
          List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen1; omega)
        subst hrest
        simp only [isAndreIPerm_singleton, lastLetter_singleton, List.mem_singleton, true_iff]
        refine ⟨fun x hx ↦ hx.le, ?_⟩
        rintro ⟨p, r, hr, hpr, _⟩
        simp at hr; omega
    · have hw2 : 2 ≤ w.length := by omega
      let sp := splitMin w hw; let α := sp.1; let m := sp.2.1; let β := sp.2.2
      have happ : w = α ++ [m] ++ β := (splitMin_append w hw).symm
      have happ' : w = α ++ m :: β := by simpa using happ
      have hα_lt : ∀ a ∈ α, m < a := fun a ha ↦ splitMin_lt_left hw ha
      have hβ_lt : ∀ b ∈ β, m < b := fun b hb ↦ splitMin_lt_right hw hnd hb
      have hα_nd : α.Nodup := splitMin_nodup_left hw hnd
      have hβ_nd : β.Nodup := splitMin_nodup_right hw hnd
      have hα_len : α.length < w.length := splitMin_length_left_lt w hw
      have hβ_len : β.length < w.length := splitMin_length_right_lt w hw
      have hw_len_eq : w.length = α.length + 1 + β.length := by
        have h := congrArg List.length happ; simp at h; omega
      have hget_left : ∀ (j : ℕ) (hj : j < α.length), w[j]'(by omega) = α[j]'hj := fun j hj ↦ by
        simp [happ', List.getElem_append_left hj]
      have hget_mid : w[α.length]'(by omega) = m := by simp [happ']
      have hget_right : ∀ (j : ℕ) (hj : j < β.length),
          w[α.length + 1 + j]'(by omega) = β[j]'hj := fun j hj ↦ by
        simp [happ', List.getElem_append_right (by omega : α.length ≤ α.length + 1 + j),
          show α.length + 1 + j - α.length = j + 1 by omega]
      rw [isAndreIPerm_split_iff hw2 hnd happ hα_lt hβ_lt]
      constructor
      · rintro ⟨hAα, hAβ, hβne, hrel⟩
        obtain ⟨hmaxβ, hnbadβ⟩ := (ih β.length hβ_len hβne hβ_nd rfl).mp hAβ
        have hlast_eq : lastLetter w hw = lastLetter β hβne := by
          have hw_eq : w = (α ++ [m]) ++ β := happ
          simpa only [hw_eq] using lastLetter_append_right hβne (hw_eq ▸ hw)
        refine ⟨?_, ?_⟩
        · intro x hx; rw [hlast_eq]; rw [happ] at hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (hxα | rfl) | hxβ
          · obtain ⟨b, hb, hxb⟩ := hrel x hxα; exact hxb.le.trans (hmaxβ b hb)
          · exact (hβ_lt _ (List.getLast_mem hβne)).le
          · exact hmaxβ x hxβ
        · rintro ⟨p, r, hr, hpr, hlt_rp, hmid⟩
          rcases lt_trichotomy r α.length with hr_lt | rfl | hr_gt
          · have hαne : α ≠ [] := List.ne_nil_of_length_pos (by omega)
            refine ((ih α.length hα_len hαne hα_nd rfl).mp hAα).2
              ⟨p, r, hr_lt, hpr, ?_, fun t ht hpt htr ↦ ?_⟩
            · simpa only [hget_left r hr_lt, hget_left p (by omega)] using hlt_rp
            · simpa only [hget_left r hr_lt, hget_left t ht, hget_left p (by omega)] using
                hmid t (by omega) hpt htr
          · have hαne : α ≠ [] := List.ne_nil_of_length_pos (by omega)
            obtain ⟨hmaxα, _⟩ := (ih α.length hα_len hαne hα_nd rfl).mp hAα
            have ht_lt : α.length - 1 < α.length := by omega
            have hmid' := hmid (α.length - 1) (by omega) (by omega) (by omega)
            rw [hget_left _ ht_lt, hget_left p (by omega),
              ← lastLetter_eq_getElem α hαne] at hmid'
            exact absurd (hmaxα α[p] (List.getElem_mem (by omega))) (not_le_of_gt hmid'.2)
          · rcases lt_trichotomy p α.length with hp_lt | rfl | hp_gt
            · have hmid' := hmid α.length (by omega) hp_lt hr_gt; rw [hget_mid] at hmid'
              have hj : r - (α.length + 1) < β.length := by omega
              have hwr : w[r] = β[r - (α.length + 1)]'hj := by
                simpa [show α.length + 1 + (r - (α.length + 1)) = r by omega] using
                  hget_right (r - (α.length + 1)) hj
              rw [hwr] at hmid'
              exact absurd (hβ_lt _ (List.getElem_mem hj)) (not_lt_of_gt hmid'.1)
            · rw [hget_mid] at hlt_rp
              have hj : r - (α.length + 1) < β.length := by omega
              have hwr : w[r] = β[r - (α.length + 1)]'hj := by
                simpa [show α.length + 1 + (r - (α.length + 1)) = r by omega] using
                  hget_right (r - (α.length + 1)) hj
              rw [hwr] at hlt_rp
              exact absurd (hβ_lt _ (List.getElem_mem hj)) (not_lt_of_gt hlt_rp)
            · let p' := p - (α.length + 1); let r' := r - (α.length + 1)
              have hr' : r' < β.length := by omega
              have hp' : p' < β.length := by omega
              refine hnbadβ ⟨p', r', hr', by omega, ?_, fun t' ht' hpt' htr' ↦ ?_⟩
              · have e1 := hget_right r' hr'; have e2 := hget_right p' hp'
                simp only [show α.length + 1 + r' = r by omega,
                  show α.length + 1 + p' = p by omega] at e1 e2
                rwa [← e1, ← e2]
              · have e1 := hget_right r' hr'; have e2 := hget_right t' ht'
                have e3 := hget_right p' hp'
                simp only [show α.length + 1 + r' = r by omega,
                  show α.length + 1 + p' = p by omega] at e1 e3
                rw [← e1, ← e2, ← e3]
                exact hmid (α.length + 1 + t') (by omega) (by omega) (by omega)
      · rintro ⟨hmax, hnbad⟩
        have hβne : β ≠ [] := by
          intro hβ0
          have hαne : α ≠ [] := by
            intro hα0; simp [happ, hα0, hβ0] at hw2
          cases hα : α with
          | nil => exact absurd hα hαne
          | cons a as =>
            have hlast_m : lastLetter w hw = m := by
              simp [lastLetter_def, happ, hβ0]
            have ha_le : a ≤ m := hlast_m ▸ hmax a (by rw [happ, hα]; simp)
            exact absurd (hα_lt a (by rw [hα]; simp)) (not_lt_of_ge ha_le)
        have hlast_eq : lastLetter w hw = lastLetter β hβne := by
          have hw_eq : w = (α ++ [m]) ++ β := happ
          simpa only [hw_eq] using lastLetter_append_right hβne (hw_eq ▸ hw)
        have hAβ : IsAndreIPerm β := by
          refine (ih β.length hβ_len hβne hβ_nd rfl).mpr ⟨?_, ?_⟩
          · intro y hy; rw [← hlast_eq]; exact hmax y (by rw [happ]; simp [hy])
          · rintro ⟨p', r', hr', hpr', hlt', hmid'⟩
            apply hnbad
            refine ⟨α.length + 1 + p', α.length + 1 + r', by omega, by omega, ?_,
              fun t ht hpt htr ↦ ?_⟩
            · rwa [hget_right r' hr', hget_right p' (by omega)]
            · have ht' : t - (α.length + 1) < β.length := by omega
              have et := hget_right (t - (α.length + 1)) ht'
              simp only [show α.length + 1 + (t - (α.length + 1)) = t by omega] at et
              rw [hget_right r' hr', hget_right p' (by omega), et]
              exact hmid' (t - (α.length + 1)) ht' (by omega) (by omega)
        have hrel : ∀ a ∈ α, ∃ b ∈ β, a < b := fun a ha ↦ by
          refine ⟨lastLetter β hβne, List.getLast_mem hβne, ?_⟩
          have hle : a ≤ lastLetter β hβne := hlast_eq ▸ hmax a (by rw [happ]; simp [ha])
          have hne : a ≠ lastLetter β hβne := by
            intro heq
            have hnd' := hnd
            rw [happ', List.nodup_append] at hnd'
            exact hnd'.2.2 a ha (lastLetter β hβne)
              (List.mem_cons_of_mem m (List.getLast_mem hβne)) heq
          exact lt_of_le_of_ne hle hne
        have hAα : IsAndreIPerm α := by
          by_cases hαne : α = []
          · rw [hαne]; exact isAndreIPerm_nil
          · refine (ih α.length hα_len hαne hα_nd rfl).mpr ⟨?_, ?_⟩
            · by_contra hnot
              push Not at hnot
              obtain ⟨x₀, hx₀, hgt₀⟩ := hnot
              let M := α.foldr max 0
              have hM_mem : M ∈ α := foldr_max_mem hαne
              have hM_gt : lastLetter α hαne < M := lt_of_lt_of_le hgt₀ (le_foldr_max hx₀)
              obtain ⟨p, hp, hMp⟩ := List.getElem_of_mem hM_mem
              have hp_ne_last : p ≠ α.length - 1 := by
                intro heq
                have : α[p]'hp = lastLetter α hαne := by
                  rw [lastLetter_eq_getElem α hαne]; simp [heq]
                omega
              apply hnbad
              refine ⟨p, α.length, by omega, by omega, ?_, fun t ht hpt htr ↦ ?_⟩
              · rw [hget_mid, hget_left p hp, hMp]
                exact hα_lt M hM_mem
              · rw [hget_mid, hget_left t htr, hget_left p hp, hMp]
                refine ⟨hα_lt α[t] (List.getElem_mem htr), ?_⟩
                have hle_M : α[t] ≤ M := le_foldr_max (List.getElem_mem htr)
                have hne_M : α[t] ≠ M := by
                  rw [← hMp]
                  exact fun heq ↦ absurd ((List.Nodup.getElem_inj_iff hα_nd).mp heq) (by omega)
                exact lt_of_le_of_ne hle_M hne_M
            · rintro ⟨p, r, hr, hpr, hlt', hmid'⟩
              apply hnbad
              refine ⟨p, r, by omega, hpr, ?_, fun t ht hpt htr ↦ ?_⟩
              · rwa [hget_left r hr, hget_left p (by omega)]
              · have htα : t < α.length := lt_trans htr hr
                rw [hget_left r hr, hget_left t htα, hget_left p (by omega)]
                exact hmid' t htα hpt htr
        exact ⟨hAα, hAβ, hβne, hrel⟩

/-- Predicate packaging the invariant block structure of `ltrFactor w` for duplicate-free André I
words. -/
private def IsAndreIFactorList (blocks : List (List ℕ)) : Prop :=
  (∀ u ∈ blocks, ∃ hu : u ≠ [],
    u.Nodup ∧ IsAndreIPerm u ∧
    (∀ x ∈ u, firstLetter u hu ≤ x) ∧ (∀ x ∈ u, x ≤ lastLetter u hu)) ∧
  (∀ u ∈ blocks.tail, 2 ≤ u.length) ∧
  (blocks.map (fun u ↦ u.headD 0)).Pairwise (· > ·) ∧
  (blocks.map (fun u ↦ u.getLastD 0)).Pairwise (· < ·)

private lemma isAndreIFactorList_ltrFactor {w : List ℕ} (hnd : w.Nodup) (hA : IsAndreIPerm w) :
    IsAndreIFactorList (ltrFactor w) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    subst hn
    by_cases hw : w = []
    · subst hw; simp [IsAndreIFactorList]
    · by_cases hlen1 : w.length ≤ 1
      · cases w with
        | nil => exact absurd rfl hw
        | cons a rest =>
          have hrest : rest = [] :=
            List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen1; omega)
          subst hrest
          rw [ltrFactor_singleton]
          refine ⟨?_, by simp, by simp, by simp⟩
          intro u hu
          simp only [List.mem_singleton] at hu; subst hu
          exact ⟨List.cons_ne_nil a [], List.nodup_singleton a, isAndreIPerm_singleton a,
            by simp, by simp⟩
      · have hw2 : 2 ≤ w.length := by omega
        let sp := splitMin w hw
        let α := sp.1; let m := sp.2.1; let β := sp.2.2
        have happ : w = α ++ [m] ++ β := (splitMin_append w hw).symm
        have happ' : w = α ++ m :: β := by simpa using happ
        have hα_lt : ∀ a ∈ α, m < a := fun a ha ↦ splitMin_lt_left hw ha
        have hβ_lt : ∀ b ∈ β, m < b := fun b hb ↦ splitMin_lt_right hw hnd hb
        obtain ⟨hAα, hAβ, hβne, hrel⟩ :=
          (isAndreIPerm_split_iff hw2 hnd happ hα_lt hβ_lt).mp hA
        have hltr : ltrFactor w = ltrFactor α ++ [m :: β] := by
          rw [happ']
          exact ltrFactor_split_min_append hα_lt (fun b hb ↦ (hβ_lt b hb).le)
        have hmb_nd : (m :: β).Nodup := by
          have h := hnd; rw [happ', List.nodup_append] at h; exact h.2.1
        have hmb_A : IsAndreIPerm (m :: β) := by
          have hlen_mb : 2 ≤ (m :: β).length := by
            have := List.length_pos_of_ne_nil hβne; simp; omega
          exact (isAndreIPerm_split_iff hlen_mb hmb_nd (α := []) (m := m) (β := β)
            (by simp) (by simp) hβ_lt).mpr ⟨isAndreIPerm_nil, hAβ, hβne, by simp⟩
        have hmb_max : ∀ x ∈ m :: β, x ≤ lastLetter (m :: β) (List.cons_ne_nil m β) :=
          ((isAndreIPerm_iff_max_last_and_not_hasBadInterval
            (List.cons_ne_nil m β) hmb_nd).mp hmb_A).1
        have hihα := ih α.length (splitMin_length_left_lt w hw)
          (splitMin_nodup_left hw hnd) hAα rfl
        rw [hltr]
        refine ⟨?_, ?_, hltr ▸ ltrFactor_heads_pairwise_gt w, ?_⟩
        · intro u hu
          rcases List.mem_append.mp hu with huα | humb
          · exact hihα.1 u huα
          · simp only [List.mem_singleton] at humb; subst humb
            refine ⟨List.cons_ne_nil m β, hmb_nd, hmb_A, ?_, hmb_max⟩
            intro x hx
            simp only [firstLetter_cons]
            rcases List.mem_cons.mp hx with rfl | hxβ
            · exact le_rfl
            · exact (hβ_lt x hxβ).le
        · intro u hu
          cases hα_ltr : ltrFactor α with
          | nil =>
            rw [hα_ltr] at hu; simp at hu
          | cons u0 us =>
            rw [hα_ltr, List.cons_append, List.tail_cons, List.mem_append] at hu
            rcases hu with hus | humb
            · exact hihα.2.1 u (by rw [hα_ltr]; exact hus)
            · simp only [List.mem_singleton] at humb; subst humb
              have := List.length_pos_of_ne_nil hβne; simp; omega
        · rw [List.map_append, List.pairwise_append]
          refine ⟨hihα.2.2.2, by simp, ?_⟩
          intro x hx y hy
          simp only [List.map_singleton, List.mem_singleton] at hy
          subst hy
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
          obtain ⟨hune, _, _, _, humax⟩ := hihα.1 u hu
          have hlast_u_mem_α : lastLetter u hune ∈ α := by
            rw [← ltrFactor_flatten α, List.mem_flatten]
            exact ⟨u, hu, List.getLast_mem hune⟩
          obtain ⟨b, hb, hub⟩ := hrel (lastLetter u hune) hlast_u_mem_α
          rw [getLastD_eq_lastLetter hune, getLastD_eq_lastLetter (List.cons_ne_nil m β)]
          exact lt_of_lt_of_le hub (hmb_max b (List.mem_cons_of_mem m hb))

private lemma isAndreIPerm_flatten_of_isAndreIFactorList {blocks : List (List ℕ)}
    (hnd : blocks.flatten.Nodup) (hf : IsAndreIFactorList blocks) :
    IsAndreIPerm blocks.flatten := by
  induction blocks using List.reverseRecOn with
  | nil => simp
  | append_singleton init u ih =>
    by_cases hinit : init = []
    · subst hinit
      simp only [List.nil_append, List.flatten_singleton]
      obtain ⟨_, hAu, _⟩ := (hf.1 u List.mem_cons_self).choose_spec
      exact hAu
    · have hu_mem : u ∈ init ++ [u] := by simp
      obtain ⟨hune, hund, hAu, humin, humax⟩ := hf.1 u hu_mem
      have hu_tail : u ∈ (init ++ [u]).tail := by
        cases init with
        | nil => exact absurd rfl hinit
        | cons v vs => simp
      have hu_len2 : 2 ≤ u.length := hf.2.1 u hu_tail
      cases u with
      | nil => exact absurd rfl hune
      | cons m β =>
        have hβne : β ≠ [] := by
          intro hβ0; simp [hβ0] at hu_len2
        have hflat : (init ++ [m :: β]).flatten = init.flatten ++ [m] ++ β := by
          simp [List.flatten_append]
        have hα_lt : ∀ a ∈ init.flatten, m < a := by
          intro a ha
          obtain ⟨v, hv, hav⟩ := List.mem_flatten.mp ha
          obtain ⟨hvne, _, _, hvmin, _⟩ := hf.1 v (List.mem_append_left _ hv)
          have hdec := hf.2.2.1
          rw [List.map_append, List.pairwise_append] at hdec
          have hm_lt_v : m < v.headD 0 :=
            hdec.2.2 (v.headD 0) (List.mem_map_of_mem hv) m (by simp)
          rw [headD_eq_firstLetter hvne] at hm_lt_v
          exact lt_of_lt_of_le hm_lt_v (hvmin a hav)
        have hβ_lt : ∀ b ∈ β, m < b := by
          intro b hb
          have hle : m ≤ b := humin b (List.mem_cons_of_mem m hb)
          have hne : m ≠ b := fun heq ↦ (List.nodup_cons.mp hund).1 (heq ▸ hb)
          exact lt_of_le_of_ne hle hne
        have hAβ : IsAndreIPerm β := by
          exact ((isAndreIPerm_split_iff hu_len2 hund (α := []) (m := m) (β := β)
            (by simp) (by simp) hβ_lt).mp hAu).2.1
        have hinit_f : IsAndreIFactorList init := by
          refine ⟨fun v hv ↦ hf.1 v (List.mem_append_left _ hv), ?_, ?_, ?_⟩
          · intro v hv
            cases init with
            | nil => simp at hv
            | cons v0 vs =>
              exact hf.2.1 v (by
                simp only [List.cons_append, List.tail_cons]
                exact List.mem_append_left _ hv)
          · have h := hf.2.2.1; rw [List.map_append, List.pairwise_append] at h; exact h.1
          · have h := hf.2.2.2; rw [List.map_append, List.pairwise_append] at h; exact h.1
        have hinit_nd : init.flatten.Nodup := by
          rw [List.flatten_append] at hnd; exact (List.nodup_append.mp hnd).1
        have hlen_tot : 2 ≤ (init.flatten ++ [m] ++ β).length := by
          have := List.length_pos_of_ne_nil hβne; simp; omega
        rw [hflat]
        refine (isAndreIPerm_split_iff hlen_tot (hflat ▸ hnd) rfl hα_lt hβ_lt).mpr
          ⟨ih hinit_nd hinit_f, hAβ, hβne, ?_⟩
        intro a ha
        obtain ⟨v, hv, hav⟩ := List.mem_flatten.mp ha
        obtain ⟨hvne, _, _, _, hvmax⟩ := hf.1 v (List.mem_append_left _ hv)
        have hinc := hf.2.2.2
        rw [List.map_append, List.pairwise_append] at hinc
        have hv_lt_mb : v.getLastD 0 < (m :: β).getLastD 0 :=
          hinc.2.2 (v.getLastD 0) (List.mem_map_of_mem hv) ((m :: β).getLastD 0) (by simp)
        have hgd_v : v.getLastD 0 = lastLetter v hvne := getLastD_eq_lastLetter hvne 0
        have hgd_mb : (m :: β).getLastD 0 = lastLetter β hβne := by
          rw [getLastD_eq_lastLetter (List.cons_ne_nil m β) 0, lastLetter_def, lastLetter_def,
            List.getLast_cons hβne]
        rw [hgd_v, hgd_mb] at hv_lt_mb
        exact ⟨lastLetter β hβne, List.getLast_mem hβne, lt_of_le_of_lt (hvmax a hav) hv_lt_mb⟩

private lemma revCompWord_length (n : ℕ) (u : List ℕ) :
    (revCompWord n u).length = u.length := by simp [revCompWord]

private lemma revCompWord_ne_nil {n : ℕ} {u : List ℕ} (hu : u ≠ []) :
    revCompWord n u ≠ [] := by
  intro h; have := congrArg List.length h; rw [revCompWord_length] at this
  exact hu (List.eq_nil_of_length_eq_zero this)

private lemma revCompWord_involutive {n : ℕ} {u : List ℕ} (hbnd : ∀ x ∈ u, 1 ≤ x ∧ x ≤ n) :
    revCompWord n (revCompWord n u) = u := by
  simp only [revCompWord, List.map_reverse, List.reverse_reverse, List.map_map]
  refine (List.map_congr_left fun x hx ↦ ?_).trans (List.map_id _)
  have := hbnd x hx; dsimp only [Function.comp_apply, id_eq]; omega

private lemma getElem_revCompWord (n : ℕ) (u : List ℕ) (i : ℕ)
    (hi : i < (revCompWord n u).length) :
    (revCompWord n u)[i] =
      n + 1 - u[u.length - 1 - i]'(by rw [revCompWord_length] at hi; omega) := by
  simp [revCompWord]

private lemma firstLetter_revCompWord {n : ℕ} {u : List ℕ} (hu : u ≠ []) :
    firstLetter (revCompWord n u) (revCompWord_ne_nil hu) = n + 1 - lastLetter u hu := by
  rw [firstLetter_eq_getElem_zero, getElem_revCompWord, lastLetter_eq_getElem]; rfl

private lemma lastLetter_revCompWord {n : ℕ} {u : List ℕ} (hu : u ≠ []) :
    lastLetter (revCompWord n u) (revCompWord_ne_nil hu) = n + 1 - firstLetter u hu := by
  have hpos : 0 < u.length := List.length_pos_of_ne_nil hu
  rw [lastLetter_eq_getElem, getElem_revCompWord]
  simp only [revCompWord_length, show u.length - 1 - (u.length - 1) = 0 by omega,
    ← firstLetter_eq_getElem_zero u hu]

private lemma hasBadInterval_revCompWord_iff {n : ℕ} {u : List ℕ}
    (hbnd : ∀ x ∈ u, 1 ≤ x ∧ x ≤ n) :
    HasBadInterval (revCompWord n u) ↔ HasBadInterval u := by
  have hdir : ∀ {v : List ℕ}, (∀ x ∈ v, 1 ≤ x ∧ x ≤ n) →
      HasBadInterval v → HasBadInterval (revCompWord n v) := by
    intro v hvb ⟨p, r, hr, hpr, hlt_rp, hmid⟩
    let p' := v.length - 1 - r; let r' := v.length - 1 - p
    have hr' : r' < (revCompWord n v).length := by rw [revCompWord_length]; omega
    refine ⟨p', r', hr', by omega, ?_, fun t' ht' hpt' htr' ↦ ?_⟩
    · rw [getElem_revCompWord, getElem_revCompWord]
      have hp_b := hvb v[p] (List.getElem_mem (by omega))
      have hr_b := hvb v[r] (List.getElem_mem hr)
      simp only [show v.length - 1 - r' = p by omega, show v.length - 1 - p' = r by omega]
      omega
    · rw [revCompWord_length] at ht'
      rw [getElem_revCompWord, getElem_revCompWord, getElem_revCompWord]
      simp only [show v.length - 1 - r' = p by omega, show v.length - 1 - p' = r by omega]
      have ht_b := hvb v[v.length - 1 - t'] (List.getElem_mem (by omega))
      have hp_b := hvb v[p] (List.getElem_mem (by omega))
      have hr_b := hvb v[r] (List.getElem_mem hr)
      have hm := hmid (v.length - 1 - t') (by omega) (by omega) (by omega)
      exact ⟨by omega, by omega⟩
  refine ⟨fun h ↦ ?_, hdir hbnd⟩
  have hbnd' : ∀ y ∈ revCompWord n u, 1 ≤ y ∧ y ≤ n := by
    intro y hy; simp only [revCompWord, List.mem_map, List.mem_reverse] at hy
    obtain ⟨x, hx, rfl⟩ := hy; have := hbnd x hx; omega
  have h2 := hdir hbnd' h
  rwa [revCompWord_involutive hbnd] at h2

private lemma pairwise_map_sub_flip {l : List ℕ} {R₁ R₂ : ℕ → ℕ → Prop} (f : ℕ → ℕ)
    (hflip : ∀ a ∈ l, ∀ b ∈ l, R₁ a b → R₂ (f a) (f b)) (hp : l.Pairwise R₁) :
    (l.map f).Pairwise R₂ := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.pairwise_cons] at hp
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih (fun x hx y hy ↦ hflip x (List.mem_cons_of_mem a hx)
      y (List.mem_cons_of_mem a hy)) hp.2⟩
    intro y hy; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact hflip a List.mem_cons_self b (List.mem_cons_of_mem a hb) (hp.1 b hb)

private lemma isAndreIFactorList_map_revCompWord {n : ℕ} {w : List ℕ}
    (hw_perm : IsPermOf (posRange n) w) (hA : IsAndreIPerm w) :
    IsAndreIFactorList ((ltrFactor w).map (revCompWord n)) := by
  have hf := isAndreIFactorList_ltrFactor hw_perm.nodup hA
  have hbnd_u : ∀ u ∈ ltrFactor w, ∀ x ∈ u, 1 ≤ x ∧ x ≤ n := fun u hu x hx ↦ by
    have hxw : x ∈ w := by rw [← ltrFactor_flatten w, List.mem_flatten]; exact ⟨u, hu, hx⟩
    exact mem_posRange_iff.mp ((hw_perm.mem_iff x).mp hxw)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hune, hund, hAu, humin, humax⟩ := hf.1 u hu
    have hub := hbnd_u u hu
    have hvne : revCompWord n u ≠ [] := revCompWord_ne_nil hune
    have hvnd : (revCompWord n u).Nodup := by
      refine (List.nodup_reverse.mpr hund).map_on fun a ha b hb heq ↦ ?_
      have ha' := hub a (List.mem_reverse.mp ha)
      have hb' := hub b (List.mem_reverse.mp hb)
      omega
    have hvmin : ∀ y ∈ revCompWord n u, firstLetter (revCompWord n u) hvne ≤ y := by
      intro y hy; rw [firstLetter_revCompWord hune]
      simp only [revCompWord, List.mem_map, List.mem_reverse] at hy
      obtain ⟨x, hx, rfl⟩ := hy; have := humax x hx; omega
    have hvmax : ∀ y ∈ revCompWord n u, y ≤ lastLetter (revCompWord n u) hvne := by
      intro y hy; rw [lastLetter_revCompWord hune]
      simp only [revCompWord, List.mem_map, List.mem_reverse] at hy
      obtain ⟨x, hx, rfl⟩ := hy; have := humin x hx; omega
    have hnbad_u : ¬ HasBadInterval u :=
      ((isAndreIPerm_iff_max_last_and_not_hasBadInterval hune hund).mp hAu).2
    have hAv : IsAndreIPerm (revCompWord n u) :=
      (isAndreIPerm_iff_max_last_and_not_hasBadInterval hvne hvnd).mpr
        ⟨hvmax, fun h ↦ hnbad_u ((hasBadInterval_revCompWord_iff hub).mp h)⟩
    exact ⟨hvne, hvnd, hAv, hvmin, hvmax⟩
  · intro v hv
    cases hl : ltrFactor w with
    | nil => simp [hl] at hv
    | cons u0 us =>
      rw [hl, List.map_cons, List.tail_cons] at hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      rw [revCompWord_length]; exact hf.2.1 u (by rw [hl]; exact hu)
  · have hmap_eq : ((ltrFactor w).map (revCompWord n)).map (fun v ↦ v.headD 0) =
        ((ltrFactor w).map (fun u ↦ u.getLastD 0)).map (fun x ↦ n + 1 - x) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun u hu ↦ ?_
      obtain ⟨hune, _⟩ := hf.1 u hu
      have hvne : revCompWord n u ≠ [] := revCompWord_ne_nil hune
      dsimp only [Function.comp_apply]
      rw [headD_eq_firstLetter hvne, getLastD_eq_lastLetter hune 0, firstLetter_revCompWord hune]
    rw [hmap_eq]
    have hub_last : ∀ x ∈ (ltrFactor w).map (fun u ↦ u.getLastD 0), 1 ≤ x ∧ x ≤ n := by
      intro x hx; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hune, _⟩ := hf.1 u hu
      rw [getLastD_eq_lastLetter hune 0]
      exact hbnd_u u hu _ (List.getLast_mem hune)
    exact pairwise_map_sub_flip (fun x ↦ n + 1 - x)
      (fun a ha b hb hab ↦ by have := hub_last a ha; have := hub_last b hb; omega) hf.2.2.2
  · have hmap_eq : ((ltrFactor w).map (revCompWord n)).map (fun v ↦ v.getLastD 0) =
        ((ltrFactor w).map (fun u ↦ u.headD 0)).map (fun x ↦ n + 1 - x) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun u hu ↦ ?_
      obtain ⟨hune, _⟩ := hf.1 u hu
      have hvne : revCompWord n u ≠ [] := revCompWord_ne_nil hune
      dsimp only [Function.comp_apply]
      rw [getLastD_eq_lastLetter hvne 0, headD_eq_firstLetter hune, lastLetter_revCompWord hune]
    rw [hmap_eq]
    have hub_head : ∀ x ∈ (ltrFactor w).map (fun u ↦ u.headD 0), 1 ≤ x ∧ x ≤ n := by
      intro x hx; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hune, _⟩ := hf.1 u hu
      rw [headD_eq_firstLetter hune, firstLetter_def]
      exact hbnd_u u hu _ (List.head_mem hune)
    exact pairwise_map_sub_flip (fun x ↦ n + 1 - x)
      (fun a ha b hb hab ↦ by have := hub_head a ha; have := hub_head b hb; omega) hf.2.2.1

/-- For any André I permutation `w ∈ andreIPermsN n`, the canonical factorization of
`foataHanG n w` is obtained by applying `revCompWord n` to each factor of `ltrFactor w`. -/
theorem ltrFactor_foataHanG {n : ℕ} {w : List ℕ} (hw : w ∈ andreIPermsN n) :
    ltrFactor (foataHanG n w) = (ltrFactor w).map (revCompWord n) := by
  obtain ⟨hw_perm, hA⟩ := mem_andreIPermsN_iff.mp hw
  have hf := isAndreIFactorList_map_revCompWord hw_perm hA
  rw [foataHanG]
  refine ltrFactor_eq_of_blocks (fun v hv ↦ (hf.1 v hv).1) ?_ hf.2.2.1
  intro v hv hvne y hy
  obtain ⟨hvne', _, _, hvmin, _⟩ := hf.1 v hv
  simpa only [firstLetter_def] using hvmin y hy

/-- The map `foataHanG n` is an involution on `andreIPermsN n`. -/
theorem foataHanG_involutive {n : ℕ} {w : List ℕ} (hw : w ∈ andreIPermsN n) :
    foataHanG n (foataHanG n w) = w := by
  obtain ⟨hw_perm, _⟩ := mem_andreIPermsN_iff.mp hw
  rw [foataHanG, ltrFactor_foataHanG hw, List.map_map]
  have hmap_id : (ltrFactor w).map (revCompWord n ∘ revCompWord n) = ltrFactor w := by
    refine (List.map_congr_left fun u hu ↦ ?_).trans (List.map_id _)
    dsimp only [Function.comp_apply, id_eq]
    refine revCompWord_involutive fun x hx ↦ ?_
    have hxw : x ∈ w := by rw [← ltrFactor_flatten w, List.mem_flatten]; exact ⟨u, hu, hx⟩
    exact mem_posRange_iff.mp ((hw_perm.mem_iff x).mp hxw)
  rw [hmap_id, ltrFactor_flatten]

private lemma perm_flatten_map_revCompWord (n : ℕ) :
    ∀ (blocks : List (List ℕ)),
      List.Perm ((blocks.map (revCompWord n)).flatten)
        (blocks.flatten.map (fun x ↦ n + 1 - x))
  | [] => List.Perm.nil
  | u :: bs => by
    simp only [List.map_cons, List.flatten_cons, List.map_append]
    refine List.Perm.append ?_ (perm_flatten_map_revCompWord n bs)
    rw [revCompWord]; exact List.Perm.map _ (List.reverse_perm u)

/-- The map `foataHanG n` maps `andreIPermsN n` into `andreIPermsN n`. -/
theorem foataHanG_mem_andreIPermsN {n : ℕ} {w : List ℕ} (hw : w ∈ andreIPermsN n) :
    foataHanG n w ∈ andreIPermsN n := by
  obtain ⟨hw_perm, hA⟩ := mem_andreIPermsN_iff.mp hw
  have hp : List.Perm (foataHanG n w) (w.map (fun x ↦ n + 1 - x)) := by
    simpa only [foataHanG, ltrFactor_flatten] using perm_flatten_map_revCompWord n (ltrFactor w)
  have hbnd : ∀ x ∈ w, 1 ≤ x ∧ x ≤ n :=
    fun x hx ↦ mem_posRange_iff.mp ((hw_perm.mem_iff x).mp hx)
  have hnd_map : (w.map (fun x ↦ n + 1 - x)).Nodup := by
    refine hw_perm.nodup.map_on fun a ha b hb heq ↦ ?_
    have := hbnd a ha; have := hbnd b hb; omega
  have hnd_g : (foataHanG n w).Nodup := hp.nodup_iff.mpr hnd_map
  have hperm_g : IsPermOf (posRange n) (foataHanG n w) := by
    refine ⟨hnd_g, ?_⟩
    ext y; rw [List.mem_toFinset, hp.mem_iff, List.mem_map, mem_posRange_iff]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; have := hbnd x hx; omega, fun ⟨hy1, hyn⟩ ↦ ?_⟩
    exact ⟨n + 1 - y, (hw_perm.mem_iff _).mpr (mem_posRange_iff.mpr ⟨by omega, by omega⟩),
      by omega⟩
  exact mem_andreIPermsN_iff.mpr ⟨hperm_g,
    isAndreIPerm_flatten_of_isAndreIFactorList hnd_g
      (isAndreIFactorList_map_revCompWord hw_perm hA)⟩

/-- Self-inverse bijection on `andreIPermsN n` induced by `foataHanG n`. -/
def foataHanGEquiv (n : ℕ) :
    { w : List ℕ // w ∈ andreIPermsN n } ≃ { w : List ℕ // w ∈ andreIPermsN n } where
  toFun w := ⟨foataHanG n w.1, foataHanG_mem_andreIPermsN w.2⟩
  invFun w := ⟨foataHanG n w.1, foataHanG_mem_andreIPermsN w.2⟩
  left_inv w := subtype_list_ext (foataHanG_involutive w.2)
  right_inv w := subtype_list_ext (foataHanG_involutive w.2)

@[simp] theorem foataHanGEquiv_apply_coe (n : ℕ)
    (w : { w : List ℕ // w ∈ andreIPermsN n }) :
    (foataHanGEquiv n w).1 = foataHanG n w.1 := by
  rw [foataHanGEquiv]; rfl

@[simp] theorem foataHanGEquiv_symm_apply_coe (n : ℕ)
    (w : { w : List ℕ // w ∈ andreIPermsN n }) :
    ((foataHanGEquiv n).symm w).1 = foataHanG n w.1 := by
  rw [foataHanGEquiv]; rfl

private lemma spike_of_ltrFactor_cons {z u₀ : List ℕ} {us : List (List ℕ)}
    (hz : z ≠ []) (hu₀ : u₀ ≠ []) (h : ltrFactor z = u₀ :: us) :
    spike z hz = lastLetter u₀ hu₀ := by
  rw [spike_eq_lastLetter_head_ltrFactor z hz, lastLetter_def, lastLetter_def]
  have h1 : ∀ (l : List (List ℕ)) (hl : l ≠ []) (hne : l.head hl ≠ []),
      l = u₀ :: us → (l.head hl).getLast hne = u₀.getLast hu₀ := by
    rintro _ _ _ rfl; rfl
  exact h1 (ltrFactor z) _ _ h

/-- For `1 ≤ n` and any `w ∈ andreIPermsN n`, the spike of `foataHanG n w` equals
`n + 1 - firstLetter w`. -/
theorem spike_foataHanG {n : ℕ} (hn : 1 ≤ n) {w : List ℕ} (hw : w ∈ andreIPermsN n) :
    spike (foataHanG n w) (ne_nil_of_mem_andreIPermsN hn (foataHanG_mem_andreIPermsN hw)) =
      n + 1 - firstLetter w (ne_nil_of_mem_andreIPermsN hn hw) := by
  have hwne := ne_nil_of_mem_andreIPermsN hn hw
  have hgne := ne_nil_of_mem_andreIPermsN hn (foataHanG_mem_andreIPermsN hw)
  cases hltr : ltrFactor w with
  | nil => exact absurd (ltrFactor_flatten w ▸ congrArg List.flatten hltr) hwne
  | cons u₀ us =>
    have hu₀ : u₀ ≠ [] := ne_nil_of_mem_ltrFactor (hltr ▸ List.mem_cons_self)
    have hltr_g : ltrFactor (foataHanG n w) = revCompWord n u₀ :: us.map (revCompWord n) := by
      rw [ltrFactor_foataHanG hw, hltr, List.map_cons]
    rw [spike_of_ltrFactor_cons hgne (revCompWord_ne_nil hu₀) hltr_g, lastLetter_revCompWord hu₀]
    congr 1
    have hflat : w = u₀ ++ us.flatten := by
      have hf := ltrFactor_flatten w; rw [hltr, List.flatten_cons] at hf; exact hf.symm
    cases u₀ with
    | nil => exact absurd rfl hu₀
    | cons a rest =>
      have h1 : ∀ (z : List ℕ) (hz : z ≠ []), z = (a :: rest) ++ us.flatten →
          firstLetter z hz = a := by rintro _ _ rfl; rfl
      exact (h1 w hwne hflat).symm

private def desPos : List ℕ → ℕ
  | [] | [_] => 0
  | a :: b :: rest => (if b < a then 1 else 0) + desPos (b :: rest)

private lemma mem_tail_of_mem_desbot {b : ℕ} {rest : List ℕ} {x : ℕ}
    (hx : x ∈ desbot (b :: rest)) : x ∈ rest := by
  obtain ⟨i, hi, rfl, _⟩ := (mem_desbot_iff (b :: rest) x).mp hx
  simp only [List.length_cons, List.getElem_cons_succ] at hi ⊢
  exact List.getElem_mem (by omega)

private lemma des_eq_desPos_of_nodup : ∀ {w : List ℕ}, w.Nodup → des w = desPos w
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hnd => by
    have hnd_tail : (b :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have hb_not_rest : b ∉ rest := (List.nodup_cons.mp hnd_tail).1
    have hb_not_des : b ∉ desbot (b :: rest) :=
      fun hb ↦ hb_not_rest (mem_tail_of_mem_desbot hb)
    rw [des_def, desPos, ← des_eq_desPos_of_nodup hnd_tail, des_def]
    change (if b < a then insert b (desbot (b :: rest)) else desbot (b :: rest)).card =
      (if b < a then 1 else 0) + (desbot (b :: rest)).card
    split_ifs <;> simp [hb_not_des, Nat.add_comm]

private lemma desPos_append :
    ∀ {u v : List ℕ} (hu : u ≠ []) (hv : v ≠ []),
      desPos (u ++ v) =
        desPos u + (if firstLetter v hv < lastLetter u hu then 1 else 0) + desPos v
  | [], _, hu, _ => absurd rfl hu
  | [_], [], _, hv => absurd rfl hv
  | [a], c :: cs, _, _ => by
    simp only [List.cons_append, List.nil_append, desPos, firstLetter_cons, lastLetter_singleton,
      Nat.zero_add]
    rfl
  | a :: b :: us, v, _, hv => by
    have hbu : b :: us ≠ [] := List.cons_ne_nil b us
    have hlast : lastLetter (a :: b :: us) (List.cons_ne_nil a (b :: us)) =
        lastLetter (b :: us) hbu := by simp [lastLetter_def, List.getLast_cons hbu]
    change (if b < a then 1 else 0) + desPos ((b :: us) ++ v) =
      ((if b < a then 1 else 0) + desPos (b :: us)) +
        (if firstLetter v hv < lastLetter (a :: b :: us) (List.cons_ne_nil a (b :: us))
          then 1 else 0) + desPos v
    rw [desPos_append hbu hv, hlast]
    omega

private lemma desPos_revCompWord (n : ℕ) :
    ∀ {u : List ℕ}, (∀ x ∈ u, 1 ≤ x ∧ x ≤ n) → desPos (revCompWord n u) = desPos u
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: us, hbnd => by
    have hbu : b :: us ≠ [] := List.cons_ne_nil b us
    have hbnd_tail : ∀ x ∈ b :: us, 1 ≤ x ∧ x ≤ n :=
      fun x hx ↦ hbnd x (List.mem_cons_of_mem a hx)
    have hrc_eq : revCompWord n (a :: b :: us) = revCompWord n (b :: us) ++ [n + 1 - a] := by
      simp [revCompWord]
    have hrc_ne : revCompWord n (b :: us) ≠ [] := revCompWord_ne_nil hbu
    rw [hrc_eq, desPos_append hrc_ne (List.cons_ne_nil _ []),
      desPos_revCompWord n hbnd_tail, lastLetter_revCompWord hbu]
    have ha := hbnd a List.mem_cons_self
    have hb := hbnd b (List.mem_cons_of_mem a List.mem_cons_self)
    have hiff : (n + 1 - a < n + 1 - b) ↔ b < a := by omega
    simp only [firstLetter_cons, desPos, hiff]
    omega

private lemma isAndreIFactorList_cons_tail {u : List ℕ} {bs : List (List ℕ)}
    (hf : IsAndreIFactorList (u :: bs)) : IsAndreIFactorList bs :=
  ⟨fun v hv ↦ hf.1 v (List.mem_cons_of_mem u hv),
    fun v hv ↦ by cases bs with | nil => simp at hv | cons v₀ _ =>
      exact hf.2.1 v (List.mem_cons_of_mem v₀ hv),
    (List.pairwise_cons.mp hf.2.2.1).2, (List.pairwise_cons.mp hf.2.2.2).2⟩

private lemma desPos_flatten_of_isAndreIFactorList :
    ∀ {blocks : List (List ℕ)}, IsAndreIFactorList blocks →
      desPos blocks.flatten = (blocks.length - 1) + (blocks.map desPos).sum
  | [], _ => by simp [desPos]
  | [u], _ => by simp
  | u :: v :: bs, hf => by
    obtain ⟨hu, _, _, humin, _⟩ := hf.1 u List.mem_cons_self
    obtain ⟨hv, _⟩ := hf.1 v (List.mem_cons_of_mem u List.mem_cons_self)
    have hflat_ne : (v :: bs).flatten ≠ [] := by
      cases v with | nil => exact absurd rfl hv | cons b _ => exact List.cons_ne_nil b _
    have hfirst_eq : firstLetter (v :: bs).flatten hflat_ne = firstLetter v hv := by
      cases v with | nil => exact absurd rfl hv | cons _ _ => rfl
    have hv_lt_u : firstLetter v hv < firstLetter u hu := by
      have hdec := (List.pairwise_cons.mp hf.2.2.1).1 (v.headD 0) (by simp)
      dsimp only at hdec
      rwa [headD_eq_firstLetter hu, headD_eq_firstLetter hv] at hdec
    have hlt_b : firstLetter (v :: bs).flatten hflat_ne < lastLetter u hu := by
      rw [hfirst_eq]; exact lt_of_lt_of_le hv_lt_u (humin _ (List.getLast_mem hu))
    have hih := desPos_flatten_of_isAndreIFactorList (isAndreIFactorList_cons_tail hf)
    rw [List.flatten_cons, desPos_append hu hflat_ne,
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt_b h), hih]
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- The involution `foataHanG n` preserves the descent statistic `des` on `andreIPermsN n`. -/
theorem des_foataHanG {n : ℕ} {w : List ℕ} (hw : w ∈ andreIPermsN n) :
    des (foataHanG n w) = des w := by
  obtain ⟨hw_perm, hA⟩ := mem_andreIPermsN_iff.mp hw
  have hg := foataHanG_mem_andreIPermsN hw
  rw [des_eq_desPos_of_nodup (mem_andreIPermsN_iff.mp hg).1.nodup,
    des_eq_desPos_of_nodup hw_perm.nodup]
  have hf_w := isAndreIFactorList_ltrFactor hw_perm.nodup hA
  have hf_g := isAndreIFactorList_map_revCompWord hw_perm hA
  have hw_eq : desPos w = (ltrFactor w).length - 1 + ((ltrFactor w).map desPos).sum := by
    simpa only [ltrFactor_flatten] using desPos_flatten_of_isAndreIFactorList hf_w
  rw [foataHanG, desPos_flatten_of_isAndreIFactorList hf_g, hw_eq]
  simp only [List.length_map, List.map_map]
  congr 2
  refine List.map_congr_left fun u hu ↦ desPos_revCompWord n fun x hx ↦ ?_
  have hxw : x ∈ w := by rw [← ltrFactor_flatten w, List.mem_flatten]; exact ⟨u, hu, hx⟩
  exact mem_posRange_iff.mp ((hw_perm.mem_iff x).mp hxw)

end FoataHanG

end Papers.arxiv_2608_11771
