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

public import Papers.arxiv_2601_15814.CyclePeriodicity
public import Mathlib.Data.Fintype.Fin

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Rotate

/-!
# Critical Rotation Extraction (`arXiv:2601.15814`)

Critical rotation extraction from cycles of an optimal cycle cover `CYC(G_S)` and validity of
the extracted string set `A = {x_C}` for Section 2.2 of Ryosuke Yamano and Tetsuo Shibuya,
*"Improved Approximation Ratios for the Shortest Common Superstring Problem with Reverse
Complements"* (`arXiv:2601.15814`, `main.tex` lines 382–392).

## Main results

* `extract_critical_rotation`: Lemma 9 (Breslauer–Jiang–Jiang 1997 / Kaplan–Shafrir 2005,
  `lm:extract critical rotation from cycle`, `main.tex` lines 382–392).
* `isValidInstance_criticalSet`: the extracted critical-rotation set `A = {x_C}` is a valid
  substring-free, reverse-complement-disjoint SCS-RC instance whose strings are pairwise
  inequivalent even modulo reverse complement.
-/

namespace Papers.arxiv_2601_15814

public section

variable {α : Type*} [DecidableEq α]

/-! ### Cumulative prefix distance along a cycle -/

/-- Cumulative prefix distance along the first `t` edges of a cycle `c`. -/
private def cyclePrefixDist (c : List (List α)) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    match c.rotate t with
    | [] => cyclePrefixDist c t
    | x :: rest =>
      cyclePrefixDist c t + dist x (((x :: rest).rotate 1).head (by simp))

private theorem cycleFactor_rotate_eq (c : List (List α)) (t : ℕ) :
    cycleFactor (c.rotate t) = (cycleFactor c).rotate (cyclePrefixDist c t) := by
  induction t with
  | zero => simp [cyclePrefixDist]
  | succ m ih =>
    cases hrot : c.rotate m with
    | nil =>
      have hc : c = [] := by simpa using List.rotate_eq_nil_iff.mp hrot
      subst hc
      have hcf0 : cycleFactor ([] : List (List α)) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [cycleFactor_length]; simp)
      simp [hcf0]
    | cons x rest =>
      have hrot1 : c.rotate (m + 1) = (x :: rest).rotate 1 := by
        rw [← List.rotate_rotate, hrot]
      have hcpd : cyclePrefixDist c (m + 1) =
          cyclePrefixDist c m + dist x (((x :: rest).rotate 1).head (by simp)) := by
        simp only [cyclePrefixDist, hrot]
      rw [hrot1, hcpd]
      obtain ⟨mid, h1, h2⟩ := cycleFactor_rotate_one_split x rest
      have hstep : cycleFactor ((x :: rest).rotate 1) =
          (cycleFactor (x :: rest)).rotate
            (dist x (((x :: rest).rotate 1).head (by simp))) := by
        rw [h1, h2]
        have hlen : (pref x (((x :: rest).rotate 1).head (by simp))).length =
            dist x (((x :: rest).rotate 1).head (by simp)) := pref_length _ _
        rw [← hlen, List.rotate_append_length_eq]
      have hih : cycleFactor (x :: rest) = (cycleFactor c).rotate (cyclePrefixDist c m) :=
        hrot ▸ ih
      rw [hstep, hih, List.rotate_rotate]

private theorem cyclePrefixDist_length (c : List (List α)) :
    cyclePrefixDist c c.length = cycleWeight c := by
  suffices hgen : ∀ (m : ℕ) (c : List (List α)), c.length = m →
      cyclePrefixDist c m = cycleWeight c from hgen c.length c rfl
  intro m
  cases m with
  | zero =>
    intro c hc
    have hnil : c = [] := List.eq_nil_of_length_eq_zero hc
    subst hnil; simp [cyclePrefixDist]
  | succ n =>
    intro c hc_len
    have hne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hsum : ∀ t ≤ c.length,
        cyclePrefixDist c t =
          (List.range t).foldl (fun acc r ↦
            acc + if hr : r < c.length then
              dist (c[r]'hr) (c[(r + 1) % c.length]'(Nat.mod_lt _ (by omega)))
            else 0) 0 := by
      intro t ht
      induction t with
      | zero => simp [cyclePrefixDist]
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ← ih (by omega)]
        have hk : k < c.length := by omega
        simp only [hk, ↓reduceDIte]
        cases hrot : c.rotate k with
        | nil => exact absurd (List.rotate_eq_nil_iff.mp hrot) hne
        | cons x rest =>
          have hcpd : cyclePrefixDist c (k + 1) =
              cyclePrefixDist c k + dist x (((x :: rest).rotate 1).head (by simp)) := by
            simp only [cyclePrefixDist, hrot]
          have hx : x = c[k]'hk := by
            have h0 : (c.rotate k)[0]'(by rw [List.length_rotate]; exact by omega) = x := by
              simp [hrot]
            rw [List.getElem_rotate, Nat.zero_add] at h0
            simpa only [Nat.mod_eq_of_lt hk] using h0.symm
          have hnext : ((x :: rest).rotate 1).head (by simp) =
              c[(k + 1) % c.length]'(Nat.mod_lt _ (by omega)) := by
            rw [List.head_eq_getElem_zero]
            have hrot1 : (x :: rest).rotate 1 = c.rotate (k + 1) := by
              rw [← hrot, List.rotate_rotate]
            have hget : (c.rotate (k + 1))[0]'(by rw [List.length_rotate]; omega) =
                c[(k + 1) % c.length]'(Nat.mod_lt _ (by omega)) := by
              rw [List.getElem_rotate, Nat.zero_add]
            simpa only [hrot1] using hget
          rw [hcpd, hnext, hx]
    rw [← hc_len, hsum c.length le_rfl]
    cases c with
    | nil => exact absurd rfl hne
    | cons a as =>
      rw [cycleWeight_cons]
      rw [show List.range (a :: as).length = List.range (as.length + 1) from rfl,
        List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hlast_idx : as.length < (a :: as).length := by simp
      simp only [hlast_idx, ↓reduceDIte]
      have hget_last :
          (a :: as)[as.length]'hlast_idx = (a :: as).getLast (List.cons_ne_nil _ _) := by
        rw [List.getLast_eq_getElem]; rfl
      have hget_zero :
          (a :: as)[(as.length + 1) % (a :: as).length]'(Nat.mod_lt _ (by simp)) = a := by
        simp
      rw [hget_last, hget_zero]
      congr 1
      suffices hpd : ∀ (l : List (List α)) (k : ℕ) (hk : k < l.length),
          (List.range k).foldl (fun acc r ↦
            acc + if hr : r < l.length then
              dist (l[r]'hr) (l[(r + 1) % l.length]'(Nat.mod_lt _ (by omega)))
            else 0) 0 = pathDist (l.take (k + 1)) by
        have h := hpd (a :: as) as.length (by simp)
        have htake : (a :: as).take (as.length + 1) = a :: as := by simp
        rw [htake] at h
        exact h
      intro l k hk
      induction k with
      | zero =>
        have htake1 : l.take 1 = [l[0]'hk] := by
          rw [show (1 : ℕ) = 0 + 1 from rfl, List.take_succ_eq_append_getElem hk,
            List.take_zero, List.nil_append]
        simp [htake1]
      | succ r ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        have hr_lt : r < l.length := by omega
        simp only [hr_lt, ↓reduceDIte]
        have hmod : (r + 1) % l.length = r + 1 := Nat.mod_eq_of_lt hk
        have hget : l[(r + 1) % l.length]'(Nat.mod_lt _ (by omega)) = l[r + 1]'hk := by
          congr 1
        rw [hget]
        rw [List.take_succ_eq_append_getElem hk, List.take_succ_eq_append_getElem hr_lt,
          List.append_assoc, List.singleton_append, pathDist_append_pair]

/-! ### Lemma 9: Critical rotation extraction from each cycle in `CYC(G_S)` -/

/-- **Lemma 9 (Breslauer–Jiang–Jiang 1997 / Kaplan–Shafrir 2005,
`lm:extract critical rotation from cycle`, `main.tex` lines 382–392)**:
for each cycle `c ∈ C` in an optimal cycle cover `C = CYC(G_S)`, there exist a string `x_C` and
a rotation index `j < c.length` such that, with `c_j = c.rotate j` and `c_{j+1} = c.rotate (j+1)`:
1. `cycleMerge c_{j+1}` is a suffix of `x_C`,
2. `x_C` is a substring (in fact suffix) of `y_C = cycleClosedMerge c_j`,
3. `x_C` is equivalent to `cycleMerge c_{j+1}` (and `period x_C = cycleWeight c`, `x_C ≠ []`),
4. `repeatSemiInf (factor x_C)` is a critical rotation of `repeatSemiInf (factor (cycleMerge c))`;
   in particular, for ANY nonempty string `s` inequivalent to `x_C`,
   `2 * ov s x_C ≤ 2 * period s + cycleWeight c`. -/
theorem extract_critical_rotation {comp : α → α} {S : Finset (List α)}
    (hS : IsValidInstance comp S) {C : List (List (List α))} (hC : IsOptimalCycleCover comp S C)
    {c : List (List α)} (hc : c ∈ C) :
    ∃ (xC : List α) (j : ℕ), j < c.length ∧
      xC ≠ [] ∧
      period xC = cycleWeight c ∧
      cycleMerge (c.rotate (j + 1)) <:+ xC ∧
      xC <:+: cycleClosedMerge (c.rotate j) ∧
      StringsEquiv xC (cycleMerge (c.rotate (j + 1))) ∧
      (∀ s : List α, s ≠ [] → ¬ StringsEquiv s xC →
        2 * ov s xC ≤ 2 * period s + cycleWeight c) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hne : C[i] ≠ [] := hC.isCover.nonempty_cycles C[i] (List.getElem_mem hi)
  have hmem_ne : ∀ s ∈ C[i], s ≠ [] := fun s hs ↦
    hS.ne_nil_of_mem_rcSet (hC.isCover.mem_rcSet_of_mem_cycle (List.getElem_mem hi) hs)
  have hL3 := optimalCycle_factor_and_period hS hC (List.getElem_mem hi)
  have hcf_prim : IsPrimitive (cycleFactor C[i]) := hL3.2.2.2.2
  have hcf_ne : cycleFactor C[i] ≠ [] := hcf_prim.ne_nil
  set σ := repeatSemiInf (cycleFactor C[i]) hcf_ne
  have hσ_per : IsPeriodicSemiInf σ := isPeriodicSemiInf_repeatSemiInf _ hcf_ne
  have hσ_fac : semiInfFactor σ hσ_per = cycleFactor C[i] :=
    semiInfFactor_repeatSemiInf_of_isPrimitive hcf_prim
  have hσ_period : semiInfPeriod σ hσ_per = cycleWeight C[i] := by
    rw [← semiInfFactor_length σ hσ_per, hσ_fac, cycleFactor_length]
  obtain ⟨k, hk_lt, hcrit⟩ := overlap_rotation_lemma_nat hσ_per
  rw [hσ_period] at hk_lt
  have hex_j : ∃ j < C[i].length,
      cyclePrefixDist C[i] j ≤ k ∧ k < cyclePrefixDist C[i] (j + 1) := by
    have hend : k < cyclePrefixDist C[i] C[i].length := by
      rw [cyclePrefixDist_length]; exact hk_lt
    clear hk_lt hcrit
    suffices ∀ m ≤ C[i].length, k < cyclePrefixDist C[i] m →
        ∃ j < m, cyclePrefixDist C[i] j ≤ k ∧ k < cyclePrefixDist C[i] (j + 1) from
      let ⟨j, hjm, h1, h2⟩ := this C[i].length le_rfl hend
      ⟨j, hjm, h1, h2⟩
    intro m hm hkm
    induction m with
    | zero => simp [cyclePrefixDist] at hkm
    | succ t ih =>
      by_cases hkt : k < cyclePrefixDist C[i] t
      · obtain ⟨j, hjt, h1, h2⟩ := ih (by omega) hkt
        exact ⟨j, by omega, h1, h2⟩
      · exact ⟨t, Nat.lt_succ_self t, by omega, hkm⟩
  obtain ⟨j, hj_lt, hkj_lo, hkj_hi⟩ := hex_j
  set δ := k - cyclePrefixDist C[i] j
  set cj := C[i].rotate j
  set yC := cycleClosedMerge cj
  set xC := yC.drop δ
  have hcj_ne : cj ≠ [] := by simpa [cj] using hne
  have hcj_mem_ne : ∀ s ∈ cj, s ≠ [] := fun s hs ↦
    hmem_ne s ((List.rotate_perm C[i] j).subset hs)
  cases hcj_eq : cj with
  | nil => exact absurd hcj_eq hcj_ne
  | cons a rest =>
    have hstep_dist : cyclePrefixDist C[i] (j + 1) =
        cyclePrefixDist C[i] j + dist a (((a :: rest).rotate 1).head (by simp)) := by
      simp only [cyclePrefixDist, show C[i].rotate j = a :: rest from hcj_eq]
    have hδ_lt : δ < dist a (((a :: rest).rotate 1).head (by simp)) := by omega
    have hyC_decomp : yC = pref a (((a :: rest).rotate 1).head (by simp)) ++
        cycleMerge (C[i].rotate (j + 1)) := by
      have hrot1 : (a :: rest).rotate 1 = C[i].rotate (j + 1) := by
        rw [← hcj_eq, List.rotate_rotate]
      simpa only [yC, hcj_eq, hrot1] using
        cycleClosedMerge_eq_pref_append_cycleMerge_rotate_one a rest
    have hprop1 : cycleMerge (C[i].rotate (j + 1)) <:+ xC := by
      have hdrop_eq : xC = (pref a (((a :: rest).rotate 1).head (by simp))).drop δ ++
          cycleMerge (C[i].rotate (j + 1)) := by
        dsimp [xC]
        rw [hyC_decomp, List.drop_append_of_le_length (by rw [pref_length]; omega)]
      exact ⟨(pref a (((a :: rest).rotate 1).head (by simp))).drop δ, hdrop_eq.symm⟩
    have hprop2 : xC <:+: yC := (List.drop_suffix δ yC).isInfix
    have hopt_j1 := hC.rotate_cycle hi (j + 1)
    have hmem_j1 : C[i].rotate (j + 1) ∈ C.set i (C[i].rotate (j + 1)) := by
      have hm := List.getElem_mem (show i < (C.set i (C[i].rotate (j + 1))).length by simp [hi])
      rwa [List.getElem_set_self] at hm
    have hL3_j1 := optimalCycle_factor_and_period hS hopt_j1 hmem_j1
    have hw_j1 : cycleWeight (C[i].rotate (j + 1)) = cycleWeight C[i] := cycleWeight_rotate _ _
    have hcm_j1_len : cycleWeight C[i] ≤ (cycleMerge (C[i].rotate (j + 1))).length := by
      cases hcj1 : C[i].rotate (j + 1) with
      | nil => exact absurd (List.rotate_eq_nil_iff.mp hcj1) hne
      | cons b bs =>
        rw [hcj1] at hw_j1
        rw [cycleMerge_length, hw_j1]; omega
    have hxC_len : cycleWeight C[i] ≤ xC.length := le_trans hcm_j1_len hprop1.length_le
    have hxC_ne : xC ≠ [] := List.ne_nil_of_length_pos
      (lt_of_lt_of_le (cycleWeight_pos hne hmem_ne) hxC_len)
    have hopt_j := hC.rotate_cycle hi j
    have hmem_j : cj ∈ C.set i cj := by
      have hm := List.getElem_mem (show i < (C.set i cj).length by simp [hi])
      rwa [List.getElem_set_self] at hm
    have hL3_j := optimalCycle_factor_and_period hS hopt_j hmem_j
    have hyC_per : HasPeriod yC (cycleWeight C[i]) := by
      simpa [yC, cj, cycleWeight_rotate] using hasPeriod_cycleClosedMerge hcj_ne hcj_mem_ne
    have hyC_fac : factor yC = (cycleFactor C[i]).rotate (cyclePrefixDist C[i] j) := by
      rw [show factor yC = cycleFactor cj from hL3_j.2.1, cycleFactor_rotate_eq]
    have hxC_prefix_rot : ∀ t (ht : t < xC.length), xC[t] = rotateSemiInf σ k t := by
      intro t ht
      have hδ_le_y : δ ≤ yC.length := by
        rw [hyC_decomp, List.length_append, pref_length]; omega
      have hdt_lt : δ + t < yC.length := by
        simp only [xC, List.length_drop] at ht; omega
      have h1 : xC[t] = yC[δ + t]'hdt_lt := List.getElem_drop
      rw [h1]
      have hper_y : HasPeriod yC (cycleFactor C[i]).length := by
        rw [cycleFactor_length]; exact hyC_per
      have hcf_pos : 0 < (cycleFactor C[i]).length := List.length_pos_iff.mpr hcf_ne
      have hmod_lt : (δ + t) % (cycleFactor C[i]).length < (cycleFactor C[i]).length :=
        Nat.mod_lt _ hcf_pos
      have hy_len_ge : (cycleFactor C[i]).length ≤ yC.length := by
        rw [cycleFactor_length]; exact le_trans hxC_len (List.drop_suffix δ yC).length_le
      have hget_y : yC[δ + t]? = (factor yC)[(δ + t) % (cycleFactor C[i]).length]? := by
        have hm := hasPeriod_mod hper_y hdt_lt (lt_of_lt_of_le hmod_lt hy_len_ge)
          (Nat.mod_mod _ _).symm
        rw [hm, factor_eq_take yC, List.getElem?_take_of_lt (by
          rw [← factor_length yC, hyC_fac, List.length_rotate]; exact hmod_lt)]
      rw [hyC_fac] at hget_y
      have hget_y' : yC[δ + t]'hdt_lt =
          ((cycleFactor C[i]).rotate
            (cyclePrefixDist C[i] j))[(δ + t) % (cycleFactor C[i]).length]'(by
              rw [List.length_rotate]; exact hmod_lt) := by
        have : some (yC[δ + t]'hdt_lt) =
            some (((cycleFactor C[i]).rotate
              (cyclePrefixDist C[i] j))[(δ + t) % (cycleFactor C[i]).length]'(by
                rw [List.length_rotate]; exact hmod_lt)) := by
          rw [← List.getElem?_eq_getElem hdt_lt, hget_y, List.getElem?_eq_getElem]
        exact Option.some.inj this
      rw [hget_y', List.getElem_rotate, rotateSemiInf_apply]
      dsimp only [σ]
      rw [repeatSemiInf_apply]
      congr 1
      rw [Nat.add_mod ((δ + t) % _) (cyclePrefixDist C[i] j), Nat.mod_mod, ← Nat.add_mod]
      congr 1
      omega
    have hxC_period : period xC = cycleWeight C[i] := by
      have hx_per_w : HasPeriod xC (cycleWeight C[i]) :=
        hasPeriod_of_infix hyC_per hprop2
      apply le_antisymm (period_le_of_hasPeriod hx_per_w hxC_len)
      have hsub_per : HasPeriod (cycleMerge (C[i].rotate (j + 1))) (period xC) :=
        hasPeriod_of_infix (hasPeriod_period hxC_ne) hprop1.isInfix
      have hp_le_sub : period xC ≤ (cycleMerge (C[i].rotate (j + 1))).length :=
        le_trans (period_le_of_hasPeriod hx_per_w hxC_len) hcm_j1_len
      have hle := period_le_of_hasPeriod hsub_per hp_le_sub
      rw [hL3_j1.2.2.1, hw_j1] at hle
      exact hle
    have hxC_factor : factor xC = (cycleFactor C[i]).rotate k := by
      apply List.ext_getElem
      · rw [factor_length, hxC_period, List.length_rotate, cycleFactor_length]
      · intro t ht1 ht2
        have ht_x : t < xC.length :=
          lt_of_lt_of_le (by rw [factor_length, hxC_period] at ht1; exact ht1) hxC_len
        have hf_t : (factor xC)[t]'ht1 = xC[t]'ht_x := by
          have h1 : (factor xC)[t]? = (xC.take (period xC))[t]? := by rw [factor_eq_take]
          rw [List.getElem?_take_of_lt (by rw [factor_length] at ht1; exact ht1),
            List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht_x] at h1
          exact Option.some.inj h1
        rw [hf_t, hxC_prefix_rot t ht_x, List.getElem_rotate, rotateSemiInf_apply]
        dsimp only [σ]
        rw [repeatSemiInf_apply]
    have hprop3 : StringsEquiv xC (cycleMerge (C[i].rotate (j + 1))) := by
      have h1 : StringsEquiv xC (cycleMerge C[i]) := by
        rw [stringsEquiv_iff, hxC_factor, hL3.1]
        exact isCyclicShift_symm (isCyclicShift_rotate _ k)
      exact stringsEquiv_trans h1 (cycleMerge_rotate_equiv hS hC (List.getElem_mem hi) (j + 1))
    have hprop4 : ∀ s : List α, s ≠ [] → ¬ StringsEquiv s xC →
        2 * ov s xC ≤ 2 * period s + cycleWeight C[i] := by
      intro s hs hs_ineq
      have hs_ineq_σ : ¬ StringSemiInfEquiv s σ hσ_per := by
        intro heq_σ
        apply hs_ineq
        rw [stringsEquiv_iff, hxC_factor]
        rw [stringSemiInfEquiv_iff, hσ_fac] at heq_σ
        exact isCyclicShift_trans heq_σ (isCyclicShift_rotate _ k)
      have hbound := hcrit s hs hs_ineq_σ
      rw [hσ_period] at hbound
      have hov_le : ov s xC ≤ ovSemiInf s (rotateSemiInf σ k) :=
        ov_le_ovSemiInf_of_prefix hxC_prefix_rot
      omega
    exact ⟨xC, j, hj_lt, hxC_ne, hxC_period, hprop1, hprop2, hprop3, hprop4⟩

/-! ### Validity of the extracted critical-rotation instance `A = {x_C}` -/

private theorem rc_cycleClosedMerge_eq {comp : α → α} (hcomp : Function.Involutive comp)
    (c : List (List α)) (hc : c ≠ []) :
    rc comp (cycleClosedMerge c) =
      cycleClosedMerge ((rcCycle comp c).rotate (c.length - 1)) := by
  cases c with
  | nil => exact absurd rfl hc
  | cons a as =>
    rw [cycleClosedMerge_cons, rc_mergeList hcomp, rcCycle_eq]
    have hrev : ((a :: as ++ [a]).reverse.map (rc comp)) =
        (rc comp a :: as.reverse.map (rc comp)) ++ [rc comp a] := by
      simp
    have hrot_eq : ((a :: as).reverse.map (rc comp)).rotate ((a :: as).length - 1) =
        rc comp a :: as.reverse.map (rc comp) := by
      simp only [List.length_cons, Nat.add_sub_cancel, List.reverse_cons, List.map_append,
        List.map_singleton]
      have hlen : (as.reverse.map (rc comp)).length = as.length := by simp
      rw [← hlen, List.rotate_append_length_eq, List.singleton_append]
    rw [hrev, hrot_eq, cycleClosedMerge_cons]

/-- The set `A = {x_C | C ∈ CYC(G_S)}` of extracted critical-rotation strings is a valid
substring-free, reverse-complement-disjoint SCS-RC instance whose elements are pairwise
inequivalent even modulo reverse complement. -/
theorem isValidInstance_criticalSet {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {C : List (List (List α))} (hC : IsOptimalCycleCover comp S C)
    (xOf : Fin C.length → List α) (jOf : Fin C.length → ℕ)
    (hx_ne : ∀ i : Fin C.length, xOf i ≠ [])
    (hx_suf : ∀ i : Fin C.length, cycleMerge (C[i.val].rotate (jOf i + 1)) <:+ xOf i)
    (hx_sub : ∀ i : Fin C.length, xOf i <:+: cycleClosedMerge (C[i.val].rotate (jOf i)))
    (hx_eqv : ∀ i : Fin C.length,
      StringsEquiv (xOf i) (cycleMerge (C[i.val].rotate (jOf i + 1)))) :
    (∀ i j : Fin C.length, i ≠ j → ¬ StringsEquiv (xOf i) (xOf j) ∧
      ¬ StringsEquiv (xOf i) (rc comp (xOf j))) ∧
    IsValidInstance comp (Finset.univ.image xOf) := by
  have hineq_ij : ∀ i j : Fin C.length, i ≠ j →
      ¬ StringsEquiv (xOf i) (xOf j) ∧ ¬ StringsEquiv (xOf i) (rc comp (xOf j)) := by
    intro i j hij
    have hne_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hL6 := optimalCycleCover_cycles_inequiv hcomp hS hC i.isLt j.isLt hne_val
    have heqi : StringsEquiv (xOf i) (cycleMerge C[i.val]) :=
      stringsEquiv_trans (hx_eqv i)
        (stringsEquiv_symm (cycleMerge_rotate_equiv hS hC (List.getElem_mem i.isLt) (jOf i + 1)))
    have heqj : StringsEquiv (xOf j) (cycleMerge C[j.val]) :=
      stringsEquiv_trans (hx_eqv j)
        (stringsEquiv_symm (cycleMerge_rotate_equiv hS hC (List.getElem_mem j.isLt) (jOf j + 1)))
    refine ⟨fun h ↦ hL6.1 (stringsEquiv_trans (stringsEquiv_symm heqi)
      (stringsEquiv_trans h heqj)), fun h ↦ ?_⟩
    have hcm_j_ne : cycleMerge C[j.val] ≠ [] := by
      cases hcj : C[j.val] with
      | nil => exact absurd hcj (hC.isCover.nonempty_cycles _ (List.getElem_mem j.isLt))
      | cons x rest =>
        have hp : x <+: cycleMerge (x :: rest) := by
          rw [cycleMerge_eq]; exact head_isPrefix_mergeList x rest
        intro h0; rw [h0] at hp
        exact hS.ne_nil_of_mem_rcSet
          (hC.isCover.mem_rcSet_of_mem_cycle (List.getElem_mem j.isLt)
            (by rw [hcj]; exact List.mem_cons_self))
          (List.prefix_nil.mp hp)
    have hrc_eqj := stringsEquiv_rc hcomp (hx_ne j) hcm_j_ne heqj
    exact hL6.2.1 (stringsEquiv_trans (stringsEquiv_symm heqi) (stringsEquiv_trans h hrc_eqj))
  have no_infix : ∀ (i j : Fin C.length), i ≠ j →
      ¬ xOf i <:+: xOf j ∧ ¬ xOf i <:+: rc comp (xOf j) := by
    have no_infix_core : ∀ {C₀ : List (List (List α))} (hC₀ : IsOptimalCycleCover comp S C₀)
        {a b : ℕ} (ha : a < C₀.length) (hb : b < C₀.length) (hab : a ≠ b)
        (ka kb : ℕ) (xa : List α),
        cycleMerge (C₀[a].rotate ka) <:+ xa →
        xa <:+: cycleClosedMerge (C₀[b].rotate kb) → False := by
      intro C₀ hC₀ a b ha hb hab ka kb xa hxa_suf hxa_inf
      have hopt_b := hC₀.rotate_cycle hb kb
      have hmem_b : C₀[b].rotate kb ∈ C₀.set b (C₀[b].rotate kb) := by
        have hm := List.getElem_mem (show b < (C₀.set b (C₀[b].rotate kb)).length by simp [hb])
        rwa [List.getElem_set_self] at hm
      have hcb_ne : C₀[b].rotate kb ≠ [] := by
        simpa using hC₀.isCover.nonempty_cycles _ (List.getElem_mem hb)
      have hcb_mem_ne : ∀ s ∈ C₀[b].rotate kb, s ≠ [] := fun s hs ↦
        hS.ne_nil_of_mem_rcSet (hC₀.isCover.mem_rcSet_of_mem_cycle (List.getElem_mem hb)
          ((List.rotate_perm C₀[b] kb).subset hs))
      have hy_ne : cycleClosedMerge (C₀[b].rotate kb) ≠ [] := by
        have hcm_ne : cycleMerge (C₀[b].rotate kb) ≠ [] := by
          cases hcb : C₀[b].rotate kb with
          | nil => exact absurd hcb hcb_ne
          | cons x rest =>
            have hp : x <+: cycleMerge (x :: rest) := by
              rw [cycleMerge_eq]; exact head_isPrefix_mergeList x rest
            intro h0; rw [h0] at hp
            exact hcb_mem_ne x (by rw [hcb]; exact List.mem_cons_self) (List.prefix_nil.mp hp)
        have hp := cycleMerge_isPrefix_cycleClosedMerge (C₀[b].rotate kb)
        intro h0; rw [h0] at hp; exact hcm_ne (List.prefix_nil.mp hp)
      have hL3_b := optimalCycle_factor_and_period hS hopt_b hmem_b
      have hcf_fac : IsFactor (cycleClosedMerge (C₀[b].rotate kb))
          (cycleFactor (C₀[b].rotate kb)) := by
        rw [← hL3_b.2.1]; exact isFactor_factor hy_ne
      have hcf_ne : cycleFactor (C₀[b].rotate kb) ≠ [] := hL3_b.2.2.2.2.ne_nil
      have hocc_ab : ∀ s ∈ C₀[a] ++ C₀[b],
          ∃ r < (cycleFactor (C₀[b].rotate kb)).length,
            OccursInSemiInf s (repeatSemiInf (cycleFactor (C₀[b].rotate kb)) hcf_ne) r := by
        intro s hs
        rw [List.mem_append] at hs
        rcases hs with hsa | hsb
        · have hs_rot : s ∈ C₀[a].rotate ka := (List.rotate_perm C₀[a] ka).symm.subset hsa
          have hinf1 : s <:+: cycleMerge (C₀[a].rotate ka) := by
            rw [cycleMerge_eq]; exact mem_isInfix_mergeList hs_rot
          have hinf2 : s <:+: cycleClosedMerge (C₀[b].rotate kb) :=
            (hinf1.trans hxa_suf.isInfix).trans hxa_inf
          exact occursInSemiInf_of_infix_of_isFactor hy_ne hcf_fac hinf2
        · have hs_rot : s ∈ C₀[b].rotate kb := (List.rotate_perm C₀[b] kb).symm.subset hsb
          have hinf1 : s <:+: cycleMerge (C₀[b].rotate kb) := by
            rw [cycleMerge_eq]; exact mem_isInfix_mergeList hs_rot
          have hinf : s <:+: cycleClosedMerge (C₀[b].rotate kb) :=
            hinf1.trans (cycleMerge_isPrefix_cycleClosedMerge _).isInfix
          exact occursInSemiInf_of_infix_of_isFactor hy_ne hcf_fac hinf
      have hdisj := hC₀.isCover.disjoint_cycles ha hb hab
      have hnd := List.nodup_append.mpr ⟨hC₀.isCover.cycle_nodup (List.getElem_mem ha),
        hC₀.isCover.cycle_nodup (List.getElem_mem hb),
        fun a ha' b hb' hab' ↦ hdisj ha' (hab' ▸ hb')⟩
      obtain ⟨e, he_perm, he_wt⟩ := exists_cycle_of_occurs_in_repeat hcf_ne
        (List.append_ne_nil_of_left_ne_nil
          (hC₀.isCover.nonempty_cycles _ (List.getElem_mem ha)) _) hnd
        (fun x hx y hy hxy ↦ by
          have hx' : x ∈ rcSet comp S := by
            rw [List.mem_append] at hx
            rcases hx with h | h
            · exact hC₀.isCover.mem_rcSet_of_mem_cycle (List.getElem_mem ha) h
            · exact hC₀.isCover.mem_rcSet_of_mem_cycle (List.getElem_mem hb) h
          have hy' : y ∈ rcSet comp S := by
            rw [List.mem_append] at hy
            rcases hy with h | h
            · exact hC₀.isCover.mem_rcSet_of_mem_cycle (List.getElem_mem ha) h
            · exact hC₀.isCover.mem_rcSet_of_mem_cycle (List.getElem_mem hb) h
          exact hS.eq_of_infix hx' hy' hxy)
        hocc_ab
      rw [cycleFactor_length, cycleWeight_rotate] at he_wt
      have hwa_pos : 0 < cycleWeight C₀[a] :=
        cycleWeight_pos (hC₀.isCover.nonempty_cycles _ (List.getElem_mem ha))
          (fun s hs ↦ hS.ne_nil_of_mem_rcSet
            (hC₀.isCover.mem_rcSet_of_mem_cycle (List.getElem_mem ha) hs))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · obtain ⟨C', hC'_cov, hC'_wt⟩ := isCycleCover_merge_two hC₀.isCover ha hb hlt he_perm
        have hopt := hC₀.min_weight C' hC'_cov
        omega
      · obtain ⟨C', hC'_cov, hC'_wt⟩ := isCycleCover_merge_two hC₀.isCover hb ha hgt
          (he_perm.trans List.perm_append_comm)
        have hopt := hC₀.min_weight C' hC'_cov
        omega
    intro i j hij
    have hne_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    refine ⟨fun hinf ↦ no_infix_core hC i.isLt j.isLt hne_val (jOf i + 1) (jOf j) (xOf i)
      (hx_suf i) (hinf.trans (hx_sub j)), fun hinf ↦ ?_⟩
    have hCj_opt : IsOptimalCycleCover comp S (C.set j.val (rcCycle comp C[j.val])) := by
      obtain ⟨hcov, hwt⟩ := isCycleCover_replace_rcCycle hcomp hC.isCover j.isLt
      exact ⟨hcov, fun C' hC' ↦ by rw [hwt]; exact hC.min_weight C' hC'⟩
    have hinf_y : xOf i <:+: rc comp (cycleClosedMerge (C[j.val].rotate (jOf j))) :=
      hinf.trans ((rc_isInfix_iff hcomp).mpr (hx_sub j))
    obtain ⟨m, hm⟩ := rcCycle_rotate comp C[j.val] (jOf j)
    have hcj_rot_ne : C[j.val].rotate (jOf j) ≠ [] := by
      simpa using hC.isCover.nonempty_cycles _ (List.getElem_mem j.isLt)
    rw [rc_cycleClosedMerge_eq hcomp _ hcj_rot_ne, hm, List.rotate_rotate] at hinf_y
    have hgi : (C.set j.val (rcCycle comp C[j.val]))[i.val]'(by simp [i.isLt]) = C[i.val] := by
      simp [List.getElem_set_ne hne_val.symm]
    have hgj : (C.set j.val (rcCycle comp C[j.val]))[j.val]'(by simp [j.isLt]) =
        rcCycle comp C[j.val] := by simp
    exact no_infix_core hCj_opt (a := i.val) (b := j.val) (by simp [i.isLt]) (by simp [j.isLt])
      hne_val (jOf i + 1) (m + ((C[j.val].rotate (jOf j)).length - 1)) (xOf i)
      (by rw [hgi]; exact hx_suf i) (by rw [hgj]; exact hinf_y)
  refine ⟨hineq_ij, ⟨?_, ?_, ?_⟩⟩
  · intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨i, _, rfl⟩ := hs
    exact hx_ne i
  · rw [isSubstringFree_iff]
    intro x hx y hy hxy
    have get_idx : ∀ z ∈ rcSet comp (Finset.univ.image xOf),
        ∃ i : Fin C.length, z = xOf i ∨ z = rc comp (xOf i) := by
      intro z hz
      rw [mem_rcSet_iff] at hz
      rcases hz with hmem | ⟨w, hw, rfl⟩
      · rw [Finset.mem_image] at hmem
        obtain ⟨i, _, rfl⟩ := hmem
        exact ⟨i, Or.inl rfl⟩
      · rw [Finset.mem_image] at hw
        obtain ⟨i, _, rfl⟩ := hw
        exact ⟨i, Or.inr rfl⟩
    obtain ⟨i, hi_or⟩ := get_idx x hx
    obtain ⟨j, hj_or⟩ := get_idx y hy
    by_cases hij : i = j
    · subst hij
      have eq_of_inf_len : ∀ {u v : List α}, u <:+: v → u.length = v.length → u = v := by
        intro u v ⟨p, q, hpq⟩ hlen
        have hl := congrArg List.length hpq
        simp only [List.length_append] at hl
        have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hq : q = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [hp, hq, List.nil_append, List.append_nil] at hpq
        exact hpq
      rcases hi_or with rfl | rfl <;> rcases hj_or with rfl | rfl
      · rfl
      · exact eq_of_inf_len hxy (by simp)
      · exact eq_of_inf_len hxy (by simp)
      · rfl
    · exfalso
      rcases hi_or with rfl | rfl <;> rcases hj_or with rfl | rfl
      · exact (no_infix i j hij).1 hxy
      · exact (no_infix i j hij).2 hxy
      · exact (no_infix i j hij).2
          (by simpa [rc_rc hcomp] using (rc_isInfix_iff hcomp).mpr hxy)
      · exact (no_infix i j hij).1
          (by simpa [rc_rc hcomp] using (rc_isInfix_iff hcomp).mpr hxy)
  · intro s hs hrc
    rw [Finset.mem_image] at hs hrc
    obtain ⟨i, _, rfl⟩ := hs
    obtain ⟨j, _, hj⟩ := hrc
    by_cases hij : i = j
    · subst hij; exact hj
    · exfalso
      exact (hineq_ij j i (Ne.symm hij)).2 (hj ▸ stringsEquiv_refl (xOf j))

end

end Papers.arxiv_2601_15814
