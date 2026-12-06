module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Antoine Limasset, Camille
   Marchet, Mikaël Salson, "Vigemers: on the number of $k$-mers sharing the same XOR-based
   minimizer", arXiv:2602.03337 (v1), https://arxiv.org/abs/2602.03337. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03337.Postmers

/-!
# Incremental Autocorrelation and Linear-Time Gusfield Z-Array (Appendix A.1)

This module formalizes the incremental diagonal computation of the autocorrelation matrix
$\mathbf{R}$ and Gusfield's linear-time Z-array used for $O(m)$ suffix-indicator preprocessing in
Appendix A.1 (`appendix.tex`) of Florian Ingels, Antoine Limasset, Camille Marchet, and Mikaël
Salson, *Vigemers: on the number of $k$-mers sharing the same XOR-based minimizer*
(`arXiv:2602.03337v1`):

1. **Incremental diagonal computation of $\mathbf{R}_{i,j}$**: `fastAutocorr` and exact equality
   `fastAutocorr_eq_autocorr`.
2. **Gusfield's linear-time Z-array**: `extendLcp`, `zArrayLoop`, `zArray`, `zArraySteps`, exact
   size and entry characterizations `zArray_size` and `zArray_getElem`, and the $O(m)$ comparison
   step bound `zArraySteps_le` (`zArraySteps w ≤ 2 * w.length`).

## Main declarations

- `Papers.arxiv_2602_03337.fastAutocorr`, `Papers.arxiv_2602_03337.fastAutocorr_eq_autocorr`:
  incremental diagonal computation of $\mathbf{R}_{i,j}$.
- `Papers.arxiv_2602_03337.zArray`, `Papers.arxiv_2602_03337.zArray_size`,
  `Papers.arxiv_2602_03337.zArray_getElem`, `Papers.arxiv_2602_03337.zArraySteps`,
  `Papers.arxiv_2602_03337.zArraySteps_le`: linear-time Gusfield Z-array and step bound.

## Source correspondence

- `appendix.tex` (Appendix A.1, lines 5–10 and 28–31):
  - Lemma 9: `fastAutocorr`, `fastAutocorr_eq_autocorr`, `zArray`,
    `zArray_getElem`, `zArraySteps_le`.

-/

public section

namespace Papers.arxiv_2602_03337

/-! ### 1. Incremental Diagonal Autocorrelation Computation (`fastAutocorr`) -/

section FastAutocorr

variable {α : Type*} {m : ℕ}

/-- Incremental diagonal step for computing the autocorrelation matrix $\mathbf{R}_{i,j}$ in
$O(1)$ time per entry: `fastAutocorrAux w γ j d` compares the length-`d` prefixes starting at
`j - 1` and `0`. -/
@[expose] def fastAutocorrAux [Add α] [LinearOrder α] (w γ : List.Vector α m) (j : ℕ) :
    ℕ → Ordering
  | 0 => Ordering.eq
  | d + 1 =>
    let prev := fastAutocorrAux w γ j d
    if prev != Ordering.eq then prev
    else
      let i := j + d
      if _hi : i ≤ m then
        if _hj : 1 ≤ j then
          let a := w.toList[i - 1]'(by rw [vec_len w]; omega) +
            γ.toList[d]'(by rw [vec_len γ]; omega)
          let b := w.toList[d]'(by rw [vec_len w]; omega) +
            γ.toList[d]'(by rw [vec_len γ]; omega)
          if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt
        else Ordering.eq
      else Ordering.eq

/-- Incremental $O(m^2)$ computation of $\mathbf{R}_{i,j}$ (`1 ≤ j ≤ i ≤ m`). -/
@[expose] def fastAutocorr [Add α] [LinearOrder α] (w γ : List.Vector α m) (i j : ℕ) : Ordering :=
  fastAutocorrAux w γ j (i + 1 - j)

/-- Definitional unfolding of `fastAutocorr`. -/
theorem fastAutocorr_def [Add α] [LinearOrder α] (w γ : List.Vector α m) (i j : ℕ) :
    fastAutocorr w γ i j = fastAutocorrAux w γ j (i + 1 - j) :=
  rfl

private theorem ordering_if_eq {α : Type*} [LinearOrder α] (x y : α) :
    (if x < y then Ordering.lt else if x = y then Ordering.eq else Ordering.gt) =
      if [x] < [y] then Ordering.lt else if [x] = [y] then Ordering.eq else Ordering.gt := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hlex : ([x] : List α) < [y] := List.Lex.rel hlt
    simp [hlt, hlex]
  · simp
  · have hnotlt : ¬ (([x] : List α) < [y]) := by
      intro h
      cases h with
      | rel hxy => exact lt_asymm hxy hgt
      | cons _ => exact False.elim (lt_irrefl _ hgt)
    have hne : ([x] : List α) ≠ [y] := by simp [ne_of_gt hgt]
    simp [not_lt_of_gt hgt, ne_of_gt hgt, hnotlt, hne]

/-- `fastAutocorr w γ i j` agrees with `autocorr w γ i j` for all `1 ≤ j ≤ i ≤ m`. -/
theorem fastAutocorr_eq_autocorr [Add α] [LinearOrder α] (w γ : List.Vector α m)
    {i j : ℕ} (hj : 1 ≤ j) (hij : j ≤ i) (him : i ≤ m) :
    fastAutocorr w γ i j = autocorr w γ i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hw : w.toList.length = m := vec_len w
  have hg : γ.toList.length = m := vec_len γ
  have hd_eq : j + d + 1 - j = d + 1 := by omega
  rw [fastAutocorr, hd_eq]
  clear hd_eq
  induction d with
  | zero =>
    have hj_le : j ≤ m := by omega
    rw [fastAutocorrAux, fastAutocorrAux, autocorr_def]
    simp only [Nat.add_zero, Nat.add_sub_cancel_left, hj, hj_le, ↓reduceDIte]
    have h1 : wordXor ((w.toList.drop (j - 1)).take 1) (γ.toList.take 1) =
        [w.toList[j - 1]'(by omega) + γ.toList[0]'(by omega)] := by
      have hdrop : (w.toList.drop (j - 1)).take 1 = [w.toList[j - 1]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
      obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_length_pos (by omega : 0 < γ.toList.length)
      have hgam : γ.toList.take 1 = [γ.toList[0]'(by omega)] := by simp [hcs]
      rw [hdrop, hgam, wordXor_cons_cons, wordXor_nil_left]
    have h2 : wordXor (w.toList.take 1) (γ.toList.take 1) =
        [w.toList[0]'(by omega) + γ.toList[0]'(by omega)] := by
      obtain ⟨a, as, has⟩ := List.exists_cons_of_length_pos (by omega : 0 < w.toList.length)
      obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_length_pos (by omega : 0 < γ.toList.length)
      have hw0 : w.toList.take 1 = [w.toList[0]'(by omega)] := by simp [has]
      have hgam : γ.toList.take 1 = [γ.toList[0]'(by omega)] := by simp [hcs]
      rw [hw0, hgam, wordXor_cons_cons, wordXor_nil_left]
    rw [h1, h2]
    exact ordering_if_eq _ _
  | succ d ih =>
    have him' : j + d ≤ m := by omega
    have ih' := ih (Nat.le_add_right j d) him'
    have hlen_sub : j + (d + 1) + 1 - j = d + 2 := by omega
    have hlen_prev : j + d + 1 - j = d + 1 := by omega
    rw [fastAutocorrAux]
    set prev := fastAutocorrAux w γ j (d + 1)
    have hprev_eq : prev = autocorr w γ (j + d) j := ih'
    rw [autocorr_def]
    simp only [hlen_sub]
    set lhs := wordXor ((w.toList.drop (j - 1)).take (d + 2)) (γ.toList.take (d + 2))
    set rhs := wordXor (w.toList.take (d + 2)) (γ.toList.take (d + 2))
    set lhsP := wordXor ((w.toList.drop (j - 1)).take (d + 1)) (γ.toList.take (d + 1))
    set rhsP := wordXor (w.toList.take (d + 1)) (γ.toList.take (d + 1))
    have hlhs_split : lhs = lhsP ++
        [w.toList[j + (d + 1) - 1]'(by omega) + γ.toList[d + 1]'(by omega)] := by
      simp only [lhs, lhsP]
      have h1 : (w.toList.drop (j - 1)).take (d + 2) =
          (w.toList.drop (j - 1)).take (d + 1) ++ [w.toList[j + (d + 1) - 1]'(by omega)] := by
        rw [List.take_succ_eq_append_getElem (by simp [hw]; omega)]
        congr 2
        rw [List.getElem_drop]
        congr 1
        omega
      have h2 : γ.toList.take (d + 2) = γ.toList.take (d + 1) ++ [γ.toList[d + 1]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [h1, h2,
        wordXor_append _ _ _ _ (by simp only [List.length_take, List.length_drop, hw, hg]; omega),
        wordXor_cons_cons, wordXor_nil_left]
    have hrhs_split : rhs = rhsP ++
        [w.toList[d + 1]'(by omega) + γ.toList[d + 1]'(by omega)] := by
      simp only [rhs, rhsP]
      have h1 : w.toList.take (d + 2) = w.toList.take (d + 1) ++ [w.toList[d + 1]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have h2 : γ.toList.take (d + 2) = γ.toList.take (d + 1) ++ [γ.toList[d + 1]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [h1, h2, wordXor_append _ _ _ _ (by simp [hw, hg]),
        wordXor_cons_cons, wordXor_nil_left]
    have hlen_eq : lhsP.length = rhsP.length := by
      simp only [lhsP, rhsP, length_wordXor, List.length_take, List.length_drop, hw, hg]
      omega
    have hlhsP_def : wordXor ((w.toList.drop (j - 1)).take (j + d + 1 - j))
        (γ.toList.take (j + d + 1 - j)) = lhsP := by simp [lhsP, hlen_prev]
    have hrhsP_def : wordXor (w.toList.take (j + d + 1 - j))
        (γ.toList.take (j + d + 1 - j)) = rhsP := by simp [rhsP, hlen_prev]
    rcases lt_trichotomy lhsP rhsP with hltP | heqP | hgtP
    · have hprev_lt : prev = Ordering.lt := by
        rw [hprev_eq, autocorr_def]
        dsimp only
        rw [hlhsP_def, hrhsP_def]
        exact ite_eq_left hltP
      have hlhs_lt : lhs < rhs := by
        rw [hlhs_split, hrhs_split]
        exact list_append_lt_of_lt _ _ hlen_eq hltP
      have hne_ord : (prev != Ordering.eq) = true := by simp [hprev_lt]
      rw [ite_eq_left hne_ord, hprev_lt, ite_eq_left hlhs_lt]
    · have hprev_eq_ord : prev = Ordering.eq := by
        rw [hprev_eq, autocorr_def]
        dsimp only
        rw [hlhsP_def, hrhsP_def,
          ite_eq_right (fun h ↦ by rw [heqP] at h; exact lt_irrefl _ h), ite_eq_left heqP]
      rw [hprev_eq_ord]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        show j + (d + 1) ≤ m from him, ↓reduceDIte, hj]
      have htake_lr : lhs.take lhsP.length = rhs.take lhsP.length := by
        rw [hlhs_split, hrhs_split, List.take_left' rfl, List.take_left' hlen_eq.symm, heqP]
      have hdrop_l : lhs.drop lhsP.length =
          [w.toList[j + (d + 1) - 1]'(by omega) + γ.toList[d + 1]'(by omega)] := by
        rw [hlhs_split, List.drop_left' rfl]
      have hdrop_r : rhs.drop lhsP.length =
          [w.toList[d + 1]'(by omega) + γ.toList[d + 1]'(by omega)] := by
        rw [hrhs_split, List.drop_left' hlen_eq.symm]
      have hlt_iff : lhs < rhs ↔
          ([w.toList[j + (d + 1) - 1]'(by omega) + γ.toList[d + 1]'(by omega)] : List α) <
          [w.toList[d + 1]'(by omega) + γ.toList[d + 1]'(by omega)] := by
        rw [list_lt_iff_drop_lt_of_take_eq htake_lr, hdrop_l, hdrop_r]
      have heq_iff : lhs = rhs ↔
          ([w.toList[j + (d + 1) - 1]'(by omega) + γ.toList[d + 1]'(by omega)] : List α) =
          [w.toList[d + 1]'(by omega) + γ.toList[d + 1]'(by omega)] := by
        rw [hlhs_split, hrhs_split, heqP, List.append_cancel_left_eq]
      simp only [hlt_iff, heq_iff]
      exact ordering_if_eq _ _
    · have hprev_gt : prev = Ordering.gt := by
        rw [hprev_eq, autocorr_def]
        dsimp only
        rw [hlhsP_def, hrhsP_def,
          ite_eq_right (not_lt_of_gt hgtP), ite_eq_right (ne_of_gt hgtP)]
      have hne_ord : (prev != Ordering.eq) = true := by simp [hprev_gt]
      have hrhs_lt : rhs < lhs := by
        rw [hlhs_split, hrhs_split]
        exact list_append_lt_of_lt _ _ hlen_eq.symm hgtP
      have hnotlt : ¬ (lhs < rhs) := not_lt_of_gt hrhs_lt
      have hne : lhs ≠ rhs := ne_of_gt hrhs_lt
      rw [ite_eq_left hne_ord, hprev_gt, ite_eq_right hnotlt, ite_eq_right hne]

end FastAutocorr

/-! ### 2. Linear-Time Gusfield Z-Array (`zArray`) -/

section ZArray

variable {α : Type*}

/-- Extending the longest common prefix of `w` and `w.drop i` starting from offset `k`. -/
@[expose] def extendLcp [DecidableEq α] (w : List α) (i k : ℕ) : ℕ :=
  if h : i + k < w.length then
    if w[k]'(by omega) = w[i + k]'h then extendLcp w i (k + 1) else k
  else k
termination_by w.length - k

private theorem extendLcp_eq_add [DecidableEq α] (w : List α) (i k : ℕ) :
    extendLcp w i k = k + lcp (w.drop k) (w.drop (i + k)) := by
  induction hk : w.length - k generalizing k with
  | zero =>
    have hge : w.length ≤ k := by omega
    have hn1 : ¬ (i + k < w.length) := by omega
    rw [extendLcp]
    simp only [hn1, ↓reduceDIte, List.drop_eq_nil_iff.mpr hge, lcp_nil_left, Nat.add_zero]
  | succ d ih =>
    rw [extendLcp]
    split_ifs with hik heq
    · have ih' := ih (k + 1) (by omega)
      have hk_lt : k < w.length := by omega
      have hadd : i + (k + 1) = i + k + 1 := Nat.add_assoc i k 1
      rw [ih', List.drop_eq_getElem_cons hk_lt, List.drop_eq_getElem_cons hik, lcp_cons_cons, hadd]
      simp only [heq, ↓reduceIte]
      omega
    · have hk_lt : k < w.length := by omega
      rw [List.drop_eq_getElem_cons hk_lt, List.drop_eq_getElem_cons hik, lcp_cons_cons]
      simp only [heq, ↓reduceIte, Nat.add_zero]
    · have hge : w.length ≤ i + k := by omega
      rw [List.drop_eq_nil_iff.mpr hge, lcp_nil_right, Nat.add_zero]

private theorem extendLcp_eq_lcp [DecidableEq α] (w : List α) (i k : ℕ)
    (hk : k ≤ lcp w (w.drop i)) : extendLcp w i k = lcp w (w.drop i) := by
  rw [extendLcp_eq_add, lcp_eq_add_lcp_drop w (w.drop i) hk, List.drop_drop, Nat.add_comm i k]

private theorem getElem_ne_of_lcp_eq [DecidableEq α] (x y : List α) {k : ℕ}
    (hk : lcp x y = k) (hx : k < x.length) (hy : k < y.length) :
    x[k]'hx ≠ y[k]'hy := by
  subst hk
  exact getElem_lcp_ne x y hx hy

/-- Gusfield's linear-time Z-array loop computing `Z[s] = lcp w (w.drop s)` for `1 ≤ s < w.length`
using half-open Z-box `[l, r)` and tracking the total number of character extension steps. -/
@[expose] def zArrayLoop [DecidableEq α] (w : List α) (i l r steps : ℕ) (acc : Array ℕ) :
    Array ℕ × ℕ :=
  if _hi : i < w.length then
    let k₀ := if _h : i < r then
      if hl : i - l < acc.size then min (acc[i - l]'hl) (r - i) else 0
    else 0
    let zi := extendLcp w i k₀
    let steps' := steps + (zi - k₀) + 1
    let (l', r') := if r < i + zi then (i, i + zi) else (l, r)
    zArrayLoop w (i + 1) l' r' steps' (acc.push zi)
  else (acc, steps)
termination_by w.length - i

/-- Linear-time Gusfield Z-array of `w : List α` (`Z[s] = lcp w (w.drop s)` for
`1 ≤ s < w.length`). -/
@[expose] def zArray [DecidableEq α] (w : List α) : Array ℕ :=
  if w.length = 0 then #[] else (zArrayLoop w 1 0 0 0 #[0]).1

/-- Total comparison steps executed by `zArray w`. -/
@[expose] def zArraySteps [DecidableEq α] (w : List α) : ℕ :=
  if w.length = 0 then 0 else (zArrayLoop w 1 0 0 0 #[0]).2

private theorem zArrayLoop_spec [DecidableEq α] (w : List α) (i l r steps : ℕ) (acc : Array ℕ)
    (hi1 : 1 ≤ i) (him : i ≤ w.length) (hsize : acc.size = i)
    (hacc : ∀ (s : ℕ) (_hs0 : 0 < s) (_hsi : s < i), acc[s]'(by omega) = lcp w (w.drop s))
    (hl : l < i) (hr : r ≤ w.length)
    (hbox : if l = 0 then r = 0 else l ≤ r ∧ r = l + acc[l]'(by omega)) :
    ∀ res : Array ℕ × ℕ, res = zArrayLoop w i l r steps acc →
      ∃ hsize_res : res.1.size = w.length,
        (∀ (s : ℕ) (_hs0 : 0 < s) (hsw : s < w.length),
          res.1[s]'(hsize_res.symm ▸ hsw) = lcp w (w.drop s)) ∧
        res.2 ≤ steps + (w.length - r) + (w.length - i) := by
  induction hd : w.length - i generalizing i l r steps acc with
  | zero =>
    intro res hres
    have hi_eq : i = w.length := by omega
    subst hi_eq
    rw [zArrayLoop] at hres
    simp only [lt_irrefl, ↓reduceDIte] at hres
    subst hres
    exact ⟨hsize, hacc, by omega⟩
  | succ d ih =>
    intro res hres
    have hi : i < w.length := by omega
    rw [zArrayLoop] at hres
    simp only [hi, ↓reduceDIte] at hres
    have hk₀_le : (if h : i < r then
        if hl' : i - l < acc.size then min (acc[i - l]'hl') (r - i) else 0 else 0) ≤
        lcp w (w.drop i) := by
      split_ifs with hir hil
      · have hl_ne : l ≠ 0 := by
          rintro rfl
          simp at hbox
          omega
        simp only [hl_ne, ↓reduceIte] at hbox
        have hbox_eq : r = l + acc[l]'(by omega) := hbox.2
        have h1 : acc[i - l]'hil = lcp w (w.drop (i - l)) := hacc (i - l) (by omega) (by omega)
        have h2 : acc[l]'(by omega) = lcp w (w.drop l) := hacc l (by omega) hl
        apply le_lcp_of_take_eq w (w.drop i) (min (acc[i - l]'hil) (r - i))
          (by omega) (by rw [List.length_drop]; omega)
        rw [List.ext_getElem_iff]
        refine ⟨by simp [List.length_drop]; omega, fun t ht1 _ ↦ ?_⟩
        simp only [List.length_take] at ht1
        rw [List.getElem_take, List.getElem_take, List.getElem_drop]
        have ht_il : w[t]'(by omega) = w[(i - l) + t]'(by omega) := by
          have htake1 := take_eq_of_le_lcp w (w.drop (i - l)) (acc[i - l]'hil) (le_of_eq h1)
          have hg1 : ((w.drop (i - l)).take (acc[i - l]'hil))[t]'(
              by simp [List.length_drop]; omega) =
              (w.take (acc[i - l]'hil))[t]'(by simp; omega) := by simp only [htake1]
          rw [List.getElem_take, List.getElem_take, List.getElem_drop] at hg1
          exact hg1.symm
        have ht_l : w[(i - l) + t]'(by omega) = w[i + t]'(by omega) := by
          have htake2 := take_eq_of_le_lcp w (w.drop l) (acc[l]'(by omega)) (le_of_eq h2)
          have hg2 : ((w.drop l).take (acc[l]'(by omega)))[(i - l) + t]'(
              by simp [List.length_drop]; omega) =
              (w.take (acc[l]'(by omega)))[(i - l) + t]'(by simp; omega) := by simp only [htake2]
          rw [List.getElem_take, List.getElem_take, List.getElem_drop] at hg2
          have hidx : w[l + ((i - l) + t)]'(by omega) = w[i + t]'(by omega) := by
            congr 1; omega
          exact hg2.symm.trans hidx
        exact ht_il.trans ht_l
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    set k₀ := if h : i < r then
      if hl' : i - l < acc.size then min (acc[i - l]'hl') (r - i) else 0 else 0
    set zi := extendLcp w i k₀
    have hzi_eq : zi = lcp w (w.drop i) := extendLcp_eq_lcp w i k₀ hk₀_le
    have hzi_le : i + zi ≤ w.length := by
      have hlr := lcp_le_right w (w.drop i)
      rw [List.length_drop] at hlr
      omega
    have hzi_le_of_lt : ∀ (hir : i < r) (hil : i - l < acc.size),
        acc[i - l]'hil < r - i → zi ≤ k₀ := by
      intro hir hil hcase
      have hl_ne : l ≠ 0 := by
        rintro rfl
        simp at hbox
        omega
      have hk₀_val : k₀ = min (acc[i - l]'hil) (r - i) := by simp [k₀, hir, hil]
      have hk₀_eq : k₀ = acc[i - l]'hil := by rw [hk₀_val, min_eq_left (by omega)]
      simp only [hl_ne, ↓reduceIte] at hbox
      have hbox_eq : r = l + acc[l]'(by omega) := hbox.2
      have h1 : acc[i - l]'hil = lcp w (w.drop (i - l)) := hacc (i - l) (by omega) (by omega)
      have h2 : acc[l]'(by omega) = lcp w (w.drop l) := hacc l (by omega) hl
      rw [hzi_eq]
      by_contra hlt
      rw [not_le] at hlt
      have htake_z := take_eq_of_le_lcp w (w.drop i) (k₀ + 1) hlt
      have hgz : (w.take (k₀ + 1))[k₀]'(by simp; omega) =
          ((w.drop i).take (k₀ + 1))[k₀]'(by simp [List.length_drop]; omega) := by
        simp only [htake_z]
      rw [List.getElem_take, List.getElem_take, List.getElem_drop] at hgz
      have hne := getElem_ne_of_lcp_eq w (w.drop (i - l))
        (h1.symm.trans hk₀_eq.symm) (by omega) (by rw [List.length_drop]; omega)
      rw [List.getElem_drop] at hne
      have htake2 := take_eq_of_le_lcp w (w.drop l) (acc[l]'(by omega)) (le_of_eq h2)
      have hg2 : ((w.drop l).take (acc[l]'(by omega)))[(i - l) + k₀]'(
          by simp [List.length_drop]; omega) =
          (w.take (acc[l]'(by omega)))[(i - l) + k₀]'(by simp; omega) := by
        simp only [htake2]
      rw [List.getElem_take, List.getElem_take, List.getElem_drop] at hg2
      have hidx : w[i + k₀]'(by omega) = w[l + ((i - l) + k₀)]'(by omega) := by
        congr 1; omega
      exact hne ((hgz.trans hidx).trans hg2)
    set acc' := acc.push zi
    have hsize' : acc'.size = i + 1 := by simp [acc', hsize]
    have hacc' : ∀ (s : ℕ) (_hs0 : 0 < s) (_hsi : s < i + 1),
        acc'[s]'(by omega) = lcp w (w.drop s) := by
      intro s hs0 hsi
      by_cases hsi' : s < i
      · rw [Array.getElem_push_lt (by omega)]
        exact hacc s hs0 hsi'
      · have hseq : s = i := by omega
        have hget : acc'[s]'(by omega) = (acc.push zi)[acc.size]'(by simp) := by
          congr 1; omega
        rw [hget, Array.getElem_push_eq, hzi_eq, hseq]
    rcases lt_or_ge r (i + zi) with hlt_r | hge_r
    · simp only [hlt_r, ↓reduceIte] at hres
      have hsub_step : zi - k₀ ≤ (i + zi) - r := by
        by_cases hir : i < r
        · have hl_ne : l ≠ 0 := by
            rintro rfl
            simp at hbox
            omega
          have hil : i - l < acc.size := by rw [hsize]; omega
          have hk₀_val : k₀ = min (acc[i - l]'hil) (r - i) := by simp [k₀, hir, hil]
          by_cases hcase : acc[i - l]'hil < r - i
          · have hk₀_eq : k₀ = acc[i - l]'hil := by rw [hk₀_val, min_eq_left (by omega)]
            have hle := hzi_le_of_lt hir hil hcase
            omega
          · have hk₀_eq : k₀ = r - i := by rw [hk₀_val, min_eq_right (by omega)]
            omega
        · have hk₀_eq : k₀ = 0 := by simp [k₀, hir]
          omega
      have hbox' : if i = 0 then i + zi = 0 else
          i ≤ i + zi ∧ i + zi = i + acc'[i]'(by omega) := by
        simp only [show i ≠ 0 by omega, ↓reduceIte]
        refine ⟨by omega, ?_⟩
        have hget : acc'[i]'(by omega) = (acc.push zi)[acc.size]'(by simp) := by
          congr 1; exact hsize.symm
        rw [hget, Array.getElem_push_eq]
      obtain ⟨hsz, ha, hst⟩ :=
        ih (i + 1) i (i + zi) (steps + (zi - k₀) + 1) acc' (by omega) hi hsize' hacc'
          (by omega) hzi_le hbox' (by omega) res hres
      have hst' : res.2 ≤ steps + (w.length - r) + (w.length - i) := by
        have hpot : (zi - k₀) + 1 + (w.length - (i + zi)) + (w.length - (i + 1)) ≤
            (w.length - r) + (w.length - i) := by
          omega
        omega
      exact ⟨hsz, ha, hd ▸ hst'⟩
    · have hnot : ¬ (r < i + zi) := not_lt_of_ge hge_r
      simp only [hnot, ↓reduceIte] at hres
      have hsub_step : zi - k₀ = 0 := by
        by_cases hir : i < r
        · have hl_ne : l ≠ 0 := by
            rintro rfl
            simp at hbox
            omega
          have hil : i - l < acc.size := by rw [hsize]; omega
          have hk₀_val : k₀ = min (acc[i - l]'hil) (r - i) := by simp [k₀, hir, hil]
          by_cases hcase : acc[i - l]'hil < r - i
          · have hk₀_eq : k₀ = acc[i - l]'hil := by rw [hk₀_val, min_eq_left (by omega)]
            have hle := hzi_le_of_lt hir hil hcase
            omega
          · have hk₀_eq : k₀ = r - i := by rw [hk₀_val, min_eq_right (by omega)]
            omega
        · omega
      have hbox' : if l = 0 then r = 0 else
          l ≤ r ∧ r = l + acc'[l]'(by omega) := by
        split_ifs with hl0
        · simp only [hl0, ↓reduceIte] at hbox; exact hbox
        · simp only [hl0, ↓reduceIte] at hbox
          refine ⟨hbox.1, ?_⟩
          have hpush : acc'[l]'(by omega) = acc[l]'(by omega) :=
            Array.getElem_push_lt (by omega)
          rw [hpush]
          exact hbox.2
      obtain ⟨hsz, ha, hst⟩ :=
        ih (i + 1) l r (steps + (zi - k₀) + 1) acc' (by omega) hi hsize' hacc'
          (by omega) hr hbox' (by omega) res hres
      have hst' : res.2 ≤ steps + (w.length - r) + (w.length - i) := by
        have hpot : (zi - k₀) + 1 + (w.length - r) + (w.length - (i + 1)) ≤
            (w.length - r) + (w.length - i) := by
          omega
        omega
      exact ⟨hsz, ha, hd ▸ hst'⟩

/-- Size of `zArray w` equals `w.length`. -/
@[simp]
theorem zArray_size [DecidableEq α] (w : List α) : (zArray w).size = w.length := by
  rw [zArray]
  split_ifs with h0
  · simp [h0]
  · have hm1 : 1 ≤ w.length := Nat.pos_of_ne_zero h0
    have hbox : if (0 : ℕ) = 0 then (0 : ℕ) = 0 else 0 ≤ 0 ∧ 0 = 0 + (#[0])[0]'(by simp) := by
      simp
    exact (zArrayLoop_spec w 1 0 0 0 #[0] le_rfl hm1 rfl
      (fun _ hs1 hs2 ↦ False.elim (by omega)) Nat.zero_lt_one (Nat.zero_le _) hbox
      (zArrayLoop w 1 0 0 0 #[0]) rfl).1

/-- For every positive index `1 ≤ s < w.length`, `(zArray w)[s] = lcp w (w.drop s)`. -/
theorem zArray_getElem [DecidableEq α] (w : List α) {s : ℕ} (hs0 : 0 < s) (hsw : s < w.length) :
    (zArray w)[s]'(by rw [zArray_size]; exact hsw) = lcp w (w.drop s) := by
  have hm1 : 1 ≤ w.length := by omega
  have h0 : w.length ≠ 0 := by omega
  have hbox : if (0 : ℕ) = 0 then (0 : ℕ) = 0 else 0 ≤ 0 ∧ 0 = 0 + (#[0])[0]'(by simp) := by
    simp
  obtain ⟨_, hspec, _⟩ := zArrayLoop_spec w 1 0 0 0 #[0] le_rfl hm1 rfl
    (fun _ hs1 hs2 ↦ False.elim (by omega)) Nat.zero_lt_one (Nat.zero_le _) hbox
    (zArrayLoop w 1 0 0 0 #[0]) rfl
  simpa [zArray, h0] using hspec s hs0 hsw

/-- `zArray w` executes at most `2 * w.length` comparison steps ($O(m)$ time). -/
theorem zArraySteps_le [DecidableEq α] (w : List α) : zArraySteps w ≤ 2 * w.length := by
  rw [zArraySteps]
  split_ifs with h0
  · simp
  · have hm1 : 1 ≤ w.length := Nat.pos_of_ne_zero h0
    have hbox : if (0 : ℕ) = 0 then (0 : ℕ) = 0 else 0 ≤ 0 ∧ 0 = 0 + (#[0])[0]'(by simp) := by
      simp
    obtain ⟨_, _, hspec⟩ := zArrayLoop_spec w 1 0 0 0 #[0] le_rfl hm1 rfl
      (fun _ hs1 hs2 ↦ False.elim (by omega)) Nat.zero_lt_one (Nat.zero_le _) hbox
      (zArrayLoop w 1 0 0 0 #[0]) rfl
    omega

end ZArray

end Papers.arxiv_2602_03337
