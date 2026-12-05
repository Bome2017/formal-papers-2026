module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wai Lee, "Prescribed realisation of
   longest runs in continued fractions", arXiv:2606.00505, https://arxiv.org/abs/2606.00505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00505.StageScales

/-!
# Cantor-Type Set Construction and Run-Control Inclusion

Formalizes the block expansion construction ($U_k^+$, $\mathcal{K}_{\lambda,f,M,B}$,
$\zeta_{\lambda,f,M}$, $\mathfrak{F}_{\lambda,f}$, $\mathfrak{F}_{\lambda,f,N}$) and
Proposition 2 of Ying Wai Lee,
*Prescribed realisation of longest runs in continued fractions* (`arXiv:2606.00505`,
Sections 4 and 6).

## Main declarations

- `Papers.arxiv_2606_00505.freeBlock`, `Papers.arxiv_2606_00505.expandBlock`,
  `Papers.arxiv_2606_00505.stageIndex`, `Papers.arxiv_2606_00505.expandSeq`,
  `Papers.arxiv_2606_00505.stagePrefix`
- `Papers.arxiv_2606_00505.cantorSet`, `Papers.arxiv_2606_00505.zetaMap`
- `Papers.arxiv_2606_00505.eventualDomSet`, `Papers.arxiv_2606_00505.eventualDomSetFrom`
- `Papers.arxiv_2606_00505.cantorSet_subset_eventualDomSet` (Proposition 2)

## Source correspondence

`main.tex` (`arXiv:2606.00505`), Section 4 (lines 371–493) and
Section 6 (lines 787–795): block expansion $U_k^+$, $\mathcal{K}_{\lambda,f,M,B}$,
$\zeta_{\lambda,f,M,B}$, $\mathfrak{F}_{\lambda,f}$, $\mathfrak{F}_{\lambda,f,N}$, and
Proposition 2.

## Formalization Notes

None.
-/

public section

open Filter GenContFract Topology
open scoped ENNReal

namespace Papers.arxiv_2606_00505

/-! ### Free Blocks, Expanded Blocks, and Stage Indexing -/

section BlockConstruction

/-- Free digit block $U_k$ of length $g_k$ extracted from `a` starting at `freeStart lam f M k + 1`
(empty at `k = 0`). -/
noncomputable def freeBlock (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (a : ℕ → ℕ) (k : ℕ) : List ℕ :=
  if k = 0 then []
  else (List.range (stageG lam f M k)).map fun i ↦ a (freeStart lam f M k + i + 1)

/-- Definitional equation for `freeBlock`. -/
theorem freeBlock_def (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    freeBlock lam f M a k =
      if k = 0 then []
      else (List.range (stageG lam f M k)).map fun i ↦ a (freeStart lam f M k + i + 1) := by rfl

/-- `freeBlock lam f M a 0 = []`. -/
@[simp, grind =]
theorem freeBlock_zero (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (a : ℕ → ℕ) :
    freeBlock lam f M a 0 = [] := by rfl

/-- Length of `freeBlock lam f M a k` for `1 ≤ k`. -/
theorem freeBlock_length (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (a : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (freeBlock lam f M a k).length = stageG lam f M k := by
  have hk0 : k ≠ 0 := by omega
  simp [freeBlock_def, hk0]

/-- Entry formula for `freeBlock lam f M a k` when `1 ≤ k` and `i < stageG lam f M k`. -/
theorem freeBlock_getElem (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (a : ℕ → ℕ) {k i : ℕ}
    (hk : 1 ≤ k) (hi : i < stageG lam f M k) :
    (freeBlock lam f M a k)[i]'(by rw [freeBlock_length lam f M a hk]; exact hi) =
      a (freeStart lam f M k + i + 1) := by
  have hk0 : k ≠ 0 := by omega
  simp [freeBlock_def, hk0]

/-- Bounds preservation on `freeBlock`. -/
theorem mem_freeBlock_bounds {lam : ℕ} {f : ℕ → ℕ} {M : ℕ} {a : ℕ → ℕ} {B : ℕ}
    (ha : ∀ n, 1 ≤ n → 1 ≤ a n ∧ a n ≤ B) (k : ℕ) :
    ∀ d ∈ freeBlock lam f M a k, 1 ≤ d ∧ d ≤ B := by
  intro d hd
  by_cases hk0 : k = 0
  · subst hk0; simp at hd
  · rw [freeBlock_def, ite_eq_right hk0, List.mem_map] at hd
    rcases hd with ⟨i, _, rfl⟩
    exact ha _ (by omega)

/-- Expanded stage-`k` block $U_k^+$ obtained by inserting $\sigma_1 \sigma_2$ after each
length-$m_k$ piece of `U` and appending $\sigma_1 \lambda^{s_k} \sigma_2$. -/
noncomputable def expandBlock (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) (U : List ℕ) : List ℕ :=
  let m := stageM lam f M k
  let p := stageP lam f M k
  let q := stageQ lam f M k
  let s := stageS lam f M k
  let pieces := (List.range p).flatMap fun i ↦
    ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]
  let rem := (U.drop (p * m)).take q
  pieces ++ rem ++ [lam + 1] ++ List.replicate s lam ++ [lam + 2]

/-- Definitional equation for `expandBlock`. -/
theorem expandBlock_def (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) (U : List ℕ) :
    expandBlock lam f M k U =
      ((List.range (stageP lam f M k)).flatMap fun i ↦
          ((U.drop (i * stageM lam f M k)).take (stageM lam f M k)) ++ [lam + 1, lam + 2]) ++
        (U.drop (stageP lam f M k * stageM lam f M k)).take (stageQ lam f M k) ++
        [lam + 1] ++ List.replicate (stageS lam f M k) lam ++ [lam + 2] := by rfl

private lemma flatMap_pieces_length (lam : ℕ) (U : List ℕ) (m p : ℕ) (hpm : p * m ≤ U.length) :
    ((List.range p).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]).length =
      p * (m + 2) := by
  induction p with
  | zero => simp
  | succ r ih =>
    have hrm : r * m ≤ U.length := (Nat.mul_le_mul_right m (Nat.le_succ r)).trans hpm
    have htake : ((U.drop (r * m)).take m).length = m := by
      rw [List.length_take, List.length_drop]
      have hsub : m ≤ U.length - r * m := by
        have : (r + 1) * m = r * m + m := by ring
        omega
      exact Nat.min_eq_left hsub
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih hrm, List.length_append, List.length_cons, List.length_cons, List.length_nil, htake]
    ring

/-- Length of `expandBlock lam f M k U` equals `stageL lam f M k` whenever `U.length = stageG`. -/
theorem expandBlock_length {lam : ℕ} {f : ℕ → ℕ} {M k : ℕ} {U : List ℕ}
    (hU : U.length = stageG lam f M k) :
    (expandBlock lam f M k U).length = stageL lam f M k := by
  rw [expandBlock_def]
  have hsum := stageP_mul_stageM_add_stageQ lam f M k
  have hpm : stageP lam f M k * stageM lam f M k ≤ U.length := by rw [hU]; omega
  have hq : ((U.drop (stageP lam f M k * stageM lam f M k)).take (stageQ lam f M k)).length =
      stageQ lam f M k := by
    rw [List.length_take, List.length_drop, hU]
    exact Nat.min_eq_left (by omega)
  have hmul_eq : stageP lam f M k * (stageM lam f M k + 2) =
      stageP lam f M k * stageM lam f M k + 2 * stageP lam f M k := by ring
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  rw [flatMap_pieces_length lam U _ _ hpm, hq, stageL_def, stageD_def]
  omega

/-- Every entry of `expandBlock lam f M k U` lies in `{1, …, B}` when `1 ≤ lam`, `lam + 2 ≤ B`,
and all entries of `U` lie in `{1, …, B}`. -/
theorem mem_expandBlock_bounds {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ} {M k B : ℕ}
    (hB : lam + 2 ≤ B) {U : List ℕ} (hU : ∀ d ∈ U, 1 ≤ d ∧ d ≤ B) :
    ∀ d ∈ expandBlock lam f M k U, 1 ≤ d ∧ d ≤ B := by
  intro d hd
  rw [expandBlock_def] at hd
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, List.mem_replicate, ne_eq, or_false] at hd
  rcases hd with (((⟨i, _, hi⟩ | hrem) | hsep1) | hrep) | hsep2
  · rcases hi with hdrop | hseps
    · exact hU d (List.mem_of_mem_drop (List.mem_of_mem_take hdrop))
    · rcases hseps with rfl | rfl <;> omega
  · exact hU d (List.mem_of_mem_drop (List.mem_of_mem_take hrem))
  · subst hsep1; omega
  · rcases hrep with ⟨_, rfl⟩; omega
  · subst hsep2; omega

private lemma flatMap_pieces_getElem (lam : ℕ) (U : List ℕ) (m p : ℕ)
    (hpm : p * m ≤ U.length) {j : ℕ} (hj : j < p * (m + 2)) :
    ((List.range p).flatMap fun i ↦
        ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2])[j]'(by
          rw [flatMap_pieces_length lam U m p hpm]; exact hj) =
      if hmod : j % (m + 2) < m then
        U[(j / (m + 2)) * m + j % (m + 2)]'(by
          have hdiv : j / (m + 2) < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr hj
          have hmul : (j / (m + 2) + 1) * m ≤ p * m := Nat.mul_le_mul_right m hdiv
          have hmul_eq : (j / (m + 2) + 1) * m = (j / (m + 2)) * m + m := by ring
          omega)
      else if j % (m + 2) = m then lam + 1
      else lam + 2 := by
  induction p with
  | zero => simp at hj
  | succ r ih =>
    have hrm : r * m ≤ U.length := (Nat.mul_le_mul_right m (Nat.le_succ r)).trans hpm
    have hlen_pref :
        ((List.range r).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]).length =
          r * (m + 2) := flatMap_pieces_length lam U m r hrm
    have hlen_last : (((U.drop (r * m)).take m) ++ [lam + 1, lam + 2]).length = m + 2 := by
      rw [List.length_append, List.length_take, List.length_drop, List.length_cons,
        List.length_cons, List.length_nil]
      have : m ≤ U.length - r * m := by
        have : (r + 1) * m = r * m + m := by ring
        omega
      rw [Nat.min_eq_left this]
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hjr : j < r * (m + 2)
    · rw [List.getElem_append_left (by rw [hlen_pref]; exact hjr)]
      exact ih hrm hjr
    · rw [List.getElem_append_right (by rw [hlen_pref]; omega)]
      have hdiv_eq : j / (m + 2) = r := by
        have hlo : r ≤ j / (m + 2) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hhi : j / (m + 2) < r + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hj
        omega
      have hsub_eq : j - r * (m + 2) = j % (m + 2) := by
        have hdm := Nat.div_add_mod j (m + 2)
        rw [hdiv_eq, mul_comm (m + 2) r] at hdm
        omega
      simp only [hlen_pref, hdiv_eq]
      have htake_len : ((U.drop (r * m)).take m).length = m := by
        rw [List.length_take, List.length_drop]
        have : (r + 1) * m = r * m + m := by ring
        exact Nat.min_eq_left (by omega)
      by_cases hm : j % (m + 2) < m
      · rw [dite_eq_left hm]
        simp only [hsub_eq, List.getElem_append_left (by rw [htake_len]; exact hm),
          List.getElem_take, List.getElem_drop]
      · rw [dite_eq_right hm]
        have hmod_lt : j % (m + 2) < m + 2 := Nat.mod_lt j (by omega)
        have heq_sub :
            (((U.drop (r * m)).take m) ++ [lam + 1, lam + 2])[j - r * (m + 2)]'(by
              rw [hlen_last]; omega) =
            (((U.drop (r * m)).take m) ++ [lam + 1, lam + 2])[j % (m + 2)]'(by
              rw [hlen_last]; omega) := by congr 1
        rw [heq_sub, List.getElem_append_right (by rw [htake_len]; omega)]
        have heq_m :
            ([lam + 1, lam + 2] : List ℕ)[
                j % (m + 2) - ((U.drop (r * m)).take m).length]'(by
                  rw [htake_len]; simp; omega) =
            ([lam + 1, lam + 2] : List ℕ)[j % (m + 2) - m]'(by simp; omega) := by
          congr 1; rw [htake_len]
        rw [heq_m]
        by_cases heqm : j % (m + 2) = m
        · rw [ite_eq_left heqm]
          have h0 :
              ([lam + 1, lam + 2] : List ℕ)[j % (m + 2) - m]'(by simp; omega) =
                ([lam + 1, lam + 2] : List ℕ)[0]'(by simp) := by
            congr 1; omega
          rw [h0]; rfl
        · rw [ite_eq_right heqm]
          have h1 :
              ([lam + 1, lam + 2] : List ℕ)[j % (m + 2) - m]'(by simp; omega) =
                ([lam + 1, lam + 2] : List ℕ)[1]'(by simp) := by
            congr 1; omega
          rw [h1]; rfl

/-- Exact element formula for `expandBlock lam f M k U` at index `j < stageL lam f M k`. -/
theorem expandBlock_getElem {lam : ℕ} {f : ℕ → ℕ} {M k : ℕ} {U : List ℕ}
    (hU : U.length = stageG lam f M k) {j : ℕ} (hj : j < stageL lam f M k) :
    (expandBlock lam f M k U)[j]'(by rw [expandBlock_length hU]; exact hj) =
      if h1 : j < stageP lam f M k * (stageM lam f M k + 2) then
        if hmod : j % (stageM lam f M k + 2) < stageM lam f M k then
          U[(j / (stageM lam f M k + 2)) * stageM lam f M k +
              j % (stageM lam f M k + 2)]'(by
            have hdiv : j / (stageM lam f M k + 2) < stageP lam f M k :=
              (Nat.div_lt_iff_lt_mul (by omega)).mpr h1
            have hpm := stageP_mul_stageM_add_stageQ lam f M k
            have hmul : (j / (stageM lam f M k + 2) + 1) * stageM lam f M k ≤
                stageP lam f M k * stageM lam f M k :=
              Nat.mul_le_mul_right _ hdiv
            have hmul_eq : (j / (stageM lam f M k + 2) + 1) * stageM lam f M k =
                (j / (stageM lam f M k + 2)) * stageM lam f M k + stageM lam f M k := by ring
            omega)
        else if j % (stageM lam f M k + 2) = stageM lam f M k then lam + 1
        else lam + 2
      else if h2 :
          j < stageP lam f M k * (stageM lam f M k + 2) + stageQ lam f M k then
        U[stageP lam f M k * stageM lam f M k +
            (j - stageP lam f M k * (stageM lam f M k + 2))]'(by
          have hpm := stageP_mul_stageM_add_stageQ lam f M k
          omega)
      else if j = stageP lam f M k * (stageM lam f M k + 2) + stageQ lam f M k then
        lam + 1
      else if j < stageP lam f M k * (stageM lam f M k + 2) + stageQ lam f M k + 1 +
          stageS lam f M k then
        lam
      else lam + 2 := by
  have hsum : stageP lam f M k * stageM lam f M k + stageQ lam f M k = stageG lam f M k :=
    stageP_mul_stageM_add_stageQ lam f M k
  have hpm : stageP lam f M k * stageM lam f M k ≤ U.length := by rw [hU]; omega
  have hplen :
      ((List.range (stageP lam f M k)).flatMap fun i ↦
          ((U.drop (i * stageM lam f M k)).take (stageM lam f M k)) ++ [lam + 1, lam + 2]).length =
        stageP lam f M k * (stageM lam f M k + 2) :=
    flatMap_pieces_length lam U _ _ hpm
  have hqlen :
      ((U.drop (stageP lam f M k * stageM lam f M k)).take (stageQ lam f M k)).length =
        stageQ lam f M k := by
    rw [List.length_take, List.length_drop, hU]; exact Nat.min_eq_left (by omega)
  have hmul_eq : stageP lam f M k * (stageM lam f M k + 2) =
      stageP lam f M k * stageM lam f M k + 2 * stageP lam f M k := by ring
  have hL : stageL lam f M k =
      stageP lam f M k * (stageM lam f M k + 2) + stageQ lam f M k + 1 + stageS lam f M k + 1 := by
    rw [stageL_def, stageD_def]
    omega
  simp only [expandBlock_def, List.append_assoc]
  by_cases h1 : j < stageP lam f M k * (stageM lam f M k + 2)
  · rw [dite_eq_left h1, List.getElem_append_left (by rw [hplen]; exact h1)]
    exact flatMap_pieces_getElem lam U _ _ hpm h1
  · rw [dite_eq_right h1, List.getElem_append_right (by rw [hplen]; omega)]
    have hidx_rem :
        ((U.drop (stageP lam f M k * stageM lam f M k)).take (stageQ lam f M k) ++
            ([lam + 1] ++ (List.replicate (stageS lam f M k) lam ++ [lam + 2])))[
              j - ((List.range (stageP lam f M k)).flatMap fun i ↦
                ((U.drop (i * stageM lam f M k)).take (stageM lam f M k)) ++
                  [lam + 1, lam + 2]).length]'(by
              simp only [List.length_append, List.length_cons, List.length_replicate, hqlen, hplen]
              omega) =
        ((U.drop (stageP lam f M k * stageM lam f M k)).take (stageQ lam f M k) ++
            ([lam + 1] ++ (List.replicate (stageS lam f M k) lam ++ [lam + 2])))[
              j - stageP lam f M k * (stageM lam f M k + 2)]'(by
              simp only [List.length_append, List.length_cons, List.length_replicate, hqlen]
              omega) := by
      congr 1; rw [hplen]
    rw [hidx_rem]
    by_cases h2 : j < stageP lam f M k * (stageM lam f M k + 2) + stageQ lam f M k
    · rw [dite_eq_left h2, List.getElem_append_left (by rw [hqlen]; omega),
        List.getElem_take, List.getElem_drop]
    · rw [dite_eq_right h2, List.getElem_append_right (by rw [hqlen]; omega)]
      have hidx_tail :
          ([lam + 1] ++ (List.replicate (stageS lam f M k) lam ++ [lam + 2]))[
              j - stageP lam f M k * (stageM lam f M k + 2) -
                ((U.drop (stageP lam f M k * stageM lam f M k)).take (stageQ lam f M k)).length]'(by
              simp only [List.length_append, List.length_cons, List.length_replicate, hqlen]
              omega) =
          ([lam + 1] ++ (List.replicate (stageS lam f M k) lam ++ [lam + 2]))[
              j - stageP lam f M k * (stageM lam f M k + 2) - stageQ lam f M k]'(by
              simp; omega) := by
        congr 1; rw [hqlen]
      rw [hidx_tail]
      by_cases h3 : j = stageP lam f M k * (stageM lam f M k + 2) + stageQ lam f M k
      · rw [ite_eq_left h3]
        have hzero_rhs :
            ([lam + 1] ++ (List.replicate (stageS lam f M k) lam ++ [lam + 2]))[
                j - stageP lam f M k * (stageM lam f M k + 2) - stageQ lam f M k]'(by
                simp; omega) =
              ([lam + 1] ++ (List.replicate (stageS lam f M k) lam ++ [lam + 2]))[0]'(by
                simp) := by
          congr 1; omega
        rw [hzero_rhs]; rfl
      · rw [ite_eq_right h3]
        have hsub : j - stageP lam f M k * (stageM lam f M k + 2) - stageQ lam f M k =
            (j - (stageP lam f M k * (stageM lam f M k + 2) + stageQ lam f M k + 1)) + 1 := by
          omega
        by_cases h4 : j < stageP lam f M k * (stageM lam f M k + 2) + stageQ lam f M k + 1 +
            stageS lam f M k
        · rw [ite_eq_left h4]
          have hcons :
              ([lam + 1] ++ (List.replicate (stageS lam f M k) lam ++ [lam + 2]))[
                  j - stageP lam f M k * (stageM lam f M k + 2) - stageQ lam f M k]'(by
                simp; omega) =
              (List.replicate (stageS lam f M k) lam ++ [lam + 2])[
                j - (stageP lam f M k * (stageM lam f M k + 2) + stageQ lam f M k + 1)]'(by
                  simp; omega) := by
            simp [hsub]
          rw [hcons, List.getElem_append_left (by simp; omega), List.getElem_replicate]
        · rw [ite_eq_right h4]
          have ht_eq :
              j - (stageP lam f M k * (stageM lam f M k + 2) + stageQ lam f M k + 1) =
                stageS lam f M k := by
            omega
          have hcons :
              ([lam + 1] ++ (List.replicate (stageS lam f M k) lam ++ [lam + 2]))[
                  j - stageP lam f M k * (stageM lam f M k + 2) - stageQ lam f M k]'(by
                simp; omega) =
              (List.replicate (stageS lam f M k) lam ++ [lam + 2])[
                j - (stageP lam f M k * (stageM lam f M k + 2) + stageQ lam f M k + 1)]'(by
                  simp; omega) := by
            simp [hsub]
          rw [hcons, List.getElem_append_right (by simp; omega)]
          simp [ht_eq]

/-- Unique stage index `k ≥ 1` such that `stageT (k - 1) ≤ n < stageT k` for `1 ≤ n`. -/
noncomputable def stageIndex (lam : ℕ) (f : ℕ → ℕ) (M n : ℕ) : ℕ :=
  Nat.find (⟨n, succ_le_stageT lam f M n⟩ : ∃ k, n + 1 ≤ stageT lam f M k)

/-- Definitional equation for `stageIndex`. -/
theorem stageIndex_def (lam : ℕ) (f : ℕ → ℕ) (M n : ℕ) :
    stageIndex lam f M n =
      Nat.find (⟨n, succ_le_stageT lam f M n⟩ : ∃ k, n + 1 ≤ stageT lam f M k) := by rfl

/-- For `1 ≤ n`, `1 ≤ stageIndex lam f M n`. -/
theorem one_le_stageIndex (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ stageIndex lam f M n := by
  by_contra h0
  have hzero : stageIndex lam f M n = 0 := by omega
  have hspec : n + 1 ≤ stageT lam f M (stageIndex lam f M n) :=
    Nat.find_spec (⟨n, succ_le_stageT lam f M n⟩ : ∃ k, n + 1 ≤ stageT lam f M k)
  rw [hzero, stageT_zero] at hspec
  omega

/-- Lower endpoint `stageT (stageIndex - 1) ≤ n` for `1 ≤ n`. -/
theorem stageT_pred_stageIndex_le (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    stageT lam f M (stageIndex lam f M n - 1) ≤ n := by
  have hk := one_le_stageIndex lam f M hn
  have hmin : ¬ (n + 1 ≤ stageT lam f M (stageIndex lam f M n - 1)) :=
    Nat.find_min (⟨n, succ_le_stageT lam f M n⟩ : ∃ k, n + 1 ≤ stageT lam f M k)
      (show stageIndex lam f M n - 1 < stageIndex lam f M n by omega)
  omega

/-- Upper endpoint `n < stageT (stageIndex)`. -/
theorem lt_stageT_stageIndex (lam : ℕ) (f : ℕ → ℕ) (M n : ℕ) :
    n < stageT lam f M (stageIndex lam f M n) := by
  have hspec : n + 1 ≤ stageT lam f M (stageIndex lam f M n) :=
    Nat.find_spec (⟨n, succ_le_stageT lam f M n⟩ : ∃ k, n + 1 ≤ stageT lam f M k)
  omega

/-- Uniqueness of `stageIndex`: if `1 ≤ k` and `stageT (k - 1) ≤ n < stageT k`, then
`stageIndex lam f M n = k`. -/
theorem stageIndex_eq_of_mem {lam : ℕ} {f : ℕ → ℕ} {M n k : ℕ} (hk : 1 ≤ k)
    (hlo : stageT lam f M (k - 1) ≤ n) (hhi : n < stageT lam f M k) :
    stageIndex lam f M n = k := by
  have hn : 1 ≤ n := (one_le_stageT lam f M (k - 1)).trans hlo
  have hj1 : 1 ≤ stageIndex lam f M n := one_le_stageIndex lam f M hn
  have hj_lo := stageT_pred_stageIndex_le lam f M hn
  have hj_hi := lt_stageT_stageIndex lam f M n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : stageT lam f M (stageIndex lam f M n) ≤ stageT lam f M (k - 1) :=
      (stageT_strictMono lam f M).monotone (by omega)
    omega
  · have hle : stageT lam f M k ≤ stageT lam f M (stageIndex lam f M n - 1) :=
      (stageT_strictMono lam f M).monotone (by omega)
    omega

/-- Infinite expanded digit sequence $[U_1^+ U_2^+ U_3^+ \cdots]$ (`0` at index `0`). -/
noncomputable def expandSeq (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (U : ℕ → List ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let k := stageIndex lam f M (n + 1)
    (expandBlock lam f M k (U k))[n + 1 - stageT lam f M (k - 1)]?.getD 1

/-- Definitional equation for `expandSeq`. -/
theorem expandSeq_def (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (U : ℕ → List ℕ) (n : ℕ) :
    expandSeq lam f M U n =
      match n with
      | 0 => 0
      | m + 1 =>
        let k := stageIndex lam f M (m + 1)
        (expandBlock lam f M k (U k))[m + 1 - stageT lam f M (k - 1)]?.getD 1 := by
  cases n <;> rfl

/-- `expandSeq lam f M U 0 = 0`. -/
@[simp, grind =]
theorem expandSeq_zero (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (U : ℕ → List ℕ) :
    expandSeq lam f M U 0 = 0 := by rfl

/-- Congruence of `expandSeq` for equal block sequences at `k ≥ 1`. -/
theorem expandSeq_congr {lam : ℕ} {f : ℕ → ℕ} {M : ℕ} {U V : ℕ → List ℕ}
    (hUV : ∀ k, 1 ≤ k → U k = V k) :
    expandSeq lam f M U = expandSeq lam f M V := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    have hk : 1 ≤ stageIndex lam f M (m + 1) := one_le_stageIndex lam f M (by omega)
    rw [expandSeq_def, expandSeq_def]
    dsimp only
    rw [hUV _ hk]

/-- Stage-wise evaluation of `expandSeq` at offset `r < stageL lam f M k` in stage `k ≥ 1`. -/
theorem expandSeq_stage_apply {lam : ℕ} {f : ℕ → ℕ} {M : ℕ} {U : ℕ → List ℕ} {k r : ℕ}
    (hk : 1 ≤ k) (hU : (U k).length = stageG lam f M k) (hr : r < stageL lam f M k) :
    expandSeq lam f M U (stageT lam f M (k - 1) + r) =
      (expandBlock lam f M k (U k))[r]'(by rw [expandBlock_length hU]; exact hr) := by
  have h1 : 1 ≤ stageT lam f M (k - 1) + r :=
    Nat.le_add_right_of_le (one_le_stageT lam f M (k - 1))
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h1
  have hlo : stageT lam f M (k - 1) ≤ m + 1 := by omega
  have hhi : m + 1 < stageT lam f M k := by
    rw [stageT_eq_prev_add_stageL lam f M hk]; omega
  have hidx : stageIndex lam f M (m + 1) = k := stageIndex_eq_of_mem hk hlo hhi
  have hr_eq : m + 1 - stageT lam f M (k - 1) = r := by omega
  have hr_len : r < (expandBlock lam f M k (U k)).length := by
    rw [expandBlock_length hU]; exact hr
  rw [hm, expandSeq_def]
  dsimp only
  rw [hidx, hr_eq, List.getElem?_eq_getElem hr_len]
  rfl

/-- Every entry of `expandSeq lam f M U` (`1 ≤ n`) lies in `{1, …, B}` under block bounds. -/
theorem expandSeq_bounds {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ} {M B : ℕ}
    (hB : lam + 2 ≤ B) {U : ℕ → List ℕ}
    (hU : ∀ k, 1 ≤ k → (U k).length = stageG lam f M k ∧ ∀ d ∈ U k, 1 ≤ d ∧ d ≤ B)
    {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ expandSeq lam f M U n ∧ expandSeq lam f M U n ≤ B := by
  set k := stageIndex lam f M n
  have hk : 1 ≤ k := one_le_stageIndex lam f M hn
  have hlo : stageT lam f M (k - 1) ≤ n := stageT_pred_stageIndex_le lam f M hn
  have hhi : n < stageT lam f M k := lt_stageT_stageIndex lam f M n
  have hr : n - stageT lam f M (k - 1) < stageL lam f M k := by
    rw [stageT_eq_prev_add_stageL lam f M hk] at hhi; omega
  have heq := expandSeq_stage_apply (U := U) hk (hU k hk).1 hr
  rw [show stageT lam f M (k - 1) + (n - stageT lam f M (k - 1)) = n by omega] at heq
  rw [heq]
  exact mem_expandBlock_bounds hlam hB (hU k hk).2 _ (List.getElem_mem _)

/-- Concatenation of the first `k` expanded blocks `U_1^+ ⋯ U_k^+`. -/
noncomputable def stagePrefix (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (U : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => stagePrefix lam f M U k ++ expandBlock lam f M (k + 1) (U (k + 1))

/-- Definitional equation for `stagePrefix`. -/
theorem stagePrefix_def (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (U : ℕ → List ℕ) (k : ℕ) :
    stagePrefix lam f M U k = match k with
      | 0 => []
      | j + 1 => stagePrefix lam f M U j ++ expandBlock lam f M (j + 1) (U (j + 1)) := by
  cases k <;> rfl

/-- `stagePrefix lam f M U 0 = []`. -/
@[simp, grind =]
theorem stagePrefix_zero (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (U : ℕ → List ℕ) :
    stagePrefix lam f M U 0 = [] := by rfl

/-- Recurrence `stagePrefix lam f M U (k + 1) = stagePrefix lam f M U k ++ expandBlock ...`. -/
theorem stagePrefix_succ (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (U : ℕ → List ℕ) (k : ℕ) :
    stagePrefix lam f M U (k + 1) =
      stagePrefix lam f M U k ++ expandBlock lam f M (k + 1) (U (k + 1)) := by rfl

/-- Length of `stagePrefix lam f M U k` is `stageT lam f M k - 1`. -/
theorem stagePrefix_length {lam : ℕ} {f : ℕ → ℕ} {M : ℕ} {U : ℕ → List ℕ}
    (hU : ∀ k, 1 ≤ k → (U k).length = stageG lam f M k) (k : ℕ) :
    (stagePrefix lam f M U k).length = stageT lam f M k - 1 := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [stagePrefix_succ, List.length_append, ih, expandBlock_length (hU (j + 1) (by omega)),
      stageT_succ]
    have ht := one_le_stageT lam f M j
    omega

/-- `stagePrefix lam f M U k` agrees entrywise with `expandSeq lam f M U (i + 1)`. -/
theorem stagePrefix_getElem {lam : ℕ} {f : ℕ → ℕ} {M : ℕ} {U : ℕ → List ℕ}
    (hU : ∀ k, 1 ≤ k → (U k).length = stageG lam f M k) (k : ℕ) {i : ℕ}
    (hi : i < stageT lam f M k - 1) :
    (stagePrefix lam f M U k)[i]'(by rw [stagePrefix_length hU k]; exact hi) =
      expandSeq lam f M U (i + 1) := by
  induction k with
  | zero => simp at hi
  | succ j ih =>
    have hlenj : (stagePrefix lam f M U j).length = stageT lam f M j - 1 :=
      stagePrefix_length hU j
    simp only [stagePrefix_succ]
    by_cases hij : i < stageT lam f M j - 1
    · rw [List.getElem_append_left (by rw [hlenj]; exact hij)]
      exact ih hij
    · rw [List.getElem_append_right (by rw [hlenj]; omega)]
      have hlen_blk : i - (stageT lam f M j - 1) < stageL lam f M (j + 1) := by
        rw [stageT_succ] at hi; omega
      have heq := expandSeq_stage_apply (U := U) (k := j + 1) (r := i - (stageT lam f M j - 1))
        (by omega) (hU (j + 1) (by omega)) hlen_blk
      have htj := one_le_stageT lam f M j
      rw [show j + 1 - 1 = j from rfl,
        show stageT lam f M j + (i - (stageT lam f M j - 1)) = i + 1 by omega] at heq
      have hidx_p :
          (expandBlock lam f M (j + 1) (U (j + 1)))[i - (stagePrefix lam f M U j).length]'(by
            rw [hlenj, expandBlock_length (hU (j + 1) (by omega))]; exact hlen_blk) =
          (expandBlock lam f M (j + 1) (U (j + 1)))[i - (stageT lam f M j - 1)]'(by
            rw [expandBlock_length (hU (j + 1) (by omega))]; exact hlen_blk) := by
        congr 1; rw [hlenj]
      rw [hidx_p, ← heq]

end BlockConstruction

/-! ### Cantor-Type Set $\mathcal{K}_{\lambda,f,M,B}$, Map $\zeta$, and Eventual Dominance Sets -/

section CantorSetAndDomination

/-- Cantor-type set $\mathcal{K}_{\lambda,f,M,B}$ of numbers $[U_1^+ U_2^+ \cdots]$ with
$U_k \in \{1, \dots, B\}^{g_k}$ for all $k \ge 1$. -/
noncomputable def cantorSet (lam : ℕ) (f : ℕ → ℕ) (M B : ℕ) : Set ℝ :=
  {x : ℝ | ∃ U : ℕ → List ℕ,
    (∀ k, 1 ≤ k → (U k).length = stageG lam f M k ∧ ∀ d ∈ U k, 1 ≤ d ∧ d ≤ B) ∧
    x = infEvalInt 0 (expandSeq lam f M U)}

/-- Definitional equation for `cantorSet`. -/
theorem cantorSet_def (lam : ℕ) (f : ℕ → ℕ) (M B : ℕ) :
    cantorSet lam f M B =
      {x : ℝ | ∃ U : ℕ → List ℕ,
        (∀ k, 1 ≤ k → (U k).length = stageG lam f M k ∧ ∀ d ∈ U k, 1 ≤ d ∧ d ≤ B) ∧
        x = infEvalInt 0 (expandSeq lam f M U)} := by rfl

/-- Membership characterization for `cantorSet`. -/
@[simp, grind =]
theorem mem_cantorSet_iff {lam : ℕ} {f : ℕ → ℕ} {M B : ℕ} {x : ℝ} :
    x ∈ cantorSet lam f M B ↔
      ∃ U : ℕ → List ℕ,
        (∀ k, 1 ≤ k → (U k).length = stageG lam f M k ∧ ∀ d ∈ U k, 1 ≤ d ∧ d ≤ B) ∧
        x = infEvalInt 0 (expandSeq lam f M U) := by exact Iff.rfl

/-- Inclusion $\mathcal{K}_{\lambda,f,M,B} \subset \mathcal{F}_B$ when `1 ≤ lam` and
`lam + 2 ≤ B`. -/
theorem cantorSet_subset_boundedSet {lam : ℕ} (hlam : 1 ≤ lam) (f : ℕ → ℕ) (M : ℕ) {B : ℕ}
    (hB : lam + 2 ≤ B) :
    cantorSet lam f M B ⊆ boundedSet B := by
  rintro x ⟨U, hU, rfl⟩
  have hpos : ∀ n, 1 ≤ n → 1 ≤ expandSeq lam f M U n :=
    fun n hn ↦ (expandSeq_bounds hlam hB hU hn).1
  rw [mem_boundedSet_iff]
  refine ⟨⟨(infEvalInt_zero_pos hpos).le, infEvalInt_zero_lt_one hpos⟩,
    irrational_infEvalInt 0 hpos, fun n hn ↦ ?_⟩
  rw [cfDigit_infEvalInt_zero hpos hn]
  exact expandSeq_bounds hlam hB hU hn

/-- Map $\zeta_{\lambda,f,M}$ sending $y \in \mathcal{F}_B$ to $[U_{y,1}^+ U_{y,2}^+ \cdots]$. -/
noncomputable def zetaMap (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (y : ℝ) : ℝ :=
  infEvalInt 0 (expandSeq lam f M (freeBlock lam f M (cfDigit y)))

/-- Definitional equation for `zetaMap`. -/
theorem zetaMap_def (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (y : ℝ) :
    zetaMap lam f M y =
      infEvalInt 0 (expandSeq lam f M (freeBlock lam f M (cfDigit y))) := by rfl

/-- `zetaMap` sends `boundedSet B` into `cantorSet lam f M B`. -/
theorem zetaMap_mem_cantorSet (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) {B : ℕ} {y : ℝ}
    (hy : y ∈ boundedSet B) :
    zetaMap lam f M y ∈ cantorSet lam f M B := by
  rw [mem_boundedSet_iff] at hy
  refine ⟨freeBlock lam f M (cfDigit y), fun k hk ↦ ⟨freeBlock_length lam f M _ hk,
    mem_freeBlock_bounds hy.2.2 k⟩, rfl⟩

private lemma exists_freeStart_ge {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) {M : ℕ}
    (hM : 1 ≤ M) (n : ℕ) : ∃ k, n ≤ freeStart lam f M k :=
  ⟨n + 1, (by omega : n ≤ (n + 1) - 1).trans (sub_one_le_freeStart hf hM (by omega))⟩

/-- `zetaMap lam f M '' boundedSet B = cantorSet lam f M B` when `f` is admissible and
`1 ≤ M, 1 ≤ B`. -/
theorem zetaMap_image_boundedSet {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) {M B : ℕ}
    (hM : 1 ≤ M) (_hB : 1 ≤ B) :
    zetaMap lam f M '' boundedSet B = cantorSet lam f M B := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact zetaMap_mem_cantorSet lam f M hy
  · rintro x ⟨U, hU, rfl⟩
    classical
    let findFree : ℕ → ℕ := fun n ↦ Nat.find (exists_freeStart_ge (lam := lam) hf hM n)
    let a : ℕ → ℕ := fun
      | 0 => 0
      | m + 1 =>
        let k := findFree (m + 1)
        (U (k - 1))[m - freeStart lam f M (k - 1)]?.getD 1
    have hfind_prop : ∀ {n : ℕ}, 1 ≤ n →
        2 ≤ findFree n ∧ freeStart lam f M (findFree n - 1) < n ∧
          n ≤ freeStart lam f M (findFree n) := by
      intro n hn
      have hge : n ≤ freeStart lam f M (findFree n) :=
        Nat.find_spec (exists_freeStart_ge hf hM n)
      have hk2 : 2 ≤ findFree n := by
        by_contra hlt
        rcases show findFree n = 0 ∨ findFree n = 1 by omega with hk0 | hk1
        · have hz : freeStart lam f M 0 = 0 := by simp [freeStart_def]
          rw [hk0, hz] at hge; omega
        · rw [hk1, freeStart_one] at hge; omega
      have hmin : ¬ (n ≤ freeStart lam f M (findFree n - 1)) :=
        Nat.find_min (exists_freeStart_ge hf hM n)
          (Nat.sub_lt (by omega : 0 < findFree n) zero_lt_one)
      exact ⟨hk2, by omega, hge⟩
    have ha_bounds : ∀ n, 1 ≤ n → 1 ≤ a n ∧ a n ≤ B := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨hk2, hlt, hle⟩ := hfind_prop (by omega : 1 ≤ m + 1)
      set k := findFree (m + 1)
      have hk1 : 1 ≤ k - 1 := by omega
      have hsucc : freeStart lam f M k = freeStart lam f M (k - 1) + stageG lam f M (k - 1) := by
        have := freeStart_succ lam f M hk1
        rwa [show k - 1 + 1 = k by omega] at this
      have hidx_lt : m - freeStart lam f M (k - 1) < (U (k - 1)).length := by
        rw [(hU (k - 1) hk1).1]; omega
      simp only [a]
      rw [List.getElem?_eq_getElem hidx_lt]
      exact (hU (k - 1) hk1).2 _ (List.getElem_mem hidx_lt)
    have ha_pos : ∀ n, 1 ≤ n → 1 ≤ a n := fun n hn ↦ (ha_bounds n hn).1
    let y : ℝ := infEvalInt 0 a
    have hy_mem : y ∈ boundedSet B := by
      rw [mem_boundedSet_iff]
      refine ⟨⟨(infEvalInt_zero_pos ha_pos).le, infEvalInt_zero_lt_one ha_pos⟩,
        irrational_infEvalInt 0 ha_pos, fun n hn ↦ ?_⟩
      rw [cfDigit_infEvalInt_zero ha_pos hn]
      exact ha_bounds n hn
    refine ⟨y, hy_mem, ?_⟩
    rw [zetaMap_def]
    congr 1
    refine expandSeq_congr fun k hk ↦ ?_
    apply List.ext_getElem
    · rw [freeBlock_length lam f M _ hk, (hU k hk).1]
    · intro i hi1 hi2
      have hi : i < stageG lam f M k := by rw [(hU k hk).1] at hi2; exact hi2
      rw [freeBlock_getElem lam f M _ hk hi, cfDigit_infEvalInt_zero ha_pos (by omega)]
      set pos : ℕ := freeStart lam f M k + i + 1
      have hfind_eq : findFree pos = k + 1 := by
        obtain ⟨hk2, hlo, hhi⟩ := hfind_prop (n := pos) (by omega)
        have hpos_lo : freeStart lam f M k < pos := by omega
        have hpos_hi : pos ≤ freeStart lam f M (k + 1) := by
          rw [freeStart_succ lam f M hk]; omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : freeStart lam f M (findFree pos) ≤ freeStart lam f M k := by
            rcases eq_or_lt_of_le (show findFree pos ≤ k by omega) with hj_eq | hjlt
            · rw [hj_eq]
            · exact (freeStart_strictMonoOn hf hM (by omega) hjlt).le
          omega
        · have hle : freeStart lam f M (k + 1) ≤ freeStart lam f M (findFree pos - 1) := by
            rcases eq_or_lt_of_le (show k + 1 ≤ findFree pos - 1 by omega) with heq | hklt
            · rw [heq]
            · exact (freeStart_strictMonoOn hf hM (by omega) hklt).le
          omega
      have hsub2 : freeStart lam f M k + i - freeStart lam f M k = i := by omega
      simp only [a, pos]
      rw [hfind_eq, Nat.add_sub_cancel, hsub2, List.getElem?_eq_getElem hi2]
      rfl

/-- Eventual dominance set $\mathfrak{F}_{\lambda,f}$ (`main.tex:398–404`). -/
def eventualDomSet (lam : ℕ) (f : ℕ → ℕ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 |
    Irrational x ∧
      Tendsto (fun n ↦ (longestRun x n lam : ℝ) / (f n : ℝ)) atTop (𝓝 1) ∧
      ∃ N : ℕ, 1 ≤ N ∧ ∀ m, N ≤ m → ∀ mu, 1 ≤ mu → mu ≠ lam →
        (1 : ℝ≥0∞) < (longestRun x m lam : ℝ≥0∞) / (longestRun x m mu : ℝ≥0∞)}

/-- Definitional equation for `eventualDomSet`. -/
theorem eventualDomSet_def (lam : ℕ) (f : ℕ → ℕ) :
    eventualDomSet lam f =
      {x ∈ Set.Ico (0 : ℝ) 1 |
        Irrational x ∧
          Tendsto (fun n ↦ (longestRun x n lam : ℝ) / (f n : ℝ)) atTop (𝓝 1) ∧
          ∃ N : ℕ, 1 ≤ N ∧ ∀ m, N ≤ m → ∀ mu, 1 ≤ mu → mu ≠ lam →
            (1 : ℝ≥0∞) < (longestRun x m lam : ℝ≥0∞) / (longestRun x m mu : ℝ≥0∞)} := by rfl

/-- Membership characterization for `eventualDomSet`. -/
@[simp, grind =]
theorem mem_eventualDomSet_iff {lam : ℕ} {f : ℕ → ℕ} {x : ℝ} :
    x ∈ eventualDomSet lam f ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational x ∧
        Tendsto (fun n ↦ (longestRun x n lam : ℝ) / (f n : ℝ)) atTop (𝓝 1) ∧
        ∃ N : ℕ, 1 ≤ N ∧ ∀ m, N ≤ m → ∀ mu, 1 ≤ mu → mu ≠ lam →
          (1 : ℝ≥0∞) < (longestRun x m lam : ℝ≥0∞) / (longestRun x m mu : ℝ≥0∞) := by
  exact Iff.rfl

/-- Thresholded eventual dominance set $\mathfrak{F}_{\lambda,f,N}$ (`main.tex:789–795`). -/
def eventualDomSetFrom (lam : ℕ) (f : ℕ → ℕ) (N : ℕ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 |
    Irrational x ∧
      Tendsto (fun n ↦ (longestRun x n lam : ℝ) / (f n : ℝ)) atTop (𝓝 1) ∧
      ∀ m, 1 ≤ m → N ≤ m → ∀ mu, 1 ≤ mu → mu ≠ lam →
        (1 : ℝ≥0∞) < (longestRun x m lam : ℝ≥0∞) / (longestRun x m mu : ℝ≥0∞)}

/-- Definitional equation for `eventualDomSetFrom`. -/
theorem eventualDomSetFrom_def (lam : ℕ) (f : ℕ → ℕ) (N : ℕ) :
    eventualDomSetFrom lam f N =
      {x ∈ Set.Ico (0 : ℝ) 1 |
        Irrational x ∧
          Tendsto (fun n ↦ (longestRun x n lam : ℝ) / (f n : ℝ)) atTop (𝓝 1) ∧
          ∀ m, 1 ≤ m → N ≤ m → ∀ mu, 1 ≤ mu → mu ≠ lam →
            (1 : ℝ≥0∞) < (longestRun x m lam : ℝ≥0∞) / (longestRun x m mu : ℝ≥0∞)} := by rfl

/-- Membership characterization for `eventualDomSetFrom`. -/
@[simp, grind =]
theorem mem_eventualDomSetFrom_iff {lam : ℕ} {f : ℕ → ℕ} {N : ℕ} {x : ℝ} :
    x ∈ eventualDomSetFrom lam f N ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational x ∧
        Tendsto (fun n ↦ (longestRun x n lam : ℝ) / (f n : ℝ)) atTop (𝓝 1) ∧
        ∀ m, 1 ≤ m → N ≤ m → ∀ mu, 1 ≤ mu → mu ≠ lam →
          (1 : ℝ≥0∞) < (longestRun x m lam : ℝ≥0∞) / (longestRun x m mu : ℝ≥0∞) := by
  exact Iff.rfl

/-- Decomposition
$\mathfrak{F}_{\lambda,f} = \bigcup_{N \in \mathbb{N}} \mathfrak{F}_{\lambda,f,N+1}$. -/
theorem eventualDomSet_eq_iUnion_eventualDomSetFrom (lam : ℕ) (f : ℕ → ℕ) :
    eventualDomSet lam f = ⋃ N : ℕ, eventualDomSetFrom lam f (N + 1) := by
  ext x
  simp only [mem_eventualDomSet_iff, Set.mem_iUnion, mem_eventualDomSetFrom_iff]
  constructor
  · rintro ⟨hx01, hirr, hlim, N, hN, hdom⟩
    exact ⟨N - 1, hx01, hirr, hlim, fun m _ hm mu hmu hne ↦
      hdom m (by omega) mu hmu hne⟩
  · rintro ⟨N, hx01, hirr, hlim, hdom⟩
    exact ⟨hx01, hirr, hlim, N + 1, by omega, fun m hm mu hmu hne ↦
      hdom m (by omega) hm mu hmu hne⟩

end CantorSetAndDomination

/-! ### Proposition 2 -/

section PropRunControl

private def NoRunOver (w : List ℕ) (M : ℕ) : Prop :=
  ∀ μ j L (hjl : j + L ≤ w.length),
    (∀ i (hi : i < L), w[j + i]'(by omega) = μ) → L ≤ M

private def NoRunOverOfNe (w : List ℕ) (lam M : ℕ) : Prop :=
  ∀ μ, μ ≠ lam → ∀ j L (hjl : j + L ≤ w.length),
    (∀ i (hi : i < L), w[j + i]'(by omega) = μ) → L ≤ M

private lemma noRunOver_of_length_le {w : List ℕ} {M : ℕ} (hlen : w.length ≤ M) :
    NoRunOver w M := fun _ j L hjl _ ↦ by omega

private lemma noRunOver_single_bound {a b M : ℕ} (hab : a ≠ b) {u : List ℕ} (hu : u.length ≤ M) :
    NoRunOver ([a] ++ u ++ [b]) (M + 1) := by
  intro μ j L hjl hconst
  have hlen : ([a] ++ u ++ [b]).length = u.length + 2 := by simp
  by_contra hgt
  have hL : L = u.length + 2 := by omega
  have hj0 : j = 0 := by omega
  subst hj0 hL
  have h0 := hconst 0 (by omega)
  have hlast := hconst (u.length + 1) (by omega)
  have hget0 : ([a] ++ u ++ [b])[0] = a := by simp
  have hgetlast : ([a] ++ u ++ [b])[0 + (u.length + 1)]'(by simp) = b := by
    simp only [Nat.zero_add, List.cons_append, List.nil_append,
      List.getElem_cons_succ, List.getElem_append_right le_rfl, Nat.sub_self,
      List.getElem_cons_zero]
  rw [hget0] at h0
  rw [hgetlast] at hlast
  exact hab (h0.trans hlast.symm)

private lemma noRunOver_append_of_last_ne_head {w₁ w₂ : List ℕ} {M : ℕ}
    (h1 : w₁ ≠ []) (h2 : w₂ ≠ [])
    (hne : w₁.getLast h1 ≠ w₂.head h2)
    (hr1 : NoRunOver w₁ M) (hr2 : NoRunOver w₂ M) :
    NoRunOver (w₁ ++ w₂) M := by
  intro μ j L hjl hconst
  by_cases hleft : j + L ≤ w₁.length
  · refine hr1 μ j L hleft fun i hi ↦ ?_
    have h := hconst i hi
    rwa [List.getElem_append_left (by omega)] at h
  · by_cases hright : w₁.length ≤ j
    · refine hr2 μ (j - w₁.length) L (by simp at hjl; omega) fun i hi ↦ ?_
      have h := hconst i hi
      rw [List.getElem_append_right (by omega)] at h
      rw [← h]; congr 1; omega
    · exfalso
      have hj_lt : j < w₁.length := Nat.lt_of_not_le hright
      have hjl_gt : w₁.length < j + L := Nat.lt_of_not_le hleft
      have h1_pos : 0 < w₁.length := List.length_pos_of_ne_nil h1
      have h2_pos : 0 < w₂.length := List.length_pos_of_ne_nil h2
      have hi1 : w₁.length - 1 - j < L := by omega
      have hi2 : w₁.length - j < L := by omega
      have hc1 := hconst (w₁.length - 1 - j) hi1
      have hc2 := hconst (w₁.length - j) hi2
      have hc1' : (w₁ ++ w₂)[w₁.length - 1]'(by simp; omega) = μ := by
        rw [← hc1]; congr 1; omega
      have hc2' : (w₁ ++ w₂)[w₁.length]'(by simp; omega) = μ := by
        rw [← hc2]; congr 1; omega
      rw [List.getElem_append_left (by omega), ← List.getLast_eq_getElem h1] at hc1'
      rw [List.getElem_append_right le_rfl] at hc2'
      have hc2'' : w₂[0]'(by omega) = μ := by rw [← hc2']; congr 1; omega
      rw [← List.head_eq_getElem h2] at hc2''
      exact hne (hc1'.trans hc2''.symm)

private lemma noRunOverOfNe_append_of_last_ne_head {w₁ w₂ : List ℕ} {lam M : ℕ}
    (h1 : w₁ ≠ []) (h2 : w₂ ≠ [])
    (hne : w₁.getLast h1 ≠ w₂.head h2)
    (hr1 : NoRunOverOfNe w₁ lam M) (hr2 : NoRunOverOfNe w₂ lam M) :
    NoRunOverOfNe (w₁ ++ w₂) lam M := by
  intro μ hμ j L hjl hconst
  by_cases hleft : j + L ≤ w₁.length
  · refine hr1 μ hμ j L hleft fun i hi ↦ ?_
    have h := hconst i hi
    rwa [List.getElem_append_left (by omega)] at h
  · by_cases hright : w₁.length ≤ j
    · refine hr2 μ hμ (j - w₁.length) L (by simp at hjl; omega) fun i hi ↦ ?_
      have h := hconst i hi
      rw [List.getElem_append_right (by omega)] at h
      rw [← h]; congr 1; omega
    · exfalso
      have hj_lt : j < w₁.length := Nat.lt_of_not_le hright
      have hjl_gt : w₁.length < j + L := Nat.lt_of_not_le hleft
      have h1_pos : 0 < w₁.length := List.length_pos_of_ne_nil h1
      have h2_pos : 0 < w₂.length := List.length_pos_of_ne_nil h2
      have hi1 : w₁.length - 1 - j < L := by omega
      have hi2 : w₁.length - j < L := by omega
      have hc1 := hconst (w₁.length - 1 - j) hi1
      have hc2 := hconst (w₁.length - j) hi2
      have hc1' : (w₁ ++ w₂)[w₁.length - 1]'(by simp; omega) = μ := by
        rw [← hc1]; congr 1; omega
      have hc2' : (w₁ ++ w₂)[w₁.length]'(by simp; omega) = μ := by
        rw [← hc2]; congr 1; omega
      rw [List.getElem_append_left (by omega), ← List.getLast_eq_getElem h1] at hc1'
      rw [List.getElem_append_right le_rfl] at hc2'
      have hc2'' : w₂[0]'(by omega) = μ := by rw [← hc2']; congr 1; omega
      rw [← List.head_eq_getElem h2] at hc2''
      exact hne (hc1'.trans hc2''.symm)

private lemma noRunOver_mono {w : List ℕ} {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (hr : NoRunOver w M₁) :
    NoRunOver w M₂ := fun μ j L hjl hconst ↦ (hr μ j L hjl hconst).trans hM

private lemma noRunOverOfNe_of_noRunOver {w : List ℕ} {lam M : ℕ} (hr : NoRunOver w M) :
    NoRunOverOfNe w lam M := fun μ _ j L hjl hconst ↦ hr μ j L hjl hconst

private lemma noRunOverOfNe_replicate {s lam M : ℕ} :
    NoRunOverOfNe (List.replicate s lam) lam M := by
  intro μ hμ j L hjl hconst
  by_contra hgt
  have h0 : 0 < L := by omega
  have hc := hconst 0 h0
  rw [List.getElem_replicate] at hc
  exact hμ hc.symm

private noncomputable def nonPrescBlock (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) (U : List ℕ) : List ℕ :=
  let m := stageM lam f M k
  let p := stageP lam f M k
  let q := stageQ lam f M k
  let pieces := (List.range p).flatMap fun i ↦
    ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]
  let rem := (U.drop (p * m)).take q
  (if k = 1 then [] else [lam + 2]) ++ pieces ++ rem ++ [lam + 1]

private lemma nonPrescBlock_ne_nil (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) (U : List ℕ) :
    nonPrescBlock lam f M k U ≠ [] := by
  rw [nonPrescBlock]
  simp

private lemma nonPrescBlock_getLast (lam : ℕ) (f : ℕ → ℕ) (M k : ℕ) (U : List ℕ) :
    (nonPrescBlock lam f M k U).getLast (nonPrescBlock_ne_nil lam f M k U) = lam + 1 := by
  simp [nonPrescBlock]

private lemma nonPrescBlock_head_of_two_le (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) {k : ℕ} (hk : 2 ≤ k)
    (U : List ℕ) :
    (nonPrescBlock lam f M k U).head (nonPrescBlock_ne_nil lam f M k U) = lam + 2 := by
  have hk1 : k ≠ 1 := by omega
  simp [nonPrescBlock, hk1]

private lemma pieces_split_aux (lam m r : ℕ) (U : List ℕ) (hr : 1 ≤ r) (start : List ℕ)
    (hstart : start = [] ∨ start = [lam + 2]) :
    ∃ pref : List ℕ, ∃ hne : pref ≠ [],
      start ++ ((List.range r).flatMap fun i ↦ ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) =
        pref ++ [lam + 2] ∧
      pref.getLast hne = lam + 1 ∧
      NoRunOver pref (m + 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction t with
  | zero =>
    let u₀ : List ℕ := U.take m
    let pref : List ℕ := start ++ u₀ ++ [lam + 1]
    have hne : pref ≠ [] := by simp [pref]
    refine ⟨pref, hne, ?_, ?_, ?_⟩
    · simp only [zero_add, List.range_one, List.flatMap_singleton, Nat.zero_mul, List.drop_zero,
        pref, u₀, List.append_assoc, List.cons_append, List.nil_append]
    · simp [pref]
    · rcases hstart with rfl | rfl
      · apply noRunOver_of_length_le
        have h1 : u₀.length ≤ m := List.length_take_le m U
        simp [pref]; omega
      · simpa [pref, List.append_assoc] using
          noRunOver_single_bound (a := lam + 2) (b := lam + 1) (by omega)
            (List.length_take_le m U)
  | succ t ih =>
    rcases ih (by omega) with ⟨pref₀, hne₀, heq₀, hlast₀, hrun₀⟩
    let u₁ : List ℕ := (U.drop ((t + 1) * m)).take m
    let seg : List ℕ := [lam + 2] ++ u₁ ++ [lam + 1]
    have hseg_ne : seg ≠ [] := by simp [seg]
    have hseg_head : seg.head hseg_ne = lam + 2 := by simp [seg]
    have hseg_run : NoRunOver seg (m + 1) :=
      noRunOver_single_bound (a := lam + 2) (b := lam + 1) (by omega) (List.length_take_le m _)
    let pref : List ℕ := pref₀ ++ seg
    have hne : pref ≠ [] := by simp [pref, seg]
    refine ⟨pref, hne, ?_, ?_, ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
        heq₀]
      simp only [pref, seg, u₁, List.append_assoc, List.cons_append, List.nil_append]
    · simp [pref, seg]
    · exact noRunOver_append_of_last_ne_head hne₀ hseg_ne
        (by rw [hlast₀, hseg_head]; omega) hrun₀ hseg_run

private lemma noRunOver_nonPrescBlock {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) (M : ℕ)
    {k : ℕ} (_hk : 1 ≤ k) (U : List ℕ) :
    NoRunOver (nonPrescBlock lam f M k U) (stageM lam f M k + 1) := by
  set m := stageM lam f M k
  set p := stageP lam f M k
  set q := stageQ lam f M k
  have hm1 : 1 ≤ m := one_le_stageM hf M k
  have hqm : q < m := stageQ_lt_stageM hm1
  let start : List ℕ := if k = 1 then [] else [lam + 2]
  have hstart : start = [] ∨ start = [lam + 2] := by
    by_cases hk1 : k = 1 <;> [exact Or.inl (ite_eq_left hk1); exact Or.inr (ite_eq_right hk1)]
  rw [nonPrescBlock]
  change NoRunOver (start ++ ((List.range p).flatMap fun i ↦
    ((U.drop (i * m)).take m) ++ [lam + 1, lam + 2]) ++ (U.drop (p * m)).take q ++ [lam + 1])
    (m + 1)
  rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
  · rw [hp0, List.range_zero, List.flatMap_nil, List.append_nil]
    apply noRunOver_of_length_le
    have hlen_s : start.length ≤ 1 := by
      rcases hstart with hs | hs <;> simp [hs]
    have hlen_q : ((U.drop (0 * m)).take q).length ≤ q := List.length_take_le q _
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    omega
  · obtain ⟨pref, hne, heq, hlast, hrun⟩ := pieces_split_aux lam m p U hp_pos start hstart
    rw [heq]
    let tail : List ℕ := [lam + 2] ++ (U.drop (p * m)).take q ++ [lam + 1]
    have htail_ne : tail ≠ [] := by simp [tail]
    have htail_head : tail.head htail_ne = lam + 2 := by simp [tail]
    have htail_len : tail.length ≤ m + 1 := by
      have hlen_q : ((U.drop (p * m)).take q).length ≤ q := List.length_take_le q _
      simp only [tail, List.length_append, List.length_cons, List.length_nil]
      omega
    have htail_run : NoRunOver tail (m + 1) := noRunOver_of_length_le htail_len
    have hcomb : pref ++ [lam + 2] ++ (U.drop (p * m)).take q ++ [lam + 1] = pref ++ tail := by
      simp [tail, List.append_assoc]
    rw [hcomb]
    exact noRunOver_append_of_last_ne_head hne htail_ne
      (by rw [hlast, htail_head]; omega) hrun htail_run

private noncomputable def stageTailPrefix (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (U : ℕ → List ℕ) :
    ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    stageTailPrefix lam f M U k ++
      nonPrescBlock lam f M (k + 1) (U (k + 1)) ++
      List.replicate (stageS lam f M (k + 1)) lam

private lemma stageTailPrefix_zero (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (U : ℕ → List ℕ) :
    stageTailPrefix lam f M U 0 = [] := by rfl

private lemma stageTailPrefix_succ (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (U : ℕ → List ℕ) (k : ℕ) :
    stageTailPrefix lam f M U (k + 1) =
      stageTailPrefix lam f M U k ++
        nonPrescBlock lam f M (k + 1) (U (k + 1)) ++
        List.replicate (stageS lam f M (k + 1)) lam := by rfl

private lemma stagePrefix_eq_stageTailPrefix_snoc (lam : ℕ) (f : ℕ → ℕ) (M : ℕ)
    (U : ℕ → List ℕ) (k : ℕ) :
    stagePrefix lam f M U (k + 1) = stageTailPrefix lam f M U (k + 1) ++ [lam + 2] := by
  induction k with
  | zero =>
    simp [stagePrefix_succ, stagePrefix_zero, expandBlock_def, stageTailPrefix_succ,
      stageTailPrefix_zero, nonPrescBlock, List.append_assoc]
  | succ j ih =>
    rw [stagePrefix_succ, ih, stageTailPrefix_succ (k := j + 1)]
    have hexp : expandBlock lam f M (j + 2) (U (j + 2)) =
        ((List.range (stageP lam f M (j + 2))).flatMap fun i ↦
            (((U (j + 2)).drop (i * stageM lam f M (j + 2))).take
              (stageM lam f M (j + 2))) ++ [lam + 1, lam + 2]) ++
          ((U (j + 2)).drop (stageP lam f M (j + 2) * stageM lam f M (j + 2))).take
            (stageQ lam f M (j + 2)) ++
          [lam + 1] ++ List.replicate (stageS lam f M (j + 2)) lam ++ [lam + 2] :=
      expandBlock_def _ _ _ _ _
    have hnp : nonPrescBlock lam f M (j + 2) (U (j + 2)) =
        [lam + 2] ++
          ((List.range (stageP lam f M (j + 2))).flatMap fun i ↦
            (((U (j + 2)).drop (i * stageM lam f M (j + 2))).take
              (stageM lam f M (j + 2))) ++ [lam + 1, lam + 2]) ++
          ((U (j + 2)).drop (stageP lam f M (j + 2) * stageM lam f M (j + 2))).take
            (stageQ lam f M (j + 2)) ++
          [lam + 1] := by
      rw [nonPrescBlock, ite_eq_right (by omega)]
    rw [hexp, hnp]
    simp only [List.append_assoc]

private lemma stageTailPrefix_ne_nil {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) (M : ℕ)
    (U : ℕ → List ℕ) (k : ℕ) :
    stageTailPrefix lam f M U (k + 1) ≠ [] := by
  have hs := one_le_stageS (lam := lam) hf M (k + 1)
  rw [stageTailPrefix_succ]
  simp; omega

private lemma stageTailPrefix_getLast {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) (M : ℕ)
    (U : ℕ → List ℕ) (k : ℕ) :
    (stageTailPrefix lam f M U (k + 1)).getLast (stageTailPrefix_ne_nil hf M U k) = lam := by
  have hs := one_le_stageS (lam := lam) hf M (k + 1)
  have hrep : List.replicate (stageS lam f M (k + 1)) lam ≠ [] := by simp; omega
  simp only [stageTailPrefix_succ, List.getLast_append_of_ne_nil _ hrep, List.getLast_replicate]

private lemma stageTailPrefix_run_bounds {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) (M : ℕ)
    (U : ℕ → List ℕ) (k : ℕ) :
    NoRunOverOfNe (stageTailPrefix lam f M U (k + 1)) lam (stageM lam f M (k + 1) + 1) ∧
      NoRunOver (stageTailPrefix lam f M U (k + 1))
        (max (stageS lam f M (k + 1)) (stageM lam f M (k + 1) + 1)) := by
  induction k with
  | zero =>
    have hs := one_le_stageS (lam := lam) hf M 1
    have hnp := noRunOver_nonPrescBlock (lam := lam) hf M (k := 1) le_rfl (U 1)
    have hne1 := nonPrescBlock_ne_nil lam f M 1 (U 1)
    have hlast1 := nonPrescBlock_getLast lam f M 1 (U 1)
    have hrep_ne : List.replicate (stageS lam f M 1) lam ≠ [] := by simp; omega
    have hrep_head : (List.replicate (stageS lam f M 1) lam).head hrep_ne = lam :=
      List.head_replicate hrep_ne
    have hne : (nonPrescBlock lam f M 1 (U 1)).getLast hne1 ≠
        (List.replicate (stageS lam f M 1) lam).head hrep_ne := by
      rw [hlast1, hrep_head]; omega
    refine ⟨?_, ?_⟩
    · rw [stageTailPrefix_succ, stageTailPrefix_zero, List.nil_append]
      exact noRunOverOfNe_append_of_last_ne_head hne1 hrep_ne hne
        (noRunOverOfNe_of_noRunOver hnp) noRunOverOfNe_replicate
    · rw [stageTailPrefix_succ, stageTailPrefix_zero, List.nil_append]
      have hnp' : NoRunOver (nonPrescBlock lam f M 1 (U 1))
          (max (stageS lam f M 1) (stageM lam f M 1 + 1)) :=
        noRunOver_mono (le_max_right _ _) hnp
      have hrep' : NoRunOver (List.replicate (stageS lam f M 1) lam)
          (max (stageS lam f M 1) (stageM lam f M 1 + 1)) :=
        noRunOver_of_length_le (by simp)
      exact noRunOver_append_of_last_ne_head hne1 hrep_ne hne hnp' hrep'
  | succ j ih =>
    have hm_mono : stageM lam f M (j + 1) + 1 ≤ stageM lam f M (j + 2) + 1 :=
      Nat.add_le_add_right (stageM_mono hf M (by omega) (by omega)) 1
    have hs_mono : stageS lam f M (j + 1) ≤ stageS lam f M (j + 2) :=
      stageS_mono hf M (by omega) (by omega)
    have hmax_mono : max (stageS lam f M (j + 1)) (stageM lam f M (j + 1) + 1) ≤
        max (stageS lam f M (j + 2)) (stageM lam f M (j + 2) + 1) :=
      max_le_max hs_mono hm_mono
    have htail_ne := stageTailPrefix_ne_nil (lam := lam) hf M U j
    have htail_last := stageTailPrefix_getLast (lam := lam) hf M U j
    have hnp := noRunOver_nonPrescBlock (lam := lam) hf M (k := j + 2) (by omega) (U (j + 2))
    have hnp_ne := nonPrescBlock_ne_nil lam f M (j + 2) (U (j + 2))
    have hnp_head := nonPrescBlock_head_of_two_le lam f M (k := j + 2) (by omega) (U (j + 2))
    have hnp_last := nonPrescBlock_getLast lam f M (j + 2) (U (j + 2))
    have hs := one_le_stageS (lam := lam) hf M (j + 2)
    have hrep_ne : List.replicate (stageS lam f M (j + 2)) lam ≠ [] := by simp; omega
    have hrep_head : (List.replicate (stageS lam f M (j + 2)) lam).head hrep_ne = lam :=
      List.head_replicate hrep_ne
    have hne1 : (stageTailPrefix lam f M U (j + 1)).getLast htail_ne ≠
        (nonPrescBlock lam f M (j + 2) (U (j + 2))).head hnp_ne := by
      rw [htail_last, hnp_head]; omega
    have hne2 : (stageTailPrefix lam f M U (j + 1) ++
          nonPrescBlock lam f M (j + 2) (U (j + 2))).getLast
          (by simp [htail_ne, hnp_ne]) ≠
        (List.replicate (stageS lam f M (j + 2)) lam).head hrep_ne := by
      rw [List.getLast_append_of_ne_nil _ hnp_ne, hnp_last, hrep_head]; omega
    refine ⟨?_, ?_⟩
    · rw [stageTailPrefix_succ]
      have h1 : NoRunOverOfNe (stageTailPrefix lam f M U (j + 1)) lam
          (stageM lam f M (j + 2) + 1) := fun μ hμ t L htl hc ↦
        (ih.1 μ hμ t L htl hc).trans hm_mono
      have hmid := noRunOverOfNe_append_of_last_ne_head htail_ne hnp_ne hne1 h1
        (noRunOverOfNe_of_noRunOver hnp)
      exact noRunOverOfNe_append_of_last_ne_head _ hrep_ne hne2 hmid noRunOverOfNe_replicate
    · rw [stageTailPrefix_succ]
      have h1 : NoRunOver (stageTailPrefix lam f M U (j + 1))
          (max (stageS lam f M (j + 2)) (stageM lam f M (j + 2) + 1)) :=
        noRunOver_mono hmax_mono ih.2
      have hnp' : NoRunOver (nonPrescBlock lam f M (j + 2) (U (j + 2)))
          (max (stageS lam f M (j + 2)) (stageM lam f M (j + 2) + 1)) :=
        noRunOver_mono (le_max_right _ _) hnp
      have hmid := noRunOver_append_of_last_ne_head htail_ne hnp_ne hne1 h1 hnp'
      have hrep' : NoRunOver (List.replicate (stageS lam f M (j + 2)) lam)
          (max (stageS lam f M (j + 2)) (stageM lam f M (j + 2) + 1)) :=
        noRunOver_of_length_le (by simp)
      exact noRunOver_append_of_last_ne_head _ hrep_ne hne2 hmid hrep'

private lemma stagePrefix_run_bounds {lam : ℕ} {f : ℕ → ℕ} (hf : IsAdmissible f) (M : ℕ)
    (U : ℕ → List ℕ) (k : ℕ) :
    NoRunOverOfNe (stagePrefix lam f M U (k + 1)) lam (stageM lam f M (k + 1) + 1) ∧
      NoRunOver (stagePrefix lam f M U (k + 1))
        (max (stageS lam f M (k + 1)) (stageM lam f M (k + 1) + 1)) := by
  rw [stagePrefix_eq_stageTailPrefix_snoc]
  obtain ⟨hne_tail, hfull_tail⟩ := stageTailPrefix_run_bounds (lam := lam) hf M U k
  have htail_ne := stageTailPrefix_ne_nil (lam := lam) hf M U k
  have htail_last := stageTailPrefix_getLast (lam := lam) hf M U k
  have hsep_ne : ([lam + 2] : List ℕ) ≠ [] := by simp
  have hsep_head : ([lam + 2] : List ℕ).head hsep_ne = lam + 2 := rfl
  have hne : (stageTailPrefix lam f M U (k + 1)).getLast htail_ne ≠
      ([lam + 2] : List ℕ).head hsep_ne := by rw [htail_last, hsep_head]; omega
  have hm1 := one_le_stageM (lam := lam) hf M (k + 1)
  refine ⟨?_, ?_⟩
  · exact noRunOverOfNe_append_of_last_ne_head htail_ne hsep_ne hne hne_tail
      (noRunOverOfNe_of_noRunOver (noRunOver_of_length_le (by simp)))
  · exact noRunOver_append_of_last_ne_head htail_ne hsep_ne hne hfull_tail
      (noRunOver_of_length_le (by simp))

private lemma longestRun_le_of_stagePrefix {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ}
    (hf : IsAdmissible f) {M B : ℕ} (hB : lam + 2 ≤ B) {U : ℕ → List ℕ}
    (hU : ∀ k, 1 ≤ k → (U k).length = stageG lam f M k ∧ ∀ d ∈ U k, 1 ≤ d ∧ d ≤ B)
    {k n : ℕ} (hk : 1 ≤ k) (hn : n < stageT lam f M k) :
    let x := infEvalInt 0 (expandSeq lam f M U)
    (∀ mu, mu ≠ lam → longestRun x n mu ≤ stageM lam f M k + 1) ∧
      longestRun x n lam ≤ max (stageS lam f M k) (stageM lam f M k + 1) := by
  have hpos : ∀ j, 1 ≤ j → 1 ≤ expandSeq lam f M U j :=
    fun j hj ↦ (expandSeq_bounds hlam hB hU hj).1
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨hne_bnd, hfull_bnd⟩ := stagePrefix_run_bounds (lam := lam) hf M U r
  have hlen_p : (stagePrefix lam f M U (r + 1)).length = stageT lam f M (r + 1) - 1 :=
    stagePrefix_length (fun j hj ↦ (hU j hj).1) (r + 1)
  have htransfer : ∀ mu L, L ≤ longestRun (infEvalInt 0 (expandSeq lam f M U)) n mu →
      L = 0 ∨ ∃ j, ∃ (hjl : j + L ≤ (stagePrefix lam f M U (r + 1)).length),
        ∀ i (hi : i < L),
          (stagePrefix lam f M U (r + 1))[j + i]'(by omega) = mu := by
    intro mu L hL
    rcases le_longestRun_iff.mp hL with rfl | ⟨j, hjn, hrun⟩
    · exact Or.inl rfl
    · right
      refine ⟨j, by omega, fun i hi ↦ ?_⟩
      rw [stagePrefix_getElem (fun j' hj' ↦ (hU j' hj').1) (r + 1) (by omega),
        ← cfDigit_infEvalInt_zero hpos (by omega), show j + i + 1 = j + (i + 1) by omega]
      exact hrun (i + 1) (by omega) (by omega)
  refine ⟨fun mu hmu ↦ ?_, ?_⟩
  · rcases htransfer mu (longestRun (infEvalInt 0 (expandSeq lam f M U)) n mu) le_rfl with
      h0 | ⟨j, hjl, hrun⟩
    · omega
    · exact hne_bnd mu hmu j _ hjl hrun
  · rcases htransfer lam (longestRun (infEvalInt 0 (expandSeq lam f M U)) n lam) le_rfl with
      h0 | ⟨j, hjl, hrun⟩
    · omega
    · exact hfull_bnd lam j _ hjl hrun

private lemma stageS_prev_le_longestRun {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ}
    {M B : ℕ} (hB : lam + 2 ≤ B) {U : ℕ → List ℕ}
    (hU : ∀ k, 1 ≤ k → (U k).length = stageG lam f M k ∧ ∀ d ∈ U k, 1 ≤ d ∧ d ≤ B)
    {k n : ℕ} (hk : 2 ≤ k) (hn : stageT lam f M (k - 1) ≤ n) :
    stageS lam f M (k - 1) ≤ longestRun (infEvalInt 0 (expandSeq lam f M U)) n lam := by
  have hpos : ∀ j, 1 ≤ j → 1 ≤ expandSeq lam f M U j :=
    fun j hj ↦ (expandSeq_bounds hlam hB hU hj).1
  rw [le_longestRun_iff]
  right
  set j₀ : ℕ := stageT lam f M (k - 2) +
    stageP lam f M (k - 1) * (stageM lam f M (k - 1) + 2) + stageQ lam f M (k - 1)
  have hmul_eq : stageP lam f M (k - 1) * (stageM lam f M (k - 1) + 2) =
      stageP lam f M (k - 1) * stageM lam f M (k - 1) + 2 * stageP lam f M (k - 1) := by ring
  have hL_eq : stageL lam f M (k - 1) =
      stageP lam f M (k - 1) * (stageM lam f M (k - 1) + 2) +
        stageQ lam f M (k - 1) + 1 + stageS lam f M (k - 1) + 1 := by
    have hsum := stageP_mul_stageM_add_stageQ lam f M (k - 1)
    rw [stageL_def, stageD_def]
    omega
  have hT_eq : stageT lam f M (k - 1) = stageT lam f M (k - 2) + stageL lam f M (k - 1) := by
    have := stageT_eq_prev_add_stageL lam f M (by omega : 1 ≤ k - 1)
    rwa [show k - 1 - 1 = k - 2 by omega] at this
  refine ⟨j₀, by omega, fun i hi1 his ↦ ?_⟩
  rw [cfDigit_infEvalInt_zero hpos (by omega)]
  set r : ℕ := stageP lam f M (k - 1) * (stageM lam f M (k - 1) + 2) +
    stageQ lam f M (k - 1) + i
  have hr_lt : r < stageL lam f M (k - 1) := by omega
  have hidx_eq : j₀ + i = stageT lam f M (k - 2) + r := by omega
  rw [hidx_eq]
  have heq := expandSeq_stage_apply (U := U) (k := k - 1) (r := r) (by omega)
    (hU (k - 1) (by omega)).1 hr_lt
  rw [show k - 1 - 1 = k - 2 by omega] at heq
  rw [heq, expandBlock_getElem (hU (k - 1) (by omega)).1 hr_lt]
  have h1 : ¬ r < stageP lam f M (k - 1) * (stageM lam f M (k - 1) + 2) := by omega
  have h2 : ¬ r < stageP lam f M (k - 1) * (stageM lam f M (k - 1) + 2) +
      stageQ lam f M (k - 1) := by omega
  have h3 : r ≠ stageP lam f M (k - 1) * (stageM lam f M (k - 1) + 2) +
      stageQ lam f M (k - 1) := by omega
  have h4 : r < stageP lam f M (k - 1) * (stageM lam f M (k - 1) + 2) +
      stageQ lam f M (k - 1) + 1 + stageS lam f M (k - 1) := by omega
  simp only [dite_eq_right h1, dite_eq_right h2, ite_eq_right h3, ite_eq_left h4]

/-- **Proposition 2**: for `1 ≤ lam`, admissible `f`, `1 ≤ M`,
and `lam + 2 ≤ B`, $\mathcal{K}_{\lambda,f,M,B} \subset \mathfrak{F}_{\lambda,f}$. -/
theorem cantorSet_subset_eventualDomSet {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ}
    (hf : IsAdmissible f) {M B : ℕ} (hM : 1 ≤ M) (hB : lam + 2 ≤ B) :
    cantorSet lam f M B ⊆ eventualDomSet lam f := by
  intro x hx
  have hx_bnd : x ∈ boundedSet B := cantorSet_subset_boundedSet hlam f M hB hx
  rw [mem_boundedSet_iff] at hx_bnd
  rcases hx with ⟨U, hU, rfl⟩
  set x := infEvalInt 0 (expandSeq lam f M U)
  have hm_top : Tendsto (fun k ↦ (stageM lam f M k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp (tendsto_stageM hf M))
  have hm_div_r : Tendsto (fun k ↦ ((stageM lam f M k : ℝ) + 1) / (stageR lam f M k : ℝ))
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun k ↦ 1 / (stageM lam f M k : ℝ) + 1 / (stageR lam f M k : ℝ))
        atTop (𝓝 (0 + 0)) :=
      (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_stageM hf M))).add
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_stageR hf M)))
    rw [add_zero] at hupper
    refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) hupper
    have hm_pos : (0 : ℝ) < stageM lam f M k := Nat.cast_pos.mpr (one_le_stageM hf M k)
    have hr_pos : (0 : ℝ) < stageR lam f M k := Nat.cast_pos.mpr (one_le_stageR hf M k)
    have hsq : stageM lam f M k * stageM lam f M k ≤ stageR lam f M k := by
      rw [stageM_def]; exact Nat.sqrt_le _
    have hsq_r : (stageM lam f M k : ℝ) * (stageM lam f M k : ℝ) ≤ stageR lam f M k := by
      exact_mod_cast hsq
    rw [add_div]
    refine add_le_add ?_ le_rfl
    rw [div_le_div_iff₀ hr_pos hm_pos, one_mul]
    exact hsq_r
  have hm_div_s : Tendsto (fun k ↦ ((stageM lam f M k : ℝ) + 1) / (stageS lam f M (k - 1) : ℝ))
      atTop (𝓝 (0 / 1)) := by
    have hdiv := hm_div_r.div (tendsto_stageS_prev_div_stageR (lam := lam) hf hM) one_ne_zero
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hr_ne : (stageR lam f M k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (one_le_stageR hf M k)).ne'
    dsimp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hr_ne]
  rw [zero_div] at hm_div_s
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hm_div_s.eventually (gt_mem_nhds zero_lt_one))
  set k₁ : ℕ := max k₀ 2
  have hm_lt_s : ∀ k, k₁ ≤ k → stageM lam f M k + 1 < stageS lam f M (k - 1) := by
    intro k hk
    have hs_pos : (0 : ℝ) < stageS lam f M (k - 1) :=
      Nat.cast_pos.mpr (one_le_stageS (lam := lam) hf M (k - 1))
    have hlt := hk₀ k ((le_max_left _ _).trans hk)
    exact_mod_cast (div_lt_one hs_pos).mp hlt
  obtain ⟨K_ell, hK_ell1, hK_ell⟩ := exists_stageL_le (lam := lam) hf hM
  have hlim_x : Tendsto (fun n ↦ (longestRun x n lam : ℝ) / (f n : ℝ)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < min (ε / 4) (1 / 2) := lt_min (by linarith) (by norm_num)
    set δ : ℝ := min (ε / 4) (1 / 2)
    have h1 := Metric.tendsto_atTop.mp (tendsto_stageS_div_stageR (lam := lam) hf hM) δ hε'
    have h2 := Metric.tendsto_atTop.mp (tendsto_stageS_prev_div_stageR (lam := lam) hf hM) δ hε'
    have hC : 1 ≤ M * HParam lam + 2 := by omega
    have h3 := Metric.tendsto_atTop.mp
      (tendsto_admissible_add_mul_div hf (M * HParam lam + 2) hC) δ hε'
    rcases h1 with ⟨K₁, hK₁⟩
    rcases h2 with ⟨K₂, hK₂⟩
    rcases h3 with ⟨N₃, hN₃⟩
    obtain ⟨K₃, hK₃⟩ := tendsto_atTop_atTop.mp (tendsto_stageT lam f M) (max N₃ 1)
    set K : ℕ := max (max k₁ K_ell) (max (max K₁ K₂) (K₃ + 1))
    refine ⟨stageT lam f M (K - 1), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (one_le_stageT lam f M (K - 1)).trans hn
    set k := stageIndex lam f M n
    have hk_lt_T : stageT lam f M (K - 1) < stageT lam f M k :=
      hn.trans_lt (lt_stageT_stageIndex lam f M n)
    have hk_ge : K ≤ k := by
      have hk_gt : K - 1 < k := (stageT_strictMono lam f M).lt_iff_lt.mp hk_lt_T
      omega
    have hk_k1 : k₁ ≤ k := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hk_ge
    have hk_ell : K_ell ≤ k := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hk_ge
    have hk_K1 : K₁ ≤ k :=
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hk_ge
    have hk_K2 : K₂ ≤ k :=
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hk_ge
    have hk_K3 : K₃ ≤ k - 1 := by
      have := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hk_ge
      omega
    have ht_lo : stageT lam f M (k - 1) ≤ n := stageT_pred_stageIndex_le lam f M hn1
    have ht_hi : n < stageT lam f M k := lt_stageT_stageIndex lam f M n
    have hL_lo : stageS lam f M (k - 1) ≤ longestRun x n lam :=
      stageS_prev_le_longestRun hlam hB hU (by omega) ht_lo
    have hL_hi : longestRun x n lam ≤ stageS lam f M k := by
      have hmax := (longestRun_le_of_stagePrefix hlam hf hB hU (by omega) ht_hi).2
      have hm_lt : stageM lam f M k + 1 < stageS lam f M k :=
        (hm_lt_s k hk_k1).trans_le (stageS_mono hf M (by omega) (by omega))
      exact hmax.trans (max_le le_rfl hm_lt.le)
    have hr_pos : (0 : ℝ) < stageR lam f M k := Nat.cast_pos.mpr (one_le_stageR hf M k)
    have hS_prev_d : |(stageS lam f M (k - 1) : ℝ) / (stageR lam f M k : ℝ) - 1| < δ :=
      by simpa [Real.dist_eq] using hK₂ k hk_K2
    have hS_d : |(stageS lam f M k : ℝ) / (stageR lam f M k : ℝ) - 1| < δ :=
      by simpa [Real.dist_eq] using hK₁ k hk_K1
    have hL_ratio_lo : 1 - δ < (longestRun x n lam : ℝ) / (stageR lam f M k : ℝ) := by
      have h1' := (abs_lt.mp hS_prev_d).1
      have hle : (stageS lam f M (k - 1) : ℝ) / (stageR lam f M k : ℝ) ≤
          (longestRun x n lam : ℝ) / (stageR lam f M k : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hL_lo) hr_pos.le
      linarith
    have hL_ratio_hi : (longestRun x n lam : ℝ) / (stageR lam f M k : ℝ) < 1 + δ := by
      have h2' := (abs_lt.mp hS_d).2
      have hle : (longestRun x n lam : ℝ) / (stageR lam f M k : ℝ) ≤
          (stageS lam f M k : ℝ) / (stageR lam f M k : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hL_hi) hr_pos.le
      linarith
    have hT_k_le : stageT lam f M k ≤
        stageT lam f M (k - 1) + (M * HParam lam + 2) * stageR lam f M k := by
      rw [stageT_eq_prev_add_stageL lam f M (by omega)]
      exact Nat.add_le_add_left (hK_ell k hk_ell) _
    have hf_lo : stageR lam f M k ≤ f n := by
      rw [stageR_def]
      exact hf.mono (one_le_stageT lam f M (k - 1)) ht_lo
    have hf_hi : f n ≤ f (stageT lam f M (k - 1) + (M * HParam lam + 2) * stageR lam f M k) :=
      hf.mono hn1 (by omega)
    have hfn_ratio_lo : 1 ≤ (f n : ℝ) / (stageR lam f M k : ℝ) := by
      rw [one_le_div hr_pos]
      exact_mod_cast hf_lo
    have hfn_ratio_hi : (f n : ℝ) / (stageR lam f M k : ℝ) < 1 + δ := by
      have h3' := hN₃ (stageT lam f M (k - 1)) ((le_max_left _ _).trans (hK₃ (k - 1) hk_K3))
      rw [Real.dist_eq, abs_lt] at h3'
      have hf_hi' :
          f n ≤ f (stageT lam f M (k - 1) + (M * HParam lam + 2) * f (stageT lam f M (k - 1))) :=
        by simpa [stageR_def] using hf_hi
      have hle : (f n : ℝ) / (stageR lam f M k : ℝ) ≤
          (f (stageT lam f M (k - 1) +
              (M * HParam lam + 2) * f (stageT lam f M (k - 1))) : ℝ) /
            (f (stageT lam f M (k - 1)) : ℝ) := by
        rw [stageR_def]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hf_hi') (Nat.cast_nonneg _)
      linarith [h3'.2]
    have hfn_pos : (0 : ℝ) < f n := Nat.cast_pos.mpr (hf.one_le hn1)
    have hdiv_eq : (longestRun x n lam : ℝ) / (f n : ℝ) =
        ((longestRun x n lam : ℝ) / (stageR lam f M k : ℝ)) /
          ((f n : ℝ) / (stageR lam f M k : ℝ)) := by
      field_simp [hr_pos.ne', hfn_pos.ne']
    rw [Real.dist_eq, hdiv_eq, abs_sub_lt_iff]
    have hdenom_pos : (0 : ℝ) < (f n : ℝ) / (stageR lam f M k : ℝ) := by positivity
    have hnum_nonneg : 0 ≤ (longestRun x n lam : ℝ) / (stageR lam f M k : ℝ) := by positivity
    have hup : ((longestRun x n lam : ℝ) / (stageR lam f M k : ℝ)) /
        ((f n : ℝ) / (stageR lam f M k : ℝ)) < 1 + δ := by
      rw [div_lt_iff₀ hdenom_pos]
      calc (longestRun x n lam : ℝ) / (stageR lam f M k : ℝ)
          < 1 + δ := hL_ratio_hi
        _ = (1 + δ) * 1 := by ring
        _ ≤ (1 + δ) * ((f n : ℝ) / (stageR lam f M k : ℝ)) :=
            mul_le_mul_of_nonneg_left hfn_ratio_lo (by linarith)
    have hlo : 1 - ε < ((longestRun x n lam : ℝ) / (stageR lam f M k : ℝ)) /
        ((f n : ℝ) / (stageR lam f M k : ℝ)) := by
      have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
      have hδε : δ ≤ ε / 4 := min_le_left _ _
      have hlow_num : 1 - δ < (longestRun x n lam : ℝ) / (stageR lam f M k : ℝ) := hL_ratio_lo
      have hmul : (1 - ε / 2) * (1 + δ) ≤ 1 - δ := by
        nlinarith
      have hlt_mul : (1 - ε) * ((f n : ℝ) / (stageR lam f M k : ℝ)) <
          (longestRun x n lam : ℝ) / (stageR lam f M k : ℝ) := by
        by_cases h1e : 1 - ε ≤ 0
        · have h_nonpos : (1 - ε) * ((f n : ℝ) / (stageR lam f M k : ℝ)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg h1e hdenom_pos.le
          have hpos_L : 0 < (longestRun x n lam : ℝ) / (stageR lam f M k : ℝ) := by linarith
          linarith
        · push Not at h1e
          calc (1 - ε) * ((f n : ℝ) / (stageR lam f M k : ℝ))
              ≤ (1 - ε) * (1 + δ) :=
                mul_le_mul_of_nonneg_left hfn_ratio_hi.le h1e.le
            _ < (1 - ε / 2) * (1 + δ) := by nlinarith
            _ ≤ 1 - δ := hmul
            _ < (longestRun x n lam : ℝ) / (stageR lam f M k : ℝ) := hlow_num
      exact (lt_div_iff₀ hdenom_pos).mpr hlt_mul
    constructor <;> linarith [min_le_left (ε / 4) (1 / 2)]
  rw [mem_eventualDomSet_iff]
  refine ⟨hx_bnd.1, hx_bnd.2.1, hlim_x, stageT lam f M (k₁ - 1),
    one_le_stageT lam f M (k₁ - 1), fun m hm mu _ hne ↦ ?_⟩
  rw [one_lt_ennreal_div_iff_lt]
  set k := stageIndex lam f M m
  have hk_lt_T : stageT lam f M (k₁ - 1) < stageT lam f M k :=
    hm.trans_lt (lt_stageT_stageIndex lam f M m)
  have hk_ge : k₁ ≤ k := by
    have hk_gt : k₁ - 1 < k := (stageT_strictMono lam f M).lt_iff_lt.mp hk_lt_T
    omega
  have hm1 : 1 ≤ m := (one_le_stageT lam f M (k₁ - 1)).trans hm
  have ht_lo : stageT lam f M (k - 1) ≤ m := stageT_pred_stageIndex_le lam f M hm1
  have ht_hi : m < stageT lam f M k := lt_stageT_stageIndex lam f M m
  have hmu_le : longestRun x m mu ≤ stageM lam f M k + 1 :=
    (longestRun_le_of_stagePrefix hlam hf hB hU (by omega) ht_hi).1 mu hne
  have hlam_ge : stageS lam f M (k - 1) ≤ longestRun x m lam :=
    stageS_prev_le_longestRun hlam hB hU (by omega) ht_lo
  exact lt_of_le_of_lt hmu_le (lt_of_lt_of_le (hm_lt_s k hk_ge) hlam_ge)

end PropRunControl

end Papers.arxiv_2606_00505
