module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Yin, Laura P. Schaposnik,
   "Movement Stability of D-Optimal Sensor Placement Under Projector Perturbations",
   arXiv:2610.08152, https://arxiv.org/abs/2610.08152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08152.SturmRoots

import TauCeti.Data.List.SignVariations

/-!
# Discrete Sturm Oscillation on Weighted Paths (Lemma 4.4)

Formalizes Lemma 4.4 (`\label{lem:sturm}`) of `arXiv:2610.08152`: for any positively weighted
path Laplacian `pathLaplacian w` on `n ≥ 1` vertices, all eigenvalues are simple with
`0 = λ_1 < λ_2 < ⋯ < λ_n`, the `j`-th eigenvalue coincides with the `(j - 1)`-th root of
`sturmPoly w n`, every nonzero `λ_j`-eigenvector has exactly `j - 1` sign changes after deleting
zero coordinates, and every nonzero eigenvector with one sign change belongs to `λ_2`.

## Main declarations

- `sturmRoots_eq_eigenvaluesInc`: equality of `sturmRoots hw n` with `hL.eigenvaluesInc`.
- `discrete_sturm_oscillation_path`: Lemma 4.4 (`\label{lem:sturm}`).

## Source correspondence

`ArXivPaper1_Final.tex`, Section 4.2 (L647–658):
- Lemma 4.4 (`\label{lem:sturm}`): `discrete_sturm_oscillation_path`.
-/

public section

noncomputable section

open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2610_08152

section DiscreteSturm

private lemma sturmPoly_sign_at_interval {n : ℕ} {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i) :
    ∀ (k : ℕ) (x : ℝ), (sturmPoly w k).eval x ≠ 0 →
      SignType.sign ((sturmPoly w k).eval x) =
        (-1 : SignType) ^ (Finset.univ.filter fun i : Fin k ↦ sturmRoots hw k i < x).card
  | 0, x, _ => by simp [sturmPoly_zero]
  | 1, x, hx => by
    rcases lt_trichotomy x (sturmRoots hw 1 0) with hlt | heq | hgt
    · have hpos := sturmRoots_one_pos_of_lt hw hlt
      have hcard : (Finset.univ.filter fun i : Fin 1 ↦ sturmRoots hw 1 i < x).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        fin_cases i
        exact not_lt.mpr hlt.le
      rw [hcard, pow_zero, sign_pos hpos]
    · exfalso; exact hx (by rw [heq]; exact sturmRoots_one_eval_zero hw)
    · have hneg := sturmRoots_one_neg_of_gt hw hgt
      have hcard : (Finset.univ.filter fun i : Fin 1 ↦ sturmRoots hw 1 i < x).card = 1 := by
        rw [Finset.filter_eq_self.mpr]
        · simp
        · intro i _; fin_cases i; exact hgt
      rw [hcard, pow_one, sign_neg hneg]
  | k + 2, x, hx => by
    let S := Finset.univ.filter fun i : Fin (k + 2) ↦ sturmRoots hw (k + 2) i < x
    rcases lt_or_ge x (sturmRoots hw (k + 2) ⟨0, by omega⟩) with hlt0 | hge0
    · have hpos := sturmRoots_pos_of_lt_zero hw k hlt0
      have hcard : S.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        have hle := (sturmRoots_strictMono hw (k + 2)).monotone (Fin.zero_le i)
        have hzero_eq : (⟨0, by omega⟩ : Fin (k + 2)) = 0 := rfl
        rw [hzero_eq] at hlt0
        linarith
      change SignType.sign ((sturmPoly w (k + 2)).eval x) = (-1 : SignType) ^ S.card
      rw [hcard, pow_zero, sign_pos hpos]
    · rcases lt_or_ge (sturmRoots hw (k + 2) ⟨k + 1, by omega⟩) x with hgtlast | hlelast
      · have hsign := sturmRoots_sign_of_gt_last hw k hgtlast
        have hS_univ : S = Finset.univ := by
          rw [Finset.filter_eq_self]
          intro i _
          have hle := (sturmRoots_strictMono hw (k + 2)).monotone (Fin.le_last i)
          have hlast_eq : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
          rw [hlast_eq] at hgtlast
          linarith
        have hcard : S.card = k + 2 := by rw [hS_univ, Finset.card_fin]
        change SignType.sign ((sturmPoly w (k + 2)).eval x) = (-1 : SignType) ^ S.card
        rw [hcard, hsign]
      · have hex_idx : ∃ i : ℕ, ∃ hi : i + 1 < k + 2,
            sturmRoots hw (k + 2) ⟨i, by omega⟩ < x ∧
              x < sturmRoots hw (k + 2) ⟨i + 1, hi⟩ := by
          let T := Finset.univ.filter fun j : Fin (k + 2) ↦ x < sturmRoots hw (k + 2) j
          have hTne : T.Nonempty := by
            have hne_last : x ≠ sturmRoots hw (k + 2) ⟨k + 1, by omega⟩ := fun heq ↦
              hx (by rw [heq]; exact sturmRoots_eval_zero hw (k + 2) ⟨k + 1, by omega⟩)
            exact ⟨⟨k + 1, by omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, lt_of_le_of_ne hlelast hne_last⟩⟩
          let m := T.min' hTne
          have hm_mem : x < sturmRoots hw (k + 2) m := (Finset.mem_filter.mp (T.min'_mem hTne)).2
          have hm_pos : 0 < m.1 := by
            by_contra hm0
            have hm0' : m.1 = 0 := Nat.eq_zero_of_not_pos hm0
            have hm_eq : m = ⟨0, by omega⟩ := Fin.ext hm0'
            rw [hm_eq] at hm_mem
            linarith
          have hm_sub_lt : m.1 - 1 < k + 2 := by omega
          refine ⟨m.1 - 1, by omega, ?_, ?_⟩
          · have hprev_not : (⟨m.1 - 1, hm_sub_lt⟩ : Fin (k + 2)) ∉ T := fun hmem ↦ by
              have hle : m ≤ ⟨m.1 - 1, hm_sub_lt⟩ := T.min'_le _ hmem
              have hval : m.1 ≤ (⟨m.1 - 1, hm_sub_lt⟩ : Fin (k + 2)).1 := hle
              dsimp at hval
              omega
            have hnot_lt : ¬x < sturmRoots hw (k + 2) ⟨m.1 - 1, hm_sub_lt⟩ := fun hlt ↦
              hprev_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            have hle := not_lt.mp hnot_lt
            have hne : sturmRoots hw (k + 2) ⟨m.1 - 1, hm_sub_lt⟩ ≠ x := fun heq ↦
              hx (by rw [← heq]; exact sturmRoots_eval_zero hw (k + 2) _)
            exact lt_of_le_of_ne hle hne
          · have hm_eq : (⟨m.1 - 1 + 1, by omega⟩ : Fin (k + 2)) = m :=
              Fin.ext (by simp [Nat.sub_add_cancel hm_pos])
            rwa [hm_eq]
        obtain ⟨idx, hidx, hx_lo, hx_hi⟩ := hex_idx
        have hsign := sturmRoots_sign_Ioo hw k idx hidx hx_lo hx_hi
        have hS_eq : S = Finset.univ.filter fun j : Fin (k + 2) ↦ j.1 ≤ idx := by
          ext j
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hj
            by_contra hgt
            have hge : idx + 1 ≤ j.1 := by omega
            have hle := (sturmRoots_strictMono hw (k + 2)).monotone
              (show (⟨idx + 1, hidx⟩ : Fin (k + 2)) ≤ j from Fin.le_def.mpr hge)
            linarith
          · intro hj
            have hle := (sturmRoots_strictMono hw (k + 2)).monotone
              (show j ≤ ⟨idx, by omega⟩ from Fin.le_def.mpr hj)
            linarith
        have hcard : S.card = idx + 1 := by
          rw [hS_eq]
          have himg : (Finset.univ.filter fun j : Fin (k + 2) ↦ j.1 ≤ idx) =
              (Finset.range (idx + 1)).attach.map
                ⟨fun m ↦ ⟨m.1, by have := Finset.mem_range.mp m.2; omega⟩,
                  fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hj
              exact ⟨j.1, Nat.lt_succ_of_le hj, rfl⟩
            · rintro ⟨a, ha, ha_eq⟩
              have hj_val : j.1 = a := congrArg Fin.val ha_eq.symm
              omega
          rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]
        change SignType.sign ((sturmPoly w (k + 2)).eval x) = (-1 : SignType) ^ S.card
        rw [hcard, hsign]

private noncomputable def sturmChainList {n : ℕ} (w : Fin (n - 1) → ℝ) (k : ℕ) :
    List (Polynomial ℝ) :=
  List.ofFn fun j : Fin (k + 1) ↦ sturmPoly w j.1

private lemma sturmChainList_length {n : ℕ} (w : Fin (n - 1) → ℝ) (k : ℕ) :
    (sturmChainList w k).length = k + 1 := by
  simp [sturmChainList]

private lemma sturmChainList_last {n : ℕ} (w : Fin (n - 1) → ℝ) (k : ℕ) :
    (sturmChainList w k).getLast? = some (sturmPoly w k) := by
  rw [List.getLast?_eq_getElem?, sturmChainList_length, Nat.add_sub_cancel]
  simp only [sturmChainList, List.getElem?_ofFn, Nat.lt_succ_self, ↓reduceDIte]

private lemma sturmChainList_eq_append {n : ℕ} (w : Fin (n - 1) → ℝ) (k : ℕ) :
    sturmChainList w (k + 1) = sturmChainList w k ++ [sturmPoly w (k + 1)] := by
  apply List.ext_getElem
  · simp only [sturmChainList, List.length_ofFn, List.length_append, List.length_singleton]
  · intro i h1 h2
    simp only [sturmChainList, List.length_ofFn] at h1
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with hi | hi
    · have h1' : i < (sturmChainList w k).length := by rw [sturmChainList_length]; exact hi
      rw [List.getElem_append_left h1']
      simp only [sturmChainList, List.getElem_ofFn]
    · rw [List.getElem_append_right (by rw [sturmChainList_length]; omega)]
      simp only [sturmChainList, hi, List.getElem_ofFn, List.getElem_singleton]

private lemma lastSign_map_eval_sturmChainList_ne {n : ℕ} (w : Fin (n - 1) → ℝ) (k : ℕ) (x : ℝ)
    (hk : (sturmPoly w k).eval x ≠ 0) :
    ((sturmChainList w k).map (Polynomial.eval x)).lastSign =
      SignType.sign ((sturmPoly w k).eval x) := by
  have hget : ((sturmChainList w k).map (Polynomial.eval x)).getLast? =
      some ((sturmPoly w k).eval x) := by
    rw [List.getLast?_map, sturmChainList_last]
    rfl
  cases hmap : (sturmChainList w k).map (Polynomial.eval x) with
  | nil =>
    have hlen : ((sturmChainList w k).map (Polynomial.eval x)).length = k + 1 := by
      simp [sturmChainList]
    rw [hmap] at hlen
    simp at hlen
  | cons a l =>
    have hlast_ne : (a :: l).getLast? = some ((sturmPoly w k).eval x) := by
      simpa [hmap] using hget
    have hrev : (a :: l).reverse ≠ [] := by simp
    obtain ⟨y, rest, hy⟩ : ∃ y rest, (a :: l).reverse = y :: rest := by
      cases hrev_list : (a :: l).reverse with
      | nil => exact (hrev hrev_list).elim
      | cons y rest => exact ⟨y, rest, rfl⟩
    have hhead : (a :: l).reverse.head? = some y := by rw [hy]; rfl
    rw [List.head?_reverse] at hhead
    have hy_eq : y = (sturmPoly w k).eval x := Option.some.inj (hhead.symm.trans hlast_ne)
    subst hy_eq
    rw [← List.firstSign_reverse, hy, List.firstSign_cons_of_ne_zero _ hk]

private lemma sturmChain_signVariations_of_eval_ne_zero {n : ℕ} {w : Fin (n - 1) → ℝ}
    (hw : ∀ i, 0 < w i) (k : ℕ) (x : ℝ) (hx : (sturmPoly w k).eval x ≠ 0) :
    List.signVariations ((sturmChainList w k).map (Polynomial.eval x)) =
      (Finset.univ.filter fun i : Fin k ↦ sturmRoots hw k i < x).card := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · simp [sturmChainList, sturmPoly_zero]
    · by_cases hk : (sturmPoly w k).eval x = 0
      · rcases k with _ | k'
        · exfalso
          rw [sturmPoly_zero, Polynomial.eval_one] at hk
          exact one_ne_zero hk
        · have hk'_ne : (sturmPoly w k').eval x ≠ 0 := fun h0 ↦
            sturmPoly_not_both_eval_zero hw x k' ⟨h0, hk⟩
          have ihk' := ih k' (by omega) hk'_ne
          have hrec := congrArg (Polynomial.eval x) (sturmPoly_succ_succ w k')
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hk, mul_zero,
            zero_sub] at hrec
          have hopp : (sturmPoly w k').eval x * (sturmPoly w (k' + 2)).eval x < 0 := by
            rw [hrec]
            have hsq : 0 < ((sturmPoly w k').eval x) ^ 2 := sq_pos_of_ne_zero hk'_ne
            nlinarith [pathSubSq_pos hw k']
          have hsplit : sturmChainList w (k' + 2) =
              sturmChainList w k' ++ [sturmPoly w (k' + 1), sturmPoly w (k' + 2)] := by
            rw [sturmChainList_eq_append, sturmChainList_eq_append, List.append_assoc]
            rfl
          have hvar_eq :
              List.signVariations ((sturmChainList w (k' + 2)).map (Polynomial.eval x)) =
                List.signVariations ((sturmChainList w k').map (Polynomial.eval x)) + 1 := by
            rw [hsplit, List.map_append, List.map_cons, List.map_cons, List.map_nil,
              List.signVariations_append]
            have hlast_sign := lastSign_map_eval_sturmChainList_ne w k' x hk'_ne
            have hfs :
                List.firstSign
                    [(sturmPoly w (k' + 1)).eval x, (sturmPoly w (k' + 2)).eval x] =
                  SignType.sign ((sturmPoly w (k' + 2)).eval x) := by
              rw [hk, List.firstSign_zero_cons, List.firstSign_singleton]
            have hmul_neg :
                SignType.sign ((sturmPoly w k').eval x) *
                  SignType.sign ((sturmPoly w (k' + 2)).eval x) = -1 := by
              rw [← sign_mul, sign_eq_neg_one_iff]
              exact hopp
            rw [hlast_sign, hfs, hmul_neg]
            simp [hk, List.signVariations_zero_cons, List.signVariations_singleton]
          have hx_is_root : ∃ i : Fin (k' + 1), sturmRoots hw (k' + 1) i = x := by
            by_contra hnone
            push Not at hnone
            exact sturmPoly_no_extra_roots w (sturmRoots_strictMono hw (k' + 1))
              (sturmRoots_eval_zero hw (k' + 1)) (fun i hi ↦ hnone i hi.symm) hk
          obtain ⟨i₀, hi₀⟩ := hx_is_root
          have hcount_k' :
              (Finset.univ.filter fun j : Fin k' ↦ sturmRoots hw k' j < x).card = i₀.1 := by
            have hlt_left : ∀ j : Fin k', j.1 < i₀.1 → sturmRoots hw k' j < x := fun j hj ↦ by
              have h1 := (sturmRoots_interlace hw k' j).2
              have h2 := (sturmRoots_strictMono hw (k' + 1)).monotone
                (show (⟨j.1 + 1, by omega⟩ : Fin (k' + 1)) ≤ i₀ from Fin.le_def.mpr hj)
              linarith [hi₀]
            have hge_right : ∀ j : Fin k', i₀.1 ≤ j.1 → x ≤ sturmRoots hw k' j := fun j hj ↦ by
              have h1 := (sturmRoots_interlace hw k' j).1
              have h2 := (sturmRoots_strictMono hw (k' + 1)).monotone
                (show i₀ ≤ ⟨j.1, by omega⟩ from Fin.le_def.mpr hj)
              linarith [hi₀]
            have hfilt : (Finset.univ.filter fun j : Fin k' ↦ sturmRoots hw k' j < x) =
                Finset.univ.filter fun j : Fin k' ↦ j.1 < i₀.1 := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun hlt ↦ not_le.mp fun hge ↦ not_lt.mpr (hge_right j hge) hlt,
                hlt_left j⟩
            rw [hfilt]
            have himg : (Finset.univ.filter fun j : Fin k' ↦ j.1 < i₀.1) =
                (Finset.range i₀.1).attach.map
                  ⟨fun m ↦ ⟨m.1, by have := Finset.mem_range.mp m.2; omega⟩,
                    fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              exact ⟨fun hj ↦ ⟨j.1, hj, rfl⟩,
                fun ⟨a, ha, ha_eq⟩ ↦ by
                  have hj_val : j.1 = a := congrArg Fin.val ha_eq.symm
                  omega⟩
            rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]
          have hcount_k'2 :
              (Finset.univ.filter fun j : Fin (k' + 2) ↦
                sturmRoots hw (k' + 2) j < x).card = i₀.1 + 1 := by
            have hlt_left : ∀ j : Fin (k' + 2), j.1 ≤ i₀.1 → sturmRoots hw (k' + 2) j < x :=
              fun j hj ↦ by
                have h1 := (sturmRoots_interlace hw (k' + 1) i₀).1
                have h2 := (sturmRoots_strictMono hw (k' + 2)).monotone
                  (show j ≤ ⟨i₀.1, by omega⟩ from Fin.le_def.mpr hj)
                linarith [hi₀]
            have hge_right :
                ∀ j : Fin (k' + 2), i₀.1 + 1 ≤ j.1 → x ≤ sturmRoots hw (k' + 2) j :=
              fun j hj ↦ by
                have h1 := (sturmRoots_interlace hw (k' + 1) i₀).2
                have h2 := (sturmRoots_strictMono hw (k' + 2)).monotone
                  (show (⟨i₀.1 + 1, by omega⟩ : Fin (k' + 2)) ≤ j from Fin.le_def.mpr hj)
                linarith [hi₀]
            have hfilt :
                (Finset.univ.filter fun j : Fin (k' + 2) ↦ sturmRoots hw (k' + 2) j < x) =
                  Finset.univ.filter fun j : Fin (k' + 2) ↦ j.1 < i₀.1 + 1 := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun hlt ↦ not_le.mp fun hge ↦ not_lt.mpr (hge_right j hge) hlt,
                fun hj ↦ hlt_left j (Nat.lt_succ_iff.mp hj)⟩
            rw [hfilt]
            have himg : (Finset.univ.filter fun j : Fin (k' + 2) ↦ j.1 < i₀.1 + 1) =
                (Finset.range (i₀.1 + 1)).attach.map
                  ⟨fun m ↦ ⟨m.1, by have := Finset.mem_range.mp m.2; omega⟩,
                    fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              exact ⟨fun hj ↦ ⟨j.1, hj, rfl⟩,
                fun ⟨a, ha, ha_eq⟩ ↦ by
                  have hj_val : j.1 = a := congrArg Fin.val ha_eq.symm
                  omega⟩
            rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]
          rw [hvar_eq, ihk', hcount_k', hcount_k'2]
      · have ihk := ih k (by omega) hk
        have hsplit : sturmChainList w (k + 1) = sturmChainList w k ++ [sturmPoly w (k + 1)] :=
          sturmChainList_eq_append w k
        have hlast_sign := lastSign_map_eval_sturmChainList_ne w k x hk
        have hvar_eq :
            List.signVariations ((sturmChainList w (k + 1)).map (Polynomial.eval x)) =
              List.signVariations ((sturmChainList w k).map (Polynomial.eval x)) +
                (if SignType.sign ((sturmPoly w k).eval x) *
                    SignType.sign ((sturmPoly w (k + 1)).eval x) = -1 then 1 else 0) := by
          rw [hsplit, List.map_append, List.map_cons, List.map_nil, List.signVariations_append,
            hlast_sign, List.firstSign_singleton, List.signVariations_singleton, add_zero]
        set m := (Finset.univ.filter fun i : Fin k ↦ sturmRoots hw k i < x).card
        set m' := (Finset.univ.filter fun j : Fin (k + 1) ↦ sturmRoots hw (k + 1) j < x).card
        have hm'_range : m' = m ∨ m' = m + 1 := by
          have hlt_im : ∀ i : Fin k, sturmRoots hw k i < x →
              sturmRoots hw (k + 1) ⟨i.1, by omega⟩ < x := fun i hi ↦
            lt_trans (sturmRoots_interlace hw k i).1 hi
          have hm_le_m' : m ≤ m' := by
            let S := Finset.univ.filter fun i : Fin k ↦ sturmRoots hw k i < x
            let S' := Finset.univ.filter fun j : Fin (k + 1) ↦ sturmRoots hw (k + 1) j < x
            have hmap_sub : S.map
                ⟨fun i : Fin k ↦ ⟨i.1, by omega⟩,
                  fun _ _ h ↦ Fin.ext (congrArg (fun x : Fin (k + 1) ↦ x.1) h)⟩ ⊆ S' := by
              intro j hj
              rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hlt_im i (Finset.mem_filter.mp hi).2⟩
            simpa [m, m', S, S'] using
              (Finset.card_le_card hmap_sub).trans' (by rw [Finset.card_map])
          have hm'_le_succ : m' ≤ m + 1 := by
            let S := Finset.univ.filter fun i : Fin k ↦ sturmRoots hw k i < x
            let S' := Finset.univ.filter fun j : Fin (k + 1) ↦ sturmRoots hw (k + 1) j < x
            have hsub : S' ⊆ insert ⟨0, by omega⟩
                (S.map ⟨fun i : Fin k ↦ ⟨i.1 + 1, by omega⟩,
                  fun a b h ↦ Fin.ext (by
                    have hval := congrArg Fin.val h
                    dsimp at hval
                    omega)⟩) := by
              intro j hj
              have hj_lt : sturmRoots hw (k + 1) j < x := (Finset.mem_filter.mp hj).2
              rcases j with ⟨_ | idx, hidx⟩
              · exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨idx, by omega⟩, ?_, rfl⟩)
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                exact lt_trans (sturmRoots_interlace hw k ⟨idx, by omega⟩).2 hj_lt
            calc m' = S'.card := rfl
              _ ≤ (insert (⟨0, by omega⟩ : Fin (k + 1)) (S.map _)).card :=
                  Finset.card_le_card hsub
              _ ≤ (S.map _).card + 1 := Finset.card_insert_le _ _
              _ = m + 1 := by rw [Finset.card_map]
          omega
        have hs1 := sturmPoly_sign_at_interval hw k x hk
        have hs2 := sturmPoly_sign_at_interval hw (k + 1) x hx
        have hs1' : SignType.sign ((sturmPoly w k).eval x) = (-1 : SignType) ^ m := hs1
        have hs2' : SignType.sign ((sturmPoly w (k + 1)).eval x) = (-1 : SignType) ^ m' := hs2
        rw [hvar_eq, ihk, hs1', hs2']
        rcases hm'_range with hm' | hm'
        · rw [hm']
          have hmul : (-1 : SignType) ^ m * (-1 : SignType) ^ m = 1 := by
            rw [← pow_add, ← two_mul]
            exact Even.neg_one_pow (even_two_mul m)
          rw [hmul]
          simp
        · rw [hm', pow_succ]
          have hmul : (-1 : SignType) ^ m * ((-1 : SignType) ^ m * -1) = -1 := by
            rw [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul m), one_mul]
          rw [hmul]
          simp

private lemma sturmChain_signVariations_at_last_root {n : ℕ} {w : Fin (n - 1) → ℝ}
    (hw : ∀ i, 0 < w i) (k : ℕ) (j : Fin (k + 1)) :
    List.signVariations
        ((sturmChainList w k).map (Polynomial.eval (sturmRoots hw (k + 1) j))) = j.1 := by
  set x := sturmRoots hw (k + 1) j
  have hnot : (sturmPoly w k).eval x ≠ 0 := by
    intro hk0
    have hex_i : ∃ i : Fin k, sturmRoots hw k i = x := by
      by_contra hnone
      push Not at hnone
      exact sturmPoly_no_extra_roots w (sturmRoots_strictMono hw k)
        (sturmRoots_eval_zero hw k) (fun i hi ↦ hnone i hi.symm) hk0
    obtain ⟨i, hi⟩ := hex_i
    rcases le_or_gt j.1 i.1 with hle | hgt
    · have h1 := (sturmRoots_interlace hw k i).1
      have h2 := (sturmRoots_strictMono hw (k + 1)).monotone
        (show j ≤ ⟨i.1, by omega⟩ from Fin.le_def.mpr hle)
      linarith [hi]
    · have h1 := (sturmRoots_interlace hw k i).2
      have h2 := (sturmRoots_strictMono hw (k + 1)).monotone
        (show (⟨i.1 + 1, by omega⟩ : Fin (k + 1)) ≤ j from Fin.le_def.mpr hgt)
      linarith [hi]
  rw [sturmChain_signVariations_of_eval_ne_zero hw k x hnot]
  have hfilt : (Finset.univ.filter fun i : Fin k ↦ sturmRoots hw k i < x) =
      Finset.univ.filter fun i : Fin k ↦ i.1 < j.1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      by_contra hge
      have h1 := (sturmRoots_interlace hw k i).1
      have h2 := (sturmRoots_strictMono hw (k + 1)).monotone
        (show j ≤ ⟨i.1, by omega⟩ from Fin.le_def.mpr (not_lt.mp hge))
      linarith
    · intro hlt
      have h1 := (sturmRoots_interlace hw k i).2
      have h2 := (sturmRoots_strictMono hw (k + 1)).monotone
        (show (⟨i.1 + 1, by omega⟩ : Fin (k + 1)) ≤ j from Fin.le_def.mpr hlt)
      linarith
  rw [hfilt]
  have himg : (Finset.univ.filter fun i : Fin k ↦ i.1 < j.1) =
      (Finset.range j.1).attach.map
        ⟨fun m ↦ ⟨m.1, by have := Finset.mem_range.mp m.2; omega⟩,
          fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hi ↦ ⟨i.1, hi, rfl⟩,
      fun ⟨a, ha, ha_eq⟩ ↦ by
        have hi_val : i.1 = a := congrArg Fin.val ha_eq.symm
        omega⟩
  rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- The ordered Sturm roots `sturmRoots hw n` coincide with the ascending eigenvalues
`hL.eigenvaluesInc` of `pathLaplacian w`. -/
theorem sturmRoots_eq_eigenvaluesInc {n : ℕ} (hn : 1 ≤ n) {w : Fin (n - 1) → ℝ}
    (hw : ∀ i, 0 < w i) (hL : (pathLaplacian w).IsHermitian) :
    sturmRoots hw n = hL.eigenvaluesInc ∘ Fin.cast (Fintype.card_fin n).symm := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let b := hL.eigenvectorBasis
  have heig_root : ∀ j : Fin n,
      (sturmPoly w n).eval (hL.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j)) = 0 := by
    intro j
    let j' : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm j
    let idx : Fin n := e j'.rev
    let bj := b idx
    have hbj_ne : bj.ofLp ≠ 0 := by
      intro h0
      have hnorm : inner ℝ bj bj = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
      have hdot : dotProduct bj.ofLp bj.ofLp = 1 := by
        rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hnorm
      rw [h0, zero_dotProduct] at hdot
      norm_num at hdot
    have hbj_eig : pathLaplacian w *ᵥ bj.ofLp = hL.eigenvaluesInc j' • bj.ofLp := by
      have heig : hL.eigenvalues idx = hL.eigenvaluesInc j' := by
        rw [Matrix.IsHermitian.eigenvaluesInc_def,
          ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hL]
      rw [← heig]
      exact hL.mulVec_eigenvectorBasis idx
    exact sturmPoly_eval_last_eq_zero_of_eigenvector hn hw hbj_ne hbj_eig
  have hstrict :
      StrictMono (fun j : Fin n ↦ hL.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j)) :=
    fun i j hij ↦ pathLaplacian_eigenvaluesInc_strictMono hw hL (Fin.lt_def.mpr hij)
  have hmap : ∀ j : Fin n, ∃ i : Fin n,
      hL.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j) = sturmRoots hw n i := by
    intro j
    by_contra hnone
    push Not at hnone
    have hne := sturmPoly_no_extra_roots w (sturmRoots_strictMono hw n)
      (sturmRoots_eval_zero hw n) (fun i hi ↦ hnone i hi)
    exact hne (heig_root j)
  choose f hf using hmap
  have hf_mono : StrictMono f := fun i j hij ↦ by
    have hlt : sturmRoots hw n (f i) < sturmRoots hw n (f j) := by
      rw [← hf i, ← hf j]; exact hstrict hij
    exact (sturmRoots_strictMono hw n).lt_iff_lt.mp hlt
  have hf_id : ∀ j : Fin n, f j = j := fun j ↦ by
    have hge_nat : ∀ k : ℕ, ∀ hk : k < n, k ≤ (f ⟨k, hk⟩).1 := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt := hf_mono (Fin.lt_def.mpr (show (⟨k, by omega⟩ : Fin n).1 <
          (⟨k + 1, hk⟩ : Fin n).1 by dsimp; omega))
        have ihk := ih (by omega)
        omega
    have hge : j.1 ≤ (f j).1 := hge_nat j.1 j.2
    have hle_rev : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.1 = d → (f i).1 ≤ i.1 := by
      intro d
      induction d with
      | zero =>
        intro i hd
        have hlt := (f i).2
        omega
      | succ d ih =>
        intro i hd
        have hilt : i.1 < n - 1 := by omega
        let i' : Fin n := ⟨i.1 + 1, by omega⟩
        have hlt := hf_mono (Fin.lt_def.mpr (show i.1 < i'.1 by dsimp [i']; omega))
        have hi' := ih i' (by dsimp [i']; omega)
        dsimp [i'] at hi' hlt
        omega
    exact Fin.ext (le_antisymm (hle_rev (n - 1 - j.1) j rfl) hge)
  ext j
  rw [Function.comp_apply, hf j, hf_id j]

/-- Lemma 4.4 (`\label{lem:sturm}`, Discrete Sturm oscillation on a weighted path):
For a path Laplacian `pathLaplacian w` on `n ≥ 1` vertices with strictly positive edge weights
`∀ i, 0 < w i`:
(a) all eigenvalues are simple (`0 = λ_1 < λ_2 < ⋯ < λ_n`, i.e. `hL.eigenvaluesInc 0 = 0` and
    `StrictMono hL.eigenvaluesInc`);
(b) every nonzero eigenvector `v` for the `(j + 1)`-th eigenvalue `hL.eigenvaluesInc j` has
    exactly `j` sign changes after deleting zero coordinates;
(c) in particular, if `2 ≤ n` and `v ≠ 0` satisfies `L *ᵥ v = μ • v` with
    `signChangesAfterZeroRemoval v = 1`, then `μ = hL.eigenvaluesInc ⟨1, ...⟩` (`λ_2`). -/
theorem discrete_sturm_oscillation_path {n : ℕ} (hn : 1 ≤ n) {w : Fin (n - 1) → ℝ}
    (hw : ∀ i, 0 < w i) (hL : (pathLaplacian w).IsHermitian) :
    (hL.eigenvaluesInc ⟨0, by simp only [Fintype.card_fin]; omega⟩ = 0 ∧
      StrictMono hL.eigenvaluesInc) ∧
    (∀ (j : Fin n) (v : Fin n → ℝ), v ≠ 0 →
      pathLaplacian w *ᵥ v = hL.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j) • v →
      signChangesAfterZeroRemoval v = j.1) ∧
    (∀ (hn2 : 2 ≤ n) (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 →
      pathLaplacian w *ᵥ v = μ • v → signChangesAfterZeroRemoval v = 1 →
      μ = hL.eigenvaluesInc ⟨1, by simp only [Fintype.card_fin]; omega⟩) := by
  have hmono : StrictMono hL.eigenvaluesInc := pathLaplacian_eigenvaluesInc_strictMono hw hL
  have hzero : hL.eigenvaluesInc ⟨0, by simp only [Fintype.card_fin]; omega⟩ = 0 :=
    pathLaplacian_eigenvaluesInc_zero_eq hn (fun i ↦ (hw i).le) hL
  have hosc : ∀ (j : Fin n) (v : Fin n → ℝ), v ≠ 0 →
      pathLaplacian w *ᵥ v = hL.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j) • v →
      signChangesAfterZeroRemoval v = j.1 := by
    intro j v hv heig
    set μ := hL.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j)
    have hv0 : v ⟨0, hn⟩ ≠ 0 := fun h0 ↦
      hv (pathLaplacian_eigenvector_eq_zero_of_zero_head hn hw heig h0)
    have hsign_eq :
        (List.ofFn v).map SignType.sign =
          (((sturmChainList w (n - 1)).map (Polynomial.eval μ)).map (v ⟨0, hn⟩ * ·)).map
            SignType.sign := by
      have hlen : ((List.ofFn v).map SignType.sign).length =
          ((((sturmChainList w (n - 1)).map (Polynomial.eval μ)).map (v ⟨0, hn⟩ * ·)).map
            SignType.sign).length := by
        simp only [List.length_map, List.length_ofFn, sturmChainList_length]
        omega
      apply List.ext_getElem hlen
      intro idx h1 h2
      have hidx : idx < n := by simp only [List.length_map, List.length_ofFn] at h1; exact h1
      simp only [List.getElem_map, List.getElem_ofFn, sturmChainList]
      have hcoord := eigenvector_coord_eq_sturmPoly hn hw heig idx hidx
      rw [hcoord, div_mul_eq_mul_div, mul_comm _ (v ⟨0, hn⟩),
        show v ⟨0, hn⟩ * (sturmPoly w idx).eval μ / weightProd w idx =
          (v ⟨0, hn⟩ * (sturmPoly w idx).eval μ) * (weightProd w idx)⁻¹ from
            div_eq_mul_inv _ _]
      rw [sign_mul, sign_pos (inv_pos.mpr (weightProd_pos hw idx)), mul_one]
    have hvar_v :
        signChangesAfterZeroRemoval v =
          List.signVariations ((sturmChainList w (n - 1)).map (Polynomial.eval μ)) := by
      rw [signChangesAfterZeroRemoval_def, List.signVariations_congr hsign_eq,
        List.signVariations_map_mul_left _ hv0]
    rw [hvar_v]
    have hμ_eq : μ = sturmRoots hw n j := by
      have hr := congrFun (sturmRoots_eq_eigenvaluesInc hn hw hL) j
      exact hr.symm
    rw [hμ_eq]
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    subst hm
    exact sturmChain_signVariations_at_last_root hw m j
  refine ⟨⟨hzero, hmono⟩, hosc, fun hn2 μ v hv heig hsign1 ↦ ?_⟩
  have hroot : (sturmPoly w n).eval μ = 0 :=
    sturmPoly_eval_last_eq_zero_of_eigenvector hn hw hv heig
  have hex_j : ∃ j : Fin n, μ = sturmRoots hw n j := by
    by_contra hnone
    push Not at hnone
    exact sturmPoly_no_extra_roots w (sturmRoots_strictMono hw n) (sturmRoots_eval_zero hw n)
      (fun j hj ↦ hnone j hj) hroot
  obtain ⟨j, hj⟩ := hex_j
  have hμ_eig : μ = hL.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j) := by
    have hr := congrFun (sturmRoots_eq_eigenvaluesInc hn hw hL) j
    rw [hj, hr, Function.comp_apply]
  rw [hμ_eig] at heig
  have hj_eq1 := hosc j v hv heig
  rw [hsign1] at hj_eq1
  have hj1 : j = ⟨1, by omega⟩ := Fin.ext hj_eq1.symm
  rw [hμ_eig, hj1]
  exact congrArg hL.eigenvaluesInc (Fin.ext rfl)

end DiscreteSturm

end Papers.arxiv_2610_08152
