module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Vito Dal Zovo, "On certain
   combinatorial expressions of TASEP transition probabilities", arXiv:2605.29520 (v1),
   https://arxiv.org/abs/2605.29520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29520.MultisetTableauxEGF
public import Papers.arxiv_2605_29520.ShiftedStripDiagrams
public import Papers.arxiv_2605_29520.TASEPGenerator

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generator Words, Commutation Posets, and Matrix Entries of Skew Strip Tableaux

Words in the local generator alphabet $\Sigma = \{h_1, \dots, h_{N+1}\}$, their matrix evaluation,
commutation equivalence, the word induced by a multiset Young tableau of $D \subseteq Z_{N+1}$,
open-boundary neighborhoods $\mathcal{N}^{\pm}$, active site sets $I_D$, pair sets $A(x, y, I_D)$,
the corner-peeling matrix formula, and non-minimal/minimal skew-diagram matrix entry lemmas for
`arXiv:2605.29520v1`.

## Main declarations

- `GenWord`, `evalGenWord`, `sum_evalGenWord_eq_pow`, `WordEquiv`, `evalGenWord_eq_of_wordEquiv`.
- `cellGenLabel`, `wordOfMultisetTableau`, `wordEquiv_of_syt`,
  `evalGenWord_wordOfMultisetTableau_eq_syt`.
- `moveSites`, `IsRevMoveEnabled`, `applyReverseMoves`, `reverseNeighborhood`,
  `forwardNeighborhood`, `reverseNeighborhoodOn`, `activeSiteSet`, `configPairSet`, `revMoveCount`.
- `evalGenWord_syt_idxEquiv`, `evalGenWord_multisetTableau_idxEquiv`,
  `evalGenWord_nonminimal_skew`, `evalGenWord_minimal_skew`.
- `errata_l1_half_distance_counterexample`, `errata_index_set_boundary_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2605.29520v1`, Sec. 3.2, ll. 650--926).
- Words, commutation, and poset labeling (ll. 650--675): `GenWord`, `evalGenWord`, `WordEquiv`,
  `cellGenLabel`, `wordOfMultisetTableau`.
- Neighborhoods $\mathcal{N}^\pm$, $I_D$, $A(x, y, I)$ (ll. 738--754, 861--883):
  `forwardNeighborhood`, `reverseNeighborhood`, `reverseNeighborhoodOn`, `activeSiteSet`,
  `configPairSet`, `revMoveCount`.
- Matrix entries for skew strip diagrams (ll. 743--926): `evalGenWord_syt_idxEquiv`,
  `evalGenWord_nonminimal_skew`, `evalGenWord_minimal_skew`.

## Formalization Notes

1. Line 753 (ll. 850, 882, 914) defines $\kappa(z, y) = \frac{1}{2} \|y - z\|_1$, which is
   $\frac{1}{2}$ at a boundary transition rather than the reversed-move count $1$
   (`errata_l1_half_distance_counterexample`).
2. Line 864 restricts $i \in \{2, \dots, N\}$ with $\{h_{i-1}, h_i\}$, omitting site $1$ and
   shifting the generator index pair by $1$ relative to $\{h_i, h_{i+1}\}$
   (`errata_index_set_boundary_counterexample`).
-/

public section

namespace Papers.arxiv_2605_29520

open Finset

/-! ### 1. Generator words, matrix evaluation, and commutation equivalence -/
/-- A length-`n` word in the generator alphabet $\{h_0, \dots, h_N\}$ (`Fin (N + 1)`). -/
abbrev GenWord (N n : ℕ) : Type := Fin n → Fin (N + 1)
/-- Matrix product evaluation of `w : GenWord N n` from left (`0`) to right (`n - 1`). -/
noncomputable def evalGenWord {N n : ℕ} (w : GenWord N n) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ :=
  (List.ofFn fun i : Fin n ↦ homSiteGen N (w i)).prod
lemma evalGenWord_def {N n : ℕ} (w : GenWord N n) :
    evalGenWord w = (List.ofFn fun i : Fin n ↦ homSiteGen N (w i)).prod := by rfl
@[simp] theorem evalGenWord_zero {N : ℕ} (w : GenWord N 0) : evalGenWord w = 1 := by
  simp [evalGenWord_def]
/-- Prepends a generator `k` on the left of `evalGenWord w`. -/
theorem evalGenWord_cons {N n : ℕ} (k : Fin (N + 1)) (w : GenWord N n) :
    evalGenWord (Fin.cons k w) = homSiteGen N k * evalGenWord w := by
  simp [evalGenWord_def, List.ofFn_succ]
/-- Sum of `evalGenWord` over all length-`n` words equals `homTasepGen N ^ n`. -/
theorem sum_evalGenWord_eq_pow (N n : ℕ) :
    ∑ w : GenWord N n, evalGenWord w = homTasepGen N ^ n := by
  simpa [evalGenWord_def] using (homTasepGen_pow_eq_sum_words N n).symm
/-- Adjacent commutation step swapping positions `i` and `i + 1` with `|w₁ i - w₁ (i+1)| > 1`. -/
def WordAdjSwap {N n : ℕ} (w₁ w₂ : GenWord N n) : Prop :=
  ∃ i : ℕ, ∃ hi : i + 1 < n, 1 < |(w₁ ⟨i, Nat.lt_of_succ_lt hi⟩ : ℤ) - (w₁ ⟨i + 1, hi⟩ : ℤ)| ∧
    w₂ = w₁ ∘ Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩
/-- Commutation equivalence on `GenWord N n`: reflexive-transitive closure of `WordAdjSwap`. -/
def WordEquiv {N n : ℕ} (w₁ w₂ : GenWord N n) : Prop := Relation.ReflTransGen WordAdjSwap w₁ w₂
lemma wordEquiv_def {N n : ℕ} (w₁ w₂ : GenWord N n) :
    WordEquiv w₁ w₂ = Relation.ReflTransGen WordAdjSwap w₁ w₂ := by rfl
/-- `WordEquiv` is an equivalence relation on `GenWord N n`. -/
theorem wordEquiv_equivalence (N n : ℕ) : Equivalence (@WordEquiv N n) where
  refl _ := .refl; trans h₁ h₂ := h₁.trans h₂; symm h := by
    induction h with | refl => exact .refl | @tail b c _ hbc ih =>
      rcases hbc with ⟨i, hi, hd, rfl⟩
      exact (Relation.ReflTransGen.single ⟨i, hi, by simpa [abs_sub_comm] using hd,
        by ext j; simp [Equiv.swap_apply_self]⟩).trans ih
/-- Equivalent generator words evaluate to the same matrix. -/
theorem evalGenWord_eq_of_wordEquiv {N n : ℕ} {w₁ w₂ : GenWord N n} (h : WordEquiv w₁ w₂) :
    evalGenWord w₁ = evalGenWord w₂ := by
  induction h with | refl => rfl | @tail b c _ hbc ih =>
    rw [ih]; rcases hbc with ⟨i, hi, hdist, rfl⟩
    let f : Fin n → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ := fun j ↦ homSiteGen N (b j)
    let g := f ∘ Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩
    have hsp (h : Fin n → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ) : List.ofFn h =
        (List.ofFn h).take i ++ [h ⟨i, by omega⟩, h ⟨i + 1, hi⟩] ++ (List.ofFn h).drop (i + 2) := by
      have ht : (List.ofFn h).take (i + 2) =
          (List.ofFn h).take i ++ [h ⟨i, by omega⟩, h ⟨i + 1, hi⟩] := by
        rw [List.take_succ_eq_append_getElem (i := i + 1) (by simp; omega),
          List.take_succ_eq_append_getElem (i := i) (by simp; omega), List.append_assoc]; simp
      conv_lhs => rw [← List.take_append_drop (i + 2) (List.ofFn h), ht]
    have hsw {k : ℕ} (h1 : k ≠ i) (h2 : k ≠ i + 1) (hk : k < n) : f ⟨k, hk⟩ = g ⟨k, hk⟩ :=
      congrArg f (Equiv.swap_apply_of_ne_of_ne (Fin.ext_iff.not.mpr h1)
        (Fin.ext_iff.not.mpr h2)).symm
    have htake : (List.ofFn f).take i = (List.ofFn g).take i := List.ext_get (by simp) fun k hk _ ↦
      by simp only [List.length_take, List.length_ofFn] at hk
         simpa [List.getElem_take, List.getElem_ofFn] using hsw (by omega) (by omega) (by omega)
    have hdrop : (List.ofFn f).drop (i + 2) = (List.ofFn g).drop (i + 2) :=
      List.ext_get (by simp) fun k hk _ ↦ by
        simp only [List.length_drop, List.length_ofFn] at hk
        simpa [List.getElem_drop, List.getElem_ofFn] using hsw (by omega) (by omega) (by omega)
    rw [evalGenWord_def, evalGenWord_def]; change (List.ofFn f).prod = (List.ofFn g).prod
    rw [hsp f, hsp g]; simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      show g ⟨i, by omega⟩ = f ⟨i + 1, hi⟩ by simp [g],
      show g ⟨i + 1, hi⟩ = f ⟨i, by omega⟩ by simp [g], htake, hdrop,
      show f ⟨i, by omega⟩ * f ⟨i + 1, hi⟩ = f ⟨i + 1, hi⟩ * f ⟨i, by omega⟩ by
        simpa [f, homSiteGen_def] using (commute_siteGen_of_dist_gt_one (fun _ ↦ 1) hdist).eq]

/-! ### 2. Poset word labeling of diagrams and reduction from multiset tableaux to SYTs -/
/-- Diagonal generator label `(c.2 - c.1).toNat % (N + 1)` assigned to cell `c : ℤ × ℤ`. -/
def cellGenLabel (N : ℕ) (c : ℤ × ℤ) : Fin (N + 1) :=
  ⟨(c.2 - c.1).toNat % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
lemma cellGenLabel_def (N : ℕ) (c : ℤ × ℤ) :
    cellGenLabel N c = ⟨(c.2 - c.1).toNat % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩ := by rfl
/-- On any cell `c ∈ infiniteStrip (N + 1)`, `cellGenLabel N c` has integer value `c.2 - c.1`. -/
@[simp] theorem cellGenLabel_val_of_mem_infiniteStrip {N : ℕ} {c : ℤ × ℤ}
    (hc : c ∈ infiniteStrip (N + 1)) : ((cellGenLabel N c).val : ℤ) = c.2 - c.1 := by
  simp only [mem_infiniteStrip] at hc
  simp only [cellGenLabel, Nat.mod_eq_of_lt (show (c.2 - c.1).toNat < N + 1 by omega)]; omega
/-- Any two cells in `infiniteStrip (N + 1)` with label distance `≤ 1` are comparable. -/
theorem comparable_of_abs_sub_le_one {N : ℕ} {c d : ℤ × ℤ} (hc : c ∈ infiniteStrip (N + 1))
    (hd : d ∈ infiniteStrip (N + 1))
    (hdist : |(cellGenLabel N c : ℤ) - (cellGenLabel N d : ℤ)| ≤ 1) : c ≤ d ∨ d ≤ c := by
  rw [cellGenLabel_val_of_mem_infiniteStrip hc, cellGenLabel_val_of_mem_infiniteStrip hd, abs_le]
    at hdist
  rcases le_or_gt c.1 d.1 with h1 | h1 <;> rcases le_or_gt c.2 d.2 with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  all_goals exact Or.inr ⟨by omega, by omega⟩
/-- Generator word associated to `ℓ : MultisetTableau D n`: `ℓ 0` acts first (rightmost factor). -/
def wordOfMultisetTableau (N : ℕ) {D : Diagram} {n : ℕ} (ℓ : MultisetTableau D n) : GenWord N n :=
  fun i ↦ cellGenLabel N (ℓ.1 i.rev).1
lemma wordOfMultisetTableau_def (N : ℕ) {D : Diagram} {n : ℕ} (ℓ : MultisetTableau D n) :
    wordOfMultisetTableau N ℓ = fun i ↦ cellGenLabel N (ℓ.1 i.rev).1 := by rfl
@[simp] theorem wordOfMultisetTableau_apply (N : ℕ) {D : Diagram} {n : ℕ}
    (ℓ : MultisetTableau D n) (i : Fin n) :
    wordOfMultisetTableau N ℓ i = cellGenLabel N (ℓ.1 i.rev).1 := by rfl
/-- Converting a standard Young tableau `T : SYT D` into `MultisetTableau D D.card`. -/
def sytToMultisetTableau {D : Diagram} (T : SYT D) : MultisetTableau D D.card :=
  ⟨fun i ↦ T.1.symm i, isOrderCompatibleLabeling_iff_not_gt.mpr ⟨T.1.symm.surjective,
    fun _ _ hij hlt ↦ absurd hij (not_lt_of_ge (by simpa using T.2 hlt.le))⟩⟩
@[simp] theorem sytToMultisetTableau_apply {D : Diagram} (T : SYT D) (i : Fin D.card) :
    (sytToMultisetTableau T).1 i = T.1.symm i := by rfl
/-- Generator word induced by a standard Young tableau `T : SYT D`. -/
abbrev wordOfSYT (N : ℕ) {D : Diagram} (T : SYT D) : GenWord N D.card :=
  wordOfMultisetTableau N (sytToMultisetTableau T)
private lemma wordEquiv_of_syt_aux {N : ℕ} {D : Diagram} (hD : ↑D ⊆ infiniteStrip (N + 1)) :
    ∀ k : ℕ, ∀ T₁ T₂ : SYT D,
      (univ.filter fun p : ↥D × ↥D ↦ T₁.1 p.1 < T₁.1 p.2 ∧ T₂.1 p.2 < T₂.1 p.1).card = k →
      WordEquiv (wordOfSYT N T₁) (wordOfSYT N T₂) := by
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    intro T₁ T₂ hk
    by_cases hinv : ∃ j : ℕ, ∃ hj : j + 1 < D.card,
        T₂.1 (T₁.1.symm ⟨j + 1, hj⟩) < T₂.1 (T₁.1.symm ⟨j, Nat.lt_of_succ_lt hj⟩)
    · obtain ⟨j, hj, hlt⟩ := hinv
      let i₁ : Fin D.card := ⟨j, Nat.lt_of_succ_lt hj⟩; let i₂ : Fin D.card := ⟨j + 1, hj⟩
      let c₁ := T₁.1.symm i₁; let c₂ := T₁.1.symm i₂
      have hn1 : ¬ c₁ ≤ c₂ := fun h ↦ not_le_of_gt hlt (T₂.2 h)
      have hn2 : ¬ c₂ ≤ c₁ := fun h ↦ not_lt_of_ge (T₁.2 h) (by simp [c₁, c₂, i₁, i₂, Fin.lt_def])
      have hdist : 1 < |(cellGenLabel N c₁.1 : ℤ) - (cellGenLabel N c₂.1 : ℤ)| := by
        by_contra! hle; exact (comparable_of_abs_sub_le_one (hD c₁.2) (hD c₂.2) hle).elim hn1 hn2
      have hsw (x y : Fin D.card) (hxy : x ≤ y)
          (h : Equiv.swap i₁ i₂ y < Equiv.swap i₁ i₂ x) : x = i₁ ∧ y = i₂ := by
        simp only [Equiv.swap_apply_def, Fin.lt_def, Fin.le_def] at hxy h
        split_ifs at h <;> simp only [Fin.ext_iff, i₁, i₂] at * <;> omega
      let T₁' : SYT D := ⟨T₁.1.trans (Equiv.swap i₁ i₂), fun a b hab ↦ by
        by_contra! hb; obtain ⟨ha1, hb2⟩ := hsw (T₁.1 a) (T₁.1 b) (T₁.2 hab) hb
        rw [T₁.1.eq_symm_apply.mpr ha1, T₁.1.eq_symm_apply.mpr hb2] at hab; exact hn1 hab⟩
      let m := D.card - 1 - (j + 1); have hm1 : m + 1 < D.card := by omega
      let r₁ : Fin D.card := ⟨m, Nat.lt_of_succ_lt hm1⟩; let r₂ : Fin D.card := ⟨m + 1, hm1⟩
      have hr1 : r₁.rev = i₂ := Fin.ext (by simp [Fin.rev, m, r₁, i₂]; omega)
      have hr2 : r₂.rev = i₁ := Fin.ext (by simp [Fin.rev, m, r₂, i₁]; omega)
      have hswap : WordAdjSwap (wordOfSYT N T₁) (wordOfSYT N T₁') := ⟨m, hm1,
        by simpa [wordOfSYT, r₁, r₂, hr1, hr2, abs_sub_comm] using hdist, by
        ext p; simp only [wordOfSYT, wordOfMultisetTableau_apply, sytToMultisetTableau_apply,
          Function.comp_apply, T₁', Equiv.symm_trans_apply, Equiv.symm_swap]
        refine congrArg (fun z : Fin D.card ↦ (cellGenLabel N (T₁.1.symm z).1).val) ?_
        by_cases h1 : p = r₁; · subst h1; simp [r₁, r₂, hr1, hr2]
        · by_cases h2 : p = r₂; · subst h2; simp [r₁, r₂, hr1, hr2]
          · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ h2 (Fin.rev_inj.mp (h.trans hr2.symm)))
              (fun h ↦ h1 (Fin.rev_inj.mp (h.trans hr1.symm))), Equiv.swap_apply_of_ne_of_ne h1 h2]⟩
      let S₁ := univ.filter fun p : ↥D × ↥D ↦ T₁.1 p.1 < T₁.1 p.2 ∧ T₂.1 p.2 < T₂.1 p.1
      let S₁' := univ.filter fun p : ↥D × ↥D ↦ T₁'.1 p.1 < T₁'.1 p.2 ∧ T₂.1 p.2 < T₂.1 p.1
      have hsub : S₁' ⊂ S₁ := Finset.ssubset_iff_subset_ne.mpr ⟨fun ⟨a, b⟩ hab ↦ by
        simp only [S₁', S₁, mem_filter, mem_univ, true_and] at hab ⊢; refine ⟨?_, hab.2⟩
        by_contra! hle; obtain ⟨hb1, ha2⟩ := hsw (T₁.1 b) (T₁.1 a) hle hab.1
        rw [T₁.1.eq_symm_apply.mpr hb1, T₁.1.eq_symm_apply.mpr ha2] at hab
        exact lt_asymm hab.2 hlt,
        fun heq ↦ by
          have hm : (c₁, c₂) ∈ S₁ := mem_filter.mpr ⟨mem_univ _, by simp [c₁, c₂, i₁, i₂], hlt⟩
          rw [← heq] at hm; exact absurd (by simpa [S₁', T₁', c₁, c₂] using
            (mem_filter.mp hm).2.1 : i₂ < i₁) (by simp [i₁, i₂, Fin.lt_def])⟩
      exact (Relation.ReflTransGen.single hswap).trans
        (ih S₁'.card (hk ▸ card_lt_card hsub) _ _ rfl)
    · push Not at hinv; let f := T₁.1.symm.trans T₂.1
      have hmono : Monotone f := fun a b hab ↦ by
        obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d := ⟨b.val - a.val, by omega⟩
        induction d generalizing a with
        | zero => exact (Fin.ext (by omega) : a = b) ▸ le_rfl
        | succ d ihd =>
          have ha1 : a.val + 1 < D.card := by omega
          exact (hinv a.val ha1).trans
            (ihd ⟨a.val + 1, ha1⟩ (by simp [Fin.le_def]; omega) (by simp; omega))
      have hsm : StrictMono f :=
        fun _ _ h ↦ lt_of_le_of_ne (hmono h.le) fun h' ↦ h.ne (f.injective h')
      have h_id (g : Fin D.card ≃ Fin D.card) (hg : StrictMono g) (i : Fin D.card) :
          i.val ≤ (g i).val := by
        obtain ⟨q, _⟩ := i; induction q with | zero => exact Nat.zero_le _ | succ q ih =>
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
            (hg (Fin.lt_def.mpr (Nat.lt_succ_self q))))
      have hsm_s : StrictMono f.symm := fun _ _ h ↦ by
        by_contra! hle; exact absurd (hsm.monotone hle) (not_le_of_gt (by simpa using h))
      obtain rfl : T₁ = T₂ := Subtype.ext (Equiv.ext fun c ↦ by
        have hid : f = Equiv.refl _ := Equiv.ext fun i ↦ le_antisymm
          (Fin.le_def.mpr (by simpa using h_id f.symm hsm_s (f i))) (Fin.le_def.mpr (h_id f hsm i))
        simpa [f] using (congrArg (fun g : Fin D.card ≃ Fin D.card ↦ g (T₁.1 c)) hid).symm)
      exact .refl
/-- Any two standard Young tableaux of `D ⊆ Z_{N+1}` induce commutation-equivalent words. -/
theorem wordEquiv_of_syt {N : ℕ} {D : Diagram} (hD : ↑D ⊆ infiniteStrip (N + 1)) (T₁ T₂ : SYT D) :
    WordEquiv (wordOfSYT N T₁) (wordOfSYT N T₂) := wordEquiv_of_syt_aux hD _ T₁ T₂ rfl
/-- Any two standard Young tableaux of `D ⊆ Z_{N+1}` evaluate to the same matrix. -/
theorem evalGenWord_syt_eq {N : ℕ} {D : Diagram} (hD : ↑D ⊆ infiniteStrip (N + 1)) (T₁ T₂ : SYT D) :
    evalGenWord (wordOfSYT N T₁) = evalGenWord (wordOfSYT N T₂) :=
  evalGenWord_eq_of_wordEquiv (wordEquiv_of_syt hD T₁ T₂)
private lemma prod_homSiteGen_dup {N : ℕ} (a mid b : List (Fin (N + 1))) (c : Fin (N + 1))
    (h : ∀ x ∈ mid, 1 < |(c : ℤ) - (x : ℤ)|) :
    ((a ++ c :: mid ++ c :: b).map (homSiteGen N)).prod =
      (-1 : ℝ) • ((a ++ mid ++ c :: b).map (homSiteGen N)).prod := by
  have hcomm (xs : List (Fin (N + 1))) (hx : ∀ x ∈ xs, 1 < |(c : ℤ) - (x : ℤ)|) :
      homSiteGen N c * (xs.map (homSiteGen N)).prod =
        (xs.map (homSiteGen N)).prod * homSiteGen N c := by
    induction xs with | nil => simp | cons x xs' ih =>
      have hc : homSiteGen N c * homSiteGen N x = homSiteGen N x * homSiteGen N c := by
        simpa [homSiteGen_def] using
          (commute_siteGen_of_dist_gt_one (fun _ ↦ 1) (hx x (by simp))).eq
      simp only [List.map_cons, List.prod_cons, ← mul_assoc, hc]
      rw [mul_assoc, ih fun y hy ↦ hx y (by simp [hy]), mul_assoc]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, mul_assoc]
  rw [← mul_assoc (homSiteGen N c) (List.map (homSiteGen N) mid).prod _,
    hcomm mid h, mul_assoc (List.map (homSiteGen N) mid).prod (homSiteGen N c) _,
    ← mul_assoc (homSiteGen N c) (homSiteGen N c) _, homSiteGen_sq]; simp
private lemma evalGenWord_drop_repeat {N : ℕ} {D : Diagram} (hD : ↑D ⊆ infiniteStrip (N + 1))
    {n : ℕ} (hn : D.card < n) (ℓ : MultisetTableau D n) :
    ∃ ℓ' : MultisetTableau D (n - 1), evalGenWord (wordOfMultisetTableau N ℓ) =
        (-1 : ℝ) • evalGenWord (wordOfMultisetTableau N ℓ') := by
  classical
  obtain ⟨a₀, b₀, heq₀, hne₀⟩ := Function.not_injective_iff.mp fun hinj ↦ by
    have := Fintype.card_le_of_injective ℓ.1 hinj; rw [Fintype.card_fin, Fintype.card_coe] at this
    omega
  let pairs := univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ ℓ.1 p.1 = ℓ.1 p.2
  obtain ⟨⟨i, j⟩, hij_mem, hij_min⟩ := pairs.exists_min_image (fun p ↦ p.2.val - p.1.val)
    ((lt_or_gt_of_ne hne₀).elim (fun h ↦ ⟨(a₀, b₀), mem_filter.mpr ⟨mem_univ _, h, heq₀⟩⟩)
      fun h ↦ ⟨(b₀, a₀), mem_filter.mpr ⟨mem_univ _, h, heq₀.symm⟩⟩)
  obtain ⟨_, hij, heq⟩ := mem_filter.mp hij_mem
  have hcomm_mid (k : Fin n) (hik : i < k) (hkj : k < j) :
      1 < |(cellGenLabel N (ℓ.1 j).1 : ℤ) - (cellGenLabel N (ℓ.1 k).1 : ℤ)| := by
    by_contra! hle
    have hno (hkeq : ℓ.1 k = ℓ.1 j) : False := by
      have hle' := hij_min (k, j) (mem_filter.mpr ⟨mem_univ _, hkj, hkeq⟩)
      dsimp at hle'; have : i.val < k.val := hik; have : k.val < j.val := hkj; omega
    rcases comparable_of_abs_sub_le_one (hD (ℓ.1 j).2) (hD (ℓ.1 k).2) hle with h | h <;>
      rcases eq_or_lt_of_le h with h' | hlt
    exacts [hno (Subtype.ext h'.symm), ℓ.2.not_gt hkj hlt, hno (Subtype.ext h'),
      ℓ.2.not_gt hik (heq ▸ hlt)]
  have hij_lt : i.val < j.val := hij; have hj_lt : j.val < n := j.isLt
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  let ℓ' : MultisetTableau D m := ⟨ℓ.1 ∘ j.succAbove, isOrderCompatibleLabeling_iff_not_gt.mpr
    ⟨fun c ↦ by
        obtain ⟨k, rfl⟩ := ℓ.2.surjective c; by_cases hkj : k = j
        · exact ⟨⟨i.val, by omega⟩, by simp [Fin.succAbove_of_castSucc_lt _ _
            (Fin.lt_def.mpr hij_lt : (⟨i.val, by omega⟩ : Fin m).castSucc < j), hkj, heq]⟩
        · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hkj; exact ⟨t, by simp [ht]⟩,
      fun _ _ hab ↦ ℓ.2.not_gt (j.strictMono_succAbove hab)⟩⟩
  refine ⟨ℓ', ?_⟩; let w := wordOfMultisetTableau N ℓ; let w' := wordOfMultisetTableau N ℓ'
  let p := j.rev.val; let q := i.rev.val; let L := List.ofFn w; let L' := List.ofFn w'
  have hpv : p = m - j.val := by simp [p]
  have hqv : q = m - i.val := by simp [q]
  have hpq : p < q := Fin.rev_lt_rev.mpr hij; have hqn : q < m + 1 := i.rev.isLt
  let c := cellGenLabel N (ℓ.1 j).1; let a := L.take p
  let mid := (L.drop (p + 1)).take (q - p - 1); let b := L.drop (q + 1)
  have hwp : L[p]'(by simp [L]; omega) = c := by
    simp only [L, List.getElem_ofFn, w, wordOfMultisetTableau_apply]
    exact congrArg (fun x ↦ cellGenLabel N (ℓ.1 x).1) (Fin.ext (by simp [Fin.rev, hpv]; omega))
  have hwq : L[q]'(by simp [L]; omega) = c := by
    simp only [L, List.getElem_ofFn, w, wordOfMultisetTableau_apply]
    rw [show (⟨q, hqn⟩ : Fin (m + 1)).rev = i from Fin.ext (by simp [Fin.rev, hqv]; omega), heq]
  have hd_sp : L.drop (p + 1) = mid ++ c :: b := by
    have hdl : q - p - 1 < (L.drop (p + 1)).length := by simp [L]; omega
    have hdr : (L.drop (p + 1))[q - p - 1] = c := by simp [← hwq]; congr 1; omega
    have h1 : (L.drop (p + 1)).take (q - p - 1 + 1) = mid ++ [c] := by
      rw [List.take_succ_eq_append_getElem hdl, hdr]
    conv_lhs => rw [← List.take_append_drop (q - p - 1 + 1) (L.drop (p + 1)), h1, List.append_assoc,
      List.singleton_append, List.drop_drop, show p + 1 + (q - p - 1 + 1) = q + 1 by omega]
  have hL_sp : L = a ++ c :: mid ++ c :: b := by
    have h1 : L.take (p + 1) = a ++ [c] := by
      rw [List.take_succ_eq_append_getElem (by simp [L]; omega), hwp]
    rw [← List.take_append_drop (p + 1) L, h1, hd_sp]; simp [List.append_assoc]
  have hL'_eq : L' = a ++ mid ++ c :: b := by
    rw [List.append_assoc, ← hd_sp]
    refine List.ext_get (by simp [L', a, L, Nat.min_eq_left (by omega : p ≤ m + 1)]; omega)
      fun t ht1 _ ↦ ?_
    simp only [L', List.length_ofFn] at ht1; simp only [List.get_eq_getElem]
    have ham : a.length = p := by simp [a, L]; omega
    by_cases htp : t < p
    · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_ofFn,
        List.getElem_ofFn]; simp only [w', w, wordOfMultisetTableau_apply]
      exact congrArg (fun x ↦ cellGenLabel N (ℓ.1 x).1) (by
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [Fin.rev]; omega))]
        ext; simp [Fin.rev]; omega)
    · rw [List.getElem_append_right (by omega), List.getElem_drop, List.getElem_ofFn,
        List.getElem_ofFn]; simp only [w', w, wordOfMultisetTableau_apply]
      exact congrArg (fun x ↦ cellGenLabel N (ℓ.1 x).1) (by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [Fin.rev]; omega))]
        ext; simp [Fin.rev]; omega)
  have hmid : ∀ x ∈ mid, 1 < |(c : ℤ) - (x : ℤ)| := fun x hx ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
    have htm : t < q - p - 1 := by
      simp only [mid, List.length_take, List.length_drop, L, List.length_ofFn] at ht; omega
    rw [show mid[t]'ht = L[p + 1 + t]'(by simp [L]; omega) by
      simp [mid, List.getElem_take, List.getElem_drop]]
    simp only [L, List.getElem_ofFn, w, wordOfMultisetTableau_apply]
    exact hcomm_mid (⟨p + 1 + t, by omega⟩ : Fin (m + 1)).rev
      (Fin.lt_def.mpr (by simp [Fin.rev]; omega)) (Fin.lt_def.mpr (by simp [Fin.rev]; omega))
  have hw_eval (s : ℕ) (g : Fin s → Fin (N + 1)) :
      evalGenWord g = ((List.ofFn g).map (homSiteGen N)).prod := by
    simp [evalGenWord_def, List.map_ofFn, Function.comp_def]
  rw [hw_eval (m + 1) w, hw_eval m w', show List.ofFn w = L from rfl,
    show List.ofFn w' = L' from rfl, hL_sp, hL'_eq]; exact prod_homSiteGen_dup a mid b c hmid
/-- Every multiset tableau `ℓ : MultisetTableau D n` of `D ⊆ Z_{N+1}` evaluates to `(-1)^{n - |D|}`
times the matrix evaluation of any standard Young tableau `T : SYT D`. -/
theorem evalGenWord_wordOfMultisetTableau_eq_syt {N : ℕ} {D : Diagram}
    (hD : ↑D ⊆ infiniteStrip (N + 1)) {n : ℕ} (ℓ : MultisetTableau D n) (T : SYT D) :
    evalGenWord (wordOfMultisetTableau N ℓ) =
      ((-1 : ℝ) ^ (n - D.card)) • evalGenWord (wordOfSYT N T) := by
  have hle : D.card ≤ n := by simpa using Fintype.card_le_of_surjective ℓ.1 ℓ.2.surjective
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = D.card + k := ⟨n - D.card, by omega⟩
  induction k generalizing n with
  | zero =>
    obtain rfl : n = D.card := by omega
    simp only [Nat.sub_self, pow_zero, one_smul]
    let e := multisetTableauCardEquivLinearExtension D ℓ
    let T' : SYT D := (sytEquivLinearExtension D).symm e
    have hweq : wordOfMultisetTableau N ℓ = wordOfSYT N T' := by
      ext i; simp only [wordOfMultisetTableau_apply, wordOfSYT, sytToMultisetTableau_apply]; congr 2
      have he1 : (e.1 (finCongr (Fintype.card_coe D).symm i.rev)).1 = (ℓ.1 i.rev).1 := by simp [e]
      have he2 := congrArg (fun x ↦ (x.1 (finCongr (Fintype.card_coe D).symm i.rev)).1)
        (Equiv.apply_symm_apply (sytEquivLinearExtension D) e)
      rw [coe_sytEquivLinearExtension_apply, show finCongr (Fintype.card_coe D)
        (finCongr (Fintype.card_coe D).symm i.rev) = i.rev from by simp] at he2
      rw [← he1, ← he2]
    rw [hweq]; exact evalGenWord_syt_eq hD T' T
  | succ k ih =>
    obtain ⟨ℓ', hℓ'⟩ := evalGenWord_drop_repeat hD (by omega) ℓ
    rw [hℓ', ih ℓ' (by omega) (by omega), smul_smul,
      show n - D.card = (n - 1 - D.card) + 1 by omega, pow_succ]; congr 1; ring

/-! ### 3. Open-boundary neighborhoods, active site sets, and configuration pair sets -/
/-- Lattice sites in `Fin N` touched by generator `k : Fin (N + 1)`. -/
def moveSites (N : ℕ) (k : Fin (N + 1)) : Finset (Fin N) :=
  univ.filter fun r : Fin N ↦ r.val = k.val ∨ r.val + 1 = k.val
@[simp] theorem mem_moveSites {N : ℕ} {k : Fin (N + 1)} {r : Fin N} :
    r ∈ moveSites N k ↔ r.val = k.val ∨ r.val + 1 = k.val := by simp [moveSites]
/-- Reverse transition `k` is enabled at `η` if some `u` steps via `k` to `η`. -/
def IsRevMoveEnabled {N : ℕ} (k : Fin (N + 1)) (η : Config N) : Prop :=
  ∃ u : Config N, IsTASEPStep k u η
lemma isRevMoveEnabled_def {N : ℕ} (k : Fin (N + 1)) (η : Config N) :
    IsRevMoveEnabled k η = ∃ u : Config N, IsTASEPStep k u η := by rfl
/-- Decidability of reverse transition enabledness `IsRevMoveEnabled k η`. -/
instance instDecidableIsRevMoveEnabled {N : ℕ} (k : Fin (N + 1)) (η : Config N) :
    Decidable (IsRevMoveEnabled k η) :=
  decidable_of_iff (∃ u : Config N, IsTASEPStep k u η) (by rw [isRevMoveEnabled_def])
private lemma isTASEPStep_iff_sitewise {N : ℕ} (k : Fin (N + 1)) (x y : Config N) :
    IsTASEPStep k x y ↔ 0 < N ∧ ∀ r : Fin N, (r.val = k.val → x r = 0 ∧ y r = 1) ∧
      (r.val + 1 = k.val → x r = 1 ∧ y r = 0) ∧
      (r.val ≠ k.val → r.val + 1 ≠ k.val → y r = x r) := by
  by_cases hN : 0 < N; swap
  · obtain rfl : N = 0 := by omega
    simp [Fin.eq_zero k, not_isTASEPStep_zero]
  refine ⟨fun h ↦ ⟨hN, fun r ↦ ?_⟩, fun ⟨_, hr⟩ ↦ ?_⟩
  · rcases eq_or_ne k.val 0 with hk0 | hk0
    · obtain rfl : k = 0 := Fin.ext hk0; obtain ⟨hx, hy, hr⟩ := (isTASEPStep_zero_iff hN x y).mp h
      exact ⟨fun e ↦ (Fin.ext e : r = ⟨0, hN⟩) ▸ ⟨hx, hy⟩, fun e ↦ by simp at e, fun e _ ↦ hr r e⟩
    · by_cases hkN : k.val < N
      · obtain ⟨hx1, hx2, hy1, hy2, hr⟩ :=
          (isTASEPStep_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hkN x y).mp h
        exact ⟨fun e ↦ (Fin.ext e : r = ⟨k.val, hkN⟩) ▸ ⟨hx2, hy2⟩,
          fun e ↦ (Fin.ext (by dsimp; omega) : r = ⟨k.val - 1, by omega⟩) ▸ ⟨hx1, hy1⟩,
          fun h1 h2 ↦ hr r (by omega) h1⟩
      · obtain rfl : k = Fin.last N := Fin.ext (by simp; omega)
        obtain ⟨hx, hy, hr⟩ := (isTASEPStep_last_iff hN x y).mp h
        exact ⟨fun e ↦ by simp at e; omega, fun e ↦ (Fin.ext (by dsimp; simp at e; omega) :
          r = ⟨N - 1, by omega⟩) ▸ ⟨hx, hy⟩, fun _ h2 ↦ hr r (by simp at h2; omega)⟩
  · rw [isTASEPStep_def]; refine ⟨hN, ?_⟩; split_ifs with hk0 hkN
    · have h0 := (hr ⟨0, hN⟩).1 hk0.symm
      exact ⟨h0.1, h0.2, fun r h0r ↦ (hr r).2.2 (hk0 ▸ h0r) (by simp [hk0])⟩
    · have a := (hr ⟨k.val - 1, by omega⟩).2.1 (by dsimp; omega)
      have b := (hr ⟨k.val, hkN⟩).1 rfl
      exact ⟨a.1, b.1, a.2, b.2, fun r h1 h2 ↦ (hr r).2.2 h2 (by omega)⟩
    · have a := (hr ⟨N - 1, by omega⟩).2.1 (by dsimp; omega)
      exact ⟨a.1, a.2, fun r hrN ↦ (hr r).2.2 (by omega) (by omega)⟩
private lemma isTASEPEnabled_iff_sitewise {N : ℕ} (k : Fin (N + 1)) (x : Config N) :
    IsTASEPEnabled k x ↔ 0 < N ∧ ∀ r : Fin N,
      (r.val = k.val → x r = 0) ∧ (r.val + 1 = k.val → x r = 1) := by
  rw [isTASEPEnabled_def]; by_cases hN : 0 < N
  · refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨_, hx⟩ ↦ ⟨fun r ↦
      if r.val = k.val then 1 else if r.val + 1 = k.val then 0 else x r,
      (isTASEPStep_iff_sitewise k _ _).mpr ⟨hN, fun r ↦ ⟨fun e ↦ ⟨(hx r).1 e, by simp [e]⟩,
        fun e ↦ ⟨(hx r).2 e, by simp [show r.val ≠ k.val by omega, e]⟩,
        fun h1 h2 ↦ by simp [h1, h2]⟩⟩⟩⟩
    obtain ⟨_, hr⟩ := (isTASEPStep_iff_sitewise k x y).mp hy
    exact ⟨hN, fun r ↦ ⟨fun e ↦ ((hr r).1 e).1, fun e ↦ ((hr r).2.1 e).1⟩⟩
  · obtain rfl : N = 0 := by omega
    simp [Fin.eq_zero k, not_isTASEPStep_zero]
/-- Pointwise characterization of `IsRevMoveEnabled k η`. -/
theorem isRevMoveEnabled_iff_forall {N : ℕ} (k : Fin (N + 1)) (η : Config N) :
    IsRevMoveEnabled k η ↔ 0 < N ∧ ∀ r : Fin N,
      (r.val = k.val → η r = 1) ∧ (r.val + 1 = k.val → η r = 0) := by
  by_cases hN : 0 < N
  · refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨_, hr⟩ ↦ ⟨fun r ↦
      if r.val = k.val then 0 else if r.val + 1 = k.val then 1 else η r,
      (isTASEPStep_iff_sitewise k _ _).mpr ⟨hN, fun r ↦ ⟨fun e ↦ ⟨by simp [e], (hr r).1 e⟩,
        fun e ↦ ⟨by simp [show r.val ≠ k.val by omega, e], (hr r).2 e⟩,
        fun h1 h2 ↦ by simp [h1, h2]⟩⟩⟩⟩
    obtain ⟨_, hr⟩ := (isTASEPStep_iff_sitewise k u η).mp hu
    exact ⟨hN, fun r ↦ ⟨fun e ↦ ((hr r).1 e).2, fun e ↦ ((hr r).2.1 e).2⟩⟩
  · obtain rfl : N = 0 := by omega
    simp [IsRevMoveEnabled, Fin.eq_zero k, not_isTASEPStep_zero]
@[simp] theorem isRevMoveEnabled_zero_iff {N : ℕ} (hN : 0 < N) (η : Config N) :
    IsRevMoveEnabled 0 η ↔ η ⟨0, hN⟩ = 1 := by
  rw [isRevMoveEnabled_iff_forall]
  exact ⟨fun ⟨_, h⟩ ↦ (h ⟨0, hN⟩).1 rfl, fun hx ↦ ⟨hN, fun r ↦
    ⟨fun hr ↦ (Fin.ext hr : r = ⟨0, hN⟩) ▸ hx, fun hr ↦ absurd hr (by simp)⟩⟩⟩
/-- Bulk reverse move `k` (`0 < k < N`) is enabled at `η` iff site `k - 1` is empty and site
`k` is occupied. -/
theorem isRevMoveEnabled_of_pos_of_lt {N : ℕ} {k : Fin (N + 1)} (hk0 : 0 < k.val)
    (hkN : k.val < N) (η : Config N) :
    IsRevMoveEnabled k η ↔ η ⟨k.val - 1, by omega⟩ = 0 ∧ η ⟨k.val, hkN⟩ = 1 := by
  rw [isRevMoveEnabled_iff_forall]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨(h ⟨k.val - 1, by omega⟩).2 (by dsimp; omega), (h ⟨k.val, hkN⟩).1 rfl⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by omega, fun r ↦ ⟨fun hr ↦ (Fin.ext hr : r = ⟨k.val, hkN⟩) ▸ h2,
      fun hr ↦ (Fin.ext (by dsimp; omega) : r = ⟨k.val - 1, by omega⟩) ▸ h1⟩⟩⟩
@[simp] theorem isRevMoveEnabled_last_iff {N : ℕ} (hN : 0 < N) (η : Config N) :
    IsRevMoveEnabled (Fin.last N) η ↔ η ⟨N - 1, by omega⟩ = 0 := by
  rw [isRevMoveEnabled_iff_forall]
  exact ⟨fun ⟨_, h⟩ ↦ (h ⟨N - 1, by omega⟩).2 (by simp; omega), fun hx ↦ ⟨hN, fun r ↦
    ⟨fun hr ↦ absurd hr (by have := r.isLt; simp; omega),
      fun hr ↦ (Fin.ext (by dsimp; simp at hr; omega) : r = ⟨N - 1, by omega⟩) ▸ hx⟩⟩⟩
/-- Simultaneous application of a set `S` of reverse moves to configuration `η`. -/
def applyReverseMoves (N : ℕ) (S : Finset (Fin (N + 1))) (η : Config N) : Config N := fun r ↦
  if ∃ k ∈ S, r.val = k.val then 0 else if ∃ k ∈ S, r.val + 1 = k.val then 1 else η r
lemma applyReverseMoves_def (N : ℕ) (S : Finset (Fin (N + 1))) (η : Config N) :
    applyReverseMoves N S η = fun r ↦
      if ∃ k ∈ S, r.val = k.val then 0 else if ∃ k ∈ S, r.val + 1 = k.val then 1 else η r := by rfl
@[simp] theorem applyReverseMoves_empty (N : ℕ) (η : Config N) :
    applyReverseMoves N ∅ η = η := by ext r; simp [applyReverseMoves]
private lemma revMoveEnabled_dist_gt_one_of_ne {N : ℕ} {η : Config N} {a b : Fin (N + 1)}
    (ha : IsRevMoveEnabled a η) (hb : IsRevMoveEnabled b η) (hne : a ≠ b) :
    1 < |(a.val : ℤ) - (b.val : ℤ)| := by
  by_contra! hle
  rcases (by have := Fin.ext_iff.not.mp hne; rw [abs_le] at hle; omega :
      a.val + 1 = b.val ∨ b.val + 1 = a.val) with e | e
  · have := (((isRevMoveEnabled_iff_forall a η).mp ha).2 ⟨a.val, by omega⟩).1 rfl
    have := (((isRevMoveEnabled_iff_forall b η).mp hb).2 ⟨a.val, by omega⟩).2 e; omega
  · have := (((isRevMoveEnabled_iff_forall b η).mp hb).2 ⟨b.val, by omega⟩).1 rfl
    have := (((isRevMoveEnabled_iff_forall a η).mp ha).2 ⟨b.val, by omega⟩).2 e; omega
private lemma applyReverseMoves_union_of_disj {N : ℕ} {S₁ S₂ : Finset (Fin (N + 1))}
    (h : ∀ a ∈ S₁, ∀ b ∈ S₂, 1 < |(a.val : ℤ) - (b.val : ℤ)|) (η : Config N) :
    applyReverseMoves N (S₁ ∪ S₂) η = applyReverseMoves N S₁ (applyReverseMoves N S₂ η) := by
  funext r; dsimp only [applyReverseMoves]; by_cases h1 : ∃ a ∈ S₁, r.val = a.val
  · obtain ⟨a, ha, ea⟩ := h1
    simp only [(⟨a, mem_union_left _ ha, ea⟩ : ∃ a ∈ S₁ ∪ S₂, r.val = a.val),
      (⟨a, ha, ea⟩ : ∃ a ∈ S₁, r.val = a.val), ↓reduceIte]
  · by_cases h2 : ∃ a ∈ S₁, r.val + 1 = a.val
    · obtain ⟨a, ha, ea⟩ := h2
      have hno : ¬ ∃ b ∈ S₁ ∪ S₂, r.val = b.val := fun ⟨b, hb, eb⟩ ↦
        (mem_union.mp hb).elim (fun hS₁ ↦ h1 ⟨b, hS₁, eb⟩) fun hS₂ ↦ by
          have := lt_abs.mp (h a ha b hS₂); omega
      simp only [hno, h1, (⟨a, mem_union_left _ ha, ea⟩ : ∃ a ∈ S₁ ∪ S₂, r.val + 1 = a.val),
        (⟨a, ha, ea⟩ : ∃ a ∈ S₁, r.val + 1 = a.val), ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte, mem_union]
      have he1 : (∃ k, (k ∈ S₁ ∨ k ∈ S₂) ∧ r.val = k.val) ↔ (∃ k ∈ S₂, r.val = k.val) :=
        ⟨fun ⟨k, hk, ek⟩ ↦ ⟨k, hk.resolve_left fun hk₁ ↦ h1 ⟨k, hk₁, ek⟩, ek⟩,
          fun ⟨k, hk, ek⟩ ↦ ⟨k, Or.inr hk, ek⟩⟩
      have he2 : (∃ k, (k ∈ S₁ ∨ k ∈ S₂) ∧ r.val + 1 = k.val) ↔ (∃ k ∈ S₂, r.val + 1 = k.val) :=
        ⟨fun ⟨k, hk, ek⟩ ↦ ⟨k, hk.resolve_left fun hk₁ ↦ h2 ⟨k, hk₁, ek⟩, ek⟩,
          fun ⟨k, hk, ek⟩ ↦ ⟨k, Or.inr hk, ek⟩⟩
      simp [he1, he2]
private lemma applyReverseMoves_agree_of_disj {N : ℕ} {S : Finset (Fin (N + 1))} {k : Fin (N + 1)}
    {η : Config N} (h : ∀ m ∈ S, 1 < |(m.val : ℤ) - (k.val : ℤ)|)
    {r : Fin N} (hr : r ∈ moveSites N k) : applyReverseMoves N S η r = η r := by
  have hn1 : ¬ ∃ m ∈ S, r.val = m.val := fun ⟨m, hm, em⟩ ↦ by
    have := lt_abs.mp (h m hm); rcases mem_moveSites.mp hr with e1 | e2 <;> omega
  have hn2 : ¬ ∃ m ∈ S, r.val + 1 = m.val := fun ⟨m, hm, em⟩ ↦ by
    have := lt_abs.mp (h m hm); rcases mem_moveSites.mp hr with e1 | e2 <;> omega
  simp [applyReverseMoves, hn1, hn2]
private lemma isRevMoveEnabled_of_agree_moveSites {N : ℕ} {k : Fin (N + 1)} {η₁ η₂ : Config N}
    (hη₁ : IsRevMoveEnabled k η₁) (h : ∀ r ∈ moveSites N k, η₂ r = η₁ r) :
    IsRevMoveEnabled k η₂ := by
  rw [isRevMoveEnabled_iff_forall] at hη₁ ⊢; refine ⟨hη₁.1, fun r ↦ ?_⟩
  by_cases hr : r ∈ moveSites N k; · simpa [h r hr] using hη₁.2 r
  · rw [mem_moveSites, not_or] at hr; exact ⟨fun e ↦ absurd e hr.1, fun e ↦ absurd e hr.2⟩
private lemma applyReverseMoves_singleton_step {N : ℕ} (k : Fin (N + 1)) {η : Config N}
    (hk : IsRevMoveEnabled k η) : IsTASEPStep k (applyReverseMoves N {k} η) η := by
  obtain ⟨hN, hr⟩ := (isRevMoveEnabled_iff_forall k η).mp hk
  refine (isTASEPStep_iff_sitewise k _ _).mpr ⟨hN, fun r ↦ ⟨fun e ↦ ⟨by simp [applyReverseMoves, e],
    (hr r).1 e⟩, fun e ↦ ⟨by simp [applyReverseMoves, show r.val ≠ k.val by omega, e], (hr r).2 e⟩,
    fun h1 h2 ↦ by simp [applyReverseMoves, h1, h2]⟩⟩
private lemma IsTASEPStep.eq_applyReverseMoves {N : ℕ} {k : Fin (N + 1)} {u z : Config N}
    (h : IsTASEPStep k u z) : IsRevMoveEnabled k z ∧ u = applyReverseMoves N {k} z :=
  ⟨⟨u, h⟩, by
    obtain ⟨_, hr₁⟩ := (isTASEPStep_iff_sitewise k u z).mp h
    obtain ⟨_, hr₂⟩ := (isTASEPStep_iff_sitewise k (applyReverseMoves N {k} z) z).mp
      (applyReverseMoves_singleton_step k ⟨u, h⟩)
    funext r; by_cases h1 : r.val = k.val; · rw [((hr₁ r).1 h1).1, ((hr₂ r).1 h1).1]
    · by_cases h2 : r.val + 1 = k.val; · rw [((hr₁ r).2.1 h2).1, ((hr₂ r).2.1 h2).1]
      · rw [← (hr₁ r).2.2 h1 h2, (hr₂ r).2.2 h1 h2]⟩
private lemma revMove_not_both {N : ℕ} {S : Finset (Fin (N + 1))} {η : Config N}
    (hS : ∀ m ∈ S, IsRevMoveEnabled m η) (r : Fin N) :
    ¬ ((∃ m ∈ S, r.val = m.val) ∧ (∃ m ∈ S, r.val + 1 = m.val)) :=
  fun ⟨⟨m₁, hm₁, e1⟩, ⟨m₂, hm₂, e2⟩⟩ ↦ by
    have := (((isRevMoveEnabled_iff_forall m₁ η).mp (hS m₁ hm₁)).2 r).1 e1
    have := (((isRevMoveEnabled_iff_forall m₂ η).mp (hS m₂ hm₂)).2 r).2 e2; omega
/-- Open-boundary forward neighborhood $\mathcal{N}^+(x)$. -/
def forwardNeighborhood {N : ℕ} (x : Config N) : Set (Config N) :=
  {y | ∃ S : Finset (Fin (N + 1)), (∀ k ∈ S, IsRevMoveEnabled k y) ∧ x = applyReverseMoves N S y}
lemma forwardNeighborhood_def {N : ℕ} (x : Config N) : forwardNeighborhood x =
    {y | ∃ S : Finset (Fin (N + 1)), (∀ k ∈ S, IsRevMoveEnabled k y) ∧
      x = applyReverseMoves N S y} := by rfl
/-- Open-boundary reverse neighborhood $\mathcal{N}^-(y)$. -/
def reverseNeighborhood {N : ℕ} (y : Config N) : Set (Config N) :=
  {z | ∃ S : Finset (Fin (N + 1)), (∀ k ∈ S, IsRevMoveEnabled k y) ∧ z = applyReverseMoves N S y}
lemma reverseNeighborhood_def {N : ℕ} (y : Config N) : reverseNeighborhood y =
    {z | ∃ S : Finset (Fin (N + 1)), (∀ k ∈ S, IsRevMoveEnabled k y) ∧
      z = applyReverseMoves N S y} := by rfl
/-- Restricted reverse neighborhood $\mathcal{N}^-(y, I)$. -/
def reverseNeighborhoodOn {N : ℕ} (y : Config N) (I : Finset (Fin N)) : Set (Config N) :=
  {z | ∃ S : Finset (Fin (N + 1)),
    (∀ k ∈ S, IsRevMoveEnabled k y ∧ moveSites N k ⊆ I) ∧ z = applyReverseMoves N S y}
lemma reverseNeighborhoodOn_def {N : ℕ} (y : Config N) (I : Finset (Fin N)) :
    reverseNeighborhoodOn y I = {z | ∃ S : Finset (Fin (N + 1)),
      (∀ k ∈ S, IsRevMoveEnabled k y ∧ moveSites N k ⊆ I) ∧ z = applyReverseMoves N S y} := by rfl
/-- Equivalence between membership in `forwardNeighborhood x` and `reverseNeighborhood y`. -/
theorem mem_forwardNeighborhood_iff_mem_reverseNeighborhood {N : ℕ} (x y : Config N) :
    y ∈ forwardNeighborhood x ↔ x ∈ reverseNeighborhood y := by rfl
/-- Active site set $I_D \subseteq \mathrm{Fin}\, N$ of `D`. -/
def activeSiteSet (N : ℕ) (D : Diagram) : Finset (Fin N) :=
  univ.filter fun i : Fin N ↦
    ∃ d ∈ D, (cellGenLabel N d).val = i.val ∨ (cellGenLabel N d).val = i.val + 1
@[simp] theorem mem_activeSiteSet {N : ℕ} {D : Diagram} {i : Fin N} :
    i ∈ activeSiteSet N D ↔
      ∃ d ∈ D, (cellGenLabel N d).val = i.val ∨ (cellGenLabel N d).val = i.val + 1 := by
  simp [activeSiteSet]
/-- Configuration pair set $A(x, y, I)$. -/
def configPairSet {N : ℕ} (x y : Config N) (I : Finset (Fin N)) : Set (Config N × Config N) :=
  {p | (∀ i ∈ I, p.1 i = x i ∧ p.2 i = y i) ∧ (∀ i ∉ I, p.1 i = p.2 i)}
@[simp] theorem mem_configPairSet {N : ℕ} {x y w q : Config N} {I : Finset (Fin N)} :
    (w, q) ∈ configPairSet x y I ↔ (∀ i ∈ I, w i = x i ∧ q i = y i) ∧ (∀ i ∉ I, w i = q i) := by rfl
/-- Number of reversed moves between arrival `y` and configuration `z`. -/
def revMoveCount {N : ℕ} (z y : Config N) : ℕ :=
  (univ.filter fun i : Fin N ↦ z i = 1 ∧ y i = 0).card +
    if hN : 0 < N then if z ⟨0, hN⟩ = 0 ∧ y ⟨0, hN⟩ = 1 then 1 else 0 else 0
lemma revMoveCount_def {N : ℕ} (z y : Config N) : revMoveCount z y =
    (univ.filter fun i : Fin N ↦ z i = 1 ∧ y i = 0).card +
      if hN : 0 < N then if z ⟨0, hN⟩ = 0 ∧ y ⟨0, hN⟩ = 1 then 1 else 0 else 0 := by rfl
@[simp] theorem revMoveCount_self {N : ℕ} (y : Config N) : revMoveCount y y = 0 := by
  rw [revMoveCount, filter_eq_empty_iff.mpr fun _ _ h ↦ by omega, card_empty, zero_add]
  split_ifs <;> [omega; rfl; rfl]
/-- Distinct reverse-enabled move sets on `η` yield distinct configurations. -/
theorem injOn_applyReverseMoves {N : ℕ} (η : Config N) :
    Set.InjOn (fun S ↦ applyReverseMoves N S η)
      {S : Finset (Fin (N + 1)) | ∀ k ∈ S, IsRevMoveEnabled k η} := by
  intro S₁ hS₁ S₂ hS₂ heq; ext k
  have hchar (S : Finset (Fin (N + 1))) (hS : ∀ m ∈ S, IsRevMoveEnabled m η) :
      k ∈ S ↔ IsRevMoveEnabled k η ∧ ∀ r ∈ moveSites N k, applyReverseMoves N S η r ≠ η r := by
    refine ⟨fun hk ↦ ⟨hS k hk, fun r hr ↦ ?_⟩, fun ⟨hk, hdiff⟩ ↦ ?_⟩
    · have hkr := ((isRevMoveEnabled_iff_forall k η).mp (hS k hk)).2 r
      rcases mem_moveSites.mp hr with e1 | e2
      · rw [show applyReverseMoves N S η r = 0 by
          simp [applyReverseMoves, (⟨k, hk, e1⟩ : ∃ m ∈ S, r.val = m.val)], hkr.1 e1]; decide
      · rw [show applyReverseMoves N S η r = 1 by
          simp [applyReverseMoves, show ¬ ∃ m ∈ S, r.val = m.val from
            fun h ↦ revMove_not_both hS r ⟨h, ⟨k, hk, e2⟩⟩,
            (⟨k, hk, e2⟩ : ∃ m ∈ S, r.val + 1 = m.val)], hkr.2 e2]; decide
    · by_contra hnot; have hN := ((isRevMoveEnabled_iff_forall k η).mp hk).1
      have hdisj : ∀ m ∈ S, 1 < |(m.val : ℤ) - (k.val : ℤ)| := fun m hm ↦
        revMoveEnabled_dist_gt_one_of_ne (hS m hm) hk fun h ↦ hnot (h ▸ hm)
      by_cases hkN : k.val < N
      · exact hdiff ⟨k.val, hkN⟩ (mem_moveSites.mpr (Or.inl rfl))
          (applyReverseMoves_agree_of_disj hdisj (mem_moveSites.mpr (Or.inl rfl)))
      · exact hdiff ⟨N - 1, by omega⟩ (mem_moveSites.mpr (Or.inr (by dsimp; omega)))
          (applyReverseMoves_agree_of_disj hdisj (mem_moveSites.mpr (Or.inr (by dsimp; omega))))
  have heq' : applyReverseMoves N S₁ η = applyReverseMoves N S₂ η := heq
  rw [hchar S₁ hS₁, hchar S₂ hS₂, heq']
/-- For any reverse-enabled move set `S` on `η`, `revMoveCount (applyReverseMoves N S η) η`
equals `S.card`. -/
theorem revMoveCount_applyReverseMoves {N : ℕ} {S : Finset (Fin (N + 1))} {η : Config N}
    (hS : ∀ k ∈ S, IsRevMoveEnabled k η) : revMoveCount (applyReverseMoves N S η) η = S.card := by
  have hz1 (r : Fin N) : (applyReverseMoves N S η r = 1 ∧ η r = 0) ↔ ∃ k ∈ S, r.val + 1 = k.val :=
    ⟨fun ⟨hz, hy⟩ ↦ by dsimp only [applyReverseMoves] at hz; split_ifs at hz with h1 h2 <;>
        [simp at hz; exact h2; (rw [hy] at hz; simp at hz)],
    fun ⟨k, hk, e⟩ ↦ ⟨by simp [applyReverseMoves, show ¬ ∃ m ∈ S, r.val = m.val from
        fun h ↦ revMove_not_both hS r ⟨h, ⟨k, hk, e⟩⟩, (⟨k, hk, e⟩ : ∃ m ∈ S, r.val + 1 = m.val)],
      (((isRevMoveEnabled_iff_forall k η).mp (hS k hk)).2 r).2 e⟩⟩
  have hbij : (univ.filter fun r : Fin N ↦ applyReverseMoves N S η r = 1 ∧ η r = 0).card =
      (S.filter fun k : Fin (N + 1) ↦ 0 < k.val).card := by
    rw [show (univ.filter fun r : Fin N ↦ applyReverseMoves N S η r = 1 ∧ η r = 0) =
      univ.filter fun r : Fin N ↦ ∃ k ∈ S, r.val + 1 = k.val from ext fun r ↦ by simp [hz1 r]]
    refine card_bij (fun r _ ↦ ⟨r.val + 1, by omega⟩) (fun r hr ↦ by
      obtain ⟨k, hk, he⟩ := (mem_filter.mp hr).2
      exact mem_filter.mpr ⟨(Fin.ext he : (⟨r.val + 1, by omega⟩ : Fin (N + 1)) = k) ▸ hk,
        by dsimp; omega⟩) (fun _ _ _ _ heq ↦ Fin.ext (by
        have := congrArg Fin.val heq; dsimp at this; omega))
      fun k hk ↦ by
      obtain ⟨hkS, hkpos⟩ := mem_filter.mp hk
      exact ⟨⟨k.val - 1, by omega⟩,
        mem_filter.mpr ⟨mem_univ _, ⟨k, hkS, by dsimp at hkpos ⊢; omega⟩⟩,
        Fin.ext (by dsimp at hkpos ⊢; omega)⟩
  rw [revMoveCount, hbij]; by_cases hN : 0 < N
  · have h0 : (applyReverseMoves N S η ⟨0, hN⟩ = 0 ∧ η ⟨0, hN⟩ = 1) ↔ 0 ∈ S :=
      ⟨fun ⟨hz, hy⟩ ↦ by
        dsimp only [applyReverseMoves] at hz; split_ifs at hz with h1
        · obtain ⟨k, hk, hk0⟩ := h1; exact (Fin.ext (by simp [hk0.symm]) : k = 0) ▸ hk
        · simp at hz
        · rw [hy] at hz; simp at hz,
      fun h0 ↦ ⟨by
        simp [applyReverseMoves, (⟨0, h0, rfl⟩ : ∃ m ∈ S, (⟨0, hN⟩ : Fin N).val = m.val)],
        (((isRevMoveEnabled_iff_forall 0 η).mp (hS 0 h0)).2 ⟨0, hN⟩).1 rfl⟩⟩
    simp only [hN, ↓reduceDIte, h0]; by_cases h0S : (0 : Fin (N + 1)) ∈ S
    · have hs : S = insert 0 (S.filter fun k : Fin (N + 1) ↦ 0 < k.val) := by
        ext k; simp only [mem_insert, mem_filter]; exact ⟨fun hk ↦ if hk0 : k = 0 then Or.inl hk0
          else Or.inr ⟨hk, Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)⟩,
          fun h ↦ h.elim (fun e ↦ e ▸ h0S) fun ⟨hk, _⟩ ↦ hk⟩
      simpa [h0S] using show (S.filter fun k : Fin (N + 1) ↦ 0 < k.val).card + 1 = S.card by
        conv_rhs => rw [hs, card_insert_of_notMem (by simp)]
    · have hf : S.filter (fun k : Fin (N + 1) ↦ 0 < k.val) = S := filter_true_of_mem
        fun k hk ↦ Nat.pos_of_ne_zero fun hk0 ↦ h0S ((Fin.ext hk0 : k = 0) ▸ hk)
      simpa [h0S] using congrArg card hf
  · simp [hN, eq_empty_of_forall_notMem fun k hk ↦
      absurd ((isRevMoveEnabled_iff_forall k η).mp (hS k hk)).1 hN]

/-! ### 4. Master corner-peeling matrix formula for skew strip diagrams -/
/-- Set of diagonal generator labels of corners of `D`. -/
def cornerGenLabels (N : ℕ) (D : Diagram) : Finset (Fin (N + 1)) :=
  (D.filter fun c ↦ IsCorner D c).image (cellGenLabel N)
@[simp] theorem mem_cornerGenLabels {N : ℕ} {D : Diagram} {k : Fin (N + 1)} :
    k ∈ cornerGenLabels N D ↔ ∃ c ∈ D, IsCorner D c ∧ cellGenLabel N c = k := by
  simp only [cornerGenLabels, mem_image, mem_filter]
  exact ⟨fun ⟨c, ⟨h1, h2⟩, h3⟩ ↦ ⟨c, h1, h2, h3⟩, fun ⟨c, h1, h2, h3⟩ ↦ ⟨c, ⟨h1, h2⟩, h3⟩⟩
/-- Erasing a corner of a skew strip diagram `A \ B` from `A` preserves `IsStripDiagram (N + 1)`. -/
theorem isStripDiagram_erase_sdiff_corner {N : ℕ} (hN : 1 ≤ N) {A B : Diagram}
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) {c : ℤ × ℤ}
    (hcAB : c ∈ A \ B) (hc : IsCorner (A \ B) c) : IsStripDiagram (N + 1) (A.erase c) := by
  obtain ⟨hcA, hdn, hrt⟩ := isCorner_iff.mp ((isCorner_sdiff_iff (isStripDiagram_iff.mp hA).1
    hB hcAB).mp hc)
  obtain ⟨hs, hb, hl⟩ := isStripDiagram_iff.mp hA
  refine isStripDiagram_iff.mpr ⟨fun p hp ↦ hs (mem_of_mem_erase hp), fun p hp ↦ mem_erase.mpr
    ⟨fun e ↦ (mem_sdiff.mp hcAB).2 ((isStripDiagram_iff.mp hB).2.1 (e ▸ hp)), hb hp⟩,
    fun p q hq hp hle ↦ ?_⟩
  obtain ⟨hqc, hqA⟩ := mem_erase.mp hq; refine mem_erase.mpr ⟨fun heq ↦ ?_, hl hqA hp hle⟩
  subst heq; rcases Prod.le_def.mp hle with ⟨h1, h2⟩
  have := mem_infiniteStrip.mp (hs hqA); have := mem_infiniteStrip.mp (hs hcA)
  have : p.1 < q.1 ∨ p.2 < q.2 := by by_contra! h; exact hqc.symm (Prod.ext (by omega) (by omega))
  by_cases hd : p.1 < q.1 ∧ p.1 + 1 ≤ p.2
  · exact hdn (hl hqA (mem_infiniteStrip.mpr ⟨by omega, hd.2, by omega⟩) ⟨by omega, h2⟩)
  · exact hrt (hl hqA (mem_infiniteStrip.mpr ⟨(mem_infiniteStrip.mp (hs hcA)).1, by omega,
      by omega⟩) ⟨h1, by omega⟩)
private lemma cellGenLabel_eq_of_eq {N : ℕ} {A : Diagram} (hA : IsStripDiagram (N + 1) A)
    {c : ℤ × ℤ} (hcA : c ∈ A) {k : Fin (N + 1)}
    (hceq : c = ((diagHeight (N + 1) A k : ℤ) - 1, (diagHeight (N + 1) A k : ℤ) - 1 + k)) :
    cellGenLabel N c = k := Fin.ext (by
  have := cellGenLabel_val_of_mem_infiniteStrip ((isStripDiagram_iff.mp hA).1 hcA)
  have : c.2 - c.1 = (k.val : ℤ) := by rw [hceq]; ring
  omega)
/-- Peeling a corner `c` of `A \ B` enables reverse move `cellGenLabel N c` on the outline
configuration of `A` and shifts the outline configuration accordingly. -/
theorem outline_erase_corner_step {N : ℕ} (hN : 1 ≤ N) {A B : Diagram}
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) {c : ℤ × ℤ}
    (hcAB : c ∈ A \ B) (hc : IsCorner (A \ B) c) :
    let hA' := isStripDiagram_erase_sdiff_corner hN hA hB hcAB hc
    IsRevMoveEnabled (cellGenLabel N c) (outlineToConfig N (diagramOutline hA)) ∧
      outlineToConfig N (diagramOutline hA') =
        applyReverseMoves N {cellGenLabel N c} (outlineToConfig N (diagramOutline hA)) := by
  intro hA'; obtain ⟨k', hceq, _, hL, hR⟩ := (isCorner_sdiff_iff_diagHeight hN hA hB).mp hc
  set k := cellGenLabel N c
  have hkk' : k = k' := cellGenLabel_eq_of_eq hA (mem_sdiff.mp hcAB).1 hceq; subst hkk'
  have hcA := (mem_sdiff.mp hcAB).1
  have hcS := cellGenLabel_val_of_mem_infiniteStrip ((isStripDiagram_iff.mp hA).1 hcA)
  have hdiag (j : Fin (N + 1)) : diagHeight (N + 1) (A.erase c) j =
      diagHeight (N + 1) A j - if j = k then 1 else 0 := by
    have hf : (A.erase c).filter (fun p ↦ p.2 - p.1 = (j : ℤ)) =
        (A.filter fun p ↦ p.2 - p.1 = (j : ℤ)).erase c := by ext p; simp [and_assoc]
    rw [diagHeight_def, diagHeight_def, hf]; by_cases hj : j = k
    · subst hj; simpa using card_erase_of_mem (mem_filter.mpr ⟨hcA, hcS.symm⟩)
    · have hne : (c.2 - c.1 : ℤ) ≠ (j : ℤ) := fun h ↦ hj (Fin.ext (by omega))
      simp [hj, erase_eq_of_notMem, hne]
  refine ⟨(isRevMoveEnabled_iff_forall k _).mpr ⟨by omega, fun r ↦ ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩⟩, ?_⟩
  · rw [(Fin.ext hr : r = ⟨k.val, by omega⟩)]; apply Fin.ext
    change ((outlineToConfig N (diagramOutline hA)) ⟨k.val, by omega⟩).val = 1
    rw [outlineToConfig_diagramOutline_val]; have := hR (by omega); simp; omega
  · rw [(Fin.ext (by dsimp; omega) : r = ⟨k.val - 1, by omega⟩)]; apply Fin.ext
    change ((outlineToConfig N (diagramOutline hA)) ⟨k.val - 1, by omega⟩).val = 0
    rw [outlineToConfig_diagramOutline_val]; have h1 := hL (by omega)
    rw [show (⟨k.val - 1, by omega⟩ : Fin N).succ = k from Fin.ext (by simp; omega)]; simp; omega
  · funext r; apply Fin.ext; rw [outlineToConfig_diagramOutline_val, hdiag, hdiag]
    have hy := outlineToConfig_diagramOutline_val hA r
    simp only [applyReverseMoves, mem_singleton, exists_eq_left]
    by_cases h1 : r.val = k.val
    · have hRk := hR (by omega : k.val < N)
      have hn : (⟨k.val + 1, by omega⟩ : Fin (N + 1)) ≠ k := Fin.ext_iff.not.mpr (by simp)
      rw [show r.castSucc = k from Fin.ext h1,
        show r.succ = ⟨k.val + 1, by omega⟩ from Fin.ext (by simp [h1])]
      simp [h1, hn]; omega
    · by_cases h2 : r.val + 1 = k.val
      · have hLk := hL (by omega : 0 < k.val)
        have hn : (⟨k.val - 1, by omega⟩ : Fin (N + 1)) ≠ k := Fin.ext_iff.not.mpr (by simp; omega)
        have := (isValidHeightProfile_diagHeight hA).one_le k
        rw [show r.succ = k from Fin.ext h2,
          show r.castSucc = ⟨k.val - 1, by omega⟩ from Fin.ext (by simp; omega)]
        simp [h1, h2, hn]; omega
      · have hn1 : r.castSucc ≠ k := Fin.ext_iff.not.mpr h1
        have hn2 : r.succ ≠ k := Fin.ext_iff.not.mpr h2
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
        rw [outlineToConfig_apply, diagramOutline_apply] at hy
        simp only [tsub_zero, outlineToConfig_apply, diagramOutline_apply]; exact hy.symm
private lemma cornerGenLabels_erase {N : ℕ} (hN : 1 ≤ N) {A B : Diagram}
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) {c : ℤ × ℤ}
    (hcAB : c ∈ A \ B) (hc : IsCorner (A \ B) c) :
    let k := cellGenLabel N c
    {m ∈ cornerGenLabels N (A \ B) | m ≠ k} =
      {m ∈ cornerGenLabels N (A.erase c \ B) | 1 < |(m.val : ℤ) - (k.val : ℤ)|} := by
  intro k; obtain ⟨k', hceq, _, hL, hR⟩ := (isCorner_sdiff_iff_diagHeight hN hA hB).mp hc
  have hkc : k = k' := cellGenLabel_eq_of_eq hA (mem_sdiff.mp hcAB).1 hceq
  have hcS := (cellGenLabel_val_of_mem_infiniteStrip
    ((isStripDiagram_iff.mp hA).1 (mem_sdiff.mp hcAB).1)).symm
  have hcd_iff {d : ℤ × ℤ} (hdA : d ∈ A) (hd : 1 < |(cellGenLabel N d : ℤ) - (k : ℤ)|) :
      (d ∈ A.erase c \ B ∧ IsCorner (A.erase c \ B) d ↔ d ∈ A \ B ∧ IsCorner (A \ B) d) := by
    have hdS := (cellGenLabel_val_of_mem_infiniteStrip ((isStripDiagram_iff.mp hA).1 hdA)).symm
    have hdne : d ≠ c := fun h ↦ by subst h; simp [k] at hd
    have hn1 : (d.1 + 1, d.2) ≠ c := fun h ↦ by
      have : (c.2 - c.1 : ℤ) = d.2 - d.1 - 1 := by rw [← h]; ring
      rw [lt_abs] at hd; omega
    have hn2 : (d.1, d.2 + 1) ≠ c := fun h ↦ by
      have : (c.2 - c.1 : ℤ) = d.2 - d.1 + 1 := by rw [← h]; ring
      rw [lt_abs] at hd; omega
    simp [isCorner_iff, mem_sdiff, mem_erase, hdne, hn1, hn2]
  ext m; simp only [mem_filter, mem_cornerGenLabels]; constructor
  · rintro ⟨⟨d, hd, hcd, rfl⟩, hne⟩
    obtain ⟨md, hdeq, _, hmL, hmR⟩ := (isCorner_sdiff_iff_diagHeight hN hA hB).mp hcd
    have hd_sub : cellGenLabel N d = md := cellGenLabel_eq_of_eq hA (mem_sdiff.mp hd).1 hdeq
    rw [hd_sub] at hne ⊢
    have hdist : 1 < |(md.val : ℤ) - (k.val : ℤ)| := by
      rw [hkc] at hne ⊢; by_contra! hle
      rcases (by have := Fin.ext_iff.not.mp hne; rw [abs_le] at hle; omega :
          md.val + 1 = k'.val ∨ k'.val + 1 = md.val) with h | h
      · have hL' := hL (by omega : 0 < k'.val); have hR' := hmR (by omega : md.val < N)
        rw [show (⟨k'.val - 1, by omega⟩ : Fin (N + 1)) = md from Fin.ext (by simp; omega)] at hL'
        rw [show (⟨md.val + 1, by omega⟩ : Fin (N + 1)) = k' from Fin.ext (by simp; omega)] at hR'
        omega
      · have hR' := hR (by omega : k'.val < N); have hL' := hmL (by omega : 0 < md.val)
        rw [show (⟨md.val - 1, by omega⟩ : Fin (N + 1)) = k' from Fin.ext (by simp; omega)] at hL'
        rw [show (⟨k'.val + 1, by omega⟩ : Fin (N + 1)) = md from Fin.ext (by simp; omega)] at hR'
        omega
    obtain ⟨hd', hcd'⟩ := (hcd_iff (mem_sdiff.mp hd).1 (by rwa [hd_sub])).mpr ⟨hd, hcd⟩
    exact ⟨⟨d, hd', hcd', hd_sub⟩, hdist⟩
  · rintro ⟨⟨d, hd, hcd, rfl⟩, hdist⟩
    obtain ⟨hd', hcd'⟩ := (hcd_iff (mem_of_mem_erase (mem_sdiff.mp hd).1) hdist).mp ⟨hd, hcd⟩
    exact ⟨⟨d, hd', hcd', rfl⟩, fun h ↦ by rw [h] at hdist; simp at hdist⟩
private lemma peel_syt_word_eq {N : ℕ} {A B : Diagram} (hN : 1 ≤ N)
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) (T : SYT (A \ B))
    (hpos : 0 < (A \ B).card) :
    let c := (T.1.symm ⟨(A \ B).card - 1, Nat.sub_lt hpos zero_lt_one⟩).1
    c ∈ A \ B ∧ IsCorner (A \ B) c ∧ ∃ T' : SYT (A.erase c \ B),
      evalGenWord (wordOfSYT N T) =
        homSiteGen N (cellGenLabel N c) * evalGenWord (wordOfSYT N T') := by
  let cSub := T.1.symm ⟨(A \ B).card - 1, Nat.sub_lt hpos zero_lt_one⟩
  have hcorner : IsCorner (A \ B) cSub.1 := (isMax_iff_isCorner_of_skew hN hA hB cSub.2).mpr
    (by simpa [sytToMultisetTableau, cSub] using (sytToMultisetTableau T).2.isMax_apply_last hpos)
  have hsdiff_eq : (A \ B).erase cSub.1 = A.erase cSub.1 \ B := by
    ext p; simp [mem_sdiff, mem_erase, and_assoc, and_left_comm]
  have hmem_of {p : ℤ × ℤ} (hp : p ∈ A.erase cSub.1 \ B) : p ∈ A \ B := by
    rw [← hsdiff_eq] at hp; exact mem_of_mem_erase hp
  have hcard : (A.erase cSub.1 \ B).card = (A \ B).card - 1 := by
    rw [← hsdiff_eq, card_erase_of_mem cSub.2]
  have hinj (x : ↥(A.erase cSub.1 \ B)) : (T.1 ⟨x.1, hmem_of x.2⟩).val < (A \ B).card - 1 := by
    have hlt := (T.1 ⟨x.1, hmem_of x.2⟩).isLt
    have hx : x.1 ∈ (A \ B).erase cSub.1 := by rw [hsdiff_eq]; exact x.2
    have hne : T.1 ⟨x.1, hmem_of x.2⟩ ≠ ⟨(A \ B).card - 1, Nat.sub_lt hpos zero_lt_one⟩ := fun h ↦
      (mem_erase.mp hx).1
        (congrArg Subtype.val (T.1.injective (h.trans (Equiv.apply_symm_apply _ _).symm)))
    have : (T.1 ⟨x.1, hmem_of x.2⟩).val ≠ (A \ B).card - 1 := fun h ↦ hne (Fin.ext h); omega
  let e := Equiv.ofBijective (fun x : ↥(A.erase cSub.1 \ B) ↦
    (⟨(T.1 ⟨x.1, hmem_of x.2⟩).val, hinj x⟩ : Fin ((A \ B).card - 1)))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy ↦ Subtype.ext (congrArg
      (fun z : ↥(A \ B) ↦ z.1) (T.1.injective (Fin.ext (by simpa using congrArg Fin.val hxy)))),
      by simp [hcard]⟩)
  let T' : SYT (A.erase cSub.1 \ B) := ⟨e.trans (finCongr hcard.symm), fun x y hxy ↦ by
    simp only [Equiv.trans_apply, finCongr_apply, Fin.le_def, Fin.val_cast]
    exact T.2 (Subtype.mk_le_mk.mpr (Subtype.mk_le_mk.mp hxy))⟩
  refine ⟨cSub.2, hcorner, T', ?_⟩; rw [evalGenWord_def, evalGenWord_def, ← List.prod_cons]; congr 1
  refine List.ext_get (by simp only [List.length_ofFn, List.length_cons]; rw [hcard]; omega)
    fun t ht1 _ ↦ ?_
  simp only [List.length_ofFn] at ht1; rcases t with _ | t
  · simp [wordOfSYT, wordOfMultisetTableau_apply, sytToMultisetTableau_apply, Fin.rev, cSub]
  · simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_cons_succ, wordOfSYT,
      wordOfMultisetTableau_apply, sytToMultisetTableau_apply]
    let idx := (⟨t, by omega⟩ : Fin (A.erase cSub.1 \ B).card).rev
    have h1 : (T.1 ⟨(e.symm (finCongr hcard idx)).1, hmem_of (e.symm (finCongr hcard idx)).2⟩).val =
        idx.val := (congrArg Fin.val (Equiv.apply_symm_apply e (finCongr hcard idx))).trans
          (by simp)
    have h2 : T.1 ⟨(e.symm (finCongr hcard idx)).1, hmem_of (e.symm (finCongr hcard idx)).2⟩ =
        (⟨t + 1, ht1⟩ : Fin (A \ B).card).rev :=
      Fin.ext (h1.trans (by simp [idx, Fin.rev, hcard]; omega))
    exact congrArg (fun p ↦ homSiteGen N (cellGenLabel N p))
      (congrArg (fun z : ↥(A \ B) ↦ z.1) (T.1.eq_symm_apply.mpr h2)).symm
private lemma activeSiteSet_erase {N : ℕ} {A B : Diagram} (c : ℤ × ℤ) (hcAB : c ∈ A \ B) :
    activeSiteSet N (A \ B) = activeSiteSet N (A.erase c \ B) ∪ moveSites N (cellGenLabel N c) := by
  ext i; simp only [mem_activeSiteSet, mem_union, mem_moveSites]; constructor
  · rintro ⟨d, hd, h⟩; by_cases hdc : d = c
    · subst hdc; exact Or.inr (h.elim (fun e ↦ Or.inl e.symm) (fun e ↦ Or.inr e.symm))
    · exact Or.inl ⟨d, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hdc, (mem_sdiff.mp hd).1⟩,
        (mem_sdiff.mp hd).2⟩, h⟩
  · rintro (⟨d, hd, h⟩ | h)
    · exact ⟨d, mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hd).1, (mem_sdiff.mp hd).2⟩, h⟩
    · exact ⟨c, hcAB, h.elim (fun e ↦ Or.inl e.symm) (fun e ↦ Or.inr e.symm)⟩
private lemma diagHeight_eq_erase_outside {N : ℕ} (hN : 1 ≤ N) {A B : Diagram}
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) (hsub : B ⊆ A)
    {c : ℤ × ℤ} (hcAB : c ∈ A \ B) (hc : IsCorner (A \ B) c) {i : Fin N}
    (hi' : i ∉ activeSiteSet N (A.erase c \ B)) :
    let hA' := isStripDiagram_erase_sdiff_corner hN hA hB hcAB hc
    outlineToConfig N (diagramOutline hB) i = outlineToConfig N (diagramOutline hA') i := by
  intro hA'; have hsub' : B ⊆ A.erase c := fun b hb ↦
    mem_erase.mpr ⟨fun hbc ↦ (mem_sdiff.mp hcAB).2 (hbc ▸ hb), hsub hb⟩
  have hdiag (j : Fin (N + 1)) (hj : j.val = i.val ∨ j.val = i.val + 1) :
      diagHeight (N + 1) B j = diagHeight (N + 1) (A.erase c) j := by
    apply le_antisymm ((subset_iff_diagHeight_le hA' hB).mp hsub' j); by_contra! hlt
    let d : ℤ × ℤ := ((diagHeight (N + 1) (A.erase c) j : ℤ) - 1,
      (diagHeight (N + 1) (A.erase c) j : ℤ) - 1 + (j : ℤ))
    have hc_in : d ∈ A.erase c \ B := by
      have := (isValidHeightProfile_diagHeight hA').one_le j
      refine mem_sdiff.mpr ⟨eq_diagramOfHeights_diagHeight hA' ▸ mem_diagramOfHeights.mpr
        ⟨j, by dsimp [d]; ring, by dsimp [d]; omega, by dsimp [d]; omega⟩, fun hm ↦ ?_⟩
      obtain ⟨j', hd, _, hltB⟩ := mem_diagramOfHeights.mp (eq_diagramOfHeights_diagHeight hB ▸ hm)
      obtain rfl : j' = j := Fin.ext (by dsimp [d] at hd; omega); dsimp [d] at hltB; omega
    exact hi' (mem_activeSiteSet.mpr ⟨d, hc_in, by
      rwa [cellGenLabel_eq_of_eq hA' (mem_sdiff.mp hc_in).1 rfl]⟩)
  apply Fin.ext; rw [outlineToConfig_diagramOutline_val, outlineToConfig_diagramOutline_val,
    hdiag i.castSucc (Or.inl rfl), hdiag i.succ (Or.inr rfl)]
private lemma q_erase_corner_eq {N : ℕ} (hN : 1 ≤ N) {A B : Diagram}
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) (hsub : B ⊆ A)
    {c : ℤ × ℤ} (hcAB : c ∈ A \ B) (hc : IsCorner (A \ B) c) (w : Config N)
    (hw : ∀ i ∈ activeSiteSet N (A \ B), w i = outlineToConfig N (diagramOutline hB) i) :
    let hA' := isStripDiagram_erase_sdiff_corner hN hA hB hcAB hc
    let k := cellGenLabel N c
    let q : Config N := fun i ↦
      if i ∈ activeSiteSet N (A \ B) then outlineToConfig N (diagramOutline hA) i else w i
    let q' : Config N := fun i ↦
      if i ∈ activeSiteSet N (A.erase c \ B) then outlineToConfig N (diagramOutline hA') i else w i
    q' = applyReverseMoves N {k} q ∧ IsRevMoveEnabled k q := by
  intro hA' k q q'; obtain ⟨hy_en, hy'⟩ := outline_erase_corner_step hN hA hB hcAB hc
  have hactive := activeSiteSet_erase (N := N) (B := B) c hcAB
  have hms : moveSites N k ⊆ activeSiteSet N (A \ B) := fun i hi ↦ hactive ▸ mem_union_right _ hi
  refine ⟨?_, isRevMoveEnabled_of_agree_moveSites hy_en fun r hr ↦ by simp [q, hms hr]⟩
  ext i; dsimp only [q', q]; have hrev := congrArg (fun f : Config N ↦ f i) hy'
  dsimp only [applyReverseMoves] at hrev ⊢; by_cases hi' : i ∈ activeSiteSet N (A.erase c \ B)
  · simp only [hi', ↓reduceIte, hrev, hactive ▸ mem_union_left _ hi']; split_ifs <;> simp
  · by_cases hims : i ∈ moveSites N k
    · have hi := hms hims; have heq := diagHeight_eq_erase_outside hN hA hB hsub hcAB hc hi'
      simp only [hi', hi, ↓reduceIte, hw i hi, heq, hrev]; split_ifs <;> simp
    · have hni : i ∉ activeSiteSet N (A \ B) := fun h ↦ (hactive ▸ mem_union.mp) h |>.elim hi' hims
      rw [mem_moveSites, not_or] at hims; simp [hi', hni, hims.1, hims.2]
private lemma applyReverseMoves_sdiff_singleton {N : ℕ} {S : Finset (Fin (N + 1))} {k : Fin (N + 1)}
    (hkS : k ∈ S) {q : Config N} (hq : ∀ m ∈ S, IsRevMoveEnabled m q) :
    (∀ m ∈ S.erase k, IsRevMoveEnabled m (applyReverseMoves N {k} q)) ∧
    applyReverseMoves N (S.erase k) (applyReverseMoves N {k} q) = applyReverseMoves N S q := by
  have hkd (m : Fin (N + 1)) (hm : m ∈ S.erase k) : 1 < |(m.val : ℤ) - (k.val : ℤ)| :=
    revMoveEnabled_dist_gt_one_of_ne (hq m (mem_of_mem_erase hm)) (hq k hkS) (mem_erase.mp hm).1
  refine ⟨fun m hm ↦ isRevMoveEnabled_of_agree_moveSites (hq m (mem_of_mem_erase hm)) fun r hr ↦
    applyReverseMoves_agree_of_disj (fun m' hm' ↦ by
      rw [mem_singleton.mp hm', abs_sub_comm]; exact hkd m hm) hr, ?_⟩
  rw [← applyReverseMoves_union_of_disj (fun a ha b hb ↦ by
    rw [mem_singleton.mp hb]; exact hkd a ha) q, union_singleton, insert_erase hkS]
private lemma isRevMoveEnabled_not_isTASEPEnabled {N : ℕ} {k : Fin (N + 1)} {z : Config N}
    (h : IsRevMoveEnabled k z) : ¬ IsTASEPEnabled k z := fun hw ↦ by
  obtain ⟨hN, hr⟩ := (isRevMoveEnabled_iff_forall k z).mp h
  obtain ⟨_, hf⟩ := (isTASEPEnabled_iff_sitewise k z).mp hw
  by_cases hkN : k.val < N
  · have := (hr ⟨k.val, hkN⟩).1 rfl; have := (hf ⟨k.val, hkN⟩).1 rfl; omega
  · have := (hr ⟨N - 1, by omega⟩).2 (by dsimp; omega)
    have := (hf ⟨N - 1, by omega⟩).2 (by dsimp; omega); omega
private lemma isTASEPEnabled_applyReverseMoves_iff {N : ℕ} (hN : 1 ≤ N)
    {k : Fin (N + 1)} {q' : Config N} (hq' : IsTASEPEnabled k q')
    {S₂ : Finset (Fin (N + 1))} (hS₂ : ∀ m ∈ S₂, IsRevMoveEnabled m q') :
    IsTASEPEnabled k (applyReverseMoves N S₂ q') ↔ ∀ m ∈ S₂, 1 < |(m.val : ℤ) - (k.val : ℤ)| := by
  have hk_not (m : Fin (N + 1)) (hm : m ∈ S₂) : m ≠ k := fun h ↦
    isRevMoveEnabled_not_isTASEPEnabled (h ▸ hS₂ m hm) hq'
  obtain ⟨_, hfwd⟩ := (isTASEPEnabled_iff_sitewise k q').mp hq'; constructor
  · intro h_en m hm; by_contra! hle
    have := abs_le.mp hle; have := Fin.ext_iff.not.mp (hk_not m hm)
    obtain ⟨_, h_en_f⟩ := (isTASEPEnabled_iff_sitewise k _).mp h_en
    rcases (by omega : m.val + 1 = k.val ∨ k.val + 1 = m.val) with hmk | hkm
    · have hru : applyReverseMoves N S₂ q' ⟨k.val - 1, by omega⟩ = 0 := by
        simp only [applyReverseMoves, ite_eq_left_iff]; exact fun h ↦ absurd ⟨m, hm, by omega⟩ h
      have := (h_en_f ⟨k.val - 1, by omega⟩).2 (by simp; omega); omega
    · have hn1 : ¬ ∃ m' ∈ S₂, (⟨k.val, by omega⟩ : Fin N).val = m'.val := fun ⟨m', hm', em'⟩ ↦ by
        have := (((isRevMoveEnabled_iff_forall m' q').mp (hS₂ m' hm')).2 ⟨k.val, by omega⟩).1 em'
        have := (hfwd ⟨k.val, by omega⟩).1 rfl; omega
      have hru : applyReverseMoves N S₂ q' ⟨k.val, by omega⟩ = 1 := by
        simp only [applyReverseMoves, hn1, ↓reduceIte, ite_eq_left_iff]
        exact fun h ↦ absurd ⟨m, hm, by omega⟩ h
      have := (h_en_f ⟨k.val, by omega⟩).1 rfl; omega
  · intro hd; refine (isTASEPEnabled_iff_sitewise k _).mpr ⟨hN, fun r ↦ ⟨fun e ↦ ?_, fun e ↦ ?_⟩⟩
    · rw [applyReverseMoves_agree_of_disj hd (mem_moveSites.mpr (Or.inl e))]; exact (hfwd r).1 e
    · rw [applyReverseMoves_agree_of_disj hd (mem_moveSites.mpr (Or.inr e))]; exact (hfwd r).2 e
private lemma eval_rev_not_exists_zero {N : ℕ} {A B : Diagram} (hN : 1 ≤ N)
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) {c : ℤ × ℤ}
    (hcAB : c ∈ A \ B) (hc : IsCorner (A \ B) c) {q q' : Config N}
    (hq_en : IsRevMoveEnabled (cellGenLabel N c) q) (hq'_en : IsTASEPEnabled (cellGenLabel N c) q')
    (hq'_eq : q' = applyReverseMoves N {cellGenLabel N c} q) (z : Config N)
    (hex : ¬ ∃ S ⊆ cornerGenLabels N (A \ B),
      (∀ m ∈ S, IsRevMoveEnabled m q) ∧ z = applyReverseMoves N S q) :
    ¬ (IsRevMoveEnabled (cellGenLabel N c) z ∧ ∃ S₂ ⊆ cornerGenLabels N (A.erase c \ B),
        (∀ m ∈ S₂, IsRevMoveEnabled m q') ∧
          applyReverseMoves N {cellGenLabel N c} z = applyReverseMoves N S₂ q') ∧
      ¬ (IsTASEPEnabled (cellGenLabel N c) z ∧ ∃ S₂ ⊆ cornerGenLabels N (A.erase c \ B),
        (∀ m ∈ S₂, IsRevMoveEnabled m q') ∧ z = applyReverseMoves N S₂ q') := by
  let k := cellGenLabel N c; have hC := cornerGenLabels_erase hN hA hB hcAB hc
  have hlift (S₂ : Finset (Fin (N + 1))) (hS₂C' : S₂ ⊆ cornerGenLabels N (A.erase c \ B))
      (hS₂q' : ∀ m ∈ S₂, IsRevMoveEnabled m q') (hd : ∀ m ∈ S₂, 1 < |(m.val : ℤ) - (k.val : ℤ)|) :
      S₂ ⊆ cornerGenLabels N (A \ B) ∧ (∀ m ∈ S₂, IsRevMoveEnabled m q) ∧ k ∉ S₂ :=
    ⟨fun m hm ↦ (mem_filter.mp (hC ▸ mem_filter.mpr ⟨hS₂C' hm, hd m hm⟩)).1,
      fun m hm ↦ isRevMoveEnabled_of_agree_moveSites (hS₂q' m hm) fun r hr ↦ by
        rw [hq'_eq]; exact (applyReverseMoves_agree_of_disj (fun m' hm' ↦ by
          rw [mem_singleton.mp hm', abs_sub_comm]; exact hd m hm) hr).symm,
      fun hk ↦ by have := hd k hk; simp at this⟩
  refine ⟨fun ⟨hrev, S₂, hS₂C', hS₂q', heq2⟩ ↦ hex ?_, fun ⟨hez, S₂, hS₂C', hS₂q', heq2⟩ ↦ hex ?_⟩
  · have hu : IsTASEPEnabled k (applyReverseMoves N {k} z) :=
      (isTASEPEnabled_def _ _).mpr ⟨z, applyReverseMoves_singleton_step k hrev⟩
    rw [heq2, isTASEPEnabled_applyReverseMoves_iff hN hq'_en hS₂q'] at hu
    obtain ⟨hS₂C, hS₂q, _⟩ := hlift S₂ hS₂C' hS₂q' hu; refine ⟨S₂, hS₂C, hS₂q, ?_⟩; ext r
    by_cases hrk : r ∈ moveSites N k
    · have hq_u := applyReverseMoves_agree_of_disj (η := q) hu hrk
      have hz_v := ((isRevMoveEnabled_iff_forall k z).mp hrev).2 r
      have hq_v := ((isRevMoveEnabled_iff_forall k q).mp hq_en).2 r
      rcases mem_moveSites.mp hrk with e1 | e2 <;>
        [rw [hz_v.1 e1, hq_u, hq_v.1 e1]; rw [hz_v.2 e2, hq_u, hq_v.2 e2]]
    · rw [mem_moveSites, not_or] at hrk
      have hne : ¬ r.val = (cellGenLabel N c).val ∧ ¬ r.val + 1 = (cellGenLabel N c).val := hrk
      have hz_u : applyReverseMoves N {k} z r = z r := by simp [applyReverseMoves, hrk.1, hrk.2]
      have hq'_q : q' r = q r := by rw [hq'_eq]; simp [applyReverseMoves, hne.1, hne.2]
      rw [← hz_u, heq2]; dsimp [applyReverseMoves]; rw [hq'_q]
  · rw [heq2, isTASEPEnabled_applyReverseMoves_iff hN hq'_en hS₂q'] at hez
    obtain ⟨hS₂C, hS₂q, hk_nS₂⟩ := hlift S₂ hS₂C' hS₂q' hez
    have hSq : ∀ m ∈ insert k S₂, IsRevMoveEnabled m q := fun m hm ↦
      (mem_insert.mp hm).elim (fun h ↦ h ▸ hq_en) (hS₂q m)
    have h_er := applyReverseMoves_sdiff_singleton (mem_insert_self k S₂) hSq
    rw [erase_insert hk_nS₂, ← hq'_eq, ← heq2] at h_er
    exact ⟨insert k S₂, insert_subset_iff.mpr
      ⟨mem_cornerGenLabels.mpr ⟨c, hcAB, hc, rfl⟩, hS₂C⟩, hSq, h_er.2⟩
private lemma eval_mismatch_zero {N : ℕ} {A B : Diagram} (hN : 1 ≤ N)
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) (hsub : B ⊆ A)
    {c : ℤ × ℤ} (hcAB : c ∈ A \ B) (hc : IsCorner (A \ B) c) {w u : Config N}
    (hw_I : ¬ ∀ i ∈ activeSiteSet N (A \ B), w i = outlineToConfig N (diagramOutline hB) i)
    (hw_I' : ∀ i ∈ activeSiteSet N (A.erase c \ B), w i = outlineToConfig N (diagramOutline hB) i)
    (h_en_u : IsTASEPEnabled (cellGenLabel N c) u) :
    let hA' := isStripDiagram_erase_sdiff_corner hN hA hB hcAB hc
    let q' : Config N := fun i ↦
      if i ∈ activeSiteSet N (A.erase c \ B) then outlineToConfig N (diagramOutline hA') i else w i
    ¬ ∃ S₂ ⊆ cornerGenLabels N (A.erase c \ B),
        (∀ m ∈ S₂, IsRevMoveEnabled m q') ∧ u = applyReverseMoves N S₂ q' := by
  intro hA' q' ⟨S₂, hS₂C', _, heq2⟩; push Not at hw_I; obtain ⟨i₀, hi₀I, hi₀ne⟩ := hw_I
  have hi₀_nI' : i₀ ∉ activeSiteSet N (A.erase c \ B) := fun hi' ↦ hi₀ne (hw_I' i₀ hi')
  have hi₀_ms : i₀ ∈ moveSites N (cellGenLabel N c) := by
    rw [activeSiteSet_erase c hcAB, mem_union] at hi₀I; exact hi₀I.resolve_left hi₀_nI'
  have hm_I' : ∀ m ∈ cornerGenLabels N (A.erase c \ B),
      moveSites N m ⊆ activeSiteSet N (A.erase c \ B) := fun m hm ↦ by
    obtain ⟨d, hd, _, rfl⟩ := mem_cornerGenLabels.mp hm
    exact fun r hr ↦ mem_activeSiteSet.mpr ⟨d, hd,
      (mem_moveSites.mp hr).elim (fun e ↦ Or.inl e.symm) (fun e ↦ Or.inr e.symm)⟩
  have hu_w : u i₀ = w i₀ := by
    rw [heq2]; dsimp [applyReverseMoves]
    have hn1 : ¬ ∃ m ∈ S₂, i₀.val = m.val := fun ⟨m, hm, em⟩ ↦
      hi₀_nI' (hm_I' m (hS₂C' hm) (mem_moveSites.mpr (Or.inl em)))
    have hn2 : ¬ ∃ m ∈ S₂, i₀.val + 1 = m.val := fun ⟨m, hm, em⟩ ↦
      hi₀_nI' (hm_I' m (hS₂C' hm) (mem_moveSites.mpr (Or.inr em)))
    simp [hn1, hn2, q', hi₀_nI']
  have hx_y' := diagHeight_eq_erase_outside hN hA hB hsub hcAB hc hi₀_nI'
  obtain ⟨hy_en, hy'⟩ := outline_erase_corner_step hN hA hB hcAB hc
  have hy'_en : IsTASEPEnabled (cellGenLabel N c) (outlineToConfig N (diagramOutline hA')) :=
    (isTASEPEnabled_def _ _).mpr ⟨outlineToConfig N (diagramOutline hA),
      hy' ▸ applyReverseMoves_singleton_step _ hy_en⟩
  obtain ⟨_, hfu_s⟩ := (isTASEPEnabled_iff_sitewise (cellGenLabel N c) u).mp h_en_u
  obtain ⟨_, hfy_s⟩ := (isTASEPEnabled_iff_sitewise (cellGenLabel N c) _).mp hy'_en
  rcases mem_moveSites.mp hi₀_ms with e1 | e2
  · have := (hfu_s i₀).1 e1; have := (hfy_s i₀).1 e1; omega
  · have := (hfu_s i₀).2 e2; have := (hfy_s i₀).2 e2; omega

/-- Master corner-peeling matrix entry formula for any skew strip diagram `A \ B` (`1 ≤ N`,
`B ⊆ A`) and any standard Young tableau `T : SYT (A \ B)`. -/
theorem evalGenWord_syt_idxEquiv {N : ℕ} (hN : 1 ≤ N) {A B : Diagram}
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) (hsub : B ⊆ A)
    (T : SYT (A \ B)) (z w : Config N) :
    let x := outlineToConfig N (diagramOutline hB)
    let y := outlineToConfig N (diagramOutline hA)
    let I := activeSiteSet N (A \ B)
    let q : Config N := fun i ↦ if i ∈ I then y i else w i
    evalGenWord (wordOfSYT N T) (idxEquiv N z) (idxEquiv N w) =
      if (∀ i ∈ I, w i = x i) then
        if ∃ S ⊆ cornerGenLabels N (A \ B),
            (∀ k ∈ S, IsRevMoveEnabled k q) ∧ z = applyReverseMoves N S q
        then (-1 : ℝ) ^ (revMoveCount z q) else 0
      else 0 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (A \ B).card = m := ⟨(A \ B).card, rfl⟩
  induction m generalizing A T z with
  | zero =>
    have hBA : A = B := Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hm)) hsub
    subst hBA; have hw_eval : evalGenWord (wordOfSYT N T) = 1 := by
      have hnil : (List.ofFn fun i : Fin (A \ A).card ↦ homSiteGen N (wordOfSYT N T i)) = [] :=
        List.eq_nil_of_length_eq_zero (by simp)
      rw [evalGenWord_def, hnil, List.prod_nil]
    dsimp only; rw [show activeSiteSet N (A \ A) = ∅ by simp [activeSiteSet],
      show cornerGenLabels N (A \ A) = ∅ by simp [cornerGenLabels], hw_eval, Matrix.one_apply]
    simp only [(idxEquiv N).injective.eq_iff, notMem_empty, false_implies, implies_true,
      ↓reduceIte, subset_empty]
    by_cases hzw : z = w <;> [subst hzw; skip] <;> simp [*, applyReverseMoves_empty]
  | succ m ih =>
    have hpos : 0 < (A \ B).card := by omega
    obtain ⟨hcAB, hc_corner, T', hword⟩ := peel_syt_word_eq hN hA hB T hpos
    let c := (T.1.symm ⟨(A \ B).card - 1, Nat.sub_lt hpos zero_lt_one⟩).1
    let k := cellGenLabel N c; let A' := A.erase c
    have hA' := isStripDiagram_erase_sdiff_corner hN hA hB hcAB hc_corner
    have hsub' : B ⊆ A' := fun b hb ↦ mem_erase.mpr
      ⟨fun hbc ↦ (mem_sdiff.mp hcAB).2 (by subst hbc; exact hb), hsub hb⟩
    have hm' : (A' \ B).card = m := by
      have hs : (A \ B).erase c = A' \ B := by
        ext p; simp [A', mem_sdiff, mem_erase, and_assoc, and_left_comm]
      rw [← hs, card_erase_of_mem hcAB, hm]; omega
    have hmul : evalGenWord (wordOfSYT N T) (idxEquiv N z) (idxEquiv N w) = ∑ u : Config N,
        homSiteGen N k (idxEquiv N z) (idxEquiv N u) *
          evalGenWord (wordOfSYT N T') (idxEquiv N u) (idxEquiv N w) := by
      rw [hword, Matrix.mul_apply]; exact ((idxEquiv N).sum_comp _).symm
    rw [hmul]; let x := outlineToConfig N (diagramOutline hB)
    let y := outlineToConfig N (diagramOutline hA); let y' := outlineToConfig N (diagramOutline hA')
    let I := activeSiteSet N (A \ B); let I' := activeSiteSet N (A' \ B)
    let q : Config N := fun i ↦ if i ∈ I then y i else w i
    let q' : Config N := fun i ↦ if i ∈ I' then y' i else w i
    have hI_eq : I = I' ∪ moveSites N k := activeSiteSet_erase c hcAB
    change _ = if (∀ i ∈ I, w i = x i) then
      if ∃ S ⊆ cornerGenLabels N (A \ B),
          (∀ k ∈ S, IsRevMoveEnabled k q) ∧ z = applyReverseMoves N S q
      then (-1 : ℝ) ^ revMoveCount z q else 0 else 0
    by_cases hw_I : ∀ i ∈ I, w i = x i
    · have hw_I' : ∀ i ∈ I', w i = x i := fun i hi ↦ hw_I i (hI_eq ▸ mem_union_left _ hi)
      obtain ⟨hq'_eq, hq_en⟩ := q_erase_corner_eq hN hA hB hsub hcAB hc_corner w hw_I
      have hq'_eq' : q' = applyReverseMoves N {k} q := hq'_eq
      have hq'_en : IsTASEPEnabled k q' :=
        (isTASEPEnabled_def _ _).mpr ⟨q, hq'_eq' ▸ applyReverseMoves_singleton_step k hq_en⟩
      have hstep : (∑ u : Config N, homSiteGen N k (idxEquiv N z) (idxEquiv N u) *
          evalGenWord (wordOfSYT N T') (idxEquiv N u) (idxEquiv N w)) =
          (if IsRevMoveEnabled k z then
            evalGenWord (wordOfSYT N T') (idxEquiv N (applyReverseMoves N {k} z)) (idxEquiv N w)
            else 0) - if IsTASEPEnabled k z then
              evalGenWord (wordOfSYT N T') (idxEquiv N z) (idxEquiv N w) else 0 := by
        have hterm (u : Config N) : homSiteGen N k (idxEquiv N z) (idxEquiv N u) *
            evalGenWord (wordOfSYT N T') (idxEquiv N u) (idxEquiv N w) =
            (if IsTASEPStep k u z then evalGenWord (wordOfSYT N T') (idxEquiv N u) (idxEquiv N w)
             else 0) - if u = z ∧ IsTASEPEnabled k z then
               evalGenWord (wordOfSYT N T') (idxEquiv N z) (idxEquiv N w) else 0 := by
          rw [homSiteGen_idxEquiv]; by_cases h1 : IsTASEPStep k u z
          · simp [h1, show ¬ (u = z ∧ IsTASEPEnabled k z) from fun h ↦ h1.ne h.1]
          · by_cases h2 : u = z ∧ IsTASEPEnabled k z
            · rcases h2 with ⟨rfl, hz⟩; simp [h1, hz]
            · simp [h1, h2, show ¬ (u = z ∧ IsTASEPEnabled k u) from fun ⟨e, hu⟩ ↦ h2 ⟨e, e ▸ hu⟩]
        simp_rw [hterm, sum_sub_distrib]; congr 1
        · by_cases hz : IsRevMoveEnabled k z
          · simp [hz, show ∀ u, IsTASEPStep k u z ↔ u = applyReverseMoves N {k} z from
              fun u ↦ ⟨fun hu ↦ hu.eq_applyReverseMoves.2,
                fun heq ↦ heq ▸ applyReverseMoves_singleton_step k hz⟩]
          · simp [hz, show ∀ u, ¬ IsTASEPStep k u z from fun u hu ↦ hz ⟨u, hu⟩]
        · by_cases hz : IsTASEPEnabled k z <;> simp [hz]
      rw [hstep, ite_eq_left_iff.mpr fun h ↦ absurd hw_I h]
      have hC_erase := cornerGenLabels_erase hN hA hB hcAB hc_corner
      have hC_iff {m : Fin (N + 1)} (hm : m ∈ cornerGenLabels N (A \ B)) (hne : m ≠ k) :
          m ∈ cornerGenLabels N (A' \ B) ∧ 1 < |(m.val : ℤ) - (k.val : ℤ)| :=
        mem_filter.mp (hC_erase ▸ mem_filter.mpr ⟨hm, hne⟩)
      by_cases hex : ∃ S ⊆ cornerGenLabels N (A \ B),
          (∀ m ∈ S, IsRevMoveEnabled m q) ∧ z = applyReverseMoves N S q
      · obtain ⟨S, hSC, hSq, rfl⟩ := hex
        simp only [show ∃ S' ⊆ cornerGenLabels N (A \ B), (∀ m ∈ S', IsRevMoveEnabled m q) ∧
          applyReverseMoves N S q = applyReverseMoves N S' q from ⟨S, hSC, hSq, rfl⟩,
          ↓reduceIte, revMoveCount_applyReverseMoves hSq]
        by_cases hkS : k ∈ S
        · obtain ⟨hS_er, h_eq_er⟩ := applyReverseMoves_sdiff_singleton hkS hSq
          have hS_er_C' : S.erase k ⊆ cornerGenLabels N (A' \ B) := fun m hm ↦
            (hC_iff (hSC (mem_of_mem_erase hm)) (mem_erase.mp hm).1).1
          have hq_er : ∀ m ∈ S.erase k, IsRevMoveEnabled m q' := hq'_eq'.symm ▸ hS_er
          have hz_er : applyReverseMoves N S q = applyReverseMoves N (S.erase k) q' := by
            rw [← h_eq_er, ← hq'_eq']
          have h_en_z : IsTASEPEnabled k (applyReverseMoves N S q) := by
            rw [hz_er, isTASEPEnabled_applyReverseMoves_iff hN hq'_en hq_er]
            exact fun m hm ↦ (hC_iff (hSC (mem_of_mem_erase hm)) (mem_erase.mp hm).1).2
          have hnr : ¬ IsRevMoveEnabled k (applyReverseMoves N S q) :=
            (isRevMoveEnabled_not_isTASEPEnabled · h_en_z)
          simp only [hnr, h_en_z, ↓reduceIte, zero_sub]; rw [ih hA' hsub' T' _ hm']
          rw [show (if (∀ i ∈ I', w i = x i) then if ∃ S' ⊆ cornerGenLabels N (A' \ B),
              (∀ m ∈ S', IsRevMoveEnabled m q') ∧
                applyReverseMoves N S q = applyReverseMoves N S' q'
              then (-1 : ℝ) ^ revMoveCount (applyReverseMoves N S q) q' else 0 else 0) =
              (-1 : ℝ) ^ (S.erase k).card by
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hw_I' h,
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨S.erase k, hS_er_C', hq_er, hz_er⟩ h,
              hz_er, revMoveCount_applyReverseMoves hq_er]]
          rw [show S.card = (S.erase k).card + 1 from (card_erase_add_one hkS).symm, pow_succ]; ring
        · have hk_na : ∀ m ∈ S, 1 < |(m.val : ℤ) - (k.val : ℤ)| := fun m hm ↦
            (hC_iff (hSC hm) fun h ↦ hkS (h ▸ hm)).2
          have h_rev_z : IsRevMoveEnabled k (applyReverseMoves N S q) :=
            isRevMoveEnabled_of_agree_moveSites hq_en fun r hr ↦
              applyReverseMoves_agree_of_disj hk_na hr
          have hS_er := (applyReverseMoves_sdiff_singleton (mem_insert_self k S) fun m hm ↦
            (mem_insert.mp hm).elim (fun h ↦ h ▸ hq_en) (hSq m)).1
          rw [erase_insert hkS] at hS_er
          have hS_C' : S ⊆ cornerGenLabels N (A' \ B) := fun m hm ↦
            (hC_iff (hSC hm) fun h ↦ hkS (h ▸ hm)).1
          have hq_S : ∀ m ∈ S, IsRevMoveEnabled m q' := hq'_eq'.symm ▸ hS_er
          have h_eq_q' : applyReverseMoves N {k} (applyReverseMoves N S q) =
              applyReverseMoves N S q' := by
            rw [← applyReverseMoves_union_of_disj (fun a ha b hb ↦ by
                rw [mem_singleton.mp ha, abs_sub_comm]; exact hk_na b hb) q,
              union_comm, applyReverseMoves_union_of_disj (fun a ha b hb ↦ by
                rw [mem_singleton.mp hb]; exact hk_na a ha) q, ← hq'_eq']
          simp only [h_rev_z, isRevMoveEnabled_not_isTASEPEnabled h_rev_z, ↓reduceIte, sub_zero]
          rw [ih hA' hsub' T' _ hm',
            ite_eq_left_iff.mpr fun h ↦ absurd hw_I' h,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨S, hS_C', hq_S, h_eq_q'⟩ h,
            h_eq_q', revMoveCount_applyReverseMoves hq_S]
      · simp only [hex, ↓reduceIte]
        obtain ⟨hn1, hn2⟩ :=
          eval_rev_not_exists_zero hN hA hB hcAB hc_corner hq_en hq'_en hq'_eq' z hex
        have h1 : (if IsRevMoveEnabled k z then evalGenWord (wordOfSYT N T')
            (idxEquiv N (applyReverseMoves N {k} z)) (idxEquiv N w) else 0) = 0 := by
          split_ifs with hrev
          · rw [ih hA' hsub' T' _ hm', ite_eq_left_iff.mpr fun h ↦ absurd hw_I' h]
            exact ite_eq_right_iff.mpr fun hex2 ↦ absurd ⟨hrev, hex2⟩ hn1
          · rfl
        have h2 : (if IsTASEPEnabled k z then
            evalGenWord (wordOfSYT N T') (idxEquiv N z) (idxEquiv N w) else 0) = 0 := by
          split_ifs with hez
          · rw [ih hA' hsub' T' z hm', ite_eq_left_iff.mpr fun h ↦ absurd hw_I' h]
            exact ite_eq_right_iff.mpr fun hex2 ↦ absurd ⟨hez, hex2⟩ hn2
          · rfl
        rw [h1, h2, sub_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw_I]; refine sum_eq_zero fun u _ ↦ ?_
      by_cases hu : homSiteGen N k (idxEquiv N z) (idxEquiv N u) = 0; · simp [hu]
      have h_en_u : IsTASEPEnabled k u := by
        rw [homSiteGen_idxEquiv] at hu; split_ifs at hu with h1 h2
        · exact (isTASEPEnabled_def _ _).mpr ⟨z, h1⟩
        · exact h2.2
        · exact absurd rfl hu
      rw [ih hA' hsub' T' u hm']
      by_cases hw_I' : ∀ i ∈ I', w i = x i
      · have hno := eval_mismatch_zero hN hA hB hsub hcAB hc_corner hw_I hw_I' h_en_u
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hw_I' h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hno, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw_I', mul_zero]
/-- Full matrix entry formula for any multiset Young tableau `ℓ : MultisetTableau (A \ B) n`
(`1 ≤ N`, `B ⊆ A`). -/
theorem evalGenWord_multisetTableau_idxEquiv {N : ℕ} (hN : 1 ≤ N) {A B : Diagram}
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) (hsub : B ⊆ A)
    {n : ℕ} (ℓ : MultisetTableau (A \ B) n) (z w : Config N) :
    let x := outlineToConfig N (diagramOutline hB)
    let y := outlineToConfig N (diagramOutline hA)
    let I := activeSiteSet N (A \ B)
    let q : Config N := fun i ↦ if i ∈ I then y i else w i
    evalGenWord (wordOfMultisetTableau N ℓ) (idxEquiv N z) (idxEquiv N w) =
      if (∀ i ∈ I, w i = x i) then
        if ∃ S ⊆ cornerGenLabels N (A \ B),
            (∀ k ∈ S, IsRevMoveEnabled k q) ∧ z = applyReverseMoves N S q
        then (-1 : ℝ) ^ (n - (A \ B).card + revMoveCount z q) else 0
      else 0 := by
  classical
  have ⟨e₀, he₀⟩ := Equiv.exists_isLinearExtension ↥(A \ B)
  let T : SYT (A \ B) := (sytEquivLinearExtension (A \ B)).symm ⟨e₀, he₀⟩
  have hs : ↑(A \ B) ⊆ infiniteStrip (N + 1) :=
    fun p hp ↦ (isStripDiagram_iff.mp hA).1 (mem_sdiff.mp (mem_coe.mp hp)).1
  have h2 := congrArg (fun M : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ ↦
    M (idxEquiv N z) (idxEquiv N w)) (evalGenWord_wordOfMultisetTableau_eq_syt hs ℓ T)
  rw [h2, Matrix.smul_apply, smul_eq_mul, evalGenWord_syt_idxEquiv hN hA hB hsub T z w]
  dsimp only; split_ifs with hw hex <;> [rw [pow_add]; simp; simp]

/-! ### 5. Non-minimal and minimal skew-diagram matrix entry lemmas and errata witnesses -/
private lemma diagHeight_lt_of_ssubset {N : ℕ} {ξ η : Outline N} {A B A₀ B₀ : Diagram}
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) (hsub : B ⊆ A)
    (hBout : diagramOutline hB = ξ) (hAout : diagramOutline hA = η)
    (hA₀ : IsStripDiagram (N + 1) A₀) (hB₀ : IsStripDiagram (N + 1) B₀) (hsub₀ : B₀ ⊆ A₀)
    (hBout₀ : diagramOutline hB₀ = ξ) (hAout₀ : diagramOutline hA₀ = η)
    (hlt : (A₀ \ B₀).card < (A \ B).card) :
    ∀ k : Fin (N + 1), diagHeight (N + 1) B k < diagHeight (N + 1) A k := by
  let S (ζ : Outline N) (k : Fin (N + 1)) : ℤ :=
    ∑ i : Fin N, if k.val ≤ i.val then ((outlineToConfig N ζ i).val : ℤ) else 0
  have hd (C₁ C₂ : Diagram) (h1 : IsStripDiagram (N + 1) C₁) (h2 : IsStripDiagram (N + 1) C₂)
      (o1 : diagramOutline h1 = η) (o2 : diagramOutline h2 = ξ) (k : Fin (N + 1)) :
      (diagHeight (N + 1) C₁ k : ℤ) - (diagHeight (N + 1) C₂ k : ℤ) =
        ((diagHeight (N + 1) C₁ ⟨N, Nat.lt_succ_self N⟩ : ℤ) -
          (diagHeight (N + 1) C₂ ⟨N, Nat.lt_succ_self N⟩ : ℤ)) + (S η k - S ξ k) := by
    have e1 := congrArg (Nat.cast (R := ℤ)) (diagHeight_eq_last_add_sum h1 k)
    have e2 := congrArg (Nat.cast (R := ℤ)) (diagHeight_eq_last_add_sum h2 k)
    rw [o1] at e1; rw [o2] at e2; push_cast at e1 e2
    change _ = _ + S η k at e1; change _ = _ + S ξ k at e2; linarith
  have hc (C₁ C₂ : Diagram) (h1 : IsStripDiagram (N + 1) C₁) (h2 : IsStripDiagram (N + 1) C₂)
      (o1 : diagramOutline h1 = η) (o2 : diagramOutline h2 = ξ) (hs : C₂ ⊆ C₁) :
      ((C₁ \ C₂).card : ℤ) = ((N + 1 : ℤ) * ((diagHeight (N + 1) C₁ ⟨N, Nat.lt_succ_self N⟩ : ℤ) -
        (diagHeight (N + 1) C₂ ⟨N, Nat.lt_succ_self N⟩ : ℤ))) + ∑ k, (S η k - S ξ k) := by
    have a := congrArg (Nat.cast (R := ℤ)) (card_eq_sum_diagHeight h1)
    have b := congrArg (Nat.cast (R := ℤ)) (card_eq_sum_diagHeight h2)
    have c := congrArg (Nat.cast (R := ℤ)) (card_sdiff_add_card_eq_card hs)
    push_cast at a b c
    have hs' : ((C₁ \ C₂).card : ℤ) =
        ∑ k : Fin (N + 1), ((diagHeight (N + 1) C₁ k : ℤ) - (diagHeight (N + 1) C₂ k : ℤ)) := by
      rw [sum_sub_distrib, ← a, ← b]; linarith
    rw [hs', sum_congr rfl fun k _ ↦ hd C₁ C₂ h1 h2 o1 o2 k, sum_add_distrib, sum_const,
      card_univ, Fintype.card_fin]; simp
  have h1 := hc A B hA hB hAout hBout hsub; have h0 := hc A₀ B₀ hA₀ hB₀ hAout₀ hBout₀ hsub₀
  have hltZ := Int.ofNat_lt.mpr hlt; have hNpos : (0 : ℤ) < (N + 1 : ℤ) := by omega
  have hlast : (diagHeight (N + 1) A₀ ⟨N, Nat.lt_succ_self N⟩ : ℤ) -
      (diagHeight (N + 1) B₀ ⟨N, Nat.lt_succ_self N⟩ : ℤ) <
      (diagHeight (N + 1) A ⟨N, Nat.lt_succ_self N⟩ : ℤ) -
        (diagHeight (N + 1) B ⟨N, Nat.lt_succ_self N⟩ : ℤ) := by nlinarith
  intro k; have := Int.ofNat_le.mpr ((subset_iff_diagHeight_le hA₀ hB₀).mp hsub₀ k)
  have := hd A B hA hB hAout hBout k; have := hd A₀ B₀ hA₀ hB₀ hAout₀ hBout₀ k; omega
private lemma isRevMoveEnabled_eq_cornerGenLabels_of_subset {N : ℕ} (hN : 1 ≤ N)
    {A B : Diagram} (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) {q : Config N}
    (hqI : ∀ i ∈ activeSiteSet N (A \ B), q i = outlineToConfig N (diagramOutline hA) i)
    {k : Fin (N + 1)} (hkq : IsRevMoveEnabled k q)
    (hkms : moveSites N k ⊆ activeSiteSet N (A \ B)) : k ∈ cornerGenLabels N (A \ B) := by
  have hL : ∀ hk0 : 0 < k.val,
      diagHeight (N + 1) A ⟨k.val - 1, by omega⟩ = diagHeight (N + 1) A k := fun hk0 ↦ by
    let r : Fin N := ⟨k.val - 1, by omega⟩
    have hr : r ∈ activeSiteSet N (A \ B) := hkms (mem_moveSites.mpr (Or.inr (by dsimp [r]; omega)))
    have hq0 := (((isRevMoveEnabled_iff_forall k q).mp hkq).2 r).2 (by dsimp [r]; omega)
    have h0 : (outlineToConfig N (diagramOutline hA) r).val = 0 := by rw [← hqI r hr, hq0]; rfl
    rw [outlineToConfig_diagramOutline_val] at h0
    have hs := (isValidHeightProfile_iff.mp (isValidHeightProfile_diagHeight hA)).2 r
    rw [show r.castSucc = ⟨k.val - 1, by omega⟩ from rfl,
      show r.succ = k from Fin.ext (by simp [r]; omega)] at hs h0; omega
  have hR : ∀ hkN : k.val < N,
      diagHeight (N + 1) A k = diagHeight (N + 1) A ⟨k.val + 1, by omega⟩ + 1 := fun hkN ↦ by
    let r : Fin N := ⟨k.val, hkN⟩
    have hr : r ∈ activeSiteSet N (A \ B) := hkms (mem_moveSites.mpr (Or.inl rfl))
    have hq1 := (((isRevMoveEnabled_iff_forall k q).mp hkq).2 r).1 rfl
    have h1 : (outlineToConfig N (diagramOutline hA) r).val = 1 := by rw [← hqI r hr, hq1]; rfl
    rw [outlineToConfig_diagramOutline_val] at h1
    change diagHeight (N + 1) A r.castSucc - diagHeight (N + 1) A r.succ = 1 at h1
    rw [show r.castSucc = k from rfl, show r.succ = ⟨k.val + 1, by omega⟩ from rfl] at h1; omega
  have hlt : diagHeight (N + 1) B k < diagHeight (N + 1) A k := by
    have hB_le := (isValidHeightProfile_iff.mp (isValidHeightProfile_diagHeight hB)).2
    have hlt_c {d : ℤ × ℤ} (hd : d ∈ A \ B) (j : Fin (N + 1)) (hj : d.2 - d.1 = (j : ℤ)) :
        diagHeight (N + 1) B j < diagHeight (N + 1) A j := by
      by_contra! hle
      obtain ⟨j', hj', _, hltA⟩ := mem_diagramOfHeights.mp
        (eq_diagramOfHeights_diagHeight hA ▸ (mem_sdiff.mp hd).1)
      obtain rfl : j' = j := Fin.ext (by omega)
      exact (mem_sdiff.mp hd).2 (eq_diagramOfHeights_diagHeight hB ▸ mem_diagramOfHeights.mpr
        ⟨j', hj, (mem_infiniteStrip.mp ((isStripDiagram_iff.mp hA).1 (mem_sdiff.mp hd).1)).1,
          by omega⟩)
    by_cases hkN : k.val < N
    · obtain ⟨d, hd, hdk⟩ := mem_activeSiteSet.mp
        (hkms (mem_moveSites.mpr (Or.inl (rfl : (⟨k.val, hkN⟩ : Fin N).val = k.val))))
      have hd_sub := (cellGenLabel_val_of_mem_infiniteStrip ((isStripDiagram_iff.mp hA).1
        (mem_sdiff.mp hd).1)).symm
      rcases hdk with h1 | h2
      · exact hlt_c hd k (by rw [hd_sub, h1])
      · have := hlt_c hd ⟨k.val + 1, by omega⟩ (by rw [hd_sub, h2]); have := hR hkN
        have h3 := (hB_le ⟨k.val, hkN⟩).2
        rw [show (⟨k.val, hkN⟩ : Fin N).castSucc = k from rfl,
          show (⟨k.val, hkN⟩ : Fin N).succ = ⟨k.val + 1, by omega⟩ from rfl] at h3; omega
    · obtain rfl : k = Fin.last N := Fin.ext (by simp; omega)
      obtain ⟨d, hd, hdk⟩ := mem_activeSiteSet.mp (hkms (mem_moveSites.mpr
        (Or.inr (show (⟨N - 1, by omega⟩ : Fin N).val + 1 = (Fin.last N).val by simp; omega))))
      have hd_sub := (cellGenLabel_val_of_mem_infiniteStrip ((isStripDiagram_iff.mp hA).1
        (mem_sdiff.mp hd).1)).symm
      rcases hdk with h1 | h2
      · have := hlt_c hd ⟨N - 1, by omega⟩ (by rw [hd_sub, h1]); have h2' := hL (by simp; omega)
        have h3 := (hB_le ⟨N - 1, by omega⟩).1
        rw [show (⟨N - 1, by omega⟩ : Fin N).castSucc = ⟨N - 1, by omega⟩ from rfl,
          show (⟨N - 1, by omega⟩ : Fin N).succ = Fin.last N from Fin.ext (by simp; omega)] at h3
        rw [show (⟨(Fin.last N).val - 1, by omega⟩ : Fin (N + 1)) = ⟨N - 1, by omega⟩ from
          Fin.ext (by simp)] at h2'; omega
      · exact hlt_c hd (Fin.last N) (by rw [hd_sub, h2]; simp; omega)
  let c : ℤ × ℤ := ((diagHeight (N + 1) A k : ℤ) - 1, (diagHeight (N + 1) A k : ℤ) - 1 + (k : ℤ))
  have hc := (isCorner_sdiff_iff_diagHeight hN hA hB).mpr ⟨k, rfl, hlt, hL, hR⟩
  exact mem_cornerGenLabels.mpr ⟨c, (isCorner_iff.mp hc).1, hc,
    cellGenLabel_eq_of_eq hA (mem_sdiff.mp (isCorner_iff.mp hc).1).1 rfl⟩
/-- Non-minimal skew-diagram matrix entry formula: when `D = A \ B` strictly contains another
diagram `D₀ ∈ rawSkewDiagrams N ξ η`, all diagonals satisfy `diagHeight B k < diagHeight A k`,
`I_D = Finset.univ`, `w = x`, `q = y`, and the matrix entry is nonzero precisely for
`z ∈ reverseNeighborhood y`. -/
theorem evalGenWord_nonminimal_skew {N : ℕ} (hN : 1 ≤ N) {ξ η : Outline N} {A B D₀ : Diagram}
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) (hsub : B ⊆ A)
    (hBout : diagramOutline hB = ξ) (hAout : diagramOutline hA = η)
    (hD₀ : D₀ ∈ rawSkewDiagrams N ξ η) (hss : D₀ ⊂ A \ B)
    {n : ℕ} (ℓ : MultisetTableau (A \ B) n) (z w : Config N) :
    let x := outlineToConfig N ξ
    let y := outlineToConfig N η
    let _ : Decidable (z ∈ reverseNeighborhood y) := Classical.propDecidable _
    evalGenWord (wordOfMultisetTableau N ℓ) (idxEquiv N z) (idxEquiv N w) =
      if w = x then
        if z ∈ reverseNeighborhood y then (-1 : ℝ) ^ (n - (A \ B).card + revMoveCount z y) else 0
      else 0 := by
  classical
  obtain ⟨A₀, B₀, hA₀, hB₀, hsub₀, hBout₀, hAout₀, rfl⟩ := mem_rawSkewDiagrams.mp hD₀
  have hlt := diagHeight_lt_of_ssubset hA hB hsub hBout hAout hA₀ hB₀ hsub₀ hBout₀ hAout₀
    (card_lt_card hss)
  have hI : activeSiteSet N (A \ B) = univ := by
    ext i; simp only [mem_univ, iff_true, mem_activeSiteSet]
    let c : ℤ × ℤ := ((diagHeight (N + 1) A i.castSucc : ℤ) - 1,
      (diagHeight (N + 1) A i.castSucc : ℤ) - 1 + (i.castSucc : ℤ))
    have hc : c ∈ A \ B := by
      have h1 := (isValidHeightProfile_diagHeight hA).one_le i.castSucc; have := hlt i.castSucc
      refine mem_sdiff.mpr ⟨eq_diagramOfHeights_diagHeight hA ▸ mem_diagramOfHeights.mpr
        ⟨i.castSucc, by dsimp [c]; ring, by dsimp [c]; omega, by dsimp [c]; omega⟩, fun hm ↦ ?_⟩
      obtain ⟨j, hd, _, hltB⟩ := mem_diagramOfHeights.mp (eq_diagramOfHeights_diagHeight hB ▸ hm)
      have hdiff : c.2 - c.1 = (i.castSucc : ℤ) := by dsimp [c]; ring
      have hjeq : j = i.castSucc := Fin.ext (by rw [hdiff] at hd; simpa using hd.symm)
      subst hjeq; dsimp [c] at hltB; omega
    refine ⟨c, hc, Or.inl ?_⟩
    rw [cellGenLabel_eq_of_eq hA (mem_sdiff.mp hc).1 (rfl : c = _)]; rfl
  rw [evalGenWord_multisetTableau_idxEquiv hN hA hB hsub ℓ z w]
  have hq : (fun i : Fin N ↦ if i ∈ activeSiteSet N (A \ B) then
      outlineToConfig N (diagramOutline hA) i else w i) = outlineToConfig N η := by
    ext i; simp [hI, hAout]
  change (if ∀ i ∈ activeSiteSet N (A \ B), w i = outlineToConfig N (diagramOutline hB) i then
    if ∃ S ⊆ cornerGenLabels N (A \ B), (∀ k ∈ S, IsRevMoveEnabled k _) ∧
      z = applyReverseMoves N S _ then _ else 0 else 0) = _
  rw [hq, hBout]
  have hwx : (∀ i ∈ activeSiteSet N (A \ B), w i = outlineToConfig N ξ i) ↔
      w = outlineToConfig N ξ := by simp [hI, funext_iff]
  have hzrev : (∃ S ⊆ cornerGenLabels N (A \ B),
      (∀ k ∈ S, IsRevMoveEnabled k (outlineToConfig N η)) ∧
        z = applyReverseMoves N S (outlineToConfig N η)) ↔
      z ∈ reverseNeighborhood (outlineToConfig N η) :=
    ⟨fun ⟨S, _, hS, hz⟩ ↦ ⟨S, hS, hz⟩, fun ⟨S, hS, hz⟩ ↦ ⟨S, fun k hk ↦
      isRevMoveEnabled_eq_cornerGenLabels_of_subset hN hA hB (fun i _ ↦ by simp [hAout])
        (hS k hk) (fun i _ ↦ hI ▸ mem_univ i), hS, hz⟩⟩
  simp only [hwx, hzrev]
/-- Minimal skew-diagram matrix entry formula: for any skew strip diagram `A \ B` (`1 ≤ N`, `B ⊆ A`)
with outlines `(ξ, η)`, the matrix entry is nonzero precisely when `(w, q) ∈ configPairSet x y I_D`
and `z ∈ reverseNeighborhoodOn q I_D`, where `q i = if i ∈ I_D then y i else w i` and sign
exponent is `n - |A \ B| + revMoveCount z q`. -/
theorem evalGenWord_minimal_skew {N : ℕ} (hN : 1 ≤ N) {ξ η : Outline N} {A B : Diagram}
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) (hsub : B ⊆ A)
    (hBout : diagramOutline hB = ξ) (hAout : diagramOutline hA = η)
    {n : ℕ} (ℓ : MultisetTableau (A \ B) n) (z w : Config N) :
    let x := outlineToConfig N ξ
    let y := outlineToConfig N η
    let I := activeSiteSet N (A \ B)
    let q : Config N := fun i ↦ if i ∈ I then y i else w i
    let _ : Decidable ((w, q) ∈ configPairSet x y I) := Classical.propDecidable _
    let _ : Decidable (z ∈ reverseNeighborhoodOn q I) := Classical.propDecidable _
    evalGenWord (wordOfMultisetTableau N ℓ) (idxEquiv N z) (idxEquiv N w) =
      if (w, q) ∈ configPairSet x y I then
        if z ∈ reverseNeighborhoodOn q I then (-1 : ℝ) ^ (n - (A \ B).card + revMoveCount z q)
        else 0
      else 0 := by
  classical
  rw [evalGenWord_multisetTableau_idxEquiv hN hA hB hsub ℓ z w]
  let I := activeSiteSet N (A \ B)
  let q : Config N := fun i ↦ if i ∈ I then outlineToConfig N η i else w i
  have h_pair : (∀ i ∈ I, w i = outlineToConfig N ξ i) ↔
      (w, q) ∈ configPairSet (outlineToConfig N ξ) (outlineToConfig N η) I := by
    simp only [mem_configPairSet, q]
    exact ⟨fun h ↦ ⟨fun i hi ↦ ⟨h i hi, by simp [hi]⟩, fun i hi ↦ by simp [hi]⟩,
      fun ⟨h, _⟩ i hi ↦ (h i hi).1⟩
  have hq : (fun i : Fin N ↦ if i ∈ I then outlineToConfig N (diagramOutline hA) i else w i) = q :=
    by ext i; simp [q, hAout]
  have h_rev : (∃ S ⊆ cornerGenLabels N (A \ B),
      (∀ k ∈ S, IsRevMoveEnabled k q) ∧ z = applyReverseMoves N S q) ↔
      z ∈ reverseNeighborhoodOn q I :=
    ⟨fun ⟨S, hSC, hSq, hz⟩ ↦ ⟨S, fun k hk ↦ ⟨hSq k hk, by
      obtain ⟨d, hd, _, rfl⟩ := mem_cornerGenLabels.mp (hSC hk)
      exact fun r hr ↦ mem_activeSiteSet.mpr ⟨d, hd,
        (mem_moveSites.mp hr).elim (fun e ↦ Or.inl e.symm) (fun e ↦ Or.inr e.symm)⟩⟩, hz⟩,
    fun ⟨S, hS, hz⟩ ↦ ⟨S, fun k hk ↦ isRevMoveEnabled_eq_cornerGenLabels_of_subset hN hA hB
      (fun i hi ↦ by dsimp only [q]; simp [show i ∈ I from hi, hAout]) (hS k hk).1 (hS k hk).2,
      fun k hk ↦ (hS k hk).1, hz⟩⟩
  change (if ∀ i ∈ I, w i = outlineToConfig N (diagramOutline hB) i then
    if ∃ S ⊆ cornerGenLabels N (A \ B), (∀ k ∈ S, IsRevMoveEnabled k _) ∧
      z = applyReverseMoves N S _ then _ else 0 else 0) =
    if (w, q) ∈ configPairSet (outlineToConfig N ξ) (outlineToConfig N η) I then
      if z ∈ reverseNeighborhoodOn q I then (-1 : ℝ) ^ (n - (A \ B).card + revMoveCount z q)
      else 0
    else 0
  rw [hq, hBout]; by_cases hp : ∀ i ∈ I, w i = outlineToConfig N ξ i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h,
      ite_eq_left_iff.mpr fun h ↦ absurd (h_pair.mp hp) h]
    by_cases hr : z ∈ reverseNeighborhoodOn q I
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (h_rev.mpr hr) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hr h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (h_rev.mp h) hr,
        ite_eq_right_iff.mpr fun h ↦ absurd h hr]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp,
      ite_eq_right_iff.mpr fun h ↦ absurd (h_pair.mpr h) hp]
/-- Boundary $\ell_1$-distance discrepancy counterexample: for `N = 1`, `y = ![1]`, `z = ![0]`,
`z ∈ reverseNeighborhood y` has `revMoveCount z y = 1`, whereas
$\frac{1}{2}\|y - z\|_1 = \frac{1}{2} \ne 1$. -/
theorem errata_l1_half_distance_counterexample :
    let y : Config 1 := ![1]
    let z : Config 1 := ![0]
    z ∈ reverseNeighborhood y ∧ revMoveCount z y = 1 ∧
      (∑ i : Fin 1, (|(z i : ℤ) - (y i : ℤ)| : ℝ)) / 2 ≠ (revMoveCount z y : ℝ) := by
  have hrev : (![0] : Config 1) ∈ reverseNeighborhood (![1] : Config 1) :=
    ⟨{0}, fun k hk ↦ by rw [mem_singleton.mp hk, isRevMoveEnabled_zero_iff zero_lt_one]; rfl,
      by ext r; fin_cases r; simp [applyReverseMoves]⟩
  have hcnt : revMoveCount (![0] : Config 1) (![1] : Config 1) = 1 := by
    have hf : (univ.filter fun i : Fin 1 ↦ (![0] : Config 1) i = 1 ∧ (![1] : Config 1) i = 0) =
        ∅ := filter_eq_empty_iff.mpr fun i _ h ↦ by fin_cases i; simp at h
    rw [revMoveCount, hf, card_empty, zero_add]; simp
  refine ⟨hrev, hcnt, ?_⟩; rw [hcnt]; norm_num
/-- Boundary index-set discrepancy counterexample: for `N = 1` and `D = {(0, 0)}`, generator `h₀`
(`cellGenLabel 1 (0, 0) = 0`) acts on boundary site `0 ∈ activeSiteSet 1 D`, whereas restricting to
$2 \le i \le N$ omits site `0` (`1` in 1-based indexing). -/
theorem errata_index_set_boundary_counterexample :
    let D : Diagram := {(0, 0)}
    (0 : Fin 1) ∈ activeSiteSet 1 D := by simp [activeSiteSet, cellGenLabel]

end Papers.arxiv_2605_29520
