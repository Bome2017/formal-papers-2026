module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Luc Baril, José L. Ramírez, Samuel
   Ramírez, "Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections",
   arXiv:2609.30097, https://arxiv.org/abs/2609.30097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import PaperLib.Combinatorics.Enumerative.Krattenthaler

/-!
# Dyck-Path Bijection for Nonnegative Integer Sequences

This module formalizes the sequence statistics, labeled Dyck paths, and Lemma 3.1 from Section 3
of Jean-Luc Baril, José L. Ramírez, and Samuel
Ramírez, *Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections*
(`arXiv:2609.30097`), under standard Lean axioms. The `UUσDD`-factor characterization of `lv`, the
binary-tree interpretation, Theorem 3.2, and concrete
examples follow in `Papers.arxiv_2609_30097.DyckPolyominoBijection`.

## Main declarations
- `Papers.arxiv_2609_30097.seqExc`, `Papers.arxiv_2609_30097.seqAsc`,
  `Papers.arxiv_2609_30097.seqLev`, `Papers.arxiv_2609_30097.seqRlmin`,
  `Papers.arxiv_2609_30097.seqSetA`: sequence statistics and $\mathcal{A}_{\ell,r}$.
- `Papers.arxiv_2609_30097.dyckPeaks`, `Papers.arxiv_2609_30097.dyckReturns`,
  `Papers.arxiv_2609_30097.IsPrimitiveDyck`, `Papers.arxiv_2609_30097.LabeledDyckPath`,
  `Papers.arxiv_2609_30097.labeledDyckSetD`, `Papers.arxiv_2609_30097.deltaLabel`,
  `Papers.arxiv_2609_30097.LabeledDyckPath.lv`: Dyck path statistics and $\mathcal{D}_{\ell,r}$.
- `Papers.arxiv_2609_30097.listMin`, `Papers.arxiv_2609_30097.rightmostMinIdx`,
  `Papers.arxiv_2609_30097.listMinRec`, `Papers.arxiv_2609_30097.phiFun`,
  `Papers.arxiv_2609_30097.phiInv`, `Papers.arxiv_2609_30097.phiEquiv`,
  `Papers.arxiv_2609_30097.card_seqSetA`: Lemma 3.1, statistic
  preservation, initial label identity, and cardinality $C_\ell \binom{r + \ell - 1}{\ell - 1}$.

## Source correspondence
- `main-2.tex` Section 3 (`lines 921–1233`): `seqExc`, `seqAsc`,
  `seqLev`, `seqRlmin`, `seqSetA`, `dyckPeaks`, `dyckReturns`, `IsPrimitiveDyck`,
  `LabeledDyckPath`, `labeledDyckSetD`, `deltaLabel`, `LabeledDyckPath.lv`, `phiFun`, `phiInv`,
  `phiEquiv`, `semilength_phiFun`, `weight_phiFun`, `head_labels_phiFun`, `dyckPeaks_phiFun`,
  `seqAsc_eq_dyckPeaks_sub_one`, `seqRlmin_eq_dyckReturns_phiFun`, `seqLev_eq_lv_phiFun`,
  `card_seqSetA`.

## Formalization Notes
None.
-/

@[expose] public section

open Combinatorics

namespace Papers.arxiv_2609_30097

section SequenceStatistics

/-- The excess $\mathrm{exc}(\mathbf{a}) = a_1 + \sum_{j=2}^\ell (a_j - a_{j-1} - 1)_+$ of a
nonnegative integer sequence (with `seqExc [] = 0`). -/
def seqExc (a : List ℕ) : ℕ :=
  a.headD 0 + ∑ j ∈ Finset.range (a.length - 1), (a.getD (j + 1) 0 - a.getD j 0 - 1)

/-- Definitional unfolding of `seqExc`. -/
lemma seqExc_def (a : List ℕ) :
    seqExc a = a.headD 0 +
      ∑ j ∈ Finset.range (a.length - 1), (a.getD (j + 1) 0 - a.getD j 0 - 1) := rfl

@[simp, grind =] lemma seqExc_nil : seqExc [] = 0 := by simp [seqExc_def]
@[simp, grind =] lemma seqExc_singleton (x : ℕ) : seqExc [x] = x := by simp [seqExc_def]

/-- The number of ascents $\mathrm{asc}(\mathbf{a}) = |\{j : a_j < a_{j+1}\}|$. -/
def seqAsc (a : List ℕ) : ℕ :=
  ((Finset.range (a.length - 1)).filter fun j ↦ a.getD j 0 < a.getD (j + 1) 0).card

/-- Definitional unfolding of `seqAsc`. -/
lemma seqAsc_def (a : List ℕ) :
    seqAsc a =
      ((Finset.range (a.length - 1)).filter fun j ↦ a.getD j 0 < a.getD (j + 1) 0).card := rfl

@[simp, grind =] lemma seqAsc_nil : seqAsc [] = 0 := by simp [seqAsc_def]
@[simp, grind =] lemma seqAsc_singleton (x : ℕ) : seqAsc [x] = 0 := by simp [seqAsc_def]

/-- The number of levels $\mathrm{lev}(\mathbf{a}) = |\{j : a_j = a_{j+1}\}|$. -/
def seqLev (a : List ℕ) : ℕ :=
  ((Finset.range (a.length - 1)).filter fun j ↦ a.getD j 0 = a.getD (j + 1) 0).card

/-- Definitional unfolding of `seqLev`. -/
lemma seqLev_def (a : List ℕ) :
    seqLev a =
      ((Finset.range (a.length - 1)).filter fun j ↦ a.getD j 0 = a.getD (j + 1) 0).card := rfl

@[simp, grind =] lemma seqLev_nil : seqLev [] = 0 := by simp [seqLev_def]
@[simp, grind =] lemma seqLev_singleton (x : ℕ) : seqLev [x] = 0 := by simp [seqLev_def]

/-- The number of strict right-to-left minima $\mathrm{rlmin}(\mathbf{a})$: entries strictly
smaller than every entry to their right. -/
def seqRlmin (a : List ℕ) : ℕ :=
  ((Finset.range a.length).filter fun i ↦ ∀ j < a.length, i < j → a.getD i 0 < a.getD j 0).card

/-- Definitional unfolding of `seqRlmin`. -/
lemma seqRlmin_def (a : List ℕ) :
    seqRlmin a =
      ((Finset.range a.length).filter fun i ↦
        ∀ j < a.length, i < j → a.getD i 0 < a.getD j 0).card := rfl

@[simp, grind =] lemma seqRlmin_nil : seqRlmin [] = 0 := by simp [seqRlmin_def]
@[simp, grind =] lemma seqRlmin_singleton (x : ℕ) : seqRlmin [x] = 1 := by simp [seqRlmin_def]

private lemma list_getD_eq_getElem :
    ∀ (l : List ℕ) (k : ℕ) (hk : k < l.length), l.getD k 0 = l[k]
  | _ :: _, 0, _ => rfl
  | _ :: t, k + 1, hk => list_getD_eq_getElem t k (by simpa using hk)

private lemma list_getD_append_left {l₁ l₂ : List ℕ} {k : ℕ} (hk : k < l₁.length) :
    (l₁ ++ l₂).getD k 0 = l₁.getD k 0 := by
  rw [list_getD_eq_getElem _ _ (by simp; omega), list_getD_eq_getElem _ _ hk,
    List.getElem_append_left hk]

private lemma list_getD_append_right {l₁ l₂ : List ℕ} {k : ℕ} (hk : l₁.length ≤ k)
    (hk' : k < l₁.length + l₂.length) :
    (l₁ ++ l₂).getD k 0 = l₂.getD (k - l₁.length) 0 := by
  rw [list_getD_eq_getElem _ _ (by simp; omega), list_getD_eq_getElem _ _ (by omega),
    List.getElem_append_right hk]

private lemma list_getD_map_add (c : ℕ) (l : List ℕ) {k : ℕ} (hk : k < l.length) :
    (l.map (c + ·)).getD k 0 = c + l.getD k 0 := by
  rw [list_getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, list_getD_eq_getElem _ _ hk]

private lemma card_filter_range_add (n m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (n + m)).filter P).card = ((Finset.range n).filter P).card +
      ((Finset.range m).filter fun j ↦ P (n + j)).card := by
  have hunion : (Finset.range (n + m)).filter P = ((Finset.range n).filter P) ∪
      (((Finset.range m).filter fun j ↦ P (n + j)).image (n + ·)) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    refine ⟨fun ⟨hj, hPj⟩ ↦ ?_, ?_⟩
    · by_cases hlt : j < n
      · exact Or.inl ⟨hlt, hPj⟩
      · exact Or.inr ⟨j - n, ⟨by omega, by rwa [show n + (j - n) = j by omega]⟩, by omega⟩
    · rintro (⟨hlt, hPj⟩ | ⟨k, ⟨hk, hPk⟩, rfl⟩); exacts [⟨by omega, hPj⟩, ⟨by omega, hPk⟩]
  have hdisj : Disjoint ((Finset.range n).filter P)
      (((Finset.range m).filter fun j ↦ P (n + j)).image (n + ·)) := by
    rw [Finset.disjoint_left]; intro j hj₁ hj₂; rw [Finset.mem_filter, Finset.mem_range] at hj₁
    rw [Finset.mem_image] at hj₂; obtain ⟨_, _, rfl⟩ := hj₂; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]

/-- Every entry `a[k]` of a nonnegative sequence satisfies `a[k] ≤ seqExc a + k`. -/
lemma getElem_le_seqExc_add {a : List ℕ} {k : ℕ} (hk : k < a.length) : a[k] ≤ seqExc a + k := by
  have hget : ∀ m (hm : m < a.length),
      a[m] ≤ a.headD 0 + (∑ j ∈ Finset.range m, (a.getD (j + 1) 0 - a.getD j 0 - 1)) + m := by
    intro m; induction m with
    | zero => intro hm; cases a with | nil => simp at hm | cons _ _ => simp
    | succ m ih =>
      intro hm; have hih := ih (by omega)
      rw [Finset.sum_range_succ, list_getD_eq_getElem a (m + 1) hm,
        list_getD_eq_getElem a m (by omega)]; omega
  have hsub : ∑ j ∈ Finset.range k, (a.getD (j + 1) 0 - a.getD j 0 - 1) ≤
      ∑ j ∈ Finset.range (a.length - 1), (a.getD (j + 1) 0 - a.getD j 0 - 1) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h1 := hget k hk; rw [seqExc_def]; omega

/-- Every entry of `a` is bounded above by `seqExc a + a.length`. -/
lemma mem_le_seqExc_add_length {a : List ℕ} {x : ℕ} (hx : x ∈ a) : x ≤ seqExc a + a.length := by
  rw [List.mem_iff_getElem] at hx; obtain ⟨k, hk, rfl⟩ := hx
  exact (getElem_le_seqExc_add hk).trans (by omega)

/-- Finite set of all `List ℕ` of length `n` with every entry `≤ B`. -/
def listsOfLenLe (B : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (Finset.range (B + 1)).biUnion fun a ↦ (listsOfLenLe B n).image (a :: ·)

private lemma mem_listsOfLenLe {B n : ℕ} {l : List ℕ} :
    l ∈ listsOfLenLe B n ↔ l.length = n ∧ ∀ x ∈ l, x ≤ B := by
  induction n generalizing l with
  | zero =>
    simp only [listsOfLenLe, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨by rintro rfl; exact ⟨rfl, by simp⟩, by rintro ⟨rfl, _⟩; rfl⟩
  | succ n ih =>
    simp only [listsOfLenLe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, ih]
    refine ⟨?_, fun ⟨hlen, hmem⟩ ↦ ?_⟩
    · rintro ⟨a, ha, t, ⟨htlen, htmem⟩, rfl⟩
      exact ⟨by simp [htlen], fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'; exacts [by omega, htmem x hx']⟩
    · cases l with
      | nil => simp at hlen
      | cons a t =>
        exact ⟨a, by have := hmem a List.mem_cons_self; omega, t,
          ⟨by simpa using hlen, fun x hx ↦ hmem x (List.mem_cons_of_mem a hx)⟩, rfl⟩

/-- The finite set $\mathcal{A}_{\ell,r}$ of all sequences $\mathbf{a} \in \mathbb{N}^\ell$ with
$\mathrm{exc}(\mathbf{a}) = r$. -/
def seqSetA (ℓ r : ℕ) : Finset (List ℕ) :=
  (listsOfLenLe (r + ℓ) ℓ).filter fun a ↦ seqExc a = r

/-- Definitional unfolding of `seqSetA`. -/
lemma seqSetA_def (ℓ r : ℕ) :
    seqSetA ℓ r = (listsOfLenLe (r + ℓ) ℓ).filter fun a ↦ seqExc a = r := rfl

/-- Membership characterization of `seqSetA ℓ r`: length `ℓ` and excess `r`. -/
@[simp, grind =] lemma mem_seqSetA {ℓ r : ℕ} {a : List ℕ} :
    a ∈ seqSetA ℓ r ↔ a.length = ℓ ∧ seqExc a = r := by
  simp only [seqSetA_def, Finset.mem_filter, mem_listsOfLenLe]
  exact ⟨fun ⟨⟨hlen, _⟩, hexc⟩ ↦ ⟨hlen, hexc⟩, fun ⟨hlen, hexc⟩ ↦
    ⟨⟨hlen, fun x hx ↦ by have := mem_le_seqExc_add_length hx; omega⟩, hexc⟩⟩

private def seqAssemble (ρ : ℕ) (aL aR : List ℕ) : List ℕ :=
  aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·)

private lemma decomp_spec (ρ : ℕ) (aL aR : List ℕ) :
    (seqAssemble ρ aL aR).length = aL.length + 1 + aR.length ∧
    (∀ {i}, i < aL.length → (seqAssemble ρ aL aR).getD i 0 = ρ + aL.getD i 0) ∧
    (seqAssemble ρ aL aR).getD aL.length 0 = ρ ∧
    (∀ {k}, k < aR.length →
      (seqAssemble ρ aL aR).getD (aL.length + 1 + k) 0 = ρ + 1 + aR.getD k 0) :=
  ⟨by simp [seqAssemble]; omega,
    fun hi ↦ by rw [seqAssemble, list_getD_append_left (by simp [hi]), list_getD_map_add _ _ hi],
    by rw [seqAssemble, list_getD_append_right (by simp) (by simp)]; simp,
    fun {k} hk ↦ by
      rw [seqAssemble, list_getD_append_right (by simp; omega) (by simp; omega),
        show aL.length + 1 + k - (aL.map (ρ + ·)).length = k + 1 by simp; omega,
        List.getD_cons_succ, list_getD_map_add _ _ hk]⟩

/-- Splitting `seqExc` on `a_L.map (ρ + ·) ++ ρ :: a_R.map (ρ + 1 + ·)`. -/
lemma seqExc_decomp (ρ : ℕ) (aL aR : List ℕ) :
    seqExc (aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·)) = ρ + seqExc aL + seqExc aR := by
  change seqExc (seqAssemble ρ aL aR) = _
  obtain ⟨hlen, hL, hM, hR⟩ := decomp_spec ρ aL aR
  have hLsum : ∑ j ∈ Finset.range aL.length,
      ((seqAssemble ρ aL aR).getD (j + 1) 0 - (seqAssemble ρ aL aR).getD j 0 - 1) =
      ∑ j ∈ Finset.range (aL.length - 1), (aL.getD (j + 1) 0 - aL.getD j 0 - 1) := by
    cases aL with
    | nil => simp
    | cons x t =>
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ, ← List.length_cons (a := x) (as := t), hM,
        hL (by simp), show ρ - (ρ + (x :: t).getD t.length 0) - 1 = 0 by omega, add_zero]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj; rw [hL (by simp; omega), hL (by simp; omega)]; omega
  have hRsum : ∑ j ∈ Finset.range aR.length,
      ((seqAssemble ρ aL aR).getD (aL.length + j + 1) 0 -
        (seqAssemble ρ aL aR).getD (aL.length + j) 0 - 1) = seqExc aR := by
    cases aR with
    | nil => simp
    | cons y t =>
      simp only [List.length_cons, seqExc_def, List.headD_cons, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ', add_zero, hM, hR (k := 0) (by simp)]
      simp only [List.getD_cons_zero, show ρ + 1 + y - ρ - 1 = y by omega]
      rw [add_comm]; refine congrArg (y + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [Finset.mem_range] at hj
      rw [show aL.length + (j + 1) + 1 = aL.length + 1 + (j + 1) by omega,
        show aL.length + (j + 1) = aL.length + 1 + j by omega,
        hR (by simp; omega), hR (by simp; omega)]; omega
  have hhead : (seqAssemble ρ aL aR).headD 0 = ρ + aL.headD 0 := by cases aL <;> simp [seqAssemble]
  rw [seqExc_def, show (seqAssemble ρ aL aR).length - 1 = aL.length + aR.length by omega,
    Finset.sum_range_add, hhead, hLsum, hRsum, seqExc_def aL]; omega

private lemma adjCount_decomp (R : ℕ → ℕ → Prop) [DecidableRel R]
    (hshift : ∀ c x y, R (c + x) (c + y) ↔ R x y) (ρ : ℕ) (aL aR : List ℕ) :
    ((Finset.range ((seqAssemble ρ aL aR).length - 1)).filter fun j ↦
      R ((seqAssemble ρ aL aR).getD j 0) ((seqAssemble ρ aL aR).getD (j + 1) 0)).card =
      ((Finset.range (aL.length - 1)).filter fun j ↦ R (aL.getD j 0) (aL.getD (j + 1) 0)).card +
      ((Finset.range (aR.length - 1)).filter fun j ↦ R (aR.getD j 0) (aR.getD (j + 1) 0)).card +
      (if aL ≠ [] ∧ R (aL.getD (aL.length - 1) 0) 0 then 1 else 0) +
      (if aR ≠ [] ∧ R 0 (aR.getD 0 0 + 1) then 1 else 0) := by
  obtain ⟨hlen, hL, hM, hR⟩ := decomp_spec ρ aL aR
  rw [show (seqAssemble ρ aL aR).length - 1 = aL.length + aR.length by omega, card_filter_range_add]
  have hLcard : ((Finset.range aL.length).filter fun j ↦
      R ((seqAssemble ρ aL aR).getD j 0) ((seqAssemble ρ aL aR).getD (j + 1) 0)).card =
      ((Finset.range (aL.length - 1)).filter fun j ↦ R (aL.getD j 0) (aL.getD (j + 1) 0)).card +
      if aL ≠ [] ∧ R (aL.getD (aL.length - 1) 0) 0 then 1 else 0 := by
    cases aL with
    | nil => simp
    | cons x t =>
      simp only [List.length_cons, Nat.add_sub_cancel, ne_eq, reduceCtorEq, not_false_eq_true,
        true_and]
      have hlast : R ((seqAssemble ρ (x :: t) aR).getD t.length 0)
          ((seqAssemble ρ (x :: t) aR).getD (t.length + 1) 0) ↔ R ((x :: t).getD t.length 0) 0 := by
        rw [hL (by simp), ← List.length_cons (a := x) (as := t), hM]
        simpa only [add_zero] using hshift ρ ((x :: t).getD t.length 0) 0
      have hpre : (Finset.range t.length).filter (fun j ↦
          R ((seqAssemble ρ (x :: t) aR).getD j 0) ((seqAssemble ρ (x :: t) aR).getD (j + 1) 0)) =
          (Finset.range t.length).filter fun j ↦ R ((x :: t).getD j 0) ((x :: t).getD (j + 1) 0) :=
        Finset.filter_congr fun j hj ↦ by
          rw [Finset.mem_range] at hj; rw [hL (by simp; omega), hL (by simp; omega), hshift]
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases h : R ((x :: t).getD t.length 0) 0
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hlast.mpr h) hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd h hn, Finset.card_insert_of_notMem (by simp), hpre]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd (hlast.mp hp) h,
          ite_eq_right_iff.mpr fun hp ↦ absurd hp h, hpre, add_zero]
  have hRcard : ((Finset.range aR.length).filter fun j ↦
      R ((seqAssemble ρ aL aR).getD (aL.length + j) 0)
        ((seqAssemble ρ aL aR).getD (aL.length + j + 1) 0)).card =
      ((Finset.range (aR.length - 1)).filter fun j ↦ R (aR.getD j 0) (aR.getD (j + 1) 0)).card +
      if aR ≠ [] ∧ R 0 (aR.getD 0 0 + 1) then 1 else 0 := by
    cases aR with
    | nil => simp
    | cons y t =>
      simp only [List.length_cons, Nat.add_sub_cancel, ne_eq, reduceCtorEq, not_false_eq_true,
        true_and]
      have h0 : R ((seqAssemble ρ aL (y :: t)).getD aL.length 0)
          ((seqAssemble ρ aL (y :: t)).getD (aL.length + 1) 0) ↔ R 0 ((y :: t).getD 0 0 + 1) := by
        rw [hM, hR (k := 0) (by simp),
          show ρ + 1 + (y :: t).getD 0 0 = ρ + ((y :: t).getD 0 0 + 1) by omega]
        simpa only [add_zero] using hshift ρ 0 ((y :: t).getD 0 0 + 1)
      let T := ((Finset.range t.length).filter
          fun k ↦ R ((y :: t).getD k 0) ((y :: t).getD (k + 1) 0)).image (· + 1)
      have hfilt : (Finset.range (t.length + 1)).filter (fun j ↦
          R ((seqAssemble ρ aL (y :: t)).getD (aL.length + j) 0)
            ((seqAssemble ρ aL (y :: t)).getD (aL.length + j + 1) 0)) =
          if R 0 ((y :: t).getD 0 0 + 1) then insert 0 T else T := by
        have hmemT : ∀ j, j ∈ T ↔ ∃ k, (k < t.length ∧
            R ((y :: t).getD k 0) ((y :: t).getD (k + 1) 0)) ∧ k + 1 = j := fun j ↦ by simp [T]
        have hsucc : ∀ k, (k + 1 ∈ (Finset.range (t.length + 1)).filter fun j ↦
            R ((seqAssemble ρ aL (y :: t)).getD (aL.length + j) 0)
              ((seqAssemble ρ aL (y :: t)).getD (aL.length + j + 1) 0)) ↔ k + 1 ∈ T := fun k ↦ by
          rw [Finset.mem_filter, Finset.mem_range, hmemT]
          simp only [Nat.add_right_cancel_iff, exists_eq_right, Nat.add_lt_add_iff_right]
          refine and_congr_right fun hk ↦ ?_
          rw [show aL.length + (k + 1) = aL.length + 1 + k by omega,
            show aL.length + 1 + k + 1 = aL.length + 1 + (k + 1) by omega,
            hR (by simp; omega), hR (by simp; omega), hshift]
        ext j; split_ifs with h
        · cases j with
          | zero =>
            simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, add_zero, true_and,
              Finset.mem_insert, true_or, iff_true]; exact h0.mpr h
          | succ k => simpa [Finset.mem_insert] using hsucc k
        · cases j with
          | zero =>
            simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, add_zero, true_and,
              hmemT, Nat.add_eq_zero_iff, one_ne_zero, and_false, exists_false, iff_false]
            exact fun hp ↦ h (h0.mp hp)
          | succ k => exact hsucc k
      have hcardT : T.card = ((Finset.range t.length).filter
          fun k ↦ R ((y :: t).getD k 0) ((y :: t).getD (k + 1) 0)).card :=
        Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)
      rw [hfilt]; split_ifs
      · rw [Finset.card_insert_of_notMem (by simp [T]), hcardT]
      · rw [hcardT, add_zero]
  rw [hLcard, hRcard]; omega

/-- Splitting `seqAsc` on `a_L.map (ρ + ·) ++ ρ :: a_R.map (ρ + 1 + ·)`. -/
lemma seqAsc_decomp (ρ : ℕ) (aL aR : List ℕ) :
    seqAsc (aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·)) =
      seqAsc aL + seqAsc aR + if aR = [] then 0 else 1 := by
  change seqAsc (seqAssemble ρ aL aR) = _
  rw [seqAsc_def, seqAsc_def, seqAsc_def, adjCount_decomp (· < ·) (fun _ _ _ ↦ by omega) ρ aL aR,
    ite_eq_right_iff.mpr fun hp ↦ by omega, add_zero]
  by_cases hR : aR = [] <;> simp [hR]

/-- Splitting `seqLev` on `a_L.map (ρ + ·) ++ ρ :: a_R.map (ρ + 1 + ·)`. -/
lemma seqLev_decomp (ρ : ℕ) (aL aR : List ℕ) :
    seqLev (aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·)) =
      seqLev aL + seqLev aR + if aL ≠ [] ∧ aL.getLast? = some 0 then 1 else 0 := by
  change seqLev (seqAssemble ρ aL aR) = _
  have h2 : ¬ (aR ≠ [] ∧ 0 = aR.getD 0 0 + 1) := by omega
  rw [seqLev_def, seqLev_def, seqLev_def, adjCount_decomp (· = ·) (fun _ _ _ ↦ by omega) ρ aL aR,
    ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2), add_zero]
  have hiff : (aL ≠ [] ∧ aL.getD (aL.length - 1) 0 = 0) ↔ (aL ≠ [] ∧ aL.getLast? = some 0) :=
    and_congr_right fun hne ↦ by
      rw [list_getD_eq_getElem _ _ (by have := List.length_pos_of_ne_nil hne; omega),
        List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem]
  split_ifs with h1 haL haL
  exacts [rfl, absurd (hiff.mp h1) haL, absurd (hiff.mpr haL) h1, rfl]

/-- Splitting `seqRlmin` on `a_L.map (ρ + ·) ++ ρ :: a_R.map (ρ + 1 + ·)`. -/
lemma seqRlmin_decomp (ρ : ℕ) (aL aR : List ℕ) :
    seqRlmin (aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·)) = 1 + seqRlmin aR := by
  change seqRlmin (seqAssemble ρ aL aR) = _
  obtain ⟨hlen, hL, hM, hR⟩ := decomp_spec ρ aL aR
  rw [seqRlmin_def, seqRlmin_def]
  have hfilt : (Finset.range (seqAssemble ρ aL aR).length).filter
      (fun i ↦ ∀ j < (seqAssemble ρ aL aR).length, i < j →
        (seqAssemble ρ aL aR).getD i 0 < (seqAssemble ρ aL aR).getD j 0) =
      insert aL.length (((Finset.range aR.length).filter
        fun k ↦ ∀ m < aR.length, k < m → aR.getD k 0 < aR.getD m 0).image (aL.length + 1 + ·)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hi, hmin⟩
      by_cases hlt : i < aL.length
      · have hbad := hmin aL.length (by omega) hlt; rw [hL hlt, hM] at hbad; omega
      · by_cases heq : i = aL.length
        · exact Or.inl heq
        · refine Or.inr ⟨i - (aL.length + 1), ⟨by omega, fun m hm hkm ↦ ?_⟩, by omega⟩
          have hstep := hmin (aL.length + 1 + m) (by omega) (by omega)
          rw [show i = aL.length + 1 + (i - (aL.length + 1)) by omega,
            hR (by omega), hR hm] at hstep; omega
    · rintro (rfl | ⟨k, ⟨hk, hmin⟩, rfl⟩)
      · exact ⟨by omega, fun j hjlen hj ↦ by
          rw [hM, show j = aL.length + 1 + (j - (aL.length + 1)) by omega, hR (by omega)]; omega⟩
      · refine ⟨by omega, fun j hjlen hj ↦ ?_⟩
        rw [hR hk, show j = aL.length + 1 + (j - (aL.length + 1)) by omega, hR (by omega)]
        have := hmin (j - (aL.length + 1)) (by omega) (by omega); omega
  rw [hfilt, Finset.card_insert_of_notMem
      (by simp only [Finset.mem_image]; rintro ⟨_, _, h⟩; omega),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]; omega

end SequenceStatistics

section DyckPathDefinitions

open DyckStep

/-- Number of peaks (`UD` factors) of a Dyck path `p`, matching `DyckWord.peakFinset`. -/
def dyckPeaks (p : DyckWord) : ℕ := p.peakFinset.card

/-- Definitional unfolding of `dyckPeaks`. -/
lemma dyckPeaks_def (p : DyckWord) : dyckPeaks p = p.peakFinset.card := rfl

@[simp, grind =] lemma dyckPeaks_zero : dyckPeaks 0 = 0 := by
  rw [dyckPeaks_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro k hk; rw [DyckWord.mem_peakFinset, DyckWord.isPeak_def] at hk
  have h0 : (0 : DyckWord).toList = [] := rfl; rw [h0] at hk; simp at hk

private lemma nestAdd_toList_getElem? (pL pR : DyckWord) (k : ℕ) :
    (pL.nest + pR).toList[k]? =
      if k = 0 then some U else if k ≤ pL.toList.length then pL.toList[k - 1]?
      else if k = pL.toList.length + 1 then some D else pR.toList[k - (pL.toList.length + 2)]? := by
  have hlist : (pL.nest + pR).toList = U :: (pL.toList ++ D :: pR.toList) := by
    change ([U] ++ pL.toList ++ [D]) ++ pR.toList = _; simp [List.append_assoc]
  rw [hlist]; cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false, List.getElem?_cons_succ, Nat.add_sub_cancel]
    by_cases h1 : k < pL.toList.length
    · rw [ite_eq_left_iff.mpr (by omega), List.getElem?_append_left h1]
    · rw [ite_eq_right_iff.mpr (by omega), List.getElem?_append_right (by omega)]
      by_cases h2 : k = pL.toList.length
      · subst h2; simp
      · rw [ite_eq_right_iff.mpr (by omega),
          show k - pL.toList.length = (k - pL.toList.length - 1) + 1 by omega,
          List.getElem?_cons_succ]; congr 1; omega

/-- First-return recurrence for peaks:
`dyckPeaks (pL.nest + pR) = dyckPeaks pL + dyckPeaks pR + if pL = 0 then 1 else 0`. -/
lemma dyckPeaks_nest_add (pL pR : DyckWord) :
    dyckPeaks (pL.nest + pR) = dyckPeaks pL + dyckPeaks pR + if pL = 0 then 1 else 0 := by
  let p := pL.nest + pR
  have hget := nestAdd_toList_getElem? pL pR
  have hLshift : ∀ k, k ∈ pL.peakFinset ↔ (k + 1) ∈ p.peakFinset ∧ k + 1 ≤ pL.toList.length := by
    intro k; simp only [DyckWord.mem_peakFinset, DyckWord.isPeak_def]; constructor
    · rintro ⟨h1, h2⟩
      have hlt := ((DyckWord.isPeak_def pL k).mpr ⟨h1, h2⟩).add_one_lt_length
      refine ⟨⟨?_, ?_⟩, by omega⟩
      · rw [hget (k + 1), ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
          Nat.add_sub_cancel]; exact h1
      · rw [hget (k + 2), ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
          show k + 2 - 1 = k + 1 by omega]; exact h2
    · rintro ⟨⟨h1, h2⟩, hle⟩
      have hlt : k + 1 < pL.toList.length := by
        by_contra hge
        have hne : pL.toList ≠ [] := fun hnil ↦ by simp [hnil] at hge hle
        have hlast : pL.toList[k]? = some D := by
          have hg := pL.getLast_eq_D hne; rw [List.getLast_eq_getElem] at hg
          have hk_eq : k = pL.toList.length - 1 := by omega
          rw [List.getElem?_eq_getElem (by omega)]; subst hk_eq; exact congrArg some hg
        rw [hget (k + 1), ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
          Nat.add_sub_cancel, hlast] at h1
        exact absurd (Option.some.inj h1) (by decide)
      rw [hget (k + 1), ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
        Nat.add_sub_cancel] at h1
      rw [hget (k + 2), ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
        show k + 2 - 1 = k + 1 by omega] at h2
      exact ⟨h1, h2⟩
  have hRshift : ∀ k, k ∈ pR.peakFinset ↔ (pL.toList.length + 2 + k) ∈ p.peakFinset := fun k ↦ by
    simp only [DyckWord.mem_peakFinset, DyckWord.isPeak_def]
    have hR : ∀ m, p.toList[pL.toList.length + 2 + m]? = pR.toList[m]? := fun m ↦ by
      rw [hget, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega)]; congr 1; omega
    rw [hR k, show pL.toList.length + 2 + k + 1 = pL.toList.length + 2 + (k + 1) by omega,
      hR (k + 1)]
  have h0_mem : 0 ∈ p.peakFinset ↔ pL = 0 := by
    rw [DyckWord.mem_peakFinset, DyckWord.isPeak_def, hget 0, hget 1]
    simp only [ite_true, Nat.one_ne_zero, ite_false, true_and]
    by_cases hL : pL = 0
    · rw [DyckWord.toList_eq_nil.mpr hL]; simp [hL]
    · have hne := DyckWord.toList_ne_nil.mpr hL
      rw [ite_eq_left_iff.mpr (by have := List.length_pos_of_ne_nil hne; omega), Nat.sub_self,
        List.getElem?_eq_getElem (List.length_pos_of_ne_nil hne), ← List.head_eq_getElem_zero hne,
        pL.head_eq_U hne]; simp [hL]
  have hD_notMem : pL.toList.length + 1 ∉ p.peakFinset := by
    rw [DyckWord.mem_peakFinset, DyckWord.isPeak_def, hget (pL.toList.length + 1),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega)]; simp
  let S := (pL.peakFinset.image (· + 1)) ∪ (pR.peakFinset.image (pL.toList.length + 2 + ·))
  have hdisj : Disjoint (pL.peakFinset.image (· + 1))
      (pR.peakFinset.image (pL.toList.length + 2 + ·)) := by
    rw [Finset.disjoint_left]; intro j hj₁ hj₂; rw [Finset.mem_image] at hj₁ hj₂
    obtain ⟨k₁, hk₁, rfl⟩ := hj₁; obtain ⟨_, _, h2⟩ := hj₂
    have hlt := ((DyckWord.mem_peakFinset pL k₁).mp hk₁).add_one_lt_length; omega
  have hcardS : S.card = dyckPeaks pL + dyckPeaks pR := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), dyckPeaks_def, dyckPeaks_def]
  have hpart : p.peakFinset = if pL = 0 then insert 0 S else S := by
    have hmemS : ∀ j, j ∈ S ↔ (∃ k ∈ pL.peakFinset, k + 1 = j) ∨
        (∃ k ∈ pR.peakFinset, pL.toList.length + 2 + k = j) := fun j ↦ by simp [S]
    have hsucc : ∀ m, m + 1 ∈ p.peakFinset ↔ m + 1 ∈ S := fun m ↦ by
      rw [hmemS (m + 1)]; constructor
      · intro hj
        by_cases hle : m + 1 ≤ pL.toList.length
        · exact Or.inl ⟨m, (hLshift m).mpr ⟨hj, hle⟩, rfl⟩
        · by_cases heq : m + 1 = pL.toList.length + 1
          · exact absurd (heq ▸ hj) hD_notMem
          · refine Or.inr ⟨m + 1 - (pL.toList.length + 2), (hRshift _).mpr ?_, by omega⟩
            rwa [show pL.toList.length + 2 + (m + 1 - (pL.toList.length + 2)) = m + 1 by omega]
      · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
        exacts [(show k = m by omega) ▸ ((hLshift k).mp hk).1, h ▸ (hRshift k).mp hk]
    ext j; split_ifs with hL
    · cases j with
      | zero => simp [h0_mem.mpr hL]
      | succ m => simpa [Finset.mem_insert] using hsucc m
    · cases j with
      | zero =>
        rw [hmemS 0]
        exact ⟨fun h ↦ absurd (h0_mem.mp h) hL,
          fun h ↦ by rcases h with ⟨_, _, hk⟩ | ⟨_, _, hk⟩ <;> omega⟩
      | succ m => exact hsucc m
  rw [dyckPeaks_def, hpart]; split_ifs with hL
  · rw [Finset.card_insert_of_notMem (by simp [S]), hcardS]
  · rw [hcardS, add_zero]

/-- Number of returns of a Dyck path `p`: down steps whose endpoint lies on the horizontal axis. -/
def dyckReturns (p : DyckWord) : ℕ :=
  ((Finset.range p.toList.length).filter fun i ↦
    p.toList[i]? = some D ∧
    (p.toList.take (i + 1)).count U = (p.toList.take (i + 1)).count D).card

/-- Definitional unfolding of `dyckReturns`. -/
lemma dyckReturns_def (p : DyckWord) :
    dyckReturns p = ((Finset.range p.toList.length).filter fun i ↦
      p.toList[i]? = some D ∧
      (p.toList.take (i + 1)).count U = (p.toList.take (i + 1)).count D).card := rfl

@[simp, grind =] lemma dyckReturns_zero : dyckReturns 0 = 0 := by
  have h0 : (0 : DyckWord).toList = [] := rfl; simp [dyckReturns_def, h0]

/-- First-return recurrence for returns: `dyckReturns (pL.nest + pR) = 1 + dyckReturns pR`. -/
lemma dyckReturns_nest_add (pL pR : DyckWord) :
    dyckReturns (pL.nest + pR) = 1 + dyckReturns pR := by
  let p := pL.nest + pR
  have hne : p ≠ 0 := fun h ↦ by have := congrArg DyckWord.semilength h; simp [p] at this
  have hfr : p.firstReturn = pL.toList.length + 1 := by simp [p, DyckWord.firstReturn_add]
  have hlist : p.toList = pL.nest.toList ++ pR.toList := rfl
  have hnest_len : pL.nest.toList.length = pL.toList.length + 2 := by
    change ([U] ++ pL.toList ++ [D]).length = _; simp
  have hret_fr : p.toList[p.firstReturn]? = some D ∧
      (p.toList.take (p.firstReturn + 1)).count U =
      (p.toList.take (p.firstReturn + 1)).count D := by
    refine ⟨?_, p.count_take_firstReturn_add_one hne⟩
    rw [hfr, hlist, List.getElem?_append_left (by omega)]
    change ([U] ++ pL.toList ++ [D])[pL.toList.length + 1]? = some D
    rw [List.getElem?_append_right (by simp)]; simp
  have hshift : ∀ k,
      (p.toList[pL.nest.toList.length + k]? = some D ∧
        (p.toList.take (pL.nest.toList.length + k + 1)).count U =
        (p.toList.take (pL.nest.toList.length + k + 1)).count D) ↔
      (pR.toList[k]? = some D ∧
        (pR.toList.take (k + 1)).count U = (pR.toList.take (k + 1)).count D) := fun k ↦ by
    rw [hlist, List.getElem?_append_right (by omega),
      show pL.nest.toList.length + k - pL.nest.toList.length = k by omega,
      show pL.nest.toList.length + k + 1 = pL.nest.toList.length + (k + 1) by omega,
      List.take_append, List.take_of_length_le (by omega),
      show pL.nest.toList.length + (k + 1) - pL.nest.toList.length = k + 1 by omega,
      List.count_append, List.count_append, pL.nest.count_U_eq_count_D]; simp
  have hfilt : (Finset.range p.toList.length).filter (fun i ↦
      p.toList[i]? = some D ∧ (p.toList.take (i + 1)).count U = (p.toList.take (i + 1)).count D) =
      insert p.firstReturn (((Finset.range pR.toList.length).filter fun k ↦
        pR.toList[k]? = some D ∧
        (pR.toList.take (k + 1)).count U = (pR.toList.take (k + 1)).count D).image
        (pL.nest.toList.length + ·)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hi, hD, hbal⟩
      by_cases hlt : i < p.firstReturn
      · have hbad := p.count_D_lt_count_U_of_lt_firstReturn hlt; omega
      · by_cases heq : i = p.firstReturn
        · exact Or.inl heq
        · refine Or.inr ⟨i - pL.nest.toList.length, ⟨by rw [hlist, List.length_append] at hi; omega,
            (hshift _).mp ?_⟩, by omega⟩
          rw [show pL.nest.toList.length + (i - pL.nest.toList.length) = i by omega]
          exact ⟨hD, hbal⟩
    · rintro (rfl | ⟨k, ⟨hk, hR⟩, rfl⟩)
      exacts [⟨p.firstReturn_lt_length hne, hret_fr⟩,
        ⟨by rw [hlist, List.length_append]; omega, (hshift k).mpr hR⟩]
  rw [dyckReturns_def, dyckReturns_def, hfilt,
    Finset.card_insert_of_notMem (by simp only [Finset.mem_image]; rintro ⟨_, _, h⟩; omega),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]; omega

/-- For any nonempty Dyck word `p`, `dyckReturns p = 1 + dyckReturns p.outsidePart`. -/
lemma dyckReturns_eq_one_add_outsidePart {p : DyckWord} (hp : p ≠ 0) :
    dyckReturns p = 1 + dyckReturns p.outsidePart := by
  conv_lhs => rw [← DyckWord.nest_insidePart_add_outsidePart hp]
  exact dyckReturns_nest_add p.insidePart p.outsidePart

/-- A nonempty Dyck path is *primitive* if it touches the horizontal axis only at its endpoints,
equivalently `dyckReturns p = 1`. -/
def IsPrimitiveDyck (p : DyckWord) : Prop := p ≠ 0 ∧ dyckReturns p = 1

/-- Definitional unfolding of `IsPrimitiveDyck`. -/
lemma isPrimitiveDyck_def (p : DyckWord) :
    IsPrimitiveDyck p ↔ p ≠ 0 ∧ dyckReturns p = 1 := Iff.rfl

instance instDecidableIsPrimitiveDyck (p : DyckWord) : Decidable (IsPrimitiveDyck p) :=
  inferInstanceAs (Decidable (p ≠ 0 ∧ dyckReturns p = 1))

/-- A Dyck word is primitive iff it is nonempty with empty `outsidePart`. -/
lemma isPrimitiveDyck_iff_outsidePart_eq_zero (p : DyckWord) :
    IsPrimitiveDyck p ↔ p ≠ 0 ∧ p.outsidePart = 0 := by
  rw [isPrimitiveDyck_def]
  refine ⟨fun ⟨hp, hret⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hout⟩ ↦
    ⟨hp, by rw [dyckReturns_eq_one_add_outsidePart hp, hout, dyckReturns_zero]⟩⟩
  rw [dyckReturns_eq_one_add_outsidePart hp] at hret
  by_contra hout; rw [dyckReturns_eq_one_add_outsidePart hout] at hret; omega

/-- A Dyck word is primitive iff it is of the form `q.nest` for some `q : DyckWord`. -/
lemma isPrimitiveDyck_iff_exists_nest (p : DyckWord) :
    IsPrimitiveDyck p ↔ ∃ q : DyckWord, p = q.nest := by
  rw [isPrimitiveDyck_iff_outsidePart_eq_zero]
  refine ⟨fun ⟨hp, hout⟩ ↦ ⟨p.insidePart, ?_⟩,
    by rintro ⟨_, rfl⟩; exact ⟨DyckWord.nest_ne_zero, DyckWord.outsidePart_nest⟩⟩
  have h := DyckWord.nest_insidePart_add_outsidePart hp; rw [hout, add_zero] at h; exact h.symm

/-- A labeled Dyck path $(\pi, \lambda)$: a Dyck path `path : DyckWord` together with a list of
nonnegative integer labels on its up steps, read from left to right. -/
@[ext] structure LabeledDyckPath where
  /-- The underlying Dyck path. -/
  path : DyckWord
  /-- Labels of the up steps from left to right. -/
  labels : List ℕ
  /-- There is one label per up step. -/
  length_labels : labels.length = path.semilength
  deriving DecidableEq

/-- The empty labeled Dyck path $(\epsilon, [])$. -/
def LabeledDyckPath.empty : LabeledDyckPath where
  path := 0; labels := []; length_labels := rfl

@[simp, grind =] lemma LabeledDyckPath.path_empty : LabeledDyckPath.empty.path = 0 := rfl
@[simp, grind =] lemma LabeledDyckPath.labels_empty : LabeledDyckPath.empty.labels = [] := rfl

/-- Total weight $|\lambda| = \sum \lambda_i$ of a labeled Dyck path. -/
def LabeledDyckPath.weight (d : LabeledDyckPath) : ℕ := d.labels.sum

/-- Definitional unfolding of `LabeledDyckPath.weight`. -/
lemma LabeledDyckPath.weight_def (d : LabeledDyckPath) : d.weight = d.labels.sum := rfl

@[simp, grind =] lemma LabeledDyckPath.weight_empty : LabeledDyckPath.empty.weight = 0 := rfl

/-- Auxiliary pairing constructor for `labeledDyckSetD`. -/
def mkLabeledDyckFromPair {ℓ r : ℕ}
    (x : { y // y ∈ (Finset.univ : Finset { p : DyckWord // p.semilength = ℓ }) ×ˢ
      Combinatorics.weakCompositions ℓ r }) : LabeledDyckPath :=
  ⟨x.1.1.1, x.1.2, by
    have hmem := (Finset.mem_product.mp x.2).2
    rw [Combinatorics.mem_weakCompositions_iff] at hmem
    exact hmem.1.trans x.1.1.2.symm⟩

/-- The finite set $\mathcal{D}_{\ell, r}$ of labeled Dyck paths of semilength `ℓ` and
weight `r`. -/
def labeledDyckSetD (ℓ r : ℕ) : Finset LabeledDyckPath :=
  ((Finset.univ : Finset { p : DyckWord // p.semilength = ℓ }) ×ˢ
    Combinatorics.weakCompositions ℓ r).attach.image mkLabeledDyckFromPair

/-- Definitional unfolding of `labeledDyckSetD`. -/
lemma labeledDyckSetD_def (ℓ r : ℕ) :
    labeledDyckSetD ℓ r =
      ((Finset.univ : Finset { p : DyckWord // p.semilength = ℓ }) ×ˢ
        Combinatorics.weakCompositions ℓ r).attach.image mkLabeledDyckFromPair := rfl

/-- Membership characterization of `labeledDyckSetD ℓ r`. -/
@[simp, grind =] lemma mem_labeledDyckSetD {ℓ r : ℕ} {d : LabeledDyckPath} :
    d ∈ labeledDyckSetD ℓ r ↔ d.path.semilength = ℓ ∧ d.weight = r := by
  simp only [labeledDyckSetD_def, mkLabeledDyckFromPair, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists, Finset.mem_product, Finset.mem_univ,
    Combinatorics.mem_weakCompositions_iff, Prod.exists]
  exact ⟨fun ⟨_, hp, _, ⟨_, hsum⟩, rfl⟩ ↦ ⟨hp, hsum⟩,
    fun ⟨hsemi, hwt⟩ ↦ ⟨d.path, hsemi, d.labels, ⟨d.length_labels.trans hsemi, hwt⟩, rfl⟩⟩

/-- Stars-and-bars cardinality of `weakCompositions ℓ r` for `1 ≤ ℓ`. -/
lemma card_weakCompositions {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r : ℕ) :
    (Combinatorics.weakCompositions ℓ r).card = (r + ℓ - 1).choose (ℓ - 1) := by
  induction ℓ generalizing r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [Combinatorics.weakCompositions_one_left]
    | succ k =>
      rw [Combinatorics.weakCompositions_succ_left]
      have hdisj : ((Finset.range (r + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
          fun a ↦ (Combinatorics.weakCompositions (k + 1) (r - a)).image (List.cons a) := by
        intro a₁ _ a₂ _ hne; refine Finset.disjoint_left.mpr fun L hL₁ hL₂ ↦ ?_
        rw [Finset.mem_image] at hL₁ hL₂; obtain ⟨_, _, rfl⟩ := hL₁; obtain ⟨_, _, heq⟩ := hL₂
        exact hne (List.cons.inj heq).1.symm
      have hterm : ∀ a ∈ Finset.range (r + 1),
          ((Combinatorics.weakCompositions (k + 1) (r - a)).image (List.cons a)).card =
            ((r - a) + k).choose k := fun a _ ↦ by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
          ih (by omega) (r - a)]; simp
      have hrev : ∑ a ∈ Finset.range (r + 1), ((r - a) + k).choose k =
          ∑ b ∈ Finset.range (r + 1), (b + k).choose k := by
        rw [← Finset.sum_range_reflect (fun b ↦ (b + k).choose k) (r + 1)]
        exact Finset.sum_congr rfl fun a ha ↦ by rw [Finset.mem_range] at ha; congr 1
      have hhockey : ∀ m : ℕ, ∑ b ∈ Finset.range (m + 1), (b + k).choose k =
          (m + k + 1).choose (k + 1) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm, show m + 1 + k + 1 = (m + k + 1) + 1 by omega,
            show m + 1 + k = m + k + 1 by omega, Nat.choose_succ_succ (m + k + 1) k, add_comm]
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hterm, hrev, hhockey r]; congr 1

/-- Cardinality of `labeledDyckSetD ℓ r` for `1 ≤ ℓ`. -/
theorem card_labeledDyckSetD {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r : ℕ) :
    (labeledDyckSetD ℓ r).card = catalan ℓ * (r + ℓ - 1).choose (ℓ - 1) := by
  rw [labeledDyckSetD_def]
  have hinj : Function.Injective (mkLabeledDyckFromPair (ℓ := ℓ) (r := r)) := by
    rintro ⟨⟨⟨p₁, hp₁⟩, l₁⟩, hx₁⟩ ⟨⟨⟨p₂, hp₂⟩, l₂⟩, hx₂⟩ h
    have hp : p₁ = p₂ := congrArg LabeledDyckPath.path h
    have hl : l₁ = l₂ := congrArg LabeledDyckPath.labels h
    subst hp; subst hl; rfl
  rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_product,
    Finset.card_univ, DyckWord.card_dyckWord_semilength_eq_catalan, card_weakCompositions hℓ r]

/-- Constructor for the first-return assembly `(U π_L D π_R, ρ :: (λ_L ++ λ_R))`. -/
def LabeledDyckPath.nestAdd (ρ : ℕ) (dL dR : LabeledDyckPath) : LabeledDyckPath where
  path := dL.path.nest + dR.path
  labels := ρ :: (dL.labels ++ dR.labels)
  length_labels := by simp [dL.length_labels, dR.length_labels]; omega

@[simp, grind =] lemma LabeledDyckPath.path_nestAdd (ρ : ℕ) (dL dR : LabeledDyckPath) :
    (nestAdd ρ dL dR).path = dL.path.nest + dR.path := rfl

@[simp, grind =] lemma LabeledDyckPath.labels_nestAdd (ρ : ℕ) (dL dR : LabeledDyckPath) :
    (nestAdd ρ dL dR).labels = ρ :: (dL.labels ++ dR.labels) := rfl

@[simp, grind =] lemma LabeledDyckPath.weight_nestAdd (ρ : ℕ) (dL dR : LabeledDyckPath) :
    (nestAdd ρ dL dR).weight = ρ + dL.weight + dR.weight := by simp [weight_def]; omega

/-- First-return left subpath of a labeled Dyck path (empty when `d.path = 0`). -/
def LabeledDyckPath.left (d : LabeledDyckPath) : LabeledDyckPath where
  path := d.path.insidePart
  labels := d.labels.tail.take d.path.insidePart.semilength
  length_labels := by
    by_cases h : d.path = 0
    · simp [h]
    · have hlen := d.length_labels
      have hsemi := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one h
      rw [List.length_take, List.length_tail]; omega

/-- First-return right subpath of a labeled Dyck path (empty when `d.path = 0`). -/
def LabeledDyckPath.right (d : LabeledDyckPath) : LabeledDyckPath where
  path := d.path.outsidePart
  labels := d.labels.tail.drop d.path.insidePart.semilength
  length_labels := by
    by_cases h : d.path = 0
    · have hlen := d.length_labels
      simp only [h, DyckWord.semilength_zero, List.length_eq_zero_iff] at hlen; simp [h, hlen]
    · have hlen := d.length_labels
      have hsemi := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one h
      rw [List.length_drop, List.length_tail]; omega

@[simp, grind =] lemma LabeledDyckPath.left_nestAdd (ρ : ℕ) (dL dR : LabeledDyckPath) :
    (nestAdd ρ dL dR).left = dL :=
  LabeledDyckPath.ext (by simp [left]) (by simp [left, dL.length_labels])

@[simp, grind =] lemma LabeledDyckPath.right_nestAdd (ρ : ℕ) (dL dR : LabeledDyckPath) :
    (nestAdd ρ dL dR).right = dR :=
  LabeledDyckPath.ext (by simp [right]) (by simp [right, dL.length_labels])

/-- Reassembling a nonempty labeled Dyck path from its initial label and first-return subpaths. -/
lemma LabeledDyckPath.nestAdd_left_right {d : LabeledDyckPath} (hd : d.path ≠ 0) :
    nestAdd (d.labels.headD 0) d.left d.right = d := by
  refine LabeledDyckPath.ext (DyckWord.nest_insidePart_add_outsidePart hd) ?_
  simp only [labels_nestAdd, left, right, List.take_append_drop]
  cases h : d.labels with
  | nil =>
    have hlen := d.length_labels; rw [h, List.length_nil] at hlen
    exact absurd (DyckWord.toList_eq_nil.mp (List.length_eq_zero_iff.mp
      (by have := d.path.two_mul_semilength_eq_length; omega))) hd
  | cons _ _ => simp

/-- Structural induction principle for `LabeledDyckPath` along `nestAdd`. -/
lemma labeledDyckRec {P : LabeledDyckPath → Prop} (hempty : P LabeledDyckPath.empty)
    (hstep : ∀ (ρ : ℕ) (dL dR : LabeledDyckPath), P dL → P dR →
      P (LabeledDyckPath.nestAdd ρ dL dR)) : ∀ d : LabeledDyckPath, P d := by
  intro d
  by_cases hd : d.path = 0
  · have hlen := d.length_labels
    simp only [hd, DyckWord.semilength_zero, List.length_eq_zero_iff] at hlen
    exact (LabeledDyckPath.ext hd hlen : d = LabeledDyckPath.empty) ▸ hempty
  · have hltL := DyckWord.semilength_insidePart_lt hd
    have hltR := DyckWord.semilength_outsidePart_lt hd
    rw [← LabeledDyckPath.nestAdd_left_right hd]
    exact hstep _ _ _ (labeledDyckRec hempty hstep d.left) (labeledDyckRec hempty hstep d.right)
termination_by d => d.path.semilength
decreasing_by exacts [hltL, hltR]

/-- Indicator $\delta(\pi_L, \lambda_L)$: equal to `1` iff `d.path` is nonempty and primitive
and its initial up step has label `0`. -/
def deltaLabel (d : LabeledDyckPath) : ℕ :=
  if IsPrimitiveDyck d.path ∧ d.labels.headD 1 = 0 then 1 else 0

/-- Definitional unfolding of `deltaLabel`. -/
lemma deltaLabel_def (d : LabeledDyckPath) :
    deltaLabel d = if IsPrimitiveDyck d.path ∧ d.labels.headD 1 = 0 then 1 else 0 := rfl

@[simp, grind =] lemma deltaLabel_empty : deltaLabel LabeledDyckPath.empty = 0 := by
  simp [deltaLabel_def, IsPrimitiveDyck, LabeledDyckPath.path_empty]

/-- Recursive level statistic $\mathrm{lv}(\pi, \lambda)$ on labeled Dyck paths. -/
def LabeledDyckPath.lv (d : LabeledDyckPath) : ℕ :=
  if d.path = 0 then 0 else d.left.lv + d.right.lv + deltaLabel d.left
termination_by d.path.semilength
decreasing_by exacts [DyckWord.semilength_insidePart_lt ‹_›, DyckWord.semilength_outsidePart_lt ‹_›]

@[simp, grind =] lemma LabeledDyckPath.lv_empty : LabeledDyckPath.empty.lv = 0 := by
  rw [lv]; simp [path_empty]

/-- First-return recurrence for `LabeledDyckPath.lv`. -/
@[simp, grind =] lemma LabeledDyckPath.lv_nestAdd (ρ : ℕ) (dL dR : LabeledDyckPath) :
    (nestAdd ρ dL dR).lv = dL.lv + dR.lv + deltaLabel dL := by
  have hne : (nestAdd ρ dL dR).path ≠ 0 := fun h ↦ by
    have := congrArg DyckWord.semilength h; simp at this
  rw [lv, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), left_nestAdd, right_nestAdd]

end DyckPathDefinitions

section DecoratedDyckBijection

/-- Minimum entry of a nonempty list of natural numbers (returns `0` on `[]`). -/
def listMin : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | x :: y :: t => min x (listMin (y :: t))

/-- Every entry of `a` is at least `listMin a`. -/
lemma listMin_le {a : List ℕ} {x : ℕ} (hx : x ∈ a) : listMin a ≤ x := by
  match a with
  | [] => simp at hx
  | [y] => simp only [List.mem_singleton] at hx; subst hx; exact le_refl _
  | y :: z :: t =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (listMin_le hx')

/-- For nonempty `a`, `listMin a` occurs as an element of `a`. -/
lemma listMin_mem {a : List ℕ} (ha : a ≠ []) : listMin a ∈ a := by
  match a with
  | [] => exact absurd rfl ha
  | [y] => simp [listMin]
  | y :: z :: t =>
    simp only [listMin]
    rcases min_cases y (listMin (z :: t)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact List.mem_cons_self
    · rw [h]; exact List.mem_cons_of_mem y (listMin_mem (List.cons_ne_nil z t))

private lemma list_getElem_idxOf_nat (v : ℕ) :
    ∀ (l : List ℕ) (h : l.idxOf v < l.length), l[l.idxOf v]'h = v
  | [], h => by simp at h
  | x :: t, h => by
    by_cases hx : x = v
    · subst hx; simp
    · have hbeq : (x == v) = false := beq_false_of_ne hx
      have hlt : t.idxOf v < t.length := by simp [List.idxOf_cons, hbeq] at h; omega
      simp [show (x :: t).idxOf v = t.idxOf v + 1 by simp [List.idxOf_cons, hbeq],
        list_getElem_idxOf_nat v t hlt]

private lemma list_idxOf_le_of_getElem_nat (v : ℕ) :
    ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length), l[i]'hi = v → l.idxOf v ≤ i
  | [], _, hi, _ => by simp at hi
  | x :: t, 0, _, h => by simp only [List.getElem_cons_zero] at h; subst h; simp
  | x :: t, i + 1, hi, h => by
    by_cases hx : x = v
    · subst hx; simp
    · rw [show (x :: t).idxOf v = t.idxOf v + 1 by simp [List.idxOf_cons, beq_false_of_ne hx]]
      exact Nat.succ_le_succ (list_idxOf_le_of_getElem_nat v t i (by simpa using hi) h)

/-- Rightmost index of `listMin a` in a nonempty list `a`. -/
def rightmostMinIdx (a : List ℕ) : ℕ := a.length - 1 - a.reverse.idxOf (listMin a)

/-- For nonempty `a`, `rightmostMinIdx a < a.length`, `a[rightmostMinIdx a] = listMin a`,
and every entry strictly to the right is strictly larger than `listMin a`. -/
lemma rightmostMinIdx_spec {a : List ℕ} (ha : a ≠ []) :
    ∃ hk : rightmostMinIdx a < a.length, a[rightmostMinIdx a]'hk = listMin a ∧
      ∀ j (hj : j < a.length), rightmostMinIdx a < j → listMin a < a[j]'hj := by
  have hidx_lt : a.reverse.idxOf (listMin a) < a.reverse.length :=
    List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr (listMin_mem ha))
  have hlen_rev : a.reverse.length = a.length := List.length_reverse
  have hk : rightmostMinIdx a < a.length := by rw [rightmostMinIdx]; omega
  refine ⟨hk, ?_, fun j hj hlt ↦ lt_of_le_of_ne (listMin_le (List.getElem_mem hj)) fun heq ↦ ?_⟩
  · have hget := list_getElem_idxOf_nat (listMin a) a.reverse hidx_lt
    rw [List.getElem_reverse] at hget; simpa [rightmostMinIdx] using hget
  · have hj_rev : a.length - 1 - j < a.reverse.length := by omega
    have hget_rev : a.reverse[a.length - 1 - j]'hj_rev = listMin a := by
      rw [List.getElem_reverse]
      simpa [show a.length - 1 - (a.length - 1 - j) = j by omega] using heq.symm
    have hle_idx := list_idxOf_le_of_getElem_nat (listMin a) a.reverse _ hj_rev hget_rev
    rw [rightmostMinIdx] at hlt; omega

/-- Splitting a nonempty sequence at the rightmost occurrence of its minimum:
`a = (aL.map (ρ + ·)) ++ ρ :: (aR.map (ρ + 1 + ·))`. -/
lemma split_at_rightmostMin {a : List ℕ} (ha : a ≠ []) :
    let ρ := listMin a
    let k := rightmostMinIdx a
    let aL := (a.take k).map (· - ρ)
    let aR := (a.drop (k + 1)).map (· - (ρ + 1))
    aL.length < a.length ∧ aR.length < a.length ∧
    a = aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·) := by
  obtain ⟨hk, hat, hright⟩ := rightmostMinIdx_spec ha
  dsimp only; refine ⟨by simp; omega, by simp; omega, ?_⟩
  have hdecomp : a = a.take (rightmostMinIdx a) ++ a[rightmostMinIdx a]'hk ::
      a.drop (rightmostMinIdx a + 1) := by
    have h1 := (List.take_append_drop (rightmostMinIdx a) a).symm
    rwa [List.drop_eq_getElem_cons hk] at h1
  have hL : ((a.take (rightmostMinIdx a)).map (· - listMin a)).map (listMin a + ·) =
      a.take (rightmostMinIdx a) := by
    rw [List.map_map]
    exact (List.map_congr_left fun x hx ↦ by
      have := listMin_le (List.mem_of_mem_take hx); dsimp; omega).trans (List.map_id _)
  have hR : ((a.drop (rightmostMinIdx a + 1)).map (· - (listMin a + 1))).map
      (listMin a + 1 + ·) = a.drop (rightmostMinIdx a + 1) := by
    rw [List.map_map]
    refine (List.map_congr_left fun x hx ↦ ?_).trans (List.map_id _)
    rw [List.mem_iff_getElem] at hx; obtain ⟨j, hj, rfl⟩ := hx
    rw [List.length_drop] at hj; rw [List.getElem_drop]
    have hgt := hright (rightmostMinIdx a + 1 + j) (by omega) (by omega); dsimp; omega
  rw [hL, hR, ← hat]; exact hdecomp

/-- Uniqueness of the rightmost-minimum decomposition
`a = aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·)`. -/
lemma rightmostMin_decomp_unique (ρ : ℕ) (aL aR : List ℕ) :
    let a := aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·)
    listMin a = ρ ∧ rightmostMinIdx a = aL.length ∧
    (a.take (rightmostMinIdx a)).map (· - listMin a) = aL ∧
    (a.drop (rightmostMinIdx a + 1)).map (· - (listMin a + 1)) = aR := by
  intro a
  have ha_ne : a ≠ [] := by simp [a]
  have hρ_le : ∀ x ∈ a, ρ ≤ x := fun x hx ↦ by
    simp only [a, List.mem_append, List.mem_map, List.mem_cons] at hx
    rcases hx with ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ <;> omega
  have hmin : listMin a = ρ := le_antisymm (listMin_le (by simp [a])) (hρ_le _ (listMin_mem ha_ne))
  obtain ⟨hk, hat, hright⟩ := rightmostMinIdx_spec ha_ne
  rw [hmin] at hat hright
  have hk_eq : rightmostMinIdx a = aL.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hbad := hright aL.length (by simp [a]) hlt
      have hat' : a[aL.length]'(by simp [a]) = ρ := by
        simp only [a]; rw [List.getElem_append_right (by simp)]; simp
      omega
    · have hlen_a : a.length = aL.length + 1 + aR.length := by simp [a]; omega
      have hidx_R : rightmostMinIdx a - aL.length - 1 < aR.length := by omega
      have hget : a[rightmostMinIdx a]'hk =
          ρ + 1 + aR[rightmostMinIdx a - aL.length - 1]'hidx_R := by
        have hsub : rightmostMinIdx a - (aL.map (ρ + ·)).length =
            (rightmostMinIdx a - aL.length - 1) + 1 := by simp; omega
        change (aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·))[rightmostMinIdx a]'hk = _
        rw [List.getElem_append_right (by simp; omega)]
        simp only [hsub, List.getElem_cons_succ, List.getElem_map]
      omega
  refine ⟨hmin, hk_eq, ?_, ?_⟩
  · rw [hk_eq, hmin]; dsimp only [a]
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), List.map_map]
    exact (List.map_congr_left fun _ _ ↦ by dsimp; omega).trans (List.map_id _)
  · rw [hk_eq, hmin]; dsimp only [a]
    rw [List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append,
      show aL.length + 1 - (aL.map (ρ + ·)).length = 1 by simp,
      List.drop_succ_cons, List.drop_zero, List.map_map]
    exact (List.map_congr_left fun _ _ ↦ by dsimp; omega).trans (List.map_id _)

/-- Structural induction principle for `List ℕ` along the rightmost-minimum decomposition
`a = aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·)`. -/
lemma listMinRec {P : List ℕ → Prop} (hnil : P [])
    (hstep : ∀ (ρ : ℕ) (aL aR : List ℕ), P aL → P aR →
      P (aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·))) : ∀ a : List ℕ, P a := by
  intro a
  by_cases ha : a = []
  · exact ha ▸ hnil
  · obtain ⟨hltL, hltR, hdecomp⟩ := split_at_rightmostMin ha
    rw [hdecomp]; exact hstep _ _ _ (listMinRec hnil hstep _) (listMinRec hnil hstep _)
termination_by a => a.length
decreasing_by exacts [hltL, hltR]

/-- Recursive bijection $\Phi : \mathrm{List}\ \mathbb{N} \to \mathrm{LabeledDyckPath}$
constructed by splitting at the rightmost minimum. -/
def phiFun (a : List ℕ) : LabeledDyckPath :=
  if h : a = [] then LabeledDyckPath.empty
  else
    let ρ := listMin a
    let k := rightmostMinIdx a
    LabeledDyckPath.nestAdd ρ (phiFun ((a.take k).map (· - ρ)))
      (phiFun ((a.drop (k + 1)).map (· - (ρ + 1))))
termination_by a.length
decreasing_by exacts [(split_at_rightmostMin h).1, (split_at_rightmostMin h).2.1]

@[simp, grind =] lemma phiFun_nil : phiFun [] = LabeledDyckPath.empty := by rw [phiFun]; simp

/-- Unfolding `phiFun` on a decomposed sequence `aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·)`. -/
lemma phiFun_decomp (ρ : ℕ) (aL aR : List ℕ) :
    phiFun (aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·)) =
      LabeledDyckPath.nestAdd ρ (phiFun aL) (phiFun aR) := by
  let a := aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·)
  have ha : a ≠ [] := by simp [a]
  obtain ⟨hmin, _, hL, hR⟩ := rightmostMin_decomp_unique ρ aL aR
  conv_lhs => rw [phiFun]
  rw [dite_eq_right_iff.mpr (fun h ↦ absurd h ha)]; dsimp only; rw [hL, hR, hmin]

/-- Recursive inverse $\Phi^{-1} : \mathrm{LabeledDyckPath} \to \mathrm{List}\ \mathbb{N}$
reconstructing a sequence along first-return decompositions. -/
def phiInv (d : LabeledDyckPath) : List ℕ :=
  if d.path = 0 then []
  else
    let ρ := d.labels.headD 0
    (phiInv d.left).map (ρ + ·) ++ ρ :: (phiInv d.right).map (ρ + 1 + ·)
termination_by d.path.semilength
decreasing_by exacts [DyckWord.semilength_insidePart_lt ‹_›, DyckWord.semilength_outsidePart_lt ‹_›]

@[simp, grind =] lemma phiInv_empty : phiInv LabeledDyckPath.empty = [] := by
  rw [phiInv]; simp [LabeledDyckPath.empty]

/-- Unfolding `phiInv` on a `nestAdd` labeled Dyck path. -/
lemma phiInv_nestAdd (ρ : ℕ) (dL dR : LabeledDyckPath) :
    phiInv (LabeledDyckPath.nestAdd ρ dL dR) =
      (phiInv dL).map (ρ + ·) ++ ρ :: (phiInv dR).map (ρ + 1 + ·) := by
  have hne : (LabeledDyckPath.nestAdd ρ dL dR).path ≠ 0 := fun h ↦ by
    have := congrArg DyckWord.semilength h; simp at this
  rw [phiInv, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; simp

/-- `phiInv` is a left inverse to `phiFun`. -/
theorem phiInv_phiFun (a : List ℕ) : phiInv (phiFun a) = a := by
  induction a using listMinRec with
  | hnil => simp
  | hstep ρ aL aR ihL ihR => rw [phiFun_decomp, phiInv_nestAdd, ihL, ihR]

/-- `phiFun` is a left inverse to `phiInv`. -/
theorem phiFun_phiInv (d : LabeledDyckPath) : phiFun (phiInv d) = d := by
  induction d using labeledDyckRec with
  | hempty => simp
  | hstep ρ dL dR ihL ihR => rw [phiInv_nestAdd, phiFun_decomp, ihL, ihR]

/-- `phiFun` preserves length / semilength. -/
theorem semilength_phiFun (a : List ℕ) : (phiFun a).path.semilength = a.length := by
  induction a using listMinRec with
  | hnil => simp [LabeledDyckPath.empty]
  | hstep ρ aL aR ihL ihR =>
    rw [phiFun_decomp, LabeledDyckPath.path_nestAdd, DyckWord.semilength_add,
      DyckWord.semilength_nest, ihL, ihR]; simp; omega

/-- `phiFun` maps `seqExc a` to the total label weight `(phiFun a).weight`. -/
theorem weight_phiFun (a : List ℕ) : (phiFun a).weight = seqExc a := by
  induction a using listMinRec with
  | hnil => simp [LabeledDyckPath.weight_def, LabeledDyckPath.empty]
  | hstep ρ aL aR ihL ihR =>
    rw [phiFun_decomp, LabeledDyckPath.weight_nestAdd, seqExc_decomp, ihL, ihR]

/-- For nonempty `a`, the initial up-step label of `phiFun a` equals `listMin a`. -/
theorem head_labels_phiFun {a : List ℕ} (ha : a ≠ []) :
    (phiFun a).labels.headD 0 = listMin a := by
  obtain ⟨_, _, hdecomp⟩ := split_at_rightmostMin ha; conv_lhs => rw [hdecomp, phiFun_decomp]; simp

/-- For nonempty `a`, `headD 1` of `(phiFun a).labels` also equals `listMin a`. -/
lemma headD_one_labels_phiFun {a : List ℕ} (ha : a ≠ []) :
    (phiFun a).labels.headD 1 = listMin a := by
  obtain ⟨_, _, hdecomp⟩ := split_at_rightmostMin ha; conv_lhs => rw [hdecomp, phiFun_decomp]; simp

/-- `phiFun` maps `seqAsc a` to `dyckPeaks (phiFun a).path - 1` (more precisely
`dyckPeaks (phiFun a).path = seqAsc a + if a = [] then 0 else 1`). -/
theorem dyckPeaks_phiFun (a : List ℕ) :
    dyckPeaks (phiFun a).path = seqAsc a + if a = [] then 0 else 1 := by
  induction a using listMinRec with
  | hnil => simp [LabeledDyckPath.empty]
  | hstep ρ aL aR ihL ihR =>
    have hne : aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·) ≠ [] := by simp
    have hL0 : (phiFun aL).path = 0 ↔ aL = [] := by
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, phiFun_nil]; rfl⟩
      have hlen := semilength_phiFun aL; rw [h0, DyckWord.semilength_zero] at hlen
      exact List.length_eq_zero_iff.mp hlen.symm
    rw [phiFun_decomp, LabeledDyckPath.path_nestAdd, dyckPeaks_nest_add, ihL, ihR, seqAsc_decomp,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    have hL_ite : (if (phiFun aL).path = 0 then 1 else 0) = if aL = [] then 1 else 0 := by
      by_cases hL : aL = []
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hL0.mpr hL) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hL h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hL0.mp h) hL),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hL)]
    rw [hL_ite]; split_ifs <;> omega

/-- Ascent-to-peak identity: `seqAsc a = dyckPeaks (phiFun a).path - 1`. -/
theorem seqAsc_eq_dyckPeaks_sub_one (a : List ℕ) :
    seqAsc a = dyckPeaks (phiFun a).path - 1 := by
  rw [dyckPeaks_phiFun]; split_ifs with h <;> simp [h]

/-- Strict right-to-left minima equal Dyck returns under `phiFun`. -/
theorem seqRlmin_eq_dyckReturns_phiFun (a : List ℕ) :
    seqRlmin a = dyckReturns (phiFun a).path := by
  induction a using listMinRec with
  | hnil => simp [LabeledDyckPath.empty]
  | hstep ρ aL aR _ ihR =>
    rw [seqRlmin_decomp, phiFun_decomp, LabeledDyckPath.path_nestAdd, dyckReturns_nest_add, ihR]

/-- A nonempty sequence `a` ends in `0` iff `(phiFun a).path` is primitive and its initial up step
has label `0`. -/
lemma ends_in_zero_iff_primitive_head_zero (a : List ℕ) :
    (a ≠ [] ∧ a.getLast? = some 0) ↔
      IsPrimitiveDyck (phiFun a).path ∧ (phiFun a).labels.headD 1 = 0 := by
  have hne_iff : (phiFun a).path ≠ 0 ↔ a ≠ [] := by
    refine ⟨fun h0 ha ↦ h0 (by rw [ha]; simp [LabeledDyckPath.empty]), fun ha h0 ↦ ?_⟩
    have := semilength_phiFun a; rw [h0, DyckWord.semilength_zero] at this
    exact ha (List.length_eq_zero_iff.mp this.symm)
  have hrlmin_zero : ∀ b : List ℕ, seqRlmin b = 0 ↔ b = [] := fun b ↦ by
    refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_, fun h ↦ by simp [h]⟩
    obtain ⟨_, _, hdecomp⟩ := split_at_rightmostMin hne
    rw [hdecomp, seqRlmin_decomp] at h0; omega
  rw [isPrimitiveDyck_def, ← seqRlmin_eq_dyckReturns_phiFun, hne_iff]
  constructor
  · rintro ⟨ha, hlast⟩
    obtain ⟨hk, hat, hright⟩ := rightmostMinIdx_spec ha
    have hmin0 : listMin a = 0 := Nat.eq_zero_of_le_zero (listMin_le (List.mem_of_getLast? hlast))
    have hlast0 : a[a.length - 1]'(by have := List.length_pos_of_ne_nil ha; omega) = 0 := by
      have hg := List.getLast_eq_getElem ha
      have h0 : a.getLast ha = 0 :=
        Option.some.inj (by rwa [List.getLast?_eq_some_getLast ha] at hlast)
      omega
    have hk_last : rightmostMinIdx a = a.length - 1 :=
      by_contra fun hne ↦ by have := hright (a.length - 1) (by omega) (by omega); omega
    obtain ⟨_, _, hdecomp⟩ := split_at_rightmostMin ha
    have haR_nil : (a.drop (rightmostMinIdx a + 1)).map (· - (listMin a + 1)) = [] := by
      rw [List.map_eq_nil_iff, List.drop_eq_nil_iff]; omega
    refine ⟨⟨ha, ?_⟩, by rw [headD_one_labels_phiFun ha, hmin0]⟩
    rw [hdecomp, seqRlmin_decomp, haR_nil, seqRlmin_nil]
  · rintro ⟨⟨ha, hrlmin⟩, hhead⟩
    rw [headD_one_labels_phiFun ha] at hhead; refine ⟨ha, ?_⟩
    obtain ⟨hk, hat, _⟩ := rightmostMinIdx_spec ha
    obtain ⟨_, _, hdecomp⟩ := split_at_rightmostMin ha
    rw [hdecomp, seqRlmin_decomp] at hrlmin
    have haR_nil : (a.drop (rightmostMinIdx a + 1)).map (· - (listMin a + 1)) = [] :=
      (hrlmin_zero _).mp (by omega)
    rw [List.map_eq_nil_iff, List.drop_eq_nil_iff] at haR_nil
    rw [List.getLast?_eq_some_getLast ha, List.getLast_eq_getElem, Option.some.injEq]
    simpa [show rightmostMinIdx a = a.length - 1 by omega, hhead] using hat

/-- Levels of `a` equal `lv (phiFun a)`. -/
theorem seqLev_eq_lv_phiFun (a : List ℕ) : seqLev a = (phiFun a).lv := by
  induction a using listMinRec with
  | hnil => simp
  | hstep ρ aL aR ihL ihR =>
    rw [seqLev_decomp, phiFun_decomp, LabeledDyckPath.lv_nestAdd, deltaLabel_def, ihL, ihR]
    split_ifs with h1 h2 h2
    exacts [rfl, absurd ((ends_in_zero_iff_primitive_head_zero aL).mp h1) h2,
      absurd ((ends_in_zero_iff_primitive_head_zero aL).mpr h2) h1, rfl]

/-- Explicit bijection $\Phi : \mathcal{A}_{\ell, r} \simeq \mathcal{D}_{\ell, r}$ between
excess-`r` nonnegative integer sequences and weight-`r` labeled Dyck paths. -/
def phiEquiv (ℓ r : ℕ) : { a // a ∈ seqSetA ℓ r } ≃ { d // d ∈ labeledDyckSetD ℓ r } where
  toFun a := ⟨phiFun a.1, by
    have ha := mem_seqSetA.mp a.2
    exact mem_labeledDyckSetD.mpr ⟨(semilength_phiFun a.1).trans ha.1,
      (weight_phiFun a.1).trans ha.2⟩⟩
  invFun d := ⟨phiInv d.1, by
    have hd := mem_labeledDyckSetD.mp d.2
    have hsemi := semilength_phiFun (phiInv d.1); have hwt := weight_phiFun (phiInv d.1)
    rw [phiFun_phiInv] at hsemi hwt
    exact mem_seqSetA.mpr ⟨hsemi.symm.trans hd.1, hwt.symm.trans hd.2⟩⟩
  left_inv a := Subtype.ext (phiInv_phiFun a.1)
  right_inv d := Subtype.ext (phiFun_phiInv d.1)

@[simp, grind =] lemma phiEquiv_apply (ℓ r : ℕ) (a : { a // a ∈ seqSetA ℓ r }) :
    (phiEquiv ℓ r a).1 = phiFun a.1 := rfl

@[simp, grind =] lemma phiEquiv_symm_apply (ℓ r : ℕ) (d : { d // d ∈ labeledDyckSetD ℓ r }) :
    ((phiEquiv ℓ r).symm d).1 = phiInv d.1 := rfl

/-- Cardinality of $\mathcal{A}_{\ell, r}$ for $\ell \ge 1$:
$|\mathcal{A}_{\ell, r}| = C_\ell \binom{r + \ell - 1}{\ell - 1}$. -/
theorem card_seqSetA {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r : ℕ) :
    (seqSetA ℓ r).card = catalan ℓ * (r + ℓ - 1).choose (ℓ - 1) := by
  have hcard : (seqSetA ℓ r).card = (labeledDyckSetD ℓ r).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]; exact Fintype.card_congr (phiEquiv ℓ r)
  rw [hcard, card_labeledDyckSetD hℓ r]

/-- Base case `seqSetA 0 0 = {[]}`. -/
lemma seqSetA_zero_zero : seqSetA 0 0 = {[]} := by
  ext a; simp only [mem_seqSetA, Finset.mem_singleton]
  exact ⟨fun ⟨hlen, _⟩ ↦ List.length_eq_zero_iff.mp hlen, fun h ↦ by simp [h]⟩

/-- For `ℓ = 0` and `r > 0`, `seqSetA 0 r = ∅`. -/
lemma seqSetA_zero_of_pos {r : ℕ} (hr : 0 < r) : seqSetA 0 r = ∅ := by
  ext a; simp only [mem_seqSetA, Finset.notMem_empty, iff_false]
  rintro ⟨hlen, hexc⟩; rw [List.length_eq_zero_iff.mp hlen, seqExc_nil] at hexc; omega

end DecoratedDyckBijection

end Papers.arxiv_2609_30097
