module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirban Banerjee, Abisek Dewan, Rajiv
   Mishra, "Even-Intersecting Families of Permutations", arXiv:2609.21645,
   https://arxiv.org/abs/2609.21645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.DoubleFactorial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_21645.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Central
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares

/-!
# Asymptotic Size of the Cameron--Deza--Frankl Character Sum

This module formalizes Appendix A (`lem:CDF-sum-asymptotic`) of *Even-Intersecting Families of
Permutations* (`arXiv:2609.21645`), establishing matching polynomial-factor upper and lower bounds
for the Cameron--Deza--Frankl character sum

`S(n) = ∑_{λ ⊢ n, λ_1 ≥ n / 2} (f^λ)^2`

when `n = 2 * m` is even, and deducing the logarithmic asymptotic `S(n) = 8^{n/2 + O(log n)} n!!`.

## Main declarations

* `Papers.arxiv_2609_21645.standardCount_le_choose_mul_standardCount_tailPartition`:
  upper bound `f^λ ≤ binom(n - 1, tailSum λ) * f^{tailPartition λ}` via row-`0` complementation.
* `Papers.arxiv_2609_21645.cdfCharSum_two_mul_le`:
  upper bound `S(2m) ≤ (1 / 2) * binom(2m, m)^2 * m!` for `m ≥ 1`.
* `Papers.arxiv_2609_21645.twoRowEqual` and
  `Papers.arxiv_2609_21645.standardCount_twoRowEqual`:
  the two-row shape `(m, m) ⊢ 2m` and `f^{(m,m)} = binom(2m, m) / (m + 1)`.
* `Papers.arxiv_2609_21645.prependFirstRow` and
  `Papers.arxiv_2609_21645.standardCount_twoRowEqual_mul_le`:
  the injection `(T_0, T_μ) ↦ T_{(m,μ)}` proving `f^{(m,m)} f^μ ≤ f^{(m,μ)}`.
* `Papers.arxiv_2609_21645.cdfCharSum_two_mul_ge` and
  `Papers.arxiv_2609_21645.cdfCharSum_two_mul_bounds`:
  two-sided bound `binom(2m, m)^2 m! / (m + 1)^2 ≤ S(2m) ≤ (1 / 2) binom(2m, m)^2 m!`.
* `Papers.arxiv_2609_21645.cdfCharSum_two_mul_doubleFactorial_bounds`,
  `Papers.arxiv_2609_21645.cdfCharSum_log_ratio_bound`, and
  `Papers.arxiv_2609_21645.cdfCharSum_asymptotic`:
  double-factorial comparison and `S(n) = 8^{n/2 + O(log n)} n!!` for even `n ≥ 4`.

## Source correspondence

* `main.tex` L1427--1530 (`app:CDF-asymptotic`,
  `lem:CDF-sum-asymptotic`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21645

open Finset Nat TauCeti

/-! ### Part 1: Upper Bound on `f^λ` and `S(2m)` -/

section UpperBound

/-- A partition `λ ⊢ n` is uniquely determined by `(tailSum λ, tailPartition λ)`. -/
theorem tailSum_tailPartition_injective (n : ℕ) :
    Function.Injective
      (fun lam : n.Partition ↦ (⟨tailSum lam, tailPartition lam⟩ : Σ k : ℕ, k.Partition)) := by
  intro lam₁ lam₂ h
  rcases eq_or_ne n 0 with rfl | hn
  · exact Subsingleton.elim lam₁ lam₂
  · have hk : tailSum lam₁ = tailSum lam₂ := congrArg Sigma.fst h
    have hrow : firstRowLen lam₁ = firstRowLen lam₂ := by
      have h1 := firstRowLen_add_tailSum lam₁
      have h2 := firstRowLen_add_tailSum lam₂
      omega
    have hparts : (tailPartition lam₁).parts = (tailPartition lam₂).parts :=
      congrArg (fun x : Σ k : ℕ, k.Partition ↦ x.2.parts) h
    rw [tailPartition_parts, tailPartition_parts, hrow] at hparts
    have hm₁ := firstRowLen_mem_parts (Nat.pos_of_ne_zero hn) lam₁
    have hm₂ := firstRowLen_mem_parts (Nat.pos_of_ne_zero hn) lam₂
    ext1
    rw [← Multiset.cons_erase hm₁, ← Multiset.cons_erase hm₂, hrow, hparts]

private def tailCellEquiv {n : ℕ} (lam : n.Partition) :
    ↥(YoungDiagram.ofPartition (tailPartition lam)).cells ≃
      {c : ↥(YoungDiagram.ofPartition lam).cells // 0 < (c : ℕ × ℕ).1} where
  toFun c := ⟨⟨(c.1.1 + 1, c.1.2), by
    change (c.1.1 + 1, c.1.2) ∈ YoungDiagram.ofPartition lam
    rw [YoungDiagram.mem_iff_lt_rowLen, ← rowLen_ofPartition_tailPartition]
    exact YoungDiagram.mem_iff_lt_rowLen.mp c.2⟩, Nat.succ_pos _⟩
  invFun c := ⟨(c.1.1.1 - 1, c.1.1.2), by
    change (c.1.1.1 - 1, c.1.1.2) ∈ YoungDiagram.ofPartition (tailPartition lam)
    rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_ofPartition_tailPartition,
      Nat.sub_add_cancel c.2]
    exact YoungDiagram.mem_iff_lt_rowLen.mp c.1.2⟩
  left_inv c := Subtype.ext (Prod.ext (by simp) rfl)
  right_inv c := Subtype.ext (Subtype.ext (Prod.ext (Nat.sub_add_cancel c.2) rfl))

private lemma val_pos_of_row_pos {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {c : ↥μ.cells} (hc : 0 < (c : ℕ × ℕ).1) : 0 < (T c).val :=
  lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp (T.col_strict hc c.2))

private def tailLabelSet {n : ℕ} (lam : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    Finset (Fin (YoungDiagram.ofPartition lam).card) :=
  Finset.univ.image fun c : ↥(YoungDiagram.ofPartition (tailPartition lam)).cells ↦
    T (tailCellEquiv lam c).1

private lemma tailLabelSet_card {n : ℕ} (lam : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    #(tailLabelSet lam T) = (YoungDiagram.ofPartition (tailPartition lam)).card := by
  rw [tailLabelSet, Finset.card_image_of_injective]
  · simp [YoungDiagram.card]
  · intro c₁ c₂ h
    exact (tailCellEquiv lam).injective (Subtype.ext (T.injective h))

private lemma zero_notMem_tailLabelSet {n : ℕ} (hn : 0 < n) (lam : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    (⟨0, by rw [YoungDiagram.card_ofPartition]; exact hn⟩ :
        Fin (YoungDiagram.ofPartition lam).card) ∉ tailLabelSet lam T := by
  rw [tailLabelSet, Finset.mem_image]
  rintro ⟨c, -, hc⟩
  have hpos := val_pos_of_row_pos T (tailCellEquiv lam c).2
  have h0 : (T (tailCellEquiv lam c).1).val = 0 := congrArg Fin.val hc
  omega

private noncomputable def tailTableau {n : ℕ} (lam : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    StandardYoungTableau (YoungDiagram.ofPartition (tailPartition lam)) :=
  let ν := YoungDiagram.ofPartition (tailPartition lam)
  let S := tailLabelSet lam T
  let hS : #S = ν.card := tailLabelSet_card lam T
  let iso := S.orderIsoOfFin hS
  let e : ↥ν.cells ≃ ↥S := Equiv.ofBijective
    (fun c ↦ ⟨T (tailCellEquiv lam c).1, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩)
    ⟨fun c₁ c₂ h ↦ (tailCellEquiv lam).injective
        (Subtype.ext (T.injective (congrArg Subtype.val h))),
     fun ⟨y, hy⟩ ↦ by obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hy; exact ⟨c, rfl⟩⟩
  { toTableau := e.trans iso.symm.toEquiv
    row_strict' := by
      intro i j₁ j₂ hij hcell
      have hcell' : ((i + 1, j₂) : ℕ × ℕ) ∈ YoungDiagram.ofPartition lam := by
        rw [YoungDiagram.mem_iff_lt_rowLen, ← rowLen_ofPartition_tailPartition]
        exact YoungDiagram.mem_iff_lt_rowLen.mp hcell
      have hlt := T.row_strict hij hcell'
      change iso.symm (e ⟨(i, j₁), ν.up_left_mem le_rfl hij.le hcell⟩) <
        iso.symm (e ⟨(i, j₂), hcell⟩)
      rw [← iso.lt_iff_lt, iso.apply_symm_apply, iso.apply_symm_apply]
      exact hlt
    col_strict' := by
      intro i₁ i₂ j hij hcell
      have hcell' : ((i₂ + 1, j) : ℕ × ℕ) ∈ YoungDiagram.ofPartition lam := by
        rw [YoungDiagram.mem_iff_lt_rowLen, ← rowLen_ofPartition_tailPartition]
        exact YoungDiagram.mem_iff_lt_rowLen.mp hcell
      have hlt := T.col_strict (Nat.succ_lt_succ hij) hcell'
      change iso.symm (e ⟨(i₁, j), ν.up_left_mem hij.le le_rfl hcell⟩) <
        iso.symm (e ⟨(i₂, j), hcell⟩)
      rw [← iso.lt_iff_lt, iso.apply_symm_apply, iso.apply_symm_apply]
      exact hlt }

private lemma tailLabelSet_orderIsoOfFin_tailTableau {n : ℕ} (lam : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam))
    (c : ↥(YoungDiagram.ofPartition (tailPartition lam)).cells) :
    ((tailLabelSet lam T).orderIsoOfFin (tailLabelSet_card lam T) (tailTableau lam T c)).1 =
      T (tailCellEquiv lam c).1 := by
  change ((tailLabelSet lam T).orderIsoOfFin (tailLabelSet_card lam T)
    (((tailLabelSet lam T).orderIsoOfFin (tailLabelSet_card lam T)).symm
      ⟨T (tailCellEquiv lam c).1, _⟩)).1 = _
  rw [OrderIso.apply_symm_apply]

private lemma image_rowZero_eq_compl_tailLabelSet {n : ℕ} (lam : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    let μ := YoungDiagram.ofPartition lam
    Finset.univ.image
      (fun j : Fin (μ.rowLen 0) ↦
        T ⟨(0, j.1), YoungDiagram.mem_iff_lt_rowLen.mpr j.2⟩) =
      Finset.univ \ tailLabelSet lam T := by
  classical
  intro μ
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff, tailLabelSet]
  constructor
  · rintro ⟨j, hj⟩ ⟨c, hc⟩
    have hval := congrArg (fun x : ↥μ.cells ↦ (x : ℕ × ℕ).1) (T.injective (hc.trans hj.symm))
    have hcpos : 0 < (tailCellEquiv lam c).1.1.1 := (tailCellEquiv lam c).2
    change (tailCellEquiv lam c).1.1.1 = 0 at hval
    omega
  · intro hy
    let c := T.toTableau.symm y
    have hc0 : (c : ℕ × ℕ).1 = 0 := by
      by_contra hne
      have hpos : 0 < (c : ℕ × ℕ).1 := Nat.pos_of_ne_zero hne
      apply hy
      refine ⟨(tailCellEquiv lam).symm ⟨c, hpos⟩, ?_⟩
      have heq : (tailCellEquiv lam ((tailCellEquiv lam).symm ⟨c, hpos⟩)).1 = c :=
        congrArg Subtype.val ((tailCellEquiv lam).apply_symm_apply ⟨c, hpos⟩)
      rw [heq]
      exact T.toTableau.apply_symm_apply y
    have hj : (c : ℕ × ℕ).2 < μ.rowLen 0 := by
      rw [← YoungDiagram.mem_iff_lt_rowLen, ← hc0]
      exact c.2
    refine ⟨⟨(c : ℕ × ℕ).2, hj⟩, ?_⟩
    have hcell : (⟨(0, (c : ℕ × ℕ).2), YoungDiagram.mem_iff_lt_rowLen.mpr hj⟩ : ↥μ.cells) = c :=
      Subtype.ext (Prod.ext hc0.symm rfl)
    rw [hcell]
    exact T.toTableau.apply_symm_apply y

/-- For any partition `λ ⊢ n` with `n > 0`, the number of standard Young tableaux of shape `λ` is
at most `binom(n - 1, tailSum λ) * f^{tailPartition λ}`. -/
theorem standardCount_le_choose_mul_standardCount_tailPartition {n : ℕ} (hn : 0 < n)
    (lam : n.Partition) :
    standardCount (YoungDiagram.ofPartition lam) ≤
      (n - 1).choose (tailSum lam) *
        standardCount (YoungDiagram.ofPartition (tailPartition lam)) := by
  classical
  let μ := YoungDiagram.ofPartition lam
  let ν := YoungDiagram.ofPartition (tailPartition lam)
  let z0 : Fin μ.card := ⟨0, by rw [YoungDiagram.card_ofPartition]; exact hn⟩
  let dom : Finset (Fin μ.card) := Finset.univ.erase z0
  have hdom : #dom = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_fin,
      YoungDiagram.card_ofPartition]
  let f : StandardYoungTableau μ → ↥(dom.powersetCard ν.card) × StandardYoungTableau ν :=
    fun T ↦
      (⟨tailLabelSet lam T, Finset.mem_powersetCard.mpr
        ⟨fun x hx ↦ Finset.mem_erase.mpr
            ⟨fun hx0 ↦ zero_notMem_tailLabelSet hn lam T (by subst hx0; exact hx),
              Finset.mem_univ x⟩,
          tailLabelSet_card lam T⟩⟩,
       tailTableau lam T)
  have hf : Function.Injective f := by
    intro T₁ T₂ h
    have hS : tailLabelSet lam T₁ = tailLabelSet lam T₂ := congrArg (fun p ↦ p.1.1) h
    have hT : tailTableau lam T₁ = tailTableau lam T₂ := congrArg Prod.snd h
    have htail : ∀ c : ↥ν.cells, T₁ (tailCellEquiv lam c).1 = T₂ (tailCellEquiv lam c).1 := by
      intro c
      have h1 := tailLabelSet_orderIsoOfFin_tailTableau lam T₁ c
      have h2 := tailLabelSet_orderIsoOfFin_tailTableau lam T₂ c
      rw [← h1, ← h2, hT]
      have hord : ∀ {S₁ S₂ : Finset (Fin μ.card)} (_h12 : S₁ = S₂)
          (hk1 : #S₁ = ν.card) (hk2 : #S₂ = ν.card) (x : Fin ν.card),
          (S₁.orderIsoOfFin hk1 x).1 = (S₂.orderIsoOfFin hk2 x).1 := by
        rintro S₁ _ rfl hk1 hk2 x
        rfl
      exact hord hS (tailLabelSet_card lam T₁) (tailLabelSet_card lam T₂) (tailTableau lam T₂ c)
    let row0Map := fun (T : StandardYoungTableau μ) (j : Fin (μ.rowLen 0)) ↦
      T ⟨(0, j.1), YoungDiagram.mem_iff_lt_rowLen.mpr j.2⟩
    have hmono : ∀ T, StrictMono (row0Map T) := fun T j₁ j₂ hj ↦
      T.row_strict hj (YoungDiagram.mem_iff_lt_rowLen.mpr j₂.2)
    have him1 := image_rowZero_eq_compl_tailLabelSet lam T₁
    have him2 := image_rowZero_eq_compl_tailLabelSet lam T₂
    have hcardR : #(Finset.univ \ tailLabelSet lam T₁) = μ.rowLen 0 := by
      rw [← him1, Finset.card_image_of_injective _ (hmono T₁).injective, Finset.card_fin]
    have hrow0 : row0Map T₁ = row0Map T₂ := by
      have he1 := Finset.orderEmbOfFin_unique hcardR
        (fun j ↦ him1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)) (hmono T₁)
      have he2 := Finset.orderEmbOfFin_unique hcardR
        (fun j ↦ hS ▸ him2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)) (hmono T₂)
      exact he1.trans he2.symm
    apply StandardYoungTableau.ext
    intro c
    rcases c with ⟨⟨i, j⟩, hc⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have hj : j < μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp hc
      exact congrArg (fun g : Fin (μ.rowLen 0) → Fin μ.card ↦ g ⟨j, hj⟩) hrow0
    · have heq : (tailCellEquiv lam ((tailCellEquiv lam).symm ⟨⟨(i, j), hc⟩, hi⟩)).1 =
          ⟨(i, j), hc⟩ :=
        congrArg Subtype.val ((tailCellEquiv lam).apply_symm_apply ⟨⟨(i, j), hc⟩, hi⟩)
      simpa [heq] using htail ((tailCellEquiv lam).symm ⟨⟨(i, j), hc⟩, hi⟩)
  calc
    standardCount μ = Fintype.card (StandardYoungTableau μ) := standardCount_def μ
    _ ≤ Fintype.card (↥(dom.powersetCard ν.card) × StandardYoungTableau ν) :=
      Fintype.card_le_of_injective f hf
    _ = #(dom.powersetCard ν.card) * Fintype.card (StandardYoungTableau ν) := by
      rw [Fintype.card_prod, Fintype.card_coe]
    _ = (n - 1).choose (tailSum lam) * standardCount ν := by
      rw [Finset.card_powersetCard, hdom, YoungDiagram.card_ofPartition, standardCount_def]

/-- For `m ≥ 1`, `∑_{k=0}^m k! ≤ 2 * m!`. -/
theorem sum_factorial_le_two_mul_factorial {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (m + 1), k ! ≤ 2 * m ! := by
  induction m, hm using Nat.le_induction with
  | base => simp [Finset.sum_range_succ]
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    have h2 : 2 * m ! ≤ (m + 1) * m ! := Nat.mul_le_mul_right _ (by omega)
    rw [← Nat.factorial_succ] at h2
    omega

/-- For `m ≥ 1` and any `k`, `2 * binom(2m - 1, k) ≤ binom(2m, m)`. -/
theorem choose_two_mul_pred_le_div_two {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    2 * (2 * m - 1).choose k ≤ (2 * m).choose m := by
  have hm0 : m ≠ 0 := by omega
  have hmid : (2 * m - 1).choose k ≤ (2 * m - 1).choose (m - 1) := by
    have h := Nat.choose_le_middle k (2 * m - 1)
    rwa [show (2 * m - 1) / 2 = m - 1 by omega] at h
  have h2 : (2 * m).choose m = 2 * (2 * m - 1).choose (m - 1) :=
    Nat.choose_mul_right hm0
  omega

/-- Integer upper bound `2 * S(2m) ≤ binom(2m, m)^2 * m!` for `m ≥ 1`. -/
theorem cdfCharSum_two_mul_le_nat {m : ℕ} (hm : 1 ≤ m) :
    2 * cdfCharSum (2 * m) ≤ ((2 * m).choose m) ^ 2 * m ! := by
  classical
  let P : Finset (2 * m).Partition :=
    Finset.univ.filter fun lam : (2 * m).Partition ↦ (2 * m) / 2 ≤ firstRowLen lam
  let g : (2 * m).Partition → Σ k : ℕ, k.Partition :=
    fun lam ↦ ⟨tailSum lam, tailPartition lam⟩
  let T : Finset (Σ k : ℕ, k.Partition) :=
    (Finset.range (m + 1)).sigma fun _ ↦ (Finset.univ : Finset _)
  have hgT : ∀ lam ∈ P, g lam ∈ T := by
    intro lam hlam
    have hfirst : m ≤ firstRowLen lam := by
      have := (Finset.mem_filter.mp hlam).2
      omega
    have hadd := firstRowLen_add_tailSum lam
    rw [Finset.mem_sigma, Finset.mem_range]
    exact ⟨by change tailSum lam < m + 1; omega, Finset.mem_univ _⟩
  have hsum1 : cdfCharSum (2 * m) ≤
      ∑ p ∈ T, (2 * m - 1).choose p.1 ^ 2 *
        standardCount (YoungDiagram.ofPartition p.2) ^ 2 := by
    rw [cdfCharSum_def]
    calc
      ∑ lam ∈ P, standardCount (YoungDiagram.ofPartition lam) ^ 2
          ≤ ∑ lam ∈ P, ((2 * m - 1).choose (g lam).1 ^ 2 *
              standardCount (YoungDiagram.ofPartition (g lam).2) ^ 2) := by
            refine Finset.sum_le_sum fun lam _ ↦ ?_
            have h1 := standardCount_le_choose_mul_standardCount_tailPartition
              (by omega : 0 < 2 * m) lam
            calc
              standardCount (YoungDiagram.ofPartition lam) ^ 2
                  ≤ ((2 * m - 1).choose (tailSum lam) *
                      standardCount (YoungDiagram.ofPartition (tailPartition lam))) ^ 2 :=
                    Nat.pow_le_pow_left h1 2
              _ = _ := by rw [mul_pow]
      _ = ∑ p ∈ P.image g, ((2 * m - 1).choose p.1 ^ 2 *
              standardCount (YoungDiagram.ofPartition p.2) ^ 2) := by
            rw [Finset.sum_image]
            intro x _ y _ hxy
            exact tailSum_tailPartition_injective (2 * m) hxy
      _ ≤ ∑ p ∈ T, ((2 * m - 1).choose p.1 ^ 2 *
              standardCount (YoungDiagram.ofPartition p.2) ^ 2) :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hgT)
  have hsum2 : ∑ p ∈ T, (2 * m - 1).choose p.1 ^ 2 *
        standardCount (YoungDiagram.ofPartition p.2) ^ 2 =
      ∑ k ∈ Finset.range (m + 1), (2 * m - 1).choose k ^ 2 * k ! := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp
    rw [← Finset.mul_sum, sum_sq_standardCount k]
  have hmul4 : 4 * cdfCharSum (2 * m) ≤
      ∑ k ∈ Finset.range (m + 1), (4 * (2 * m - 1).choose k ^ 2) * k ! := by
    calc
      4 * cdfCharSum (2 * m)
          ≤ 4 * ∑ k ∈ Finset.range (m + 1), (2 * m - 1).choose k ^ 2 * k ! :=
            Nat.mul_le_mul_left 4 (hsum1.trans_eq hsum2)
      _ = ∑ k ∈ Finset.range (m + 1), 4 * ((2 * m - 1).choose k ^ 2 * k !) := Finset.mul_sum ..
      _ = ∑ k ∈ Finset.range (m + 1), (4 * (2 * m - 1).choose k ^ 2) * k ! :=
            Finset.sum_congr rfl fun k _ ↦ by ring
  have hstep : ∑ k ∈ Finset.range (m + 1), (4 * (2 * m - 1).choose k ^ 2) * k ! ≤
      2 * (((2 * m).choose m) ^ 2 * m !) := by
    calc
      ∑ k ∈ Finset.range (m + 1), (4 * (2 * m - 1).choose k ^ 2) * k !
          ≤ ∑ k ∈ Finset.range (m + 1), ((2 * m).choose m) ^ 2 * k ! := by
            refine Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_right _ ?_
            have hsq := Nat.pow_le_pow_left (choose_two_mul_pred_le_div_two hm k) 2
            linarith
      _ = ((2 * m).choose m) ^ 2 * ∑ k ∈ Finset.range (m + 1), k ! :=
            (Finset.mul_sum ..).symm
      _ ≤ ((2 * m).choose m) ^ 2 * (2 * m !) :=
            Nat.mul_le_mul_left _ (sum_factorial_le_two_mul_factorial hm)
      _ = 2 * (((2 * m).choose m) ^ 2 * m !) := by ring
  have h4 := hmul4.trans hstep
  omega

/-- Upper bound `S(2m) ≤ (1 / 2) * binom(2m, m)^2 * m!` in `ℝ` for `m ≥ 1`. -/
theorem cdfCharSum_two_mul_le {m : ℕ} (hm : 1 ≤ m) :
    (cdfCharSum (2 * m) : ℝ) ≤
      (1 / 2 : ℝ) * (((2 * m).choose m : ℝ) ^ 2) * (Nat.factorial m : ℝ) := by
  have hnat : (2 * cdfCharSum (2 * m) : ℝ) ≤ (((2 * m).choose m) ^ 2 * m ! : ℕ) := by
    exact_mod_cast cdfCharSum_two_mul_le_nat hm
  push_cast at hnat
  linarith

end UpperBound

/-! ### Part 2: Lower Bound on `S(2m)` -/

section LowerBound

/-- The two-row equal partition `(m, m) ⊢ 2m` (empty partition when `m = 0`). -/
def twoRowEqual (m : ℕ) : (2 * m).Partition where
  parts := if m = 0 then 0 else {m, m}
  parts_pos {k hk} := by
    split_ifs at hk with hm
    · simp at hk
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> omega
  parts_sum := by
    split_ifs with hm
    · subst hm; simp
    · simp [two_mul]

/-- The parts multiset of `twoRowEqual m`. -/
theorem twoRowEqual_parts (m : ℕ) :
    (twoRowEqual m).parts = if m = 0 then 0 else {m, m} := (rfl)

@[simp]
theorem twoRowEqual_zero : twoRowEqual 0 = Nat.Partition.indiscrete 0 := by
  ext1
  simp

/-- For `m ≥ 1`, the descending sorted parts of `twoRowEqual m` are `[m, m]`. -/
theorem sort_parts_twoRowEqual {m : ℕ} (hm : 1 ≤ m) :
    (twoRowEqual m).parts.sort (· ≥ ·) = [m, m] := by
  have hm0 : m ≠ 0 := by omega
  rw [twoRowEqual_parts]
  simp only [hm0, ↓reduceIte]
  have hpair : ([m, m] : List ℕ).Pairwise (· ≥ ·) := by simp
  have hanti : Std.Antisymm (fun x y : ℕ ↦ x ≥ y) := ⟨fun _ _ h1 h2 ↦ le_antisymm h2 h1⟩
  refine @List.Perm.eq_of_pairwise' _ (· ≥ ·) hanti _ _
    (Multiset.pairwise_sort ({m, m} : Multiset ℕ) (· ≥ ·)) hpair ?_
  apply Multiset.coe_eq_coe.mp
  rw [Multiset.sort_eq]
  rfl

/-- Row `0` of `twoRowEqual m` has length `m`. -/
theorem rowLen_ofPartition_twoRowEqual_zero (m : ℕ) :
    (YoungDiagram.ofPartition (twoRowEqual m)).rowLen 0 = m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [YoungDiagram.rowLen_ofPartition, sort_parts_twoRowEqual (Nat.pos_of_ne_zero hm)]
    rfl

/-- Row `1` of `twoRowEqual m` has length `m`. -/
theorem rowLen_ofPartition_twoRowEqual_one (m : ℕ) :
    (YoungDiagram.ofPartition (twoRowEqual m)).rowLen 1 = m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [YoungDiagram.rowLen_ofPartition, sort_parts_twoRowEqual (Nat.pos_of_ne_zero hm)]
    rfl

/-- Rows `i ≥ 2` of `twoRowEqual m` are empty. -/
theorem rowLen_ofPartition_twoRowEqual_of_two_le {m i : ℕ} (hi : 2 ≤ i) :
    (YoungDiagram.ofPartition (twoRowEqual m)).rowLen i = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [YoungDiagram.rowLen_ofPartition, sort_parts_twoRowEqual (Nat.pos_of_ne_zero hm)]
    rcases i with _ | _ | k
    · omega
    · omega
    · simp

/-- The Young diagram of `twoRowEqual m` has at most `2` rows. -/
theorem colLen_zero_ofPartition_twoRowEqual_le (m : ℕ) :
    (YoungDiagram.ofPartition (twoRowEqual m)).colLen 0 ≤ 2 := by
  rw [YoungDiagram.colLen_zero_ofPartition, twoRowEqual_parts]
  split_ifs <;> simp

theorem mem_ofPartition_twoRowEqual_iff {m i j : ℕ} :
    (i, j) ∈ YoungDiagram.ofPartition (twoRowEqual m) ↔ i < 2 ∧ j < m := by
  rw [YoungDiagram.mem_iff_lt_rowLen]
  rcases Nat.lt_trichotomy i 1 with hi0 | rfl | hi2
  · have : i = 0 := by omega
    subst this
    rw [rowLen_ofPartition_twoRowEqual_zero]
    simp
  · rw [rowLen_ofPartition_twoRowEqual_one]
    simp
  · rw [rowLen_ofPartition_twoRowEqual_of_two_le hi2]
    omega

/-- `f^{(m,m)} * (m + 1) = binom(2m, m)` via the Frobenius beta-number formula (`r = 2`). -/
theorem standardCount_twoRowEqual (m : ℕ) :
    standardCount (YoungDiagram.ofPartition (twoRowEqual m)) * (m + 1) = (2 * m).choose m := by
  let D := YoungDiagram.ofPartition (twoRowEqual m)
  have hbeta := standardCount_mul_prod_factorial_betaNumber D
    (colLen_zero_ofPartition_twoRowEqual_le m)
  have hb0 : D.betaNumber 2 0 = m + 1 := by
    rw [YoungDiagram.betaNumber_def, rowLen_ofPartition_twoRowEqual_zero]
  have hb1 : D.betaNumber 2 1 = m := by
    rw [YoungDiagram.betaNumber_def, rowLen_ofPartition_twoRowEqual_one]
    omega
  have hprodL : ∏ i ∈ Finset.range 2, (D.betaNumber 2 i)! = (m + 1)! * m ! := by
    rw [Finset.prod_range_succ, Finset.prod_range_one, hb0, hb1]
  have hprodR : ∏ k ∈ Finset.range 2, ∏ l ∈ Finset.Ico (k + 1) 2,
      (D.betaNumber 2 k - D.betaNumber 2 l) = 1 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    have h01 : Finset.Ico 1 2 = {1} := by decide
    have h12 : Finset.Ico 2 2 = ∅ := by decide
    rw [h01, h12, Finset.prod_singleton, Finset.prod_empty, mul_one, hb0, hb1]
    omega
  rw [hprodL, hprodR, mul_one, YoungDiagram.card_ofPartition, Nat.factorial_succ] at hbeta
  have hch : (2 * m).choose m * m ! * m ! = (2 * m)! := by
    simpa [two_mul] using Nat.add_choose_mul_factorial_mul_factorial m m
  have hmul : (standardCount D * (m + 1)) * (m ! * m !) = (2 * m).choose m * (m ! * m !) := by
    calc
      (standardCount D * (m + 1)) * (m ! * m !)
          = standardCount D * ((m + 1) * m ! * m !) := by ring
      _ = (2 * m)! := hbeta
      _ = (2 * m).choose m * (m ! * m !) := by rw [← hch]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos m)) hmul

/-- Prepend a first row of length `m` to a partition `μ ⊢ m`, forming `(m, μ) ⊢ 2m`. -/
def prependFirstRow (m : ℕ) (μ : m.Partition) : (2 * m).Partition where
  parts := if m = 0 then 0 else m ::ₘ μ.parts
  parts_pos {k hk} := by
    split_ifs at hk with hm
    · simp at hk
    · rcases Multiset.mem_cons.mp hk with rfl | hmem
      · exact Nat.pos_of_ne_zero hm
      · exact μ.parts_pos hmem
  parts_sum := by
    split_ifs with hm
    · subst hm; simp
    · rw [Multiset.sum_cons, μ.parts_sum, two_mul]

/-- The parts multiset of `prependFirstRow m μ`. -/
theorem prependFirstRow_parts (m : ℕ) (μ : m.Partition) :
    (prependFirstRow m μ).parts = if m = 0 then 0 else m ::ₘ μ.parts := (rfl)

/-- For `m ≥ 1`, the descending sorted parts of `(m, μ)` begin with `m`. -/
theorem sort_parts_prependFirstRow {m : ℕ} (hm : 1 ≤ m) (μ : m.Partition) :
    (prependFirstRow m μ).parts.sort (· ≥ ·) = m :: μ.parts.sort (· ≥ ·) := by
  have hm0 : m ≠ 0 := by omega
  rw [prependFirstRow_parts]
  simp only [hm0, ↓reduceIte]
  have hle : ∀ x ∈ μ.parts.sort (· ≥ ·), m ≥ x := by
    intro x hx
    have hx' : x ∈ μ.parts := (Multiset.mem_sort _).mp hx
    have hsum := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hx'
    rw [μ.parts_sum] at hsum
    exact hsum
  have hpair : (m :: μ.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    List.pairwise_cons.mpr ⟨hle, Multiset.pairwise_sort μ.parts (· ≥ ·)⟩
  have hanti : Std.Antisymm (fun x y : ℕ ↦ x ≥ y) := ⟨fun _ _ h1 h2 ↦ le_antisymm h2 h1⟩
  refine @List.Perm.eq_of_pairwise' _ (· ≥ ·) hanti _ _
    (Multiset.pairwise_sort (m ::ₘ μ.parts) (· ≥ ·)) hpair ?_
  apply Multiset.coe_eq_coe.mp
  rw [Multiset.sort_eq]
  change (m ::ₘ μ.parts) = m ::ₘ ↑(μ.parts.sort (· ≥ ·))
  rw [Multiset.sort_eq]

@[simp]
theorem firstRowLen_prependFirstRow (m : ℕ) (μ : m.Partition) :
    firstRowLen (prependFirstRow m μ) = m := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [firstRowLen_eq_headD, prependFirstRow_parts]
    simp
  · rw [firstRowLen_eq_headD, sort_parts_prependFirstRow (Nat.pos_of_ne_zero hm)]
    rfl

@[simp]
theorem tailSum_prependFirstRow (m : ℕ) (μ : m.Partition) :
    tailSum (prependFirstRow m μ) = m := by
  rw [tailSum_def, firstRowLen_prependFirstRow]
  omega

/-- Removing the prepended first row from `(m, μ)` recovers the parts of `μ`. -/
theorem tailPartition_parts_prependFirstRow (m : ℕ) (μ : m.Partition) :
    (tailPartition (prependFirstRow m μ)).parts = μ.parts := by
  rw [tailPartition_parts, firstRowLen_prependFirstRow, prependFirstRow_parts]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Subsingleton.elim μ (Nat.Partition.indiscrete 0)]
  · simp [hm, Multiset.erase_cons_head]

/-- Prepending a first row of length `m` is injective on `m.Partition`. -/
theorem prependFirstRow_injective (m : ℕ) :
    Function.Injective (prependFirstRow m) := by
  intro μ₁ μ₂ h
  rcases eq_or_ne m 0 with rfl | hm
  · exact Subsingleton.elim μ₁ μ₂
  · have hparts := congrArg Nat.Partition.parts h
    rw [prependFirstRow_parts, prependFirstRow_parts] at hparts
    simp only [hm, ↓reduceIte] at hparts
    have he := congrArg (fun s : Multiset ℕ ↦ s.erase m) hparts
    simp only [Multiset.erase_cons_head] at he
    exact Nat.Partition.ext he

/-- Row `0` of `(m, μ)` has length `m`. -/
theorem rowLen_ofPartition_prependFirstRow_zero (m : ℕ) (μ : m.Partition) :
    (YoungDiagram.ofPartition (prependFirstRow m μ)).rowLen 0 = m := by
  rw [← firstRowLen_def, firstRowLen_prependFirstRow]

/-- Row `i + 1` of `(m, μ)` equals row `i` of `μ`. -/
theorem rowLen_ofPartition_prependFirstRow_succ (m : ℕ) (μ : m.Partition) (i : ℕ) :
    (YoungDiagram.ofPartition (prependFirstRow m μ)).rowLen (i + 1) =
      (YoungDiagram.ofPartition μ).rowLen i := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hμ : μ = Nat.Partition.indiscrete 0 := Subsingleton.elim _ _
    rw [YoungDiagram.rowLen_ofPartition, prependFirstRow_parts, hμ]
    simp
  · rw [YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition,
      sort_parts_prependFirstRow (Nat.pos_of_ne_zero hm) μ]
    rfl

private def prependCellEquiv {m : ℕ} {μ : m.Partition}
    (T₁ : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    ↥(YoungDiagram.ofPartition (prependFirstRow m μ)).cells ≃
      ↥(YoungDiagram.ofPartition (twoRowEqual m)).cells where
  toFun c :=
    if h0 : c.1.1 = 0 then
      ⟨(0, c.1.2), by
        change (0, c.1.2) ∈ YoungDiagram.ofPartition (twoRowEqual m)
        rw [mem_ofPartition_twoRowEqual_iff]
        have hc := YoungDiagram.mem_iff_lt_rowLen.mp c.2
        rw [h0, rowLen_ofPartition_prependFirstRow_zero] at hc
        exact ⟨by decide, hc⟩⟩
    else
      let c' : ↥(YoungDiagram.ofPartition μ).cells :=
        ⟨(c.1.1 - 1, c.1.2), by
          change (c.1.1 - 1, c.1.2) ∈ YoungDiagram.ofPartition μ
          rw [YoungDiagram.mem_iff_lt_rowLen, ← rowLen_ofPartition_prependFirstRow_succ m μ,
            Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
          exact YoungDiagram.mem_iff_lt_rowLen.mp c.2⟩
      ⟨(1, (T₁ c').val), by
        change (1, (T₁ c').val) ∈ YoungDiagram.ofPartition (twoRowEqual m)
        rw [mem_ofPartition_twoRowEqual_iff]
        exact ⟨by decide, lt_of_lt_of_eq (T₁ c').isLt (YoungDiagram.card_ofPartition μ)⟩⟩
  invFun d :=
    if h0 : d.1.1 = 0 then
      ⟨(0, d.1.2), by
        change (0, d.1.2) ∈ YoungDiagram.ofPartition (prependFirstRow m μ)
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_ofPartition_prependFirstRow_zero]
        exact (mem_ofPartition_twoRowEqual_iff.mp d.2).2⟩
    else
      let k : Fin (YoungDiagram.ofPartition μ).card := ⟨d.1.2,
        lt_of_lt_of_eq (mem_ofPartition_twoRowEqual_iff.mp d.2).2
          (YoungDiagram.card_ofPartition μ).symm⟩
      let c' : ↥(YoungDiagram.ofPartition μ).cells := T₁.toTableau.symm k
      ⟨(c'.1.1 + 1, c'.1.2), by
        change (c'.1.1 + 1, c'.1.2) ∈ YoungDiagram.ofPartition (prependFirstRow m μ)
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_ofPartition_prependFirstRow_succ]
        exact YoungDiagram.mem_iff_lt_rowLen.mp c'.2⟩
  left_inv c := by
    rcases c with ⟨⟨i, j⟩, hc⟩
    rcases i with _ | i
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
        Fin.eta]
      have hinv : T₁.toTableau.symm (T₁ ⟨(i, j), by
          change (i, j) ∈ YoungDiagram.ofPartition μ
          rw [YoungDiagram.mem_iff_lt_rowLen, ← rowLen_ofPartition_prependFirstRow_succ m μ]
          exact YoungDiagram.mem_iff_lt_rowLen.mp hc⟩) = ⟨(i, j), by
          change (i, j) ∈ YoungDiagram.ofPartition μ
          rw [YoungDiagram.mem_iff_lt_rowLen, ← rowLen_ofPartition_prependFirstRow_succ m μ]
          exact YoungDiagram.mem_iff_lt_rowLen.mp hc⟩ := by
        rw [← StandardYoungTableau.toTableau_apply]
        exact T₁.toTableau.symm_apply_apply _
      simp only [hinv]
  right_inv d := by
    rcases d with ⟨⟨i, j⟩, hd⟩
    have hi2 := (mem_ofPartition_twoRowEqual_iff.mp hd).1
    rcases i with _ | _ | i
    · simp
    · dsimp only
      have h0 : ¬ ((T₁.toTableau.symm ⟨j, lt_of_lt_of_eq
          (mem_ofPartition_twoRowEqual_iff.mp hd).2 (YoungDiagram.card_ofPartition μ).symm⟩ :
          ↥(YoungDiagram.ofPartition μ).cells).1.1 + 1 = 0) := Nat.succ_ne_zero _
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, h0,
        Nat.add_sub_cancel]
      have happ := T₁.toTableau.apply_symm_apply ⟨j, lt_of_lt_of_eq
        (mem_ofPartition_twoRowEqual_iff.mp hd).2 (YoungDiagram.card_ofPartition μ).symm⟩
      exact Subtype.ext (Prod.ext rfl (congrArg Fin.val happ))
    · omega

private lemma row_zero_le_entry_val {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {j : ℕ} (hj : (0, j) ∈ μ) : j ≤ (T ⟨(0, j), hj⟩).val := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hj' : (0, j) ∈ μ := μ.up_left_mem le_rfl (Nat.le_succ j) hj
    have hlt : (T ⟨(0, j), hj'⟩).val < (T ⟨(0, j + 1), hj⟩).val :=
      Fin.lt_def.mp (T.row_strict (Nat.lt_succ_self j) hj)
    have hprev := ih hj'
    omega

private lemma col_le_entry_val {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {i j : ℕ} (hij : (i, j) ∈ μ) : j ≤ (T ⟨(i, j), hij⟩).val := by
  have hle := row_zero_le_entry_val T (μ.up_left_mem (Nat.zero_le i) le_rfl hij)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact hle
  · have hlt := Fin.lt_def.mp (T.col_strict hi hij)
    omega

private def combinedTableau {m : ℕ} {μ : m.Partition}
    (T₀ : StandardYoungTableau (YoungDiagram.ofPartition (twoRowEqual m)))
    (T₁ : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    StandardYoungTableau (YoungDiagram.ofPartition (prependFirstRow m μ)) where
  toTableau :=
    (prependCellEquiv T₁).trans
      (T₀.toTableau.trans
        (finCongr (by rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition])))
  row_strict' := by
    intro i j₁ j₂ hij hcell
    change T₀ (prependCellEquiv T₁ ⟨(i, j₁), _⟩) < T₀ (prependCellEquiv T₁ ⟨(i, j₂), hcell⟩)
    rcases i with _ | i
    · simp only [prependCellEquiv, ↓reduceDIte, Equiv.coe_fn_mk]
      exact T₀.row_strict hij (mem_ofPartition_twoRowEqual_iff.mpr
        ⟨by decide, (YoungDiagram.mem_iff_lt_rowLen.mp hcell).trans_eq
          (rowLen_ofPartition_prependFirstRow_zero m μ)⟩)
    · have hne : i + 1 ≠ 0 := Nat.succ_ne_zero i
      simp only [prependCellEquiv, hne, ↓reduceDIte, Equiv.coe_fn_mk, Nat.add_sub_cancel]
      have hcell1 : (i, j₁) ∈ YoungDiagram.ofPartition μ := by
        rw [YoungDiagram.mem_iff_lt_rowLen, ← rowLen_ofPartition_prependFirstRow_succ m μ]
        exact YoungDiagram.mem_iff_lt_rowLen.mp
          ((YoungDiagram.ofPartition (prependFirstRow m μ)).up_left_mem le_rfl hij.le hcell)
      have hcell2 : (i, j₂) ∈ YoungDiagram.ofPartition μ := by
        rw [YoungDiagram.mem_iff_lt_rowLen, ← rowLen_ofPartition_prependFirstRow_succ m μ]
        exact YoungDiagram.mem_iff_lt_rowLen.mp hcell
      have hk := Fin.lt_def.mp (T₁.row_strict hij hcell2)
      have hk2 := lt_of_lt_of_eq (T₁ ⟨(i, j₂), hcell2⟩).isLt (YoungDiagram.card_ofPartition μ)
      exact T₀.row_strict hk (mem_ofPartition_twoRowEqual_iff.mpr ⟨by decide, hk2⟩)
  col_strict' := by
    intro i₁ i₂ j hij hcell
    change T₀ (prependCellEquiv T₁ ⟨(i₁, j), _⟩) < T₀ (prependCellEquiv T₁ ⟨(i₂, j), hcell⟩)
    rcases i₂ with _ | i₂
    · omega
    · have hne2 : i₂ + 1 ≠ 0 := Nat.succ_ne_zero i₂
      have hcell2 : (i₂, j) ∈ YoungDiagram.ofPartition μ := by
        rw [YoungDiagram.mem_iff_lt_rowLen, ← rowLen_ofPartition_prependFirstRow_succ m μ]
        exact YoungDiagram.mem_iff_lt_rowLen.mp hcell
      have hk2 := lt_of_lt_of_eq (T₁ ⟨(i₂, j), hcell2⟩).isLt (YoungDiagram.card_ofPartition μ)
      rcases i₁ with _ | i₁
      · simp only [prependCellEquiv, ↓reduceDIte, hne2, Equiv.coe_fn_mk, Nat.add_sub_cancel]
        have hjle : j ≤ (T₁ ⟨(i₂, j), hcell2⟩).val := col_le_entry_val T₁ hcell2
        have hcol := T₀.col_strict (by decide : 0 < 1)
          (mem_ofPartition_twoRowEqual_iff.mpr ⟨by decide, hjle.trans_lt hk2⟩)
        rcases eq_or_lt_of_le hjle with hjeq | hjlt
        · have hc : (⟨(1, j), mem_ofPartition_twoRowEqual_iff.mpr
              ⟨by decide, hjle.trans_lt hk2⟩⟩ :
              ↥(YoungDiagram.ofPartition (twoRowEqual m)).cells) =
              ⟨(1, (T₁ ⟨(i₂, j), hcell2⟩).val),
                mem_ofPartition_twoRowEqual_iff.mpr ⟨by decide, hk2⟩⟩ :=
            Subtype.ext (Prod.ext rfl hjeq)
          rwa [← hc]
        · exact hcol.trans (T₀.row_strict hjlt
            (mem_ofPartition_twoRowEqual_iff.mpr ⟨by decide, hk2⟩))
      · have hne1 : i₁ + 1 ≠ 0 := Nat.succ_ne_zero i₁
        simp only [prependCellEquiv, hne1, hne2, ↓reduceDIte, Equiv.coe_fn_mk, Nat.add_sub_cancel]
        have hcell1 : (i₁, j) ∈ YoungDiagram.ofPartition μ := by
          rw [YoungDiagram.mem_iff_lt_rowLen, ← rowLen_ofPartition_prependFirstRow_succ m μ]
          exact YoungDiagram.mem_iff_lt_rowLen.mp
            ((YoungDiagram.ofPartition (prependFirstRow m μ)).up_left_mem hij.le le_rfl hcell)
        have hklt := Fin.lt_def.mp (T₁.col_strict (Nat.lt_of_succ_lt_succ hij) hcell2)
        exact T₀.row_strict hklt (mem_ofPartition_twoRowEqual_iff.mpr ⟨by decide, hk2⟩)

private lemma combinedTableau_injective (m : ℕ) (μ : m.Partition) :
    Function.Injective
      (fun p : StandardYoungTableau (YoungDiagram.ofPartition (twoRowEqual m)) ×
          StandardYoungTableau (YoungDiagram.ofPartition μ) ↦
        combinedTableau p.1 p.2) := by
  classical
  let D₀ := YoungDiagram.ofPartition (twoRowEqual m)
  let D := YoungDiagram.ofPartition (prependFirstRow m μ)
  rintro ⟨T₀, T₁⟩ ⟨T₀', T₁'⟩ h
  have hcast : ∀ c : ↥D.cells,
      T₀ (prependCellEquiv T₁ c) = T₀' (prependCellEquiv T₁' c) := by
    intro c
    have hc := congrArg (fun U : StandardYoungTableau D ↦ (U c).val) h
    change (T₀ (prependCellEquiv T₁ c)).val = (T₀' (prependCellEquiv T₁' c)).val at hc
    exact Fin.ext hc
  have hrow0 : ∀ j : Fin m,
      T₀ ⟨(0, j.1), mem_ofPartition_twoRowEqual_iff.mpr ⟨by decide, j.2⟩⟩ =
        T₀' ⟨(0, j.1), mem_ofPartition_twoRowEqual_iff.mpr ⟨by decide, j.2⟩⟩ := by
    intro j
    have hc := hcast ⟨(0, j.1), by
      change (0, j.1) ∈ D
      rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_ofPartition_prependFirstRow_zero]
      exact j.2⟩
    simpa [prependCellEquiv] using hc
  let r0 : StandardYoungTableau D₀ → Fin m → Fin D₀.card := fun T j ↦
    T ⟨(0, j.1), mem_ofPartition_twoRowEqual_iff.mpr ⟨by decide, j.2⟩⟩
  let r1 : StandardYoungTableau D₀ → Fin m → Fin D₀.card := fun T j ↦
    T ⟨(1, j.1), mem_ofPartition_twoRowEqual_iff.mpr ⟨by decide, j.2⟩⟩
  have hr1_mono : ∀ T, StrictMono (r1 T) := fun T j₁ j₂ hj ↦
    T.row_strict hj (mem_ofPartition_twoRowEqual_iff.mpr ⟨by decide, j₂.2⟩)
  have him_eq : ∀ T : StandardYoungTableau D₀,
      Finset.univ.image (r1 T) = Finset.univ \ Finset.univ.image (r0 T) := by
    intro T
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨j, hj⟩ ⟨k, hk⟩
      have hfst := congrArg (fun x : ↥D₀.cells ↦ (x : ℕ × ℕ).1) (T.injective (hk.trans hj.symm))
      change (0 : ℕ) = 1 at hfst
      omega
    · intro hy
      let c := T.toTableau.symm y
      have hlt := (mem_ofPartition_twoRowEqual_iff.mp c.2).1
      have hjm := (mem_ofPartition_twoRowEqual_iff.mp c.2).2
      have hne0 : (c : ℕ × ℕ).1 ≠ 0 := by
        intro hc0
        apply hy
        refine ⟨⟨(c : ℕ × ℕ).2, hjm⟩, ?_⟩
        have hcell : (⟨(0, (c : ℕ × ℕ).2),
            mem_ofPartition_twoRowEqual_iff.mpr ⟨by decide, hjm⟩⟩ : ↥D₀.cells) = c :=
          Subtype.ext (Prod.ext hc0.symm rfl)
        change T ⟨(0, (c : ℕ × ℕ).2), _⟩ = y
        rw [hcell]
        exact T.toTableau.apply_symm_apply y
      have hc1 : (c : ℕ × ℕ).1 = 1 :=
        Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.pos_of_ne_zero hne0)
      refine ⟨⟨(c : ℕ × ℕ).2, hjm⟩, ?_⟩
      have hcell : (⟨(1, (c : ℕ × ℕ).2),
          mem_ofPartition_twoRowEqual_iff.mpr ⟨by decide, hjm⟩⟩ : ↥D₀.cells) = c :=
        Subtype.ext (Prod.ext hc1.symm rfl)
      change T ⟨(1, (c : ℕ × ℕ).2), _⟩ = y
      rw [hcell]
      exact T.toTableau.apply_symm_apply y
  have hr0_im : Finset.univ.image (r0 T₀) = Finset.univ.image (r0 T₀') := by
    have hfun : r0 T₀ = r0 T₀' := funext hrow0
    rw [hfun]
  have hS1 : Finset.univ.image (r1 T₀) = Finset.univ.image (r1 T₀') := by
    rw [him_eq T₀, him_eq T₀', hr0_im]
  have hcard1 : #(Finset.univ.image (r1 T₀)) = m := by
    rw [Finset.card_image_of_injective _ (hr1_mono T₀).injective, Finset.card_fin]
  have hr1_eq : r1 T₀ = r1 T₀' := by
    have he1 := Finset.orderEmbOfFin_unique hcard1
      (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)) (hr1_mono T₀)
    have he2 := Finset.orderEmbOfFin_unique hcard1
      (fun j ↦ hS1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)) (hr1_mono T₀')
    exact he1.trans he2.symm
  have hT₀ : T₀ = T₀' := by
    apply StandardYoungTableau.ext
    rintro ⟨⟨i, j⟩, hc⟩
    have hij := mem_ofPartition_twoRowEqual_iff.mp hc
    rcases i with _ | _ | i
    · exact hrow0 ⟨j, hij.2⟩
    · exact congrArg (fun g : Fin m → Fin D₀.card ↦ g ⟨j, hij.2⟩) hr1_eq
    · omega
  subst hT₀
  have hT₁ : T₁ = T₁' := by
    apply StandardYoungTableau.ext
    rintro ⟨⟨i, j⟩, hc⟩
    have hc' : (i + 1, j) ∈ D := by
      rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_ofPartition_prependFirstRow_succ]
      exact YoungDiagram.mem_iff_lt_rowLen.mp hc
    have heq := hcast ⟨(i + 1, j), hc'⟩
    change T₀ ⟨(1, (T₁ ⟨(i, j), _⟩).val), _⟩ = T₀ ⟨(1, (T₁' ⟨(i, j), _⟩).val), _⟩ at heq
    have hsnd := congrArg (fun x : ↥D₀.cells ↦ (x : ℕ × ℕ).2) (T₀.injective heq)
    exact Fin.ext hsnd
  exact Prod.ext rfl hT₁

/-- For every `μ ⊢ m`, `f^{(m,m)} * f^μ ≤ f^{(m,μ)}`. -/
theorem standardCount_twoRowEqual_mul_le (m : ℕ) (μ : m.Partition) :
    standardCount (YoungDiagram.ofPartition (twoRowEqual m)) *
      standardCount (YoungDiagram.ofPartition μ) ≤
        standardCount (YoungDiagram.ofPartition (prependFirstRow m μ)) := by
  rw [standardCount_def, standardCount_def, standardCount_def, ← Fintype.card_prod]
  exact Fintype.card_le_of_injective _ (combinedTableau_injective m μ)

/-- Integer lower bound `binom(2m, m)^2 * m! ≤ (m + 1)^2 * S(2m)` for all `m`. -/
theorem choose_sq_mul_factorial_le_cdfCharSum_nat (m : ℕ) :
    ((2 * m).choose m) ^ 2 * m ! ≤ (m + 1) ^ 2 * cdfCharSum (2 * m) := by
  classical
  let P : Finset (2 * m).Partition :=
    Finset.univ.filter fun lam : (2 * m).Partition ↦ (2 * m) / 2 ≤ firstRowLen lam
  have hmem : ∀ μ : m.Partition, prependFirstRow m μ ∈ P := fun μ ↦ by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [firstRowLen_prependFirstRow]; omega⟩
  have hsum_le : ∑ μ : m.Partition,
      standardCount (YoungDiagram.ofPartition (prependFirstRow m μ)) ^ 2 ≤ cdfCharSum (2 * m) := by
    rw [cdfCharSum_def]
    calc
      ∑ μ : m.Partition, standardCount (YoungDiagram.ofPartition (prependFirstRow m μ)) ^ 2
          = ∑ lam ∈ Finset.univ.image (prependFirstRow m),
              standardCount (YoungDiagram.ofPartition lam) ^ 2 := by
            rw [Finset.sum_image]
            intro x _ y _ hxy
            exact prependFirstRow_injective m hxy
      _ ≤ ∑ lam ∈ P, standardCount (YoungDiagram.ofPartition lam) ^ 2 :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun μ _ ↦ hmem μ)
  have hprod_le : standardCount (YoungDiagram.ofPartition (twoRowEqual m)) ^ 2 * m ! ≤
      cdfCharSum (2 * m) := by
    calc
      standardCount (YoungDiagram.ofPartition (twoRowEqual m)) ^ 2 * m !
          = standardCount (YoungDiagram.ofPartition (twoRowEqual m)) ^ 2 *
              ∑ μ : m.Partition, standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
            rw [sum_sq_standardCount m]
      _ = ∑ μ : m.Partition,
            (standardCount (YoungDiagram.ofPartition (twoRowEqual m)) *
              standardCount (YoungDiagram.ofPartition μ)) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun μ _ ↦ by ring
      _ ≤ ∑ μ : m.Partition,
            standardCount (YoungDiagram.ofPartition (prependFirstRow m μ)) ^ 2 :=
            Finset.sum_le_sum fun μ _ ↦
              Nat.pow_le_pow_left (standardCount_twoRowEqual_mul_le m μ) 2
      _ ≤ cdfCharSum (2 * m) := hsum_le
  have hmul := Nat.mul_le_mul_left ((m + 1) ^ 2) hprod_le
  calc
    ((2 * m).choose m) ^ 2 * m !
        = (standardCount (YoungDiagram.ofPartition (twoRowEqual m)) * (m + 1)) ^ 2 * m ! := by
          rw [standardCount_twoRowEqual]
    _ = (m + 1) ^ 2 * (standardCount (YoungDiagram.ofPartition (twoRowEqual m)) ^ 2 * m !) := by
          ring
    _ ≤ (m + 1) ^ 2 * cdfCharSum (2 * m) := hmul

/-- Lower bound `binom(2m, m)^2 * m! / (m + 1)^2 ≤ S(2m)` in `ℝ`. -/
theorem cdfCharSum_two_mul_ge (m : ℕ) :
    ((2 * m).choose m : ℝ) ^ 2 * (Nat.factorial m : ℝ) / ((m : ℝ) + 1) ^ 2 ≤
      (cdfCharSum (2 * m) : ℝ) := by
  have hreal : ((2 * m).choose m : ℝ) ^ 2 * (Nat.factorial m : ℝ) ≤
      ((m : ℝ) + 1) ^ 2 * (cdfCharSum (2 * m) : ℝ) := by
    exact_mod_cast choose_sq_mul_factorial_le_cdfCharSum_nat m
  exact (div_le_iff₀' (by positivity : (0 : ℝ) < ((m : ℝ) + 1) ^ 2)).mpr hreal

/-- Two-sided bound for `S(2m)` (`lem:CDF-sum-asymptotic`) when `m ≥ 1`. -/
theorem cdfCharSum_two_mul_bounds {m : ℕ} (hm : 1 ≤ m) :
    ((2 * m).choose m : ℝ) ^ 2 * (Nat.factorial m : ℝ) / ((m : ℝ) + 1) ^ 2 ≤
        (cdfCharSum (2 * m) : ℝ) ∧
      (cdfCharSum (2 * m) : ℝ) ≤
        (1 / 2 : ℝ) * (((2 * m).choose m : ℝ) ^ 2) * (Nat.factorial m : ℝ) :=
  ⟨cdfCharSum_two_mul_ge m, cdfCharSum_two_mul_le hm⟩

end LowerBound

/-! ### Part 3: Asymptotic Conclusion -/

section Asymptotic

/-- Central binomial bounds `4^m / (2m + 1) ≤ binom(2m, m) ≤ 4^m` in `ℝ`. -/
theorem four_pow_div_le_two_mul_choose (m : ℕ) :
    (4 : ℝ) ^ m / (2 * (m : ℝ) + 1) ≤ ((2 * m).choose m : ℝ) ∧
      ((2 * m).choose m : ℝ) ≤ (4 : ℝ) ^ m := by
  refine ⟨?_, ?_⟩
  · have hnat : 4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
      simpa [Nat.centralBinom_eq_two_mul_choose] using
        Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
    have hreal : (4 : ℝ) ^ m ≤ (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
      exact_mod_cast hnat
    exact (div_le_iff₀' (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1)).mpr hreal
  · have hnat : (2 * m).choose m ≤ 4 ^ m := by
      simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.centralBinom_le_four_pow m
    exact_mod_cast hnat

/-- Double-factorial two-sided bound on `S(2m)` for `m ≥ 1`. -/
theorem cdfCharSum_two_mul_doubleFactorial_bounds {m : ℕ} (hm : 1 ≤ m) :
    (8 : ℝ) ^ m * (Nat.doubleFactorial (2 * m) : ℝ) /
          (((m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) + 1) ^ 2) ≤
        (cdfCharSum (2 * m) : ℝ) ∧
      (cdfCharSum (2 * m) : ℝ) ≤
        (1 / 2 : ℝ) * (8 : ℝ) ^ m * (Nat.doubleFactorial (2 * m) : ℝ) := by
  have hbounds := cdfCharSum_two_mul_bounds hm
  have hcb := four_pow_div_le_two_mul_choose m
  have hpow : ((4 : ℝ) ^ m) ^ 2 * (Nat.factorial m : ℝ) =
      (8 : ℝ) ^ m * (Nat.doubleFactorial (2 * m) : ℝ) := by
    have hdf : (Nat.doubleFactorial (2 * m) : ℝ) = (2 : ℝ) ^ m * (Nat.factorial m : ℝ) := by
      have hdf_nat : (2 * m)‼ = 2 ^ m * m ! := by
        simpa using Nat.doubleFactorial_of_even (even_two_mul m)
      exact_mod_cast hdf_nat
    rw [hdf]
    calc
      ((4 : ℝ) ^ m) ^ 2 * (Nat.factorial m : ℝ)
          = ((4 : ℝ) ^ 2) ^ m * (Nat.factorial m : ℝ) := by rw [← pow_mul, mul_comm m 2, pow_mul]
      _ = ((8 : ℝ) * 2) ^ m * (Nat.factorial m : ℝ) := by norm_num
      _ = (8 : ℝ) ^ m * ((2 : ℝ) ^ m * (Nat.factorial m : ℝ)) := by rw [mul_pow, mul_assoc]
  refine ⟨?_, ?_⟩
  · have hsq : ((4 : ℝ) ^ m / (2 * (m : ℝ) + 1)) ^ 2 ≤ ((2 * m).choose m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcb.1 2
    have hmul : ((4 : ℝ) ^ m / (2 * (m : ℝ) + 1)) ^ 2 * (Nat.factorial m : ℝ) / ((m : ℝ) + 1) ^ 2 ≤
        ((2 * m).choose m : ℝ) ^ 2 * (Nat.factorial m : ℝ) / ((m : ℝ) + 1) ^ 2 := by
      gcongr
    have heq : (8 : ℝ) ^ m * (Nat.doubleFactorial (2 * m) : ℝ) /
          (((m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) + 1) ^ 2) =
        ((4 : ℝ) ^ m / (2 * (m : ℝ) + 1)) ^ 2 * (Nat.factorial m : ℝ) / ((m : ℝ) + 1) ^ 2 := by
      rw [← hpow]
      field_simp
    exact heq.symm ▸ hmul.trans hbounds.1
  · have hsq : ((2 * m).choose m : ℝ) ^ 2 ≤ ((4 : ℝ) ^ m) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hcb.2 2
    calc
      (cdfCharSum (2 * m) : ℝ)
          ≤ (1 / 2 : ℝ) * (((2 * m).choose m : ℝ) ^ 2) * (Nat.factorial m : ℝ) := hbounds.2
      _ ≤ (1 / 2 : ℝ) * (((4 : ℝ) ^ m) ^ 2) * (Nat.factorial m : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) * ((8 : ℝ) ^ m * (Nat.doubleFactorial (2 * m) : ℝ)) := by
          rw [mul_assoc, hpow]
      _ = (1 / 2 : ℝ) * (8 : ℝ) ^ m * (Nat.doubleFactorial (2 * m) : ℝ) := by ring

/-- Logarithmic bound `|log (S(2m) / (8^m (2m)!!))| ≤ C * log m` for `m ≥ 2`. -/
theorem cdfCharSum_log_ratio_bound :
    ∃ C > 0, ∀ m : ℕ, 2 ≤ m →
      |Real.log ((cdfCharSum (2 * m) : ℝ) /
          ((8 : ℝ) ^ m * (Nat.doubleFactorial (2 * m) : ℝ)))| ≤ C * Real.log m := by
  refine ⟨8, by norm_num, fun m hm ↦ ?_⟩
  have h2m := cdfCharSum_two_mul_doubleFactorial_bounds (by omega : 1 ≤ m)
  let D : ℝ := (8 : ℝ) ^ m * (Nat.doubleFactorial (2 * m) : ℝ)
  have hDpos : 0 < D := by
    have hdf : 0 < Nat.doubleFactorial (2 * m) := Nat.doubleFactorial_pos (2 * m)
    positivity
  let P : ℝ := ((m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) + 1) ^ 2
  have hPpos : 0 < P := by positivity
  have hratio_ge : P⁻¹ ≤ (cdfCharSum (2 * m) : ℝ) / D := by
    rw [inv_eq_one_div, div_le_div_iff₀ hPpos hDpos, one_mul]
    linarith [(div_le_iff₀ hPpos).mp h2m.1]
  have hratio_le : (cdfCharSum (2 * m) : ℝ) / D ≤ 1 / 2 := by
    rw [div_le_iff₀ hDpos]
    linarith [h2m.2]
  have hratio_pos : 0 < (cdfCharSum (2 * m) : ℝ) / D :=
    lt_of_lt_of_le (inv_pos.mpr hPpos) hratio_ge
  have hlog_neg : Real.log ((cdfCharSum (2 * m) : ℝ) / D) ≤ 0 :=
    Real.log_nonpos hratio_pos.le (by linarith)
  rw [abs_of_nonpos hlog_neg, ← Real.log_inv]
  have hinv_le : ((cdfCharSum (2 * m) : ℝ) / D)⁻¹ ≤ P := by
    simpa using (inv_anti₀ (inv_pos.mpr hPpos) hratio_ge)
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpoly : P ≤ (m : ℝ) ^ 8 := by
    have h1 : ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) ≤ (m : ℝ) ^ 4 := by
      have hsq : 4 ≤ (m : ℝ) ^ 2 := by nlinarith
      have hlin : 3 * (m : ℝ) + 1 ≤ 2 * (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc
      P = (((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) ^ 2 := by dsimp [P]; ring
      _ ≤ ((m : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = (m : ℝ) ^ 8 := by ring
  have hlog_le : Real.log (((cdfCharSum (2 * m) : ℝ) / D)⁻¹) ≤ Real.log ((m : ℝ) ^ 8) :=
    Real.log_le_log (inv_pos.mpr hratio_pos) (hinv_le.trans hpoly)
  rw [Real.log_pow] at hlog_le
  simpa using hlog_le

/-- Logarithmic bound `|log (S(n) / (8^{n/2} n!!))| ≤ C * log n` for even `n ≥ 4`. -/
theorem cdfCharSum_log_ratio_bound_even :
    ∃ C > 0, ∀ n : ℕ, Even n → 4 ≤ n →
      |Real.log ((cdfCharSum n : ℝ) /
          ((8 : ℝ) ^ (n / 2) * (Nat.doubleFactorial n : ℝ)))| ≤ C * Real.log n := by
  obtain ⟨C, hCpos, hC⟩ := cdfCharSum_log_ratio_bound
  refine ⟨C, hCpos, fun n hn h4 ↦ ?_⟩
  obtain ⟨m, rfl⟩ := hn.exists_two_nsmul n
  simp only [smul_eq_mul] at h4 ⊢
  have hm : 2 ≤ m := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  rw [hdiv]
  have hbound := hC m hm
  have hlogm : Real.log (m : ℝ) ≤ Real.log ((2 * m : ℕ) : ℝ) := by
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast (by omega : m ≤ 2 * m)
  exact hbound.trans (mul_le_mul_of_nonneg_left hlogm hCpos.le)

/-- Asymptotic growth `S(n) = 8^{n/2 + O(log n)} n!!` through even integers `n ≥ 4`. -/
theorem cdfCharSum_asymptotic :
    ∃ C > 0, ∀ n : ℕ, Even n → 4 ≤ n →
      (8 : ℝ) ^ ((n : ℝ) / 2 - C * Real.log n) * (Nat.doubleFactorial n : ℝ) ≤
          (cdfCharSum n : ℝ) ∧
        (cdfCharSum n : ℝ) ≤
          (8 : ℝ) ^ ((n : ℝ) / 2 + C * Real.log n) * (Nat.doubleFactorial n : ℝ) := by
  obtain ⟨C₀, hC₀, hlog⟩ := cdfCharSum_log_ratio_bound_even
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  refine ⟨C₀ / Real.log 8, div_pos hC₀ hlog8, fun n hn h4 ↦ ?_⟩
  let D : ℝ := (8 : ℝ) ^ (n / 2) * (Nat.doubleFactorial n : ℝ)
  have hDpos : 0 < D := by
    have hdf : 0 < Nat.doubleFactorial n := Nat.doubleFactorial_pos n
    positivity
  have habs := abs_le.mp (hlog n hn h4)
  have hn_cast : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
    obtain ⟨m, rfl⟩ := hn.exists_two_nsmul n
    simp only [smul_eq_mul]
    push_cast
    have hdiv : (2 * m) / 2 = m := by omega
    rw [hdiv]
    ring
  have hSpos : 0 < (cdfCharSum n : ℝ) := by
    obtain ⟨m, rfl⟩ := hn.exists_two_nsmul n
    simp only [smul_eq_mul] at h4 ⊢
    have hlow := (cdfCharSum_two_mul_doubleFactorial_bounds (by omega : 1 ≤ m)).1
    have hdf : 0 < Nat.doubleFactorial (2 * m) := Nat.doubleFactorial_pos (2 * m)
    exact lt_of_lt_of_le (by positivity) hlow
  have hratio_pos : 0 < (cdfCharSum n : ℝ) / D := div_pos hSpos hDpos
  have hexp_mul : ∀ x : ℝ, Real.exp (x * Real.log 8) = (8 : ℝ) ^ x := fun x ↦ by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 8), mul_comm]
  have hlow_exp : (8 : ℝ) ^ (-(C₀ / Real.log 8 * Real.log n)) ≤ (cdfCharSum n : ℝ) / D := by
    have hle : -(C₀ / Real.log 8 * Real.log n) * Real.log 8 ≤
        Real.log ((cdfCharSum n : ℝ) / D) := by
      have heq : -(C₀ / Real.log 8 * Real.log n) * Real.log 8 = -(C₀ * Real.log n) := by
        field_simp [hlog8.ne']
      rw [heq]
      exact habs.1
    rw [← hexp_mul, ← Real.exp_log hratio_pos]
    exact Real.exp_le_exp.mpr hle
  have hhigh_exp : (cdfCharSum n : ℝ) / D ≤ (8 : ℝ) ^ (C₀ / Real.log 8 * Real.log n) := by
    have hle : Real.log ((cdfCharSum n : ℝ) / D) ≤
        (C₀ / Real.log 8 * Real.log n) * Real.log 8 := by
      have heq : (C₀ / Real.log 8 * Real.log n) * Real.log 8 = C₀ * Real.log n := by
        field_simp [hlog8.ne']
      rw [heq]
      exact habs.2
    rw [← hexp_mul, ← Real.exp_log hratio_pos]
    exact Real.exp_le_exp.mpr hle
  have h8pow : (8 : ℝ) ^ (n / 2) = (8 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← hn_cast, Real.rpow_natCast]
  refine ⟨?_, ?_⟩
  · have hmul := (le_div_iff₀ hDpos).mp hlow_exp
    calc
      (8 : ℝ) ^ ((n : ℝ) / 2 - C₀ / Real.log 8 * Real.log n) * (Nat.doubleFactorial n : ℝ)
          = (8 : ℝ) ^ ((n : ℝ) / 2 + -(C₀ / Real.log 8 * Real.log n)) *
              (Nat.doubleFactorial n : ℝ) := by rw [sub_eq_add_neg]
      _ = ((8 : ℝ) ^ ((n : ℝ) / 2) * (8 : ℝ) ^ (-(C₀ / Real.log 8 * Real.log n))) *
            (Nat.doubleFactorial n : ℝ) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
      _ = (8 : ℝ) ^ (-(C₀ / Real.log 8 * Real.log n)) * D := by
            dsimp [D]
            rw [h8pow]
            ring
      _ ≤ (cdfCharSum n : ℝ) := hmul
  · have hmul := (div_le_iff₀ hDpos).mp hhigh_exp
    calc
      (cdfCharSum n : ℝ)
          ≤ (8 : ℝ) ^ (C₀ / Real.log 8 * Real.log n) * D := hmul
      _ = ((8 : ℝ) ^ ((n : ℝ) / 2) * (8 : ℝ) ^ (C₀ / Real.log 8 * Real.log n)) *
            (Nat.doubleFactorial n : ℝ) := by
            dsimp [D]
            rw [h8pow]
            ring
      _ = (8 : ℝ) ^ ((n : ℝ) / 2 + C₀ / Real.log 8 * Real.log n) *
            (Nat.doubleFactorial n : ℝ) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 8)]

end Asymptotic

end Papers.arxiv_2609_21645
