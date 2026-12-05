module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v1), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.End
public import Papers.arxiv_2601_12165.ManyBodyFock

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Cylinder Fock Creation/Annihilation Operators and Graded CCR/CAR

Formalization of partition insertion/erasure combinatorics, bounded sector creation/annihilation
operators, algebraic Fock core `CylFockCore`, full creation/annihilation operators `c_k^*`, `c_k`,
and graded canonical (anti)commutation relations from Sections 1.4 and 4.3 of Severin Schraven and
Simone Warzel, *"Fractional Quantum Hall States: Infinite Matrix Product Representation and its
Implications"* (`arXiv:2601.12165v1`).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open MeasureTheory Filter Set TopologicalSpace InnerProductSpace
open scoped Real ENNReal ComplexConjugate

/-! ### 1. Partition Insertion and Erasure Combinatorics -/

section PartitionInsertionErasure

/-- Number of entries in `lam : OrdPartition N` strictly less than `k`. -/
def ltCount (k : ℕ) {N : ℕ} (lam : OrdPartition N) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ lam i < k).card

theorem ltCount_def (k : ℕ) {N : ℕ} (lam : OrdPartition N) :
    ltCount k lam = (Finset.univ.filter fun i : Fin N ↦ lam i < k).card := by rfl

theorem ltCount_le (k : ℕ) {N : ℕ} (lam : OrdPartition N) : ltCount k lam ≤ N :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N)

theorem lt_of_lt_ltCount {k N : ℕ} {lam : OrdPartition N} {i : Fin N}
    (hi : i.1 < ltCount k lam) : lam i < k := by
  by_contra! hle
  have hsub : Finset.univ.filter (fun j : Fin N ↦ lam j < k) ⊆ Finset.Iio i := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hj ⊢
    by_contra! hij; have := lam.monotone hij; omega
  have hc := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i)
  rw [← ltCount_def] at hc; omega

theorem le_of_ltCount_le {k N : ℕ} {lam : OrdPartition N} {i : Fin N}
    (hi : ltCount k lam ≤ i.1) : k ≤ lam i := by
  by_contra! hlt
  have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j : Fin N ↦ lam j < k) := fun j hj ↦ by
    simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (lam.monotone hj).trans_lt hlt
  have hc := Finset.card_le_card hsub; simp only [Fin.card_Iic, ← ltCount_def] at hc; omega

theorem ltCount_lt_of_occ_pos (k : ℕ) {N : ℕ} {mu : OrdPartition (N + 1)}
    (hk : 0 < mu.occ k) : ltCount k mu < N + 1 := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  by_contra! hle; have := lt_of_lt_ltCount (i.isLt.trans_le hle); omega

theorem apply_ltCount_of_occ_pos (k : ℕ) {N : ℕ} {mu : OrdPartition (N + 1)}
    (hk : 0 < mu.occ k) : mu ⟨ltCount k mu, ltCount_lt_of_occ_pos k hk⟩ = k := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have h2 : ltCount k mu ≤ i.1 := by by_contra! hlt; have := lt_of_lt_ltCount hlt; omega
  exact le_antisymm ((mu.monotone (Fin.mk_le_mk.mpr h2)).trans_eq hi) (le_of_ltCount_le le_rfl)

private lemma ofFn_eq_univ_map {k : ℕ} (f : Fin k → ℕ) :
    (List.ofFn f : Multiset ℕ) = (Finset.univ : Finset (Fin k)).val.map f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, ← Multiset.cons_coe, ih]
    have hu : (Finset.univ : Finset (Fin (k + 1))) = insert 0 (Finset.univ.map (Fin.succEmb k)) :=
      Finset.ext (Fin.cases (by simp) fun _ ↦ by simp)
    rw [hu, Finset.insert_val_of_notMem (by simp), Multiset.map_cons, Finset.map_val,
      Multiset.map_map]; rfl

theorem ordPartition_eq_of_occMultiset_eq {N : ℕ} {mu lam : OrdPartition N}
    (h : mu.occMultiset = lam.occMultiset) : mu = lam := by
  have hp : (List.ofFn mu.toFun).Perm (List.ofFn lam.toFun) :=
    Multiset.coe_eq_coe.mp (by rw [ofFn_eq_univ_map, ofFn_eq_univ_map]; exact h)
  exact OrdPartition.ext <| List.ofFn_injective <| hp.eq_of_pairwise'
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ mu.monotone hij.le)
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ lam.monotone hij.le)

theorem ordPartition_eq_of_occ_eq {N : ℕ} {mu lam : OrdPartition N}
    (h : ∀ k : ℕ, mu.occ k = lam.occ k) : mu = lam :=
  ordPartition_eq_of_occMultiset_eq <| Multiset.ext.mpr fun k ↦ by
    rw [← mu.occ_eq_count_occMultiset, ← lam.occ_eq_count_occMultiset, h k]

/-- Insert `k` into `lam : OrdPartition N` at index `ltCount k lam`. -/
def ordPartInsert (k : ℕ) {N : ℕ} (lam : OrdPartition N) : OrdPartition (N + 1) where
  toFun j :=
    if h1 : j.1 < ltCount k lam then lam ⟨j.1, h1.trans_le (ltCount_le k lam)⟩
    else if h2 : j.1 = ltCount k lam then k else lam ⟨j.1 - 1, by have := j.isLt; omega⟩
  monotone' i j hij := by
    have hij' : i.1 ≤ j.1 := hij; dsimp only; split_ifs
    all_goals first
      | exact le_rfl | exact absurd hij' (by omega)
      | exact (lt_of_lt_ltCount (by assumption)).le | exact le_of_ltCount_le (by dsimp; omega)
      | exact lam.monotone (Fin.mk_le_mk.mpr (by omega))

theorem ordPartInsert_def (k : ℕ) {N : ℕ} (lam : OrdPartition N) (j : Fin (N + 1)) :
    ordPartInsert k lam j =
      if h1 : j.1 < ltCount k lam then lam ⟨j.1, h1.trans_le (ltCount_le k lam)⟩
      else if h2 : j.1 = ltCount k lam then k
      else lam ⟨j.1 - 1, by have := j.isLt; omega⟩ := by rfl

private lemma occMultiset_eq_map {N : ℕ} (lam : OrdPartition N) :
    lam.occMultiset = Finset.univ.val.map lam.toFun := rfl

private lemma univ_val_eq_cons_succAbove {N : ℕ} (p : Fin (N + 1)) :
    (Finset.univ : Finset (Fin (N + 1))).val =
      p ::ₘ (Finset.univ : Finset (Fin N)).val.map p.succAbove := by
  let emb : Fin N ↪ Fin (N + 1) := ⟨p.succAbove, Fin.succAbove_right_injective⟩
  have hmem : p ∉ Finset.univ.map emb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, emb]
    exact fun i ↦ p.succAbove_ne i
  have hfin : (Finset.univ : Finset (Fin (N + 1))) = insert p (Finset.univ.map emb) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff, emb]
    exact em (j = p) |>.imp_right Fin.exists_succAbove_eq
  rw [hfin, Finset.insert_val_of_notMem hmem, Finset.map_val]; rfl

theorem ordPartInsert_occMultiset (k : ℕ) {N : ℕ} (lam : OrdPartition N) :
    (ordPartInsert k lam).occMultiset = k ::ₘ lam.occMultiset := by
  let p : Fin (N + 1) := ⟨ltCount k lam, Nat.lt_succ_of_le (ltCount_le k lam)⟩
  have hp_val : ordPartInsert k lam p = k := by rw [ordPartInsert_def]; simp [p]
  have hsucc (i : Fin N) : ordPartInsert k lam (p.succAbove i) = lam i := by
    rw [ordPartInsert_def]
    by_cases hi : i.castSucc < p
    · have hv : (p.succAbove i).1 = i.1 := by rw [Fin.succAbove_of_castSucc_lt p i hi]; rfl
      have h1 : (p.succAbove i).1 < ltCount k lam := by change i.1 < ltCount k lam at hi; omega
      simp only [h1, ↓reduceDIte]; exact congrArg lam (Fin.ext hv)
    · have hi' : p ≤ i.castSucc := not_lt.mp hi
      have hle : ltCount k lam ≤ i.1 := hi'
      have hv : (p.succAbove i).1 = i.1 + 1 := by rw [Fin.succAbove_of_le_castSucc p i hi']; rfl
      have h1 : ¬ (p.succAbove i).1 < ltCount k lam := by omega
      have h2 : (p.succAbove i).1 ≠ ltCount k lam := by omega
      simp only [h1, h2, ↓reduceDIte]; exact congrArg lam (Fin.ext (by dsimp; omega))
  rw [occMultiset_eq_map, univ_val_eq_cons_succAbove p, Multiset.map_cons, hp_val,
    Multiset.map_map]
  exact congrArg (k ::ₘ ·) (congrArg (Multiset.map · Finset.univ.val) (funext hsucc))

@[simp] theorem ordPartInsert_occ_self (k : ℕ) {N : ℕ} (lam : OrdPartition N) :
    (ordPartInsert k lam).occ k = lam.occ k + 1 := by
  rw [OrdPartition.occ_eq_count_occMultiset, OrdPartition.occ_eq_count_occMultiset,
    ordPartInsert_occMultiset, Multiset.count_cons_self]

@[simp] theorem ordPartInsert_occ_ne {k r N : ℕ} (lam : OrdPartition N) (hr : r ≠ k) :
    (ordPartInsert k lam).occ r = lam.occ r := by
  rw [OrdPartition.occ_eq_count_occMultiset, OrdPartition.occ_eq_count_occMultiset,
    ordPartInsert_occMultiset, Multiset.count_cons_of_ne hr]

theorem strictMono_ordPartInsert (k : ℕ) {N : ℕ} {lam : OrdPartition N}
    (hstrict : StrictMono lam) (hzero : lam.occ k = 0) : StrictMono (ordPartInsert k lam) := by
  have hne : ∀ r : Fin N, lam r ≠ k := fun r hr ↦ by
    have hpos : 0 < lam.occ k := Finset.card_pos.mpr ⟨r, by simp [hr]⟩; omega
  intro i j hij; have hij' : i.1 < j.1 := hij; simp only [ordPartInsert_def]; split_ifs
  all_goals first
    | exact absurd hij' (by omega) | exact lt_of_lt_ltCount (by assumption)
    | exact lt_of_le_of_ne (le_of_ltCount_le (by dsimp; omega)) (hne _).symm
    | exact hstrict (Fin.mk_lt_mk.mpr (by omega))

private lemma ltCount_eq_filter_occMultiset (r : ℕ) {N : ℕ} (lam : OrdPartition N) :
    ltCount r lam = (lam.occMultiset.filter (· < r)).card := by
  rw [ltCount_def, occMultiset_eq_map, Multiset.filter_map, Multiset.card_map]; rfl

@[simp] theorem ltCount_ordPartInsert_self (k : ℕ) {N : ℕ} (lam : OrdPartition N) :
    ltCount k (ordPartInsert k lam) = ltCount k lam := by
  simp [ltCount_eq_filter_occMultiset, ordPartInsert_occMultiset]

theorem ltCount_ordPartInsert_of_lt {k l N : ℕ} (hkl : k < l) (lam : OrdPartition N) :
    ltCount k (ordPartInsert l lam) = ltCount k lam := by
  simp [ltCount_eq_filter_occMultiset, ordPartInsert_occMultiset, not_lt.mpr hkl.le]

theorem ltCount_ordPartInsert_of_gt {k l N : ℕ} (hlk : l < k) (lam : OrdPartition N) :
    ltCount k (ordPartInsert l lam) = ltCount k lam + 1 := by
  simp [ltCount_eq_filter_occMultiset, ordPartInsert_occMultiset, hlk]

theorem ordPartInsert_comm (k l : ℕ) {N : ℕ} (lam : OrdPartition N) :
    ordPartInsert k (ordPartInsert l lam) = ordPartInsert l (ordPartInsert k lam) :=
  ordPartition_eq_of_occMultiset_eq (by simp only [ordPartInsert_occMultiset, Multiset.cons_swap])

/-- Erase one copy of `k` from `mu : OrdPartition (N + 1)` at index `min (ltCount k mu) N`. -/
def ordPartErase (k : ℕ) {N : ℕ} (mu : OrdPartition (N + 1)) : OrdPartition N where
  toFun j :=
    if j.1 < ltCount k mu then mu ⟨j.1, j.isLt.trans (Nat.lt_succ_self N)⟩
    else mu ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩
  monotone' i j hij := by
    have hij' : i.1 ≤ j.1 := hij; dsimp only; split_ifs
    all_goals first | exact absurd hij' (by omega) | exact mu.monotone (Fin.mk_le_mk.mpr (by omega))

theorem ordPartErase_def (k : ℕ) {N : ℕ} (mu : OrdPartition (N + 1)) (j : Fin N) :
    ordPartErase k mu j =
      if j.1 < ltCount k mu then mu ⟨j.1, j.isLt.trans (Nat.lt_succ_self N)⟩
      else mu ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩ := by rfl

private lemma ordPartErase_occMultiset {k N : ℕ} {mu : OrdPartition (N + 1)}
    (hk : 0 < mu.occ k) : k ::ₘ (ordPartErase k mu).occMultiset = mu.occMultiset := by
  let p : Fin (N + 1) := ⟨ltCount k mu, ltCount_lt_of_occ_pos k hk⟩
  have hsucc (i : Fin N) : mu (p.succAbove i) = ordPartErase k mu i := by
    rw [ordPartErase_def]
    by_cases hi : i.castSucc < p
    · have hi1 : i.1 < ltCount k mu := hi
      rw [Fin.succAbove_of_castSucc_lt p i hi, ite_eq_left_iff.mpr fun h ↦ absurd hi1 h]; rfl
    · have hi' : p ≤ i.castSucc := not_lt.mp hi
      have h1 : ¬ i.1 < ltCount k mu := not_lt.mpr hi'
      rw [Fin.succAbove_of_le_castSucc p i hi', ite_eq_right_iff.mpr fun h ↦ absurd h h1]; rfl
  rw [occMultiset_eq_map, occMultiset_eq_map, univ_val_eq_cons_succAbove p, Multiset.map_cons,
    apply_ltCount_of_occ_pos k hk, Multiset.map_map]
  exact congrArg (k ::ₘ ·) (congrArg (Multiset.map · Finset.univ.val) (funext hsucc)).symm

@[simp] theorem ordPartErase_ordPartInsert (k : ℕ) {N : ℕ} (lam : OrdPartition N) :
    ordPartErase k (ordPartInsert k lam) = lam := by
  ext j; rw [ordPartErase_def, ltCount_ordPartInsert_self]; simp_rw [ordPartInsert_def]
  split_ifs <;> first | rfl | omega

theorem ordPartInsert_ordPartErase {k N : ℕ} {mu : OrdPartition (N + 1)}
    (hk : 0 < mu.occ k) : ordPartInsert k (ordPartErase k mu) = mu :=
  ordPartition_eq_of_occMultiset_eq (by rw [ordPartInsert_occMultiset, ordPartErase_occMultiset hk])

private lemma ordPartInsert_eq_iff {k N : ℕ} {lam : OrdPartition N} {mu : OrdPartition (N + 1)} :
    ordPartInsert k lam = mu ↔ 0 < mu.occ k ∧ lam = ordPartErase k mu :=
  ⟨fun h ↦ ⟨by rw [← h]; simp, by rw [← h, ordPartErase_ordPartInsert]⟩,
    fun ⟨hk, h⟩ ↦ by rw [h, ordPartInsert_ordPartErase hk]⟩

@[simp] theorem ordPartErase_occ_self {k N : ℕ} {mu : OrdPartition (N + 1)}
    (hk : 0 < mu.occ k) : (ordPartErase k mu).occ k = mu.occ k - 1 := by
  have hm := congrArg (Multiset.count k) (ordPartErase_occMultiset hk)
  rw [Multiset.count_cons_self, ← OrdPartition.occ_eq_count_occMultiset,
    ← OrdPartition.occ_eq_count_occMultiset] at hm; omega

@[simp] theorem ordPartErase_occ_ne {k r N : ℕ} {mu : OrdPartition (N + 1)}
    (hk : 0 < mu.occ k) (hr : r ≠ k) : (ordPartErase k mu).occ r = mu.occ r := by
  have hm := congrArg (Multiset.count r) (ordPartErase_occMultiset hk)
  rw [Multiset.count_cons_of_ne hr, ← OrdPartition.occ_eq_count_occMultiset,
    ← OrdPartition.occ_eq_count_occMultiset] at hm; exact hm

theorem strictMono_ordPartErase (k : ℕ) {N : ℕ} {mu : OrdPartition (N + 1)}
    (hstrict : StrictMono mu) : StrictMono (ordPartErase k mu) := fun i j hij ↦ by
  have hij' : i.1 < j.1 := hij; simp only [ordPartErase_def]; split_ifs
  all_goals first | exact absurd hij' (by omega) | exact hstrict (Fin.mk_lt_mk.mpr (by omega))

@[simp] theorem ltCount_ordPartErase_self {k N : ℕ} {mu : OrdPartition (N + 1)}
    (hk : 0 < mu.occ k) : ltCount k (ordPartErase k mu) = ltCount k mu := by
  have h := congrArg (fun m : Multiset ℕ ↦ (m.filter (· < k)).card) (ordPartErase_occMultiset hk)
  simp only [Multiset.filter_cons, lt_irrefl, ↓reduceIte, zero_add] at h
  simpa only [ltCount_eq_filter_occMultiset] using h

theorem ordPartition_occ_le {N : ℕ} (lam : OrdPartition N) (k : ℕ) : lam.occ k ≤ N :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N)

theorem occ_le_one_of_strictMono {N : ℕ} {lam : OrdPartition N} (hstrict : StrictMono lam)
    (k : ℕ) : lam.occ k ≤ 1 := Finset.card_le_one.mpr fun _ ha _ hb ↦ by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hstrict.injective (ha.trans hb.symm)

/-- Insert `k` into `lam : SectorPart q N` (requiring `lam.1.occ k = 0` when `Odd q`). -/
def sectorPartInsert (q k : ℕ) {N : ℕ} (lam : SectorPart q N)
    (hk : Odd q → lam.1.occ k = 0) : SectorPart q (N + 1) :=
  ⟨ordPartInsert k lam.1, fun hq ↦ strictMono_ordPartInsert k (lam.2 hq) (hk hq)⟩

/-- Erase `k` from `mu : SectorPart q (N + 1)`. -/
def sectorPartErase (q k : ℕ) {N : ℕ} (mu : SectorPart q (N + 1)) : SectorPart q N :=
  ⟨ordPartErase k mu.1, fun hq ↦ strictMono_ordPartErase k (mu.2 hq)⟩

@[simp] theorem sectorPartInsert_val (q k : ℕ) {N : ℕ} (lam : SectorPart q N)
    (hk : Odd q → lam.1.occ k = 0) : (sectorPartInsert q k lam hk).1 = ordPartInsert k lam.1 := by
  rfl
@[simp] theorem sectorPartErase_val (q k : ℕ) {N : ℕ} (mu : SectorPart q (N + 1)) :
    (sectorPartErase q k mu).1 = ordPartErase k mu.1 := by rfl

end PartitionInsertionErasure

/-! ### 2. Bounded Sector Creation and Annihilation Operators -/

section SectorCreationAnnihilation

private def sectorCreateFun (q N k : ℕ) (f : lp (fun _ : SectorPart q N ↦ ℂ) 2)
    (μ : SectorPart q (N + 1)) : ℂ :=
  if 0 < μ.1.occ k then
    (-1 : ℂ) ^ (q * ltCount k μ.1) * (Real.sqrt (μ.1.occ k : ℝ) : ℂ) * f (sectorPartErase q k μ)
  else 0

private lemma sectorCreateFun_sum_le (q N k : ℕ) (f : lp (fun _ : SectorPart q N ↦ ℂ) 2)
    (s : Finset (SectorPart q (N + 1))) :
    ∑ μ ∈ s, ‖sectorCreateFun q N k f μ‖ ^ (2 : ℝ) ≤
      ((if Odd q then (1 : ℝ) else Real.sqrt (N + 1 : ℝ)) * ‖f‖) ^ (2 : ℝ) := by
  classical
  let C : ℝ := if Odd q then 1 else Real.sqrt (N + 1 : ℝ)
  have hC_sq : ∀ μ : SectorPart q (N + 1), (μ.1.occ k : ℝ) ≤ C ^ (2 : ℝ) := fun μ ↦ by
    dsimp [C]; rw [Real.rpow_two]; split_ifs with hq
    · have := occ_le_one_of_strictMono (μ.2 hq) k; exact_mod_cast (by omega : μ.1.occ k ≤ 1 ^ 2)
    · rw [Real.sq_sqrt (by positivity)]; exact_mod_cast ordPartition_occ_le μ.1 k
  have hterm : ∀ μ : SectorPart q (N + 1), ‖sectorCreateFun q N k f μ‖ ^ (2 : ℝ) ≤
      if 0 < μ.1.occ k then C ^ (2 : ℝ) * ‖f (sectorPartErase q k μ)‖ ^ (2 : ℝ) else 0 :=
    fun μ ↦ by
      dsimp only [sectorCreateFun]; split_ifs
      · have h2 : ‖(Real.sqrt (μ.1.occ k : ℝ) : ℂ)‖ = Real.sqrt (μ.1.occ k : ℝ) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        rw [norm_mul, norm_mul, show ‖(-1 : ℂ) ^ (q * ltCount k μ.1)‖ = 1 by simp, one_mul, h2,
          Real.rpow_two, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Real.rpow_two]
        exact mul_le_mul_of_nonneg_right (hC_sq μ) (by positivity)
      · simp
  let s' := s.filter fun μ : SectorPart q (N + 1) ↦ 0 < μ.1.occ k
  have hinj : Set.InjOn (sectorPartErase q k) (s' : Set (SectorPart q (N + 1))) :=
    fun μ₁ h₁ μ₂ h₂ h ↦ SectorPart.ext <| by
      rw [← ordPartInsert_ordPartErase (Finset.mem_filter.mp h₁).2,
        ← ordPartInsert_ordPartErase (Finset.mem_filter.mp h₂).2]
      exact congrArg (ordPartInsert k) (congrArg Subtype.val h)
  calc ∑ μ ∈ s, ‖sectorCreateFun q N k f μ‖ ^ (2 : ℝ)
      ≤ ∑ μ ∈ s, if 0 < μ.1.occ k then C ^ (2 : ℝ) * ‖f (sectorPartErase q k μ)‖ ^ (2 : ℝ)
          else 0 := Finset.sum_le_sum fun μ _ ↦ hterm μ
    _ = C ^ (2 : ℝ) * ∑ lam ∈ s'.image (sectorPartErase q k), ‖f lam‖ ^ (2 : ℝ) := by
        rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ C ^ (2 : ℝ) * ‖f‖ ^ (2 : ℝ) := mul_le_mul_of_nonneg_left (by
        simpa using lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          f (s'.image (sectorPartErase q k))) (by positivity)
    _ = (C * ‖f‖) ^ (2 : ℝ) := by simp only [Real.rpow_two, mul_pow]

private def lpSectorCreate (q N k : ℕ) :
    lp (fun _ : SectorPart q N ↦ ℂ) 2 →L[ℂ] lp (fun _ : SectorPart q (N + 1) ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨sectorCreateFun q N k f,
          memℓp_gen' fun s ↦ by simpa using sectorCreateFun_sum_le q N k f s⟩
      map_add' := fun f₁ f₂ ↦ by
        ext μ; simp only [lp.coeFn_add, Pi.add_apply, sectorCreateFun]; split_ifs <;> simp [mul_add]
      map_smul' := fun c f ↦ by
        ext μ; simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          sectorCreateFun]
        split_ifs <;> [ring; simp] }
    (if Odd q then 1 else Real.sqrt (N + 1 : ℝ))
    fun f ↦ lp.norm_le_of_forall_sum_le (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (by split_ifs <;> positivity) fun s ↦ by simpa using sectorCreateFun_sum_le q N k f s

/-- Bounded single-orbital creation operator on `CylSectorSpace q γ N`. -/
def cylSectorCreate (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N k : ℕ) :
    CylSectorSpace q γ N →L[ℂ] CylSectorSpace q γ (N + 1) :=
  ((cylSectorBasis q γ (N + 1)).repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    (lpSectorCreate q N k)).comp (cylSectorBasis q γ N).repr.toLinearIsometry.toContinuousLinearMap

theorem repr_cylSectorCreate_apply (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N k : ℕ)
    (v : CylSectorSpace q γ N) (μ : SectorPart q (N + 1)) :
    (cylSectorBasis q γ (N + 1)).repr (cylSectorCreate q γ N k v) μ =
      if 0 < μ.1.occ k then
        (-1 : ℂ) ^ (q * ltCount k μ.1) * (Real.sqrt (μ.1.occ k : ℝ) : ℂ) *
          (cylSectorBasis q γ N).repr v (sectorPartErase q k μ)
      else 0 := by
  dsimp only [cylSectorCreate]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]; rfl

/-- Bounded single-orbital annihilation operator on `CylSectorSpace q γ (N + 1)`. -/
def cylSectorAnnihil (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N k : ℕ) :
    CylSectorSpace q γ (N + 1) →L[ℂ] CylSectorSpace q γ N := (cylSectorCreate q γ N k).adjoint

theorem cylSectorAnnihil_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N k : ℕ) :
    cylSectorAnnihil q γ N k = (cylSectorCreate q γ N k).adjoint := by rfl

theorem inner_cylSectorCreate_left (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N k : ℕ)
    (u : CylSectorSpace q γ N) (v : CylSectorSpace q γ (N + 1)) :
    ⟪cylSectorCreate q γ N k u, v⟫_ℂ = ⟪u, cylSectorAnnihil q γ N k v⟫_ℂ :=
  ((cylSectorCreate q γ N k).adjoint_inner_right u v).symm

theorem inner_cylSectorAnnihil_left (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N k : ℕ)
    (u : CylSectorSpace q γ (N + 1)) (v : CylSectorSpace q γ N) :
    ⟪cylSectorAnnihil q γ N k u, v⟫_ℂ = ⟪u, cylSectorCreate q γ N k v⟫_ℂ :=
  (cylSectorCreate q γ N k).adjoint_inner_left v u

private lemma norm_cylSectorCreate_apply_le (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N k : ℕ)
    (v : CylSectorSpace q γ N) :
    ‖cylSectorCreate q γ N k v‖ ≤ (if Odd q then (1 : ℝ) else Real.sqrt (N + 1 : ℝ)) * ‖v‖ := by
  have h1 : ‖cylSectorCreate q γ N k v‖ =
      ‖lpSectorCreate q N k ((cylSectorBasis q γ N).repr v)‖ := by
    dsimp only [cylSectorCreate]; simp [ContinuousLinearMap.comp_apply]
  rw [h1]
  have h2 := (ContinuousLinearMap.le_opNorm (lpSectorCreate q N k)
      ((cylSectorBasis q γ N).repr v)).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by split_ifs <;> positivity) _)
      (norm_nonneg _))
  rwa [(cylSectorBasis q γ N).repr.norm_map v] at h2

theorem norm_cylSectorCreate_le (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N k : ℕ) :
    ‖cylSectorCreate q γ N k‖ ≤ Real.sqrt (N + 1 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦
    (norm_cylSectorCreate_apply_le q γ N k v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  split_ifs; exacts [Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos N), le_rfl]

theorem norm_cylSectorCreate_le_of_odd {q : ℕ} (hq : Odd q) (γ : ℝ) [Fact (0 < γ)] (N k : ℕ) :
    ‖cylSectorCreate q γ N k‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
  simpa [hq] using norm_cylSectorCreate_apply_le q γ N k v

theorem norm_cylSectorAnnihil_le (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N k : ℕ) :
    ‖cylSectorAnnihil q γ N k‖ ≤ Real.sqrt (N + 1 : ℝ) := by
  rw [cylSectorAnnihil_def, LinearIsometryEquiv.norm_map]; exact norm_cylSectorCreate_le q γ N k

theorem norm_cylSectorAnnihil_le_of_odd {q : ℕ} (hq : Odd q) (γ : ℝ) [Fact (0 < γ)] (N k : ℕ) :
    ‖cylSectorAnnihil q γ N k‖ ≤ 1 := by
  rw [cylSectorAnnihil_def, LinearIsometryEquiv.norm_map]
  exact norm_cylSectorCreate_le_of_odd hq γ N k

private lemma inner_cylSectorFromOrd_orbital (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (nu : OrdPartition N) (mu : SectorPart q N) :
    ⟪cylSectorFromOrd q γ nu, cylSectorOrbital q γ N mu⟫_ℂ = if nu = mu.1 then 1 else 0 := by
  by_cases h : Odd q → StrictMono nu
  · let nuS : SectorPart q N := ⟨nu, h⟩
    rw [show cylSectorFromOrd q γ nu = cylSectorOrbital q γ N nuS from
      cylSectorFromOrd_of_sectorPart q γ nuS,
      orthonormal_iff_ite.mp (orthonormal_cylSectorOrbital q γ N) nuS mu]
    by_cases heq : nu = mu.1
    · have hs : nuS = mu := SectorPart.ext heq
      simp [hs, heq]
    · have hs : nuS ≠ mu := fun h0 ↦ heq (congrArg Subtype.val h0)
      simp [hs, heq]
  · push Not at h
    have hne : nu ≠ mu.1 := fun heq ↦ h.2 (heq ▸ mu.2 h.1)
    rw [cylSectorFromOrd_eq_zero_of_not_strictMono γ h.1 h.2, inner_zero_left,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' hne]

private lemma repr_cylSectorFromOrd_apply (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (nu : OrdPartition N) (mu : SectorPart q N) :
    (cylSectorBasis q γ N).repr (cylSectorFromOrd q γ nu) mu = if nu = mu.1 then 1 else 0 := by
  rw [HilbertBasis.repr_apply_apply, coe_cylSectorBasis, ← inner_conj_symm,
    inner_cylSectorFromOrd_orbital]
  split_ifs <;> simp

theorem cylSectorCreate_orbital (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N k : ℕ) (lam : SectorPart q N) :
    cylSectorCreate q γ N k (cylSectorOrbital q γ N lam) =
      ((-1 : ℂ) ^ (q * ltCount k lam.1) * (Real.sqrt (lam.1.occ k + 1 : ℝ) : ℂ)) •
        cylSectorFromOrd q γ (ordPartInsert k lam.1) := by
  classical
  refine (cylSectorBasis q γ (N + 1)).repr.injective <| lp.ext <| funext fun μ ↦ ?_
  have horth := orthonormal_iff_ite.mp (orthonormal_cylSectorOrbital q γ N)
  rw [repr_cylSectorCreate_apply, HilbertBasis.repr_apply_apply, coe_cylSectorBasis,
    horth (sectorPartErase q k μ) lam, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    repr_cylSectorFromOrd_apply]
  by_cases h : ordPartInsert k lam.1 = μ.1
  · obtain ⟨hocc, hlam⟩ := ordPartInsert_eq_iff.mp h
    have her : sectorPartErase q k μ = lam := SectorPart.ext (by rw [sectorPartErase_val, ← hlam])
    rw [ite_eq_left_iff.mpr fun h' ↦ absurd hocc h', ite_eq_left_iff.mpr fun h' ↦ absurd her h',
      ite_eq_left_iff.mpr fun h' ↦ absurd h h', mul_one, mul_one, ← h, ltCount_ordPartInsert_self,
      ordPartInsert_occ_self]
    push_cast; rfl
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, mul_zero]
    split_ifs with hocc heq
    · exfalso; apply h; refine ordPartInsert_eq_iff.mpr ⟨hocc, ?_⟩
      exact (congrArg Subtype.val heq).symm.trans (sectorPartErase_val q k μ)
    · simp
    · rfl

theorem cylSectorCreate_orbital_eq_zero_of_odd {q : ℕ} (hq : Odd q) (γ : ℝ) [Fact (0 < γ)]
    (N k : ℕ) {lam : SectorPart q N} (hk : lam.1.occ k ≠ 0) :
    cylSectorCreate q γ N k (cylSectorOrbital q γ N lam) = 0 := by
  rw [cylSectorCreate_orbital, cylSectorFromOrd_eq_zero_of_not_strictMono γ hq, smul_zero]
  intro hs; have := occ_le_one_of_strictMono hs k; rw [ordPartInsert_occ_self] at this; omega

theorem cylSectorCreate_orbital_of_valid (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N k : ℕ)
    (lam : SectorPart q N) (hk : Odd q → lam.1.occ k = 0) :
    cylSectorCreate q γ N k (cylSectorOrbital q γ N lam) =
      ((-1 : ℂ) ^ (q * ltCount k lam.1) * (Real.sqrt (lam.1.occ k + 1 : ℝ) : ℂ)) •
        cylSectorOrbital q γ (N + 1) (sectorPartInsert q k lam hk) := by
  rw [cylSectorCreate_orbital, ← cylSectorFromOrd_of_sectorPart q γ (sectorPartInsert q k lam hk)]
  rfl

/-- Action of `cylSectorCreate` on `cylSectorFromOrd` for an arbitrary ordered partition. -/
theorem cylSectorCreate_fromOrd (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (k : ℕ)
    (lam : OrdPartition N) :
    cylSectorCreate q γ N k (cylSectorFromOrd q γ lam) =
      ((-1 : ℂ) ^ (q * ltCount k lam) * (Real.sqrt (lam.occ k + 1 : ℝ) : ℂ)) •
        cylSectorFromOrd q γ (ordPartInsert k lam) := by
  by_cases hvalid : Odd q → StrictMono lam
  · let lamS : SectorPart q N := ⟨lam, hvalid⟩
    have hcoe : lamS.1 = lam := by rfl
    rw [show cylSectorFromOrd q γ lam = cylSectorOrbital q γ N lamS from
      cylSectorFromOrd_of_sectorPart q γ lamS, cylSectorCreate_orbital, hcoe]
  · push Not at hvalid
    have hnot : ¬ StrictMono (ordPartInsert k lam) := fun hs ↦
      hvalid.2 (by simpa [ordPartErase_ordPartInsert] using strictMono_ordPartErase k hs)
    rw [cylSectorFromOrd_eq_zero_of_not_strictMono γ hvalid.1 hvalid.2,
      cylSectorFromOrd_eq_zero_of_not_strictMono γ hvalid.1 hnot, map_zero, smul_zero]

theorem cylSectorAnnihil_orbital (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N k : ℕ)
    (mu : SectorPart q (N + 1)) :
    cylSectorAnnihil q γ N k (cylSectorOrbital q γ (N + 1) mu) =
      if 0 < mu.1.occ k then
        ((-1 : ℂ) ^ (q * ltCount k mu.1) * (Real.sqrt (mu.1.occ k : ℝ) : ℂ)) •
          cylSectorOrbital q γ N (sectorPartErase q k mu)
      else 0 := by
  classical
  refine (cylSectorBasis q γ N).repr.injective <| lp.ext <| funext fun lam ↦ ?_
  have horth := orthonormal_iff_ite.mp (orthonormal_cylSectorOrbital q γ N)
  rw [HilbertBasis.repr_apply_apply, coe_cylSectorBasis, ← inner_cylSectorCreate_left,
    cylSectorCreate_orbital, inner_smul_left, inner_cylSectorFromOrd_orbital]
  by_cases h : ordPartInsert k lam.1 = mu.1
  · obtain ⟨hocc, hlam⟩ := ordPartInsert_eq_iff.mp h
    have her : lam = sectorPartErase q k mu := SectorPart.ext (by rw [sectorPartErase_val, hlam])
    rw [ite_eq_left_iff.mpr fun h' ↦ absurd hocc h', HilbertBasis.repr_apply_apply,
      coe_cylSectorBasis, inner_smul_right, horth lam _, ite_eq_left_iff.mpr fun h' ↦ absurd h h',
      ite_eq_left_iff.mpr fun h' ↦ absurd her h', mul_one, mul_one, ← h,
      ltCount_ordPartInsert_self, ordPartInsert_occ_self, map_mul, map_pow, map_neg, map_one,
      Complex.conj_ofReal]
    push_cast; rfl
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, mul_zero]
    split_ifs with hocc
    · have hne : lam ≠ sectorPartErase q k mu := fun heq ↦ h <| ordPartInsert_eq_iff.mpr
        ⟨hocc, (congrArg Subtype.val heq).trans (sectorPartErase_val q k mu)⟩
      rw [HilbertBasis.repr_apply_apply, coe_cylSectorBasis, inner_smul_right, horth lam _,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' hne, mul_zero]
    · simp

end SectorCreationAnnihilation

/-! ### 3. Full Fock Core and Graded CCR/CAR -/

section FullFockCore

/-- Algebraic Fock core of finitely supported vectors in `CylFockSpace q γ`. -/
def CylFockCore (q : ℕ) (γ : ℝ) [Fact (0 < γ)] : Submodule ℂ (CylFockSpace q γ) where
  carrier := { u : CylFockSpace q γ | Set.Finite { N : ℕ | u N ≠ 0 } }
  zero_mem' := by simp
  add_mem' {u v} hu hv := (hu.union hv).subset fun N hN ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq, lp.coeFn_add, Pi.add_apply, ne_eq] at hN ⊢
    by_contra h; rw [not_or, not_not, not_not] at h; exact hN (by simp [h.1, h.2])
  smul_mem' c {u} hu := hu.subset fun N hN ↦ by
    simp only [Set.mem_ofPred_eq, lp.coeFn_smul, Pi.smul_apply, ne_eq] at hN ⊢
    intro h0; exact hN (by simp [h0])

theorem mem_cylFockCore_iff (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (u : CylFockSpace q γ) :
    u ∈ CylFockCore q γ ↔ Set.Finite { N : ℕ | u N ≠ 0 } := by rfl

theorem cylFockOfSector_mem_core (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ)
    (v : CylSectorSpace q γ N) : cylFockOfSector q γ N v ∈ CylFockCore q γ :=
  (Set.finite_singleton N).subset fun M hM ↦ by
    simp only [Set.mem_ofPred_eq, cylFockOfSector_apply, lp.coeFn_single, ne_eq] at hM
    by_contra hMN; exact hM (Pi.single_eq_of_ne hMN v)

theorem cylSlaterFock_mem_core (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (lam : OrdPartition N) :
    cylSlaterFock q γ lam ∈ CylFockCore q γ := cylFockOfSector_mem_core q γ N _

/-- Linear embedding of `CylSectorSpace q γ N` into `CylFockCore q γ`. -/
def coreOfSector (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ) :
    CylSectorSpace q γ N →ₗ[ℂ] CylFockCore q γ where
  toFun v := ⟨cylFockOfSector q γ N v, cylFockOfSector_mem_core q γ N v⟩
  map_add' _ _ := Subtype.ext (map_add (cylFockOfSector q γ N) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (cylFockOfSector q γ N) _ _)

@[simp] theorem coe_coreOfSector (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ)
    (v : CylSectorSpace q γ N) :
    ((coreOfSector q γ N v : CylFockCore q γ) : CylFockSpace q γ) = cylFockOfSector q γ N v := by
  rfl

/-- Cylinder Slater vector `Φ_λ` viewed in `CylFockCore q γ`. -/
def cylSlaterCore (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (lam : OrdPartition N) :
    CylFockCore q γ := coreOfSector q γ N (cylSectorFromOrd q γ lam)

theorem cylSlaterCore_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (lam : OrdPartition N) :
    cylSlaterCore q γ lam = coreOfSector q γ N (cylSectorFromOrd q γ lam) := by rfl
@[simp] theorem coe_cylSlaterCore (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (lam : OrdPartition N) :
    ((cylSlaterCore q γ lam : CylFockCore q γ) : CylFockSpace q γ) = cylSlaterFock q γ lam := by
  rfl
@[simp] theorem coreOfSector_cylSectorFromOrd (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (lam : OrdPartition N) :
    coreOfSector q γ N (cylSectorFromOrd q γ lam) = cylSlaterCore q γ lam := by rfl
@[simp] theorem coreOfSector_cylSectorOrbital (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ)
    (lam : SectorPart q N) :
    coreOfSector q γ N (cylSectorOrbital q γ N lam) = cylSlaterCore q γ lam.1 := by
  rw [cylSlaterCore_def, cylSectorFromOrd_of_sectorPart]
theorem cylSlaterCore_eq_zero_of_not_strictMono {q : ℕ} (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (hq : Odd q) {lam : OrdPartition N} (hlam : ¬ StrictMono lam) :
    cylSlaterCore q γ lam = 0 := Subtype.ext (cylSlaterFock_eq_zero_of_not_strictMono γ hq hlam)

theorem eq_sum_coreOfSector_of_subset (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (x : CylFockCore q γ)
    (s : Finset ℕ) (hs : ∀ N : ℕ, x.1 N ≠ 0 → N ∈ s) :
    x = ∑ N ∈ s, coreOfSector q γ N (x.1 N) := by
  classical
  refine Subtype.ext <| lp.ext <| funext fun M ↦ ?_
  rw [Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply]
  simp_rw [coe_coreOfSector, cylFockOfSector_apply, lp.coeFn_single]
  by_cases hM : M ∈ s
  · rw [Finset.sum_eq_single M (fun N _ hNM ↦ Pi.single_eq_of_ne hNM.symm _)
      (fun h ↦ absurd hM h), Pi.single_eq_same]
  · change x.1 M = _; rw [by_contra fun h ↦ hM (hs M h)]
    exact (Finset.sum_eq_zero fun N hN ↦
      Pi.single_eq_of_ne (fun h ↦ by subst h; exact hM hN) _).symm

theorem exists_finset_eq_sum_coreOfSector (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (x : CylFockCore q γ) :
    ∃ s : Finset ℕ, x = ∑ N ∈ s, coreOfSector q γ N (x.1 N) :=
  ⟨x.2.toFinset, eq_sum_coreOfSector_of_subset q γ x x.2.toFinset fun _ h ↦ x.2.mem_toFinset.mpr h⟩

private def cylCreateFun (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (k : ℕ) (x : CylFockCore q γ) :
    ∀ N : ℕ, CylSectorSpace q γ N
  | 0 => 0
  | N + 1 => cylSectorCreate q γ N k (x.1 N)

private lemma cylCreateFun_finite (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (k : ℕ) (x : CylFockCore q γ) :
    Set.Finite { N : ℕ | cylCreateFun q γ k x N ≠ 0 } :=
  (x.2.image (· + 1)).subset fun N hN ↦ match N with
    | 0 => absurd rfl hN
    | N + 1 => ⟨N, fun h0 ↦ hN (by simp [cylCreateFun, h0]), rfl⟩

/-- Creation operator `c_k^*` on `CylFockCore q γ`. -/
def cylCreate (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (k : ℕ) : Module.End ℂ (CylFockCore q γ) where
  toFun x := ⟨⟨cylCreateFun q γ k x,
    (memℓp_zero (cylCreateFun_finite q γ k x)).of_exponent_ge zero_le⟩,
    cylCreateFun_finite q γ k x⟩
  map_add' x y := Subtype.ext <| lp.ext <| funext fun N ↦ match N with
    | 0 => (add_zero (0 : CylSectorSpace q γ 0)).symm
    | N + 1 => map_add (cylSectorCreate q γ N k) (x.1 N) (y.1 N)
  map_smul' c x := Subtype.ext <| lp.ext <| funext fun N ↦ match N with
    | 0 => (smul_zero c).symm
    | N + 1 => map_smul (cylSectorCreate q γ N k) c (x.1 N)

private lemma cylAnnihilFun_finite (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (k : ℕ) (x : CylFockCore q γ) :
    Set.Finite { N : ℕ | cylSectorAnnihil q γ N k (x.1 (N + 1)) ≠ 0 } :=
  (x.2.preimage Nat.succ_injective.injOn).subset fun _ hN h0 ↦ hN (by simp [h0])

/-- Annihilation operator `c_k` on `CylFockCore q γ`. -/
def cylAnnihil (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (k : ℕ) : Module.End ℂ (CylFockCore q γ) where
  toFun x := ⟨⟨fun N ↦ cylSectorAnnihil q γ N k (x.1 (N + 1)),
    (memℓp_zero (cylAnnihilFun_finite q γ k x)).of_exponent_ge zero_le⟩,
    cylAnnihilFun_finite q γ k x⟩
  map_add' x y := Subtype.ext <| lp.ext <| funext fun N ↦
    map_add (cylSectorAnnihil q γ N k) (x.1 (N + 1)) (y.1 (N + 1))
  map_smul' c x := Subtype.ext <| lp.ext <| funext fun N ↦
    map_smul (cylSectorAnnihil q γ N k) c (x.1 (N + 1))

@[simp] theorem cylCreate_coreOfSector (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N k : ℕ)
    (v : CylSectorSpace q γ N) :
    cylCreate q γ k (coreOfSector q γ N v) =
      coreOfSector q γ (N + 1) (cylSectorCreate q γ N k v) := by
  classical
  refine Subtype.ext <| lp.ext <| funext fun M ↦ ?_
  rw [coe_coreOfSector, cylFockOfSector_apply, lp.coeFn_single]
  cases M with
  | zero => exact (Pi.single_eq_of_ne (Nat.zero_ne_add_one N) _).symm
  | succ M =>
    change cylSectorCreate q γ M k ((cylFockOfSector q γ N v) M) = Pi.single (N + 1) _ (M + 1)
    rw [cylFockOfSector_apply, lp.coeFn_single]
    by_cases hMN : M = N
    · subst hMN; simp
    · simp [Pi.single_eq_of_ne hMN, Pi.single_eq_of_ne (show M + 1 ≠ N + 1 by omega)]

@[simp] theorem cylAnnihil_coreOfSector_zero (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (k : ℕ)
    (v : CylSectorSpace q γ 0) : cylAnnihil q γ k (coreOfSector q γ 0 v) = 0 := by
  refine Subtype.ext <| lp.ext <| funext fun M ↦ ?_
  change cylSectorAnnihil q γ M k ((cylFockOfSector q γ 0 v) (M + 1)) = 0
  rw [cylFockOfSector_apply, lp.coeFn_single, Pi.single_eq_of_ne (Nat.succ_ne_zero M), map_zero]

@[simp] theorem cylAnnihil_coreOfSector_succ (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N k : ℕ)
    (v : CylSectorSpace q γ (N + 1)) :
    cylAnnihil q γ k (coreOfSector q γ (N + 1) v) =
      coreOfSector q γ N (cylSectorAnnihil q γ N k v) := by
  classical
  refine Subtype.ext <| lp.ext <| funext fun M ↦ ?_
  change cylSectorAnnihil q γ M k ((cylFockOfSector q γ (N + 1) v) (M + 1)) =
    (cylFockOfSector q γ N (cylSectorAnnihil q γ N k v)) M
  rw [cylFockOfSector_apply, lp.coeFn_single, cylFockOfSector_apply, lp.coeFn_single]
  by_cases hMN : M = N
  · subst hMN; simp
  · simp [Pi.single_eq_of_ne hMN, Pi.single_eq_of_ne (show M + 1 ≠ N + 1 by omega)]

theorem inner_cylCreate_left (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (k : ℕ) (x y : CylFockCore q γ) :
    ⟪(cylCreate q γ k x : CylFockSpace q γ), (y : CylFockSpace q γ)⟫_ℂ =
      ⟪(x : CylFockSpace q γ), (cylAnnihil q γ k y : CylFockSpace q γ)⟫_ℂ := by
  obtain ⟨s₁, hx⟩ := exists_finset_eq_sum_coreOfSector q γ x
  obtain ⟨s₂, hy⟩ := exists_finset_eq_sum_coreOfSector q γ y
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  simp only [map_sum, Submodule.coe_sum, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun N _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
  rw [cylCreate_coreOfSector, coe_coreOfSector, coe_coreOfSector, coe_coreOfSector]
  cases N with
  | zero =>
    rw [cylAnnihil_coreOfSector_zero, ZeroMemClass.coe_zero, inner_zero_right]
    exact inner_cylFockOfSector_of_ne q γ (Nat.succ_ne_zero M) _ _
  | succ N =>
    rw [cylAnnihil_coreOfSector_succ, coe_coreOfSector]
    by_cases hMN : M = N
    · subst hMN; simp only [inner_cylFockOfSector_same, inner_cylSectorCreate_left]
    · rw [inner_cylFockOfSector_of_ne q γ (by omega), inner_cylFockOfSector_of_ne q γ hMN]

theorem inner_cylAnnihil_left (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (k : ℕ) (x y : CylFockCore q γ) :
    ⟪(cylAnnihil q γ k x : CylFockSpace q γ), (y : CylFockSpace q γ)⟫_ℂ =
      ⟪(x : CylFockSpace q γ), (cylCreate q γ k y : CylFockSpace q γ)⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_cylCreate_left, inner_conj_symm]

private lemma ext_coreOfSector_clm {q : ℕ} {γ : ℝ} [Fact (0 < γ)] {N : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {T₁ T₂ : CylSectorSpace q γ N →L[ℂ] E}
    (h : ∀ lam : SectorPart q N,
      T₁ (cylSectorOrbital q γ N lam) = T₂ (cylSectorOrbital q γ N lam)) : T₁ = T₂ := by
  ext v
  have h1 := T₁.hasSum ((cylSectorBasis q γ N).hasSum_repr v)
  have h2 := T₂.hasSum ((cylSectorBasis q γ N).hasSum_repr v)
  have heq : (fun lam ↦ T₁ ((cylSectorBasis q γ N).repr v lam • cylSectorBasis q γ N lam)) =
      (fun lam ↦ T₂ ((cylSectorBasis q γ N).repr v lam • cylSectorBasis q γ N lam)) :=
    funext fun lam ↦ by simp only [map_smul, coe_cylSectorBasis, h lam]
  rw [heq] at h1; exact h1.unique h2

private lemma neg_one_pow_mul_eq_of_add {q a b : ℕ} (hab : a = b + 1) :
    (-1 : ℂ) ^ (q * a) = (-1 : ℂ) ^ q * (-1 : ℂ) ^ (q * b) := by
  rw [hab, mul_add, mul_one, pow_add, mul_comm ((-1 : ℂ) ^ (q * b)) ((-1 : ℂ) ^ q)]

private lemma neg_one_pow_sq (q : ℕ) : (-1 : ℂ) ^ q * (-1 : ℂ) ^ q = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma phase_sqrt_mul_self (q a r : ℕ) :
    ((-1 : ℂ) ^ (q * a) * (Real.sqrt (r : ℝ) : ℂ)) *
        ((-1 : ℂ) ^ (q * a) * (Real.sqrt (r : ℝ) : ℂ)) = (r : ℂ) := by
  calc _ = ((-1 : ℂ) ^ (q * a) * (-1 : ℂ) ^ (q * a)) *
        ((Real.sqrt (r : ℝ) : ℂ) * (Real.sqrt (r : ℝ) : ℂ)) := by ring
    _ = (r : ℂ) := by rw [neg_one_pow_sq, one_mul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- Phase-square cancellation identity after erasing and reinserting orbital `k`. -/
theorem phase_sqrt_erase_insert (q : ℕ) {N : ℕ} {mu : OrdPartition (N + 1)} {k : ℕ}
    (hk : 0 < mu.occ k) :
    ((-1 : ℂ) ^ (q * ltCount k mu) * (Real.sqrt (mu.occ k : ℝ) : ℂ)) *
        ((-1 : ℂ) ^ (q * ltCount k (ordPartErase k mu)) *
          (Real.sqrt ((ordPartErase k mu).occ k + 1 : ℝ) : ℂ)) = (mu.occ k : ℂ) := by
  rw [ltCount_ordPartErase_self hk, ordPartErase_occ_self hk,
    show ((mu.occ k - 1 : ℕ) : ℝ) + 1 = (mu.occ k : ℝ) by exact_mod_cast Nat.sub_add_cancel hk,
    phase_sqrt_mul_self]

private lemma sub_smul_eq_zero_of {E : Type*} [AddCommGroup E] [Module ℂ E]
    {c₁ c₂ : ℂ} {v : E} (h : c₁ - c₂ = 0) : c₁ • v - c₂ • v = 0 := by
  rw [← sub_smul, h, zero_smul]

private lemma cylCreate_comm_sector (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (k l N : ℕ) :
    cylSectorCreate q γ (N + 1) k ∘L cylSectorCreate q γ N l -
      (-1 : ℂ) ^ q • (cylSectorCreate q γ (N + 1) l ∘L cylSectorCreate q γ N k) = 0 := by
  refine ext_coreOfSector_clm fun lam ↦ ?_
  change cylSectorCreate q γ (N + 1) k (cylSectorCreate q γ N l (cylSectorOrbital q γ N lam)) -
    (-1 : ℂ) ^ q • cylSectorCreate q γ (N + 1) l
      (cylSectorCreate q γ N k (cylSectorOrbital q γ N lam)) = 0
  rw [← cylSectorFromOrd_of_sectorPart q γ lam, cylSectorCreate_fromOrd, map_smul,
    cylSectorCreate_fromOrd, cylSectorCreate_fromOrd, map_smul, cylSectorCreate_fromOrd,
    smul_smul, smul_smul, smul_smul]
  rcases eq_or_ne k l with rfl | hkl
  · rcases Nat.even_or_odd q with hq | hq
    · simp [hq.neg_one_pow]
    · have hnot : ¬ StrictMono (ordPartInsert k (ordPartInsert k lam.1)) := fun hs ↦ by
        have := occ_le_one_of_strictMono hs k; simp only [ordPartInsert_occ_self] at this; omega
      rw [cylSectorFromOrd_eq_zero_of_not_strictMono γ hq hnot, smul_zero, smul_zero, sub_self]
  · rw [ordPartInsert_comm k l lam.1, ordPartInsert_occ_ne lam.1 hkl,
      ordPartInsert_occ_ne lam.1 hkl.symm]
    refine sub_smul_eq_zero_of ?_
    have h : (-1 : ℂ) ^ (q * ltCount k (ordPartInsert l lam.1)) *
          (-1 : ℂ) ^ (q * ltCount l lam.1) - (-1 : ℂ) ^ q *
          ((-1 : ℂ) ^ (q * ltCount l (ordPartInsert k lam.1)) *
            (-1 : ℂ) ^ (q * ltCount k lam.1)) = 0 := by
      rcases lt_or_gt_of_ne hkl with hlt | hgt
      · rw [ltCount_ordPartInsert_of_lt hlt lam.1, ltCount_ordPartInsert_of_gt hlt lam.1,
          neg_one_pow_mul_eq_of_add rfl]
        linear_combination -((-1 : ℂ) ^ (q * ltCount k lam.1) *
          (-1 : ℂ) ^ (q * ltCount l lam.1)) * neg_one_pow_sq q
      · rw [ltCount_ordPartInsert_of_gt hgt lam.1, ltCount_ordPartInsert_of_lt hgt lam.1,
          neg_one_pow_mul_eq_of_add rfl]; ring
    linear_combination (Real.sqrt (lam.1.occ k + 1 : ℝ) : ℂ) *
      (Real.sqrt (lam.1.occ l + 1 : ℝ) : ℂ) * h

theorem cylCreate_comm (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (k l : ℕ) (x : CylFockCore q γ) :
    cylCreate q γ k (cylCreate q γ l x) - (-1 : ℂ) ^ q • cylCreate q γ l (cylCreate q γ k x) =
      0 := by
  obtain ⟨s, hx⟩ := exists_finset_eq_sum_coreOfSector q γ x
  conv_lhs => rw [hx]
  simp only [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun N _ ↦ ?_
  rw [cylCreate_coreOfSector, cylCreate_coreOfSector, cylCreate_coreOfSector,
    cylCreate_coreOfSector, ← map_smul, ← map_sub]
  have h := congrArg (fun T : CylSectorSpace q γ N →L[ℂ] CylSectorSpace q γ (N + 2) ↦ T (x.1 N))
    (cylCreate_comm_sector q γ k l N)
  change cylSectorCreate q γ (N + 1) k (cylSectorCreate q γ N l (x.1 N)) -
    (-1 : ℂ) ^ q • cylSectorCreate q γ (N + 1) l (cylSectorCreate q γ N k (x.1 N)) = 0 at h
  rw [h, map_zero]

theorem cylAnnihil_comm (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (k l : ℕ) (x : CylFockCore q γ) :
    cylAnnihil q γ k (cylAnnihil q γ l x) -
      (-1 : ℂ) ^ q • cylAnnihil q γ l (cylAnnihil q γ k x) = 0 := by
  let z := cylAnnihil q γ k (cylAnnihil q γ l x) -
    (-1 : ℂ) ^ q • cylAnnihil q γ l (cylAnnihil q γ k x)
  refine Subtype.ext (inner_self_eq_zero (𝕜 := ℂ).mp ?_)
  calc ⟪(z : CylFockSpace q γ), (z : CylFockSpace q γ)⟫_ℂ
      = ⟪(z : CylFockSpace q γ), (cylAnnihil q γ k (cylAnnihil q γ l x) : CylFockSpace q γ)⟫_ℂ -
          (-1 : ℂ) ^ q * ⟪(z : CylFockSpace q γ),
            (cylAnnihil q γ l (cylAnnihil q γ k x) : CylFockSpace q γ)⟫_ℂ := by
          conv_lhs => rhs; dsimp only [z]
          rw [Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right]
    _ = ⟪((cylCreate q γ l (cylCreate q γ k z) -
            (-1 : ℂ) ^ q • cylCreate q γ k (cylCreate q γ l z) : CylFockCore q γ) :
          CylFockSpace q γ), (x : CylFockSpace q γ)⟫_ℂ := by
          rw [← inner_cylCreate_left, ← inner_cylCreate_left, ← inner_cylCreate_left,
            ← inner_cylCreate_left, Submodule.coe_sub, Submodule.coe_smul, inner_sub_left,
            inner_smul_left]; simp
    _ = 0 := by rw [cylCreate_comm q γ l k z, ZeroMemClass.coe_zero, inner_zero_left]

private lemma ordPartErase_ordPartInsert_of_ne {k l N : ℕ} {lam : OrdPartition (N + 1)}
    (hkl : k ≠ l) (hocc : 0 < lam.occ k) :
    ordPartErase k (ordPartInsert l lam) = ordPartInsert l (ordPartErase k lam) := by
  have hocc' : 0 < (ordPartInsert l lam).occ k := by rwa [ordPartInsert_occ_ne lam hkl]
  refine ordPartition_eq_of_occ_eq fun r ↦ ?_
  by_cases hrk : r = k
  · subst hrk; simp [ordPartErase_occ_self hocc', ordPartInsert_occ_ne _ hkl,
      ordPartErase_occ_self hocc]
  · rw [ordPartErase_occ_ne hocc' hrk]
    by_cases hrl : r = l
    · subst hrl; simp [ordPartErase_occ_ne hocc hrk]
    · simp [ordPartInsert_occ_ne _ hrl, ordPartErase_occ_ne hocc hrk]

private lemma ltCount_erase_insert_of_ne {q k l N : ℕ} {lam : OrdPartition (N + 1)}
    (hkl : k ≠ l) (hocc : 0 < lam.occ k) :
    (-1 : ℂ) ^ (q * ltCount k (ordPartInsert l lam)) * (-1 : ℂ) ^ (q * ltCount l lam) =
      (-1 : ℂ) ^ q * ((-1 : ℂ) ^ (q * ltCount k lam) *
        (-1 : ℂ) ^ (q * ltCount l (ordPartErase k lam))) := by
  have hf := congrArg (fun m : Multiset ℕ ↦ (m.filter (· < l)).card) (ordPartErase_occMultiset hocc)
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · simp only [Multiset.filter_cons, hlt, ↓reduceIte] at hf
    have h2 : ltCount l lam = ltCount l (ordPartErase k lam) + 1 := by
      rw [ltCount_eq_filter_occMultiset, ltCount_eq_filter_occMultiset, ← hf]; rfl
    rw [ltCount_ordPartInsert_of_lt hlt lam, h2, neg_one_pow_mul_eq_of_add rfl]; ring
  · simp only [Multiset.filter_cons, not_lt.mpr hgt.le, ↓reduceIte, zero_add] at hf
    have h2 : ltCount l (ordPartErase k lam) = ltCount l lam := by
      rw [ltCount_eq_filter_occMultiset, ltCount_eq_filter_occMultiset, ← hf]
    rw [ltCount_ordPartInsert_of_gt hgt lam, h2, neg_one_pow_mul_eq_of_add rfl]; ring

private lemma cylAnnihil_cylCreate_sector_zero (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (k l : ℕ) :
    cylSectorAnnihil q γ 0 k ∘L cylSectorCreate q γ 0 l =
      (if k = l then (1 : ℂ) else 0) • ContinuousLinearMap.id ℂ (CylSectorSpace q γ 0) := by
  refine ext_coreOfSector_clm fun lam ↦ ?_
  have hzero : lam.1.occ l = 0 := by have := ordPartition_occ_le lam.1 l; omega
  change cylSectorAnnihil q γ 0 k (cylSectorCreate q γ 0 l (cylSectorOrbital q γ 0 lam)) =
    (if k = l then (1 : ℂ) else 0) • cylSectorOrbital q γ 0 lam
  rw [cylSectorCreate_orbital_of_valid q γ 0 l lam (fun _ ↦ hzero), map_smul,
    cylSectorAnnihil_orbital]
  by_cases hkl : k = l
  · subst hkl
    have hlt0 : ltCount k lam.1 = 0 := by have := ltCount_le k lam.1; omega
    have her : sectorPartErase q k (sectorPartInsert q k lam (fun _ ↦ hzero)) = lam :=
      SectorPart.ext (ordPartErase_ordPartInsert k lam.1)
    simp [hzero, hlt0, her]
  · have hk0 : (sectorPartInsert q l lam (fun _ ↦ hzero)).1.occ k = 0 := by
      rw [sectorPartInsert_val, ordPartInsert_occ_ne lam.1 hkl]
      have := ordPartition_occ_le lam.1 k; omega
    rw [ite_eq_right_iff.mpr (by omega)]; simp [hkl]

private lemma cylSectorAnnihil_fromOrd (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (k : ℕ)
    {mu : OrdPartition (N + 1)} (hvalid : Odd q → StrictMono mu) :
    cylSectorAnnihil q γ N k (cylSectorFromOrd q γ mu) =
      if 0 < mu.occ k then
        ((-1 : ℂ) ^ (q * ltCount k mu) * (Real.sqrt (mu.occ k : ℝ) : ℂ)) •
          cylSectorFromOrd q γ (ordPartErase k mu)
      else 0 := by
  let muS : SectorPart q (N + 1) := ⟨mu, hvalid⟩
  have hcoe : muS.1 = mu := by rfl
  rw [show cylSectorFromOrd q γ mu = cylSectorOrbital q γ (N + 1) muS from
    cylSectorFromOrd_of_sectorPart q γ muS, cylSectorAnnihil_orbital, hcoe]
  split_ifs with h
  · rw [← cylSectorFromOrd_of_sectorPart q γ (sectorPartErase q k muS), sectorPartErase_val, hcoe]
  · rfl

private lemma cylAnnihil_cylCreate_sector_succ (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (k l N : ℕ) :
    cylSectorAnnihil q γ (N + 1) k ∘L cylSectorCreate q γ (N + 1) l -
      (-1 : ℂ) ^ q • (cylSectorCreate q γ N l ∘L cylSectorAnnihil q γ N k) =
      (if k = l then (1 : ℂ) else 0) • ContinuousLinearMap.id ℂ (CylSectorSpace q γ (N + 1)) := by
  refine ext_coreOfSector_clm fun lam ↦ ?_
  change cylSectorAnnihil q γ (N + 1) k
      (cylSectorCreate q γ (N + 1) l (cylSectorOrbital q γ (N + 1) lam)) -
    (-1 : ℂ) ^ q • cylSectorCreate q γ N l
      (cylSectorAnnihil q γ N k (cylSectorOrbital q γ (N + 1) lam)) =
    (if k = l then (1 : ℂ) else 0) • cylSectorOrbital q γ (N + 1) lam
  rw [← cylSectorFromOrd_of_sectorPart q γ lam, cylSectorCreate_fromOrd, map_smul,
    cylSectorAnnihil_fromOrd q γ k lam.2]
  by_cases hvalid : Odd q → lam.1.occ l = 0
  · rw [cylSectorAnnihil_fromOrd q γ k fun hq ↦ strictMono_ordPartInsert l (lam.2 hq) (hvalid hq)]
    rcases eq_or_ne k l with rfl | hkl
    · have hpos_ins : 0 < (ordPartInsert k lam.1).occ k := by simp
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos_ins h,
        ordPartErase_ordPartInsert, ltCount_ordPartInsert_self, ordPartInsert_occ_self,
        ← Nat.cast_add_one]
      by_cases hocc : 0 < lam.1.occ k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hocc h, map_smul, smul_smul,
          phase_sqrt_mul_self, Nat.cast_add, Nat.cast_one, cylSectorCreate_fromOrd,
          ordPartInsert_ordPartErase hocc, smul_smul, smul_smul, mul_assoc ((-1 : ℂ) ^ q),
          phase_sqrt_erase_insert q hocc]
        rcases Nat.even_or_odd q with hq | hq
        · rw [hq.neg_one_pow, one_mul, ← sub_smul, add_sub_cancel_left]; simp
        · exact absurd (hvalid hq) (Nat.ne_of_gt hocc)
      · have hk0 : lam.1.occ k = 0 := Nat.eq_zero_of_not_pos hocc
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hocc, smul_smul, phase_sqrt_mul_self,
          Nat.cast_add, Nat.cast_one, map_zero, smul_zero, sub_zero, hk0]; simp
    · simp only [hkl, ↓reduceIte, zero_smul, ordPartInsert_occ_ne lam.1 hkl]
      by_cases hocc : 0 < lam.1.occ k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hocc h, ite_eq_left_iff.mpr fun h ↦ absurd hocc h,
          map_smul, cylSectorCreate_fromOrd, ordPartErase_ordPartInsert_of_ne hkl hocc,
          ordPartErase_occ_ne hocc hkl.symm, smul_smul, smul_smul, smul_smul]
        refine sub_smul_eq_zero_of ?_
        linear_combination (Real.sqrt (lam.1.occ k : ℝ) : ℂ) *
          (Real.sqrt (lam.1.occ l + 1 : ℝ) : ℂ) * ltCount_erase_insert_of_ne (q := q) hkl hocc
      · simp [hocc]
  · push Not at hvalid
    have hnot : ¬ StrictMono (ordPartInsert l lam.1) := fun hs ↦ by
      have := occ_le_one_of_strictMono hs l; rw [ordPartInsert_occ_self] at this; omega
    rw [cylSectorFromOrd_eq_zero_of_not_strictMono γ hvalid.1 hnot, map_zero, smul_zero, zero_sub]
    rcases eq_or_ne k l with rfl | hkl
    · have hocc : 0 < lam.1.occ k := Nat.pos_of_ne_zero hvalid.2
      have h1 : lam.1.occ k = 1 := le_antisymm (occ_le_one_of_strictMono (lam.2 hvalid.1) k) hocc
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hocc h, map_smul, cylSectorCreate_fromOrd,
        ordPartInsert_ordPartErase hocc, smul_smul, smul_smul, mul_assoc ((-1 : ℂ) ^ q),
        phase_sqrt_erase_insert q hocc, h1, Nat.cast_one, hvalid.1.neg_one_pow, mul_one,
        neg_one_smul, neg_neg]; simp
    · simp only [hkl, ↓reduceIte, zero_smul]
      split_ifs with hocc
      · have hnot2 : ¬ StrictMono (ordPartInsert l (ordPartErase k lam.1)) := fun hs ↦ by
          have := occ_le_one_of_strictMono hs l
          rw [ordPartInsert_occ_self, ordPartErase_occ_ne hocc hkl.symm] at this; omega
        rw [map_smul, cylSectorCreate_fromOrd,
          cylSectorFromOrd_eq_zero_of_not_strictMono γ hvalid.1 hnot2]; simp
      · simp

theorem cylAnnihil_cylCreate_comm (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (k l : ℕ)
    (x : CylFockCore q γ) :
    cylAnnihil q γ k (cylCreate q γ l x) - (-1 : ℂ) ^ q • cylCreate q γ l (cylAnnihil q γ k x) =
      if k = l then x else 0 := by
  obtain ⟨s, hx⟩ := exists_finset_eq_sum_coreOfSector q γ x
  conv_lhs => rw [hx]
  simp only [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  have hsum : ∑ N ∈ s, (cylAnnihil q γ k (cylCreate q γ l (coreOfSector q γ N (x.1 N))) -
        (-1 : ℂ) ^ q • cylCreate q γ l (cylAnnihil q γ k (coreOfSector q γ N (x.1 N)))) =
      ∑ N ∈ s, if k = l then coreOfSector q γ N (x.1 N) else 0 := by
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    cases N with
    | zero =>
      rw [cylCreate_coreOfSector, cylAnnihil_coreOfSector_succ, cylAnnihil_coreOfSector_zero,
        map_zero, smul_zero, sub_zero]
      have h := congrArg (fun T : CylSectorSpace q γ 0 →L[ℂ] CylSectorSpace q γ 0 ↦ T (x.1 0))
        (cylAnnihil_cylCreate_sector_zero q γ k l)
      change cylSectorAnnihil q γ 0 k (cylSectorCreate q γ 0 l (x.1 0)) =
        (if k = l then (1 : ℂ) else 0) • x.1 0 at h
      rw [h]; split_ifs <;> simp
    | succ N =>
      rw [cylCreate_coreOfSector, cylAnnihil_coreOfSector_succ, cylAnnihil_coreOfSector_succ,
        cylCreate_coreOfSector, ← map_smul, ← map_sub]
      have h := congrArg (fun T : CylSectorSpace q γ (N + 1) →L[ℂ] CylSectorSpace q γ (N + 1) ↦
          T (x.1 (N + 1))) (cylAnnihil_cylCreate_sector_succ q γ k l N)
      change cylSectorAnnihil q γ (N + 1) k (cylSectorCreate q γ (N + 1) l (x.1 (N + 1))) -
          (-1 : ℂ) ^ q • cylSectorCreate q γ N l (cylSectorAnnihil q γ N k (x.1 (N + 1))) =
        (if k = l then (1 : ℂ) else 0) • x.1 (N + 1) at h
      rw [h]; split_ifs <;> simp
  rw [hsum]; split_ifs <;> [exact hx.symm; simp]

end FullFockCore

end Papers.arxiv_2601_12165

end
