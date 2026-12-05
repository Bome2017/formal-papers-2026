module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madjid Mirzavaziri, Daniel Yaqubi, "Cyclic
   Latin Eulerian Numbers", arXiv:2609.28808, https://arxiv.org/abs/2609.28808. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2609_28808.CyclicInventory

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# Single-Step Directed Cyclic Difference Inventories

Cyclic-difference permutation reconstruction helper, together with the exact single-step directed
cyclic difference inventory theorem (`thm:single-delta`) evaluating
$D_n((n - 1)\mathbf{e}_\delta)$.

## Main declarations

- **Reconstruction helper**:
  `Papers.arxiv_2609_28808.perm_eq_of_zero_and_cyclicDiff`.
- **Single-step profile enumeration**:
  `Papers.arxiv_2609_28808.singleStepProfile`,
  `Papers.arxiv_2609_28808.singleStepProfile_def`,
  `Papers.arxiv_2609_28808.singleStepProfile_self`,
  `Papers.arxiv_2609_28808.singleStepProfile_of_ne`,
  `Papers.arxiv_2609_28808.sum_singleStepProfile`,
  `Papers.arxiv_2609_28808.directedInventory_singleStepProfile`,
  `Papers.arxiv_2609_28808.directedInventory_singleStepProfile_nat`.

## Source correspondence

`CLEN.tex`, Section 5 (lines 479–489, working on `0`-indexed
`Fin n` and `Fin (n - 1)` for `1`-indexed $\{1, \dots, n\}$ and $\{1, \dots, n - 1\}$ in the
paper):
- Theorem `\label{thm:single-delta}` (lines 481–489):
  `Papers.arxiv_2609_28808.singleStepProfile`,
  `Papers.arxiv_2609_28808.sum_singleStepProfile`,
  `Papers.arxiv_2609_28808.directedInventory_singleStepProfile`,
  `Papers.arxiv_2609_28808.directedInventory_singleStepProfile_nat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28808

open LatinSquare

open scoped Papers.arxiv_2609_28808

/-! ### Permutation reconstruction helpers -/

section Helpers

private lemma eq_of_zmod_eq_of_lt {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

/-- A permutation on `Fin n` (`1 ≤ n`) is uniquely determined by its initial value `π ⟨0, hn⟩`
and its sequence of successive directed cyclic differences `cyclicDiff π`. -/
theorem perm_eq_of_zero_and_cyclicDiff {n : ℕ} (hn : 1 ≤ n)
    {π₁ π₂ : Equiv.Perm (Fin n)} (h0 : π₁ ⟨0, hn⟩ = π₂ ⟨0, hn⟩)
    (hdiff : ∀ j : Fin (n - 1), cyclicDiff π₁ j = cyclicDiff π₂ j) : π₁ = π₂ := by
  have hcast : ∀ k : ℕ, ∀ hk : k < n,
      ((π₁ ⟨k, hk⟩).val : ZMod n) = ((π₂ ⟨k, hk⟩).val : ZMod n) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [congrArg Fin.val h0]
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      let j : Fin (n - 1) := ⟨k, by omega⟩
      have h1 := cast_cyclicDiff_zmod π₁ j
      have h2 := cast_cyclicDiff_zmod π₂ j
      have hd : ((cyclicDiff π₁ j : ℕ) : ZMod n) = ((cyclicDiff π₂ j : ℕ) : ZMod n) := by
        rw [hdiff j]
      have hsub : ((π₁ ⟨k + 1, hk⟩).val : ZMod n) - ((π₁ ⟨k, hk'⟩).val : ZMod n) =
          ((π₂ ⟨k + 1, hk⟩).val : ZMod n) - ((π₂ ⟨k, hk'⟩).val : ZMod n) :=
        h1.symm.trans (hd.trans h2)
      rw [ih hk'] at hsub
      exact sub_left_inj.mp hsub
  ext i
  exact eq_of_zmod_eq_of_lt (π₁ i).isLt (π₂ i).isLt (hcast i.val i.isLt)

end Helpers

/-! ### Single-step profile enumeration -/

section SingleStep

/-- The single-step multiplicity profile `(n - 1) e_δ` supported at `δ : Fin (n - 1)`,
recording `n - 1` transitions of directed step size `δ.val + 1` and `0` elsewhere. -/
@[expose] def singleStepProfile (n : ℕ) (δ : Fin (n - 1)) : Fin (n - 1) → ℕ :=
  fun i ↦ if i = δ then n - 1 else 0

/-- Definitional unfolding of `singleStepProfile`. -/
lemma singleStepProfile_def (n : ℕ) (δ : Fin (n - 1)) :
    singleStepProfile n δ = fun i ↦ if i = δ then n - 1 else 0 := by rfl

/-- Evaluating `singleStepProfile n δ` at its support index `δ` yields `n - 1`. -/
@[simp, grind =]
lemma singleStepProfile_self (n : ℕ) (δ : Fin (n - 1)) :
    singleStepProfile n δ δ = n - 1 := by
  simp [singleStepProfile_def]

/-- Evaluating `singleStepProfile n δ` away from `δ` yields `0`. -/
@[simp, grind =]
lemma singleStepProfile_of_ne (n : ℕ) {δ i : Fin (n - 1)} (hi : i ≠ δ) :
    singleStepProfile n δ i = 0 := by
  simp [singleStepProfile_def, hi]

/-- The entries of `singleStepProfile n δ` sum to `n - 1`. -/
@[simp]
theorem sum_singleStepProfile (n : ℕ) (δ : Fin (n - 1)) :
    ∑ i : Fin (n - 1), singleStepProfile n δ i = n - 1 := by
  simp [singleStepProfile_def]

private lemma cyclicDiffProfile_eq_singleStepProfile_iff {n : ℕ} (δ : Fin (n - 1))
    (π : Equiv.Perm (Fin n)) :
    cyclicDiffProfile π = singleStepProfile n δ ↔
      ∀ j : Fin (n - 1), cyclicDiff π j = δ.val + 1 := by
  constructor
  · intro hprof j
    have hc : cyclicDiffProfile π δ = n - 1 := by rw [hprof, singleStepProfile_self]
    rw [cyclicDiffProfile_def] at hc
    have huniv :
        (Finset.univ.filter fun k : Fin (n - 1) ↦ cyclicDiff π k = δ.val + 1) = Finset.univ :=
      Finset.eq_univ_of_card _ (hc.trans (Fintype.card_fin (n - 1)).symm)
    have hj : j ∈ Finset.univ.filter fun k : Fin (n - 1) ↦ cyclicDiff π k = δ.val + 1 := by
      rw [huniv]; exact Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  · intro hall
    ext i
    rw [cyclicDiffProfile_def]
    by_cases hi : i = δ
    · subst hi
      rw [singleStepProfile_self]
      have huniv :
          (Finset.univ.filter fun k : Fin (n - 1) ↦ cyclicDiff π k = i.val + 1) =
            Finset.univ := by
        ext k; simp [hall k]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · rw [singleStepProfile_of_ne n hi]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hk
      rw [hall k] at hk
      exact hi (Fin.ext (by omega))

private lemma zmod_eq_of_forall_cyclicDiff_eq {n : ℕ} (hn : 2 ≤ n) (δ : Fin (n - 1))
    {π : Equiv.Perm (Fin n)} (hall : ∀ j : Fin (n - 1), cyclicDiff π j = δ.val + 1) :
    ∀ i : Fin n,
      ((π i).val : ZMod n) =
        ((π ⟨0, by omega⟩).val : ZMod n) + (i.val : ZMod n) * ((δ.val + 1 : ℕ) : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  have hnat : ∀ k : ℕ, ∀ hk : k < n,
      ((π ⟨k, hk⟩).val : ZMod n) =
        ((π ⟨0, by omega⟩).val : ZMod n) + (k : ZMod n) * ((δ.val + 1 : ℕ) : ZMod n) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      let j : Fin (n - 1) := ⟨k, by omega⟩
      have hstep := cast_cyclicDiff_zmod π j
      rw [hall j] at hstep
      have hsucc : ((π ⟨k + 1, hk⟩).val : ZMod n) =
          ((π ⟨k, hk'⟩).val : ZMod n) + ((δ.val + 1 : ℕ) : ZMod n) := by
        calc
          ((π ⟨k + 1, hk⟩).val : ZMod n) =
              ((π ⟨k, hk'⟩).val : ZMod n) +
                (((π ⟨k + 1, hk⟩).val : ZMod n) - ((π ⟨k, hk'⟩).val : ZMod n)) := by ring
          _ = ((π ⟨k, hk'⟩).val : ZMod n) + ((δ.val + 1 : ℕ) : ZMod n) := by rw [← hstep]
      rw [hsucc, ih hk']
      push_cast
      ring
  intro i
  exact hnat i.val i.isLt

private def singleStepFun (n : ℕ) (δ : Fin (n - 1)) (s i : Fin n) : Fin n :=
  ⟨(s.val + i.val * (δ.val + 1)) % n, Nat.mod_lt _ (by have := δ.isLt; omega)⟩

private lemma singleStepFun_injective {n : ℕ} (δ : Fin (n - 1))
    (hcop : Nat.Coprime (δ.val + 1) n) (s : Fin n) :
    Function.Injective (singleStepFun n δ s) := by
  have hn : 2 ≤ n := by have := δ.isLt; omega
  have : NeZero n := ⟨by omega⟩
  intro i₁ i₂ hEq
  have hval : (s.val + i₁.val * (δ.val + 1)) % n = (s.val + i₂.val * (δ.val + 1)) % n :=
    congrArg Fin.val hEq
  have hz : ((s.val : ZMod n) + (i₁.val : ZMod n) * ((δ.val + 1 : ℕ) : ZMod n)) =
      ((s.val : ZMod n) + (i₂.val : ZMod n) * ((δ.val + 1 : ℕ) : ZMod n)) := by
    have hz' : ((s.val + i₁.val * (δ.val + 1) : ℕ) : ZMod n) =
        ((s.val + i₂.val * (δ.val + 1) : ℕ) : ZMod n) := by
      rw [← ZMod.natCast_mod, hval, ZMod.natCast_mod]
    simpa only [Nat.cast_add, Nat.cast_mul] using hz'
  have hmul : (i₁.val : ZMod n) * ((δ.val + 1 : ℕ) : ZMod n) =
      (i₂.val : ZMod n) * ((δ.val + 1 : ℕ) : ZMod n) := add_left_cancel hz
  have hu : IsUnit ((δ.val + 1 : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  exact Fin.ext (eq_of_zmod_eq_of_lt i₁.isLt i₂.isLt (hu.mul_left_inj.mp hmul))

private noncomputable def singleStepPerm {n : ℕ} (δ : Fin (n - 1))
    (hcop : Nat.Coprime (δ.val + 1) n) (s : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (singleStepFun n δ s)
    (Finite.injective_iff_bijective.mp (singleStepFun_injective δ hcop s))

private lemma singleStepPerm_zero {n : ℕ} (δ : Fin (n - 1))
    (hcop : Nat.Coprime (δ.val + 1) n) (s : Fin n) :
    singleStepPerm δ hcop s ⟨0, by have := δ.isLt; omega⟩ = s := by
  apply Fin.ext
  change (s.val + 0 * (δ.val + 1)) % n = s.val
  simpa using Nat.mod_eq_of_lt s.isLt

private lemma cyclicDiff_singleStepPerm {n : ℕ} (δ : Fin (n - 1))
    (hcop : Nat.Coprime (δ.val + 1) n) (s : Fin n) (j : Fin (n - 1)) :
    cyclicDiff (singleStepPerm δ hcop s) j = δ.val + 1 := by
  have hn : 2 ≤ n := by have := δ.isLt; omega
  have : NeZero n := ⟨by omega⟩
  have hcast := cast_cyclicDiff_zmod (singleStepPerm δ hcop s) j
  have hv0 : ((singleStepPerm δ hcop s ⟨j.val, by omega⟩).val : ZMod n) =
      (s.val : ZMod n) + (j.val : ZMod n) * ((δ.val + 1 : ℕ) : ZMod n) := by
    change (((s.val + j.val * (δ.val + 1)) % n : ℕ) : ZMod n) = _
    rw [ZMod.natCast_mod]
    simp only [Nat.cast_add, Nat.cast_mul]
  have hv1 : ((singleStepPerm δ hcop s ⟨j.val + 1, by omega⟩).val : ZMod n) =
      (s.val : ZMod n) + ((j.val + 1 : ℕ) : ZMod n) * ((δ.val + 1 : ℕ) : ZMod n) := by
    change (((s.val + (j.val + 1) * (δ.val + 1)) % n : ℕ) : ZMod n) = _
    rw [ZMod.natCast_mod]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [hv0, hv1] at hcast
  have hz : ((cyclicDiff (singleStepPerm δ hcop s) j : ℕ) : ZMod n) =
      ((δ.val + 1 : ℕ) : ZMod n) := by
    rw [hcast]
    push_cast
    ring
  have hlt1 : cyclicDiff (singleStepPerm δ hcop s) j < n :=
    lt_of_le_of_lt (cyclicDiff_le_pred _ j) (by omega)
  have hlt2 : δ.val + 1 < n := by have := δ.isLt; omega
  exact eq_of_zmod_eq_of_lt hlt1 hlt2 hz

/-- Single-step profile enumeration: the directed cyclic difference inventory at
`singleStepProfile n δ` equals `n` if `Nat.Coprime (δ.val + 1) n`, and `0` otherwise. -/
theorem directedInventory_singleStepProfile (n : ℕ) (δ : Fin (n - 1)) :
    directedInventory n (singleStepProfile n δ) =
      if Nat.Coprime (δ.val + 1) n then n else 0 := by
  have hn : 2 ≤ n := by have := δ.isLt; omega
  have : NeZero n := ⟨by omega⟩
  classical
  split_ifs with hcop
  · rw [directedInventory_def]
    refine Finset.card_eq_of_bijective
      (fun k hk ↦ singleStepPerm δ hcop ⟨k, hk⟩) ?_ ?_ ?_
    · intro π hπ
      have hprof : cyclicDiffProfile π = singleStepProfile n δ := (Finset.mem_filter.mp hπ).2
      have hall := (cyclicDiffProfile_eq_singleStepProfile_iff δ π).mp hprof
      refine ⟨(π ⟨0, by omega⟩).val, (π ⟨0, by omega⟩).isLt, ?_⟩
      refine perm_eq_of_zero_and_cyclicDiff (by omega) (singleStepPerm_zero δ hcop _) fun j ↦ ?_
      rw [cyclicDiff_singleStepPerm δ hcop _ j, hall j]
    · intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (cyclicDiffProfile_eq_singleStepProfile_iff δ _).mpr
        (cyclicDiff_singleStepPerm δ hcop ⟨k, hk⟩)
    · intro k₁ k₂ hk₁ hk₂ hEq
      have h0 := congrArg (fun π : Equiv.Perm (Fin n) ↦ π ⟨0, by omega⟩) hEq
      rw [singleStepPerm_zero, singleStepPerm_zero] at h0
      exact congrArg Fin.val h0
  · rw [directedInventory_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hprof
    have hall := (cyclicDiffProfile_eq_singleStepProfile_iff δ π).mp hprof
    let g := Nat.gcd (δ.val + 1) n
    have hg_ne : g ≠ 1 := hcop
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n (Nat.succ_pos _)
    have hg_dvd_d : g ∣ δ.val + 1 := Nat.gcd_dvd_left _ _
    have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right _ _
    have hg_le : g ≤ δ.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hg_dvd_d
    have hd_lt : δ.val + 1 < n := by have := δ.isLt; omega
    have hg_lt_n : g < n := lt_of_le_of_lt hg_le hd_lt
    let k := n / g
    have hk_pos : 0 < k := Nat.div_pos hg_lt_n.le hg_pos
    have hk_lt : k < n := Nat.div_lt_self (by omega) (by omega : 1 < g)
    have hmul_dvd : n ∣ k * (δ.val + 1) := by
      rcases hg_dvd_d with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      calc
        k * (δ.val + 1) = (n / g) * (g * c) := by rw [hc]
        _ = ((n / g) * g) * c := by ring
        _ = n * c := by rw [Nat.div_mul_cancel hg_dvd_n]
    have hz : ((π ⟨k, hk_lt⟩).val : ZMod n) = ((π ⟨0, by omega⟩).val : ZMod n) := by
      rw [zmod_eq_of_forall_cyclicDiff_eq hn δ hall ⟨k, hk_lt⟩]
      have hzero : (k : ZMod n) * ((δ.val + 1 : ℕ) : ZMod n) = 0 := by
        rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        exact hmul_dvd
      rw [hzero, add_zero]
    have hpi : π ⟨k, hk_lt⟩ = π ⟨0, by omega⟩ :=
      Fin.ext (eq_of_zmod_eq_of_lt (π ⟨k, hk_lt⟩).isLt (π ⟨0, by omega⟩).isLt hz)
    have hidx := congrArg Fin.val (π.injective hpi)
    dsimp at hidx
    omega

/-- Natural-number indexed version of single-step profile enumeration for `1 ≤ δ ≤ n - 1`. -/
theorem directedInventory_singleStepProfile_nat {n δ : ℕ} (hδ₁ : 1 ≤ δ) (hδ₂ : δ ≤ n - 1) :
    directedInventory n (singleStepProfile n ⟨δ - 1, by omega⟩) =
      if Nat.Coprime δ n then n else 0 := by
  simpa [Nat.sub_add_cancel hδ₁] using directedInventory_singleStepProfile n ⟨δ - 1, by omega⟩

end SingleStep

end Papers.arxiv_2609_28808
