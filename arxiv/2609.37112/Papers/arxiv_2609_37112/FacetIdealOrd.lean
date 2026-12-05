module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Huo, Guangjun Zhu, Jiaxin Li, "The
   $\mathrm{v}$-number of powers of ideals associated with chessboard complexes",
   arXiv:2609.37112 (v1), https://arxiv.org/abs/2609.37112. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37112.FacetIdealOrdSquare
public import Papers.arxiv_2609_37112.FacetIdealSymb

import Mathlib.Tactic

/-!
# Ordinary Powers of Rectangular Chessboard Facet Ideals

This module establishes the exact `v`-number formulas for ordinary powers
`chessboardFacetIdeal k m n ^ t` in the rectangular regimes (`2 * m - 1 ≤ n` with `2 ≤ t`, and
`m < n` with `m ≤ t`) and assembles the unified asymptotic formula across all regimes over any
field `k` under standard Lean axioms.

## Main declarations

- `vNumber_chessboardFacetIdeal_pow_ge_two_mul`: exact formula
  `vNumber (chessboardFacetIdeal k m n ^ t) = m * t - 1` for `2 ≤ m`, `2 * m - 1 ≤ n`, and `2 ≤ t`.
- `vNumber_chessboardFacetIdeal_pow_lt_two_mul`: exact formula
  `vNumber (chessboardFacetIdeal k m n ^ t) = m * t - 1` for `2 ≤ m`, `m < n`, and `m ≤ t`
  (generalizing the `m < n ≤ 2 * m - 2` hypothesis of `arXiv:2609.37112v1` to all `m < n`).
- `vNumber_chessboardFacetIdeal_pow`: unified asymptotic formula across all four parameter regimes
  (`m = 1` with `1 ≤ t`; `2 ≤ m < n ≤ 2 * m - 2` with `m ≤ t`; `2 * m - 1 ≤ n` with `2 ≤ t`; and
  `2 ≤ m = n` with `m - 1 ≤ t`).
- `vNumber_chessboardFacetIdeal_pow_rat_examples`: concrete non-vacuity evaluations over `ℚ` across
  all four regimes (`Δ_{1,2}`, `Δ_{3,4}`, `Δ_{2,3}`, and `Δ_{3,3}`).

## Source correspondence

Formalizes Theorem `\ref{2m-1}`, Theorem `\ref{n>m}`, and
Introduction Theorem 6 of `arXiv:2609.37112v1`
(`vnumberchessboard.tex`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37112

open MvPolynomial

section RectangularOrdinaryPowers

private lemma finsupp_finset_sum_apply {α ι R : Type*} [AddCommMonoid R]
    (s : Finset ι) (f : ι → α →₀ R) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, ih, Finset.sum_insert hi]

/-- Exact `v`-number of ordinary powers of `chessboardFacetIdeal k m n` when `2 ≤ m`,
`2 * m - 1 ≤ n`, and `2 ≤ t`: `vNumber (chessboardFacetIdeal k m n ^ t) = m * t - 1`. -/
theorem vNumber_chessboardFacetIdeal_pow_ge_two_mul {k : Type*} [Field k] {m n t : ℕ}
    (hm : 2 ≤ m) (hn : 2 * m - 1 ≤ n) (ht : 2 ≤ t) :
    vNumber (chessboardFacetIdeal k m n ^ t) = m * t - 1 := by
  classical
  refine le_antisymm ?_ (lowbound_chessboardFacetIdeal_pow (by omega))
  let r₀ : Fin m := ⟨0, by omega⟩
  let P₀ : Ideal (MvPolynomial (Fin m × Fin n) k) :=
    coordVarIdeal k ((({r₀} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) :
      Finset (Fin m × Fin n)) : Set (Fin m × Fin n))
  have hP₀_ass : P₀ ∈ (chessboardFacetIdeal k m n).associatedPrimes :=
    (mem_associatedPrimes_chessboardFacetIdeal_iff (by omega)).mpr
      ⟨{r₀}, Finset.univ, by simp [Nat.add_comm], rfl⟩
  let g_row : Fin m → (Fin m × Fin n) →₀ ℕ := fun i ↦
    if hi : 1 ≤ i.val then
      Finsupp.single (i, ⟨2 * i.val - 1, by have := i.isLt; omega⟩) (t - 1) +
        Finsupp.single (i, ⟨2 * i.val, by have := i.isLt; omega⟩) 1
    else 0
  let s : (Fin m × Fin n) →₀ ℕ :=
    Finsupp.single (r₀, ⟨0, by omega⟩) (t - 1) + ∑ i ∈ Finset.univ.erase r₀, g_row i
  have hg_apply (i r : Fin m) (c : Fin n) :
      g_row i (r, c) = if i = r ∧ 1 ≤ i.val then
        (if c.val = 2 * i.val - 1 then t - 1 else 0) + (if c.val = 2 * i.val then 1 else 0)
      else 0 := by
    dsimp only [g_row]
    by_cases h : i = r ∧ 1 ≤ i.val
    · rcases h with ⟨rfl, hi1⟩
      rw [ite_eq_left ⟨rfl, hi1⟩, dite_eq_left hi1, Finsupp.add_apply, Finsupp.single_apply,
        Finsupp.single_apply]
      have hlt := i.isLt
      congr 1
      · by_cases hc : c.val = 2 * i.val - 1
        · have heq : (i, (⟨2 * i.val - 1, by omega⟩ : Fin n)) = (i, c) :=
            Prod.ext rfl (Fin.ext hc.symm)
          rw [ite_eq_left hc, heq, ite_eq_left rfl]
        · have hne : (i, (⟨2 * i.val - 1, by omega⟩ : Fin n)) ≠ (i, c) := fun h' ↦
            hc (congrArg Fin.val (congrArg Prod.snd h')).symm
          rw [ite_eq_right hc, ite_eq_right hne]
      · by_cases hc : c.val = 2 * i.val
        · have heq : (i, (⟨2 * i.val, by omega⟩ : Fin n)) = (i, c) :=
            Prod.ext rfl (Fin.ext hc.symm)
          rw [ite_eq_left hc, heq, ite_eq_left rfl]
        · have hne : (i, (⟨2 * i.val, by omega⟩ : Fin n)) ≠ (i, c) := fun h' ↦
            hc (congrArg Fin.val (congrArg Prod.snd h')).symm
          rw [ite_eq_right hc, ite_eq_right hne]
    · rw [ite_eq_right h]
      by_cases hi1 : 1 ≤ i.val
      · have hir : i ≠ r := fun heq ↦ h ⟨heq, hi1⟩
        rw [dite_eq_left hi1, Finsupp.add_apply,
          Finsupp.single_eq_of_ne (fun h' ↦ hir (congrArg Prod.fst h').symm),
          Finsupp.single_eq_of_ne (fun h' ↦ hir (congrArg Prod.fst h').symm), add_zero]
      · rw [dite_eq_right hi1]; rfl
  have hs_apply (r : Fin m) (c : Fin n) :
      s (r, c) = (if r = r₀ ∧ c.val = 0 then t - 1 else 0) +
        (if 1 ≤ r.val then
          (if c.val = 2 * r.val - 1 then t - 1 else 0) + (if c.val = 2 * r.val then 1 else 0)
        else 0) := by
    dsimp only [s]
    rw [Finsupp.add_apply, finsupp_finset_sum_apply, Finsupp.single_apply]
    congr 1
    · by_cases h : r = r₀ ∧ c.val = 0
      · rcases h with ⟨rfl, hc0⟩
        have heq : (r₀, (⟨0, by omega⟩ : Fin n)) = (r₀, c) := Prod.ext rfl (Fin.ext hc0.symm)
        rw [ite_eq_left heq, ite_eq_left (⟨rfl, hc0⟩ : r₀ = r₀ ∧ c.val = 0)]
      · rw [ite_eq_right h, ite_eq_right fun h' ↦
          h ⟨(congrArg Prod.fst h').symm, (congrArg Fin.val (congrArg Prod.snd h')).symm⟩]
    · by_cases hr1 : 1 ≤ r.val
      · have hr_mem : r ∈ Finset.univ.erase r₀ := Finset.mem_erase.mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [r₀] at this; omega, Finset.mem_univ _⟩
        rw [ite_eq_left hr1, Finset.sum_eq_single r]
        · have hrr : r = r ∧ 1 ≤ r.val := ⟨rfl, hr1⟩
          rw [hg_apply, ite_eq_left hrr]
        · intro i _ hir
          rw [hg_apply, ite_eq_right fun h ↦ hir h.1]
        · exact fun hnot ↦ False.elim (hnot hr_mem)
      · rw [ite_eq_right hr1]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hfalse : ¬ (i = r ∧ 1 ≤ i.val) := fun h ↦ hr1 (h.1 ▸ h.2)
        rw [hg_apply, ite_eq_right hfalse]
  have hs_deg : s.sum (fun _ e ↦ e) = m * t - 1 := by
    have hsum_row (r : Fin m) : ∑ c : Fin n, s (r, c) = if r = r₀ then t - 1 else t := by
      simp_rw [hs_apply]
      by_cases hr0 : r = r₀
      · subst hr0
        have hr1 : ¬ (1 ≤ r₀.val) := by dsimp [r₀]; omega
        rw [ite_eq_left rfl]
        simp_rw [ite_eq_right hr1, add_zero]
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)
          (fun c _ hc ↦ ite_eq_right fun h ↦ hc (Fin.ext h.2))
          (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
        simp
      · have hr1 : 1 ≤ r.val := Nat.one_le_iff_ne_zero.mpr fun h ↦ hr0 (Fin.ext h)
        rw [ite_eq_right hr0]
        have hterm (c : Fin n) :
            (if r = r₀ ∧ c.val = 0 then t - 1 else 0) +
              (if 1 ≤ r.val then
                (if c.val = 2 * r.val - 1 then t - 1 else 0) +
                  (if c.val = 2 * r.val then 1 else 0) else 0) =
              (if c.val = 2 * r.val - 1 then t - 1 else 0) +
                (if c.val = 2 * r.val then 1 else 0) := by
          rw [ite_eq_right fun h ↦ hr0 h.1, ite_eq_left hr1, zero_add]
        rw [Finset.sum_congr rfl fun c _ ↦ hterm c, Finset.sum_add_distrib]
        have hlt := r.isLt
        have h1 : ∑ c : Fin n, (if c.val = 2 * r.val - 1 then t - 1 else 0) = t - 1 := by
          rw [Finset.sum_eq_single (⟨2 * r.val - 1, by omega⟩ : Fin n)
            (fun c _ hc ↦ ite_eq_right fun h ↦ hc (Fin.ext h))
            (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
          simp
        have h2 : ∑ c : Fin n, (if c.val = 2 * r.val then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single (⟨2 * r.val, by omega⟩ : Fin n)
            (fun c _ hc ↦ ite_eq_right fun h ↦ hc (Fin.ext h))
            (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
          simp
        rw [h1, h2]
        omega
    rw [← coordVarDeg_univ s, coordVarDeg_eq_sum_fintype, Fintype.sum_prod_type]
    have htot : (∑ x : Fin m, ∑ y : Fin n, if (x, y) ∈ (Set.univ : Set (Fin m × Fin n)) then
        s (x, y) else 0) = ∑ r : Fin m, if r = r₀ then t - 1 else t := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simpa using hsum_row r
    rw [htot, ← Finset.add_sum_erase Finset.univ (fun r ↦ if r = r₀ then t - 1 else t)
        (Finset.mem_univ r₀), ite_eq_left rfl]
    have hrest : ∑ r ∈ Finset.univ.erase r₀, (if r = r₀ then t - 1 else t) = (m - 1) * t := by
      rw [Finset.sum_congr rfl fun r hr ↦ ite_eq_right (Finset.mem_erase.mp hr).1,
        Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [hrest]
    have hm1 : m = (m - 1) + 1 := by omega
    calc
      (t - 1) + (m - 1) * t = t + (m - 1) * t - 1 := by omega
      _ = ((m - 1) + 1) * t - 1 := by ring_nf
      _ = m * t - 1 := by rw [← hm1]
  have hdeg_P₀ : coordVarDeg ((({r₀} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) :
      Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) s = t - 1 := by
    rw [coordVarDeg_product, Finset.sum_singleton]
    have hr1 : ¬ (1 ≤ r₀.val) := by dsimp [r₀]; omega
    simp_rw [hs_apply, ite_eq_right hr1, add_zero]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)
      (fun c _ hc ↦ ite_eq_right fun h ↦ hc (Fin.ext h.2))
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
    simp
  have hP₀_le : P₀ ≤ (chessboardFacetIdeal k m n ^ t).colon
      ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin n) k)) := by
    dsimp only [P₀]
    rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨⟨r, α⟩, hrα, rfl⟩
    obtain ⟨hr0, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hrα)
    rw [Finset.mem_singleton] at hr0
    subst hr0
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
      one_mul]
    refine (monomial_mem_chessboardFacetIdeal_pow_iff (by omega) _).mpr ?_
    let c₀ : Fin n := ⟨0, by omega⟩
    let q_even : Fin m ↪ Fin n :=
      ⟨fun i ↦ if i.val = 0 then c₀ else ⟨2 * i.val - 1, by have := i.isLt; omega⟩, by
        intro a b heq
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
        · exact Fin.ext (ha.trans hb.symm)
        · dsimp only at heq
          rw [ite_eq_left ha, ite_eq_right hb] at heq
          have := b.isLt; have hv := congrArg Fin.val heq; dsimp [c₀] at hv
          have hbnz : 1 ≤ b.val := Nat.one_le_iff_ne_zero.mpr hb
          exfalso; omega
        · dsimp only at heq
          rw [ite_eq_right ha, ite_eq_left hb] at heq
          have := a.isLt; have hv := congrArg Fin.val heq; dsimp [c₀] at hv
          have hanz : 1 ≤ a.val := Nat.one_le_iff_ne_zero.mpr ha
          exfalso; omega
        · dsimp only at heq
          rw [ite_eq_right ha, ite_eq_right hb] at heq
          have hv := congrArg Fin.val heq; dsimp only at hv
          have hanz : 1 ≤ a.val := Nat.one_le_iff_ne_zero.mpr ha
          have hbnz : 1 ≤ b.val := Nat.one_le_iff_ne_zero.mpr hb
          exact Fin.ext (by omega)⟩
    have hcheck (q_left q_right : Fin m ↪ Fin n)
        (hl0 : q_left r₀ = α) (hr0 : q_right r₀ = c₀)
        (h_alt : ∀ a : Fin m, a ≠ r₀ →
          ((q_left a).val = 2 * a.val - 1 ∧ (q_right a).val = 2 * a.val) ∨
          ((q_left a).val = 2 * a.val ∧ (q_right a).val = 2 * a.val - 1)) :
        (∑ u : Fin t, ∑ i : Fin m, Finsupp.single (i, (fun u ↦
          if u.val = 0 then q_left else if u.val = 1 then q_right else q_even) u i) 1) ≤
          Finsupp.single (r₀, α) 1 + s := by
      let qs : Fin t → Fin m ↪ Fin n := fun u ↦
        if u.val = 0 then q_left else if u.val = 1 then q_right else q_even
      rintro ⟨a, b⟩
      change (∑ u : Fin t, ∑ i : Fin m, Finsupp.single (i, qs u i) 1) (a, b) ≤ _
      rw [finsupp_finset_sum_apply]
      have hterm (u : Fin t) :
          (∑ i : Fin m, Finsupp.single (i, qs u i) 1) (a, b) = if qs u a = b then 1 else 0 := by
        rw [finsupp_finset_sum_apply]
        rw [Finset.sum_eq_single a
          (fun i _ hia ↦ Finsupp.single_eq_of_ne fun h ↦ hia (congrArg Prod.fst h).symm)
          (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
        by_cases h : qs u a = b
        · have heq : (a, qs u a) = (a, b) := Prod.ext rfl h
          rw [ite_eq_left h, heq, Finsupp.single_eq_same]
        · rw [ite_eq_right h, Finsupp.single_eq_of_ne fun h' ↦ h (congrArg Prod.snd h').symm]
      simp_rw [hterm]
      rw [Finsupp.add_apply, Finsupp.single_apply, hs_apply]
      have hsing : (if (r₀, α) = (a, b) then 1 else 0) = if a = r₀ ∧ b = α then 1 else 0 := by
        by_cases h : a = r₀ ∧ b = α
        · rcases h with ⟨rfl, rfl⟩; simp
        · rw [ite_eq_right h, ite_eq_right fun h' ↦
            h ⟨(congrArg Prod.fst h').symm, (congrArg Prod.snd h').symm⟩]
      rw [hsing]
      let u₀ : Fin t := ⟨0, by omega⟩
      let u₁ : Fin t := ⟨1, by omega⟩
      have hu01 : u₀ ≠ u₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [u₀, u₁] at this; omega
      have hu1_mem : u₁ ∈ Finset.univ.erase u₀ :=
        Finset.mem_erase.mpr ⟨hu01.symm, Finset.mem_univ _⟩
      have hsplit : ∑ u : Fin t, (if qs u a = b then 1 else 0) =
          (if qs u₀ a = b then 1 else 0) + (if qs u₁ a = b then 1 else 0) +
            ∑ u ∈ (Finset.univ.erase u₀).erase u₁, (if qs u a = b then 1 else 0) := by
        rw [← Finset.add_sum_erase Finset.univ (fun u ↦ if qs u a = b then 1 else 0)
            (Finset.mem_univ u₀),
          ← Finset.add_sum_erase (Finset.univ.erase u₀) (fun u ↦ if qs u a = b then 1 else 0)
            hu1_mem]
        ring
      have htail_val : ∑ u ∈ (Finset.univ.erase u₀).erase u₁, (if qs u a = b then 1 else 0) =
          (t - 2) * if q_even a = b then 1 else 0 := by
        have hcongr : ∀ u ∈ (Finset.univ.erase u₀).erase u₁,
            (if qs u a = b then 1 else 0) = if q_even a = b then 1 else 0 := fun u hu ↦ by
          have hv0 : u.val ≠ 0 :=
            fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 (Fin.ext h)
          have hv1 : u.val ≠ 1 := fun h ↦ (Finset.mem_erase.mp hu).1 (Fin.ext h)
          have hqs_u : qs u = q_even := by dsimp [qs]; rw [ite_eq_right hv0, ite_eq_right hv1]
          simp [hqs_u]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul,
          Finset.card_erase_of_mem hu1_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, show t - 1 - 1 = t - 2 by omega]
      rw [hsplit, htail_val]
      have hq0 : qs u₀ = q_left := rfl
      have hq1 : qs u₁ = q_right := rfl
      rw [hq0, hq1]
      by_cases ha0 : a = r₀
      · subst ha0
        have ha1 : ¬ (1 ≤ r₀.val) := by dsimp [r₀]; omega
        have hqe : q_even r₀ = c₀ := rfl
        rw [hl0, hr0, hqe]
        simp only [ha1, ↓reduceIte, add_zero, true_and]
        have hc₀_iff : (c₀ = b) ↔ b.val = 0 :=
          ⟨fun h ↦ h ▸ rfl, fun h ↦ Fin.ext (by dsimp [c₀]; exact h.symm)⟩
        by_cases hb0 : b.val = 0 <;> by_cases hbα : α = b
        · subst hbα
          have hcb : c₀ = α := hc₀_iff.mpr hb0
          simp only [hb0, hcb, ↓reduceIte]; omega
        · have hcb : c₀ = b := hc₀_iff.mpr hb0
          have hba : b ≠ α := Ne.symm hbα
          simp only [hb0, hbα, hcb, hba, ↓reduceIte]; omega
        · subst hbα
          have hcb : c₀ ≠ α := fun h ↦ hb0 (hc₀_iff.mp h)
          simp only [hb0, hcb, ↓reduceIte]; omega
        · have hcb : c₀ ≠ b := fun h ↦ hb0 (hc₀_iff.mp h)
          have hba : b ≠ α := Ne.symm hbα
          simp only [hb0, hbα, hcb, hba, ↓reduceIte]; omega
      · have ha1 : 1 ≤ a.val := Nat.one_le_iff_ne_zero.mpr fun h ↦ ha0 (Fin.ext h)
        have ha_nz : a.val ≠ 0 := by omega
        have hlt := a.isLt
        simp only [ha0, false_and, ↓reduceIte, zero_add, ha1]
        have hqe : q_even a = ⟨2 * a.val - 1, by omega⟩ := by
          change (if a.val = 0 then c₀ else ⟨2 * a.val - 1, by omega⟩) = _
          exact ite_eq_right ha_nz
        rw [hqe]
        let c₁ : Fin n := ⟨2 * a.val - 1, by omega⟩
        let c₂ : Fin n := ⟨2 * a.val, by omega⟩
        have hc12 : c₁ ≠ c₂ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [c₁, c₂] at hv; omega
        have hc1_iff : (c₁ = b) ↔ b.val = 2 * a.val - 1 :=
          ⟨fun h ↦ h ▸ rfl, fun h ↦ Fin.ext h.symm⟩
        have hc2_iff : (c₂ = b) ↔ b.val = 2 * a.val :=
          ⟨fun h ↦ h ▸ rfl, fun h ↦ Fin.ext h.symm⟩
        rcases h_alt a ha0 with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · have hql : q_left a = c₁ := Fin.ext hl
          have hqr : q_right a = c₂ := Fin.ext hr
          change (if q_left a = b then 1 else 0) + (if q_right a = b then 1 else 0) +
              (t - 2) * (if c₁ = b then 1 else 0) ≤
            (if b.val = 2 * a.val - 1 then t - 1 else 0) + (if b.val = 2 * a.val then 1 else 0)
          rw [hql, hqr]
          by_cases hb1 : c₁ = b
          · have hb2 : c₂ ≠ b := fun h ↦ hc12 (hb1.trans h.symm)
            have hv1 : b.val = 2 * a.val - 1 := hc1_iff.mp hb1
            simp only [hb1, hb2, hv1, ↓reduceIte]; omega
          · by_cases hb2 : c₂ = b
            · have hv2 : b.val = 2 * a.val := hc2_iff.mp hb2
              simp only [hb1, hb2, hv2, ↓reduceIte]; omega
            · have hv1 : b.val ≠ 2 * a.val - 1 := fun h ↦ hb1 (hc1_iff.mpr h)
              have hv2 : b.val ≠ 2 * a.val := fun h ↦ hb2 (hc2_iff.mpr h)
              simp only [hb1, hb2, hv1, hv2, ↓reduceIte]; omega
        · have hql : q_left a = c₂ := Fin.ext hl
          have hqr : q_right a = c₁ := Fin.ext hr
          change (if q_left a = b then 1 else 0) + (if q_right a = b then 1 else 0) +
              (t - 2) * (if c₁ = b then 1 else 0) ≤
            (if b.val = 2 * a.val - 1 then t - 1 else 0) + (if b.val = 2 * a.val then 1 else 0)
          rw [hql, hqr]
          by_cases hb1 : c₁ = b
          · have hb2 : c₂ ≠ b := fun h ↦ hc12 (hb1.trans h.symm)
            have hv1 : b.val = 2 * a.val - 1 := hc1_iff.mp hb1
            simp only [hb1, hb2, hv1, ↓reduceIte]; omega
          · by_cases hb2 : c₂ = b
            · have hv2 : b.val = 2 * a.val := hc2_iff.mp hb2
              simp only [hb1, hb2, hv2, ↓reduceIte]; omega
            · have hv1 : b.val ≠ 2 * a.val - 1 := fun h ↦ hb1 (hc1_iff.mpr h)
              have hv2 : b.val ≠ 2 * a.val := fun h ↦ hb2 (hc2_iff.mpr h)
              simp only [hb1, hb2, hv1, hv2, ↓reduceIte]; omega
    by_cases hα0 : α.val = 0
    · let q_left : Fin m ↪ Fin n :=
        ⟨fun i ↦ if i.val = 0 then α else ⟨2 * i.val, by have := i.isLt; omega⟩, by
          intro a b heq
          dsimp only at heq
          by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
          · exact Fin.ext (ha.trans hb.symm)
          · rw [ite_eq_left ha, ite_eq_right hb] at heq
            have := b.isLt; have hv := congrArg Fin.val heq; dsimp only at hv
            have hbnz : 1 ≤ b.val := Nat.one_le_iff_ne_zero.mpr hb
            exfalso; omega
          · rw [ite_eq_right ha, ite_eq_left hb] at heq
            have := a.isLt; have hv := congrArg Fin.val heq; dsimp only at hv
            have hanz : 1 ≤ a.val := Nat.one_le_iff_ne_zero.mpr ha
            exfalso; omega
          · rw [ite_eq_right ha, ite_eq_right hb] at heq
            have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)⟩
      let q_right : Fin m ↪ Fin n := q_even
      refine ⟨_, hcheck q_left q_right rfl rfl fun a ha0 ↦ ?_⟩
      have hanz : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
      right
      refine ⟨?_, ?_⟩
      · change (if a.val = 0 then α else ⟨2 * a.val, _⟩ : Fin n).val = 2 * a.val
        rw [ite_eq_right hanz]
      · change (if a.val = 0 then c₀ else ⟨2 * a.val - 1, _⟩ : Fin n).val = 2 * a.val - 1
        rw [ite_eq_right hanz]
    · by_cases hα_mid : α.val ≤ 2 * m - 2
      · by_cases heven : Even α.val
        · let q_left : Fin m ↪ Fin n :=
            ⟨fun i ↦ if i.val = 0 then α else ⟨2 * i.val - 1, by have := i.isLt; omega⟩, by
              intro a b heq
              dsimp only at heq
              by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
              · exact Fin.ext (ha.trans hb.symm)
              · rw [ite_eq_left ha, ite_eq_right hb] at heq
                have := b.isLt; have hv := congrArg Fin.val heq; dsimp only at hv
                rcases heven with ⟨k, hk⟩
                have hbnz : 1 ≤ b.val := Nat.one_le_iff_ne_zero.mpr hb
                exfalso; omega
              · rw [ite_eq_right ha, ite_eq_left hb] at heq
                have := a.isLt; have hv := congrArg Fin.val heq; dsimp only at hv
                rcases heven with ⟨k, hk⟩
                have hanz : 1 ≤ a.val := Nat.one_le_iff_ne_zero.mpr ha
                exfalso; omega
              · rw [ite_eq_right ha, ite_eq_right hb] at heq
                have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)⟩
          let q_right : Fin m ↪ Fin n :=
            ⟨fun i ↦ if i.val = 0 then c₀ else ⟨2 * i.val, by have := i.isLt; omega⟩, by
              intro a b heq
              dsimp only at heq
              by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
              · exact Fin.ext (ha.trans hb.symm)
              · rw [ite_eq_left ha, ite_eq_right hb] at heq
                have := b.isLt; have hv := congrArg Fin.val heq; dsimp [c₀] at hv
                have hbnz : 1 ≤ b.val := Nat.one_le_iff_ne_zero.mpr hb
                exfalso; omega
              · rw [ite_eq_right ha, ite_eq_left hb] at heq
                have := a.isLt; have hv := congrArg Fin.val heq; dsimp [c₀] at hv
                have hanz : 1 ≤ a.val := Nat.one_le_iff_ne_zero.mpr ha
                exfalso; omega
              · rw [ite_eq_right ha, ite_eq_right hb] at heq
                have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)⟩
          refine ⟨_, hcheck q_left q_right rfl rfl fun a ha0 ↦ ?_⟩
          have hanz : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
          left
          refine ⟨?_, ?_⟩
          · change (if a.val = 0 then α else ⟨2 * a.val - 1, _⟩ : Fin n).val = 2 * a.val - 1
            rw [ite_eq_right hanz]
          · change (if a.val = 0 then c₀ else ⟨2 * a.val, _⟩ : Fin n).val = 2 * a.val
            rw [ite_eq_right hanz]
        · have hodd : Odd α.val := Nat.not_even_iff_odd.mp heven
          let q_left : Fin m ↪ Fin n :=
            ⟨fun i ↦ if i.val = 0 then α else ⟨2 * i.val, by have := i.isLt; omega⟩, by
              intro a b heq
              dsimp only at heq
              by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
              · exact Fin.ext (ha.trans hb.symm)
              · rw [ite_eq_left ha, ite_eq_right hb] at heq
                have := b.isLt; have hv := congrArg Fin.val heq; dsimp only at hv
                rcases hodd with ⟨k, hk⟩
                have hbnz : 1 ≤ b.val := Nat.one_le_iff_ne_zero.mpr hb
                exfalso; omega
              · rw [ite_eq_right ha, ite_eq_left hb] at heq
                have := a.isLt; have hv := congrArg Fin.val heq; dsimp only at hv
                rcases hodd with ⟨k, hk⟩
                have hanz : 1 ≤ a.val := Nat.one_le_iff_ne_zero.mpr ha
                exfalso; omega
              · rw [ite_eq_right ha, ite_eq_right hb] at heq
                have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)⟩
          let q_right : Fin m ↪ Fin n := q_even
          refine ⟨_, hcheck q_left q_right rfl rfl fun a ha0 ↦ ?_⟩
          have hanz : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
          right
          refine ⟨?_, ?_⟩
          · change (if a.val = 0 then α else ⟨2 * a.val, _⟩ : Fin n).val = 2 * a.val
            rw [ite_eq_right hanz]
          · change (if a.val = 0 then c₀ else ⟨2 * a.val - 1, _⟩ : Fin n).val = 2 * a.val - 1
            rw [ite_eq_right hanz]
      · have hα_ge : 2 * m - 1 ≤ α.val := by omega
        let q_left : Fin m ↪ Fin n :=
          ⟨fun i ↦ if i.val = 0 then α else ⟨2 * i.val - 1, by have := i.isLt; omega⟩, by
            intro a b heq
            dsimp only at heq
            by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
            · exact Fin.ext (ha.trans hb.symm)
            · rw [ite_eq_left ha, ite_eq_right hb] at heq
              have := b.isLt; have hv := congrArg Fin.val heq; dsimp only at hv
              have hbnz : 1 ≤ b.val := Nat.one_le_iff_ne_zero.mpr hb
              exfalso; omega
            · rw [ite_eq_right ha, ite_eq_left hb] at heq
              have := a.isLt; have hv := congrArg Fin.val heq; dsimp only at hv
              have hanz : 1 ≤ a.val := Nat.one_le_iff_ne_zero.mpr ha
              exfalso; omega
            · rw [ite_eq_right ha, ite_eq_right hb] at heq
              have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)⟩
        let q_right : Fin m ↪ Fin n :=
          ⟨fun i ↦ if i.val = 0 then c₀ else ⟨2 * i.val, by have := i.isLt; omega⟩, by
            intro a b heq
            dsimp only at heq
            by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
            · exact Fin.ext (ha.trans hb.symm)
            · rw [ite_eq_left ha, ite_eq_right hb] at heq
              have := b.isLt; have hv := congrArg Fin.val heq; dsimp [c₀] at hv
              have hbnz : 1 ≤ b.val := Nat.one_le_iff_ne_zero.mpr hb
              exfalso; omega
            · rw [ite_eq_right ha, ite_eq_left hb] at heq
              have := a.isLt; have hv := congrArg Fin.val heq; dsimp [c₀] at hv
              have hanz : 1 ≤ a.val := Nat.one_le_iff_ne_zero.mpr ha
              exfalso; omega
            · rw [ite_eq_right ha, ite_eq_right hb] at heq
              have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)⟩
        refine ⟨_, hcheck q_left q_right rfl rfl fun a ha0 ↦ ?_⟩
        have hanz : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
        left
        refine ⟨?_, ?_⟩
        · change (if a.val = 0 then α else ⟨2 * a.val - 1, _⟩ : Fin n).val = 2 * a.val - 1
          rw [ite_eq_right hanz]
        · change (if a.val = 0 then c₀ else ⟨2 * a.val, _⟩ : Fin n).val = 2 * a.val
          rw [ite_eq_right hanz]
  have hcol_eq : (chessboardFacetIdeal k m n ^ t).colon
      ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin n) k)) = P₀ := by
    have hJ : IsSquarefreeMonomialIdeal (chessboardFacetIdeal k m n) :=
      isSquarefreeMonomialIdeal_chessboardFacetIdeal k m n
    have hJmon : IsMonomialIdeal (chessboardFacetIdeal k m n ^ t) :=
      (isMonomialIdeal_chessboardFacetIdeal k m n).pow t
    exact hJ.colon_monomial_eq_of_le_minimalSymbolicPow (by omega) hJmon
      (Ideal.pow_le_minimalSymbolicPow _ t) hP₀_ass rfl hdeg_P₀ hP₀_le
  have hP₀_pow : P₀ ∈ (chessboardFacetIdeal k m n ^ t).associatedPrimes :=
    (((isMonomialIdeal_chessboardFacetIdeal k m n).pow
      t).mem_associatedPrimes_iff_exists_monomial_colon _).mpr ⟨s, hcol_eq⟩
  exact (vNumber_le_of_isHomogeneous_colon_eq hP₀_pow
    (isHomogeneous_monomial 1 (by simp [Finsupp.degree_apply, Finsupp.sum]))
    hcol_eq).trans_eq hs_deg

/-- Exact `v`-number of ordinary powers of `chessboardFacetIdeal k m n` when `2 ≤ m`,
`m < n`, and `m ≤ t`: `vNumber (chessboardFacetIdeal k m n ^ t) = m * t - 1`. -/
theorem vNumber_chessboardFacetIdeal_pow_lt_two_mul {k : Type*} [Field k] {m n t : ℕ}
    (hm : 2 ≤ m) (hmn : m < n) (ht : m ≤ t) :
    vNumber (chessboardFacetIdeal k m n ^ t) = m * t - 1 := by
  classical
  refine le_antisymm ?_ (lowbound_chessboardFacetIdeal_pow (by omega))
  let r₀ : Fin m := ⟨0, by omega⟩
  let cₘ : Fin n := ⟨m, by omega⟩
  let P₀ : Ideal (MvPolynomial (Fin m × Fin n) k) :=
    coordVarIdeal k ((({r₀} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) :
      Finset (Fin m × Fin n)) : Set (Fin m × Fin n))
  have hP₀_ass : P₀ ∈ (chessboardFacetIdeal k m n).associatedPrimes :=
    (mem_associatedPrimes_chessboardFacetIdeal_iff (by omega)).mpr
      ⟨{r₀}, Finset.univ, by simp [Nat.add_comm], rfl⟩
  let s : (Fin m × Fin n) →₀ ℕ :=
    (∑ i : Fin m, Finsupp.single (i, ⟨i.val, by omega⟩) (t - 1)) +
      ∑ j ∈ Finset.univ.erase r₀, Finsupp.single (j, cₘ) 1
  have hs_apply (a : Fin m) (b : Fin n) :
      s (a, b) = (if b.val = a.val then t - 1 else 0) +
        (if a ≠ r₀ ∧ b = cₘ then 1 else 0) := by
    dsimp only [s]
    rw [Finsupp.add_apply, finsupp_finset_sum_apply, finsupp_finset_sum_apply]
    have halt := a.isLt
    congr 1
    · rw [Finset.sum_eq_single a
        (fun i _ hia ↦ Finsupp.single_eq_of_ne fun h ↦ hia (congrArg Prod.fst h).symm)
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
      by_cases hb : b.val = a.val
      · have heq : (a, (⟨a.val, by omega⟩ : Fin n)) = (a, b) := Prod.ext rfl (Fin.ext hb.symm)
        rw [ite_eq_left hb, heq, Finsupp.single_eq_same]
      · have hne : (a, (⟨a.val, by omega⟩ : Fin n)) ≠ (a, b) := fun h ↦
          hb (congrArg Fin.val (congrArg Prod.snd h)).symm
        rw [ite_eq_right hb, Finsupp.single_eq_of_ne hne.symm]
    · by_cases hcond : a ≠ r₀ ∧ b = cₘ
      · rcases hcond with ⟨ha0, rfl⟩
        rw [ite_eq_left ⟨ha0, rfl⟩, Finset.sum_eq_single a
          (fun j _ hja ↦ Finsupp.single_eq_of_ne fun h ↦ hja (congrArg Prod.fst h).symm)
          (fun hnot ↦ False.elim (hnot (Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩)))]
        simp
      · rw [ite_eq_right hcond]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj0 : j ≠ r₀ := (Finset.mem_erase.mp hj).1
        exact Finsupp.single_eq_of_ne fun heq ↦
          hcond ⟨fun ha0 ↦ hj0 ((congrArg Prod.fst heq : a = j).symm.trans ha0),
            congrArg Prod.snd heq⟩
  have hs_deg : s.sum (fun _ e ↦ e) = m * t - 1 := by
    have hsum_row (a : Fin m) : ∑ b : Fin n, s (a, b) = if a = r₀ then t - 1 else t := by
      simp_rw [hs_apply, Finset.sum_add_distrib]
      have halt := a.isLt
      have h1 : ∑ b : Fin n, (if b.val = a.val then t - 1 else 0) = t - 1 := by
        rw [Finset.sum_eq_single (⟨a.val, by omega⟩ : Fin n)
          (fun b _ hb ↦ ite_eq_right fun h ↦ hb (Fin.ext h))
          (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
        simp
      by_cases ha0 : a = r₀
      · subst ha0
        rw [ite_eq_left rfl, h1]
        have h2 : ∑ b : Fin n, (if r₀ ≠ r₀ ∧ b = cₘ then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ h.1 rfl
        rw [h2, add_zero]
      · rw [ite_eq_right ha0, h1]
        have h2 : ∑ b : Fin n, (if a ≠ r₀ ∧ b = cₘ then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single cₘ
            (fun b _ hb ↦ ite_eq_right fun h ↦ hb h.2)
            (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
          simp [ha0]
        rw [h2]
        omega
    rw [← coordVarDeg_univ s, coordVarDeg_eq_sum_fintype, Fintype.sum_prod_type]
    have htot : (∑ x : Fin m, ∑ y : Fin n, if (x, y) ∈ (Set.univ : Set (Fin m × Fin n)) then
        s (x, y) else 0) = ∑ a : Fin m, if a = r₀ then t - 1 else t := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simpa using hsum_row a
    rw [htot, ← Finset.add_sum_erase Finset.univ (fun a ↦ if a = r₀ then t - 1 else t)
        (Finset.mem_univ r₀), ite_eq_left rfl]
    have hrest : ∑ a ∈ Finset.univ.erase r₀, (if a = r₀ then t - 1 else t) = (m - 1) * t := by
      rw [Finset.sum_congr rfl fun a ha ↦ ite_eq_right (Finset.mem_erase.mp ha).1,
        Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [hrest]
    have hm1 : m = (m - 1) + 1 := by omega
    calc
      (t - 1) + (m - 1) * t = t + (m - 1) * t - 1 := by omega
      _ = ((m - 1) + 1) * t - 1 := by ring_nf
      _ = m * t - 1 := by rw [← hm1]
  have hdeg_P₀ : coordVarDeg ((({r₀} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) :
      Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) s = t - 1 := by
    rw [coordVarDeg_product, Finset.sum_singleton]
    simp_rw [hs_apply]
    have h0 : ∀ b : Fin n, (if r₀ ≠ r₀ ∧ b = cₘ then 1 else 0) = 0 := fun b ↦
      ite_eq_right fun h ↦ h.1 rfl
    simp_rw [h0, add_zero]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)
      (fun b _ hb ↦ ite_eq_right fun h ↦ hb (Fin.ext (by dsimp [r₀] at h; exact h)))
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
    simp [r₀]
  let q_diag : Fin m ↪ Fin n := rookEmbedding (by omega)
  let q_shift (k : Fin m) : Fin m ↪ Fin n :=
    ⟨fun i ↦ if i.val = 0 then ⟨0, by omega⟩ else if i = k then cₘ else ⟨i.val, by omega⟩, by
      intro a b heq
      dsimp only at heq
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · rw [ite_eq_left ha0, ite_eq_right hb0] at heq
        have := b.isLt
        split_ifs at heq with hbk
        · have hv := congrArg Fin.val heq; dsimp [cₘ] at hv; omega
        · have hv := congrArg Fin.val heq; dsimp only at hv; omega
      · rw [ite_eq_right ha0, ite_eq_left hb0] at heq
        have := a.isLt
        split_ifs at heq with hak
        · have hv := congrArg Fin.val heq; dsimp [cₘ] at hv; omega
        · have hv := congrArg Fin.val heq; dsimp only at hv; omega
      · rw [ite_eq_right ha0, ite_eq_right hb0] at heq
        split_ifs at heq with hak hbk
        · exact hak.trans hbk.symm
        · have hv := congrArg Fin.val heq; dsimp [cₘ] at hv; have := b.isLt; omega
        · have hv := congrArg Fin.val heq; dsimp [cₘ] at hv; have := a.isLt; omega
        · have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext hv⟩
  have hP₀_le : P₀ ≤ (chessboardFacetIdeal k m n ^ t).colon
      ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin n) k)) := by
    dsimp only [P₀]
    rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨⟨r, α⟩, hrα, rfl⟩
    obtain ⟨hr0, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hrα)
    rw [Finset.mem_singleton] at hr0
    subst hr0
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
      one_mul]
    refine (monomial_mem_chessboardFacetIdeal_pow_iff (by omega) _).mpr ?_
    have hadd (r' : Fin m) (c' : Fin n) :
        (Finsupp.single (r₀, α) (1 : ℕ) + s) (r', c') =
          (if r' = r₀ ∧ c' = α then 1 else 0) + s (r', c') := by
      rw [Finsupp.add_apply, Finsupp.single_apply]
      congr 1
      by_cases h : r' = r₀ ∧ c' = α
      · rcases h with ⟨rfl, rfl⟩; simp
      · rw [ite_eq_right h, ite_eq_right fun h' ↦
          h ⟨(congrArg Prod.fst h').symm, (congrArg Prod.snd h').symm⟩]
    by_cases hα_mid : 1 ≤ α.val ∧ α.val ≤ m - 1
    · let ℓ : Fin m := ⟨α.val, by omega⟩
      have hℓ0 : ℓ ≠ r₀ := fun h ↦ by
        have := congrArg Fin.val h; dsimp [ℓ, r₀] at this; omega
      let q_head : Fin m ↪ Fin n :=
        ⟨fun i ↦ if i.val = 0 then α else if i = ℓ then cₘ else ⟨i.val, by omega⟩, by
          intro a b heq
          dsimp only at heq
          by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
          · exact Fin.ext (ha0.trans hb0.symm)
          · rw [ite_eq_left ha0, ite_eq_right hb0] at heq
            have := b.isLt
            split_ifs at heq with hbℓ
            · have hv := congrArg Fin.val heq; dsimp [cₘ] at hv; omega
            · have hv := congrArg Fin.val heq; dsimp only at hv
              exact False.elim (hbℓ (Fin.ext (by dsimp [ℓ]; exact hv.symm)))
          · rw [ite_eq_right ha0, ite_eq_left hb0] at heq
            have := a.isLt
            split_ifs at heq with haℓ
            · have hv := congrArg Fin.val heq; dsimp [cₘ] at hv; omega
            · have hv := congrArg Fin.val heq; dsimp only at hv
              exact False.elim (haℓ (Fin.ext (by dsimp [ℓ]; exact hv)))
          · rw [ite_eq_right ha0, ite_eq_right hb0] at heq
            split_ifs at heq with haℓ hbℓ
            · exact haℓ.trans hbℓ.symm
            · have hv := congrArg Fin.val heq; dsimp [cₘ] at hv; have := b.isLt; omega
            · have hv := congrArg Fin.val heq; dsimp [cₘ] at hv; have := a.isLt; omega
            · have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext hv⟩
      let others : Finset (Fin m) := (Finset.univ.erase r₀).erase ℓ
      have hothers_card : others.card = m - 2 := by
        have hℓ_mem : ℓ ∈ Finset.univ.erase r₀ := Finset.mem_erase.mpr ⟨hℓ0, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hℓ_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      let f_other : Fin (m - 2) → Fin m := fun j ↦
        (others.equivFin.symm (Fin.cast hothers_card.symm j)).1
      let qs : Fin t → Fin m ↪ Fin n := fun u ↦
        if u.val = 0 then q_head
        else if hlt : u.val - 1 < m - 2 then q_shift (f_other ⟨u.val - 1, hlt⟩)
        else q_diag
      refine ⟨qs, fun ⟨a, b⟩ ↦ ?_⟩
      rw [finsupp_finset_sum_apply]
      have hterm (u : Fin t) :
          (∑ i : Fin m, Finsupp.single (i, qs u i) 1) (a, b) = if qs u a = b then 1 else 0 := by
        rw [finsupp_finset_sum_apply]
        rw [Finset.sum_eq_single a
          (fun i _ hia ↦ Finsupp.single_eq_of_ne fun h ↦ hia (congrArg Prod.fst h).symm)
          (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
        by_cases h : qs u a = b
        · have heq : (a, qs u a) = (a, b) := Prod.ext rfl h
          rw [ite_eq_left h, heq, Finsupp.single_eq_same]
        · rw [ite_eq_right h, Finsupp.single_eq_of_ne fun h' ↦ h (congrArg Prod.snd h').symm]
      simp_rw [hterm]
      rw [hadd, hs_apply]
      let u₀ : Fin t := ⟨0, by omega⟩
      let S_mid : Finset (Fin t) := Finset.univ.filter fun u : Fin t ↦ 1 ≤ u.val ∧ u.val ≤ m - 2
      let S_diag : Finset (Fin t) := Finset.univ.filter fun u : Fin t ↦ m - 1 ≤ u.val
      have hdisj0m : Disjoint {u₀} S_mid := Finset.disjoint_singleton_left.mpr fun h ↦ by
        have := (Finset.mem_filter.mp h).2.1; dsimp [u₀] at this; omega
      have hdisj0d : Disjoint {u₀} S_diag := Finset.disjoint_singleton_left.mpr fun h ↦ by
        have := (Finset.mem_filter.mp h).2; dsimp [u₀] at this; omega
      have hdisjmd : Disjoint S_mid S_diag := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2.2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hunion : Finset.univ = ({u₀} : Finset (Fin t)) ∪ (S_mid ∪ S_diag) := by
        ext u
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, true_iff]
        by_cases h0 : u = u₀
        · exact Or.inl h0
        · right
          have hu0 : u.val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
          dsimp only [S_mid, S_diag]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      have hmid_bij : ∑ u ∈ S_mid, (if qs u a = b then 1 else 0) =
          ∑ k ∈ others, (if q_shift k a = b then 1 else 0) := by
        refine Finset.sum_bij (fun u hu ↦ f_other ⟨u.val - 1, by
            have := (Finset.mem_filter.mp hu).2; omega⟩) ?_ ?_ ?_ ?_
        · intro u _; exact (others.equivFin.symm _).2
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1 := (Finset.mem_filter.mp hu₁).2
          have h2 := (Finset.mem_filter.mp hu₂).2
          have hinj : (⟨u₁.val - 1, by omega⟩ : Fin (m - 2)) =
              ⟨u₂.val - 1, by omega⟩ :=
            Fin.cast_injective _ (others.equivFin.symm.injective (Subtype.ext heq))
          exact Fin.ext (by have := congrArg Fin.val hinj; dsimp only at this; omega)
        · intro k hk
          let j : Fin others.card := others.equivFin ⟨k, hk⟩
          have hj_lt : j.val < m - 2 := hothers_card ▸ j.isLt
          refine ⟨⟨j.val + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          have hsub : Fin.cast hothers_card.symm
              ⟨(⟨j.val + 1, by omega⟩ : Fin t).val - 1, by dsimp; omega⟩ = j := by
            ext; simp
          dsimp only [f_other]
          rw [hsub]
          change (others.equivFin.symm (others.equivFin ⟨k, hk⟩)).1 = k
          simp
        · intro u hu
          have h := (Finset.mem_filter.mp hu).2
          have hu0 : u.val ≠ 0 := by omega
          have hlt : u.val - 1 < m - 2 := by omega
          have hqs : qs u = q_shift (f_other ⟨u.val - 1, hlt⟩) := by
            dsimp only [qs]
            rw [ite_eq_right hu0, dite_eq_left hlt]
          simp only [hqs]
      have hdiag_val : ∑ u ∈ S_diag, (if qs u a = b then 1 else 0) =
          S_diag.card * if q_diag a = b then 1 else 0 := by
        have hcongr : ∀ u ∈ S_diag,
            (if qs u a = b then 1 else 0) = if q_diag a = b then 1 else 0 := fun u hu ↦ by
          have h := (Finset.mem_filter.mp hu).2
          have hu0 : u.val ≠ 0 := by omega
          have hnot : ¬ (u.val - 1 < m - 2) := by omega
          have hqs : qs u = q_diag := by
            dsimp only [qs]
            rw [ite_eq_right hu0, dite_eq_right hnot]
          simp only [hqs]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
      have hcard_tot := congrArg Finset.card hunion
      rw [Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj0m, hdisj0d⟩),
        Finset.card_union_of_disjoint hdisjmd, Finset.card_singleton] at hcard_tot
      have hcard_mid : S_mid.card = m - 2 := by
        rw [← hothers_card]
        refine Finset.card_bij (fun u hu ↦ f_other ⟨u.val - 1, by
            have := (Finset.mem_filter.mp hu).2; omega⟩) ?_ ?_ ?_
        · intro u _; exact (others.equivFin.symm _).2
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1 := (Finset.mem_filter.mp hu₁).2
          have h2 := (Finset.mem_filter.mp hu₂).2
          have hinj : (⟨u₁.val - 1, by omega⟩ : Fin (m - 2)) =
              ⟨u₂.val - 1, by omega⟩ :=
            Fin.cast_injective _ (others.equivFin.symm.injective (Subtype.ext heq))
          exact Fin.ext (by have := congrArg Fin.val hinj; dsimp only at this; omega)
        · intro k hk
          let j : Fin others.card := others.equivFin ⟨k, hk⟩
          have hj_lt : j.val < m - 2 := hothers_card ▸ j.isLt
          refine ⟨⟨j.val + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          have hsub : Fin.cast hothers_card.symm
              ⟨(⟨j.val + 1, by omega⟩ : Fin t).val - 1, by dsimp; omega⟩ = j := by
            ext; simp
          dsimp only [f_other]
          rw [hsub]
          change (others.equivFin.symm (others.equivFin ⟨k, hk⟩)).1 = k
          simp
      have hcard_diag : S_diag.card = t - m + 1 := by omega
      rw [hunion, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj0m, hdisj0d⟩),
        Finset.sum_union hdisjmd, Finset.sum_singleton, hmid_bij, hdiag_val, hcard_diag]
      have hq0 : qs u₀ = q_head := rfl
      rw [hq0]
      by_cases ha0 : a = r₀
      · subst ha0
        have hqh : q_head r₀ = α := rfl
        have hqd : q_diag r₀ = ⟨0, by omega⟩ := rfl
        have hqs_r₀ : ∀ k ∈ others, q_shift k r₀ = ⟨0, by omega⟩ := fun _ _ ↦ rfl
        rw [hqh, hqd, Finset.sum_congr rfl fun k hk ↦ by rw [hqs_r₀ k hk],
          Finset.sum_const, smul_eq_mul, hothers_card]
        by_cases hb0 : b.val = 0
        · have hb_eq : (⟨0, by omega⟩ : Fin n) = b := Fin.ext hb0.symm
          have hαb : α ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
          simp [hb0, hαb, hb_eq, r₀]; omega
        · by_cases hbα : α = b
          · subst hbα
            have h0ne : (⟨0, by omega⟩ : Fin n) ≠ α := fun h ↦ hb0 (congrArg Fin.val h).symm
            simp [hb0, h0ne, r₀]
          · have h0ne : (⟨0, by omega⟩ : Fin n) ≠ b := fun h ↦ hb0 (congrArg Fin.val h).symm
            simp [hb0, hbα, h0ne, r₀]
      · have ha0_val : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
        simp only [ha0, false_and, ↓reduceIte, zero_add]
        have hqd : q_diag a = ⟨a.val, by omega⟩ := rfl
        rw [hqd]
        by_cases haℓ : a = ℓ
        · subst haℓ
          have hqh : q_head ℓ = cₘ := by
            change (if ℓ.val = 0 then α else if ℓ = ℓ then cₘ else ⟨ℓ.val, _⟩) = cₘ
            rw [ite_eq_right ha0_val, ite_eq_left rfl]
          have hqs_ℓ : ∀ k ∈ others, q_shift k ℓ = ⟨ℓ.val, by omega⟩ := fun k hk ↦ by
            have hℓk : ℓ ≠ k := fun h ↦ (Finset.mem_erase.mp hk).1 h.symm
            change (if ℓ.val = 0 then ⟨0, _⟩ else if ℓ = k then cₘ else ⟨ℓ.val, _⟩) = _
            rw [ite_eq_right ha0_val, ite_eq_right hℓk]
          have hsum_ℓ : ∑ k ∈ others, (if q_shift k ℓ = b then 1 else 0) =
              (m - 2) * (if (⟨ℓ.val, by omega⟩ : Fin n) = b then 1 else 0) := by
            rw [Finset.sum_congr rfl (fun k hk ↦ by simp only [hqs_ℓ k hk]; rfl),
              Finset.sum_const, smul_eq_mul, hothers_card]
          simp only [hqh]
          rw [hsum_ℓ]
          by_cases hbm : b = cₘ
          · subst hbm
            have hℓm : (⟨ℓ.val, by omega⟩ : Fin n) ≠ cₘ := fun h ↦ by
              have := congrArg Fin.val h; dsimp [cₘ] at this; have := ℓ.isLt; omega
            have hcm_val : cₘ.val ≠ ℓ.val := fun h ↦ hℓm (Fin.ext h.symm)
            simp [hℓm, hcm_val, ha0]
          · by_cases hbℓ : b.val = ℓ.val
            · have hℓb : (⟨ℓ.val, by omega⟩ : Fin n) = b := Fin.ext hbℓ.symm
              have hcm_ne : cₘ ≠ b := fun h ↦ hbm h.symm
              simp [hbℓ, hℓb, hbm, hcm_ne]; omega
            · have hℓb : (⟨ℓ.val, by omega⟩ : Fin n) ≠ b := fun h ↦ hbℓ (congrArg Fin.val h).symm
              have hcm_ne : cₘ ≠ b := fun h ↦ hbm h.symm
              simp [hbℓ, hℓb, hbm, hcm_ne]
        · have hqh : q_head a = ⟨a.val, by omega⟩ := by
            change (if a.val = 0 then α else if a = ℓ then cₘ else ⟨a.val, _⟩) = _
            rw [ite_eq_right ha0_val, ite_eq_right haℓ]
          have ha_mem : a ∈ others :=
            Finset.mem_erase.mpr ⟨haℓ, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩⟩
          have hsum_shift : ∑ k ∈ others, (if q_shift k a = b then 1 else 0) =
              (if cₘ = b then 1 else 0) +
                (m - 3) * (if (⟨a.val, by omega⟩ : Fin n) = b then 1 else 0) := by
            rw [← Finset.add_sum_erase others (fun k ↦ if q_shift k a = b then 1 else 0) ha_mem]
            have h1 : q_shift a a = cₘ := by
              change (if a.val = 0 then ⟨0, _⟩ else if a = a then cₘ else ⟨a.val, _⟩) = cₘ
              rw [ite_eq_right ha0_val, ite_eq_left rfl]
            have hrest : ∀ k ∈ others.erase a,
                (if q_shift k a = b then 1 else 0) =
                  if (⟨a.val, by omega⟩ : Fin n) = b then 1 else 0 := fun k hk ↦ by
              have hak : a ≠ k := (Finset.mem_erase.mp hk).1.symm
              have hqk : q_shift k a = ⟨a.val, by omega⟩ := by
                change (if a.val = 0 then ⟨0, _⟩ else if a = k then cₘ else ⟨a.val, _⟩) = _
                rw [ite_eq_right ha0_val, ite_eq_right hak]
              rw [hqk]
            rw [h1, Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul,
              Finset.card_erase_of_mem ha_mem, hothers_card]
            have hm3 : m - 2 - 1 = m - 3 := by omega
            rw [hm3]
          simp only [hqh]
          rw [hsum_shift]
          by_cases hbm : b = cₘ
          · subst hbm
            have ham : (⟨a.val, by omega⟩ : Fin n) ≠ cₘ := fun h ↦ by
              have := congrArg Fin.val h; dsimp [cₘ] at this; have := a.isLt; omega
            simp [ham, ha0]
          · by_cases hba : b.val = a.val
            · have hab : (⟨a.val, by omega⟩ : Fin n) = b := Fin.ext hba.symm
              have hcm_ne : cₘ ≠ b := fun h ↦ hbm h.symm
              have hm3 : 3 ≤ m := by
                have hcard_pos : 0 < others.card := Finset.card_pos.mpr ⟨a, ha_mem⟩
                omega
              simp [hba, hab, hbm, hcm_ne]; omega
            · have hab : (⟨a.val, by omega⟩ : Fin n) ≠ b := fun h ↦ hba (congrArg Fin.val h).symm
              have hcm_ne : cₘ ≠ b := fun h ↦ hbm h.symm
              simp [hba, hab, hbm, hcm_ne]
    · have hα_out : α.val = 0 ∨ m ≤ α.val := by omega
      let allRows : Finset (Fin m) := Finset.univ.erase r₀
      have hall_card : allRows.card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      let f_row : Fin (m - 1) → Fin m := fun j ↦
        (allRows.equivFin.symm (Fin.cast hall_card.symm j)).1
      let q_out : Fin m ↪ Fin n :=
        ⟨fun i ↦ if i.val = 0 then α else ⟨i.val, by omega⟩, by
          intro a b heq
          dsimp only at heq
          by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
          · exact Fin.ext (ha.trans hb.symm)
          · rw [ite_eq_left ha, ite_eq_right hb] at heq
            have := b.isLt; have hv := congrArg Fin.val heq; dsimp only at hv
            rcases hα_out with h0 | hm_le <;> omega
          · rw [ite_eq_right ha, ite_eq_left hb] at heq
            have := a.isLt; have hv := congrArg Fin.val heq; dsimp only at hv
            rcases hα_out with h0 | hm_le <;> omega
          · rw [ite_eq_right ha, ite_eq_right hb] at heq
            have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext hv⟩
      let qs : Fin t → Fin m ↪ Fin n := fun u ↦
        if u.val = 0 then q_out
        else if hlt : u.val - 1 < m - 1 then q_shift (f_row ⟨u.val - 1, hlt⟩)
        else q_diag
      refine ⟨qs, fun ⟨a, b⟩ ↦ ?_⟩
      rw [finsupp_finset_sum_apply]
      have hterm (u : Fin t) :
          (∑ i : Fin m, Finsupp.single (i, qs u i) 1) (a, b) = if qs u a = b then 1 else 0 := by
        rw [finsupp_finset_sum_apply]
        rw [Finset.sum_eq_single a
          (fun i _ hia ↦ Finsupp.single_eq_of_ne fun h ↦ hia (congrArg Prod.fst h).symm)
          (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
        by_cases h : qs u a = b
        · have heq : (a, qs u a) = (a, b) := Prod.ext rfl h
          rw [ite_eq_left h, heq, Finsupp.single_eq_same]
        · rw [ite_eq_right h, Finsupp.single_eq_of_ne fun h' ↦ h (congrArg Prod.snd h').symm]
      simp_rw [hterm]
      rw [hadd, hs_apply]
      let u₀ : Fin t := ⟨0, by omega⟩
      let S_mid : Finset (Fin t) := Finset.univ.filter fun u : Fin t ↦ 1 ≤ u.val ∧ u.val ≤ m - 1
      let S_diag : Finset (Fin t) := Finset.univ.filter fun u : Fin t ↦ m ≤ u.val
      have hdisj0m : Disjoint {u₀} S_mid := Finset.disjoint_singleton_left.mpr fun h ↦ by
        have := (Finset.mem_filter.mp h).2.1; dsimp [u₀] at this; omega
      have hdisj0d : Disjoint {u₀} S_diag := Finset.disjoint_singleton_left.mpr fun h ↦ by
        have := (Finset.mem_filter.mp h).2; dsimp [u₀] at this; omega
      have hdisjmd : Disjoint S_mid S_diag := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2.2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hunion : Finset.univ = ({u₀} : Finset (Fin t)) ∪ (S_mid ∪ S_diag) := by
        ext u
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, true_iff]
        by_cases h0 : u = u₀
        · exact Or.inl h0
        · right
          have hu0 : u.val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
          dsimp only [S_mid, S_diag]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      have hmid_bij : ∑ u ∈ S_mid, (if qs u a = b then 1 else 0) =
          ∑ k ∈ allRows, (if q_shift k a = b then 1 else 0) := by
        refine Finset.sum_bij (fun u hu ↦ f_row ⟨u.val - 1, by
            have := (Finset.mem_filter.mp hu).2; omega⟩) ?_ ?_ ?_ ?_
        · intro u _; exact (allRows.equivFin.symm _).2
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1 := (Finset.mem_filter.mp hu₁).2
          have h2 := (Finset.mem_filter.mp hu₂).2
          have hinj : (⟨u₁.val - 1, by omega⟩ : Fin (m - 1)) =
              ⟨u₂.val - 1, by omega⟩ :=
            Fin.cast_injective _ (allRows.equivFin.symm.injective (Subtype.ext heq))
          exact Fin.ext (by have := congrArg Fin.val hinj; dsimp only at this; omega)
        · intro k hk
          let j : Fin allRows.card := allRows.equivFin ⟨k, hk⟩
          have hj_lt : j.val < m - 1 := hall_card ▸ j.isLt
          refine ⟨⟨j.val + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          have hsub : Fin.cast hall_card.symm
              ⟨(⟨j.val + 1, by omega⟩ : Fin t).val - 1, by dsimp; omega⟩ = j := by
            ext; simp
          dsimp only [f_row]
          rw [hsub]
          change (allRows.equivFin.symm (allRows.equivFin ⟨k, hk⟩)).1 = k
          simp
        · intro u hu
          have h := (Finset.mem_filter.mp hu).2
          have hu0 : u.val ≠ 0 := by omega
          have hlt : u.val - 1 < m - 1 := by omega
          have hqs : qs u = q_shift (f_row ⟨u.val - 1, hlt⟩) := by
            dsimp only [qs]
            rw [ite_eq_right hu0, dite_eq_left hlt]
          simp only [hqs]
      have hdiag_val : ∑ u ∈ S_diag, (if qs u a = b then 1 else 0) =
          S_diag.card * if q_diag a = b then 1 else 0 := by
        have hcongr : ∀ u ∈ S_diag,
            (if qs u a = b then 1 else 0) = if q_diag a = b then 1 else 0 := fun u hu ↦ by
          have h := (Finset.mem_filter.mp hu).2
          have hu0 : u.val ≠ 0 := by omega
          have hnot : ¬ (u.val - 1 < m - 1) := by omega
          have hqs : qs u = q_diag := by
            dsimp only [qs]
            rw [ite_eq_right hu0, dite_eq_right hnot]
          simp only [hqs]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
      have hcard_tot := congrArg Finset.card hunion
      rw [Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj0m, hdisj0d⟩),
        Finset.card_union_of_disjoint hdisjmd, Finset.card_singleton] at hcard_tot
      have hcard_mid : S_mid.card = m - 1 := by
        rw [← hall_card]
        refine Finset.card_bij (fun u hu ↦ f_row ⟨u.val - 1, by
            have := (Finset.mem_filter.mp hu).2; omega⟩) ?_ ?_ ?_
        · intro u _; exact (allRows.equivFin.symm _).2
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1 := (Finset.mem_filter.mp hu₁).2
          have h2 := (Finset.mem_filter.mp hu₂).2
          have hinj : (⟨u₁.val - 1, by omega⟩ : Fin (m - 1)) =
              ⟨u₂.val - 1, by omega⟩ :=
            Fin.cast_injective _ (allRows.equivFin.symm.injective (Subtype.ext heq))
          exact Fin.ext (by have := congrArg Fin.val hinj; dsimp only at this; omega)
        · intro k hk
          let j : Fin allRows.card := allRows.equivFin ⟨k, hk⟩
          have hj_lt : j.val < m - 1 := hall_card ▸ j.isLt
          refine ⟨⟨j.val + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          have hsub : Fin.cast hall_card.symm
              ⟨(⟨j.val + 1, by omega⟩ : Fin t).val - 1, by dsimp; omega⟩ = j := by
            ext; simp
          dsimp only [f_row]
          rw [hsub]
          change (allRows.equivFin.symm (allRows.equivFin ⟨k, hk⟩)).1 = k
          simp
      have hcard_diag : S_diag.card = t - m := by omega
      rw [hunion, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj0m, hdisj0d⟩),
        Finset.sum_union hdisjmd, Finset.sum_singleton, hmid_bij, hdiag_val, hcard_diag]
      have hq0 : qs u₀ = q_out := rfl
      rw [hq0]
      by_cases ha0 : a = r₀
      · subst ha0
        have hqo : q_out r₀ = α := rfl
        have hqd : q_diag r₀ = ⟨0, by omega⟩ := rfl
        have hqs_r₀ : ∀ k ∈ allRows, q_shift k r₀ = ⟨0, by omega⟩ := fun _ _ ↦ rfl
        rw [hqo, hqd, Finset.sum_congr rfl fun k hk ↦ by rw [hqs_r₀ k hk],
          Finset.sum_const, smul_eq_mul, hall_card]
        by_cases hb0 : b.val = 0
        · have hb_eq : (⟨0, by omega⟩ : Fin n) = b := Fin.ext hb0.symm
          by_cases hαb : α = b
          · subst hαb; simp [hb0, hb_eq, r₀]; omega
          · simp [hb0, hαb, hb_eq, r₀]; omega
        · by_cases hbα : α = b
          · subst hbα
            have h0ne : (⟨0, by omega⟩ : Fin n) ≠ α := fun h ↦ hb0 (congrArg Fin.val h).symm
            simp [hb0, h0ne, r₀]
          · have h0ne : (⟨0, by omega⟩ : Fin n) ≠ b := fun h ↦ hb0 (congrArg Fin.val h).symm
            simp [hb0, hbα, h0ne, r₀]
      · have ha0_val : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
        simp only [ha0, false_and, ↓reduceIte, zero_add]
        have hqo : q_out a = ⟨a.val, by omega⟩ := by
          change (if a.val = 0 then α else ⟨a.val, _⟩) = _
          rw [ite_eq_right ha0_val]
        have hqd : q_diag a = ⟨a.val, by omega⟩ := rfl
        have ha_mem : a ∈ allRows := Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩
        have hsum_shift : ∑ k ∈ allRows, (if q_shift k a = b then 1 else 0) =
            (if cₘ = b then 1 else 0) +
              (m - 2) * (if (⟨a.val, by omega⟩ : Fin n) = b then 1 else 0) := by
          rw [← Finset.add_sum_erase allRows (fun k ↦ if q_shift k a = b then 1 else 0) ha_mem]
          have h1 : q_shift a a = cₘ := by
            change (if a.val = 0 then ⟨0, _⟩ else if a = a then cₘ else ⟨a.val, _⟩) = cₘ
            rw [ite_eq_right ha0_val, ite_eq_left rfl]
          have hrest : ∀ k ∈ allRows.erase a,
              (if q_shift k a = b then 1 else 0) =
                if (⟨a.val, by omega⟩ : Fin n) = b then 1 else 0 := fun k hk ↦ by
            have hak : a ≠ k := (Finset.mem_erase.mp hk).1.symm
            have hqk : q_shift k a = ⟨a.val, by omega⟩ := by
              change (if a.val = 0 then ⟨0, _⟩ else if a = k then cₘ else ⟨a.val, _⟩) = _
              rw [ite_eq_right ha0_val, ite_eq_right hak]
            rw [hqk]
          rw [h1, Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul,
            Finset.card_erase_of_mem ha_mem, hall_card]
          have hm2 : m - 1 - 1 = m - 2 := by omega
          rw [hm2]
        simp only [hqo, hqd]
        rw [hsum_shift]
        by_cases hbm : b = cₘ
        · subst hbm
          have ham : (⟨a.val, by omega⟩ : Fin n) ≠ cₘ := fun h ↦ by
            have := congrArg Fin.val h; dsimp [cₘ] at this; have := a.isLt; omega
          simp [ham, ha0]
        · by_cases hba : b.val = a.val
          · have hab : (⟨a.val, by omega⟩ : Fin n) = b := Fin.ext hba.symm
            have hcm_ne : cₘ ≠ b := fun h ↦ hbm h.symm
            simp [hba, hab, hbm, hcm_ne]; omega
          · have hab : (⟨a.val, by omega⟩ : Fin n) ≠ b := fun h ↦ hba (congrArg Fin.val h).symm
            have hcm_ne : cₘ ≠ b := fun h ↦ hbm h.symm
            simp [hba, hab, hbm, hcm_ne]
  have hcol_eq : (chessboardFacetIdeal k m n ^ t).colon
      ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin n) k)) = P₀ := by
    have hJ : IsSquarefreeMonomialIdeal (chessboardFacetIdeal k m n) :=
      isSquarefreeMonomialIdeal_chessboardFacetIdeal k m n
    have hJmon : IsMonomialIdeal (chessboardFacetIdeal k m n ^ t) :=
      (isMonomialIdeal_chessboardFacetIdeal k m n).pow t
    exact hJ.colon_monomial_eq_of_le_minimalSymbolicPow (by omega) hJmon
      (Ideal.pow_le_minimalSymbolicPow _ t) hP₀_ass rfl hdeg_P₀ hP₀_le
  have hP₀_pow : P₀ ∈ (chessboardFacetIdeal k m n ^ t).associatedPrimes :=
    (((isMonomialIdeal_chessboardFacetIdeal k m n).pow
      t).mem_associatedPrimes_iff_exists_monomial_colon _).mpr ⟨s, hcol_eq⟩
  exact (vNumber_le_of_isHomogeneous_colon_eq hP₀_pow
    (isHomogeneous_monomial 1 (by simp [Finsupp.degree_apply, Finsupp.sum]))
    hcol_eq).trans_eq hs_deg

/-- Unified `v`-number formula for ordinary powers of `chessboardFacetIdeal k m n` across all four
asymptotically linear parameter regimes (`m = 1` with `1 ≤ t`; `2 ≤ m < n ≤ 2 * m - 2` with
`m ≤ t`; `2 * m - 1 ≤ n` with `2 ≤ t`; and `2 ≤ m = n` with `m - 1 ≤ t`). -/
theorem vNumber_chessboardFacetIdeal_pow {k : Type*} [Field k] {m n t : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n)
    (hregime : (m = 1 ∧ 1 ≤ t) ∨
      (2 ≤ m ∧ m < n ∧ n ≤ 2 * m - 2 ∧ m ≤ t) ∨
      (2 * m - 1 ≤ n ∧ 2 ≤ t) ∨
      (2 ≤ m ∧ m = n ∧ m - 1 ≤ t)) :
    vNumber (chessboardFacetIdeal k m n ^ t) =
      if m = 1 then t - 1 else if m = n then m * t else m * t - 1 := by
  rcases hregime with ⟨rfl, ht⟩ | ⟨hm2, hlt, _, ht⟩ | ⟨hn, ht⟩ | ⟨hm2, rfl, ht⟩
  · simpa using vNumber_chessboardFacetIdeal_one_pow (k := k) hmn ht
  · rw [ite_eq_right (by omega), ite_eq_right hlt.ne]
    exact vNumber_chessboardFacetIdeal_pow_lt_two_mul hm2 hlt ht
  · by_cases hm1 : m = 1
    · subst hm1
      simpa using vNumber_chessboardFacetIdeal_one_pow (k := k) hmn (by omega)
    · have hne : m ≠ n := by omega
      rw [ite_eq_right hm1, ite_eq_right hne]
      exact vNumber_chessboardFacetIdeal_pow_ge_two_mul (by omega) hn ht
  · rw [ite_eq_right (by omega), ite_eq_left rfl]
    exact vNumber_chessboardFacetIdeal_square_pow hm2 ht

/-- Concrete rational non-vacuity evaluations across all four regimes of
`vNumber_chessboardFacetIdeal_pow`: `Δ_{1,2}` at `t = 3`, `Δ_{3,4}` at `t = 3`, `Δ_{2,3}` at
`t = 2`, and `Δ_{3,3}` at `t = 2`. -/
theorem vNumber_chessboardFacetIdeal_pow_rat_examples :
    vNumber (chessboardFacetIdeal ℚ 1 2 ^ 3) = 2 ∧
    vNumber (chessboardFacetIdeal ℚ 3 4 ^ 3) = 8 ∧
    vNumber (chessboardFacetIdeal ℚ 2 3 ^ 2) = 3 ∧
    vNumber (chessboardFacetIdeal ℚ 3 3 ^ 2) = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using vNumber_chessboardFacetIdeal_pow (k := ℚ) (m := 1) (n := 2) (t := 3)
      (by decide) (by decide) (Or.inl ⟨rfl, by decide⟩)
  · simpa using vNumber_chessboardFacetIdeal_pow (k := ℚ) (m := 3) (n := 4) (t := 3)
      (by decide) (by decide) (Or.inr (Or.inl ⟨by decide, by decide, by decide, by decide⟩))
  · simpa using vNumber_chessboardFacetIdeal_pow (k := ℚ) (m := 2) (n := 3) (t := 2)
      (by decide) (by decide) (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)))
  · simpa using vNumber_chessboardFacetIdeal_pow (k := ℚ) (m := 3) (n := 3) (t := 2)
      (by decide) (by decide) (Or.inr (Or.inr (Or.inr ⟨by decide, rfl, by decide⟩)))

end RectangularOrdinaryPowers

end Papers.arxiv_2609_37112
end
