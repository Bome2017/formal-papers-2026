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

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2609_28808.Symmetry

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necessary Realizability Obstructions and Boundary Total-Ascent Values

Necessary obstructions for directed cyclic difference profiles (endpoint congruence, coset
transition bound, and subgroup generation), concrete `n = 1` counterexamples to the unguarded
endpoint congruence statement, and exact lower and upper boundary total-ascent fiber sizes for
`3 ≤ n`.

## Main declarations

- **Realizability obstructions and `n = 1` counterexamples**:
  `Papers.arxiv_2609_28808.cast_sum_mul_cyclicDiffProfile_zmod`,
  `Papers.arxiv_2609_28808.not_dvd_sum_mul_of_directedInventory_pos`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_eq_zero_of_dvd`,
  `Papers.arxiv_2609_28808.directedInventory_one_empty_pos_and_dvd`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_one_zero_pos_and_dvd`,
  `Papers.arxiv_2609_28808.sum_dvd_directedInventory_le_sub`,
  `Papers.arxiv_2609_28808.gcd_support_directedInventory_eq_one`.
- **Exact lower and upper boundary values (`3 ≤ n`)**:
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_pred`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_self`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_succ`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_sq_pred`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_sq_pred_sub_one`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_sq_pred_sub_two`.

## Source correspondence

`CLEN.tex`, Section 3:
- `\label{prop:realizability-obstructions}` (lines 296–314):
  `Papers.arxiv_2609_28808.cast_sum_mul_cyclicDiffProfile_zmod`,
  `Papers.arxiv_2609_28808.not_dvd_sum_mul_of_directedInventory_pos`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_eq_zero_of_dvd`,
  `Papers.arxiv_2609_28808.sum_dvd_directedInventory_le_sub`,
  `Papers.arxiv_2609_28808.gcd_support_directedInventory_eq_one`.
- `\label{thm:cyclic-boundary-ascents}` (lines 227–251):
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_pred`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_self`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_succ`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_sq_pred`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_sq_pred_sub_one`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_sq_pred_sub_two`.

## Formalization Notes

In `CLEN.tex`, Section 3, `\label{prop:realizability-obstructions}`
part (1) (lines 296–310) asserts without an explicit `n ≥ 2` hypothesis that every realizable
directed difference profile `m` (`0 < D_n(m)`) satisfies $\sum_{\delta=1}^{n-1} \delta m_\delta
\not\equiv 0 \pmod n$ and consequently $T_n^c(m) = 0$ whenever $n \mid m$, arguing that the
endpoints $\pi_1$ and $\pi_n$ of a permutation $\pi \in S_n$ must be distinct. At $n = 1$, the
endpoints coincide: the empty profile `![] : Fin 0 → ℕ` satisfies `directedInventory 1 ![] = 1`
while `1 ∣ ∑ d : Fin 0, (d.val + 1) * ![] d = 0`
(`Papers.arxiv_2609_28808.directedInventory_one_empty_pos_and_dvd`), and
`cyclicTotalAscentCount 1 0 = 1` despite `(1 : ℤ) ∣ 0`
(`Papers.arxiv_2609_28808.cyclicTotalAscentCount_one_zero_pos_and_dvd`). Accordingly,
`Papers.arxiv_2609_28808.not_dvd_sum_mul_of_directedInventory_pos` and
`Papers.arxiv_2609_28808.cyclicTotalAscentCount_eq_zero_of_dvd` require `(hn : 2 ≤ n)`; parts
(2) and (3) hold for all `1 ≤ n`.
-/

public section

namespace Papers.arxiv_2609_28808

open LatinSquare
open scoped Papers.arxiv_2609_28808

private lemma eq_of_cast_zmod_eq {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval

/-! ### Necessary realizability obstructions -/

section RealizabilityObstructions

private lemma cast_sum_Ico_cyclicDiff_zmod {n : ℕ} (π : Equiv.Perm (Fin n)) {a b : ℕ}
    (hab : a ≤ b) (hb : b < n) :
    ((∑ k ∈ Finset.Ico a b,
        (if hk : k < n - 1 then cyclicDiff π ⟨k, hk⟩ else 0) : ℕ) : ZMod n) =
      ((π ⟨b, hb⟩).val : ZMod n) - ((π ⟨a, by omega⟩).val : ZMod n) := by
  rw [Nat.cast_sum]
  let g : ℕ → ZMod n := fun k ↦ if hk : k < n then ((π ⟨k, hk⟩).val : ZMod n) else 0
  have hcongr :
      ∑ k ∈ Finset.Ico a b,
          ((if hk : k < n - 1 then cyclicDiff π ⟨k, hk⟩ else 0 : ℕ) : ZMod n) =
        ∑ k ∈ Finset.Ico a b, (g (k + 1) - g k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk; have hk' : k < n - 1 := by omega
    rw [dite_eq_left hk', cast_cyclicDiff_zmod]
    simp only [g, show k + 1 < n by omega, show k < n by omega, ↓reduceDIte]
  rw [hcongr, Finset.sum_Ico_sub g hab]
  simp only [g, hb, show a < n by omega, ↓reduceDIte]

/-- Telescoping endpoint identity in `ZMod n` for `1 ≤ n`: the weighted profile sum
$\sum_{\delta=1}^{n-1} \delta M_\pi(\delta)$ is congruent modulo `n` to $\pi(n - 1) - \pi(0)$. -/
theorem cast_sum_mul_cyclicDiffProfile_zmod {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    ((∑ d : Fin (n - 1), (d.val + 1) * cyclicDiffProfile π d : ℕ) : ZMod n) =
      ((π ⟨n - 1, by omega⟩).val : ZMod n) - ((π ⟨0, by omega⟩).val : ZMod n) := by
  rw [sum_mul_cyclicDiffProfile, ← cast_sum_Ico_cyclicDiff_zmod π (Nat.zero_le (n - 1)) (by omega)]
  congr 1
  let h : ℕ → ℕ := fun k ↦ if hk : k < n - 1 then cyclicDiff π ⟨k, hk⟩ else 0
  have hfin : ∑ j : Fin (n - 1), cyclicDiff π j = ∑ j : Fin (n - 1), h j.val :=
    Finset.sum_congr rfl fun j _ ↦ by simp only [h, j.isLt, ↓reduceDIte]
  rw [hfin, Fin.sum_univ_eq_sum_range h, Nat.Ico_zero_eq_range]

/-- Endpoint congruence obstruction: for `2 ≤ n`, any realizable profile `m`
(`0 < directedInventory n m`) has weighted sum $\sum_{\delta=1}^{n-1} \delta m_\delta$ not
divisible by `n`. -/
theorem not_dvd_sum_mul_of_directedInventory_pos {n : ℕ} (hn : 2 ≤ n)
    {m : Fin (n - 1) → ℕ} (hm : 0 < directedInventory n m) :
    ¬ (n ∣ ∑ d : Fin (n - 1), (d.val + 1) * m d) := by
  rw [directedInventory_def, Finset.card_pos] at hm
  rcases hm with ⟨π, hπ⟩
  have hprof : cyclicDiffProfile π = m := (Finset.mem_filter.mp hπ).2
  subst hprof; intro hdvd
  have hz : ((∑ d : Fin (n - 1), (d.val + 1) * cyclicDiffProfile π d : ℕ) : ZMod n) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [cast_sum_mul_cyclicDiffProfile_zmod (by omega) π, sub_eq_zero] at hz
  have hval : (π ⟨n - 1, by omega⟩).val = (π ⟨0, by omega⟩).val :=
    eq_of_cast_zmod_eq (π _).isLt (π _).isLt hz
  have hidx := congrArg Fin.val (π.injective (Fin.ext hval))
  dsimp at hidx; omega

/-- For `2 ≤ n` and any integer `m` divisible by `n`, `cyclicTotalAscentCount n m = 0`. -/
theorem cyclicTotalAscentCount_eq_zero_of_dvd {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : (n : ℤ) ∣ m) : cyclicTotalAscentCount n m = 0 := by
  rw [cyclicTotalAscentCount_eq_sum_directedInventory]
  refine Finset.sum_eq_zero fun μ hμ ↦ ?_
  by_cases hpos : 0 < directedInventory n μ
  · exfalso
    have hmem := (Finset.mem_filter.mp hμ).2.2
    have hdvdZ : (n : ℤ) ∣ ((∑ d : Fin (n - 1), (d.val + 1) * μ d : ℕ) : ℤ) := by
      have hrew : ((∑ d : Fin (n - 1), (d.val + 1) * μ d : ℕ) : ℤ) =
          (n : ℤ) * ((n : ℤ) - 1) - m := by
        push_cast at hmem ⊢; linarith
      rw [hrew]; exact dvd_sub (dvd_mul_right (n : ℤ) _) hm
    exact not_dvd_sum_mul_of_directedInventory_pos hn hpos (Int.ofNat_dvd.mp hdvdZ)
  · omega

/-- Concrete `n = 1` counterexample showing why `not_dvd_sum_mul_of_directedInventory_pos`
requires `2 ≤ n`: at `n = 1`, the empty profile `![] : Fin 0 → ℕ` satisfies
`directedInventory 1 ![] = 1 > 0` while `1 ∣ ∑ d : Fin 0, (d.val + 1) * ![] d = 0`. -/
theorem directedInventory_one_empty_pos_and_dvd :
    directedInventory 1 ![] = 1 ∧
      0 < directedInventory 1 ![] ∧
      1 ∣ ∑ d : Fin (1 - 1), (d.val + 1) * (![] : Fin (1 - 1) → ℕ) d := by
  have hcard : directedInventory 1 ![] = 1 := by
    rw [directedInventory_def]
    have huniv :
        (Finset.univ.filter fun π : Equiv.Perm (Fin 1) ↦ cyclicDiffProfile π = ![]) =
          Finset.univ := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      ext d; exact Fin.elim0 d
    rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_one]
  exact ⟨hcard, by omega, one_dvd _⟩

/-- Concrete `n = 1` counterexample showing why `cyclicTotalAscentCount_eq_zero_of_dvd` requires
`2 ≤ n`: at `n = 1`, `cyclicTotalAscentCount 1 0 = 1 > 0` even though `(1 : ℤ) ∣ 0`. -/
theorem cyclicTotalAscentCount_one_zero_pos_and_dvd :
    cyclicTotalAscentCount 1 0 = 1 ∧
      0 < cyclicTotalAscentCount 1 0 ∧
      (1 : ℤ) ∣ 0 := by
  have hcard : cyclicTotalAscentCount 1 0 = 1 := by
    rw [cyclicTotalAscentCount_def]
    have huniv :
        (Finset.univ.filter fun π : Equiv.Perm (Fin 1) ↦
          (totalAscent (cyclicLatinSquare π) : ℤ) = 0) = Finset.univ := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hle := totalAscent_le_sq_pred (cyclicLatinSquare π) (by omega)
      have h0 : totalAscent (cyclicLatinSquare π) = 0 := by simpa using hle
      simp [h0]
    rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_one]
  exact ⟨hcard, by omega, one_dvd _⟩

private lemma card_image_range_succ_le {α : Type*} [DecidableEq α] (g : ℕ → α) :
    ∀ k : ℕ, ((Finset.range (k + 1)).image g).card ≤
      1 + ((Finset.range k).filter fun r ↦ g (r + 1) ≠ g r).card
  | 0 => by simp
  | k + 1 => by
    have ih := card_image_range_succ_le g k
    have hflt : ((Finset.range (k + 1)).filter fun r ↦ g (r + 1) ≠ g r) =
        if g (k + 1) ≠ g k then insert k ((Finset.range k).filter fun r ↦ g (r + 1) ≠ g r)
        else (Finset.range k).filter fun r ↦ g (r + 1) ≠ g r := by
      rw [Finset.range_add_one (n := k), Finset.filter_insert]
    rw [Finset.range_add_one (n := k + 1), Finset.image_insert, hflt]
    by_cases hEq : g (k + 1) = g k
    · have hmem : g (k + 1) ∈ (Finset.range (k + 1)).image g :=
        hEq ▸ Finset.mem_image_of_mem g (Finset.mem_range.mpr (Nat.lt_succ_self k))
      rw [Finset.insert_eq_of_mem hmem, ite_eq_right (not_not.mpr hEq)]; exact ih
    · rw [ite_eq_left hEq, Finset.card_insert_of_notMem fun hm ↦
        Nat.lt_irrefl k (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)]
      have hins := Finset.card_insert_le (g (k + 1)) ((Finset.range (k + 1)).image g)
      omega

/-- Coset transition bound: for `1 ≤ n`, any realizable profile `m` (`0 < directedInventory n m`),
and any divisor `q > 1` of `n`, at most `n - q` directed steps are multiples of `q`. -/
theorem sum_dvd_directedInventory_le_sub {n : ℕ} (hn : 1 ≤ n)
    {m : Fin (n - 1) → ℕ} (hm : 0 < directedInventory n m)
    {q : ℕ} (hq : 1 < q) (hqn : q ∣ n) :
    ∑ d ∈ Finset.univ.filter (fun d : Fin (n - 1) ↦ q ∣ d.val + 1), m d ≤ n - q := by
  have hqle : q ≤ n := Nat.le_of_dvd hn hqn; have : NeZero q := ⟨by omega⟩
  rw [directedInventory_def, Finset.card_pos] at hm; rcases hm with ⟨π, hπ⟩
  have hprof : cyclicDiffProfile π = m := (Finset.mem_filter.mp hπ).2; subst hprof
  have hsum_eq :
      ∑ d ∈ Finset.univ.filter (fun d : Fin (n - 1) ↦ q ∣ d.val + 1), cyclicDiffProfile π d =
        (Finset.univ.filter fun j : Fin (n - 1) ↦ q ∣ cyclicDiff π j).card := by
    simp_rw [cyclicDiffProfile_def, Finset.card_filter]; rw [Finset.sum_comm]
    have hinner : ∀ j : Fin (n - 1),
        (∑ d ∈ Finset.univ.filter (fun d : Fin (n - 1) ↦ q ∣ d.val + 1),
            if cyclicDiff π j = d.val + 1 then 1 else 0) =
          if q ∣ cyclicDiff π j then 1 else 0 := fun j ↦ by
      have h1 := one_le_cyclicDiff π j; have h2 := cyclicDiff_le_pred π j
      let d₀ : Fin (n - 1) := ⟨cyclicDiff π j - 1, by omega⟩
      have hiff : ∀ d : Fin (n - 1), cyclicDiff π j = d.val + 1 ↔ d = d₀ := fun d ↦ by
        rw [Fin.ext_iff]; dsimp [d₀]; omega
      simp_rw [hiff, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
      congr 1; dsimp [d₀]; rw [show cyclicDiff π j - 1 + 1 = cyclicDiff π j by omega]
    simp_rw [hinner]
  rw [hsum_eq]
  let f : Fin n → ZMod q := fun i ↦ ((π i).val : ZMod q)
  let g : ℕ → ZMod q := fun r ↦ if hr : r < n then f ⟨r, hr⟩ else 0
  have himg : (Finset.range n).image g = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
    have hxlt : x.val < n := lt_of_lt_of_le (ZMod.val_lt x) hqle
    let i : Fin n := π.symm ⟨x.val, hxlt⟩
    exact ⟨i.val, i.isLt, by
      simp only [g, f, i.isLt, ↓reduceDIte, Fin.eta, i, Equiv.apply_symm_apply,
        ZMod.natCast_zmod_val]⟩
  have hcard_img : ((Finset.range n).image g).card = q := by
    rw [himg, Finset.card_univ, ZMod.card q]
  have hstep := card_image_range_succ_le g (n - 1)
  rw [show n - 1 + 1 = n by omega, hcard_img] at hstep
  have hstay : ∀ r (hr : r < n - 1), q ∣ cyclicDiff π ⟨r, hr⟩ → g (r + 1) = g r := by
    intro r hr hdvd
    simp only [g, f, show r + 1 < n by omega, show r < n by omega, ↓reduceDIte]
    let j : Fin (n - 1) := ⟨r, hr⟩; have hcd := cyclicDiff_eq_ite π j
    have hmod0 : ((cyclicDiff π j : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hn0 : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqn
    split_ifs at hcd with hlt
    · have hle := le_of_lt (Fin.lt_def.mp hlt)
      have hcast := congrArg (Nat.cast (R := ZMod q))
        (show (π ⟨j.val, by omega⟩).val + cyclicDiff π j = (π ⟨j.val + 1, by omega⟩).val by omega)
      rw [Nat.cast_add, hmod0, add_zero] at hcast; exact hcast.symm
    · rw [Fin.lt_def] at hlt
      have hcast := congrArg (Nat.cast (R := ZMod q))
        (show (π ⟨j.val, by omega⟩).val + cyclicDiff π j =
          (π ⟨j.val + 1, by omega⟩).val + n by omega)
      rw [Nat.cast_add, Nat.cast_add, hmod0, hn0, add_zero, add_zero] at hcast; exact hcast.symm
  have hsub_filter :
      ((Finset.range (n - 1)).filter fun r ↦ g (r + 1) ≠ g r).card ≤
        (Finset.univ.filter fun j : Fin (n - 1) ↦ ¬ q ∣ cyclicDiff π j).card := by
    refine Finset.card_le_card_of_injOn
      (fun r ↦ if hr : r < n - 1 then (⟨r, hr⟩ : Fin (n - 1)) else ⟨0, by omega⟩) ?_ ?_
    · intro r hr; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
      dsimp only; rw [dite_eq_left hr.1]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hdvd ↦ hr.2 (hstay r hr.1 hdvd)⟩)
    · intro r₁ hr₁ r₂ hr₂ hEq; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      dsimp only at hEq; rw [dite_eq_left hr₁.1, dite_eq_left hr₂.1] at hEq
      exact congrArg Fin.val hEq
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n - 1))))
    (fun j : Fin (n - 1) ↦ q ∣ cyclicDiff π j)
  rw [Finset.card_univ, Fintype.card_fin] at hpart; omega

/-- Subgroup generation condition: for `1 ≤ n` and any realizable profile `m`
(`0 < directedInventory n m`), the active step sizes `{d + 1 | 0 < m d}` together with `n` are
coprime (`gcd = 1`). -/
theorem gcd_support_directedInventory_eq_one {n : ℕ} (hn : 1 ≤ n)
    {m : Fin (n - 1) → ℕ} (hm : 0 < directedInventory n m) :
    Nat.gcd n ((Finset.univ.filter (fun d : Fin (n - 1) ↦ 0 < m d)).gcd (fun d ↦ d.val + 1)) =
      1 := by
  set S := Finset.univ.filter (fun d : Fin (n - 1) ↦ 0 < m d)
  set g := S.gcd (fun d ↦ d.val + 1); set q := Nat.gcd n g
  have hqpos : 0 < q := Nat.gcd_pos_of_pos_left g hn
  obtain hq1 | hqgt : q = 1 ∨ 1 < q := by omega
  · exact hq1
  · exfalso
    have hqn : q ∣ n := Nat.gcd_dvd_left n g; have hqg : q ∣ g := Nat.gcd_dvd_right n g
    have hsum_m : ∑ d : Fin (n - 1), m d = n - 1 := by
      by_contra hne; have hz := directedInventory_eq_zero_of_sum_ne hne; omega
    have hsum_eq :
        ∑ d ∈ Finset.univ.filter (fun d : Fin (n - 1) ↦ q ∣ d.val + 1), m d =
          ∑ d : Fin (n - 1), m d := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d _ hd ↦ ?_
      rw [Finset.mem_filter] at hd; by_contra hmd
      have hdS : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ d, Nat.pos_of_ne_zero hmd⟩
      exact hd ⟨Finset.mem_univ d, dvd_trans hqg (Finset.gcd_dvd hdS)⟩
    have hle := sum_dvd_directedInventory_le_sub hn hm hqgt hqn
    have hqle : q ≤ n := Nat.le_of_dvd hn hqn
    rw [hsum_eq, hsum_m] at hle; omega

end RealizabilityObstructions

/-! ### Exact lower and upper boundary values of `cyclicTotalAscentCount` -/

section BoundaryAscents

private lemma eq_of_apply_zero_eq_of_cyclicDiff_eq {n : ℕ} (hn : 1 ≤ n)
    {π₁ π₂ : Equiv.Perm (Fin n)} (h0 : π₁ ⟨0, hn⟩ = π₂ ⟨0, hn⟩)
    (hdiff : cyclicDiff π₁ = cyclicDiff π₂) : π₁ = π₂ := by
  suffices hall : ∀ k (hk : k < n), π₁ ⟨k, hk⟩ = π₂ ⟨k, hk⟩ by
    apply Equiv.Perm.ext; rintro ⟨k, hk⟩; exact hall k hk
  intro k; induction k with
  | zero => intro _; exact h0
  | succ k ih =>
    intro hk
    have ihk : π₁ ⟨k, by omega⟩ = π₂ ⟨k, by omega⟩ := ih (by omega)
    let j : Fin (n - 1) := ⟨k, by omega⟩
    have hcd : cyclicDiff π₁ j = cyclicDiff π₂ j := congrFun hdiff j
    have heqZ : ((π₁ ⟨k + 1, hk⟩).val : ZMod n) = ((π₂ ⟨k + 1, hk⟩).val : ZMod n) := by
      have hsub : ((π₁ ⟨k + 1, hk⟩).val : ZMod n) - ((π₁ ⟨k, by omega⟩).val : ZMod n) =
          ((π₂ ⟨k + 1, hk⟩).val : ZMod n) - ((π₂ ⟨k, by omega⟩).val : ZMod n) := by
        simpa only [j, hcd] using (cast_cyclicDiff_zmod π₁ j).symm.trans
          (hcd ▸ cast_cyclicDiff_zmod π₂ j)
      rw [ihk] at hsub; exact sub_left_inj.mp hsub
    exact Fin.ext (eq_of_cast_zmod_eq (π₁ _).isLt (π₂ _).isLt heqZ)

private lemma card_filter_cyclicDiff_eq {n : ℕ} (hn : 1 ≤ n) (π₀ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ cyclicDiff π = cyclicDiff π₀).card = n := by
  have : NeZero n := ⟨by omega⟩
  have himg : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ cyclicDiff π = cyclicDiff π₀) =
      Finset.univ.image (fun t : Fin n ↦ Equiv.addRight t * π₀) := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hcd ↦ ⟨π 0 - π₀ 0, eq_of_apply_zero_eq_of_cyclicDiff_eq hn
      (by change π₀ 0 + (π 0 - π₀ 0) = π 0; abel) (by ext j; rw [cyclicDiff_addRight_mul, hcd])⟩,
      ?_⟩
    rintro ⟨t, rfl⟩; ext j; exact cyclicDiff_addRight_mul t π₀ j
  rw [himg, card_image_addRight_mul]

private lemma totalAscent_eq_pred_add_sum_excess {n : ℕ} (hn : 1 ≤ n)
    (π : Equiv.Perm (Fin n)) :
    totalAscent (cyclicLatinSquare π) =
      (n - 1) + ∑ j : Fin (n - 1), (n - 1 - cyclicDiff π j) := by
  rw [totalAscent_eq_sum_row_pairs]; simp_rw [card_filter_col_ascent_cyclicLatinSquare]
  have hterm : ∀ j : Fin (n - 1), n - cyclicDiff π j = 1 + (n - 1 - cyclicDiff π j) := fun j ↦ by
    have hle := cyclicDiff_le_pred π j; omega
  simp_rw [hterm]; rw [Finset.sum_add_distrib]; simp

/-- For `3 ≤ n`, the minimum realizable total-ascent fiber $T_n^c(n - 1)$ has cardinality `n`. -/
theorem cyclicTotalAscentCount_pred {n : ℕ} (hn : 3 ≤ n) :
    cyclicTotalAscentCount n ((n - 1 : ℕ) : ℤ) = n := by
  rw [cyclicTotalAscentCount_def]
  have hrev_diff : ∀ j : Fin (n - 1), cyclicDiff (Fin.revPerm : Equiv.Perm (Fin n)) j = n - 1 := by
    intro j
    rw [show (Fin.revPerm : Equiv.Perm (Fin n)) = 1 * Fin.revPerm from (one_mul _).symm,
      cyclicDiff_mul_revPerm]
    have hj := j.rev.isLt
    have hlt : (1 : Equiv.Perm (Fin n)) ⟨j.rev.val, by omega⟩ <
        (1 : Equiv.Perm (Fin n)) ⟨j.rev.val + 1, by omega⟩ := by simp [Fin.lt_def]
    rw [cyclicDiff_eq_ite, ite_eq_left hlt]; simp
  have hiff : ∀ π : Equiv.Perm (Fin n),
      ((totalAscent (cyclicLatinSquare π) : ℤ) = ((n - 1 : ℕ) : ℤ)) ↔
        cyclicDiff π = cyclicDiff (Fin.revPerm : Equiv.Perm (Fin n)) := fun π ↦ by
    rw [Nat.cast_inj, totalAscent_eq_pred_add_sum_excess (by omega) π]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hzero : ∑ j : Fin (n - 1), (n - 1 - cyclicDiff π j) = 0 := by omega
      rw [Finset.sum_eq_zero_iff] at hzero; ext j
      have hj0 := hzero j (Finset.mem_univ j); have hle := cyclicDiff_le_pred π j
      rw [hrev_diff j]; omega
    · have hzero : ∑ j : Fin (n - 1), (n - 1 - cyclicDiff π j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [congrFun h j, hrev_diff j, Nat.sub_self]
      omega
  simp_rw [hiff]; exact card_filter_cyclicDiff_eq (by omega) Fin.revPerm

/-- For `3 ≤ n`, the total-ascent fiber $T_n^c(n)$ vanishes (`cyclicTotalAscentCount n n = 0`). -/
theorem cyclicTotalAscentCount_self {n : ℕ} (hn : 3 ≤ n) :
    cyclicTotalAscentCount n (n : ℤ) = 0 :=
  cyclicTotalAscentCount_eq_zero_of_dvd (by omega) (dvd_refl (n : ℤ))

private lemma sum_Ico_excess_ne_two {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) {a : ℕ}
    (ha : a + (m + 1) < m + 3) :
    ∑ k ∈ Finset.Ico a (a + (m + 1)),
      (if hk : k < m + 2 then m + 2 - cyclicDiff π ⟨k, hk⟩ else 0) ≠ 2 := by
  intro hsum
  have hcd_add :
      (∑ k ∈ Finset.Ico a (a + (m + 1)),
          (if hk : k < m + 2 then cyclicDiff π ⟨k, hk⟩ else 0)) +
        (∑ k ∈ Finset.Ico a (a + (m + 1)),
          (if hk : k < m + 2 then m + 2 - cyclicDiff π ⟨k, hk⟩ else 0)) =
        (m + 1) * (m + 2) := by
    rw [← Finset.sum_add_distrib]
    have ht : ∀ k ∈ Finset.Ico a (a + (m + 1)),
        (if hk : k < m + 2 then cyclicDiff π ⟨k, hk⟩ else 0) +
          (if hk : k < m + 2 then m + 2 - cyclicDiff π ⟨k, hk⟩ else 0) = m + 2 := fun k hk ↦ by
      have hk' : k < m + 2 := by have := (Finset.mem_Ico.mp hk).2; omega
      rw [dite_eq_left hk', dite_eq_left hk']
      have hle := cyclicDiff_le_pred π ⟨k, hk'⟩; omega
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    exact congrArg (· * (m + 2)) (by omega)
  have hpoly : (m + 1) * (m + 2) = (m + 3) * m + 2 := by ring
  have hcd_sum :
      ∑ k ∈ Finset.Ico a (a + (m + 1)),
        (if hk : k < m + 2 then cyclicDiff π ⟨k, hk⟩ else 0) = (m + 3) * m := by omega
  have htel := cast_sum_Ico_cyclicDiff_zmod π (Nat.le_add_right a (m + 1)) ha
  change ((∑ k ∈ Finset.Ico a (a + (m + 1)),
      (if hk : k < m + 2 then cyclicDiff π ⟨k, hk⟩ else 0) : ℕ) : ZMod (m + 3)) = _ at htel
  rw [hcd_sum, Nat.cast_mul, CharP.cast_eq_zero (ZMod (m + 3)) (m + 3), zero_mul,
    eq_comm, sub_eq_zero] at htel
  have hval := eq_of_cast_zmod_eq (π _).isLt (π _).isLt htel
  have hidx := congrArg Fin.val (π.injective (Fin.ext hval))
  dsimp at hidx; omega

/-- For `3 ≤ n`, the next total-ascent fiber $T_n^c(n + 1)$ has cardinality `n`. -/
theorem cyclicTotalAscentCount_succ {n : ℕ} (hn : 3 ≤ n) :
    cyclicTotalAscentCount n ((n + 1 : ℕ) : ℤ) = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [cyclicTotalAscentCount_def]
  let π₀ : Equiv.Perm (Fin (m + 3)) :=
    Fin.revPerm * Equiv.swap (0 : Fin (m + 3)) (Fin.last (m + 2))
  have hπ₀_zero : (π₀ 0).val = 0 := by simp [π₀, Fin.rev]
  have hπ₀_last : (π₀ ⟨m + 2, by omega⟩).val = m + 2 := by
    change (π₀ (Fin.last (m + 2))).val = m + 2; simp [π₀, Fin.rev]
  have hπ₀_mid : ∀ k (h1 : 0 < k) (h2 : k < m + 2), (π₀ ⟨k, by omega⟩).val = m + 2 - k := by
    intro k h1 h2
    have hne1 : (⟨k, by omega⟩ : Fin (m + 3)) ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    have hne2 : (⟨k, by omega⟩ : Fin (m + 3)) ≠ Fin.last (m + 2) := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    dsimp [π₀]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Fin.revPerm_apply, Fin.val_rev]
    dsimp; omega
  have hπ₀_diff : ∀ j : Fin (m + 2),
      cyclicDiff π₀ j = if j.val = 0 ∨ j.val = m + 1 then m + 1 else m + 2 := by
    intro j; have hj := j.isLt; rw [cyclicDiff_eq_ite]
    by_cases hj0 : j.val = 0
    · have hv0 : (π₀ ⟨j.val, by omega⟩).val = 0 := by
        rw [show (⟨j.val, by omega⟩ : Fin (m + 3)) = 0 from Fin.ext hj0]; exact hπ₀_zero
      have hv1 : (π₀ ⟨j.val + 1, by omega⟩).val = m + 1 := by
        rw [hπ₀_mid (j.val + 1) (by omega) (by omega)]; omega
      have hlt : π₀ ⟨j.val, by omega⟩ < π₀ ⟨j.val + 1, by omega⟩ := by
        rw [Fin.lt_def, hv0, hv1]; omega
      rw [ite_eq_left hlt, ite_eq_left (Or.inl hj0), hv0, hv1]; omega
    · by_cases hjn : j.val = m + 1
      · have hv0 : (π₀ ⟨j.val, by omega⟩).val = 1 := by
          rw [hπ₀_mid j.val (by omega) (by omega)]; omega
        have hv1 : (π₀ ⟨j.val + 1, by omega⟩).val = m + 2 := by
          rw [show (⟨j.val + 1, by omega⟩ : Fin (m + 3)) = ⟨m + 2, by omega⟩ from
            Fin.ext (by dsimp; omega)]
          exact hπ₀_last
        have hlt : π₀ ⟨j.val, by omega⟩ < π₀ ⟨j.val + 1, by omega⟩ := by
          rw [Fin.lt_def, hv0, hv1]; omega
        rw [ite_eq_left hlt, ite_eq_left (Or.inr hjn), hv0, hv1]; omega
      · have hv0 := hπ₀_mid j.val (by omega) (by omega)
        have hv1 := hπ₀_mid (j.val + 1) (by omega) (by omega)
        have hnlt : ¬ (π₀ ⟨j.val, by omega⟩ < π₀ ⟨j.val + 1, by omega⟩) := by
          rw [Fin.lt_def, hv0, hv1]; omega
        rw [ite_eq_right hnlt, ite_eq_right (by tauto), hv0, hv1]; omega
  have hiff : ∀ π : Equiv.Perm (Fin (m + 3)),
      ((totalAscent (cyclicLatinSquare π) : ℤ) = ((m + 3 + 1 : ℕ) : ℤ)) ↔
        cyclicDiff π = cyclicDiff π₀ := by
    intro π
    rw [Nat.cast_inj, totalAscent_eq_pred_add_sum_excess (by omega) π]
    change (m + 2) + ∑ j : Fin (m + 2), (m + 2 - cyclicDiff π j) = m + 4 ↔ _
    let e : Fin (m + 2) → ℕ := fun j ↦ m + 2 - cyclicDiff π j
    let eg : ℕ → ℕ := fun k ↦ if hk : k < m + 2 then e ⟨k, hk⟩ else 0
    have hsum_eg : ∑ j : Fin (m + 2), e j = ∑ k ∈ Finset.range (m + 2), eg k := by
      have h1 : ∑ j : Fin (m + 2), e j = ∑ j : Fin (m + 2), eg j.val :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [eg, j.isLt, ↓reduceDIte]
      rw [h1, Fin.sum_univ_eq_sum_range eg]
    constructor
    · intro htot
      have hsum_e : ∑ j : Fin (m + 2), e j = 2 := by dsimp [e]; omega
      let j₀ : Fin (m + 2) := ⟨0, by omega⟩; let j₁ : Fin (m + 2) := ⟨m + 1, by omega⟩
      have hj01 : j₀ ≠ j₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₀, j₁] at hv; omega
      have he₁_pos : 1 ≤ e j₁ := by
        by_contra h0; have he₁ : e j₁ = 0 := by omega
        have hsplit : ∑ j : Fin (m + 2), e j =
            (∑ k ∈ Finset.Ico 0 (0 + (m + 1)), eg k) + e j₁ := by
          rw [hsum_eg, zero_add, Nat.Ico_zero_eq_range, Finset.sum_range_succ]; simp [eg, j₁]
        have hico2 : ∑ k ∈ Finset.Ico 0 (0 + (m + 1)), eg k = 2 := by omega
        exact sum_Ico_excess_ne_two π (a := 0) (by omega) hico2
      have he₀_pos : 1 ≤ e j₀ := by
        by_contra h0; have he₀ : e j₀ = 0 := by omega
        have hrng : Finset.range (m + 2) = insert 0 (Finset.Ico 1 (1 + (m + 1))) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        have hsplit : ∑ j : Fin (m + 2), e j =
            e j₀ + ∑ k ∈ Finset.Ico 1 (1 + (m + 1)), eg k := by
          rw [hsum_eg, hrng, Finset.sum_insert (by simp)]; simp [eg, j₀]
        have hico2 : ∑ k ∈ Finset.Ico 1 (1 + (m + 1)), eg k = 2 := by omega
        exact sum_Ico_excess_ne_two π (a := 1) (by omega) hico2
      have hpair_le : e j₀ + e j₁ ≤ ∑ j : Fin (m + 2), e j := by
        rw [← Finset.sum_pair hj01]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have he₀_eq : e j₀ = 1 := by omega
      have he₁_eq : e j₁ = 1 := by omega
      have hrest : ∀ j : Fin (m + 2), j ≠ j₀ → j ≠ j₁ → e j = 0 := fun j hne0 hne1 ↦ by
        have hle3 := Finset.sum_le_sum_of_subset (f := e)
          (Finset.subset_univ ({j₀, j₁, j} : Finset (Fin (m + 2))))
        rw [Finset.sum_insert (by simp [hj01, hne0.symm]),
          Finset.sum_insert (by simp [hne1.symm]), Finset.sum_singleton] at hle3
        omega
      ext j; rw [hπ₀_diff j]; have hcd_le : cyclicDiff π j ≤ m + 2 := cyclicDiff_le_pred π j
      by_cases hj_zero : j = j₀
      · subst hj_zero; rw [ite_eq_left (Or.inl rfl)]
        change m + 2 - cyclicDiff π j₀ = 1 at he₀_eq; omega
      · by_cases hj_last : j = j₁
        · subst hj_last; rw [ite_eq_left (Or.inr rfl)]
          change m + 2 - cyclicDiff π j₁ = 1 at he₁_eq; omega
        · have hne0v : j.val ≠ 0 := fun hv ↦ hj_zero (Fin.ext hv)
          have hne1v : j.val ≠ m + 1 := fun hv ↦ hj_last (Fin.ext hv)
          rw [ite_eq_right (by tauto)]
          have hej : m + 2 - cyclicDiff π j = 0 := hrest j hj_zero hj_last; omega
    · intro hcd
      have hsum_two : ∑ j : Fin (m + 2), (m + 2 - cyclicDiff π j) = 2 := by
        simp_rw [congrFun hcd, hπ₀_diff]
        let j₀ : Fin (m + 2) := ⟨0, by omega⟩; let j₁ : Fin (m + 2) := ⟨m + 1, by omega⟩
        have hj01 : j₀ ≠ j₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₀, j₁] at hv; omega
        have hrew : ∀ j : Fin (m + 2),
            (m + 2 - if j.val = 0 ∨ j.val = m + 1 then m + 1 else m + 2) =
              if j ∈ ({j₀, j₁} : Finset (Fin (m + 2))) then 1 else 0 := fun j ↦ by
          have hmem : j ∈ ({j₀, j₁} : Finset (Fin (m + 2))) ↔ j.val = 0 ∨ j.val = m + 1 := by
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, j₀, j₁]
          by_cases hm : j.val = 0 ∨ j.val = m + 1
          · rw [ite_eq_left hm, ite_eq_left (hmem.mpr hm)]; omega
          · rw [ite_eq_right hm, ite_eq_right (mt hmem.mp hm), Nat.sub_self]
        simp_rw [hrew]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_pair hj01,
          smul_eq_mul, mul_one]
      omega
  simp_rw [hiff]; exact card_filter_cyclicDiff_eq (by omega) π₀

/-- For `3 ≤ n`, the maximum realizable total-ascent fiber $T_n^c((n - 1)^2)$ has cardinality `n`.
-/
theorem cyclicTotalAscentCount_sq_pred {n : ℕ} (hn : 3 ≤ n) :
    cyclicTotalAscentCount n (((n - 1) ^ 2 : ℕ) : ℤ) = n := by
  have hle : (n - 1) ^ 2 ≤ n * (n - 1) := by
    rw [sq]; exact Nat.mul_le_mul_right (n - 1) (Nat.sub_le n 1)
  have hsub : n * (n - 1) - (n - 1) ^ 2 = n - 1 := by
    rcases n with _ | k
    · omega
    · simp [sq, Nat.succ_mul]
  rw [cyclicTotalAscentCount_nat_symm hle, hsub]; exact cyclicTotalAscentCount_pred hn

/-- For `3 ≤ n`, the upper-boundary total-ascent fiber $T_n^c((n - 1)^2 - 1)$ vanishes. -/
theorem cyclicTotalAscentCount_sq_pred_sub_one {n : ℕ} (hn : 3 ≤ n) :
    cyclicTotalAscentCount n (((n - 1) ^ 2 - 1 : ℕ) : ℤ) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsq : (m + 3 - 1) ^ 2 = (m ^ 2 + 4 * m + 3) + 1 := by change (m + 2) ^ 2 = _; ring
  have hmul : (m + 3) * (m + 3 - 1) = (m ^ 2 + 4 * m + 3) + (m + 3) := by
    change (m + 3) * (m + 2) = _; ring
  rw [cyclicTotalAscentCount_nat_symm (by omega), show (m + 3) * (m + 3 - 1) -
    ((m + 3 - 1) ^ 2 - 1) = m + 3 by omega]
  exact cyclicTotalAscentCount_self (by omega)

/-- For `3 ≤ n`, the upper-boundary total-ascent fiber $T_n^c((n - 1)^2 - 2)$ has cardinality `n`.
-/
theorem cyclicTotalAscentCount_sq_pred_sub_two {n : ℕ} (hn : 3 ≤ n) :
    cyclicTotalAscentCount n (((n - 1) ^ 2 - 2 : ℕ) : ℤ) = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsq : (m + 3 - 1) ^ 2 = (m ^ 2 + 4 * m + 2) + 2 := by change (m + 2) ^ 2 = _; ring
  have hmul : (m + 3) * (m + 3 - 1) = (m ^ 2 + 4 * m + 2) + (m + 4) := by
    change (m + 3) * (m + 2) = _; ring
  rw [cyclicTotalAscentCount_nat_symm (by omega), show (m + 3) * (m + 3 - 1) -
    ((m + 3 - 1) ^ 2 - 2) = m + 3 + 1 by omega]
  exact cyclicTotalAscentCount_succ (by omega)

end BoundaryAscents

end Papers.arxiv_2609_28808
