module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import Papers.arxiv_2610_03327.SymbolicDefs
public import Mathlib.Order.SymmDiff

import Mathlib.Data.Set.Countable

/-!
# Symbolic Boundary Adjustments for Decreasing Lorenz Shift Spaces

This module develops, in Lean with standard axioms, the symbolic boundary-adjustment theory for
survivor subshifts $\Omega(a, b)$ of decreasing Lorenz maps over $\{1, 2\}$:
1. **Self-admissibility adjustments**: periodizing a non-self-admissible boundary at its least
   violating time $n \ge 1$ yields a self-admissible periodic boundary preserving $\Omega(a, b)$
   when $n$ is even (with $n$ the least even period) and adding only surviving shift-preimages of
   the periodic boundary when $n$ is odd.
2. **Weak-admissibility adjustments**: for self-admissible $(a, b)$, boundary non-survival occurs at
   shifts starting with the opposite symbol, and periodizing at the least such time $n$ preserves
   self-admissibility and obeys the same even/odd survivor-space dichotomy.
3. **Finite termination and prefix bounds**: iterating weak-admissibility adjustments strictly
   decreases periods with constant parity (monotone boundary motion) and terminates at a
   weak-admissible pair $(u, v)$ with countable symmetric difference, with quantitative prefix
   bounds.
4. **Concrete parity examples**: explicit verification of even and odd adjustments on periodic
   sequences.

## Main declarations

* `Papers.arxiv_2610_03327.rightSelfAdjust`, `leftSelfAdjust`, `right_self_adjust_of_min`,
  `left_self_adjust_of_min`: self-admissibility adjustments, least even period, and survivor-space
  comparisons.
* `Papers.arxiv_2610_03327.notMem_omegaSpace_right_iff`, `notMem_omegaSpace_left_iff`,
  `selfAdmissible_right_adjust_of_min`, `selfAdmissible_left_adjust_of_min`: boundary non-survival
  and weak-admissibility adjustment steps.
* `Papers.arxiv_2610_03327.weakAdjustRight`, `weakAdjustLeft`, `weakAdjustPair`,
  `fullWeakAdjustPair`, `exists_weakAdmissible_countable_symmDiff`: finite termination to a
  weak-admissible pair with monotone boundary motion and prefix-preservation lemmas.
* `Papers.arxiv_2610_03327.exam1_part1`, `exam1_part2`, `exam1_part3`: concrete parity examples.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`), Section 4.1 & 4.2:
  `\label{lelele11}`, `\label{lee21}` (least even period), `\label{exam1}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_03327

open Set SymbolicDynamics.FullShift

/-! ### 1. Extremal comparisons, countable preimages, and periodization helpers -/

/-- `altLt ellZero u` holds iff `u 0 = .two`. -/
theorem altLt_ellZero_iff_head_two {u : ℕ → Sym} : altLt ellZero u ↔ u 0 = .two := by
  refine ⟨fun h ↦ ?_, fun hu ↦ altLt_of_head_one_two ellZero_zero hu⟩
  rcases Sym.eq_one_or_eq_two (u 0) with hu | hu
  · exact (not_altLt_iff_altLe.mpr (altLe_ellZero_of_head_one hu) h).elim
  · exact hu

/-- `altLt u rZero` holds iff `u 0 = .one`. -/
theorem altLt_rZero_iff_head_one {u : ℕ → Sym} : altLt u rZero ↔ u 0 = .one := by
  refine ⟨fun h ↦ ?_, fun hu ↦ altLt_of_head_one_two hu rZero_zero⟩
  rcases Sym.eq_one_or_eq_two (u 0) with hu | hu
  · exact hu
  · exact (not_altLt_iff_altLe.mpr (altLe_rZero_of_head_two hu) h).elim

/-- `IsSelfAdmissibleRight b` holds iff `b 0 = .two` and no shift `n ≥ 1` with head `.two`
strictly precedes `b`. -/
theorem isSelfAdmissibleRight_iff {b : ℕ → Sym} :
    IsSelfAdmissibleRight b ↔
      b 0 = .two ∧ ∀ n : ℕ, 1 ≤ n → ¬ ((shift n b) 0 = .two ∧ altLt (shift n b) b) := by
  rw [isSelfAdmissibleRight_def, mem_omegaSpace_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h n _ ⟨h2, hlt⟩ ↦ h n ⟨altLt_ellZero_iff_head_two.mpr h2, hlt⟩, fun h n ⟨h1, hlt⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact altLt_irrefl b (by simpa using hlt)
  · exact h n hn ⟨altLt_ellZero_iff_head_two.mp h1, hlt⟩

/-- For `b 0 = .two`, `¬ IsSelfAdmissibleRight b` iff some shift `n ≥ 1` has head `.two` and
`altLt (shift n b) b`. -/
theorem not_isSelfAdmissibleRight_iff {b : ℕ → Sym} (hb0 : b 0 = .two) :
    ¬ IsSelfAdmissibleRight b ↔ ∃ n : ℕ, 1 ≤ n ∧ (shift n b) 0 = .two ∧ altLt (shift n b) b := by
  rw [isSelfAdmissibleRight_iff]; simp [hb0]

/-- `IsSelfAdmissibleLeft a` holds iff `a 0 = .one` and no shift `n ≥ 1` with head `.one`
strictly succeeds `a`. -/
theorem isSelfAdmissibleLeft_iff {a : ℕ → Sym} :
    IsSelfAdmissibleLeft a ↔
      a 0 = .one ∧ ∀ n : ℕ, 1 ≤ n → ¬ ((shift n a) 0 = .one ∧ altLt a (shift n a)) := by
  rw [isSelfAdmissibleLeft_def, mem_omegaSpace_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h n _ ⟨h1, hlt⟩ ↦ h n ⟨hlt, altLt_rZero_iff_head_one.mpr h1⟩, fun h n ⟨hlt, h2⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact altLt_irrefl a (by simpa using hlt)
  · exact h n hn ⟨altLt_rZero_iff_head_one.mp h2, hlt⟩

/-- For `a 0 = .one`, `¬ IsSelfAdmissibleLeft a` iff some shift `n ≥ 1` has head `.one` and
`altLt a (shift n a)`. -/
theorem not_isSelfAdmissibleLeft_iff {a : ℕ → Sym} (ha0 : a 0 = .one) :
    ¬ IsSelfAdmissibleLeft a ↔ ∃ n : ℕ, 1 ≤ n ∧ (shift n a) 0 = .one ∧ altLt a (shift n a) := by
  rw [isSelfAdmissibleLeft_iff]; simp [ha0]

/-- The set of finite shift-preimages `{ω | ∃ k, shift k ω = z}` of `z` is countable. -/
theorem countable_preimages_shift (z : ℕ → Sym) :
    ({ω : ℕ → Sym | ∃ k : ℕ, shift k ω = z}).Countable := by
  refine (countable_iUnion fun k : ℕ ↦ countable_range (fun w : Fin k → Sym ↦ prependWord w z)).mono
    fun ω ⟨k, hk⟩ ↦ mem_iUnion.mpr ⟨k, mem_range.mpr ⟨prefixWord ω k, ?_⟩⟩
  rw [← hk, prependWord_prefixWord_shift]

/-- Shifting `periodizeSeq u n` by `m` reduces `m` modulo `n`. -/
theorem shift_periodizeSeq_mod (u : ℕ → Sym) (n m : ℕ) :
    shift m (periodizeSeq u n) = shift (m % n) (periodizeSeq u n) := by
  ext k; simp [periodizeSeq_def, shift_apply, Nat.add_mod]

/-- If `shift n u = u`, then `shift m u = shift (m % n) u`. -/
theorem shift_mod_of_shift_eq {u : ℕ → Sym} {n : ℕ} (hper : shift n u = u) (m : ℕ) :
    shift m u = shift (m % n) u := by
  have hmul : ∀ q : ℕ, shift (n * q) u = u := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, add_comm, shift_add, hper, ih]
  conv_lhs => rw [← Nat.div_add_mod m n, shift_add, hmul (m / n)]

/-- Any sequence satisfying `shift n u = u` equals `periodizeSeq u n`. -/
theorem eq_periodizeSeq_of_shift_eq {u : ℕ → Sym} {n : ℕ} (hper : shift n u = u) :
    u = periodizeSeq u n := by
  ext k; simpa [shift_apply] using (congr_fun (shift_mod_of_shift_eq hper k) 0)

private theorem exists_lt_ne_of_shift_eq {u v : ℕ → Sym} {n : ℕ} (hn : 1 ≤ n)
    (hu : shift n u = u) (hv : shift n v = v) (hne : u ≠ v) : ∃ k < n, u k ≠ v k := by
  by_contra h; push Not at h; apply hne
  rw [eq_periodizeSeq_of_shift_eq hu, eq_periodizeSeq_of_shift_eq hv]
  ext k; exact h (k % n) (Nat.mod_lt k hn)
private theorem altWordLt_prefixWord_of_shift_eq {u v : ℕ → Sym} {n : ℕ} (hn : 1 ≤ n)
    (hu : shift n u = u) (hv : shift n v = v) (hlt : altLt u v) :
    altWordLt (prefixWord u n) (prefixWord v n) := by
  obtain ⟨k, hk, hne⟩ := exists_lt_ne_of_shift_eq hn hu hv (altLt_iff_altLe_and_ne.mp hlt).2
  exact altWordLt_prefixWord_of_lt hlt hk hne
private theorem periodizeSeq_zero {u : ℕ → Sym} {n : ℕ} (hn : 1 ≤ n) :
    periodizeSeq u n 0 = u 0 := by simp [Nat.mod_eq_of_lt hn]

private theorem first_diff_periodizeSeq {u : ℕ → Sym} {n : ℕ}
    (hn : 1 ≤ n) (hlt : altLt (shift n u) u) :
    ∃ m₀ k : ℕ, n + k = m₀ ∧ (∀ t < m₀, u t = periodizeSeq u n t) ∧
      ((Even k ∧ u m₀ < periodizeSeq u n m₀) ∨ (Odd k ∧ periodizeSeq u n m₀ < u m₀)) := by
  classical
  set u' := periodizeSeq u n
  have hne : u ≠ u' := fun h ↦ by
    have hs := (congr_arg (shift n) h).trans ((shift_periodizeSeq_self u n).trans h.symm)
    have hlt' := hlt; rw [hs] at hlt'; exact altLt_irrefl u hlt'
  have hex : ∃ m : ℕ, u m ≠ u' m := Function.ne_iff.mp hne
  let m₀ := Nat.find hex
  have hm₀_ne : u m₀ ≠ u' m₀ := Nat.find_spec hex
  have hm₀_eq : ∀ t < m₀, u t = u' t := fun t ht ↦ not_ne_iff.mp (Nat.find_min hex ht)
  have hnm₀ : n ≤ m₀ := not_lt.mp fun hlt_n ↦ hm₀_ne (by simp [u', Nat.mod_eq_of_lt hlt_n])
  let k := m₀ - n
  have hnk : n + k = m₀ := Nat.add_sub_of_le hnm₀
  have hkm₀ : k < m₀ := by omega
  have hshift_eq : ∀ j < k, shift n u j = u j := fun j hj ↦
    (hm₀_eq (n + j) (by omega)).trans ((congr_fun (shift_periodizeSeq_self u n) j).trans
      (hm₀_eq j (hj.trans hkm₀)).symm)
  have hku : shift n u k = u m₀ := by simp [shift_apply, hnk]
  have hku' : u k = u' m₀ := (hm₀_eq k hkm₀).trans
    (((congr_fun (shift_periodizeSeq_self u n) k).symm).trans (hnk ▸ rfl : shift n u' k = u' m₀))
  obtain ⟨d, hd_eq, hd_step⟩ := hlt
  have hdk : d = k := by
    rcases lt_trichotomy d k with hdl | rfl | hdg
    · exact (hd_step.elim (fun h ↦ (hshift_eq d hdl ▸ h.2).false)
        (fun h ↦ (hshift_eq d hdl ▸ h.2).false)).elim
    · rfl
    · exact (hm₀_ne (hku ▸ hku' ▸ hd_eq k hdg)).elim
  subst hdk; rw [hku, hku'] at hd_step; exact ⟨m₀, k, hnk, hm₀_eq, hd_step⟩

/-- If `1 ≤ n`, `Even n`, and `altLt (shift n u) u`, then `altLt u (periodizeSeq u n)`. -/
theorem altLt_periodizeSeq_of_even_of_shift_altLt {u : ℕ → Sym} {n : ℕ}
    (hn : 1 ≤ n) (heven : Even n) (hlt : altLt (shift n u) u) :
    altLt u (periodizeSeq u n) := by
  obtain ⟨m₀, k, hnk, hm₀_eq, hd_step⟩ := first_diff_periodizeSeq hn hlt
  exact ⟨m₀, hm₀_eq, hd_step.elim (fun h ↦ Or.inl ⟨hnk ▸ heven.add h.1, h.2⟩)
    (fun h ↦ Or.inr ⟨hnk ▸ Even.add_odd heven h.1, h.2⟩)⟩

/-- If `1 ≤ n`, `Odd n`, and `altLt (shift n u) u`, then `altLt (periodizeSeq u n) u`. -/
theorem altLt_periodizeSeq_of_odd_of_shift_altLt {u : ℕ → Sym} {n : ℕ}
    (hn : 1 ≤ n) (hodd : Odd n) (hlt : altLt (shift n u) u) :
    altLt (periodizeSeq u n) u := by
  obtain ⟨m₀, k, hnk, hm₀_eq, hd_step⟩ := first_diff_periodizeSeq hn hlt
  exact ⟨m₀, fun t ht ↦ (hm₀_eq t ht).symm,
    hd_step.elim (fun h ↦ Or.inr ⟨hnk ▸ Odd.add_even hodd h.1, h.2⟩)
      (fun h ↦ Or.inl ⟨hnk ▸ hodd.add_odd h.1, h.2⟩)⟩

private def flipSym : Sym → Sym | .one => .two | .two => .one
private theorem flipSym_involutive : Function.Involutive flipSym := fun s ↦ by cases s <;> rfl
private theorem flipSym_inj {s t : Sym} : flipSym s = flipSym t ↔ s = t :=
  flipSym_involutive.injective.eq_iff
private theorem flipSym_lt_iff {s t : Sym} : flipSym s < flipSym t ↔ t < s := by
  cases s <;> cases t <;> decide
private def flipSeq (u : ℕ → Sym) : ℕ → Sym := fun k ↦ flipSym (u k)
private theorem flipSeq_involutive : Function.Involutive flipSeq := fun u ↦
  funext fun k ↦ flipSym_involutive (u k)
private theorem flipSeq_inj {u v : ℕ → Sym} : flipSeq u = flipSeq v ↔ u = v :=
  flipSeq_involutive.injective.eq_iff
private theorem shift_flipSeq (n : ℕ) (u : ℕ → Sym) : shift n (flipSeq u) = flipSeq (shift n u) :=
  rfl
private theorem periodizeSeq_flipSeq (u : ℕ → Sym) (n : ℕ) :
    periodizeSeq (flipSeq u) n = flipSeq (periodizeSeq u n) := rfl
private theorem altLt_flipSeq_iff {u v : ℕ → Sym} : altLt (flipSeq u) (flipSeq v) ↔ altLt v u := by
  refine ⟨fun ⟨k, heq, hk⟩ ↦ ⟨k, fun j hj ↦ (flipSym_inj.mp (heq j hj)).symm, ?_⟩,
    fun ⟨k, heq, hk⟩ ↦ ⟨k, fun j hj ↦ congr_arg flipSym (heq j hj).symm, ?_⟩⟩
  · exact hk.elim (fun h ↦ Or.inl ⟨h.1, flipSym_lt_iff.mp h.2⟩)
      (fun h ↦ Or.inr ⟨h.1, flipSym_lt_iff.mp h.2⟩)
  · exact hk.elim (fun h ↦ Or.inl ⟨h.1, flipSym_lt_iff.mpr h.2⟩)
      (fun h ↦ Or.inr ⟨h.1, flipSym_lt_iff.mpr h.2⟩)
private theorem altLe_flipSeq_iff {u v : ℕ → Sym} : altLe (flipSeq u) (flipSeq v) ↔ altLe v u := by
  rw [altLe_def, altLe_def, flipSeq_inj, altLt_flipSeq_iff, eq_comm]
private theorem flipSeq_ellZero : flipSeq ellZero = rZero := by
  ext (_ | k)
  · rfl
  · simp only [flipSeq, ellZero_def, rZero_def, consSym_succ]
    rcases Nat.even_or_odd k with hk | hk
    · rw [eZero_of_even hk, eOne_of_even hk]; rfl
    · rw [eZero_of_odd hk, eOne_of_odd hk]; rfl
private theorem flipSeq_rZero : flipSeq rZero = ellZero := by
  rw [← flipSeq_ellZero, flipSeq_involutive]
private theorem mem_omegaSpace_flipSeq_iff {a b w : ℕ → Sym} :
    flipSeq w ∈ omegaSpace (flipSeq b) (flipSeq a) ↔ w ∈ omegaSpace a b := by
  simp only [mem_omegaSpace_iff]
  exact forall_congr' fun n ↦ not_congr
    (by rw [shift_flipSeq, altLt_flipSeq_iff, altLt_flipSeq_iff, and_comm])
private theorem preimage_flipSeq_omegaSpace (a b : ℕ → Sym) :
    flipSeq ⁻¹' omegaSpace (flipSeq b) (flipSeq a) = omegaSpace a b :=
  ext fun _ ↦ mem_omegaSpace_flipSeq_iff
private theorem isSelfAdmissibleLeft_iff_flipSeq {a : ℕ → Sym} :
    IsSelfAdmissibleLeft a ↔ IsSelfAdmissibleRight (flipSeq a) := by
  rw [isSelfAdmissibleLeft_def, isSelfAdmissibleRight_def, ← flipSeq_rZero,
    mem_omegaSpace_flipSeq_iff]
  refine and_congr ?_ Iff.rfl
  change a 0 = .one ↔ flipSym (a 0) = .two; cases a 0 <;> decide
private theorem isSelfAdmissibleRight_iff_flipSeq {b : ℕ → Sym} :
    IsSelfAdmissibleRight b ↔ IsSelfAdmissibleLeft (flipSeq b) := by
  rw [isSelfAdmissibleLeft_iff_flipSeq, flipSeq_involutive]

/-- If `1 ≤ n`, `Even n`, and `altLt u (shift n u)`, then `altLt (periodizeSeq u n) u`. -/
theorem altLt_periodizeSeq_of_even_of_altLt_shift {u : ℕ → Sym} {n : ℕ}
    (hn : 1 ≤ n) (heven : Even n) (hlt : altLt u (shift n u)) :
    altLt (periodizeSeq u n) u := by
  rw [← altLt_flipSeq_iff, ← periodizeSeq_flipSeq]
  exact altLt_periodizeSeq_of_even_of_shift_altLt hn heven
    (by rwa [shift_flipSeq, altLt_flipSeq_iff])

/-- If `1 ≤ n`, `Odd n`, and `altLt u (shift n u)`, then `altLt u (periodizeSeq u n)`. -/
theorem altLt_periodizeSeq_of_odd_of_altLt_shift {u : ℕ → Sym} {n : ℕ}
    (hn : 1 ≤ n) (hodd : Odd n) (hlt : altLt u (shift n u)) :
    altLt u (periodizeSeq u n) := by
  rw [← altLt_flipSeq_iff, ← periodizeSeq_flipSeq]
  exact altLt_periodizeSeq_of_odd_of_shift_altLt hn hodd
    (by rwa [shift_flipSeq, altLt_flipSeq_iff])

/-! #### Unified survivor-space periodization core -/

private theorem omegaSpace_eq_periodizeSeq_right_of_even {a b : ℕ → Sym} {n : ℕ}
    (hn : 1 ≤ n) (heven : Even n) (hna : altLt a (shift n b)) (hnb : altLt (shift n b) b) :
    omegaSpace a b = omegaSpace a (periodizeSeq b n) := by
  set b' := periodizeSeq b n
  have hbb' : altLt b b' := altLt_periodizeSeq_of_even_of_shift_altLt hn heven hnb
  refine Subset.antisymm (fun w hw ↦ ?_)
    (omegaSpace_anti_left_mono_right (altLe_refl a) (altLe_of_altLt hbb'))
  by_contra hnot
  rw [mem_omegaSpace_iff] at hnot; push Not at hnot
  obtain ⟨k, hka, hkb'⟩ := hnot
  set u₀ := shift k w
  have hu₀_mem : u₀ ∈ omegaSpace a b := mapsTo_shift_omegaSpace a b k hw
  have hbu₀ : altLe b u₀ := not_altLt_iff_altLe.mp fun hlt ↦ hw k ⟨hka, hlt⟩
  have hiter : ∀ j : ℕ, altLe b (shift (j * n) u₀) ∧ altLt (shift (j * n) u₀) b' := fun j ↦ by
    induction j with
    | zero => simpa using ⟨hbu₀, hkb'⟩
    | succ j ih =>
      set v := shift (j * n) u₀
      have hv_mem : v ∈ omegaSpace a b := mapsTo_shift_omegaSpace a b (j * n) hu₀_mem
      have hpv : prefixWord v n = prefixWord b n :=
        prefixWord_eq_of_altLe_of_prefixWord_eq ih.1 (altLe_of_altLt ih.2)
          (prefixWord_periodizeSeq b n).symm
      set p := prefixWord b n
      have hv_eq : prependWord p (shift n v) = v := by rw [← hpv, prependWord_prefixWord_shift]
      have hbv' : altLe (prependWord p (shift n b)) (prependWord p (shift n v)) := by
        rw [prependWord_prefixWord_shift b n, hv_eq]; exact ih.1
      have hvb'' : altLt (prependWord p (shift n v)) (prependWord p b') := by
        rw [hv_eq, ← periodizeSeq_eq_prependWord b n]; exact ih.2
      have hqv : altLe (shift n b) (shift n v) :=
        (altLe_prependWord_iff_of_even heven p _ _).mp hbv'
      have hvb_next : altLt (shift n v) b' :=
        (altLt_prependWord_iff_of_even heven p _ _).mp hvb''
      have hbv_next : altLe b (shift n v) :=
        not_altLt_iff_altLe.mp fun hlt ↦ hv_mem n ⟨altLt_of_altLt_of_altLe hna hqv, hlt⟩
      have hshift : shift ((j + 1) * n) u₀ = shift n v := by rw [Nat.succ_mul, shift_add]
      exact hshift ▸ ⟨hbv_next, hvb_next⟩
  have heq : u₀ = b' := funext fun m ↦ by
    have hj := hiter (m / n)
    have hp := prefixWord_eq_of_altLe_of_prefixWord_eq hj.1 (altLe_of_altLt hj.2)
      (prefixWord_periodizeSeq b n).symm
    have hval := prefixWord_eq_iff.mp hp (m % n) (Nat.mod_lt m hn)
    rwa [shift_apply, mul_comm, Nat.div_add_mod] at hval
  exact altLt_irrefl b' (heq ▸ hkb')

private theorem omegaSpace_sdiff_periodizeSeq_right_of_odd {a b : ℕ → Sym} {n : ℕ}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hn : 1 ≤ n) (hodd : Odd n)
    (hna : altLt a (shift n b)) (hnb : altLt (shift n b) b) :
    omegaSpace a b ⊆ omegaSpace a (periodizeSeq b n) ∧
      omegaSpace a (periodizeSeq b n) \ omegaSpace a b =
        {ω ∈ omegaSpace a (periodizeSeq b n) | ∃ k : ℕ, shift k ω = periodizeSeq b n} := by
  set b' := periodizeSeq b n
  have hb'b : altLt b' b := altLt_periodizeSeq_of_odd_of_shift_altLt hn hodd hnb
  have hab' : altLt a b' := altLt_of_head_one_two ha0 ((periodizeSeq_zero hn).trans hb0)
  refine ⟨omegaSpace_anti_left_mono_right (altLe_refl a) (altLe_of_altLt hb'b), ?_⟩
  ext ω
  refine ⟨fun ⟨hωb', hωb⟩ ↦ ⟨hωb', ?_⟩, fun ⟨hωb', k, hk⟩ ↦ ⟨hωb', fun hωb ↦ ?_⟩⟩
  · rw [mem_omegaSpace_iff] at hωb; push Not at hωb
    obtain ⟨k, hka, hkb⟩ := hωb
    set u := shift k ω
    have hu_mem : u ∈ omegaSpace a b' := mapsTo_shift_omegaSpace a b' k hωb'
    rcases not_altLt_iff_altLe.mp (fun hlt ↦ hωb' k ⟨hka, hlt⟩) with heq | hlt
    · exact ⟨k, heq.symm⟩
    · have hpu : prefixWord u n = prefixWord b n :=
        (prefixWord_eq_of_altLe_of_prefixWord_eq (altLe_of_altLt hlt) (altLe_of_altLt hkb)
          (prefixWord_periodizeSeq b n)).trans (prefixWord_periodizeSeq b n)
      set p := prefixWord b n
      have hu_eq : prependWord p (shift n u) = u := by rw [← hpu, prependWord_prefixWord_shift]
      have h1 : altLt (prependWord p b') (prependWord p (shift n u)) := by
        rw [← periodizeSeq_eq_prependWord b n, hu_eq]; exact hlt
      have h2 : altLt (prependWord p (shift n u)) (prependWord p (shift n b)) := by
        rw [hu_eq, prependWord_prefixWord_shift b n]; exact hkb
      exact (hu_mem n ⟨altLt_trans hna ((altLt_prependWord_iff_of_odd hodd p _ _).mp h2),
        (altLt_prependWord_iff_of_odd hodd p _ _).mp h1⟩).elim
  · exact hωb k (hk ▸ ⟨hab', hb'b⟩)

private theorem countable_symmDiff_periodizeSeq_right {a b : ℕ → Sym} {n : ℕ}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hn : 1 ≤ n)
    (hna : altLt a (shift n b)) (hnb : altLt (shift n b) b) :
    (symmDiff (omegaSpace a (periodizeSeq b n)) (omegaSpace a b)).Countable := by
  rcases Nat.even_or_odd n with heven | hodd
  · rw [← omegaSpace_eq_periodizeSeq_right_of_even hn heven hna hnb, symmDiff_self]
    exact countable_empty
  · obtain ⟨hsub, hsdiff⟩ := omegaSpace_sdiff_periodizeSeq_right_of_odd ha0 hb0 hn hodd hna hnb
    have hsymm : symmDiff (omegaSpace a (periodizeSeq b n)) (omegaSpace a b) =
        omegaSpace a (periodizeSeq b n) \ omegaSpace a b := by
      rw [symmDiff_def, sdiff_eq_empty.mpr hsub]; exact union_empty _
    rw [hsymm, hsdiff]; exact (countable_preimages_shift _).mono fun _ h ↦ h.2

/-! ### 2. Right and left self-admissibility adjustments -/

private theorem isSelfAdmissibleRight_periodizeSeq_aux {b : ℕ → Sym} {n : ℕ}
    (hb0 : b 0 = .two) (hn : 1 ≤ n) (hn_lt : altLt (shift n b) b)
    (hn_no_two : ∀ r : ℕ, 1 ≤ r → r < n → ¬ ((shift r b) 0 = .two ∧ altLt (shift r b) b))
    (hn_odd_one : ∀ h : ℕ, 1 ≤ h → h < n → Odd h → (shift h b) 0 = .one →
      altLt (shift h b) (shift n b)) :
    IsSelfAdmissibleRight (periodizeSeq b n) := by
  set b' := periodizeSeq b n
  rw [isSelfAdmissibleRight_iff]
  refine ⟨(periodizeSeq_zero hn).trans hb0, fun m _ ⟨hm_head, hm_lt⟩ ↦ ?_⟩
  rw [shift_periodizeSeq_mod] at hm_head hm_lt
  set r := m % n
  have hrn : r < n := Nat.mod_lt m hn
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · rw [hr0, shift_zero] at hm_lt; exact altLt_irrefl b' hm_lt
  · have hrb_head : (shift r b) 0 = .two := by
      simpa [b', shift_apply, Nat.mod_eq_of_lt hrn] using hm_head
    have hbr : altLe b (shift r b) :=
      not_altLt_iff_altLe.mp fun hlt ↦ hn_no_two r hr_pos hrn ⟨hrb_head, hlt⟩
    let h := n - r
    have hh_pos : 1 ≤ h := by omega
    have hhn : h < n := by omega
    have hhr : h + r = n := Nat.sub_add_cancel (le_of_lt hrn)
    have hper_rb' : shift n (shift r b') = shift r b' := by
      rw [← shift_add, add_comm, shift_add, shift_periodizeSeq_self]
    have hw_lt : altWordLt (prefixWord (shift r b') n) (prefixWord b' n) :=
      altWordLt_prefixWord_of_shift_eq hn hper_rb' (shift_periodizeSeq_self b n) hm_lt
    have hp_rb' : prefixWord (shift r b') h = prefixWord (shift r b) h :=
      prefixWord_eq_iff.mpr fun j hj ↦ by
        simp [b', shift_apply, Nat.mod_eq_of_lt (by omega : r + j < n)]
    have hp_b' : prefixWord b' h = prefixWord b h :=
      prefixWord_eq_iff.mpr fun j hj ↦ by simp [b', Nat.mod_eq_of_lt (hj.trans hhn)]
    have hp_eq : prefixWord (shift r b) h = prefixWord b h := by
      refine altWordLe_antisymm ?_ (altWordLe_prefixWord_of_altLe hbr h)
      rw [← hp_rb', ← hp_b']; exact altWordLe_prefixWord_of_altLe (altLe_of_altLt hm_lt) h
    set p₁ := prefixWord b h
    have hrb'_decomp : shift r b' = prependWord p₁ b' := by
      conv_lhs => rw [← prependWord_prefixWord_shift (shift r b') h]
      rw [hp_rb', hp_eq, ← shift_add, add_comm r h, hhr, shift_periodizeSeq_self]
    have hb'_decomp : b' = prependWord p₁ (shift h b') := by
      conv_lhs => rw [← prependWord_prefixWord_shift b' h]
      rw [hp_b']
    have hrb_decomp : shift r b = prependWord p₁ (shift n b) := by
      conv_lhs => rw [← prependWord_prefixWord_shift (shift r b) h]
      rw [hp_eq, ← shift_add, add_comm r h, hhr]
    have hb_decomp : b = prependWord p₁ (shift h b) := (prependWord_prefixWord_shift b h).symm
    have hdiff_r : ∃ i < r, b' i ≠ shift h b' i := by
      obtain ⟨k, _, hk_step⟩ := hw_lt
      simp only [prefixWord_apply] at hk_step
      have hkh : h ≤ k.1 := not_lt.mp fun hlt ↦ by
        have heq := prefixWord_eq_iff.mp (hp_rb'.trans (hp_eq.trans hp_b'.symm)) k.1 hlt
        exact hk_step.elim (fun hs ↦ (heq ▸ hs.2).false) (fun hs ↦ (heq ▸ hs.2).false)
      refine ⟨k.1 - h, by omega, fun heq ↦ ?_⟩
      have hv1 : shift r b' k.1 = b' (k.1 - h) := by rw [hrb'_decomp, prependWord_ge _ _ hkh]
      have hv2 : b' k.1 = shift h b' (k.1 - h) := by
        conv_lhs => rw [hb'_decomp]
        rw [prependWord_ge _ _ hkh]
      have hsame := hv1.trans (heq.trans hv2.symm)
      exact hk_step.elim (fun hs ↦ (hsame ▸ hs.2).false) (fun hs ↦ (hsame ▸ hs.2).false)
    obtain ⟨i₀, hi₀r, hi₀_ne⟩ := hdiff_r
    have hp_b'_r : prefixWord b' r = prefixWord b r :=
      prefixWord_eq_iff.mpr fun j hj ↦ by simp [b', Nat.mod_eq_of_lt (hj.trans hrn)]
    have hp_hb'_r : prefixWord (shift h b') r = prefixWord (shift h b) r :=
      prefixWord_eq_iff.mpr fun j hj ↦ by
        simp [b', shift_apply, Nat.mod_eq_of_lt (by omega : h + j < n)]
    have hm' : altLt (prependWord p₁ b') (prependWord p₁ (shift h b')) := by
      rw [← hrb'_decomp, ← hb'_decomp]; exact hm_lt
    rcases Nat.even_or_odd h with heh | hoh
    · have hw_r : altWordLt (prefixWord b r) (prefixWord (shift h b) r) := by
        rw [← hp_b'_r, ← hp_hb'_r]
        exact altWordLt_prefixWord_of_lt
          ((altLt_prependWord_iff_of_even heh p₁ b' (shift h b')).mp hm') hi₀r hi₀_ne
      have hnh : altLt (shift n b) (shift h b) :=
        altLt_of_altWordLt_prefixWord (altWordLt_of_altWordLe_of_altWordLt
          (altWordLe_prefixWord_of_altLe (altLe_of_altLt hn_lt) r) hw_r)
      have hp' := (altLt_prependWord_iff_of_even heh p₁ (shift n b) (shift h b)).mpr hnh
      rw [← hrb_decomp, ← hb_decomp] at hp'
      exact hn_no_two r hr_pos hrn ⟨hrb_head, hp'⟩
    · have hw_r : altWordLt (prefixWord (shift h b) r) (prefixWord b r) := by
        rw [← hp_hb'_r, ← hp_b'_r]
        exact altWordLt_prefixWord_of_lt
          ((altLt_prependWord_iff_of_odd hoh p₁ b' (shift h b')).mp hm') hi₀r hi₀_ne.symm
      rcases Sym.eq_one_or_eq_two ((shift h b) 0) with hh1 | hh2
      · have hp' := (altLt_prependWord_iff_of_odd hoh p₁ (shift n b) (shift h b)).mpr
          (hn_odd_one h hh_pos hhn hoh hh1)
        rw [← hrb_decomp, ← hb_decomp] at hp'
        exact hn_no_two r hr_pos hrn ⟨hrb_head, hp'⟩
      · exact hn_no_two h hh_pos hhn ⟨hh2, altLt_of_altWordLt_prefixWord hw_r⟩

/-- Periodizing `b` (`b 0 = .two`) at its minimal positive self-admissibility violating time `n`
produces a right self-admissible sequence `periodizeSeq b n`. -/
theorem isSelfAdmissibleRight_periodizeSeq_of_min {b : ℕ → Sym} {n : ℕ}
    (hb0 : b 0 = .two) (hn : 1 ≤ n) (hn_head : (shift n b) 0 = .two) (hn_lt : altLt (shift n b) b)
    (hn_min : ∀ r : ℕ, 1 ≤ r → r < n → ¬ ((shift r b) 0 = .two ∧ altLt (shift r b) b)) :
    IsSelfAdmissibleRight (periodizeSeq b n) :=
  isSelfAdmissibleRight_periodizeSeq_aux hb0 hn hn_lt hn_min
    fun _ _ _ _ hh1 ↦ altLt_of_head_one_two hh1 hn_head

/-- When the minimal right self-admissibility violating time `n` is even, `n` is the least positive
even period of `periodizeSeq b n`. -/
theorem least_even_period_periodizeSeq_of_min {b : ℕ → Sym} {n : ℕ}
    (hb0 : b 0 = .two) (hn : 1 ≤ n) (heven : Even n) (hn_lt : altLt (shift n b) b)
    (hn_min : ∀ r : ℕ, 1 ≤ r → r < n → ¬ ((shift r b) 0 = .two ∧ altLt (shift r b) b)) :
    ∀ e : ℕ, 1 ≤ e → e < n → Even e → shift e (periodizeSeq b n) ≠ periodizeSeq b n := by
  classical
  set b' := periodizeSeq b n
  intro e he_pos hen he_even he_per
  have heb_head : (shift e b) 0 = .two := by
    have hbe : b e = b' e := by simp [b', Nat.mod_eq_of_lt hen]
    exact hbe.trans ((congr_fun he_per 0).trans ((periodizeSeq_zero hn).trans hb0))
  obtain ⟨m₀, hm₀_eq, hm₀_step⟩ := altLt_periodizeSeq_of_even_of_shift_altLt hn heven hn_lt
  have hnm₀ : n ≤ m₀ := not_lt.mp fun hlt ↦ by
    have heq : b m₀ = b' m₀ := by simp [b', Nat.mod_eq_of_lt hlt]
    exact hm₀_step.elim (fun h ↦ (heq ▸ h.2).false) (fun h ↦ (heq ▸ h.2).false)
  let k := m₀ - e
  have hek : e + k = m₀ := Nat.add_sub_of_le (le_of_lt (hen.trans_le hnm₀))
  have hkm₀ : k < m₀ := by omega
  refine hn_min e he_pos hen ⟨heb_head, k, fun j hj ↦ ?_, ?_⟩
  · exact (hm₀_eq (e + j) (by omega)).trans
      ((congr_fun he_per j).trans (hm₀_eq j (hj.trans hkm₀)).symm)
  · have h1 : shift e b k = b m₀ := by simp [shift_apply, hek]
    have h2 : b k = b' m₀ :=
      (hm₀_eq k hkm₀).trans ((congr_fun he_per k).symm.trans (hek ▸ rfl : shift e b' k = b' m₀))
    rw [h1, h2]
    rcases hm₀_step with ⟨hem, hlt_m⟩ | ⟨hom, hlt_m⟩
    · rw [← hek, Nat.even_add] at hem; exact Or.inl ⟨hem.mp he_even, hlt_m⟩
    · refine Or.inr ⟨?_, hlt_m⟩
      rcases Nat.even_or_odd k with hek' | hok'
      · exact (Nat.not_even_iff_odd.mpr hom (hek ▸ he_even.add hek')).elim
      · exact hok'

/-- Complete right self-admissibility adjustment theorem at a minimal violating time `n ≥ 1`. -/
theorem right_self_adjust_of_min {a b : ℕ → Sym} {n : ℕ}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hn : 1 ≤ n)
    (hn_head : (shift n b) 0 = .two) (hn_lt : altLt (shift n b) b)
    (hn_min : ∀ r : ℕ, 1 ≤ r → r < n → ¬ ((shift r b) 0 = .two ∧ altLt (shift r b) b)) :
    let b' := periodizeSeq b n
    IsSelfAdmissibleRight b' ∧
      (Even n → altLt b b' ∧ omegaSpace a b = omegaSpace a b' ∧
        ∀ e : ℕ, 1 ≤ e → e < n → Even e → shift e b' ≠ b') ∧
      (Odd n → altLt b' b ∧ omegaSpace a b ⊆ omegaSpace a b' ∧
        omegaSpace a b' \ omegaSpace a b = {ω ∈ omegaSpace a b' | ∃ k : ℕ, shift k ω = b'} ∧
        (omegaSpace a b' \ omegaSpace a b).Countable) ∧
      (symmDiff (omegaSpace a b') (omegaSpace a b)).Countable := by
  have hna : altLt a (shift n b) := altLt_of_head_one_two ha0 hn_head
  refine ⟨isSelfAdmissibleRight_periodizeSeq_of_min hb0 hn hn_head hn_lt hn_min,
    fun heven ↦ ⟨altLt_periodizeSeq_of_even_of_shift_altLt hn heven hn_lt,
      omegaSpace_eq_periodizeSeq_right_of_even hn heven hna hn_lt,
      least_even_period_periodizeSeq_of_min hb0 hn heven hn_lt hn_min⟩,
    fun hodd ↦ ?_, countable_symmDiff_periodizeSeq_right ha0 hb0 hn hna hn_lt⟩
  obtain ⟨hsub, hsdiff⟩ := omegaSpace_sdiff_periodizeSeq_right_of_odd ha0 hb0 hn hodd hna hn_lt
  exact ⟨altLt_periodizeSeq_of_odd_of_shift_altLt hn hodd hn_lt, hsub, hsdiff,
    hsdiff ▸ (countable_preimages_shift _).mono fun _ h ↦ h.2⟩

private theorem flipSym_eq_two_iff {s : Sym} : flipSym s = .two ↔ s = .one := by cases s <;> decide
private theorem flipSym_eq_one_iff {s : Sym} : flipSym s = .one ↔ s = .two := by cases s <;> decide
private theorem omegaSpace_eq_periodizeSeq_left_of_even {a b : ℕ → Sym} {n : ℕ}
    (hn : 1 ≤ n) (heven : Even n) (hna : altLt a (shift n a)) (hnb : altLt (shift n a) b) :
    omegaSpace a b = omegaSpace (periodizeSeq a n) b := by
  have heq := omegaSpace_eq_periodizeSeq_right_of_even (a := flipSeq b) (b := flipSeq a) hn heven
    (by rwa [shift_flipSeq, altLt_flipSeq_iff]) (by rwa [shift_flipSeq, altLt_flipSeq_iff])
  rw [periodizeSeq_flipSeq] at heq
  simpa only [preimage_flipSeq_omegaSpace] using congr_arg (fun s ↦ flipSeq ⁻¹' s) heq
private theorem omegaSpace_sdiff_periodizeSeq_left_of_odd {a b : ℕ → Sym} {n : ℕ}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hn : 1 ≤ n) (hodd : Odd n)
    (hna : altLt a (shift n a)) (hnb : altLt (shift n a) b) :
    omegaSpace a b ⊆ omegaSpace (periodizeSeq a n) b ∧
      omegaSpace (periodizeSeq a n) b \ omegaSpace a b =
        {ω ∈ omegaSpace (periodizeSeq a n) b | ∃ k : ℕ, shift k ω = periodizeSeq a n} := by
  have hflip := omegaSpace_sdiff_periodizeSeq_right_of_odd (a := flipSeq b) (b := flipSeq a)
    (by simp [flipSeq, hb0, flipSym]) (by simp [flipSeq, ha0, flipSym]) hn hodd
    (by rwa [shift_flipSeq, altLt_flipSeq_iff]) (by rwa [shift_flipSeq, altLt_flipSeq_iff])
  rw [periodizeSeq_flipSeq] at hflip
  refine ⟨fun ω hω ↦ mem_omegaSpace_flipSeq_iff.mp (hflip.1 (mem_omegaSpace_flipSeq_iff.mpr hω)),
    ext fun ω ↦ ?_⟩
  have hmem := Set.ext_iff.mp hflip.2 (flipSeq ω)
  simpa only [mem_sdiff, mem_omegaSpace_flipSeq_iff, mem_ofPred_eq, shift_flipSeq,
    flipSeq_inj] using hmem
private theorem countable_symmDiff_periodizeSeq_left {a b : ℕ → Sym} {n : ℕ}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hn : 1 ≤ n)
    (hna : altLt a (shift n a)) (hnb : altLt (shift n a) b) :
    (symmDiff (omegaSpace (periodizeSeq a n) b) (omegaSpace a b)).Countable := by
  rcases Nat.even_or_odd n with heven | hodd
  · rw [← omegaSpace_eq_periodizeSeq_left_of_even hn heven hna hnb, symmDiff_self]
    exact countable_empty
  · obtain ⟨hsub, hsdiff⟩ := omegaSpace_sdiff_periodizeSeq_left_of_odd ha0 hb0 hn hodd hna hnb
    have hsymm : symmDiff (omegaSpace (periodizeSeq a n) b) (omegaSpace a b) =
        omegaSpace (periodizeSeq a n) b \ omegaSpace a b := by
      rw [symmDiff_def, sdiff_eq_empty.mpr hsub]; exact union_empty _
    rw [hsymm, hsdiff]; exact (countable_preimages_shift _).mono fun _ h ↦ h.2

/-- Periodizing `a` (`a 0 = .one`) at its minimal positive left self-admissibility violating time
`n` produces a left self-admissible sequence `periodizeSeq a n`. -/
theorem isSelfAdmissibleLeft_periodizeSeq_of_min {a : ℕ → Sym} {n : ℕ}
    (ha0 : a 0 = .one) (hn : 1 ≤ n) (hn_head : (shift n a) 0 = .one) (hn_lt : altLt a (shift n a))
    (hn_min : ∀ r : ℕ, 1 ≤ r → r < n → ¬ ((shift r a) 0 = .one ∧ altLt a (shift r a))) :
    IsSelfAdmissibleLeft (periodizeSeq a n) := by
  rw [isSelfAdmissibleLeft_iff_flipSeq, ← periodizeSeq_flipSeq]
  exact isSelfAdmissibleRight_periodizeSeq_of_min (by simp [flipSeq, ha0, flipSym]) hn
    (flipSym_eq_two_iff.mpr hn_head) (by rwa [shift_flipSeq, altLt_flipSeq_iff])
    fun r hr1 hrn ⟨hr_head, hr_lt⟩ ↦ hn_min r hr1 hrn
      ⟨flipSym_eq_two_iff.mp hr_head, by rwa [shift_flipSeq, altLt_flipSeq_iff] at hr_lt⟩

/-- When the minimal left self-admissibility violating time `n` is even, `n` is the least positive
even period of `periodizeSeq a n`. -/
theorem least_even_period_left_periodizeSeq_of_min {a : ℕ → Sym} {n : ℕ}
    (ha0 : a 0 = .one) (hn : 1 ≤ n) (heven : Even n) (hn_lt : altLt a (shift n a))
    (hn_min : ∀ r : ℕ, 1 ≤ r → r < n → ¬ ((shift r a) 0 = .one ∧ altLt a (shift r a))) :
    ∀ e : ℕ, 1 ≤ e → e < n → Even e → shift e (periodizeSeq a n) ≠ periodizeSeq a n := by
  intro e he_pos hen he_even he_per
  apply least_even_period_periodizeSeq_of_min (b := flipSeq a) (by simp [flipSeq, ha0, flipSym])
    hn heven (by rwa [shift_flipSeq, altLt_flipSeq_iff])
    (fun r hr1 hrn ⟨hr_head, hr_lt⟩ ↦ hn_min r hr1 hrn
      ⟨flipSym_eq_two_iff.mp hr_head, by rwa [shift_flipSeq, altLt_flipSeq_iff] at hr_lt⟩)
    e he_pos hen he_even
  rw [periodizeSeq_flipSeq, shift_flipSeq, he_per]

/-- Complete left self-admissibility adjustment theorem at a minimal violating time `n ≥ 1`. -/
theorem left_self_adjust_of_min {a b : ℕ → Sym} {n : ℕ}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hn : 1 ≤ n)
    (hn_head : (shift n a) 0 = .one) (hn_lt : altLt a (shift n a))
    (hn_min : ∀ r : ℕ, 1 ≤ r → r < n → ¬ ((shift r a) 0 = .one ∧ altLt a (shift r a))) :
    let a' := periodizeSeq a n
    IsSelfAdmissibleLeft a' ∧
      (Even n → altLt a' a ∧ omegaSpace a b = omegaSpace a' b ∧
        ∀ e : ℕ, 1 ≤ e → e < n → Even e → shift e a' ≠ a') ∧
      (Odd n → altLt a a' ∧ omegaSpace a b ⊆ omegaSpace a' b ∧
        omegaSpace a' b \ omegaSpace a b = {ω ∈ omegaSpace a' b | ∃ k : ℕ, shift k ω = a'} ∧
        (omegaSpace a' b \ omegaSpace a b).Countable) ∧
      (symmDiff (omegaSpace a' b) (omegaSpace a b)).Countable := by
  have hnb : altLt (shift n a) b := altLt_of_head_one_two hn_head hb0
  refine ⟨isSelfAdmissibleLeft_periodizeSeq_of_min ha0 hn hn_head hn_lt hn_min,
    fun heven ↦ ⟨altLt_periodizeSeq_of_even_of_altLt_shift hn heven hn_lt,
      omegaSpace_eq_periodizeSeq_left_of_even hn heven hn_lt hnb,
      least_even_period_left_periodizeSeq_of_min ha0 hn heven hn_lt hn_min⟩,
    fun hodd ↦ ?_, countable_symmDiff_periodizeSeq_left ha0 hb0 hn hn_lt hnb⟩
  obtain ⟨hsub, hsdiff⟩ := omegaSpace_sdiff_periodizeSeq_left_of_odd ha0 hb0 hn hodd hn_lt hnb
  exact ⟨altLt_periodizeSeq_of_odd_of_altLt_shift hn hodd hn_lt, hsub, hsdiff,
    hsdiff ▸ (countable_preimages_shift _).mono fun _ h ↦ h.2⟩

/-- Minimal positive self-admissibility violating time of `b` (or `0` when none exists). -/
noncomputable def firstRightSelfViolatingTime (b : ℕ → Sym) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 1 ≤ n ∧ (shift n b) 0 = .two ∧ altLt (shift n b) b then Nat.find h else 0

/-- Right self-admissibility adjustment operator on `ℕ → Sym`. -/
noncomputable def rightSelfAdjust (b : ℕ → Sym) : ℕ → Sym := by
  classical
  exact if IsSelfAdmissibleRight b then b else periodizeSeq b (firstRightSelfViolatingTime b)
theorem rightSelfAdjust_def (b : ℕ → Sym) [Decidable (IsSelfAdmissibleRight b)] :
    rightSelfAdjust b =
      if IsSelfAdmissibleRight b then b else periodizeSeq b (firstRightSelfViolatingTime b) := by
  unfold rightSelfAdjust; classical split_ifs <;> rfl
@[simp, grind =]
theorem rightSelfAdjust_of_isSelfAdmissibleRight {b : ℕ → Sym} (hb : IsSelfAdmissibleRight b) :
    rightSelfAdjust b = b := by
  classical rw [rightSelfAdjust_def, ite_eq_left_iff.mpr fun h ↦ (h hb).elim]
theorem rightSelfAdjust_of_not_isSelfAdmissibleRight {b : ℕ → Sym}
    (hb : ¬ IsSelfAdmissibleRight b) :
    rightSelfAdjust b = periodizeSeq b (firstRightSelfViolatingTime b) := by
  classical rw [rightSelfAdjust_def, ite_eq_right_iff.mpr fun h ↦ (hb h).elim]

/-- Specification of `firstRightSelfViolatingTime b` when `b 0 = .two` and
`¬ IsSelfAdmissibleRight b`. -/
theorem firstRightSelfViolatingTime_spec {b : ℕ → Sym}
    (hb0 : b 0 = .two) (hnot : ¬ IsSelfAdmissibleRight b) :
    let n := firstRightSelfViolatingTime b
    1 ≤ n ∧ (shift n b) 0 = .two ∧ altLt (shift n b) b ∧
      (∀ r : ℕ, 1 ≤ r → r < n → ¬ ((shift r b) 0 = .two ∧ altLt (shift r b) b)) ∧
      rightSelfAdjust b = periodizeSeq b n := by
  classical
  have hex := (not_isSelfAdmissibleRight_iff hb0).mp hnot
  have hdef : firstRightSelfViolatingTime b = Nat.find hex := by
    unfold firstRightSelfViolatingTime; exact dite_eq_left hex
  obtain ⟨hn1, hn_head, hn_lt⟩ := hdef ▸ Nat.find_spec hex
  exact ⟨hn1, hn_head, hn_lt,
    fun r hr1 hrn hr ↦ Nat.find_min hex (hdef ▸ hrn) ⟨hr1, hr.1, hr.2⟩,
    rightSelfAdjust_of_not_isSelfAdmissibleRight hnot⟩

/-- For every `b` with `b 0 = .two`, `rightSelfAdjust b` is right self-admissible. -/
theorem isSelfAdmissibleRight_rightSelfAdjust {b : ℕ → Sym} (hb0 : b 0 = .two) :
    IsSelfAdmissibleRight (rightSelfAdjust b) := by
  classical
  by_cases hb : IsSelfAdmissibleRight b
  · rwa [rightSelfAdjust_of_isSelfAdmissibleRight hb]
  · obtain ⟨hn1, hn_head, hn_lt, hn_min, heq⟩ := firstRightSelfViolatingTime_spec hb0 hb
    exact heq ▸ isSelfAdmissibleRight_periodizeSeq_of_min hb0 hn1 hn_head hn_lt hn_min

/-- `rightSelfAdjust b` preserves `omegaSpace a b` up to a countable symmetric difference. -/
theorem countable_symmDiff_omegaSpace_rightSelfAdjust {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) :
    (symmDiff (omegaSpace a (rightSelfAdjust b)) (omegaSpace a b)).Countable := by
  classical
  by_cases hb : IsSelfAdmissibleRight b
  · rw [rightSelfAdjust_of_isSelfAdmissibleRight hb, symmDiff_self]; exact countable_empty
  · obtain ⟨hn1, hn_head, hn_lt, hn_min, heq⟩ := firstRightSelfViolatingTime_spec hb0 hb
    exact heq ▸ (right_self_adjust_of_min ha0 hb0 hn1 hn_head hn_lt hn_min).2.2.2

/-- Minimal positive left self-admissibility violating time of `a` (or `0` when none exists). -/
noncomputable def firstLeftSelfViolatingTime (a : ℕ → Sym) : ℕ :=
  firstRightSelfViolatingTime (flipSeq a)

/-- Left self-admissibility adjustment operator on `ℕ → Sym`. -/
noncomputable def leftSelfAdjust (a : ℕ → Sym) : ℕ → Sym :=
  flipSeq (rightSelfAdjust (flipSeq a))
theorem leftSelfAdjust_def (a : ℕ → Sym) [Decidable (IsSelfAdmissibleLeft a)] :
    leftSelfAdjust a =
      if IsSelfAdmissibleLeft a then a else periodizeSeq a (firstLeftSelfViolatingTime a) := by
  classical
  have hiff := @isSelfAdmissibleLeft_iff_flipSeq a
  rw [leftSelfAdjust, rightSelfAdjust_def]
  split_ifs
  · exact flipSeq_involutive a
  · tauto
  · tauto
  · rw [periodizeSeq_flipSeq, flipSeq_involutive]; rfl
@[simp, grind =]
theorem leftSelfAdjust_of_isSelfAdmissibleLeft {a : ℕ → Sym} (ha : IsSelfAdmissibleLeft a) :
    leftSelfAdjust a = a := by
  rw [leftSelfAdjust, rightSelfAdjust_of_isSelfAdmissibleRight
    (isSelfAdmissibleLeft_iff_flipSeq.mp ha), flipSeq_involutive]
theorem leftSelfAdjust_of_not_isSelfAdmissibleLeft {a : ℕ → Sym}
    (ha : ¬ IsSelfAdmissibleLeft a) :
    leftSelfAdjust a = periodizeSeq a (firstLeftSelfViolatingTime a) := by
  classical rw [leftSelfAdjust_def, ite_eq_right_iff.mpr fun h ↦ (ha h).elim]

/-- Specification of `firstLeftSelfViolatingTime a` when `a 0 = .one` and
`¬ IsSelfAdmissibleLeft a`. -/
theorem firstLeftSelfViolatingTime_spec {a : ℕ → Sym}
    (ha0 : a 0 = .one) (hnot : ¬ IsSelfAdmissibleLeft a) :
    let n := firstLeftSelfViolatingTime a
    1 ≤ n ∧ (shift n a) 0 = .one ∧ altLt a (shift n a) ∧
      (∀ r : ℕ, 1 ≤ r → r < n → ¬ ((shift r a) 0 = .one ∧ altLt a (shift r a))) ∧
      leftSelfAdjust a = periodizeSeq a n := by
  have hnot_f := fun hf ↦ hnot (isSelfAdmissibleLeft_iff_flipSeq.mpr hf)
  obtain ⟨hn1, hn_head, hn_lt, hn_min, _⟩ :=
    firstRightSelfViolatingTime_spec (by simp [flipSeq, ha0, flipSym]) hnot_f
  exact ⟨hn1, flipSym_eq_two_iff.mp hn_head, by rwa [shift_flipSeq, altLt_flipSeq_iff] at hn_lt,
    fun r hr1 hrn ⟨hr1', hr_lt⟩ ↦ hn_min r hr1 hrn
      ⟨flipSym_eq_two_iff.mpr hr1', by rwa [shift_flipSeq, altLt_flipSeq_iff]⟩,
    leftSelfAdjust_of_not_isSelfAdmissibleLeft hnot⟩

/-- For every `a` with `a 0 = .one`, `leftSelfAdjust a` is left self-admissible. -/
theorem isSelfAdmissibleLeft_leftSelfAdjust {a : ℕ → Sym} (ha0 : a 0 = .one) :
    IsSelfAdmissibleLeft (leftSelfAdjust a) :=
  isSelfAdmissibleRight_iff_flipSeq.mp
    (isSelfAdmissibleRight_rightSelfAdjust (by simp [flipSeq, ha0, flipSym]))

/-- `leftSelfAdjust a` preserves `omegaSpace a b` up to a countable symmetric difference. -/
theorem countable_symmDiff_omegaSpace_leftSelfAdjust {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) :
    (symmDiff (omegaSpace (leftSelfAdjust a) b) (omegaSpace a b)).Countable := by
  classical
  by_cases ha : IsSelfAdmissibleLeft a
  · rw [leftSelfAdjust_of_isSelfAdmissibleLeft ha, symmDiff_self]; exact countable_empty
  · obtain ⟨hn1, hn_head, hn_lt, hn_min, heq⟩ := firstLeftSelfViolatingTime_spec ha0 ha
    exact heq ▸ (left_self_adjust_of_min ha0 hb0 hn1 hn_head hn_lt hn_min).2.2.2

/-! ### 3. Weak-admissibility adjustments for self-admissible boundaries -/

/-- When `b` is right self-admissible, `b ∉ omegaSpace a b` iff some shift `n ≥ 1` has head `.one`
and strictly succeeds `a`. -/
theorem notMem_omegaSpace_right_iff {a b : ℕ → Sym} (hb : IsSelfAdmissibleRight b) :
    b ∉ omegaSpace a b ↔ ∃ n : ℕ, 1 ≤ n ∧ altLt a (shift n b) ∧ (shift n b) 0 = .one := by
  rw [mem_omegaSpace_iff]; push Not
  refine ⟨fun ⟨n, hna, hnb⟩ ↦ ?_, fun ⟨n, _, hna, hn1⟩ ↦ ⟨n, hna, altLt_of_head_one_two hn1 hb.1⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact (altLt_irrefl b (by simpa using hnb)).elim
  · rcases Sym.eq_one_or_eq_two ((shift n b) 0) with hn1 | hn2
    · exact ⟨n, hn_pos, hna, hn1⟩
    · exact ((isSelfAdmissibleRight_iff.mp hb).2 n hn_pos ⟨hn2, hnb⟩).elim

/-- When `a` is left self-admissible, `a ∉ omegaSpace a b` iff some shift `n ≥ 1` has head `.two`
and strictly precedes `b`. -/
theorem notMem_omegaSpace_left_iff {a b : ℕ → Sym} (ha : IsSelfAdmissibleLeft a) :
    a ∉ omegaSpace a b ↔ ∃ n : ℕ, 1 ≤ n ∧ altLt (shift n a) b ∧ (shift n a) 0 = .two := by
  rw [mem_omegaSpace_iff]; push Not
  refine ⟨fun ⟨n, hna, hnb⟩ ↦ ?_, fun ⟨n, _, hnb, hn2⟩ ↦ ⟨n, altLt_of_head_one_two ha.1 hn2, hnb⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact (altLt_irrefl a (by simpa using hna)).elim
  · rcases Sym.eq_one_or_eq_two ((shift n a) 0) with hn1 | hn2
    · exact ((isSelfAdmissibleLeft_iff.mp ha).2 n hn_pos ⟨hn1, hna⟩).elim
    · exact ⟨n, hn_pos, hnb, hn2⟩

/-- Right weak-admissibility adjustment step for self-admissible `(a, b)` at minimal `n ≥ 1`. -/
theorem selfAdmissible_right_adjust_of_min {a b : ℕ → Sym} {n : ℕ}
    (ha : IsSelfAdmissibleLeft a) (hb : IsSelfAdmissibleRight b) (hn : 1 ≤ n)
    (hn_lt : altLt a (shift n b)) (hn_head : (shift n b) 0 = .one)
    (hn_min : ∀ r : ℕ, 1 ≤ r → r < n → ¬ (altLt a (shift r b) ∧ (shift r b) 0 = .one)) :
    let v' := periodizeSeq b n
    IsSelfAdmissibleRight v' ∧
      (Even n → altLt b v' ∧ omegaSpace a v' = omegaSpace a b) ∧
      (Odd n → altLt v' b ∧ omegaSpace a b ⊆ omegaSpace a v' ∧
        omegaSpace a v' \ omegaSpace a b = {ω ∈ omegaSpace a v' | ∃ k : ℕ, shift k ω = v'}) ∧
      (symmDiff (omegaSpace a v') (omegaSpace a b)).Countable := by
  have hnb : altLt (shift n b) b := altLt_of_head_one_two hn_head hb.1
  have hv'_self : IsSelfAdmissibleRight (periodizeSeq b n) :=
    isSelfAdmissibleRight_periodizeSeq_aux hb.1 hn hnb
      (fun r hr1 _ ↦ (isSelfAdmissibleRight_iff.mp hb).2 r hr1)
      fun h hh1 hhn _ hh_one ↦ altLt_of_altLe_of_altLt
        (not_altLt_iff_altLe.mp fun hlt ↦ hn_min h hh1 hhn ⟨hlt, hh_one⟩) hn_lt
  refine ⟨hv'_self, fun heven ↦ ⟨altLt_periodizeSeq_of_even_of_shift_altLt hn heven hnb,
    (omegaSpace_eq_periodizeSeq_right_of_even hn heven hn_lt hnb).symm⟩, fun hodd ↦ ?_,
    countable_symmDiff_periodizeSeq_right ha.1 hb.1 hn hn_lt hnb⟩
  obtain ⟨hsub, hsdiff⟩ := omegaSpace_sdiff_periodizeSeq_right_of_odd ha.1 hb.1 hn hodd hn_lt hnb
  exact ⟨altLt_periodizeSeq_of_odd_of_shift_altLt hn hodd hnb, hsub, hsdiff⟩

/-- Left weak-admissibility adjustment step for self-admissible `(a, b)` at minimal `n ≥ 1`. -/
theorem selfAdmissible_left_adjust_of_min {a b : ℕ → Sym} {n : ℕ}
    (ha : IsSelfAdmissibleLeft a) (hb : IsSelfAdmissibleRight b) (hn : 1 ≤ n)
    (hn_lt : altLt (shift n a) b) (hn_head : (shift n a) 0 = .two)
    (hn_min : ∀ r : ℕ, 1 ≤ r → r < n → ¬ (altLt (shift r a) b ∧ (shift r a) 0 = .two)) :
    let u' := periodizeSeq a n
    IsSelfAdmissibleLeft u' ∧
      (Even n → altLt u' a ∧ omegaSpace u' b = omegaSpace a b) ∧
      (Odd n → altLt a u' ∧ omegaSpace a b ⊆ omegaSpace u' b ∧
        omegaSpace u' b \ omegaSpace a b = {ω ∈ omegaSpace u' b | ∃ k : ℕ, shift k ω = u'}) ∧
      (symmDiff (omegaSpace u' b) (omegaSpace a b)).Countable := by
  have hna : altLt a (shift n a) := altLt_of_head_one_two ha.1 hn_head
  have hu'_self : IsSelfAdmissibleLeft (periodizeSeq a n) := by
    rw [isSelfAdmissibleLeft_iff_flipSeq, ← periodizeSeq_flipSeq]
    exact (selfAdmissible_right_adjust_of_min (a := flipSeq b) (b := flipSeq a)
      (isSelfAdmissibleRight_iff_flipSeq.mp hb) (isSelfAdmissibleLeft_iff_flipSeq.mp ha) hn
      (by rwa [shift_flipSeq, altLt_flipSeq_iff]) (flipSym_eq_one_iff.mpr hn_head)
      fun r hr1 hrn ⟨h1, h2⟩ ↦ hn_min r hr1 hrn
        ⟨by rwa [shift_flipSeq, altLt_flipSeq_iff] at h1, flipSym_eq_one_iff.mp h2⟩).1
  refine ⟨hu'_self, fun heven ↦ ⟨altLt_periodizeSeq_of_even_of_altLt_shift hn heven hna,
    (omegaSpace_eq_periodizeSeq_left_of_even hn heven hna hn_lt).symm⟩, fun hodd ↦ ?_,
    countable_symmDiff_periodizeSeq_left ha.1 hb.1 hn hna hn_lt⟩
  obtain ⟨hsub, hsdiff⟩ := omegaSpace_sdiff_periodizeSeq_left_of_odd ha.1 hb.1 hn hodd hna hn_lt
  exact ⟨altLt_periodizeSeq_of_odd_of_altLt_shift hn hodd hna, hsub, hsdiff⟩

/-! ### 4. Finite termination to a weak-admissible pair and prefix preservation -/

private theorem countable_symmDiff_trans {α : Type*} {s t u : Set α}
    (hst : (symmDiff s t).Countable) (htu : (symmDiff t u).Countable) :
    (symmDiff s u).Countable := by
  refine (hst.union htu).mono fun x hx ↦ ?_
  simp only [symmDiff_def, mem_union, mem_sdiff] at hx ⊢; by_cases hxt : x ∈ t <;> tauto

/-- Minimal positive right weak-admissibility violating time of `b` against `a` (or `0`). -/
noncomputable def firstRightWeakViolatingTime (a b : ℕ → Sym) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 1 ≤ n ∧ altLt a (shift n b) ∧ (shift n b) 0 = .one then Nat.find h else 0

/-- One step of right weak-admissibility adjustment of `b` against fixed `a`. -/
noncomputable def rightWeakStep (a b : ℕ → Sym) : ℕ → Sym := by
  classical
  exact if b ∈ omegaSpace a b then b else periodizeSeq b (firstRightWeakViolatingTime a b)
theorem rightWeakStep_def (a b : ℕ → Sym) [Decidable (b ∈ omegaSpace a b)] :
    rightWeakStep a b =
      if b ∈ omegaSpace a b then b else periodizeSeq b (firstRightWeakViolatingTime a b) := by
  unfold rightWeakStep; classical split_ifs <;> rfl
@[simp, grind =]
theorem rightWeakStep_of_mem {a b : ℕ → Sym} (h : b ∈ omegaSpace a b) :
    rightWeakStep a b = b := by
  classical rw [rightWeakStep_def, ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
private theorem firstRightWeakViolatingTime_spec {a b : ℕ → Sym}
    (hb : IsSelfAdmissibleRight b) (hnot : b ∉ omegaSpace a b) :
    let n := firstRightWeakViolatingTime a b
    1 ≤ n ∧ altLt a (shift n b) ∧ (shift n b) 0 = .one ∧
      (∀ r : ℕ, 1 ≤ r → r < n → ¬ (altLt a (shift r b) ∧ (shift r b) 0 = .one)) ∧
      rightWeakStep a b = periodizeSeq b n := by
  classical
  have hex := (notMem_omegaSpace_right_iff hb).mp hnot
  have hdef : firstRightWeakViolatingTime a b = Nat.find hex := by
    unfold firstRightWeakViolatingTime; exact dite_eq_left hex
  obtain ⟨hn1, hn_lt, hn_head⟩ := hdef ▸ Nat.find_spec hex
  exact ⟨hn1, hn_lt, hn_head,
    fun r hr1 hrn hr ↦ Nat.find_min hex (hdef ▸ hrn) ⟨hr1, hr.1, hr.2⟩,
    by rw [rightWeakStep_def, ite_eq_right_iff.mpr fun hc ↦ (hnot hc).elim]⟩
private theorem periodizeSeq_periodizeSeq_of_le (u : ℕ → Sym) {q r : ℕ}
    (hr : 1 ≤ r) (hrq : r ≤ q) :
    periodizeSeq (periodizeSeq u q) r = periodizeSeq u r := by
  ext k; simp [periodizeSeq_def, Nat.mod_eq_of_lt ((Nat.mod_lt k hr).trans_le hrq)]
private theorem next_violating_lt_and_same_parity {a z : ℕ → Sym} {n₁ : ℕ}
    (hb : IsSelfAdmissibleRight z) (hn₁ : 1 ≤ n₁)
    (hn₁_min : ∀ r : ℕ, 1 ≤ r → r < n₁ → ¬ (altLt a (shift r z) ∧ (shift r z) 0 = .one))
    (hn₁_head : (shift n₁ z) 0 = .one)
    (hnot2 : periodizeSeq z n₁ ∉ omegaSpace a (periodizeSeq z n₁))
    (hz'_self : IsSelfAdmissibleRight (periodizeSeq z n₁)) :
    let n₂ := firstRightWeakViolatingTime a (periodizeSeq z n₁)
    1 ≤ n₂ ∧ n₂ < n₁ ∧ (Even n₁ ↔ Even n₂) := by
  set z' := periodizeSeq z n₁
  obtain ⟨hn₂_pos, hn₂_lt_a, hn₂_head, hn₂_min, _⟩ :=
    firstRightWeakViolatingTime_spec hz'_self hnot2
  set n₂ := firstRightWeakViolatingTime a z'
  have hn₂_lt_n₁ : n₂ < n₁ := by
    let r := n₂ % n₁
    have hrn₁ : r < n₁ := Nat.mod_lt n₂ hn₁
    have hshift_eq : shift r z' = shift n₂ z' := (shift_periodizeSeq_mod z n₁ n₂).symm
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · have htwo : (shift n₂ z') 0 = .two := by rw [← hshift_eq, hr0, shift_zero]; exact hz'_self.1
      exact nomatch hn₂_head.symm.trans htwo
    · by_contra hge
      exact hn₂_min r hr_pos (hrn₁.trans_le (not_lt.mp hge))
        ⟨hshift_eq ▸ hn₂_lt_a, hshift_eq ▸ hn₂_head⟩
  have hz_head : (shift n₂ z) 0 = .one := by
    simpa [z', shift_apply, Nat.mod_eq_of_lt hn₂_lt_n₁] using hn₂_head
  have hzz'_shift : altLt (shift n₂ z) (shift n₂ z') := altLt_of_altLe_of_altLt
    (not_altLt_iff_altLe.mp fun hlt ↦ hn₁_min n₂ hn₂_pos hn₂_lt_n₁ ⟨hlt, hz_head⟩) hn₂_lt_a
  have hp₀ : prefixWord z' n₂ = prefixWord z n₂ :=
    prefixWord_eq_iff.mpr fun j hj ↦ by simp [z', Nat.mod_eq_of_lt (hj.trans hn₂_lt_n₁)]
  set p₀ := prefixWord z n₂
  have hz_eq : prependWord p₀ (shift n₂ z) = z := prependWord_prefixWord_shift z n₂
  have hz'_eq : prependWord p₀ (shift n₂ z') = z' := by rw [← hp₀, prependWord_prefixWord_shift]
  have hnb : altLt (shift n₁ z) z := altLt_of_head_one_two hn₁_head hb.1
  refine ⟨hn₂_pos, hn₂_lt_n₁, ?_⟩
  rcases Nat.even_or_odd n₁ with he₁ | ho₁
  · have hzz' := altLt_periodizeSeq_of_even_of_shift_altLt hn₁ he₁ hnb
    refine ⟨fun _ ↦ ?_, fun _ ↦ he₁⟩
    rcases Nat.even_or_odd n₂ with he₂ | ho₂
    · exact he₂
    · have hrev := (altLt_prependWord_iff_of_odd ho₂ p₀ (shift n₂ z') (shift n₂ z)).mpr hzz'_shift
      rw [hz'_eq, hz_eq] at hrev; exact (altLt_asymm hzz' hrev).elim
  · have hz'z := altLt_periodizeSeq_of_odd_of_shift_altLt hn₁ ho₁ hnb
    refine ⟨fun he₁ ↦ (Nat.not_even_iff_odd.mpr ho₁ he₁).elim, fun he₂ ↦ ?_⟩
    have hpres := (altLt_prependWord_iff_of_even he₂ p₀ (shift n₂ z) (shift n₂ z')).mpr hzz'_shift
    rw [hz_eq, hz'_eq] at hpres; exact (altLt_asymm hz'z hpres).elim
private theorem odd_of_even_iff {m n : ℕ} (h : Even m ↔ Even n) (ho : Odd m) : Odd n := by
  rcases Nat.even_or_odd n with he | ho'
  · exact (Nat.not_even_iff_odd.mpr ho (h.mpr he)).elim
  · exact ho'

/-- Iterated right weak-admissibility adjustment of `b` against fixed `a`. -/
noncomputable def weakAdjustRight (a b : ℕ → Sym) : ℕ → Sym :=
  (rightWeakStep a)^[firstRightWeakViolatingTime a b] (rightWeakStep a b)
theorem weakAdjustRight_def (a b : ℕ → Sym) :
    weakAdjustRight a b =
      (rightWeakStep a)^[firstRightWeakViolatingTime a b] (rightWeakStep a b) := by rfl
@[simp, grind =]
theorem weakAdjustRight_of_mem {a b : ℕ → Sym} (h : b ∈ omegaSpace a b) :
    weakAdjustRight a b = b := by
  rw [weakAdjustRight_def, rightWeakStep_of_mem h]
  exact Function.iterate_fixed (rightWeakStep_of_mem h) _
private theorem iterate_rightWeakStep_spec {a : ℕ → Sym} (ha : IsSelfAdmissibleLeft a) :
    ∀ (fuel : ℕ) {w : ℕ → Sym}, IsSelfAdmissibleRight w → w ∉ omegaSpace a w →
      firstRightWeakViolatingTime a w ≤ fuel + 1 →
      let q := firstRightWeakViolatingTime a w
      let v := (rightWeakStep a)^[fuel] (rightWeakStep a w)
      IsSelfAdmissibleRight v ∧ v ∈ omegaSpace a v ∧
        (symmDiff (omegaSpace a v) (omegaSpace a w)).Countable ∧
        ∃ p : ℕ, 1 ≤ p ∧ p ≤ q ∧ (Even q ↔ Even p) ∧ v = periodizeSeq w p ∧
          (Even q → altLt w v ∧ omegaSpace a v = omegaSpace a w) ∧
          (Odd q → altLt v w ∧ omegaSpace a w ⊆ omegaSpace a v) := by
  intro fuel; induction fuel with
  | zero =>
    intro w hw hnot hq_le
    obtain ⟨hq1, hq_lt, hq_head, hq_min, hstep⟩ := firstRightWeakViolatingTime_spec hw hnot
    set q := firstRightWeakViolatingTime a w
    have hq_eq : q = 1 := by omega
    obtain ⟨hz_self, _, hodd_z, hcnt_z⟩ :=
      selfAdmissible_right_adjust_of_min ha hw hq1 hq_lt hq_head hq_min
    set z := periodizeSeq w q
    have hz_per : shift 1 z = z := by simp [z, hq_eq]
    have hz_mem : z ∈ omegaSpace a z := by
      by_contra hnot_z
      obtain ⟨n, _, _, hn1⟩ := (notMem_omegaSpace_right_iff hz_self).mp hnot_z
      rw [shift_mod_of_shift_eq hz_per n, Nat.mod_one, shift_zero] at hn1
      exact nomatch hn1.symm.trans hz_self.1
    simp only [Function.iterate_zero, id_eq, hstep]
    exact ⟨hz_self, hz_mem, hcnt_z, q, hq1, le_rfl, Iff.rfl, rfl,
      fun he ↦ (Nat.not_even_one (hq_eq ▸ he)).elim, fun ho ↦ ⟨(hodd_z ho).1, (hodd_z ho).2.1⟩⟩
  | succ fuel ih =>
    intro w hw hnot hq_le
    obtain ⟨hq1, hq_lt, hq_head, hq_min, hstep⟩ := firstRightWeakViolatingTime_spec hw hnot
    set q := firstRightWeakViolatingTime a w
    obtain ⟨hz_self, heven_z, hodd_z, hcnt_z⟩ :=
      selfAdmissible_right_adjust_of_min ha hw hq1 hq_lt hq_head hq_min
    set z := periodizeSeq w q
    classical
    by_cases hz_mem : z ∈ omegaSpace a z
    · rw [hstep, Function.iterate_fixed (rightWeakStep_of_mem hz_mem) (fuel + 1)]
      exact ⟨hz_self, hz_mem, hcnt_z, q, hq1, le_rfl, Iff.rfl, rfl,
        fun he ↦ heven_z he, fun ho ↦ ⟨(hodd_z ho).1, (hodd_z ho).2.1⟩⟩
    · obtain ⟨hr1, hrq, hpar⟩ :=
        next_violating_lt_and_same_parity hw hq1 hq_min hq_head hz_mem hz_self
      change firstRightWeakViolatingTime a z < q at hrq; change q ≤ fuel + 2 at hq_le
      rw [hstep, Function.iterate_succ_apply]
      obtain ⟨hv_self, hv_mem, hcnt_vz, p, hp1, hp_le, hpar_p, hv_eq, heven_v, hodd_v⟩ :=
        ih hz_self hz_mem (by omega)
      have hpq : p ≤ q := hp_le.trans (le_of_lt hrq)
      refine ⟨hv_self, hv_mem, countable_symmDiff_trans hcnt_vz hcnt_z,
        p, hp1, hpq, hpar.trans hpar_p,
        hv_eq.trans (periodizeSeq_periodizeSeq_of_le w hp1 hpq),
        fun he ↦ ⟨altLt_trans (heven_z he).1 (heven_v (hpar.mp he)).1,
          (heven_v (hpar.mp he)).2.trans (heven_z he).2⟩,
        fun ho ↦ ⟨altLt_trans (hodd_v (odd_of_even_iff hpar ho)).1 (hodd_z ho).1,
          (hodd_z ho).2.1.trans (hodd_v (odd_of_even_iff hpar ho)).2⟩⟩

/-- Complete specification of `weakAdjustRight a b` for self-admissible `(a, b)`. -/
theorem weakAdjustRight_spec {a b : ℕ → Sym}
    (ha : IsSelfAdmissibleLeft a) (hb : IsSelfAdmissibleRight b) :
    let v := weakAdjustRight a b
    IsSelfAdmissibleRight v ∧ v ∈ omegaSpace a v ∧
      (symmDiff (omegaSpace a v) (omegaSpace a b)).Countable ∧
      (b ∈ omegaSpace a b → v = b) ∧
      (b ∉ omegaSpace a b →
        ∃ p : ℕ, 1 ≤ p ∧ p ≤ firstRightWeakViolatingTime a b ∧
          (Even (firstRightWeakViolatingTime a b) ↔ Even p) ∧ v = periodizeSeq b p ∧
          (Even (firstRightWeakViolatingTime a b) → altLt b v ∧ omegaSpace a v = omegaSpace a b) ∧
          (Odd (firstRightWeakViolatingTime a b) →
            altLt v b ∧ omegaSpace a b ⊆ omegaSpace a v)) := by
  classical
  by_cases hmem : b ∈ omegaSpace a b
  · rw [weakAdjustRight_of_mem hmem]
    exact ⟨hb, hmem, by rw [symmDiff_self]; exact countable_empty,
      fun _ ↦ rfl, fun hn ↦ (hn hmem).elim⟩
  · obtain ⟨hv_self, hv_mem, hcnt, hp⟩ :=
      iterate_rightWeakStep_spec ha (firstRightWeakViolatingTime a b) hb hmem (Nat.le_succ _)
    exact ⟨hv_self, hv_mem, hcnt, fun hm ↦ (hmem hm).elim, fun _ ↦ hp⟩

/-- Iterated left weak-admissibility adjustment of `a` against fixed `b`. -/
noncomputable def weakAdjustLeft (a b : ℕ → Sym) : ℕ → Sym :=
  flipSeq (weakAdjustRight (flipSeq b) (flipSeq a))
@[simp, grind =]
theorem weakAdjustLeft_of_mem {a b : ℕ → Sym} (h : a ∈ omegaSpace a b) :
    weakAdjustLeft a b = a := by
  rw [weakAdjustLeft, weakAdjustRight_of_mem (mem_omegaSpace_flipSeq_iff.mpr h),
    flipSeq_involutive]

/-- Complete specification of `weakAdjustLeft a b` for self-admissible `(a, b)`. -/
theorem weakAdjustLeft_spec {a b : ℕ → Sym}
    (ha : IsSelfAdmissibleLeft a) (hb : IsSelfAdmissibleRight b) :
    let u := weakAdjustLeft a b
    IsSelfAdmissibleLeft u ∧ u ∈ omegaSpace u b ∧ omegaSpace a b ⊆ omegaSpace u b ∧
      (symmDiff (omegaSpace u b) (omegaSpace a b)).Countable ∧
      (u = a ∨ (altLt u a ∧ omegaSpace u b = omegaSpace a b ∧
          ∃ p : ℕ, 1 ≤ p ∧ Even p ∧ u = periodizeSeq a p) ∨
        (altLt a u ∧ ∃ p : ℕ, 1 ≤ p ∧ Odd p ∧ u = periodizeSeq a p)) := by
  dsimp only [weakAdjustLeft]
  obtain ⟨hv_self, hv_mem, hcnt_f, hmem_eq, hnot_ex⟩ :=
    weakAdjustRight_spec (isSelfAdmissibleRight_iff_flipSeq.mp hb)
      (isSelfAdmissibleLeft_iff_flipSeq.mp ha)
  set vf := weakAdjustRight (flipSeq b) (flipSeq a)
  have hu_self : IsSelfAdmissibleLeft (flipSeq vf) := isSelfAdmissibleRight_iff_flipSeq.mp hv_self
  have hmem_conv : ∀ ω : ℕ → Sym, ω ∈ omegaSpace (flipSeq vf) b ↔
      flipSeq ω ∈ omegaSpace (flipSeq b) vf := fun ω ↦ by
    have h := @mem_omegaSpace_flipSeq_iff (flipSeq vf) b ω; rwa [flipSeq_involutive, iff_comm] at h
  have hu_mem : flipSeq vf ∈ omegaSpace (flipSeq vf) b :=
    (hmem_conv (flipSeq vf)).mpr (by rwa [flipSeq_involutive])
  have hcnt : (symmDiff (omegaSpace (flipSeq vf) b) (omegaSpace a b)).Countable := by
    refine (hcnt_f.image flipSeq).mono fun ω hω ↦ ?_
    refine ⟨flipSeq ω, ?_, flipSeq_involutive ω⟩
    simp only [symmDiff_def, mem_union, mem_sdiff] at hω ⊢
    have h1 := (hmem_conv ω).symm; have h2 := @mem_omegaSpace_flipSeq_iff a b ω; tauto
  classical
  by_cases hamem : a ∈ omegaSpace a b
  · have hueq : flipSeq vf = a := by
      rw [hmem_eq (mem_omegaSpace_flipSeq_iff.mpr hamem), flipSeq_involutive]
    exact ⟨hu_self, hu_mem, hueq ▸ Subset.rfl, hcnt, Or.inl hueq⟩
  · obtain ⟨p, hp1, _, hpar, hveq, hev, hod⟩ :=
      hnot_ex fun h ↦ hamem (mem_omegaSpace_flipSeq_iff.mp h)
    have hueq : flipSeq vf = periodizeSeq a p := by
      rw [hveq, periodizeSeq_flipSeq, flipSeq_involutive]
    rcases Nat.even_or_odd (firstRightWeakViolatingTime (flipSeq b) (flipSeq a)) with he | ho
    · obtain ⟨hlt_f, hom_f⟩ := hev he
      have homeq : omegaSpace (flipSeq vf) b = omegaSpace a b :=
        ext fun ω ↦ by rw [hmem_conv, hom_f, mem_omegaSpace_flipSeq_iff]
      exact ⟨hu_self, hu_mem, homeq.symm.subset, hcnt, Or.inr (Or.inl
        ⟨by rwa [← flipSeq_involutive a, altLt_flipSeq_iff],
          homeq, p, hp1, hpar.mp he, hueq⟩)⟩
    · obtain ⟨hlt_f, hsub_f⟩ := hod ho
      exact ⟨hu_self, hu_mem,
        fun ω hω ↦ (hmem_conv ω).mpr (hsub_f (mem_omegaSpace_flipSeq_iff.mpr hω)), hcnt,
        Or.inr (Or.inr ⟨by rwa [← flipSeq_involutive a, altLt_flipSeq_iff],
          p, hp1, odd_of_even_iff hpar ho, hueq⟩)⟩

/-- Combined weak-admissibility adjustment of a self-admissible pair `(a, b)`. -/
noncomputable def weakAdjustPair (a b : ℕ → Sym) : (ℕ → Sym) × (ℕ → Sym) :=
  let v := weakAdjustRight a b; (weakAdjustLeft a v, v)
theorem weakAdjustPair_def (a b : ℕ → Sym) :
    weakAdjustPair a b = (weakAdjustLeft a (weakAdjustRight a b), weakAdjustRight a b) := by rfl
@[simp, grind =]
theorem weakAdjustPair_of_isWeakAdmissible {a b : ℕ → Sym} (h : IsWeakAdmissible a b) :
    weakAdjustPair a b = (a, b) := by
  rw [weakAdjustPair_def, weakAdjustRight_of_mem h.2, weakAdjustLeft_of_mem h.1]

/-- For every self-admissible pair `(a, b)`, `weakAdjustPair a b` is weak-admissible and
self-admissible with countable symmetric difference and monotone boundary motion. -/
theorem weakAdjustPair_spec {a b : ℕ → Sym}
    (ha : IsSelfAdmissibleLeft a) (hb : IsSelfAdmissibleRight b) :
    let uv := weakAdjustPair a b
    IsSelfAdmissibleLeft uv.1 ∧ IsSelfAdmissibleRight uv.2 ∧ IsWeakAdmissible uv.1 uv.2 ∧
      (symmDiff (omegaSpace uv.1 uv.2) (omegaSpace a b)).Countable ∧
      (uv.2 = b ∨ (altLt b uv.2 ∧ omegaSpace a uv.2 = omegaSpace a b) ∨
        (altLt uv.2 b ∧ omegaSpace a b ⊆ omegaSpace a uv.2)) ∧
      (uv.1 = a ∨ (altLt uv.1 a ∧ omegaSpace uv.1 uv.2 = omegaSpace a uv.2) ∨
        (altLt a uv.1 ∧ omegaSpace a uv.2 ⊆ omegaSpace uv.1 uv.2)) := by
  obtain ⟨hv_self, hv_mem, hcnt_v, hmem_v, hnot_v⟩ := weakAdjustRight_spec ha hb
  obtain ⟨hu_self, hu_mem, hsub_u, hcnt_u, hdir_u⟩ :=
    weakAdjustLeft_spec ha (b := weakAdjustRight a b) hv_self
  refine ⟨hu_self, hv_self, ⟨hu_mem, hsub_u hv_mem⟩, countable_symmDiff_trans hcnt_u hcnt_v,
    ?_, ?_⟩
  · classical
    by_cases hm : b ∈ omegaSpace a b
    · exact Or.inl (hmem_v hm)
    · obtain ⟨_, _, _, _, _, hev, hod⟩ := hnot_v hm
      rcases Nat.even_or_odd (firstRightWeakViolatingTime a b) with he | ho
      · exact Or.inr (Or.inl (hev he))
      · exact Or.inr (Or.inr (hod ho))
  · rcases hdir_u with heq | ⟨hlt, homeq, _⟩ | ⟨hlt, _⟩
    · exact Or.inl heq
    · exact Or.inr (Or.inl ⟨hlt, homeq⟩)
    · exact Or.inr (Or.inr ⟨hlt, hsub_u⟩)

/-- For any self-admissible pair `(a, b)`, there exists a weak-admissible, self-admissible pair
`(u, v)` with countable symmetric difference of survivor spaces. -/
theorem exists_weakAdmissible_countable_symmDiff {a b : ℕ → Sym}
    (ha : IsSelfAdmissibleLeft a) (hb : IsSelfAdmissibleRight b) :
    ∃ u v : ℕ → Sym, u 0 = .one ∧ v 0 = .two ∧ IsSelfAdmissibleLeft u ∧ IsSelfAdmissibleRight v ∧
      IsWeakAdmissible u v ∧ (symmDiff (omegaSpace u v) (omegaSpace a b)).Countable := by
  obtain ⟨hu_self, hv_self, hweak, hcnt, _, _⟩ := weakAdjustPair_spec ha hb
  exact ⟨(weakAdjustPair a b).1, (weakAdjustPair a b).2, hu_self.1, hv_self.1, hu_self, hv_self,
    hweak, hcnt⟩

/-- Full boundary-adjustment operator for arbitrary `(a, b)` with `a 0 = .one` and `b 0 = .two`. -/
noncomputable def fullWeakAdjustPair (a b : ℕ → Sym) : (ℕ → Sym) × (ℕ → Sym) :=
  weakAdjustPair (leftSelfAdjust a) (rightSelfAdjust b)
theorem fullWeakAdjustPair_def (a b : ℕ → Sym) :
    fullWeakAdjustPair a b = weakAdjustPair (leftSelfAdjust a) (rightSelfAdjust b) := by rfl

/-- For any pair `(a, b)` with `a 0 = .one` and `b 0 = .two`, `fullWeakAdjustPair a b` is
weak-admissible and self-admissible with countable symmetric difference of survivor spaces. -/
theorem fullWeakAdjustPair_spec {a b : ℕ → Sym} (ha0 : a 0 = .one) (hb0 : b 0 = .two) :
    let uv := fullWeakAdjustPair a b
    uv.1 0 = .one ∧ uv.2 0 = .two ∧ IsSelfAdmissibleLeft uv.1 ∧ IsSelfAdmissibleRight uv.2 ∧
      IsWeakAdmissible uv.1 uv.2 ∧
      (symmDiff (omegaSpace uv.1 uv.2) (omegaSpace a b)).Countable := by
  have ha₁ := isSelfAdmissibleLeft_leftSelfAdjust ha0
  have hb₁ := isSelfAdmissibleRight_rightSelfAdjust hb0
  obtain ⟨hu_self, hv_self, hweak, hcnt_w, _, _⟩ := weakAdjustPair_spec ha₁ hb₁
  exact ⟨hu_self.1, hv_self.1, hu_self, hv_self, hweak,
    countable_symmDiff_trans hcnt_w (countable_symmDiff_trans
      (countable_symmDiff_omegaSpace_rightSelfAdjust ha₁.1 hb0)
      (countable_symmDiff_omegaSpace_leftSelfAdjust ha0 hb0))⟩

/-- Existential weak-admissibility reduction for arbitrary boundaries `a 0 = .one`, `b 0 = .two`. -/
theorem exists_weakAdmissible_countable_symmDiff_of_heads {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) :
    ∃ u v : ℕ → Sym, u 0 = .one ∧ v 0 = .two ∧ IsSelfAdmissibleLeft u ∧ IsSelfAdmissibleRight v ∧
      IsWeakAdmissible u v ∧ (symmDiff (omegaSpace u v) (omegaSpace a b)).Countable := by
  obtain ⟨hu0, hv0, hu_s, hv_s, hw, hc⟩ := fullWeakAdjustPair_spec ha0 hb0
  exact ⟨(fullWeakAdjustPair a b).1, (fullWeakAdjustPair a b).2, hu0, hv0, hu_s, hv_s, hw, hc⟩

/-! #### Quantitative prefix preservation for boundary adjustments -/

/-- If `ε 0 = .two` has no right self-admissibility violation before `N`, then `rightSelfAdjust ε`
shares its length-`N` prefix with `ε`. -/
theorem prefixWord_rightSelfAdjust_eq_of_no_violation {ε : ℕ → Sym} {N : ℕ}
    (hε0 : ε 0 = .two)
    (hno : ∀ m : ℕ, 1 ≤ m → m < N → ¬ ((shift m ε) 0 = .two ∧ altLt (shift m ε) ε)) :
    prefixWord (rightSelfAdjust ε) N = prefixWord ε N := by
  classical
  by_cases hε : IsSelfAdmissibleRight ε
  · rw [rightSelfAdjust_of_isSelfAdmissibleRight hε]
  · obtain ⟨hn1, hn_head, hn_lt, _, heq⟩ := firstRightSelfViolatingTime_spec hε0 hε
    have hN : N ≤ firstRightSelfViolatingTime ε :=
      not_lt.mp fun hlt ↦ hno _ hn1 hlt ⟨hn_head, hn_lt⟩
    rw [heq]; exact prefixWord_eq_iff.mpr fun k hk ↦ by simp [Nat.mod_eq_of_lt (hk.trans_le hN)]

/-- Quantitative prefix preservation for `rightSelfAdjust` when `b` has no right self-admissibility
violation before `N`. -/
theorem prefixWord_rightSelfAdjust_eq_of_prefix_eq {b ε : ℕ → Sym} {N : ℕ}
    (hno_b : ∀ m : ℕ, 1 ≤ m → m < N → ¬ ((shift m b) 0 = .two ∧ altLt (shift m b) b))
    (hε0 : ε 0 = .two) (hpref : prefixWord ε N = prefixWord b N) :
    prefixWord (rightSelfAdjust ε) N = prefixWord b N := by
  classical
  by_cases hε : IsSelfAdmissibleRight ε
  · rwa [rightSelfAdjust_of_isSelfAdmissibleRight hε]
  · obtain ⟨hn1, hn_head, hn_lt, _, heq⟩ := firstRightSelfViolatingTime_spec hε0 hε
    set n := firstRightSelfViolatingTime ε; rw [heq]
    rcases le_or_gt N n with hNn | hnN
    · exact (prefixWord_eq_iff.mpr fun k hk ↦ by
        simp [Nat.mod_eq_of_lt (hk.trans_le hNn)]).trans hpref
    · have hbn2 : (shift n b) 0 = .two := (prefixWord_eq_iff.mp hpref n hnN).symm.trans hn_head
      have hbnb : altLe b (shift n b) :=
        not_altLt_iff_altLe.mp fun hlt ↦ hno_b n hn1 hnN ⟨hbn2, hlt⟩
      have hp1 : prefixWord ε (N - n) = prefixWord b (N - n) :=
        prefixWord_eq_iff.mpr fun j hj ↦ prefixWord_eq_iff.mp hpref j (by omega)
      have hp2 : prefixWord (shift n ε) (N - n) = prefixWord (shift n b) (N - n) :=
        prefixWord_eq_iff.mpr fun j hj ↦ prefixWord_eq_iff.mp hpref (n + j) (by omega)
      have hw_eq : prefixWord b (N - n) = prefixWord (shift n b) (N - n) := by
        refine altWordLe_antisymm (altWordLe_prefixWord_of_altLe hbnb (N - n)) ?_
        rw [← hp2, ← hp1]; exact altWordLe_prefixWord_of_altLe (altLe_of_altLt hn_lt) (N - n)
      have hmod_b : ∀ k < N, b (k % n) = b k := fun k ↦ by
        induction k using Nat.strongRecOn with
        | ind k ih =>
          intro hkN; rcases lt_or_ge k n with hkn | hnk
          · rw [Nat.mod_eq_of_lt hkn]
          · have hmod_step : k % n = (k - n) % n := by
              conv_lhs => rw [← Nat.add_sub_of_le hnk, add_comm, Nat.add_mod_right]
            rw [hmod_step, ih (k - n) (by omega) (by omega)]
            simpa [shift_apply, Nat.add_sub_of_le hnk] using
              prefixWord_eq_iff.mp hw_eq (k - n) (by omega)
      exact prefixWord_eq_iff.mpr fun k hk ↦
        (prefixWord_eq_iff.mp hpref (k % n) ((Nat.mod_lt k hn1).trans hnN)).trans (hmod_b k hk)

/-- Symmetric quantitative prefix preservation for `leftSelfAdjust`. -/
theorem prefixWord_leftSelfAdjust_eq_of_prefix_eq {a ε : ℕ → Sym} {N : ℕ}
    (hno_a : ∀ m : ℕ, 1 ≤ m → m < N → ¬ ((shift m a) 0 = .one ∧ altLt a (shift m a)))
    (hε0 : ε 0 = .one) (hpref : prefixWord ε N = prefixWord a N) :
    prefixWord (leftSelfAdjust ε) N = prefixWord a N := by
  have hno_fa : ∀ m : ℕ, 1 ≤ m → m < N →
      ¬ ((shift m (flipSeq a)) 0 = .two ∧ altLt (shift m (flipSeq a)) (flipSeq a)) :=
    fun m hm1 hmN ⟨h2, hlt⟩ ↦ hno_a m hm1 hmN
      ⟨flipSym_eq_two_iff.mp h2, by rwa [shift_flipSeq, altLt_flipSeq_iff] at hlt⟩
  have hpf : prefixWord (flipSeq ε) N = prefixWord (flipSeq a) N :=
    prefixWord_eq_iff.mpr fun k hk ↦ congr_arg flipSym (prefixWord_eq_iff.mp hpref k hk)
  have hres := prefixWord_rightSelfAdjust_eq_of_prefix_eq hno_fa
    (by simp [flipSeq, hε0, flipSym]) hpf
  exact prefixWord_eq_iff.mpr fun k hk ↦
    (congr_arg flipSym (prefixWord_eq_iff.mp hres k hk)).trans (flipSym_involutive (a k))

/-- If a right weak-admissibility step `z' = periodizeSeq z n₁` fails to survive in
`omegaSpace a z'`, then `a` has an even shift `h < n₁` with head `.two` strictly preceding `z'`. -/
theorem exists_even_shift_left_of_periodizeSeq_notMem {a z : ℕ → Sym} {n₁ : ℕ}
    (ha : IsSelfAdmissibleLeft a) (hz : IsSelfAdmissibleRight z) (hn₁ : 1 ≤ n₁)
    (hn₁_lt : altLt a (shift n₁ z)) (hn₁_head : (shift n₁ z) 0 = .one)
    (hn₁_min : ∀ r : ℕ, 1 ≤ r → r < n₁ → ¬ (altLt a (shift r z) ∧ (shift r z) 0 = .one))
    (hnot : periodizeSeq z n₁ ∉ omegaSpace a (periodizeSeq z n₁)) :
    ∃ h : ℕ, 1 ≤ h ∧ h < n₁ ∧ Even h ∧ (shift h a) 0 = .two ∧
      altLt (shift h a) (periodizeSeq z n₁) := by
  have hz'_self := (selfAdmissible_right_adjust_of_min ha hz hn₁ hn₁_lt hn₁_head hn₁_min).1
  obtain ⟨hn₂_pos, hn₂_lt_n₁, hpar⟩ :=
    next_violating_lt_and_same_parity hz hn₁ hn₁_min hn₁_head hnot hz'_self
  obtain ⟨_, hn₂_lt_a, hn₂_head, _, _⟩ := firstRightWeakViolatingTime_spec hz'_self hnot
  set z' := periodizeSeq z n₁; set n₂ := firstRightWeakViolatingTime a z'
  let h := n₁ - n₂
  have hh1 : 1 ≤ h := by omega
  have hhn₁ : h < n₁ := by omega
  have hhn₂ : n₂ + h = n₁ := Nat.add_sub_of_le (le_of_lt hn₂_lt_n₁)
  have heven_h : Even h := by
    rcases Nat.even_or_odd n₁ with he₁ | ho₁
    · obtain ⟨k₂, hk₂⟩ := hpar.mp he₁; rcases he₁ with ⟨k₁, hk₁⟩; exact ⟨k₁ - k₂, by omega⟩
    · rcases odd_of_even_iff hpar ho₁ with ⟨k₂, hk₂⟩
      rcases ho₁ with ⟨k₁, hk₁⟩; exact ⟨k₁ - k₂, by omega⟩
  have hz_head : (shift n₂ z) 0 = .one := by
    simpa [z', shift_apply, Nat.mod_eq_of_lt hn₂_lt_n₁] using hn₂_head
  have hza : altLe (shift n₂ z) a :=
    not_altLt_iff_altLe.mp fun hlt ↦ hn₁_min n₂ hn₂_pos hn₂_lt_n₁ ⟨hlt, hz_head⟩
  have hp_z_z' : prefixWord (shift n₂ z) h = prefixWord (shift n₂ z') h :=
    prefixWord_eq_iff.mpr fun j hj ↦ by
      simp [z', shift_apply, Nat.mod_eq_of_lt (by omega : n₂ + j < n₁)]
  have hp_a : prefixWord a h = prefixWord (shift n₂ z) h :=
    prefixWord_eq_of_altLe_of_prefixWord_eq hza (altLe_of_altLt hn₂_lt_a) hp_z_z'
  set p₁ := prefixWord a h
  have ha_eq : prependWord p₁ (shift h a) = a := prependWord_prefixWord_shift a h
  have hnz_eq : prependWord p₁ (shift n₁ z) = shift n₂ z := by
    conv_rhs => rw [← prependWord_prefixWord_shift (shift n₂ z) h]
    rw [← hp_a, ← shift_add, hhn₂]
  have hnz'_eq : prependWord p₁ z' = shift n₂ z' := by
    conv_rhs => rw [← prependWord_prefixWord_shift (shift n₂ z') h]
    rw [← hp_z_z', ← hp_a, ← shift_add, hhn₂, shift_periodizeSeq_self]
  have hz_le_ha : altLe (shift n₁ z) (shift h a) := by
    have hza' := hza; rw [← hnz_eq, ← ha_eq] at hza'
    exact (altLe_prependWord_iff_of_even heven_h p₁ _ _).mp hza'
  have ha_lt_ha : altLt a (shift h a) := altLt_of_altLt_of_altLe hn₁_lt hz_le_ha
  have hha2 : (shift h a) 0 = .two := by
    rcases Sym.eq_one_or_eq_two ((shift h a) 0) with hh1' | hh2'
    · exact ((isSelfAdmissibleLeft_iff.mp ha).2 h hh1 ⟨hh1', ha_lt_ha⟩).elim
    · exact hh2'
  have hha_z' : altLt (shift h a) z' := by
    have hlt' := hn₂_lt_a; rw [← ha_eq, ← hnz'_eq] at hlt'
    exact (altLt_prependWord_iff_of_even heven_h p₁ _ _).mp hlt'
  exact ⟨h, hh1, hhn₁, heven_h, hha2, hha_z'⟩

/-- Quantitative right-boundary prefix dichotomy for `weakAdjustRight` as `b₁` approaches a
weak-admissible right boundary `b` (`altLt b b₁`) without odd returns to `a` before `N`. -/
theorem exists_prefix_or_omegaSpace_eq_weakAdjustRight {a b : ℕ → Sym} (N : ℕ)
    (ha : IsSelfAdmissibleLeft a) (hb : IsSelfAdmissibleRight b) (hab : IsWeakAdmissible a b)
    (hno_b : ∀ m : ℕ, 1 ≤ m → m < N → (shift m b) 0 = .one → shift m b ≠ a) :
    ∃ M : ℕ, N ≤ M ∧ ∀ b₁ : ℕ → Sym, IsSelfAdmissibleRight b₁ → altLt b b₁ →
      prefixWord b₁ M = prefixWord b M →
      prefixWord (weakAdjustRight a b₁) N = prefixWord b N ∨
        omegaSpace a (weakAdjustRight a b₁) = omegaSpace a b₁ := by
  classical
  have hlt_m : ∀ m : ℕ, 1 ≤ m → m < N → (shift m b) 0 = .one → altLt (shift m b) a :=
    fun m hm1 hmN hm_one ↦ altLt_iff_altLe_and_ne.mpr
      ⟨not_altLt_iff_altLe.mp fun hlt ↦
        (notMem_omegaSpace_right_iff hb).mpr ⟨m, hm1, hlt, hm_one⟩ hab.2,
      hno_b m hm1 hmN hm_one⟩
  let K_of : ℕ → ℕ := fun m ↦
    if h : 1 ≤ m ∧ m < N ∧ (shift m b) 0 = .one then
      Nat.find (exists_prefix_of_altLt (hlt_m m h.1 h.2.1 h.2.2)) else 0
  let M := N + (Finset.range N).sup K_of
  refine ⟨M, Nat.le_add_right N _, fun b₁ hb₁ hbb₁ hpref ↦ ?_⟩
  have hno_viol_of_pref : ∀ z : ℕ → Sym, prefixWord z M = prefixWord b M →
      ∀ m : ℕ, 1 ≤ m → m < N → ¬ (altLt a (shift m z) ∧ (shift m z) 0 = .one) := by
    intro z hz m hm1 hmN ⟨hm_lt, hm_one⟩
    have hbm_one : (shift m b) 0 = .one :=
      (prefixWord_eq_iff.mp hz m (hmN.trans_le (Nat.le_add_right N _))).symm.trans hm_one
    have hcond : 1 ≤ m ∧ m < N ∧ (shift m b) 0 = .one := ⟨hm1, hmN, hbm_one⟩
    have hex := exists_prefix_of_altLt (hlt_m m hm1 hmN hbm_one)
    have hKm_le : Nat.find hex ≤ (Finset.range N).sup K_of :=
      (dite_eq_left hcond : K_of m = Nat.find hex) ▸
        Finset.le_sup (f := K_of) (Finset.mem_range.mpr hmN)
    have hpz : prefixWord (shift m z) (Nat.find hex) = prefixWord (shift m b) (Nat.find hex) :=
      prefixWord_eq_iff.mpr fun j hj ↦ prefixWord_eq_iff.mp hz (m + j) (by omega)
    exact altLt_asymm hm_lt ((Nat.find_spec hex) (shift m z) a hpz rfl)
  by_cases hmem : b₁ ∈ omegaSpace a b₁
  · exact Or.inr (by rw [weakAdjustRight_of_mem hmem])
  · rcases Nat.even_or_odd (firstRightWeakViolatingTime a b₁) with he | ho
    · obtain ⟨_, _, _, _, _, hev, _⟩ := (weakAdjustRight_spec ha hb₁).2.2.2.2 hmem
      exact Or.inr (hev he).2
    · left
      have hchain : ∀ (fuel : ℕ) {w : ℕ → Sym}, IsSelfAdmissibleRight w → w ∉ omegaSpace a w →
          Odd (firstRightWeakViolatingTime a w) → firstRightWeakViolatingTime a w ≤ fuel + 1 →
          altLt b w → prefixWord w M = prefixWord b M →
          prefixWord ((rightWeakStep a)^[fuel] (rightWeakStep a w)) N = prefixWord b N := by
        intro fuel; induction fuel with
        | zero =>
          intro w hw hnw _ _ _ hpw
          obtain ⟨hq1, hq_lt, hq_head, _, hstep⟩ := firstRightWeakViolatingTime_spec hw hnw
          have hNq : N ≤ firstRightWeakViolatingTime a w :=
            not_lt.mp fun hlt ↦ hno_viol_of_pref w hpw _ hq1 hlt ⟨hq_lt, hq_head⟩
          simp only [Function.iterate_zero, id_eq, hstep]
          exact prefixWord_eq_iff.mpr fun k hk ↦
            (by simp [Nat.mod_eq_of_lt (hk.trans_le hNq)] :
              periodizeSeq w (firstRightWeakViolatingTime a w) k = w k).trans
              (prefixWord_eq_iff.mp hpw k (hk.trans_le (Nat.le_add_right N _)))
        | succ fuel ih =>
          intro w hw hnw how hq_le _ hpw
          obtain ⟨hq1, hq_lt, hq_head, hq_min, hstep⟩ := firstRightWeakViolatingTime_spec hw hnw
          have hNq : N ≤ firstRightWeakViolatingTime a w :=
            not_lt.mp fun hlt ↦ hno_viol_of_pref w hpw _ hq1 hlt ⟨hq_lt, hq_head⟩
          obtain ⟨hz_self, _, hodd_z, _⟩ :=
            selfAdmissible_right_adjust_of_min ha hw hq1 hq_lt hq_head hq_min
          set z := periodizeSeq w (firstRightWeakViolatingTime a w)
          have hzw : altLt z w := (hodd_z how).1
          by_cases hz_mem : z ∈ omegaSpace a z
          · rw [hstep, Function.iterate_fixed (rightWeakStep_of_mem hz_mem) (fuel + 1)]
            exact prefixWord_eq_iff.mpr fun k hk ↦
              (by simp [z, Nat.mod_eq_of_lt (hk.trans_le hNq)] : z k = w k).trans
                (prefixWord_eq_iff.mp hpw k (hk.trans_le (Nat.le_add_right N _)))
          · rcases altLt_trichotomous b z with hbz_eq | hbz | hzb_lt
            · exact (hz_mem (hbz_eq ▸ hab.2)).elim
            · have hpz : prefixWord z M = prefixWord b M :=
                prefixWord_eq_of_altLe_of_prefixWord_eq (altLe_of_altLt hbz) (altLe_of_altLt hzw)
                  hpw.symm
              obtain ⟨_, hrq, hpar⟩ :=
                next_violating_lt_and_same_parity hw hq1 hq_min hq_head hz_mem hz_self
              change firstRightWeakViolatingTime a z < firstRightWeakViolatingTime a w at hrq
              rw [hstep, Function.iterate_succ_apply]
              exact ih hz_self hz_mem (odd_of_even_iff hpar how) (by omega) hbz hpz
            · obtain ⟨h, _, _, _, hha2, hha_z⟩ :=
                exists_even_shift_left_of_periodizeSeq_notMem ha hw hq1 hq_lt hq_head hq_min hz_mem
              exact (hab.1 h ⟨altLt_of_head_one_two ha.1 hha2, altLt_trans hha_z hzb_lt⟩).elim
      exact hchain (firstRightWeakViolatingTime a b₁) hb₁ hmem ho (Nat.le_succ _) hbb₁ hpref

/-! ### 5. Concrete parity-distinction examples -/

private theorem periodizeSeq_eq_of_lt {u v : ℕ → Sym} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ r < n, u r = v r) : periodizeSeq u n = periodizeSeq v n :=
  funext fun k ↦ h (k % n) (Nat.mod_lt k hn)
private theorem altLt_at_one {u v : ℕ → Sym} (h0 : u 0 = v 0) (h1 : v 1 < u 1) : altLt u v :=
  ⟨1, fun j hj ↦ by interval_cases j; exact h0, Or.inr ⟨⟨0, rfl⟩, h1⟩⟩
private theorem eq_of_min_witness {P : ℕ → Prop} {m n : ℕ} (hm1 : 1 ≤ m) (hpm : P m)
    (hm_min : ∀ r, 1 ≤ r → r < m → ¬ P r) (hn1 : 1 ≤ n) (hpn : P n)
    (hn_min : ∀ r, 1 ≤ r → r < n → ¬ P r) : m = n := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact (hn_min m hm1 hlt hpm).elim
  · rfl
  · exact (hm_min n hn1 hgt hpn).elim

/-- Periodic boundary `(21112112)^∞` of the even self-adjustment example. -/
def exam1Seq1 : ℕ → Sym :=
  periodizeSeq (prependWord ![.two, .one, .one, .one, .two, .one, .one, .two] ellZero) 8
/-- Adjusted periodic boundary `(2111)^∞` of the even self-adjustment example. -/
def exam1Seq1Adj : ℕ → Sym :=
  periodizeSeq (prependWord ![.two, .one, .one, .one] ellZero) 4
/-- Periodic boundary `(2211222111)^∞` of the odd self-adjustment example. -/
def exam1Seq2 : ℕ → Sym :=
  periodizeSeq
    (prependWord ![.two, .two, .one, .one, .two, .two, .two, .one, .one, .one] ellZero) 10
/-- Adjusted periodic boundary `(22112)^∞` of the odd self-adjustment example. -/
def exam1Seq2Adj : ℕ → Sym :=
  periodizeSeq (prependWord ![.two, .two, .one, .one, .two] ellZero) 5
/-- Periodic left boundary `(112)^∞` of the weak-admissibility adjustment example. -/
def exam1Left3 : ℕ → Sym :=
  periodizeSeq (prependWord ![.one, .one, .two] ellZero) 3
/-- Periodic right boundary `(2211121)^∞` of the weak-admissibility adjustment example. -/
def exam1Right3 : ℕ → Sym :=
  periodizeSeq (prependWord ![.two, .two, .one, .one, .one, .two, .one] ellZero) 7
/-- Adjusted periodic right boundary `(221)^∞` of the weak-admissibility adjustment example. -/
def exam1Right3Adj : ℕ → Sym :=
  periodizeSeq (prependWord ![.two, .two, .one] ellZero) 3

/-- Even self-adjustment example: for `b = (21112112)^∞`, `firstRightSelfViolatingTime b = 4`,
`rightSelfAdjust b = (2111)^∞ ≻ b`, and `omegaSpace ellZero b = omegaSpace ellZero (2111)^∞`. -/
theorem exam1_part1 :
    ¬ IsSelfAdmissibleRight exam1Seq1 ∧ firstRightSelfViolatingTime exam1Seq1 = 4 ∧
      rightSelfAdjust exam1Seq1 = exam1Seq1Adj ∧ IsSelfAdmissibleRight exam1Seq1Adj ∧
      altLt exam1Seq1 exam1Seq1Adj ∧
      omegaSpace ellZero exam1Seq1 = omegaSpace ellZero exam1Seq1Adj := by
  have hb0 : exam1Seq1 0 = .two := by decide
  have h4_head : (shift 4 exam1Seq1) 0 = .two := by decide
  have h4_lt : altLt (shift 4 exam1Seq1) exam1Seq1 :=
    ⟨3, fun j hj ↦ by interval_cases j <;> decide, Or.inr ⟨⟨1, rfl⟩, by decide⟩⟩
  have hmin : ∀ r : ℕ, 1 ≤ r → r < 4 → ¬ ((shift r exam1Seq1) 0 = .two ∧
      altLt (shift r exam1Seq1) exam1Seq1) := fun r hr1 hr4 ⟨hh, _⟩ ↦ by
    interval_cases r <;> revert hh <;> decide
  have hnot := (not_isSelfAdmissibleRight_iff hb0).mpr ⟨4, by omega, h4_head, h4_lt⟩
  obtain ⟨hn1, hn_head, hn_lt, hn_min, hradj⟩ := firstRightSelfViolatingTime_spec hb0 hnot
  have hn4 := eq_of_min_witness hn1 ⟨hn_head, hn_lt⟩ hn_min (by omega) ⟨h4_head, h4_lt⟩ hmin
  have hper_eq : periodizeSeq exam1Seq1 4 = exam1Seq1Adj :=
    periodizeSeq_eq_of_lt (by omega) fun r hr ↦ by interval_cases r <;> decide
  obtain ⟨hadm, hev, _, _⟩ :=
    right_self_adjust_of_min ellZero_zero hb0 (by omega : 1 ≤ 4) h4_head h4_lt hmin
  obtain ⟨hlt_adj, hom_eq, _⟩ := hev ⟨2, rfl⟩
  exact ⟨hnot, hn4, hradj.trans (hn4 ▸ hper_eq), hper_eq ▸ hadm, hper_eq ▸ hlt_adj,
    hper_eq ▸ hom_eq⟩

/-- Odd self-adjustment example: for `b = (2211222111)^∞`, `firstRightSelfViolatingTime b = 5`,
`rightSelfAdjust b = (22112)^∞ ≺ b`, and `omegaSpace ellZero b ⊂ omegaSpace ellZero (22112)^∞`
with countable difference. -/
theorem exam1_part2 :
    ¬ IsSelfAdmissibleRight exam1Seq2 ∧ firstRightSelfViolatingTime exam1Seq2 = 5 ∧
      rightSelfAdjust exam1Seq2 = exam1Seq2Adj ∧ IsSelfAdmissibleRight exam1Seq2Adj ∧
      altLt exam1Seq2Adj exam1Seq2 ∧
      omegaSpace ellZero exam1Seq2 ⊂ omegaSpace ellZero exam1Seq2Adj ∧
      (omegaSpace ellZero exam1Seq2Adj \ omegaSpace ellZero exam1Seq2).Countable := by
  have hb0 : exam1Seq2 0 = .two := by decide
  have h5_head : (shift 5 exam1Seq2) 0 = .two := by decide
  have h5_lt : altLt (shift 5 exam1Seq2) exam1Seq2 :=
    ⟨4, fun j hj ↦ by interval_cases j <;> decide, Or.inl ⟨⟨2, rfl⟩, by decide⟩⟩
  have hmin : ∀ r : ℕ, 1 ≤ r → r < 5 → ¬ ((shift r exam1Seq2) 0 = .two ∧
      altLt (shift r exam1Seq2) exam1Seq2) := by
    have hr : ∀ r < 5, 1 ≤ r → (shift r exam1Seq2) 0 = .two → r = 1 ∨ r = 4 := by decide
    rintro r hr1 hr5 ⟨hh, hlt⟩
    rcases hr r hr5 hr1 hh with rfl | rfl
    · exact altLt_asymm hlt (altLt_at_one (by decide) (by decide))
    · exact altLt_asymm hlt ⟨2, fun j hj ↦ by interval_cases j <;> decide,
        Or.inl ⟨⟨1, rfl⟩, by decide⟩⟩
  have hnot := (not_isSelfAdmissibleRight_iff hb0).mpr ⟨5, by omega, h5_head, h5_lt⟩
  obtain ⟨hn1, hn_head, hn_lt, hn_min, hradj⟩ := firstRightSelfViolatingTime_spec hb0 hnot
  have hn5 := eq_of_min_witness hn1 ⟨hn_head, hn_lt⟩ hn_min (by omega) ⟨h5_head, h5_lt⟩ hmin
  have hper_eq : periodizeSeq exam1Seq2 5 = exam1Seq2Adj :=
    periodizeSeq_eq_of_lt (by omega) fun r hr ↦ by interval_cases r <;> decide
  obtain ⟨hadm, _, hod, _⟩ :=
    right_self_adjust_of_min ellZero_zero hb0 (by omega : 1 ≤ 5) h5_head h5_lt hmin
  obtain ⟨hlt_adj, hsub, hsdiff, hcnt⟩ := hod ⟨2, by omega⟩
  rw [hper_eq] at hadm hlt_adj hsub hsdiff hcnt
  have hmem : exam1Seq2Adj ∈ omegaSpace ellZero exam1Seq2Adj \ omegaSpace ellZero exam1Seq2 := by
    rw [hsdiff]; exact ⟨hadm.2, 0, shift_zero _⟩
  exact ⟨hnot, hn5, hradj.trans (hn5 ▸ hper_eq), hadm, hlt_adj,
    ssubset_iff_subset_not_subset.mpr ⟨hsub, fun hs ↦ hmem.2 (hs hmem.1)⟩, hcnt⟩

/-- Odd weak-admissibility adjustment example: for self-admissible `a = (112)^∞` and
`b = (2211121)^∞`, `firstRightWeakViolatingTime a b = 3`, `weakAdjustPair a b = (a, (221)^∞)`,
`(a, (221)^∞)` is weak-admissible, and `omegaSpace a b ⊂ omegaSpace a (221)^∞` with difference
equal to the surviving shift-preimages of `(221)^∞`. -/
theorem exam1_part3 :
    IsSelfAdmissibleLeft exam1Left3 ∧ IsSelfAdmissibleRight exam1Right3 ∧
      ¬ IsWeakAdmissible exam1Left3 exam1Right3 ∧
      firstRightWeakViolatingTime exam1Left3 exam1Right3 = 3 ∧
      weakAdjustPair exam1Left3 exam1Right3 = (exam1Left3, exam1Right3Adj) ∧
      altLt exam1Right3Adj exam1Right3 ∧ IsWeakAdmissible exam1Left3 exam1Right3Adj ∧
      exam1Right3Adj ∈ omegaSpace exam1Left3 exam1Right3Adj \ omegaSpace exam1Left3 exam1Right3 ∧
      omegaSpace exam1Left3 exam1Right3 ⊂ omegaSpace exam1Left3 exam1Right3Adj ∧
      omegaSpace exam1Left3 exam1Right3Adj \ omegaSpace exam1Left3 exam1Right3 =
        {ω ∈ omegaSpace exam1Left3 exam1Right3Adj | ∃ k : ℕ, shift k ω = exam1Right3Adj} ∧
      (omegaSpace exam1Left3 exam1Right3Adj \ omegaSpace exam1Left3 exam1Right3).Countable := by
  have ha : IsSelfAdmissibleLeft exam1Left3 := by
    have hr : ∀ r < 3, (shift r exam1Left3) 0 = .one → r = 0 ∨ r = 1 := by decide
    rw [isSelfAdmissibleLeft_iff]; refine ⟨by decide, fun m _ ⟨hm1, hmlt⟩ ↦ ?_⟩
    rw [exam1Left3, shift_periodizeSeq_mod, ← exam1Left3] at hm1 hmlt
    rcases hr (m % 3) (Nat.mod_lt m (by omega)) hm1 with h0 | h1
    · rw [h0, shift_zero] at hmlt; exact altLt_irrefl _ hmlt
    · rw [h1] at hmlt; exact altLt_asymm hmlt (altLt_at_one (by decide) (by decide))
  have hb : IsSelfAdmissibleRight exam1Right3 := by
    have hr : ∀ r < 7, (shift r exam1Right3) 0 = .two → r = 0 ∨ r = 1 ∨ r = 5 := by decide
    rw [isSelfAdmissibleRight_iff]; refine ⟨by decide, fun m _ ⟨hm2, hmlt⟩ ↦ ?_⟩
    rw [exam1Right3, shift_periodizeSeq_mod, ← exam1Right3] at hm2 hmlt
    rcases hr (m % 7) (Nat.mod_lt m (by omega)) hm2 with h0 | h1 | h5
    · rw [h0, shift_zero] at hmlt; exact altLt_irrefl _ hmlt
    · rw [h1] at hmlt; exact altLt_asymm hmlt (altLt_at_one (by decide) (by decide))
    · rw [h5] at hmlt; exact altLt_asymm hmlt (altLt_at_one (by decide) (by decide))
  have h3_lt : altLt exam1Left3 (shift 3 exam1Right3) :=
    ⟨4, fun j hj ↦ by interval_cases j <;> decide, Or.inl ⟨⟨2, rfl⟩, by decide⟩⟩
  have h3_head : (shift 3 exam1Right3) 0 = .one := by decide
  have hmin : ∀ r : ℕ, 1 ≤ r → r < 3 →
      ¬ (altLt exam1Left3 (shift r exam1Right3) ∧ (shift r exam1Right3) 0 = .one) := by
    have hr : ∀ r < 3, 1 ≤ r → (shift r exam1Right3) 0 = .one → r = 2 := by decide
    rintro r hr1 hr3 ⟨hlt, hh⟩
    rw [hr r hr3 hr1 hh] at hlt
    exact altLt_asymm hlt ⟨2, fun j hj ↦ by interval_cases j <;> decide,
      Or.inl ⟨⟨1, rfl⟩, by decide⟩⟩
  have hb_not_mem := (notMem_omegaSpace_right_iff hb).mpr ⟨3, by omega, h3_lt, h3_head⟩
  obtain ⟨hn1, hn_lt, hn_head, hn_min, hstep⟩ := firstRightWeakViolatingTime_spec hb hb_not_mem
  have hn3 := eq_of_min_witness hn1 ⟨hn_lt, hn_head⟩ hn_min (by omega) ⟨h3_lt, h3_head⟩ hmin
  have hper_eq : periodizeSeq exam1Right3 3 = exam1Right3Adj :=
    periodizeSeq_eq_of_lt (by omega) fun r hr ↦ by interval_cases r <;> decide
  obtain ⟨hb'_self, _, hod, _⟩ :=
    selfAdmissible_right_adjust_of_min ha hb (by omega : 1 ≤ 3) h3_lt h3_head hmin
  obtain ⟨hlt_adj, hsub, hsdiff⟩ := hod ⟨1, by omega⟩
  rw [hper_eq] at hb'_self hlt_adj hsub hsdiff
  have hb'_mem : exam1Right3Adj ∈ omegaSpace exam1Left3 exam1Right3Adj := by
    have hr : ∀ r < 3, (shift r exam1Right3Adj) 0 = .one → r = 2 := by decide
    by_contra hnot
    obtain ⟨m, _, hmlt, hm1⟩ := (notMem_omegaSpace_right_iff hb'_self).mp hnot
    rw [exam1Right3Adj, shift_periodizeSeq_mod, ← exam1Right3Adj] at hmlt hm1
    rw [hr (m % 3) (Nat.mod_lt m (by omega)) hm1] at hmlt
    exact altLt_asymm hmlt (altLt_at_one (by decide) (by decide))
  have ha_mem : exam1Left3 ∈ omegaSpace exam1Left3 exam1Right3Adj := by
    have hr : ∀ r < 3, (shift r exam1Left3) 0 = .two → r = 2 := by decide
    by_contra hnot
    obtain ⟨m, _, hmlt, hm2⟩ := (notMem_omegaSpace_left_iff ha).mp hnot
    rw [exam1Left3, shift_periodizeSeq_mod, ← exam1Left3] at hmlt hm2
    rw [hr (m % 3) (Nat.mod_lt m (by omega)) hm2] at hmlt
    exact altLt_asymm hmlt (altLt_at_one (by decide) (by decide))
  have hradj : weakAdjustRight exam1Left3 exam1Right3 = exam1Right3Adj := by
    rw [weakAdjustRight_def, hstep, hn3, hper_eq]
    exact Function.iterate_fixed (rightWeakStep_of_mem hb'_mem) 3
  have hpair : weakAdjustPair exam1Left3 exam1Right3 = (exam1Left3, exam1Right3Adj) := by
    rw [weakAdjustPair_def, hradj, weakAdjustLeft_of_mem ha_mem]
  have hmem : exam1Right3Adj ∈
      omegaSpace exam1Left3 exam1Right3Adj \ omegaSpace exam1Left3 exam1Right3 := by
    rw [hsdiff]; exact ⟨hb'_mem, 0, shift_zero _⟩
  exact ⟨ha, hb, fun hw ↦ hb_not_mem hw.2, hn3, hpair, hlt_adj, ⟨ha_mem, hb'_mem⟩,
    hmem, ssubset_iff_subset_not_subset.mpr ⟨hsub, fun hs ↦ hmem.2 (hs hmem.1)⟩,
    hsdiff, hsdiff ▸ (countable_preimages_shift _).mono fun _ h ↦ h.2⟩

end Papers.arxiv_2610_03327
