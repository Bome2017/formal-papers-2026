module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Tang and Wenjing He,
   "On a problem of minimal additive complements for not eventually periodic S-difference sets",
   arXiv:2607.27059 (v1), https://arxiv.org/abs/2607.27059v1. Original paper copyright (c) 2026
   Min Tang and Wenjing He, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2607_27059.Defs

import Papers.arxiv_2607_27059.Scaling
import Papers.arxiv_2607_27059.CaseOne
import Papers.arxiv_2607_27059.CaseTwo

/-!
# Main Existence Theorem and Special-Case Corollaries for INEP S-Difference Sets

This module completes the formalization of `arXiv:2607.27059v1` inside
`namespace Papers.arxiv_2607_27059` by combining the coprime constructions from `CaseOne`
(`1 ∈ S`) and `CaseTwo` (`s₁ ≥ 2`) with the Section 2 GCD scaling reduction from `Scaling`. For
every finite set `S : Finset ℕ` of at least two positive integers, we establish the existence of an
infinite, not eventually periodic (INEP) `S`-difference set `W : Set ℕ` admitting a minimal additive
complement in `ℤ`, answering Ma and Chen's problem in the affirmative, proving exact
necessary-and-sufficient characterizations on `S`, and deriving all Section 1 special-case
theorems and concrete intended-domain witnesses.

## Main declarations

- `Papers.arxiv_2607_27059.exists_isInepDiffSet_and_hasMinimalAddComplement_of_gcd_eq_one`:
  coprime assembly combining the `1 ∈ S` and `∀ s ∈ S, 2 ≤ s` constructions when `S.gcd id = 1`.
- `Papers.arxiv_2607_27059.exists_isInepDiffSet_and_hasMinimalAddComplement`: main existence
  theorem in `Finset ℕ` form for arbitrary `S : Finset ℕ` with `2 ≤ S.card` and `∀ s ∈ S, 0 < s`.
- `Papers.arxiv_2607_27059.exists_isInepDiffSet_fin_strictMono`: strictly increasing
  sequence-indexed form for `s : Fin l → ℕ` with `2 ≤ l`, `∀ j, 1 ≤ s j`, and `StrictMono s`.
- `Papers.arxiv_2607_27059.exists_inep_diffSet_with_minimal_complement`: unpacked `Nat.nth` form
  giving `W.Infinite`, `¬ IsEventuallyPeriodicSet W`, consecutive differences in `S`, infinitely
  many occurrences of every `s ∈ S`, and a minimal additive complement `C : Set ℤ`.
- `Papers.arxiv_2607_27059.exists_isInepDiffSet_and_hasMinimalAddComplement_iff`,
  `Papers.arxiv_2607_27059.exists_isInepDiffSet_iff`: necessary-and-sufficient characterizations
  showing `2 ≤ S.card ∧ ∀ s ∈ S, 0 < s` is exact.
- `Papers.arxiv_2607_27059.exists_inep_diff_one_two`,
  `Papers.arxiv_2607_27059.exists_inep_diff_Icc_one`,
  `Papers.arxiv_2607_27059.exists_inep_diff_pair`,
  `Papers.arxiv_2607_27059.exists_inep_diff_pair_of_dvd`,
  `Papers.arxiv_2607_27059.exists_inep_diff_of_modEq`,
  `Papers.arxiv_2607_27059.exists_inep_diff_of_modEq_one`,
  `Papers.arxiv_2607_27059.exists_inep_diff_add_of_pos`: Section 1 special cases and their sharp
  generalizations (`{1, 2}`, `{1, …, T}`, arbitrary pairs `{c, d}`, divisibility pairs `c ∣ d`,
  modular congruence pairs `h ≡ r [MOD m]` and `h ≡ 1 [MOD m]`, and `{m, m + r}`).
- `Papers.arxiv_2607_27059.exists_isInepDiffSet_one_three_five`,
  `Papers.arxiv_2607_27059.exists_isInepDiffSet_four_six_seven`,
  `Papers.arxiv_2607_27059.exists_isInepDiffSet_six_ten_fourteen`: concrete intended-domain
  witnesses exercising the `1 ∈ S`, coprime `s₁ ≥ 2`, and non-coprime `gcd > 1` regimes.

## Source correspondence

Corresponds to Sections 1 and 3 of `arXiv:2607.27059v1`:

- Section 3 coprime reduction and case split (`s₁ = 1` vs `s₁ ≥ 2`):
  `exists_isInepDiffSet_and_hasMinimalAddComplement_of_gcd_eq_one`.
- `\label{thm1}` (main existence theorem for INEP `S`-difference sets with minimal additive
  complements): `exists_isInepDiffSet_and_hasMinimalAddComplement`,
  `exists_isInepDiffSet_fin_strictMono`, `exists_isInepDiffSet_and_hasMinimalAddComplement_iff`,
  `exists_isInepDiffSet_iff`.
- Section 1, Problem 2 (affirmative solution in unpacked `Nat.nth` form):
  `exists_inep_diffSet_with_minimal_complement`.
- Section 1, Theorem D (`S = {1, 2}`): `exists_inep_diff_one_two`.
- Section 1, Ma–Chen `{1, 2, …, T}` theorem (`T ≥ 2`): `exists_inep_diff_Icc_one`.
- Section 1, Theorem E (`c ≠ d` with `c ∣ d`, plus general distinct positive pair `{c, d}`):
  `exists_inep_diff_pair`, `exists_inep_diff_pair_of_dvd`.
- Section 1, Theorem F (`m ≥ 2` and `h ≡ 1 (mod m)`): `exists_inep_diff_of_modEq_one`.
- Section 1, `\label{theoremG}` (`{m, m + r}`, generalized to all `m ≥ 1` and `r ≥ 1` without
  coprimality restrictions): `exists_inep_diff_add_of_pos`.
- Section 1, `\label{rem1}` (`{m, h}` with `h ≡ r (mod m)`, generalized to all `1 ≤ r < m` without
  coprimality restrictions): `exists_inep_diff_of_modEq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27059

/-! ### 1. Coprime case assembly and main existence theorems -/

/-- For any finite set `S : Finset ℕ` of at least two positive integers with `S.gcd id = 1`, there
exists an infinite, not eventually periodic `S`-difference set `W : Set ℕ` admitting a minimal
additive complement in `ℤ`. -/
theorem exists_isInepDiffSet_and_hasMinimalAddComplement_of_gcd_eq_one {S : Finset ℕ}
    (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s) (hgcd : S.gcd id = 1) :
    ∃ W : Set ℕ, IsInepDiffSet S W ∧ HasMinimalAddComplement W := by
  by_cases h1 : 1 ∈ S
  · exact exists_isInepDiffSet_and_hasMinimalAddComplement_of_one_mem hcard hpos h1
  · refine exists_isInepDiffSet_and_hasMinimalAddComplement_of_gcd_eq_one_of_forall_ge_two
      hcard (fun s hs ↦ ?_) hgcd
    have hs_pos : 0 < s := hpos s hs
    have hs_ne : s ≠ 1 := fun heq ↦ h1 (heq ▸ hs)
    omega

/-- For any finite set `S : Finset ℕ` of at least two positive integers, there exists an infinite,
not eventually periodic `S`-difference set `W : Set ℕ` admitting a minimal additive complement in
`ℤ`. -/
theorem exists_isInepDiffSet_and_hasMinimalAddComplement {S : Finset ℕ}
    (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s) :
    ∃ W : Set ℕ, IsInepDiffSet S W ∧ HasMinimalAddComplement W := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let d : ℕ := S.gcd id
  let S₀ : Finset ℕ := S.image (· / d)
  have hd : 1 ≤ d := gcd_id_pos_of_pos hne hpos
  have hcard₀ : 2 ≤ S₀.card := by
    dsimp only [S₀, d]
    rwa [card_image_div_gcd]
  have hpos₀ : ∀ s ∈ S₀, 0 < s := mem_image_div_gcd_pos hpos
  have hgcd₀ : S₀.gcd id = 1 := gcd_image_div_gcd_eq_one hne hpos
  obtain ⟨W₀, hW₀, hC₀⟩ :=
    exists_isInepDiffSet_and_hasMinimalAddComplement_of_gcd_eq_one hcard₀ hpos₀ hgcd₀
  refine ⟨(d * ·) '' W₀, ?_⟩
  have hscale := scale_hasMinimalAddComplement_of_isInepDiffSet hd hW₀ hC₀
  dsimp only [S₀, d] at hscale ⊢
  rwa [image_mul_image_div_gcd_eq] at hscale

/-- Sequence-indexed form of the main existence theorem: for any integer `l ≥ 2` and strictly
increasing sequence `s : Fin l → ℕ` of positive integers `1 ≤ s j`, there exists an infinite, not
eventually periodic `(Finset.univ.image s)`-difference set `W : Set ℕ` admitting a minimal additive
complement in `ℤ`. -/
theorem exists_isInepDiffSet_fin_strictMono {l : ℕ} (hl : 2 ≤ l) (s : Fin l → ℕ)
    (hpos : ∀ j, 1 ≤ s j) (hmono : StrictMono s) :
    ∃ W : Set ℕ, IsInepDiffSet (Finset.univ.image s) W ∧ HasMinimalAddComplement W := by
  refine exists_isInepDiffSet_and_hasMinimalAddComplement ?_ fun x hx ↦ ?_
  · rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]
    exact hl
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact hpos j

/-- Unpacked `Nat.nth` form of the main existence theorem: for any finite set `S : Finset ℕ` of at
least two positive integers, there exists `W : Set ℕ` that is infinite, not eventually periodic, has
all consecutive differences `w_{i+1} - w_i` in `S`, realizes each `s ∈ S` infinitely often as a
consecutive difference, and admits a minimal additive complement `C : Set ℤ`. -/
theorem exists_inep_diffSet_with_minimal_complement {S : Finset ℕ}
    (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s) :
    ∃ W : Set ℕ,
      W.Infinite ∧
      ¬ IsEventuallyPeriodicSet W ∧
      (∀ i : ℕ, Nat.nth (· ∈ W) (i + 1) - Nat.nth (· ∈ W) i ∈ S) ∧
      (∀ s ∈ S, {i : ℕ | Nat.nth (· ∈ W) (i + 1) - Nat.nth (· ∈ W) i = s}.Infinite) ∧
      ∃ C : Set ℤ, C.IsMinimalAddComplement (((↑) : ℕ → ℤ) '' W) := by
  obtain ⟨W, hInep, hMin⟩ := exists_isInepDiffSet_and_hasMinimalAddComplement hcard hpos
  rw [isInepDiffSet_iff, isDiffSet_iff] at hInep
  rw [hasMinimalAddComplement_iff] at hMin
  exact ⟨W, hInep.1.1, hInep.2, hInep.1.2.1, hInep.1.2.2, hMin⟩

/-! ### 2. Exactness and necessary-and-sufficient characterizations -/

private lemma card_ge_two_and_forall_pos_of_isInepDiffSet {S : Finset ℕ} {W : Set ℕ}
    (hW : IsInepDiffSet S W) :
    2 ≤ S.card ∧ ∀ s ∈ S, 0 < s := by
  rw [isInepDiffSet_iff] at hW
  obtain ⟨hdiff, hnotper⟩ := hW
  rw [isDiffSet_iff] at hdiff
  obtain ⟨hinf, hmem, hocc⟩ := hdiff
  have hpos : ∀ s ∈ S, 0 < s := by
    intro s hs
    obtain ⟨i, hi⟩ := (hocc s hs).nonempty
    rw [Set.mem_ofPred_eq] at hi
    have hlt := nth_lt_nth_succ hinf i
    omega
  refine ⟨?_, hpos⟩
  by_contra! hlt_card
  have hne : S.Nonempty := ⟨_, hmem 0⟩
  have hcard1 : S.card = 1 := le_antisymm (Nat.lt_succ_iff.mp hlt_card) (Finset.card_pos.mpr hne)
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hcard1
  have hd_pos : 0 < d := hpos d (hd_eq ▸ Finset.mem_singleton_self d)
  apply hnotper
  rw [isEventuallyPeriodicSet_iff]
  refine ⟨d, hd_pos, 0, fun w hw _ ↦ ?_⟩
  classical
  have hw_nth : Nat.nth (· ∈ W) (Nat.count (· ∈ W) w) = w := Nat.nth_count hw
  have hstep_mem :
      Nat.nth (· ∈ W) (Nat.count (· ∈ W) w + 1) -
        Nat.nth (· ∈ W) (Nat.count (· ∈ W) w) ∈ S := hmem (Nat.count (· ∈ W) w)
  rw [hd_eq, Finset.mem_singleton, hw_nth] at hstep_mem
  have hlt := nth_lt_nth_succ hinf (Nat.count (· ∈ W) w)
  rw [hw_nth] at hlt
  have hsucc_eq : w + d = Nat.nth (· ∈ W) (Nat.count (· ∈ W) w + 1) := by omega
  rw [hsucc_eq]
  exact Nat.nth_mem_of_infinite hinf _

/-- Necessary and sufficient condition on `S : Finset ℕ` for the existence of an INEP `S`-difference
set admitting a minimal additive complement: such a set `W : Set ℕ` exists if and only if
`2 ≤ S.card` and every element of `S` is positive. -/
theorem exists_isInepDiffSet_and_hasMinimalAddComplement_iff {S : Finset ℕ} :
    (∃ W : Set ℕ, IsInepDiffSet S W ∧ HasMinimalAddComplement W) ↔
      2 ≤ S.card ∧ ∀ s ∈ S, 0 < s :=
  ⟨fun ⟨_, hW, _⟩ ↦ card_ge_two_and_forall_pos_of_isInepDiffSet hW,
    fun ⟨hcard, hpos⟩ ↦ exists_isInepDiffSet_and_hasMinimalAddComplement hcard hpos⟩

/-- Necessary and sufficient condition on `S : Finset ℕ` for the existence of an INEP `S`-difference
set: such a set `W : Set ℕ` exists if and only if `2 ≤ S.card` and every element of `S` is
positive. -/
theorem exists_isInepDiffSet_iff {S : Finset ℕ} :
    (∃ W : Set ℕ, IsInepDiffSet S W) ↔ 2 ≤ S.card ∧ ∀ s ∈ S, 0 < s :=
  ⟨fun ⟨_, hW⟩ ↦ card_ge_two_and_forall_pos_of_isInepDiffSet hW,
    fun ⟨hcard, hpos⟩ ↦
      let ⟨W, hW, _⟩ := exists_isInepDiffSet_and_hasMinimalAddComplement hcard hpos
      ⟨W, hW⟩⟩

/-! ### 3. Section 1 special-case corollaries -/

/-- Existence of an infinite, not eventually periodic `{1, 2}`-difference set `W : Set ℕ` whose
consecutive differences lie in `{1, 2}` and which admits a minimal additive complement in `ℤ`. -/
theorem exists_inep_diff_one_two :
    ∃ W : Set ℕ, IsInepDiffSet {1, 2} W ∧
      (∀ i : ℕ, Nat.nth (· ∈ W) (i + 1) - Nat.nth (· ∈ W) i ∈ ({1, 2} : Set ℕ)) ∧
      HasMinimalAddComplement W := by
  obtain ⟨W, hW, hC⟩ :=
    exists_isInepDiffSet_and_hasMinimalAddComplement (S := {1, 2}) (by decide) (by decide)
  refine ⟨W, hW, fun i ↦ ?_, hC⟩
  have hmem := (isDiffSet_iff.mp (isInepDiffSet_iff.mp hW).1).2.1 i
  simpa using hmem

/-- For every integer `T ≥ 2`, there exists an infinite, not eventually periodic
`(Finset.Icc 1 T)`-difference set `W : Set ℕ` admitting a minimal additive complement in `ℤ`. -/
theorem exists_inep_diff_Icc_one {T : ℕ} (hT : 2 ≤ T) :
    ∃ W : Set ℕ, IsInepDiffSet (Finset.Icc 1 T) W ∧ HasMinimalAddComplement W := by
  refine exists_isInepDiffSet_and_hasMinimalAddComplement ?_ fun s hs ↦ ?_
  · rw [Nat.card_Icc]
    omega
  · exact (Finset.mem_Icc.mp hs).1

/-- For any two distinct positive integers `c` and `d`, there exists an infinite, not eventually
periodic `{c, d}`-difference set `W : Set ℕ` admitting a minimal additive complement in `ℤ`. -/
theorem exists_inep_diff_pair {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (hne : c ≠ d) :
    ∃ W : Set ℕ, IsInepDiffSet {c, d} W ∧ HasMinimalAddComplement W := by
  refine exists_isInepDiffSet_and_hasMinimalAddComplement ?_ ?_
  · rw [Finset.card_pair hne]
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact hc
    · rw [Finset.mem_singleton.mp hs']
      exact hd

/-- For any distinct natural numbers `c ≠ d` with `0 < d` and `c ∣ d`, there exists an infinite, not
eventually periodic `{c, d}`-difference set `W : Set ℕ` admitting a minimal additive complement in
`ℤ`. -/
theorem exists_inep_diff_pair_of_dvd {c d : ℕ} (hd : 0 < d) (hne : c ≠ d) (hdvd : c ∣ d) :
    ∃ W : Set ℕ, IsInepDiffSet {c, d} W ∧ HasMinimalAddComplement W :=
  exists_inep_diff_pair (Nat.pos_of_dvd_of_pos hdvd hd) hd hne

/-- For any integers `1 ≤ r < m` and `h : ℕ` satisfying `h ≡ r [MOD m]`, there exists an infinite,
not eventually periodic `{m, h}`-difference set `W : Set ℕ` admitting a minimal additive complement
in `ℤ`. -/
theorem exists_inep_diff_of_modEq {m r h : ℕ} (hr : 1 ≤ r) (hrm : r < m)
    (hmod : h ≡ r [MOD m]) :
    ∃ W : Set ℕ, IsInepDiffSet {m, h} W ∧ HasMinimalAddComplement W := by
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (hr.trans hrm.le)
  have hrem : h % m = r := Eq.trans hmod (Nat.mod_eq_of_lt hrm)
  have hh : 0 < h := by
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · rw [Nat.zero_mod] at hrem
      omega
    · exact hpos
  have hne : m ≠ h := by
    intro heq
    rw [← heq, Nat.mod_self] at hrem
    omega
  exact exists_inep_diff_pair hm hh hne

/-- For any integer `m ≥ 2` and natural number `h` satisfying `h ≡ 1 [MOD m]`, there exists an
infinite, not eventually periodic `{m, h}`-difference set `W : Set ℕ` admitting a minimal additive
complement in `ℤ`. -/
theorem exists_inep_diff_of_modEq_one {m h : ℕ} (hm : 2 ≤ m) (hmod : h ≡ 1 [MOD m]) :
    ∃ W : Set ℕ, IsInepDiffSet {m, h} W ∧ HasMinimalAddComplement W :=
  exists_inep_diff_of_modEq le_rfl hm hmod

/-- For any positive integers `m ≥ 1` and `r ≥ 1`, there exists an infinite, not eventually periodic
`{m, m + r}`-difference set `W : Set ℕ` admitting a minimal additive complement in `ℤ`. -/
theorem exists_inep_diff_add_of_pos {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ W : Set ℕ, IsInepDiffSet {m, m + r} W ∧ HasMinimalAddComplement W :=
  exists_inep_diff_pair hm (Nat.add_pos_left hm r) (Nat.ne_of_lt (Nat.lt_add_of_pos_right hr))

/-! ### 4. Concrete intended-domain witnesses across all three proof regimes -/

/-- Concrete three-element witness in the `1 ∈ S` regime (`S = {1, 3, 5}`). -/
theorem exists_isInepDiffSet_one_three_five :
    ∃ W : Set ℕ, IsInepDiffSet {1, 3, 5} W ∧ HasMinimalAddComplement W :=
  exists_isInepDiffSet_and_hasMinimalAddComplement (by decide) (by decide)

/-- Concrete three-element witness in the coprime `s₁ ≥ 2` regime (`S = {4, 6, 7}`, with
`gcd(4, 6, 7) = 1` and non-unit remainder `6 % 4 = 2`). -/
theorem exists_isInepDiffSet_four_six_seven :
    ∃ W : Set ℕ, IsInepDiffSet {4, 6, 7} W ∧ HasMinimalAddComplement W :=
  exists_isInepDiffSet_and_hasMinimalAddComplement (by decide) (by decide)

/-- Concrete three-element witness in the non-coprime dilated regime (`S = {6, 10, 14}`, with
`gcd(6, 10, 14) = 2` scaling the coprime set `{3, 5, 7}`). -/
theorem exists_isInepDiffSet_six_ten_fourteen :
    ∃ W : Set ℕ, IsInepDiffSet {6, 10, 14} W ∧ HasMinimalAddComplement W :=
  exists_isInepDiffSet_and_hasMinimalAddComplement (by decide) (by decide)

end Papers.arxiv_2607_27059
