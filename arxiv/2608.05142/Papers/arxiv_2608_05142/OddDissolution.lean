module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Mogielnicki, Ken Ono, Niels Voss,
   Jujian Zhang, "A bijective proof of a partition theorem of Berkovich and Uncu",
   arXiv:2608.05142, https://arxiv.org/abs/2608.05142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_05142/README.md.
-/

public import Papers.arxiv_2608_05142.Defs

/-!
# Odd-Part Dissolution Bijection $\psi^{-1} : \mathcal{A}_2(n) \simeq \mathcal{O}(n)$

This module formalizes Map 3 of the Berkovich--Uncu bijection: the odd-part dissolution map
$\psi^{-1} : \mathcal{A}_2(n) \to \mathcal{O}(n)$ and its inverse
$\psi : \mathcal{O}(n) \to \mathcal{A}_2(n)$ (Chen--Gao--Ji--Li), together with the odd-parity
multiplicity characterization and residue-modulo-4 tracking needed to connect $\mathcal{A}_2(n)$
with Glaisher's bijection.

## Main declarations

- `Papers.arxiv_2608_05142.psiInvParts`, `Papers.arxiv_2608_05142.psiParts`: multiset-level
  dissolution and odd-part pairing operations, together with sum, membership, multiplicity, and
  mutual inverse identities.
- `Papers.arxiv_2608_05142.psiInvEquiv`, `Papers.arxiv_2608_05142.psiEquiv`: the explicit
  equivalence `{β : n.Partition // β ∈ A2 n} ≃ {μ : n.Partition // μ ∈ Nat.Partition.odds n}`
  and its inverse.
- `Papers.arxiv_2608_05142.count_psiInv`, `Papers.arxiv_2608_05142.count_psi_of_odd`,
  `Papers.arxiv_2608_05142.count_psi_two_mul_of_odd`, `Papers.arxiv_2608_05142.count_psi`:
  multiplicity formulas for $\psi^{-1}$ and $\psi$.
- `Papers.arxiv_2608_05142.odd_count_psiInv_iff`,
  `Papers.arxiv_2608_05142.card_odd_count_psiInv_mod_four`: parity invariance of odd-part
  multiplicities and residue-modulo-4 count preservation.
- `Papers.arxiv_2608_05142.psiInv_example`: verification of $\psi^{-1}(10, 3, 2, 1) =
  (5, 5, 3, 1, 1, 1)$.

## Source correspondence

Source file: `main-5.tex` (`arXiv:2608.05142`), Section 2.4:

- `\label{def:psiinv}`: `psiInvParts`, `psiParts`, `psiInvEquiv`, `psiEquiv`, `psiInvEquiv_parts`,
  `psiEquiv_parts`, `count_psiInv`, `count_psi`, `card_A2_eq_card_odds`.
- `\label{ex:psiinv}`: `psiInv_example`.
- `\label{lem:psiinv}`: `odd_count_psiInv_iff`, `card_odd_count_psiInv_mod_four`,
  `r1_eq_card_odd_count_psiInv`, `r3_eq_card_odd_count_psiInv`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_05142

/-! ### Multiset Dissolution and Contraction -/

private theorem count_finset_sum_nat {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ)
    (x : ℕ) : (∑ i ∈ s, f i).count x = ∑ i ∈ s, (f i).count x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.count_add, ih]

private theorem odd_of_mem_odds {n : ℕ} {μ : n.Partition} (hμ : μ ∈ Nat.Partition.odds n) :
    ∀ m ∈ μ.parts, Odd m := by
  simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
    true_and, Nat.not_even_iff_odd] at hμ
  exact hμ

/-- Multiset-level odd dissolution: leaves odd parts unchanged and replaces each even part `x` by
two copies of `x / 2`. -/
def psiInvParts (s : Multiset ℕ) : Multiset ℕ :=
  s.bind fun x ↦ if x % 2 = 1 then {x} else {x / 2, x / 2}

/-- Unfolding equation for `psiInvParts`. -/
theorem psiInvParts_def (s : Multiset ℕ) :
    psiInvParts s = s.bind fun x ↦ if x % 2 = 1 then {x} else {x / 2, x / 2} := by rfl

/-- `psiInvParts` maps the empty multiset to `0`. -/
@[simp]
theorem psiInvParts_zero : psiInvParts 0 = 0 := by
  rw [psiInvParts_def]
  rfl

/-- `psiInvParts` distributes over `::ₘ`. -/
@[simp]
theorem psiInvParts_cons (x : ℕ) (s : Multiset ℕ) :
    psiInvParts (x ::ₘ s) =
      (if x % 2 = 1 then {x} else {x / 2, x / 2}) + psiInvParts s := by
  simp [psiInvParts_def]

/-- `psiInvParts` distributes over multiset addition. -/
@[simp]
theorem psiInvParts_add (s t : Multiset ℕ) :
    psiInvParts (s + t) = psiInvParts s + psiInvParts t := by
  simp [psiInvParts_def]

/-- List-level evaluation of `psiInvParts` on a coerced list. -/
@[simp]
theorem psiInvParts_coe (l : List ℕ) :
    psiInvParts (l : Multiset ℕ) =
      ((l.flatMap fun x ↦ if x % 2 = 1 then [x] else [x / 2, x / 2]) : Multiset ℕ) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [← Multiset.cons_coe, psiInvParts_cons, ih, List.flatMap_cons, ← Multiset.coe_add]
    split_ifs <;> rfl

/-- `psiInvParts` preserves the multiset sum. -/
@[simp]
theorem sum_psiInvParts (s : Multiset ℕ) : (psiInvParts s).sum = s.sum := by
  rw [psiInvParts_def, Multiset.sum_bind]
  have hmap : (s.map fun x ↦ (if x % 2 = 1 then ({x} : Multiset ℕ) else {x / 2, x / 2}).sum) =
      s.map id := by
    refine Multiset.map_congr rfl fun x _ ↦ ?_
    split_ifs
    · simp
    · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, id]; omega
  rw [hmap, Multiset.map_id]

/-- Membership characterization for `psiInvParts`. -/
theorem mem_psiInvParts_iff {s : Multiset ℕ} {y : ℕ} :
    y ∈ psiInvParts s ↔
      ∃ x ∈ s, (x % 2 = 1 ∧ y = x) ∨ (x % 2 = 0 ∧ y = x / 2) := by
  rw [psiInvParts_def, Multiset.mem_bind]
  constructor
  · rintro ⟨x, hx, hy⟩
    split_ifs at hy with hodd
    · rw [Multiset.mem_singleton] at hy; exact ⟨x, hx, Or.inl ⟨hodd, hy⟩⟩
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        or_self] at hy
      exact ⟨x, hx, Or.inr ⟨by omega, hy⟩⟩
  · rintro ⟨x, hx, ⟨hodd, hy⟩ | ⟨heven, hy⟩⟩ <;> refine ⟨x, hx, ?_⟩
    · rw [hy]; simp [hodd]
    · rw [hy]; simp [show x % 2 ≠ 1 by omega]

/-- `psiInvParts` preserves positivity of parts. -/
theorem pos_of_mem_psiInvParts {s : Multiset ℕ} (hpos : ∀ x ∈ s, 0 < x)
    {y : ℕ} (hy : y ∈ psiInvParts s) : 0 < y := by
  rcases mem_psiInvParts_iff.mp hy with ⟨x, hx, ⟨_, hyx⟩ | ⟨heven, hyx⟩⟩
  · rw [hyx]; exact hpos x hx
  · have hxpos := hpos x hx; rw [hyx]; omega

/-- When no part of `s` is divisible by `4`, every part of `psiInvParts s` is odd. -/
theorem odd_of_mem_psiInvParts {s : Multiset ℕ} (hdvd : ∀ x ∈ s, ¬ 4 ∣ x)
    {y : ℕ} (hy : y ∈ psiInvParts s) : Odd y := by
  rcases mem_psiInvParts_iff.mp hy with ⟨x, hx, ⟨hodd, hyx⟩ | ⟨heven, hyx⟩⟩
  · rw [hyx]; exact Nat.odd_iff.mpr hodd
  · have hndvd := hdvd x hx; rw [hyx]; exact Nat.odd_iff.mpr (by omega)

/-- Multiplicity of an odd value `m` in `psiInvParts s`. -/
theorem count_psiInvParts {s : Multiset ℕ} {m : ℕ} (hm : Odd m) :
    (psiInvParts s).count m = s.count m + 2 * s.count (2 * m) := by
  have hmmod : m % 2 = 1 := Nat.odd_iff.mp hm
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [psiInvParts_cons, Multiset.count_add, ih, Multiset.count_cons, Multiset.count_cons]
    split_ifs <;> simp only [Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_singleton]
    all_goals split_ifs <;> omega

/-- Every even value has multiplicity `0` in `psiInvParts s` when no part of `s` is divisible by
`4`. -/
theorem count_psiInvParts_of_even {s : Multiset ℕ} (hdvd : ∀ x ∈ s, ¬ 4 ∣ x)
    {m : ℕ} (hm : Even m) : (psiInvParts s).count m = 0 :=
  Multiset.count_eq_zero.mpr fun hmem ↦
    Nat.not_odd_iff_even.mpr hm (odd_of_mem_psiInvParts hdvd hmem)

/-- If all parts of `s` are odd, `psiInvParts` fixes `s`. -/
theorem psiInvParts_eq_self_of_odd {s : Multiset ℕ} (hodd : ∀ x ∈ s, Odd x) :
    psiInvParts s = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hxmod : x % 2 = 1 := Nat.odd_iff.mp (hodd x (Multiset.mem_cons_self x s))
    rw [psiInvParts_cons, ih (fun y hy ↦ hodd y (Multiset.mem_cons_of_mem hy))]
    simp [hxmod]

/-- Multiset-level inverse dissolution `ψ`: pairs copies of each part `m` into `m / 2` copies of
`2 * m` and `m % 2` copies of `m`. -/
def psiParts (s : Multiset ℕ) : Multiset ℕ :=
  ∑ m ∈ s.toFinset,
    (Multiset.replicate (s.count m / 2) (2 * m) + Multiset.replicate (s.count m % 2) m)

/-- Unfolding equation for `psiParts`. -/
theorem psiParts_def (s : Multiset ℕ) :
    psiParts s =
      ∑ m ∈ s.toFinset,
        (Multiset.replicate (s.count m / 2) (2 * m) + Multiset.replicate (s.count m % 2) m) := by
  rfl

/-- `psiParts` maps the empty multiset to `0`. -/
@[simp]
theorem psiParts_zero : psiParts 0 = 0 := by simp [psiParts_def]

/-- `psiParts` preserves the multiset sum. -/
@[simp]
theorem sum_psiParts (s : Multiset ℕ) : (psiParts s).sum = s.sum := by
  rw [psiParts_def, Multiset.sum_sum]
  calc ∑ m ∈ s.toFinset,
        (Multiset.replicate (s.count m / 2) (2 * m) +
          Multiset.replicate (s.count m % 2) m).sum
      = ∑ m ∈ s.toFinset, s.count m • m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
        have hdiv : 2 * (s.count m / 2) + s.count m % 2 = s.count m := Nat.div_add_mod _ 2
        rw [← Nat.mul_assoc, Nat.mul_comm (s.count m / 2) 2, ← Nat.add_mul, hdiv]
    _ = s.sum := (Finset.sum_multiset_count s).symm

/-- Membership characterization for `psiParts`. -/
theorem mem_psiParts_iff {s : Multiset ℕ} {x : ℕ} :
    x ∈ psiParts s ↔
      ∃ m ∈ s, (2 ≤ s.count m ∧ x = 2 * m) ∨ (s.count m % 2 = 1 ∧ x = m) := by
  rw [psiParts_def, Multiset.mem_sum]
  constructor
  · rintro ⟨m, hm, hx⟩
    rw [Multiset.mem_toFinset] at hm
    simp only [Multiset.mem_add, Multiset.mem_replicate, ne_eq] at hx
    rcases hx with ⟨hc, hxm⟩ | ⟨hc, hxm⟩
    · exact ⟨m, hm, Or.inl ⟨by omega, hxm⟩⟩
    · exact ⟨m, hm, Or.inr ⟨by omega, hxm⟩⟩
  · rintro ⟨m, hm, ⟨hc, hx⟩ | ⟨hc, hx⟩⟩ <;> refine ⟨m, Multiset.mem_toFinset.mpr hm, ?_⟩ <;>
      rw [hx] <;> simp [Multiset.mem_replicate, show s.count m / 2 ≠ 0 ↔ 2 ≤ s.count m by omega,
        hc]

/-- `psiParts` preserves positivity of parts. -/
theorem pos_of_mem_psiParts {s : Multiset ℕ} (hpos : ∀ m ∈ s, 0 < m)
    {x : ℕ} (hx : x ∈ psiParts s) : 0 < x := by
  rcases mem_psiParts_iff.mp hx with ⟨m, hm, ⟨_, hxm⟩ | ⟨_, hxm⟩⟩ <;> rw [hxm]
  · exact Nat.mul_pos (by omega) (hpos m hm)
  · exact hpos m hm

/-- When all parts of `s` are odd, no part of `psiParts s` is divisible by `4`. -/
theorem not_four_dvd_of_mem_psiParts {s : Multiset ℕ} (hodd : ∀ m ∈ s, Odd m)
    {x : ℕ} (hx : x ∈ psiParts s) : ¬ 4 ∣ x := by
  rcases mem_psiParts_iff.mp hx with ⟨m, hm, ⟨_, hxm⟩ | ⟨_, hxm⟩⟩ <;>
    have hmmod : m % 2 = 1 := Nat.odd_iff.mp (hodd m hm) <;> omega

/-- Multiplicity of an odd value `m` in `psiParts s`. -/
theorem count_psiParts_of_odd (s : Multiset ℕ) {m : ℕ} (hm : Odd m) :
    (psiParts s).count m = s.count m % 2 := by
  have hmmod : m % 2 = 1 := Nat.odd_iff.mp hm
  rw [psiParts_def, count_finset_sum_nat, Finset.sum_eq_single m]
  · simp only [Multiset.count_add, Multiset.count_replicate]; split_ifs <;> omega
  · intro y _ hy; simp only [Multiset.count_add, Multiset.count_replicate]; split_ifs <;> omega
  · intro hnot
    have hcnt0 : s.count m = 0 := Multiset.count_eq_zero.mpr (by simpa using hnot)
    simp [hcnt0]

/-- Multiplicity of `2 * m` in `psiParts s` when `s` consists of odd parts and `m` is odd. -/
theorem count_psiParts_two_mul_of_odd {s : Multiset ℕ} (hodd : ∀ y ∈ s, Odd y)
    {m : ℕ} (hm : Odd m) : (psiParts s).count (2 * m) = s.count m / 2 := by
  have hmmod : m % 2 = 1 := Nat.odd_iff.mp hm
  rw [psiParts_def, count_finset_sum_nat, Finset.sum_eq_single m]
  · simp only [Multiset.count_add, Multiset.count_replicate]; split_ifs <;> omega
  · intro y hy hyne
    have hyodd : y % 2 = 1 := Nat.odd_iff.mp (hodd y (Multiset.mem_toFinset.mp hy))
    simp only [Multiset.count_add, Multiset.count_replicate]; split_ifs <;> omega
  · intro hnot
    have hcnt0 : s.count m = 0 := Multiset.count_eq_zero.mpr (by simpa using hnot)
    simp [hcnt0]

private theorem count_le_one_of_odd_bound {s : Multiset ℕ}
    (hcnt : ∀ x ∈ s, Odd x → s.count x ≤ 1) {x : ℕ} (hx : Odd x) : s.count x ≤ 1 := by
  by_cases hmem : x ∈ s
  · exact hcnt x hmem hx
  · simp [Multiset.count_eq_zero.mpr hmem]

/-- Round-trip identity `psiParts (psiInvParts s) = s` on multisets satisfying the `A₂` part
conditions. -/
theorem psiParts_psiInvParts {s : Multiset ℕ} (hpos : ∀ x ∈ s, 0 < x)
    (hdvd : ∀ x ∈ s, ¬ 4 ∣ x) (hcnt : ∀ x ∈ s, Odd x → s.count x ≤ 1) :
    psiParts (psiInvParts s) = s := by
  ext x
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · have hnotL : 0 ∉ psiParts (psiInvParts s) := fun h0 ↦ Nat.lt_irrefl 0
      (pos_of_mem_psiParts (fun y hy ↦ pos_of_mem_psiInvParts hpos hy) h0)
    have hnotR : 0 ∉ s := fun h0 ↦ Nat.lt_irrefl 0 (hpos 0 h0)
    rw [Multiset.count_eq_zero.mpr hnotL, Multiset.count_eq_zero.mpr hnotR]
  · by_cases hxodd : Odd x
    · rw [count_psiParts_of_odd _ hxodd, count_psiInvParts hxodd]
      have hxle := count_le_one_of_odd_bound hcnt hxodd
      omega
    · have hxeven : x % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hxodd)
      by_cases hx4 : 4 ∣ x
      · have hnotL : x ∉ psiParts (psiInvParts s) := fun hmem ↦
          not_four_dvd_of_mem_psiParts (fun y hy ↦ odd_of_mem_psiInvParts hdvd hy) hmem hx4
        rw [Multiset.count_eq_zero.mpr hnotL, Multiset.count_eq_zero.mpr fun hm ↦ hdvd x hm hx4]
      · set m := x / 2
        have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
        rw [show x = 2 * m by omega,
          count_psiParts_two_mul_of_odd (fun y hy ↦ odd_of_mem_psiInvParts hdvd hy) hmodd,
          count_psiInvParts hmodd]
        have hmle := count_le_one_of_odd_bound hcnt hmodd
        omega

/-- Round-trip identity `psiInvParts (psiParts s) = s` on multisets of odd parts. -/
theorem psiInvParts_psiParts {s : Multiset ℕ} (hodd : ∀ m ∈ s, Odd m) :
    psiInvParts (psiParts s) = s := by
  ext m
  by_cases hmodd : Odd m
  · rw [count_psiInvParts hmodd, count_psiParts_of_odd s hmodd,
      count_psiParts_two_mul_of_odd hodd hmodd]
    omega
  · rw [count_psiInvParts_of_even (fun x hx ↦ not_four_dvd_of_mem_psiParts hodd hx)
      (Nat.not_odd_iff_even.mp hmodd)]
    exact (Multiset.count_eq_zero.mpr fun hmem ↦ hmodd (hodd m hmem)).symm

/-! ### The Bijection `ψ⁻¹ : A₂(n) ≃ O(n)` and Its Inverse `ψ` -/

/-- Explicit bijection `ψ⁻¹ : A₂(n) ≃ O(n)` dissolving each even part `2m` into two copies of `m`
and leaving odd parts unchanged. -/
def psiInvEquiv (n : ℕ) :
    {β : n.Partition // β ∈ A2 n} ≃ {μ : n.Partition // μ ∈ Nat.Partition.odds n} where
  toFun β :=
    ⟨{ parts := psiInvParts β.1.parts
       parts_pos := fun {y} hy ↦ pos_of_mem_psiInvParts (fun x hx ↦ β.1.parts_pos hx) hy
       parts_sum := by rw [sum_psiInvParts, β.1.parts_sum] },
     by
       have hA2 := (isA2_iff β.1).mp (mem_A2.mp β.2)
       simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
         true_and, Nat.not_even_iff_odd]
       exact fun y hy ↦ odd_of_mem_psiInvParts hA2.1 hy⟩
  invFun μ :=
    ⟨{ parts := psiParts μ.1.parts
       parts_pos := fun {x} hx ↦ pos_of_mem_psiParts (fun m hm ↦ μ.1.parts_pos hm) hx
       parts_sum := by rw [sum_psiParts, μ.1.parts_sum] },
     by
       rw [mem_A2, isA2_iff]
       refine ⟨fun x hx ↦ not_four_dvd_of_mem_psiParts (odd_of_mem_odds μ.2) hx, fun m _ hm ↦ ?_⟩
       rw [count_psiParts_of_odd μ.1.parts hm]
       omega⟩
  left_inv β := by
    ext1; apply Nat.Partition.ext
    have hA2 := (isA2_iff β.1).mp (mem_A2.mp β.2)
    exact psiParts_psiInvParts (fun x hx ↦ β.1.parts_pos hx) hA2.1 hA2.2
  right_inv μ := by
    ext1; apply Nat.Partition.ext
    exact psiInvParts_psiParts (odd_of_mem_odds μ.2)

/-- The inverse bijection `ψ : O(n) ≃ A₂(n)` of Chen--Gao--Ji--Li. -/
def psiEquiv (n : ℕ) :
    {μ : n.Partition // μ ∈ Nat.Partition.odds n} ≃ {β : n.Partition // β ∈ A2 n} :=
  (psiInvEquiv n).symm

/-- Unfolding equation for `psiEquiv`. -/
theorem psiEquiv_def (n : ℕ) : psiEquiv n = (psiInvEquiv n).symm := by rfl

/-- Parts of `(psiInvEquiv n β).1`. -/
@[simp]
theorem psiInvEquiv_parts {n : ℕ} (β : {β : n.Partition // β ∈ A2 n}) :
    (psiInvEquiv n β).1.parts = psiInvParts β.1.parts := by rfl

/-- Parts of `(psiEquiv n μ).1`. -/
@[simp]
theorem psiEquiv_parts {n : ℕ} (μ : {μ : n.Partition // μ ∈ Nat.Partition.odds n}) :
    (psiEquiv n μ).1.parts = psiParts μ.1.parts := by rfl

/-- Multiplicity formula for an odd part `m` under `psiInvEquiv`:
`mult_μ(m) = mult_β(m) + 2 * mult_β(2m)`. -/
theorem count_psiInv {n : ℕ} (β : {β : n.Partition // β ∈ A2 n}) {m : ℕ} (hm : Odd m) :
    (psiInvEquiv n β).1.parts.count m = β.1.parts.count m + 2 * β.1.parts.count (2 * m) := by
  rw [psiInvEquiv_parts, count_psiInvParts hm]

/-- Multiplicity of an odd value `m` under `psiEquiv`. -/
theorem count_psi_of_odd {n : ℕ} (μ : {μ : n.Partition // μ ∈ Nat.Partition.odds n})
    {m : ℕ} (hm : Odd m) : (psiEquiv n μ).1.parts.count m = μ.1.parts.count m % 2 := by
  rw [psiEquiv_parts, count_psiParts_of_odd μ.1.parts hm]

/-- Multiplicity of `2 * m` (with `m` odd) under `psiEquiv`. -/
theorem count_psi_two_mul_of_odd {n : ℕ} (μ : {μ : n.Partition // μ ∈ Nat.Partition.odds n})
    {m : ℕ} (hm : Odd m) : (psiEquiv n μ).1.parts.count (2 * m) = μ.1.parts.count m / 2 := by
  rw [psiEquiv_parts, count_psiParts_two_mul_of_odd (odd_of_mem_odds μ.2) hm]

/-- Combined multiplicity formula for `psiEquiv` at an odd value `m` and its double `2 * m`. -/
theorem count_psi {n : ℕ} (μ : {μ : n.Partition // μ ∈ Nat.Partition.odds n})
    {m : ℕ} (hm : Odd m) :
    (psiEquiv n μ).1.parts.count m = μ.1.parts.count m % 2 ∧
      (psiEquiv n μ).1.parts.count (2 * m) = μ.1.parts.count m / 2 :=
  ⟨count_psi_of_odd μ hm, count_psi_two_mul_of_odd μ hm⟩

/-- Cardinality equality `#(A2 n) = #(Nat.Partition.odds n)` witnessed by `psiInvEquiv`. -/
theorem card_A2_eq_card_odds (n : ℕ) : #(A2 n) = #(Nat.Partition.odds n) := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (psiInvEquiv n)

/-- If every part of `β ∈ A₂(n)` is already odd, then `psiInvEquiv` fixes `β`. -/
theorem psiInvEquiv_eq_self_of_mem_odds {n : ℕ} (β : {β : n.Partition // β ∈ A2 n})
    (hodd : β.1 ∈ Nat.Partition.odds n) : (psiInvEquiv n β).1 = β.1 := by
  apply Nat.Partition.ext
  rw [psiInvEquiv_parts]
  exact psiInvParts_eq_self_of_odd (odd_of_mem_odds hodd)

/-! ### Odd Multiplicities and Residue Preservation (`lem:psiinv`) -/

/-- For an odd value `m`, `m` has odd multiplicity in `ψ⁻¹(β)` if and only if `m` is a part of
`β`. -/
theorem odd_count_psiInv_iff {n : ℕ} (β : {β : n.Partition // β ∈ A2 n})
    {m : ℕ} (hm : Odd m) :
    Odd ((psiInvEquiv n β).1.parts.count m) ↔ m ∈ β.1.parts := by
  rw [count_psiInv β hm]
  have hA2 := (isA2_iff β.1).mp (mem_A2.mp β.2)
  constructor
  · intro hodd
    have hcnt : β.1.parts.count m ≠ 0 := fun h0 ↦ by
      rw [h0, zero_add] at hodd
      exact Nat.not_odd_iff_even.mpr (even_two_mul _) hodd
    exact Multiset.count_pos.mp (Nat.pos_of_ne_zero hcnt)
  · intro hmem
    have hpos : 0 < β.1.parts.count m := Multiset.count_pos.mpr hmem
    have hle : β.1.parts.count m ≤ 1 := hA2.2 m hmem hm
    rw [show β.1.parts.count m = 1 by omega]
    exact ⟨β.1.parts.count (2 * m), by omega⟩

/-- The set of odd-multiplicity parts congruent to `a ∈ {1, 3}` modulo `4` in `ψ⁻¹(β)` equals the
set of parts of `β` congruent to `a` modulo `4`. -/
theorem toFinset_odd_count_psiInv_mod_four {n : ℕ} (β : {β : n.Partition // β ∈ A2 n})
    (a : ℕ) (ha : a = 1 ∨ a = 3) :
    (psiInvEquiv n β).1.parts.toFinset.filter
        (fun m ↦ m % 4 = a ∧ Odd ((psiInvEquiv n β).1.parts.count m)) =
      (β.1.parts.filter (· % 4 = a)).toFinset := by
  ext m
  simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_filter]
  constructor
  · rintro ⟨_, hmod, hodd⟩
    exact ⟨(odd_count_psiInv_iff β (Nat.odd_iff.mpr (by omega))).mp hodd, hmod⟩
  · rintro ⟨hmem, hmod⟩
    have hodd := (odd_count_psiInv_iff β (Nat.odd_iff.mpr (by omega))).mpr hmem
    exact ⟨Multiset.count_pos.mp (by rcases hodd with ⟨k, hk⟩; omega), hmod, hodd⟩

/-- For `a ∈ {1, 3}`, the number of values congruent to `a` modulo `4` occurring with odd
multiplicity in `ψ⁻¹(β)` equals `resCount a β`. -/
theorem card_odd_count_psiInv_mod_four {n : ℕ} (β : {β : n.Partition // β ∈ A2 n})
    (a : ℕ) (ha : a = 1 ∨ a = 3) :
    #((psiInvEquiv n β).1.parts.toFinset.filter
        fun m ↦ m % 4 = a ∧ Odd ((psiInvEquiv n β).1.parts.count m)) = resCount a β.1 := by
  rw [toFinset_odd_count_psiInv_mod_four β a ha, resCount_def]
  have hA2 := (isA2_iff β.1).mp (mem_A2.mp β.2)
  refine Multiset.toFinset_card_of_nodup (Multiset.nodup_iff_count_le_one.mpr fun m ↦ ?_)
  rw [Multiset.count_filter]
  split_ifs with hmod
  · by_cases hmem : m ∈ β.1.parts
    · exact hA2.2 m hmem (Nat.odd_iff.mpr (by omega))
    · simp [Multiset.count_eq_zero.mpr hmem]
  · exact zero_le_one

/-- Residue-`1` modulo `4` transfer for `ψ⁻¹`. -/
theorem r1_eq_card_odd_count_psiInv {n : ℕ} (β : {β : n.Partition // β ∈ A2 n}) :
    r1 β.1 =
      #((psiInvEquiv n β).1.parts.toFinset.filter
        fun m ↦ m % 4 = 1 ∧ Odd ((psiInvEquiv n β).1.parts.count m)) := by
  rw [r1_def, card_odd_count_psiInv_mod_four β 1 (Or.inl rfl)]

/-- Residue-`3` modulo `4` transfer for `ψ⁻¹`. -/
theorem r3_eq_card_odd_count_psiInv {n : ℕ} (β : {β : n.Partition // β ∈ A2 n}) :
    r3 β.1 =
      #((psiInvEquiv n β).1.parts.toFinset.filter
        fun m ↦ m % 4 = 3 ∧ Odd ((psiInvEquiv n β).1.parts.count m)) := by
  rw [r3_def, card_odd_count_psiInv_mod_four β 3 (Or.inr rfl)]

/-! ### Worked Examples (`ex:psiinv`) -/

/-- Verification of the worked example `ψ⁻¹(10, 3, 2, 1) = (5, 5, 3, 1, 1, 1)` and its odd
multiplicities `(2, 1, 3)` at `m = 5, 3, 1`. -/
theorem psiInv_example :
    ∃ hβ : ofPosList 16 [10, 3, 2, 1] (by decide) rfl ∈ A2 16,
      (psiInvEquiv 16 ⟨ofPosList 16 [10, 3, 2, 1] (by decide) rfl, hβ⟩).1 =
          ofPosList 16 [5, 5, 3, 1, 1, 1] (by decide) rfl ∧
        (psiInvEquiv 16 ⟨ofPosList 16 [10, 3, 2, 1] (by decide) rfl, hβ⟩).1.parts.count 5 = 2 ∧
        (psiInvEquiv 16 ⟨ofPosList 16 [10, 3, 2, 1] (by decide) rfl, hβ⟩).1.parts.count 3 = 1 ∧
        (psiInvEquiv 16 ⟨ofPosList 16 [10, 3, 2, 1] (by decide) rfl, hβ⟩).1.parts.count 1 = 3 := by
  have hβ : ofPosList 16 [10, 3, 2, 1] (by decide) rfl ∈ A2 16 := by
    rw [mem_A2, isA2_ofPosList (n := 16) (l := [10, 3, 2, 1]) (by decide) (by decide) rfl,
      isA2List_iff]; decide
  have h1 := ofPosList_parts 16 [10, 3, 2, 1] (by decide) rfl
  have h2 := ofPosList_parts 16 [5, 5, 3, 1, 1, 1] (by decide) rfl
  have hcnt : ∀ {m : ℕ}, Odd m →
      (psiInvEquiv 16 ⟨ofPosList 16 [10, 3, 2, 1] (by decide) rfl, hβ⟩).1.parts.count m =
        (([10, 3, 2, 1] : List ℕ) : Multiset ℕ).count m +
          2 * (([10, 3, 2, 1] : List ℕ) : Multiset ℕ).count (2 * m) := fun hm ↦ by
    rw [count_psiInv ⟨ofPosList 16 [10, 3, 2, 1] (by decide) rfl, hβ⟩ hm]; dsimp only; rw [h1]
  refine ⟨hβ, ?_, by rw [hcnt (by decide)]; decide, by rw [hcnt (by decide)]; decide,
    by rw [hcnt (by decide)]; decide⟩
  apply Nat.Partition.ext
  rw [psiInvEquiv_parts]; dsimp only
  rw [h1, h2, psiInvParts_coe, Multiset.coe_eq_coe]
  decide

end Papers.arxiv_2608_05142
