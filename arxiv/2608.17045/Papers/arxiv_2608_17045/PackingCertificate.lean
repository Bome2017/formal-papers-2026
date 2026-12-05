module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mantovanelli, "Prime-Exponent
   Transition Geometry and Divisor Barriers Between Consecutive Highly Composite Numbers",
   arXiv:2608.17045, https://arxiv.org/abs/2608.17045. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17045.TwoDeletion

/-!
# Source-Profile Left Packing, Discrete Water Filling, and Coarse Budget Certificates

This module formalizes the discrete left-packing functional $G_H(t, m)$ on primes below a threshold
`t`, the greedy discrete water-filling maximizer theorem, the source-profile packing certificate,
and the two coarse entropy-budget corollaries from Subsection 6.2
of Marco Mantovanelli, *Prime-Exponent Transition Geometry and Divisor Barriers Between Consecutive
Highly Composite Numbers* (`arXiv:2608.17045`), under standard Lean axioms.

## Main declarations

- **Left-packing functional**:
  `primesLt`, `leftPackingAllocs`, `leftPackingGain`, `leftPacking`, `leftPacking_zero`,
  `leftPacking_of_le_two_of_pos`, `leftPacking_two_of_pos`.
- **Discrete water filling**:
  `waterFillingAlloc`, `water_filling_maximizer`, `leftPackingGain_eq_leftPacking_iff`.
- **Source-profile packing and coarse tests**:
  `source_profile_packing_certificate`, `coarse_packing_support_test`,
  `coarse_packing_two_two_test`.

## Source correspondence

Subsection 6.2 of
`hcn_transition_geometry.tex`:
- `\label{def:left-packing}`, `\label{eq:left-packing-functional}`:
  `primesLt`, `leftPackingAllocs`, `leftPackingGain`, `leftPacking`.
- `\label{lem:water-filling}`:
  `waterFillingAlloc`, `water_filling_maximizer`, `leftPackingGain_eq_leftPacking_iff`.
- `\label{thm:source-packing}`,
  `\label{eq:source-packing-half}`: `source_profile_packing_certificate`.
- `\label{cor:coarse-packing}`,
  `\label{eq:coarse-22-test}`: `coarse_packing_support_test`, `coarse_packing_two_two_test`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_17045

/-! ### Left-Packing Functional on Primes Below `t` -/

/-- Finite set of primes strictly below `t`. -/
def primesLt (t : ℕ) : Finset ℕ := (Finset.range t).filter Nat.Prime

/-- Definitional unfolding of `primesLt`. -/
theorem primesLt_def (t : ℕ) : primesLt t = (Finset.range t).filter Nat.Prime := rfl

/-- Membership characterization for `primesLt t`. -/
@[simp, grind =] theorem mem_primesLt_iff {t q : ℕ} :
    q ∈ primesLt t ↔ q < t ∧ q.Prime := by
  rw [primesLt_def, Finset.mem_filter, Finset.mem_range]

/-- Two is in `primesLt t` if and only if `2 < t`. -/
theorem two_mem_primesLt_iff {t : ℕ} : 2 ∈ primesLt t ↔ 2 < t := by
  simp [Nat.prime_two]

/-- `primesLt t` is nonempty if and only if `2 < t`. -/
theorem primesLt_nonempty_iff {t : ℕ} : (primesLt t).Nonempty ↔ 2 < t := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ht ↦ ⟨2, two_mem_primesLt_iff.mpr ht⟩⟩
  rw [mem_primesLt_iff] at hq
  exact hq.2.two_le.trans_lt hq.1

end Papers.arxiv_2608_17045
end

namespace Papers.arxiv_2608_17045

private noncomputable def finsuppAllocsAux : List ℕ → ℕ → Finset (ℕ →₀ ℕ)
  | [], 0 => {0}
  | [], _ + 1 => ∅
  | p :: ps, m =>
    let _ := Classical.decEq (ℕ →₀ ℕ)
    (Finset.range (m + 1)).biUnion fun k ↦
      (finsuppAllocsAux ps (m - k)).image fun x ↦ x + Finsupp.single p k

private lemma mem_finsuppAllocsAux {ps : List ℕ} (hnd : ps.Nodup) :
    ∀ {m : ℕ} {x : ℕ →₀ ℕ},
      x ∈ finsuppAllocsAux ps m ↔ (∀ q, x q ≠ 0 → q ∈ ps) ∧ ∑ q ∈ ps.toFinset, x q = m := by
  induction ps with
  | nil =>
    intro m x
    cases m with
    | zero =>
      simp only [finsuppAllocsAux, Finset.mem_singleton, List.not_mem_nil, imp_false,
        ne_eq, not_not, List.toFinset_nil, Finset.sum_empty, and_true]
      exact ⟨fun hx ↦ by subst hx; intro _; simp, fun h ↦ Finsupp.ext fun q ↦ h q⟩
    | succ m =>
      simp only [finsuppAllocsAux, Finset.notMem_empty, List.toFinset_nil, Finset.sum_empty,
        false_iff, not_and]
      intro _ h0
      exact absurd h0.symm (Nat.succ_ne_zero m)
  | cons p ps ih =>
    intro m x
    rw [List.nodup_cons] at hnd
    have hp_not : p ∉ ps := hnd.1
    simp only [finsuppAllocsAux, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hp_not)]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, y, hy, rfl⟩
      rw [ih hnd.2] at hy
      refine ⟨fun q hq ↦ ?_, ?_⟩
      · by_cases hqp : q = p
        · exact hqp ▸ List.mem_cons_self
        · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hqp, add_zero] at hq
          exact List.mem_cons_of_mem p (hy.1 q hq)
      · have hpy : y p = 0 := by
          by_contra hp0
          exact hp_not (hy.1 p hp0)
        have hsum : ∑ q ∈ ps.toFinset, (y + Finsupp.single p k) q = ∑ q ∈ ps.toFinset, y q := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hqp : q ≠ p := fun heq ↦ hp_not (heq ▸ List.mem_toFinset.mp hq)
          simp [Finsupp.single_eq_of_ne hqp]
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, hpy, zero_add]
        have hsum' : ∑ x ∈ ps.toFinset, (y x + (Finsupp.single p k) x) = ∑ q ∈ ps.toFinset, y q :=
          hsum
        rw [hsum', hy.2]
        omega
    · rintro ⟨hsupp, hsum⟩
      have hkp : x p ≤ m := by omega
      let y : ℕ →₀ ℕ := x.update p 0
      refine ⟨x p, Nat.lt_succ_of_le hkp, y, (ih hnd.2 (m := m - x p)).mpr ⟨?_, ?_⟩, ?_⟩
      · intro q hq
        by_cases hqp : q = p
        · subst hqp; simp [y] at hq
        · simp only [y, Finsupp.coe_update, Function.update_of_ne hqp] at hq
          exact (List.mem_cons.mp (hsupp q hq)).resolve_left hqp
      · have hsum_y : ∑ q ∈ ps.toFinset, y q = ∑ q ∈ ps.toFinset, x q := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hqp : q ≠ p := fun heq ↦ hp_not (heq ▸ List.mem_toFinset.mp hq)
          simp [y, Finsupp.coe_update, Function.update_of_ne hqp]
        rw [hsum_y]; omega
      · ext q
        by_cases hqp : q = p
        · subst hqp; simp [y]
        · simp [y, hqp]

/-- Finite set of all integer allocations `x : ℕ →₀ ℕ` supported on `primesLt t` with total mass
`∑ q ∈ primesLt t, x q = m`. -/
public noncomputable def leftPackingAllocs (t m : ℕ) : Finset (ℕ →₀ ℕ) :=
  finsuppAllocsAux (primesLt t).toList m

/-- Membership characterization for `leftPackingAllocs t m`. -/
@[simp, grind =] public theorem mem_leftPackingAllocs_iff {t m : ℕ} {x : ℕ →₀ ℕ} :
    x ∈ leftPackingAllocs t m ↔
      (∀ q : ℕ, x q ≠ 0 → q ∈ primesLt t) ∧ ∑ q ∈ primesLt t, x q = m := by
  change x ∈ finsuppAllocsAux (primesLt t).toList m ↔ _
  rw [mem_finsuppAllocsAux (Finset.nodup_toList _)]
  simp [Finset.mem_toList]

end Papers.arxiv_2608_17045

@[expose] public section

namespace Papers.arxiv_2608_17045

/-- Support containment for `x ∈ leftPackingAllocs t m`. -/
theorem support_subset_primesLt_of_mem_leftPackingAllocs {t m : ℕ} {x : ℕ →₀ ℕ}
    (hx : x ∈ leftPackingAllocs t m) : x.support ⊆ primesLt t := fun q hq ↦
  (mem_leftPackingAllocs_iff.mp hx).1 q (Finsupp.mem_support_iff.mp hq)

/-- Nonemptiness of `leftPackingAllocs t m`: feasible if and only if `2 < t ∨ m = 0`. -/
theorem leftPackingAllocs_nonempty_iff {t m : ℕ} :
    (leftPackingAllocs t m).Nonempty ↔ 2 < t ∨ m = 0 := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun htm ↦ ?_⟩
  · rw [mem_leftPackingAllocs_iff] at hx
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact Or.inr rfl
    · left
      by_contra ht
      have hempty : primesLt t = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ ht (primesLt_nonempty_iff.mp ⟨q, hq⟩)
      rw [hempty, Finset.sum_empty] at hx
      omega
  · rcases htm with ht | rfl
    · refine ⟨Finsupp.single 2 m, mem_leftPackingAllocs_iff.mpr ⟨?_, ?_⟩⟩
      · intro q hq
        by_cases hq2 : q = 2
        · subst hq2; exact two_mem_primesLt_iff.mpr ht
        · simp [Finsupp.single_eq_of_ne hq2] at hq
      · rw [Finset.sum_eq_single 2 (fun q _ hq2 ↦ Finsupp.single_eq_of_ne hq2)
          (fun h2 ↦ absurd (two_mem_primesLt_iff.mpr ht) h2), Finsupp.single_eq_same]
    · exact ⟨0, mem_leftPackingAllocs_iff.mpr ⟨fun _ hq ↦ absurd rfl hq, by simp⟩⟩

/-- Divisor gain $\prod_{q < t} \frac{a_q + x_q + 1}{a_q + 1}$ of an allocation `x` relative to
the source profile `H`. -/
def leftPackingGain (H t : ℕ) (x : ℕ →₀ ℕ) : ℚ :=
  ∏ q ∈ primesLt t, ((H.factorization q + x q + 1 : ℚ) / (H.factorization q + 1 : ℚ))

/-- Definitional unfolding of `leftPackingGain`. -/
theorem leftPackingGain_def (H t : ℕ) (x : ℕ →₀ ℕ) :
    leftPackingGain H t x =
      ∏ q ∈ primesLt t, ((H.factorization q + x q + 1 : ℚ) / (H.factorization q + 1 : ℚ)) := rfl

/-- At `x = 0`, `leftPackingGain H t 0 = 1`. -/
@[simp, grind =] theorem leftPackingGain_zero (H t : ℕ) : leftPackingGain H t 0 = 1 := by
  rw [leftPackingGain_def]
  exact Finset.prod_eq_one fun q _ ↦ by
    simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, add_zero]
    exact div_self (by positivity)

/-- Positivity of `leftPackingGain H t x`. -/
theorem leftPackingGain_pos (H t : ℕ) (x : ℕ →₀ ℕ) : 0 < leftPackingGain H t x := by
  rw [leftPackingGain_def]
  exact Finset.prod_pos fun _ _ ↦ by positivity

/-- Left-packing functional $G_H(t, m) = \max_{x \in \mathrm{leftPackingAllocs}\, t\, m}
\mathrm{leftPackingGain}\, H\, t\, x$, taking value `0` when `t ≤ 2` and `0 < m`. -/
noncomputable def leftPacking (H t m : ℕ) : ℚ :=
  if h : (leftPackingAllocs t m).Nonempty then
    (leftPackingAllocs t m).sup' h (leftPackingGain H t)
  else 0

/-- Definitional unfolding of `leftPacking`. -/
theorem leftPacking_def (H t m : ℕ) :
    leftPacking H t m =
      if h : (leftPackingAllocs t m).Nonempty then
        (leftPackingAllocs t m).sup' h (leftPackingGain H t)
      else 0 := rfl

/-- Expression of `leftPacking H t m` as `Finset.sup'` when `2 < t ∨ m = 0`. -/
theorem leftPacking_eq_sup' {H t m : ℕ} (hne : (leftPackingAllocs t m).Nonempty) :
    leftPacking H t m = (leftPackingAllocs t m).sup' hne (leftPackingGain H t) := by
  rw [leftPacking_def]; split_ifs; rfl

/-- Any feasible allocation `x ∈ leftPackingAllocs t m` gives `leftPackingGain H t x ≤
leftPacking H t m`. -/
theorem le_leftPacking_of_mem {H t m : ℕ} {x : ℕ →₀ ℕ} (hx : x ∈ leftPackingAllocs t m) :
    leftPackingGain H t x ≤ leftPacking H t m := by
  have hne : (leftPackingAllocs t m).Nonempty := ⟨x, hx⟩
  rw [leftPacking_eq_sup' hne]
  exact Finset.le_sup' (leftPackingGain H t) hx

/-- At `m = 0`, `leftPacking H t 0 = 1`. -/
@[simp, grind =] theorem leftPacking_zero (H t : ℕ) : leftPacking H t 0 = 1 := by
  have hne : (leftPackingAllocs t 0).Nonempty := leftPackingAllocs_nonempty_iff.mpr (Or.inr rfl)
  rw [leftPacking_eq_sup' hne]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro x hx
    rw [mem_leftPackingAllocs_iff] at hx
    have hx0 : x = 0 := Finsupp.ext fun q ↦ by
      by_cases hq : q ∈ primesLt t
      · exact Finset.sum_eq_zero_iff.mp hx.2 q hq
      · by_contra hne0; exact hq (hx.1 q hne0)
    rw [hx0, leftPackingGain_zero]
  · rw [← leftPackingGain_zero H t]
    exact Finset.le_sup' (leftPackingGain H t)
      (mem_leftPackingAllocs_iff.mpr ⟨fun _ hq ↦ absurd rfl hq, by simp⟩)

/-- For `t ≤ 2` and `0 < m`, the feasible allocation set is empty and `leftPacking H t m = 0`. -/
theorem leftPacking_of_le_two_of_pos {H t m : ℕ} (ht : t ≤ 2) (hm : 0 < m) :
    leftPacking H t m = 0 := by
  have hnot : ¬ (leftPackingAllocs t m).Nonempty := by
    rw [leftPackingAllocs_nonempty_iff]; omega
  rw [leftPacking_def]; split_ifs; rfl

/-- At `t = 2` and `0 < m`, `leftPacking H 2 m = 0`. -/
theorem leftPacking_two_of_pos {H m : ℕ} (hm : 0 < m) : leftPacking H 2 m = 0 :=
  leftPacking_of_le_two_of_pos le_rfl hm

/-! ### Discrete Water Filling -/

lemma waterFilling_choose_spec {H t : ℕ} (ht : 2 < t) (x : ℕ →₀ ℕ) :
    ∃ q₀ ∈ primesLt t, ∀ r ∈ primesLt t,
      H.factorization q₀ + x q₀ + 1 ≤ H.factorization r + x r + 1 :=
  Finset.exists_min_image (primesLt t) (fun q ↦ H.factorization q + x q + 1)
    (primesLt_nonempty_iff.mpr ht)

/-- Single greedy water-filling step: increments by `1` a prime coordinate `q ∈ primesLt t`
minimizing the current load `H.factorization q + x q + 1` (or returns `0` when `t ≤ 2`). -/
noncomputable def waterFillingStep (H t : ℕ) (x : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  if ht : 2 < t then
    x + Finsupp.single (Classical.choose (waterFilling_choose_spec (H := H) ht x)) 1
  else 0

/-- Definitional unfolding of `waterFillingStep`. -/
theorem waterFillingStep_def (H t : ℕ) (x : ℕ →₀ ℕ) :
    waterFillingStep H t x =
      if ht : 2 < t then
        x + Finsupp.single (Classical.choose (waterFilling_choose_spec (H := H) ht x)) 1
      else 0 := rfl

/-- Greedy discrete water-filling allocation `waterFillingAlloc H t m`: starting from `0`, repeat
`m` times incrementing a coordinate `q ∈ primesLt t` minimizing current load
`H.factorization q + x q + 1`. -/
noncomputable def waterFillingAlloc (H t : ℕ) : ℕ → (ℕ →₀ ℕ)
  | 0 => 0
  | m + 1 => waterFillingStep H t (waterFillingAlloc H t m)

/-- Definitional unfolding of `waterFillingAlloc` at `0`. -/
@[simp, grind =] theorem waterFillingAlloc_zero (H t : ℕ) : waterFillingAlloc H t 0 = 0 := rfl

/-- Definitional unfolding of `waterFillingAlloc` at `m + 1`. -/
theorem waterFillingAlloc_succ (H t m : ℕ) :
    waterFillingAlloc H t (m + 1) = waterFillingStep H t (waterFillingAlloc H t m) := rfl

private lemma leftPackingGain_eq_prod_div_den (H t : ℕ) (x : ℕ →₀ ℕ) :
    leftPackingGain H t x =
      (∏ q ∈ primesLt t, ((H.factorization q + x q + 1 : ℕ) : ℚ)) /
        (∏ q ∈ primesLt t, ((H.factorization q + 1 : ℕ) : ℚ)) := by
  rw [leftPackingGain_def, Finset.prod_div_distrib]
  congr 1 <;> refine Finset.prod_congr rfl fun q _ ↦ by push_cast; rfl

private lemma prod_update_swap_gt {S : Finset ℕ} {q r : ℕ} (hq : q ∈ S) (hr : r ∈ S)
    (hqr : q ≠ r) (H : ℕ) (x x' : ℕ →₀ ℕ) (hxq : 0 < x q)
    (hx'_q : x' q = x q - 1) (hx'_r : x' r = x r + 1)
    (hx'_other : ∀ p, p ≠ q → p ≠ r → x' p = x p)
    (hgap : H.factorization r + x r + 2 ≤ H.factorization q + x q) :
    (∏ p ∈ S, ((H.factorization p + x p + 1 : ℕ) : ℚ)) <
      ∏ p ∈ S, ((H.factorization p + x' p + 1 : ℕ) : ℚ) := by
  have h_out : ∀ p ∈ (S.erase q).erase r,
      ((H.factorization p + x' p + 1 : ℕ) : ℚ) = ((H.factorization p + x p + 1 : ℕ) : ℚ) :=
    fun p hp ↦ by
      have hpr : p ≠ r := (Finset.mem_erase.mp hp).1
      have hpq : p ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      rw [hx'_other p hpq hpr]
  have hr_mem_erase : r ∈ S.erase q := Finset.mem_erase.mpr ⟨hqr.symm, hr⟩
  rw [← Finset.mul_prod_erase S _ hq, ← Finset.mul_prod_erase (S.erase q) _ hr_mem_erase,
    ← Finset.mul_prod_erase S _ hq, ← Finset.mul_prod_erase (S.erase q) _ hr_mem_erase,
    Finset.prod_congr rfl h_out]
  have hP_pos : 0 < ∏ p ∈ (S.erase q).erase r, ((H.factorization p + x p + 1 : ℕ) : ℚ) :=
    Finset.prod_pos fun _ _ ↦ by positivity
  have hmul_lt : ((H.factorization q + x q + 1 : ℕ) : ℚ) *
      ((H.factorization r + x r + 1 : ℕ) : ℚ) <
      ((H.factorization q + x' q + 1 : ℕ) : ℚ) *
      ((H.factorization r + x' r + 1 : ℕ) : ℚ) := by
    rw [hx'_q, hx'_r]
    have hq_nat : H.factorization q + (x q - 1) + 1 = H.factorization q + x q := by omega
    have hr_nat : H.factorization r + (x r + 1) + 1 = H.factorization r + x r + 2 := by omega
    rw [hq_nat, hr_nat]
    push_cast
    have hgap_q : (H.factorization r + x r + 1 : ℚ) + 2 ≤ (H.factorization q + x q + 1 : ℚ) := by
      exact_mod_cast (by omega : H.factorization r + x r + 1 + 2 ≤ H.factorization q + x q + 1)
    have hr_pos : (0 : ℚ) < (H.factorization r + x r + 1 : ℚ) := by positivity
    nlinarith
  nlinarith

private def IsLevelled (H t : ℕ) (x : ℕ →₀ ℕ) : Prop :=
  ∀ q ∈ primesLt t, ∀ r ∈ primesLt t,
    0 < x q → H.factorization q + x q ≤ H.factorization r + x r + 1

private lemma waterFillingAlloc_mem_and_levelled {H t m : ℕ} (ht : 2 < t) :
    waterFillingAlloc H t m ∈ leftPackingAllocs t m ∧ IsLevelled H t (waterFillingAlloc H t m) := by
  induction m with
  | zero =>
    refine ⟨mem_leftPackingAllocs_iff.mpr ⟨fun _ hq ↦ absurd rfl hq, by simp⟩,
      fun q _ _ _ hq0 ↦ ?_⟩
    simp at hq0
  | succ m ih =>
    obtain ⟨hx_mem, hx_lev⟩ := ih
    rw [mem_leftPackingAllocs_iff] at hx_mem
    let x := waterFillingAlloc H t m
    let hspec := waterFilling_choose_spec (H := H) ht x
    let q₀ := Classical.choose hspec
    have hq₀_mem : q₀ ∈ primesLt t := (Classical.choose_spec hspec).1
    have hq₀_min : ∀ r ∈ primesLt t,
        H.factorization q₀ + x q₀ + 1 ≤ H.factorization r + x r + 1 :=
      (Classical.choose_spec hspec).2
    have hstep : waterFillingAlloc H t (m + 1) = x + Finsupp.single q₀ 1 := by
      change waterFillingStep H t x = x + Finsupp.single q₀ 1
      dsimp only [waterFillingStep]
      split_ifs; rfl
    rw [hstep]
    refine ⟨mem_leftPackingAllocs_iff.mpr ⟨fun q hq ↦ ?_, ?_⟩, fun q hq r hr hq_pos ↦ ?_⟩
    · by_cases hqq₀ : q = q₀
      · exact hqq₀ ▸ hq₀_mem
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hqq₀, add_zero] at hq
        exact hx_mem.1 q hq
    · rw [Finset.sum_congr rfl (fun q _ ↦ Finsupp.add_apply x (Finsupp.single q₀ 1) q),
        Finset.sum_add_distrib, hx_mem.2, Finset.sum_eq_single q₀
          (fun q _ hqq₀ ↦ Finsupp.single_eq_of_ne hqq₀) (fun hq₀_not ↦ absurd hq₀_mem hq₀_not),
        Finsupp.single_eq_same]
    · by_cases hqq₀ : q = q₀
      · subst hqq₀
        have hmin_r := hq₀_min r hr
        by_cases hrq₀ : r = q₀
        · subst hrq₀; omega
        · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hrq₀, add_zero]
          omega
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hqq₀,
          add_zero] at hq_pos ⊢
        have hlev := hx_lev q hq r hr hq_pos
        by_cases hrq₀ : r = q₀
        · subst hrq₀
          simp only [Finsupp.single_eq_same]
          change H.factorization q + x q ≤ H.factorization q₀ + (x q₀ + 1) + 1
          change H.factorization q + x q ≤ H.factorization q₀ + x q₀ + 1 at hlev
          omega
        · simp only [Finsupp.single_eq_of_ne hrq₀, add_zero]
          exact hlev

private lemma isLevelled_of_maximizer {H t m : ℕ} {x : ℕ →₀ ℕ}
    (hx_mem : x ∈ leftPackingAllocs t m)
    (hx_max : leftPackingGain H t x = leftPacking H t m) :
    IsLevelled H t x := by
  intro q hq r hr hxq_pos
  by_contra! hgap
  have hqr : q ≠ r := by
    rintro rfl; omega
  let x' : ℕ →₀ ℕ := (x + Finsupp.single r 1 : ℕ →₀ ℕ) - Finsupp.single q 1
  have hx'_q : x' q = x q - 1 := by
    dsimp only [x']
    rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hqr,
      Finsupp.single_eq_same, add_zero]
  have hx'_r : x' r = x r + 1 := by
    dsimp only [x']
    rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hqr.symm, tsub_zero]
  have hx'_other : ∀ p, p ≠ q → p ≠ r → x' p = x p := fun p hpq hpr ↦ by
    dsimp only [x']
    rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hpq,
      Finsupp.single_eq_of_ne hpr, add_zero, tsub_zero]
  have hx'_mem : x' ∈ leftPackingAllocs t m := by
    rw [mem_leftPackingAllocs_iff] at hx_mem ⊢
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · by_cases hpq : p = q
      · exact hpq ▸ hq
      · by_cases hpr : p = r
        · exact hpr ▸ hr
        · rw [hx'_other p hpq hpr] at hp; exact hx_mem.1 p hp
    · have hsub_q : ∑ p ∈ primesLt t, x' p + 1 = (∑ p ∈ primesLt t, x p) + 1 := by
        have herase : ∀ f : ℕ → ℕ, ∑ p ∈ primesLt t, f p =
            f q + f r + ∑ p ∈ ((primesLt t).erase q).erase r, f p := fun f ↦ by
          have hr_er : r ∈ (primesLt t).erase q := Finset.mem_erase.mpr ⟨hqr.symm, hr⟩
          rw [← Finset.add_sum_erase (primesLt t) f hq,
            ← Finset.add_sum_erase ((primesLt t).erase q) f hr_er]
          ring
        rw [herase x', herase x, hx'_q, hx'_r]
        have hrest : ∑ p ∈ ((primesLt t).erase q).erase r, x' p =
            ∑ p ∈ ((primesLt t).erase q).erase r, x p :=
          Finset.sum_congr rfl fun p hp ↦
            hx'_other p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
              (Finset.mem_erase.mp hp).1
        rw [hrest]; omega
      omega
  have hprod_lt := prod_update_swap_gt hq hr hqr H x x' hxq_pos hx'_q hx'_r hx'_other (by omega)
  have hden_pos : 0 < ∏ p ∈ primesLt t, ((H.factorization p + 1 : ℕ) : ℚ) :=
    Finset.prod_pos fun _ _ ↦ by positivity
  have hgain_lt : leftPackingGain H t x < leftPackingGain H t x' := by
    rw [leftPackingGain_eq_prod_div_den, leftPackingGain_eq_prod_div_den]
    exact div_lt_div_of_pos_right hprod_lt hden_pos
  have hle_max : leftPackingGain H t x' ≤ leftPacking H t m := le_leftPacking_of_mem hx'_mem
  linarith

private lemma leftPackingGain_eq_of_isLevelled {H t m : ℕ} :
    ∀ D : ℕ, ∀ x y : ℕ →₀ ℕ,
      x ∈ leftPackingAllocs t m → y ∈ leftPackingAllocs t m →
      IsLevelled H t x → IsLevelled H t y →
      (∑ p ∈ primesLt t, Nat.dist (x p) (y p)) = D →
      leftPackingGain H t x = leftPackingGain H t y := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro x y hx_mem hy_mem hx_lev hy_lev hD
    by_cases hD0 : D = 0
    · subst hD0
      have hdist0 := Finset.sum_eq_zero_iff.mp hD
      have hxy : x = y := Finsupp.ext fun p ↦ by
        by_cases hp : p ∈ primesLt t
        · have hd0 : Nat.dist (x p) (y p) = 0 := hdist0 p hp
          unfold Nat.dist at hd0; omega
        · have hx0 : x p = 0 := by
            by_contra hne0
            exact hp ((mem_leftPackingAllocs_iff.mp hx_mem).1 p hne0)
          have hy0 : y p = 0 := by
            by_contra hne0
            exact hp ((mem_leftPackingAllocs_iff.mp hy_mem).1 p hne0)
          rw [hx0, hy0]
      rw [hxy]
    · have hsum_x : ∑ p ∈ primesLt t, x p = m := (mem_leftPackingAllocs_iff.mp hx_mem).2
      have hsum_y : ∑ p ∈ primesLt t, y p = m := (mem_leftPackingAllocs_iff.mp hy_mem).2
      let Spos := (primesLt t).filter fun p ↦ y p < x p
      let Sneg := (primesLt t).filter fun p ↦ x p < y p
      have hSpos_ne : Spos.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hle_all : ∀ p ∈ primesLt t, x p ≤ y p := fun p hp ↦ by
          by_contra! hlt
          have hmem : p ∈ Spos := Finset.mem_filter.mpr ⟨hp, hlt⟩
          rw [hempty] at hmem; simp at hmem
        have hdiff0 : ∑ p ∈ primesLt t, (y p - x p) = 0 := by
          have hadd : ∑ p ∈ primesLt t, (x p + (y p - x p)) = ∑ p ∈ primesLt t, y p :=
            Finset.sum_congr rfl fun p hp ↦ Nat.add_sub_of_le (hle_all p hp)
          rw [Finset.sum_add_distrib, hsum_x, hsum_y] at hadd; omega
        have heq_all : ∀ p ∈ primesLt t, x p = y p := fun p hp ↦ by
          have := Finset.sum_eq_zero_iff.mp hdiff0 p hp
          have := hle_all p hp
          omega
        have hD_zero : D = 0 := by
          rw [← hD]
          exact Finset.sum_eq_zero fun p hp ↦ by simp [Nat.dist, heq_all p hp]
        exact hD0 hD_zero
      have hSneg_ne : Sneg.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hle_all : ∀ p ∈ primesLt t, y p ≤ x p := fun p hp ↦ by
          by_contra! hlt
          have hmem : p ∈ Sneg := Finset.mem_filter.mpr ⟨hp, hlt⟩
          rw [hempty] at hmem; simp at hmem
        have hdiff0 : ∑ p ∈ primesLt t, (x p - y p) = 0 := by
          have hadd : ∑ p ∈ primesLt t, (y p + (x p - y p)) = ∑ p ∈ primesLt t, x p :=
            Finset.sum_congr rfl fun p hp ↦ Nat.add_sub_of_le (hle_all p hp)
          rw [Finset.sum_add_distrib, hsum_x, hsum_y] at hadd; omega
        have heq_all : ∀ p ∈ primesLt t, x p = y p := fun p hp ↦ by
          have := Finset.sum_eq_zero_iff.mp hdiff0 p hp
          have := hle_all p hp
          omega
        have hD_zero : D = 0 := by
          rw [← hD]
          exact Finset.sum_eq_zero fun p hp ↦ by simp [Nat.dist, heq_all p hp]
        exact hD0 hD_zero
      obtain ⟨q, hq_mem, hq_max⟩ :=
        Finset.exists_max_image Spos (fun p ↦ H.factorization p + x p) hSpos_ne
      obtain ⟨r, hr_mem, hr_min⟩ :=
        Finset.exists_min_image Sneg (fun p ↦ H.factorization p + x p) hSneg_ne
      have hq_pt : q ∈ primesLt t := (Finset.mem_filter.mp hq_mem).1
      have hq_gt : y q < x q := (Finset.mem_filter.mp hq_mem).2
      have hr_pt : r ∈ primesLt t := (Finset.mem_filter.mp hr_mem).1
      have hr_lt : x r < y r := (Finset.mem_filter.mp hr_mem).2
      have hqr : q ≠ r := by
        rintro rfl; omega
      have hlev_x : H.factorization q + x q ≤ H.factorization r + x r + 1 :=
        hx_lev q hq_pt r hr_pt (by omega)
      have hlev_y : H.factorization r + y r ≤ H.factorization q + y q + 1 :=
        hy_lev r hr_pt q hq_pt (by omega)
      have hload_eq : H.factorization q + x q = H.factorization r + x r + 1 := by omega
      let x' : ℕ →₀ ℕ := (x + Finsupp.single r 1 : ℕ →₀ ℕ) - Finsupp.single q 1
      have hx'_q : x' q = x q - 1 := by
        dsimp only [x']
        rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hqr,
          Finsupp.single_eq_same, add_zero]
      have hx'_r : x' r = x r + 1 := by
        dsimp only [x']
        rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hqr.symm, tsub_zero]
      have hx'_other : ∀ p, p ≠ q → p ≠ r → x' p = x p := fun p hpq hpr ↦ by
        dsimp only [x']
        rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hpq,
          Finsupp.single_eq_of_ne hpr, add_zero, tsub_zero]
      have hx'_mem : x' ∈ leftPackingAllocs t m := by
        rw [mem_leftPackingAllocs_iff]
        refine ⟨fun p hp ↦ ?_, ?_⟩
        · by_cases hpq : p = q
          · exact hpq ▸ hq_pt
          · by_cases hpr : p = r
            · exact hpr ▸ hr_pt
            · rw [hx'_other p hpq hpr] at hp
              exact (mem_leftPackingAllocs_iff.mp hx_mem).1 p hp
        · have hsub_q : ∑ p ∈ primesLt t, x' p + 1 = (∑ p ∈ primesLt t, x p) + 1 := by
            have herase : ∀ f : ℕ → ℕ, ∑ p ∈ primesLt t, f p =
                f q + f r + ∑ p ∈ ((primesLt t).erase q).erase r, f p := fun f ↦ by
              have hr_er : r ∈ (primesLt t).erase q := Finset.mem_erase.mpr ⟨hqr.symm, hr_pt⟩
              rw [← Finset.add_sum_erase (primesLt t) f hq_pt,
                ← Finset.add_sum_erase ((primesLt t).erase q) f hr_er]
              ring
            rw [herase x', herase x, hx'_q, hx'_r]
            have hrest : ∑ p ∈ ((primesLt t).erase q).erase r, x' p =
                ∑ p ∈ ((primesLt t).erase q).erase r, x p :=
              Finset.sum_congr rfl fun p hp ↦
                hx'_other p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
                  (Finset.mem_erase.mp hp).1
            rw [hrest]
            omega
          omega
      have hx'_lev : IsLevelled H t x' := by
        intro a ha b hb ha_pos
        by_cases haq : a = q
        · rw [haq, hx'_q]
          by_cases hbr : b = r
          · rw [hbr, hx'_r]; omega
          · by_cases hbq : b = q
            · rw [hbq, hx'_q]; omega
            · rw [hx'_other b hbq hbr]
              have hax := hx_lev q hq_pt b hb (by omega)
              omega
        · by_cases har : a = r
          · rw [har, hx'_r]
            by_cases hbq : b = q
            · rw [hbq, hx'_q]; omega
            · by_cases hbr : b = r
              · rw [hbr, hx'_r]; omega
              · rw [hx'_other b hbq hbr]
                by_cases hb_lt : x b < y b
                · have hbm := hr_min b (Finset.mem_filter.mpr ⟨hb, hb_lt⟩)
                  omega
                · have hb_le : y b ≤ x b := Nat.le_of_not_lt hb_lt
                  have hy_r_pos : 0 < y r := by omega
                  have hy_rb := hy_lev r hr_pt b hb hy_r_pos
                  omega
          · rw [hx'_other a haq har] at ha_pos ⊢
            by_cases hbq : b = q
            · rw [hbq, hx'_q]
              by_cases ha_gt : y a < x a
              · have ham := hq_max a (Finset.mem_filter.mpr ⟨ha, ha_gt⟩)
                omega
              · have ha_le : x a ≤ y a := Nat.le_of_not_lt ha_gt
                have hy_a_pos : 0 < y a := by omega
                have hy_aq := hy_lev a ha q hq_pt hy_a_pos
                omega
            · by_cases hbr : b = r
              · rw [hbr, hx'_r]
                have hax := hx_lev a ha r hr_pt ha_pos
                omega
              · rw [hx'_other b hbq hbr]
                exact hx_lev a ha b hb ha_pos
      have hgain_eq : leftPackingGain H t x = leftPackingGain H t x' := by
        rw [leftPackingGain_eq_prod_div_den, leftPackingGain_eq_prod_div_den]
        congr 1
        have hr_er : r ∈ (primesLt t).erase q := Finset.mem_erase.mpr ⟨hqr.symm, hr_pt⟩
        rw [← Finset.mul_prod_erase (primesLt t) _ hq_pt,
          ← Finset.mul_prod_erase ((primesLt t).erase q) _ hr_er,
          ← Finset.mul_prod_erase (primesLt t) _ hq_pt,
          ← Finset.mul_prod_erase ((primesLt t).erase q) _ hr_er]
        have hrest :
            ∏ p ∈ ((primesLt t).erase q).erase r, ((H.factorization p + x p + 1 : ℕ) : ℚ) =
              ∏ p ∈ ((primesLt t).erase q).erase r, ((H.factorization p + x' p + 1 : ℕ) : ℚ) :=
          Finset.prod_congr rfl fun p hp ↦ by
            rw [hx'_other p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
              (Finset.mem_erase.mp hp).1]
        rw [hrest, hx'_q, hx'_r]
        have hq_nat : H.factorization q + (x q - 1) + 1 = H.factorization r + x r + 1 := by omega
        have hr_nat : H.factorization r + (x r + 1) + 1 = H.factorization q + x q + 1 := by omega
        rw [hq_nat, hr_nat]
        ring
      have hD_lt : (∑ p ∈ primesLt t, Nat.dist (x' p) (y p)) + 2 = D := by
        rw [← hD]
        have hr_er : r ∈ (primesLt t).erase q := Finset.mem_erase.mpr ⟨hqr.symm, hr_pt⟩
        have hsplit : ∀ f : ℕ → ℕ, ∑ p ∈ primesLt t, f p =
            f q + f r + ∑ p ∈ ((primesLt t).erase q).erase r, f p := fun f ↦ by
          rw [← Finset.add_sum_erase (primesLt t) f hq_pt,
            ← Finset.add_sum_erase ((primesLt t).erase q) f hr_er]
          ring
        rw [hsplit (fun p ↦ Nat.dist (x' p) (y p)), hsplit (fun p ↦ Nat.dist (x p) (y p))]
        have hrest : ∑ p ∈ ((primesLt t).erase q).erase r, Nat.dist (x' p) (y p) =
            ∑ p ∈ ((primesLt t).erase q).erase r, Nat.dist (x p) (y p) :=
          Finset.sum_congr rfl fun p hp ↦ by
            rw [hx'_other p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
              (Finset.mem_erase.mp hp).1]
        rw [hrest, hx'_q, hx'_r]
        unfold Nat.dist
        omega
      rw [hgain_eq]
      exact ih (∑ p ∈ primesLt t, Nat.dist (x' p) (y p)) (by omega) x' y hx'_mem hy_mem
        hx'_lev hy_lev rfl

/-- Discrete water-filling optimality: when `2 < t ∨ m = 0`, the
greedy minimal-load allocation `waterFillingAlloc H t m` is feasible in `leftPackingAllocs t m`
and attains `leftPacking H t m`. -/
theorem water_filling_maximizer {H t m : ℕ} (htm : 2 < t ∨ m = 0) :
    waterFillingAlloc H t m ∈ leftPackingAllocs t m ∧
      leftPackingGain H t (waterFillingAlloc H t m) = leftPacking H t m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨mem_leftPackingAllocs_iff.mpr ⟨fun _ hq ↦ absurd rfl hq, by simp⟩,
      by rw [waterFillingAlloc_zero, leftPackingGain_zero, leftPacking_zero]⟩
  · have ht : 2 < t := htm.resolve_right hm_pos.ne'
    obtain ⟨hw_mem, hw_lev⟩ := waterFillingAlloc_mem_and_levelled (H := H) (m := m) ht
    have hne : (leftPackingAllocs t m).Nonempty := ⟨waterFillingAlloc H t m, hw_mem⟩
    obtain ⟨x_max, hx_mem, hx_eq⟩ := Finset.exists_mem_eq_sup' hne (leftPackingGain H t)
    have hx_max_eq : leftPackingGain H t x_max = leftPacking H t m := by
      rw [leftPacking_eq_sup' hne, hx_eq]
    have hx_lev := isLevelled_of_maximizer hx_mem hx_max_eq
    have hgain_eq := leftPackingGain_eq_of_isLevelled (H := H) (t := t) (m := m)
      (∑ p ∈ primesLt t, Nat.dist (waterFillingAlloc H t m p) (x_max p))
      (waterFillingAlloc H t m) x_max hw_mem hx_mem hw_lev hx_lev rfl
    exact ⟨hw_mem, hgain_eq.trans hx_max_eq⟩

/-- Exact levelled characterization of left-packing maximizers: for
every feasible allocation `x ∈ leftPackingAllocs t m`, `leftPackingGain H t x = leftPacking H t m`
if and only if `x` is levelled (`0 < x q → H.factorization q + x q ≤ H.factorization r + x r + 1`
for all primes `q, r < t`). -/
theorem leftPackingGain_eq_leftPacking_iff {H t m : ℕ} {x : ℕ →₀ ℕ}
    (hx : x ∈ leftPackingAllocs t m) :
    leftPackingGain H t x = leftPacking H t m ↔
      ∀ q ∈ primesLt t, ∀ r ∈ primesLt t,
        0 < x q → H.factorization q + x q ≤ H.factorization r + x r + 1 := by
  refine ⟨fun hmax ↦ isLevelled_of_maximizer hx hmax, fun hlev ↦ ?_⟩
  have htm : 2 < t ∨ m = 0 := leftPackingAllocs_nonempty_iff.mp ⟨x, hx⟩
  obtain ⟨hw_mem, hw_max⟩ := water_filling_maximizer (H := H) htm
  exact (leftPackingGain_eq_of_isLevelled (H := H) (t := t) (m := m)
    (∑ p ∈ primesLt t, Nat.dist (x p) (waterFillingAlloc H t m p))
    x (waterFillingAlloc H t m) hx hw_mem hlev
    (by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · intro q _ _ _ hq0; simp at hq0
      · exact (waterFillingAlloc_mem_and_levelled (H := H) (m := m)
          (htm.resolve_right hm_pos.ne')).2)
    rfl).trans hw_max

/-! ### Source-Profile Packing and Coarse Entropy-Budget Certificates -/

private lemma card_divisors_div_gcd_eq_prod_insertion {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (n.divisors.card : ℚ) / (m.divisors.card : ℚ) =
      (((Nat.gcd m n).divisors.card : ℚ) / (m.divisors.card : ℚ)) *
        ∏ p ∈ n.primeFactors.filter (fun p ↦ m.factorization p < n.factorization p),
          ((n.factorization p + 1 : ℚ) / (m.factorization p + 1 : ℚ)) := by
  have hg_pos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  have hg_ne : Nat.gcd m n ≠ 0 := hg_pos.ne'
  have hdg_ne : ((Nat.gcd m n).divisors.card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hg_ne⟩).ne'
  have hg_sub : (Nat.gcd m n).primeFactors ⊆ n.primeFactors := fun p hp ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right m n), hn.ne'⟩
  have hdn_div_g : (n.divisors.card : ℚ) / ((Nat.gcd m n).divisors.card : ℚ) =
      ∏ p ∈ n.primeFactors.filter (fun p ↦ m.factorization p < n.factorization p),
        ((n.factorization p + 1 : ℚ) / (m.factorization p + 1 : ℚ)) := by
    have hcard_n : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
      have hsub : n.primeFactors ⊆ n.primeFactors := Finset.Subset.rfl
      simpa using card_divisors_eq_prod_of_subset hn.ne' hsub
    rw [card_divisors_eq_prod_of_subset hg_ne hg_sub, hcard_n,
      Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib,
      ← Finset.prod_filter_mul_prod_filter_not n.primeFactors
        (fun p ↦ m.factorization p < n.factorization p)]
    have h1 : (∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ (m.factorization p < n.factorization p)),
        ((n.factorization p + 1 : ℕ) : ℚ) / (((Nat.gcd m n).factorization p + 1 : ℕ) : ℚ)) = 1 :=
      Finset.prod_eq_one fun p hp ↦ by
        rw [Nat.factorization_gcd hm.ne' hn.ne', Finsupp.inf_apply,
          min_eq_right (Nat.le_of_not_lt (Finset.mem_filter.mp hp).2), div_self (by positivity)]
    rw [h1, mul_one]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.factorization_gcd hm.ne' hn.ne', Finsupp.inf_apply,
      min_eq_left (Finset.mem_filter.mp hp).2.le]
    push_cast; rfl
  rw [← hdn_div_g]
  field_simp

/-- Source-profile packing certificate: for consecutive highly
composite numbers `H < H'` with `H = Nat.gcd H H' * r * s` (`r, s` prime, `g = Nat.gcd H H'`,
`δ = d(g) / d(H)`, `m = insertionDist H H'`, and `t = min r s`), if `δ * leftPacking H t m ≤ 1`,
then a crossing insertion prime `q ≥ t` (`H.factorization q < H'.factorization q`) exists and
`1 / 2 ≤ betaGeo H H'`. -/
theorem source_profile_packing_certificate {H H' r s : ℕ}
    (h : IsConsecutiveHCN H H') (hr : r.Prime) (hs : s.Prime)
    (hH : H = Nat.gcd H H' * r * s)
    (hpack : (((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ)) *
        leftPacking H (min r s) (insertionDist H H') ≤ 1) :
    (∃ q : ℕ, q.Prime ∧ min r s ≤ q ∧ H.factorization q < H'.factorization q) ∧
      (1 / 2 : ℚ) ≤ betaGeo H H' := by
  let t := min r s
  have hcross : ∃ q : ℕ, q.Prime ∧ t ≤ q ∧ H.factorization q < H'.factorization q := by
    by_contra! hno
    let S := H'.primeFactors.filter fun p ↦ H.factorization p < H'.factorization p
    have hS_sub : S ⊆ primesLt t := fun p hp ↦ by
      rw [Finset.mem_filter] at hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp.1
      have hlt_t : p < t := by
        by_contra! hge
        exact (hno p hp_prime hge).not_gt hp.2
      exact mem_primesLt_iff.mpr ⟨hlt_t, hp_prime⟩
    let x : ℕ →₀ ℕ := H'.factorization - H.factorization
    have hx_supp : ∀ p, x p ≠ 0 → p ∈ S := fun p hp ↦ by
      have hp_lt : H.factorization p < H'.factorization p := by
        simp only [x, Finsupp.coe_tsub, Pi.sub_apply] at hp; omega
      have hp_pos : 0 < H'.factorization p := by omega
      have hp_prime : p.Prime := prime_of_factorization_lt hp_lt
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hp_prime, hp_prime.dvd_iff_one_le_factorization h.ne_zero_right |>.mpr hp_pos,
        h.ne_zero_right⟩, hp_lt⟩
    have hx_sum : ∑ p ∈ primesLt t, x p = insertionDist H H' := by
      rw [← Finset.sum_subset hS_sub (fun p _ hpS ↦ by
        by_contra hne0; exact hpS (hx_supp p hne0))]
      rw [insertionDist_eq_deletionDist_swap, deletionDist_eq_sum_filter]
      rfl
    have hx_mem : x ∈ leftPackingAllocs t (insertionDist H H') :=
      mem_leftPackingAllocs_iff.mpr ⟨fun q hq ↦ hS_sub (hx_supp q hq), hx_sum⟩
    have hprod_eq : leftPackingGain H t x =
        ∏ p ∈ S, ((H'.factorization p + 1 : ℚ) / (H.factorization p + 1 : ℚ)) := by
      rw [leftPackingGain_def, ← Finset.prod_subset hS_sub (fun p _ hpS ↦ ?_)]
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hlt := (Finset.mem_filter.mp hp).2
        have hx_val : H.factorization p + x p = H'.factorization p := by
          dsimp [x]; omega
        rw [← hx_val]; push_cast; rfl
      · have hxp0 : x p = 0 := by
          by_contra hne0; exact hpS (hx_supp p hne0)
        simp only [hxp0, Nat.cast_zero, add_zero]
        exact div_self (by positivity)
    have hjump_eq : (H'.divisors.card : ℚ) / (H.divisors.card : ℚ) =
        (((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ)) *
          leftPackingGain H t x := by
      rw [hprod_eq]
      exact card_divisors_div_gcd_eq_prod_insertion h.pos_left h.pos_right
    have hjump_gt1 : 1 < (H'.divisors.card : ℚ) / (H.divisors.card : ℚ) := by
      have h1 : (0 : ℚ) < (H.divisors.card : ℚ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩)
      rw [one_lt_div h1]
      exact_mod_cast h.card_divisors_lt
    have hδ_pos : 0 ≤ ((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ) := by
      positivity
    have hle_pack : (H'.divisors.card : ℚ) / (H.divisors.card : ℚ) ≤
        (((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ)) *
          leftPacking H t (insertionDist H H') := by
      rw [hjump_eq]
      exact mul_le_mul_of_nonneg_left (le_leftPacking_of_mem hx_mem) hδ_pos
    linarith
  refine ⟨hcross, ?_⟩
  obtain ⟨q, hq, hqt, hq_ins⟩ := hcross
  change min r s ≤ q at hqt
  rcases min_cases r s with ⟨ht_eq, _⟩ | ⟨ht_eq, _⟩
  · rw [ht_eq] at hqt
    rw [betaGeo_eq_max_betaOrder hr hs hH]
    exact (prime_crossing_half_betaOrder h hs hr (hH.trans (mul_right_comm _ r s)) hq hqt
      hq_ins).trans (le_max_right _ _)
  · rw [ht_eq] at hqt
    exact prime_crossing_half_certificate h hr hs hH hq hqt hq_ins

private lemma prod_div_le_pow_sum {S : Finset ℕ} {f : ℕ → ℚ} {c : ℚ} {x : ℕ → ℕ}
    (hf_nonneg : ∀ q ∈ S, 0 ≤ f q) (hf_le : ∀ q ∈ S, f q ≤ c) :
    ∏ q ∈ S, (f q) ^ x q ≤ c ^ (∑ q ∈ S, x q) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun q hq ↦ pow_nonneg (hf_nonneg q hq) _)
    (fun q hq ↦ pow_le_pow_left₀ (hf_nonneg q hq) (hf_le q hq) _)

private lemma leftPackingGain_le_pow_of_min_factorization {H t m A : ℕ} {x : ℕ →₀ ℕ}
    (hA : ∀ q ∈ primesLt t, A ≤ H.factorization q) (hx : x ∈ leftPackingAllocs t m) :
    leftPackingGain H t x ≤ (((A + 2 : ℚ) / (A + 1 : ℚ)) ^ m) := by
  have hgain_le_prod : leftPackingGain H t x ≤
      ∏ q ∈ primesLt t, ((H.factorization q + 2 : ℚ) / (H.factorization q + 1 : ℚ)) ^ x q := by
    rw [leftPackingGain_def]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun q _ ↦ ?_
    set a := H.factorization q
    set k := x q
    clear hA hx
    induction k with
    | zero => simp [div_self (by positivity : (a + 1 : ℚ) ≠ 0)]
    | succ k ih =>
      have hstep : ((a + (k + 1 : ℕ) + 1 : ℚ) / (a + 1 : ℚ)) =
          ((a + k + 1 : ℚ) / (a + 1 : ℚ)) * ((a + k + 2 : ℚ) / (a + k + 1 : ℚ)) := by
        push_cast; field_simp; ring
      have hmul_le : (a + k + 2 : ℚ) / (a + k + 1 : ℚ) ≤ (a + 2 : ℚ) / (a + 1 : ℚ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
        nlinarith
      rw [hstep, pow_succ]
      exact mul_le_mul ih hmul_le (by positivity) (by positivity)
  have hterm_le : ∀ q ∈ primesLt t,
      (H.factorization q + 2 : ℚ) / (H.factorization q + 1 : ℚ) ≤
        (A + 2 : ℚ) / (A + 1 : ℚ) := fun q hq ↦ by
    have hqa : (A : ℚ) ≤ (H.factorization q : ℚ) := by exact_mod_cast hA q hq
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum_m : ∑ q ∈ primesLt t, x q = m := (mem_leftPackingAllocs_iff.mp hx).2
  refine hgain_le_prod.trans ?_
  calc
    ∏ q ∈ primesLt t, ((H.factorization q + 2 : ℚ) / (H.factorization q + 1 : ℚ)) ^ x q
        ≤ ((A + 2 : ℚ) / (A + 1 : ℚ)) ^ (∑ q ∈ primesLt t, x q) :=
      prod_div_le_pow_sum (fun _ _ ↦ by positivity) hterm_le
    _ = ((A + 2 : ℚ) / (A + 1 : ℚ)) ^ m := by rw [hsum_m]

private lemma leftPacking_le_pow_of_min_factorization {H t m A : ℕ}
    (hA : ∀ q ∈ primesLt t, A ≤ H.factorization q) :
    leftPacking H t m ≤ (((A + 2 : ℚ) / (A + 1 : ℚ)) ^ m) := by
  by_cases hne : (leftPackingAllocs t m).Nonempty
  · rw [leftPacking_eq_sup' hne, Finset.sup'_le_iff]
    intro x hx
    exact leftPackingGain_le_pow_of_min_factorization hA hx
  · rw [leftPacking_def, dite_eq_right (fun h ↦ absurd h hne)]
    positivity

/-- Coarse entropy-budget test (i), support-loss case: if `H = Nat.gcd H H' * P * t` with `t ≤
P`, prime `P` disappears
from the target support (`H'.factorization P = 0`), `A = H.factorization t` when `t < P` (giving
`P^1 → P^0` and `t^A → t^{A-1}`) or `A = 2` when `t = P` (giving `P^2 → P^0`), and
`(A / (2 * (A + 1))) * ((A + 2) / (A + 1)) ^ m ≤ 1` (`m = insertionDist H H'`), then a crossing
insertion `q ≥ t` is forced and `betaGeo H H' = 1 / 2`. -/
theorem coarse_packing_support_test {H H' P t A : ℕ}
    (h : IsConsecutiveHCN H H') (hP : P.Prime) (ht : t.Prime) (htP : t ≤ P)
    (hH : H = Nat.gcd H H' * P * t) (hP_zero : H'.factorization P = 0)
    (hA : A = if t = P then 2 else H.factorization t)
    (hbudget : ((A : ℚ) / (2 * (A + 1 : ℚ))) *
        (((A + 2 : ℚ) / (A + 1 : ℚ)) ^ insertionDist H H') ≤ 1) :
    (∃ q : ℕ, q.Prime ∧ t ≤ q ∧ H.factorization q < H'.factorization q) ∧
      betaGeo H H' = 1 / 2 := by
  have hmin : min P t = t := min_eq_right htP
  have hA_min : ∀ q ∈ primesLt t, A ≤ H.factorization q := fun q hq ↦ by
    rw [mem_primesLt_iff] at hq
    have hqt_le : H.factorization t ≤ H.factorization q :=
      factorization_le_of_isHighlyComposite h.left hq.2 ht hq.1
    by_cases ht_eq : t = P
    · subst ht_eq
      simp only [ite_true] at hA
      have hP2 : 2 ≤ H.factorization t := by
        have h_same := (factorization_of_eq_gcd_mul_prime_mul_prime
          h.pos_left h.pos_right ht ht hH).2.1 rfl
        omega
      omega
    · simp only [ht_eq, ite_false] at hA; omega
  have hδ_eq : ((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ) =
      (A : ℚ) / (2 * (A + 1 : ℚ)) := by
    by_cases ht_eq : t = P
    · subst ht_eq
      simp only [ite_true] at hA
      have hsame := (hard_two_deletion_patterns_same h.pos_left h.pos_right ht hH).1
      have h2 : H.factorization t = 2 := by
        have h_same := (factorization_of_eq_gcd_mul_prime_mul_prime
          h.pos_left h.pos_right ht ht hH).2.1 rfl
        omega
      rw [hA, hsame, h2]
      norm_num
    · simp only [ht_eq, ite_false] at hA
      have hP_one : H.factorization P = 1 := by
        have h_dist := (factorization_of_eq_gcd_mul_prime_mul_prime
          h.pos_left h.pos_right hP ht hH).1 (Ne.symm ht_eq)
        omega
      have hdist := (hard_two_deletion_patterns_distinct h.pos_left hP ht
        (Ne.symm ht_eq) hH).1
      rw [hdist, hP_one, hA]
      push_cast; field_simp; ring
  have hpack_le : (((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ)) *
      leftPacking H (min P t) (insertionDist H H') ≤ 1 := by
    rw [hmin, hδ_eq]
    refine (mul_le_mul_of_nonneg_left
      (leftPacking_le_pow_of_min_factorization hA_min) (by positivity)).trans hbudget
  obtain ⟨hcross, hhalf⟩ := source_profile_packing_certificate h hP ht hH hpack_le
  rw [hmin] at hcross
  have hP_pos : 0 < H.factorization P :=
    (hP.dvd_iff_one_le_factorization h.ne_zero_left).mp
      ⟨Nat.gcd H H' * t, hH.trans (by ring)⟩
  exact ⟨hcross, le_antisymm (betaGeo_le_one_half_of_support_loss h hP_pos hP_zero) hhalf⟩

/-- Coarse entropy-budget test (ii), exceptional `(2, 2)` pattern: if `r ≠ s`, `H = Nat.gcd H H'
* r * s`,
`H.factorization r = 2`, `H.factorization s = 2`, and `(4 / 9) * (4 / 3) ^ m ≤ 1`, then a
crossing insertion `q ≥ min r s` is forced and `1 / 2 ≤ betaGeo H H'`. -/
theorem coarse_packing_two_two_test {H H' r s : ℕ}
    (h : IsConsecutiveHCN H H') (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (hH : H = Nat.gcd H H' * r * s)
    (hr2 : H.factorization r = 2) (hs2 : H.factorization s = 2)
    (hbudget : (4 / 9 : ℚ) * ((4 / 3 : ℚ) ^ insertionDist H H') ≤ 1) :
    (∃ q : ℕ, q.Prime ∧ min r s ≤ q ∧ H.factorization q < H'.factorization q) ∧
      (1 / 2 : ℚ) ≤ betaGeo H H' := by
  have ht_prime : (min r s).Prime := by
    rcases le_total r s with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  have hA_min : ∀ q ∈ primesLt (min r s), 2 ≤ H.factorization q := fun q hq ↦ by
    rw [mem_primesLt_iff] at hq
    have hqt : H.factorization (min r s) ≤ H.factorization q :=
      factorization_le_of_isHighlyComposite h.left hq.2 ht_prime hq.1
    rcases le_total r s with hle | hle
    · rw [min_eq_left hle, hr2] at hqt; exact hqt
    · rw [min_eq_right hle, hs2] at hqt; exact hqt
  have hδ_eq : ((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ) = 4 / 9 := by
    have hdist := (hard_two_deletion_patterns_distinct h.pos_left hr hs hrs hH).1
    rw [hdist, hr2, hs2]
    norm_num
  have hpack_le : (((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ)) *
      leftPacking H (min r s) (insertionDist H H') ≤ 1 := by
    rw [hδ_eq]
    have hpow := leftPacking_le_pow_of_min_factorization (m := insertionDist H H') hA_min
    have h43 : (((2 : ℕ) : ℚ) + 2) / (((2 : ℕ) : ℚ) + 1) = (4 / 3 : ℚ) := by norm_num
    rw [h43] at hpow
    calc
      (4 / 9 : ℚ) * leftPacking H (min r s) (insertionDist H H')
          ≤ (4 / 9 : ℚ) * ((4 / 3 : ℚ) ^ insertionDist H H') :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ 1 := hbudget
  exact source_profile_packing_certificate h hr hs hH hpack_le

end Papers.arxiv_2608_17045
