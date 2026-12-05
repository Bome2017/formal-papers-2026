module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arantha Ranu, "Failure of the Gibbs
   inequality for continuous potentials", arXiv:2601.19058, https://arxiv.org/abs/2601.19058.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19058.Odometer

/-!
# Target Blocks, Approximations, Error Sets, and Disjoint Shells on the Dyadic Odometer

This module formalizes the target blocks $L_i$, target set $A$, clopen approximations $A_k$,
error sets $E_k$, and disjoint shells $B_m$ on $(X, T, \nu)$ used in Sections 3–5 of Arantha Ranu,
*Failure of the Gibbs inequality for continuous potentials* (`arXiv:2601.19058`):

1. **Block and shell definitions**: `odometerBlock` ($L_i = \bigcup_{j=0}^{i-1} T^j([0^i]_X)$),
   `odometerTarget` ($A = \bigcup_{i=5}^\infty L_i$),
   `odometerApprox` ($A_k = \bigcup_{i=5}^k L_i$),
   `odometerError` ($E_k = \bigcup_{i=k+1}^\infty L_i$),
   `odometerShell` ($B_5 = L_5$ and $B_m = L_m \setminus A_{m-1}$ for $m \ge 6$), and
   `shellBit` ($q_m \in \{0, 1\}$).
2. **Disjoint shell decomposition and measure bounds**: $A = \bigsqcup_{m=5}^\infty B_m$ and
   $\frac{5}{32} \le \nu(A) \le \frac{6}{32}$ (Lemma `\label{calc}` on $(X, \nu)$).
3. **Orbit frequency lower bounds**: `card_filter_iterate_mem_odometerShell_ge` and
   `card_filter_iterate_mem_odometerShell_five_ge`.

## Main declarations

- `Papers.arxiv_2601_19058.odometerBlock`, `Papers.arxiv_2601_19058.odometerTarget`,
  `Papers.arxiv_2601_19058.odometerApprox`, `Papers.arxiv_2601_19058.odometerError`,
  `Papers.arxiv_2601_19058.odometerShell`, `Papers.arxiv_2601_19058.shellBit`.
- `Papers.arxiv_2601_19058.odometerTarget_measure_bounds`,
  `Papers.arxiv_2601_19058.card_filter_iterate_mem_odometerShell_ge`,
  `Papers.arxiv_2601_19058.card_filter_iterate_mem_odometerShell_five_ge`.

## Source correspondence

Corresponds to Section 3 (`\label{const}`), Section 4 (`\label{mu}`), and Lemma `\label{calc}`
of `main.tex`. (In `main.tex`, the cylinder $[10^n]_X$ denotes binary digits
$a_n \dots a_1 a_0 = 10^n$, i.e. $x_0 = \dots = x_{n-1} = 0$ and $x_n = 1$ in $0$-indexed
coordinates.)
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2601_19058

/-- The $i$-th odometer block $L_i = \bigcup_{j=0}^{i-1} T^j([0^i]_X) \subseteq X$. -/
noncomputable def odometerBlock (i : ℕ) : Set OdometerSpace :=
  ⋃ j ∈ Finset.range i, (odometerMap^[j]) '' zeroCyl i

/-- The target set $A = \bigcup_{i=5}^\infty L_i \subseteq X$ where $\phi$ takes value $\beta$. -/
noncomputable def odometerTarget : Set OdometerSpace :=
  ⋃ (i : ℕ) (_ : 5 ≤ i), odometerBlock i

/-- The $k$-th clopen approximation $A_k = \bigcup_{i=5}^k L_i \subseteq X$. -/
noncomputable def odometerApprox (k : ℕ) : Set OdometerSpace :=
  ⋃ i ∈ Finset.Icc 5 k, odometerBlock i

theorem odometerApprox_def (k : ℕ) :
    odometerApprox k = ⋃ i ∈ Finset.Icc 5 k, odometerBlock i := rfl

/-- The $k$-th error set $E_k = \bigcup_{i=k+1}^\infty L_i \subseteq X$ ($k \ge 5$). -/
noncomputable def odometerError (k : ℕ) : Set OdometerSpace :=
  ⋃ (i : ℕ) (_ : k + 1 ≤ i), odometerBlock i

/-- The disjoint shell $B_5 = L_5$ and $B_m = L_m \setminus \bigcup_{i=5}^{m-1} L_i$ ($m \ge 6$). -/
noncomputable def odometerShell (m : ℕ) : Set OdometerSpace :=
  if m < 5 then ∅
  else if m = 5 then odometerBlock 5
  else odometerBlock m \ odometerApprox (m - 1)

theorem odometerShell_def (m : ℕ) :
    odometerShell m =
      if m < 5 then ∅
      else if m = 5 then odometerBlock 5
      else odometerBlock m \ odometerApprox (m - 1) := rfl

/-- Indicator bit $q_m \in \{0, 1\}$ recording whether shell $B_m$ ($m \ge 6$) is nonempty. -/
noncomputable def shellBit (m : ℕ) : ℕ := by
  classical exact if ∀ i ∈ Finset.Icc 5 (m - 1), i ≤ (m - 1) % 2 ^ i then 1 else 0

theorem shellBit_le_one (m : ℕ) : shellBit m ≤ 1 := by
  classical unfold shellBit; split_ifs <;> omega

theorem odometerMap_iterate_symm_iterate (m : ℕ) (x : OdometerSpace) :
    (odometerMap^[m]) ((odometerMap.symm^[m]) x) = x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      Homeomorph.apply_symm_apply, ih]

theorem odometerMap_symm_iterate_iterate (m : ℕ) (x : OdometerSpace) :
    (odometerMap.symm^[m]) ((odometerMap^[m]) x) = x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      Homeomorph.symm_apply_apply, ih]

theorem mem_odometerBlock_iff {i : ℕ} {x : OdometerSpace} :
    x ∈ odometerBlock i ↔ ∃ j < i, (odometerMap.symm^[j]) x ∈ zeroCyl i := by
  simp only [odometerBlock, Set.mem_iUnion, Finset.mem_range, Set.mem_image]
  refine ⟨fun ⟨j, hj, y, hy, hyx⟩ ↦ ⟨j, hj, ?_⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, (odometerMap.symm^[j]) x, hx, odometerMap_iterate_symm_iterate j x⟩⟩
  rw [← hyx, odometerMap_symm_iterate_iterate]
  exact hy

theorem isClopen_odometerBlock (i : ℕ) : IsClopen (odometerBlock i) := by
  rw [odometerBlock]
  refine (Finset.finite_toSet _).isClopen_biUnion fun j _ ↦ ?_
  have himg : (odometerMap^[j]) '' zeroCyl i = (odometerMap.symm^[j]) ⁻¹' zeroCyl i := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, odometerMap_symm_iterate_iterate]; exact hy,
      fun hx ↦ ⟨(odometerMap.symm^[j]) x, hx, odometerMap_iterate_symm_iterate j x⟩⟩
  rw [himg]
  exact (isClopen_zeroCyl i).preimage (odometerMap.symm.continuous.iterate j)

theorem isClopen_odometerApprox (k : ℕ) : IsClopen (odometerApprox k) :=
  (Finset.finite_toSet _).isClopen_biUnion fun i _ ↦ isClopen_odometerBlock i

theorem isOpen_odometerTarget : IsOpen odometerTarget :=
  isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (isClopen_odometerBlock i).isOpen

theorem isOpen_odometerError (k : ℕ) : IsOpen (odometerError k) :=
  isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (isClopen_odometerBlock i).isOpen

theorem odometerApprox_subset_odometerTarget (k : ℕ) : odometerApprox k ⊆ odometerTarget := by
  intro x hx
  simp only [odometerApprox, Finset.mem_Icc, Set.mem_iUnion] at hx
  obtain ⟨i, ⟨hi5, _⟩, hxi⟩ := hx
  exact Set.mem_iUnion₂.mpr ⟨i, hi5, hxi⟩

theorem odometerTarget_sdiff_odometerApprox_subset_odometerError {k : ℕ} (_hk : 5 ≤ k) :
    odometerTarget \ odometerApprox k ⊆ odometerError k := by
  intro x ⟨hxA, hxAk⟩
  obtain ⟨i, hi5, hxi⟩ := Set.mem_iUnion₂.mp hxA
  by_cases hik : i ≤ k
  · exfalso; apply hxAk
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi5, hik⟩, hxi⟩
  · push Not at hik
    exact Set.mem_iUnion₂.mpr ⟨i, hik, hxi⟩

theorem odometerError_anti {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : odometerError k₂ ⊆ odometerError k₁ := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨i, by omega, hxi⟩

theorem odometerBlock_mem_iff_binaryPrefixVal {i : ℕ} {x : OdometerSpace} :
    x ∈ odometerBlock i ↔ PiNat.binaryPrefixVal i x < i := by
  have hi : i ≤ 2 ^ i := Nat.lt_two_pow_self.le
  rw [mem_odometerBlock_iff]
  constructor
  · rintro ⟨j, hj, hx⟩
    have hmod := PiNat.binaryPrefixVal_odometer_iterate_mod i j ((odometerMap.symm^[j]) x)
    rw [odometerMap_iterate_symm_iterate, mem_zeroCyl_iff_binaryPrefixVal_eq_zero.mp hx, zero_add]
      at hmod
    change PiNat.binaryPrefixVal i x % 2 ^ i = j % 2 ^ i at hmod
    rw [Nat.mod_eq_of_lt (PiNat.binaryPrefixVal_lt i x),
      Nat.mod_eq_of_lt (lt_of_lt_of_le hj hi)] at hmod
    rwa [hmod]
  · intro hlt
    let j := PiNat.binaryPrefixVal i x
    refine ⟨j, hlt, ?_⟩
    rw [mem_zeroCyl_iff_binaryPrefixVal_eq_zero]
    have hmod := PiNat.binaryPrefixVal_odometer_iterate_mod i j ((odometerMap.symm^[j]) x)
    rw [odometerMap_iterate_symm_iterate] at hmod
    change j % 2 ^ i = (PiNat.binaryPrefixVal i ((odometerMap.symm^[j]) x) + j) % 2 ^ i at hmod
    have hsub := Nat.ModEq.add_right_cancel' j
      (by simpa [Nat.ModEq] using hmod.symm :
        Nat.ModEq (2 ^ i) (PiNat.binaryPrefixVal i ((odometerMap.symm^[j]) x) + j) (0 + j))
    change PiNat.binaryPrefixVal i ((odometerMap.symm^[j]) x) % 2 ^ i = 0 % 2 ^ i at hsub
    rwa [Nat.mod_eq_of_lt (PiNat.binaryPrefixVal_lt i _), Nat.zero_mod] at hsub

theorem binaryPrefixVal_mod_two_pow_of_le {i m : ℕ} (him : i ≤ m) (x : OdometerSpace) :
    PiNat.binaryPrefixVal i x = PiNat.binaryPrefixVal m x % 2 ^ i := by
  induction him with
  | refl => rw [Nat.mod_eq_of_lt (PiNat.binaryPrefixVal_lt i x)]
  | @step m him ih =>
    rw [PiNat.binaryPrefixVal_succ, ih]
    obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 him
    rw [hq, show PiNat.binaryPrefixVal m x + _root_.cond (x m) 1 0 * (2 ^ i * q) =
      PiNat.binaryPrefixVal m x + 2 ^ i * (_root_.cond (x m) 1 0 * q) by ring,
      Nat.add_mul_mod_self_left]

theorem mem_odometerShell_iff {m : ℕ} (hm : 6 ≤ m) {x : OdometerSpace} :
    x ∈ odometerShell m ↔ shellBit m = 1 ∧ PiNat.binaryPrefixVal m x = m - 1 := by
  classical
  have hm_not_lt : ¬ m < 5 := by omega
  have hm_ne5 : m ≠ 5 := by omega
  simp only [odometerShell, hm_not_lt, hm_ne5, ↓reduceIte, Set.mem_sdiff,
    odometerBlock_mem_iff_binaryPrefixVal, odometerApprox, Set.mem_iUnion, Finset.mem_Icc,
    not_exists]
  have hval_eq : PiNat.binaryPrefixVal m x < m →
      PiNat.binaryPrefixVal (m - 1) x = PiNat.binaryPrefixVal m x := by
    intro hltm
    have hm_eq : m = (m - 1) + 1 := by omega
    have hm_lt_pow : m < 2 ^ (m - 1) := by
      have h2 : m - 1 + 2 ≤ 2 ^ (m - 1) := by
        obtain ⟨k, hk⟩ : ∃ k, m - 1 = k + 5 := ⟨m - 6, by omega⟩
        rw [hk]; clear hk
        induction k with
        | zero => decide
        | succ k ih =>
          calc k + 1 + 5 + 2 = (k + 5 + 2) + 1 := by omega
            _ ≤ 2 ^ (k + 5) + 1 := Nat.add_le_add_right ih 1
            _ ≤ 2 ^ (k + 5) + 2 ^ (k + 5) := by have := Nat.two_pow_pos (k + 5); omega
            _ = 2 ^ (k + 1 + 5) := by ring
      omega
    conv_lhs at hltm => rw [hm_eq, PiNat.binaryPrefixVal_succ]
    conv_rhs => rw [hm_eq, PiNat.binaryPrefixVal_succ]
    cases hxm : x (m - 1) with
    | false => simp
    | true =>
      rw [hxm] at hltm
      simp only [Bool.cond_true, one_mul] at hltm
      omega
  constructor
  · rintro ⟨hltm, hnot⟩
    have hnot_prev := hnot (m - 1) ⟨by omega, le_rfl⟩
    rw [hval_eq hltm] at hnot_prev
    have heq : PiNat.binaryPrefixVal m x = m - 1 := by omega
    refine ⟨?_, heq⟩
    simp only [shellBit, ite_eq_left_iff]
    intro hnot_all
    exfalso; apply hnot_all
    intro i hi
    by_contra hlt_i
    push Not at hlt_i
    have hi_le : i ≤ m := by have := (Finset.mem_Icc.mp hi).2; omega
    apply hnot i (Finset.mem_Icc.mp hi)
    rw [binaryPrefixVal_mod_two_pow_of_le hi_le, heq]
    exact hlt_i
  · rintro ⟨hbit, heq⟩
    simp only [shellBit, ite_eq_left_iff] at hbit
    refine ⟨by omega, fun i hi hlti ↦ ?_⟩
    have hi_le : i ≤ m := by omega
    rw [binaryPrefixVal_mod_two_pow_of_le hi_le, heq] at hlti
    have hall : ∀ a ∈ Finset.Icc 5 (m - 1), a ≤ (m - 1) % 2 ^ a := by
      by_contra hnot_all
      exact one_ne_zero (hbit hnot_all).symm
    exact Nat.not_le.mpr hlti (hall i (Finset.mem_Icc.mpr hi))

theorem pairwiseDisjoint_odometerShell :
    Pairwise (Disjoint on odometerShell) := by
  intro m₁ m₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    by_cases hm₁5 : m₁ < 5
    · simp [odometerShell, hm₁5] at hx₁
    have hm₂_not_lt : ¬ m₂ < 5 := by omega
    have hm₂_ne5 : m₂ ≠ 5 := by omega
    simp only [odometerShell, hm₂_not_lt, hm₂_ne5, ↓reduceIte, Set.mem_sdiff,
      odometerApprox, Set.mem_iUnion, Finset.mem_Icc, not_exists] at hx₂
    apply hx₂.2 m₁ ⟨by omega, by omega⟩
    by_cases hm₁_eq5 : m₁ = 5
    · subst hm₁_eq5; simpa [odometerShell] using hx₁
    · simp only [odometerShell, hm₁5, hm₁_eq5, ↓reduceIte, Set.mem_sdiff] at hx₁
      exact hx₁.1
  · exact (pairwiseDisjoint_odometerShell (Nat.ne_of_lt hgt)).symm

theorem odometerApprox_eq_biUnion_odometerShell (k : ℕ) :
    odometerApprox k = ⋃ m ∈ Finset.Icc 5 k, odometerShell m := by
  induction k with
  | zero => simp [odometerApprox, odometerShell]
  | succ k ih =>
    by_cases hk4 : k < 4
    · have h1 : Finset.Icc 5 (k + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      simp [odometerApprox, h1]
    · by_cases hk4_eq : k = 4
      · subst hk4_eq
        ext x; simp [odometerApprox, odometerShell]
      · have hk5 : 5 ≤ k := by omega
        have hIcc : Finset.Icc 5 (k + 1) = insert (k + 1) (Finset.Icc 5 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [odometerApprox, hIcc, Finset.set_biUnion_insert, ← odometerApprox, ih,
          Finset.set_biUnion_insert, ← ih]
        have hnot_lt : ¬ k + 1 < 5 := by omega
        have hne5 : k + 1 ≠ 5 := by omega
        simp only [odometerShell, hnot_lt, hne5, ↓reduceIte, Nat.add_sub_cancel]
        ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto

theorem odometerTarget_eq_iUnion_odometerShell :
    odometerTarget = ⋃ (m : ℕ) (_ : 5 ≤ m), odometerShell m := by
  ext x
  simp only [odometerTarget, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨m, hm5, hxm⟩
    have hxAm : x ∈ odometerApprox m :=
      Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm5, le_rfl⟩, hxm⟩
    rw [odometerApprox_eq_biUnion_odometerShell] at hxAm
    obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.mp hxAm
    exact ⟨r, (Finset.mem_Icc.mp hr).1, hxr⟩
  · rintro ⟨m, hm5, hxm⟩
    have hxAm : x ∈ odometerApprox m := by
      rw [odometerApprox_eq_biUnion_odometerShell]
      exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm5, le_rfl⟩, hxm⟩
    obtain ⟨i, hi5, hxi⟩ := Set.mem_iUnion₂.mp (odometerApprox_subset_odometerTarget m hxAm)
    exact ⟨i, hi5, hxi⟩

private theorem binaryPrefixVal_testBit_eq_mod (m r : ℕ) :
    PiNat.binaryPrefixVal m (fun i ↦ r.testBit i) = r % 2 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [PiNat.binaryPrefixVal_succ, ih]
    have hbitm : _root_.cond (r.testBit m) 1 0 = (r / 2 ^ m) % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hmod : (r / 2 ^ m) % 2 = 1 <;> simp [_root_.cond, hmod]; omega
    rw [hbitm, pow_succ, Nat.mod_mul]
    ring

theorem odometerMeasure_binaryPrefixVal_eq {m r : ℕ} (hr : r < 2 ^ m) :
    odometerMeasure {x : OdometerSpace | PiNat.binaryPrefixVal m x = r} =
      ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  let w : List Bool := List.ofFn fun i : Fin m ↦ r.testBit i.1
  have hcyl : {x : OdometerSpace | PiNat.binaryPrefixVal m x = r} = PiNat.wordCylinder w := by
    ext x
    simp only [Set.mem_ofPred_eq, PiNat.mem_wordCylinder_iff, w, List.length_ofFn,
      List.getElem_ofFn]
    have hr_val : PiNat.binaryPrefixVal m (fun i ↦ r.testBit i) = r :=
      (binaryPrefixVal_testBit_eq_mod m r).trans (Nat.mod_eq_of_lt hr)
    conv_lhs => rw [← hr_val, PiNat.binaryPrefixVal_eq_iff]
  rw [hcyl, odometerMeasure_wordCylinder]
  simp [w]

theorem odometerMeasure_odometerShell_five :
    odometerMeasure (odometerShell 5) = 5 * ((2 : ℝ≥0∞) ^ 5)⁻¹ := by
  have h5 : odometerShell 5 =
      ⋃ r ∈ Finset.range 5, {x : OdometerSpace | PiNat.binaryPrefixVal 5 x = r} := by
    ext x
    simp only [odometerShell, show ¬ (5 : ℕ) < 5 by omega, ↓reduceIte,
      odometerBlock_mem_iff_binaryPrefixVal, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨PiNat.binaryPrefixVal 5 x, h, rfl⟩, fun ⟨r, hr, hval⟩ ↦ hval ▸ hr⟩
  rw [h5, measure_biUnion_finset (fun r₁ _ r₂ _ hne ↦ Set.disjoint_left.mpr fun x h1 h2 ↦
        hne ((Set.mem_ofPred_eq.mp h1).symm.trans (Set.mem_ofPred_eq.mp h2)))
      (fun r _ ↦ by
        have hmeas : Measurable fun x : OdometerSpace ↦ PiNat.binaryPrefixVal 5 x := by
          simp_rw [PiNat.binaryPrefixVal_def]
          exact Finset.measurable_sum _ fun i _ ↦
            ((Measurable.of_discrete (f := fun b : Bool ↦ _root_.cond b 1 0)).comp
              (measurable_pi_apply i)).mul_const _
        exact hmeas (measurableSet_singleton r)),
    Finset.sum_congr rfl fun r hr ↦ odometerMeasure_binaryPrefixVal_eq
      (lt_trans (Finset.mem_range.mp hr) (by norm_num))]
  simp [nsmul_eq_mul]

theorem odometerMeasure_odometerShell_of_six_le {m : ℕ} (hm : 6 ≤ m) :
    odometerMeasure (odometerShell m) = (shellBit m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  classical
  unfold shellBit
  split_ifs with hall
  · have heq : odometerShell m = {x : OdometerSpace | PiNat.binaryPrefixVal m x = m - 1} := by
      ext x
      rw [mem_odometerShell_iff hm]
      have hbit : shellBit m = 1 := by
        unfold shellBit; split_ifs; rfl
      simp [hbit]
    rw [heq, odometerMeasure_binaryPrefixVal_eq
      (lt_trans (by omega : m - 1 < m) Nat.lt_two_pow_self)]
    simp
  · have hemp : odometerShell m = ∅ := by
      ext x
      rw [mem_odometerShell_iff hm]
      have hbit : shellBit m = 0 := by
        unfold shellBit; split_ifs; rfl
      simp [hbit]
    simp [hemp]

/-- **Lemma `calc` (`\label{calc}`) on `(X, ν)`**: the target set $A \subseteq X$ satisfies
$\frac{5}{32} \le \nu(A) \le \frac{6}{32}$. -/
theorem odometerTarget_measure_bounds :
    (5 : ℝ) / 32 ≤ odometerMeasure.real odometerTarget ∧
      odometerMeasure.real odometerTarget ≤ 6 / 32 := by
  have hmeas_shell : ∀ m : ℕ, MeasurableSet (odometerShell m) := fun m ↦ by
    unfold odometerShell
    split_ifs
    · exact MeasurableSet.empty
    · exact (isClopen_odometerBlock 5).1.measurableSet
    · exact (isClopen_odometerBlock m).1.measurableSet.diff
        (isClopen_odometerApprox (m - 1)).1.measurableSet
  have hdecomp : odometerTarget = odometerShell 5 ∪ ⋃ k : ℕ, odometerShell (k + 6) := by
    rw [odometerTarget_eq_iUnion_odometerShell]
    ext x; simp only [Set.mem_iUnion, Set.mem_union, exists_prop]
    refine ⟨?_, ?_⟩
    · rintro ⟨m, hm5, hxm⟩
      rcases eq_or_lt_of_le hm5 with rfl | hgt
      · exact Or.inl hxm
      · exact Or.inr ⟨m - 6, by rwa [show m - 6 + 6 = m by omega]⟩
    · rintro (hx5 | ⟨k, hxk⟩)
      · exact ⟨5, le_rfl, hx5⟩
      · exact ⟨k + 6, by omega, hxk⟩
  have hdisj5 : Disjoint (odometerShell 5) (⋃ k : ℕ, odometerShell (k + 6)) := by
    rw [Set.disjoint_iUnion_right]
    intro k
    exact pairwiseDisjoint_odometerShell (by omega)
  have hmeas_tail : MeasurableSet (⋃ k : ℕ, odometerShell (k + 6)) :=
    MeasurableSet.iUnion fun k ↦ hmeas_shell (k + 6)
  have hmeasure_eq : odometerMeasure odometerTarget =
      odometerMeasure (odometerShell 5) + ∑' k : ℕ, odometerMeasure (odometerShell (k + 6)) := by
    rw [hdecomp, measure_union hdisj5 hmeas_tail,
      measure_iUnion (f := fun k : ℕ ↦ odometerShell (k + 6))
        (fun k₁ k₂ hne ↦ pairwiseDisjoint_odometerShell (by omega))
        (fun k ↦ hmeas_shell (k + 6))]
  have htail_le : ∑' k : ℕ, odometerMeasure (odometerShell (k + 6)) ≤ ((2 : ℝ≥0∞) ^ 5)⁻¹ := by
    have hterm_le : ∀ k : ℕ, odometerMeasure (odometerShell (k + 6)) ≤
        ((2 : ℝ≥0∞) ^ 5)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
      intro k
      rw [odometerMeasure_odometerShell_of_six_le (by omega)]
      have hbit : (shellBit (k + 6) : ℝ≥0∞) ≤ 1 := by
        exact_mod_cast shellBit_le_one (k + 6)
      calc (shellBit (k + 6) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (k + 6))⁻¹
          ≤ 1 * ((2 : ℝ≥0∞) ^ (k + 6))⁻¹ :=
            mul_le_mul_of_nonneg_right hbit zero_le
        _ = ((2 : ℝ≥0∞) ^ 5)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
          rw [one_mul, show k + 6 = 5 + (k + 1) by omega, pow_add,
            ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
          congr 1
          exact ENNReal.inv_pow
    calc ∑' k : ℕ, odometerMeasure (odometerShell (k + 6))
        ≤ ∑' k : ℕ, ((2 : ℝ≥0∞) ^ 5)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) :=
          tsum_le_tsum hterm_le
      _ = ((2 : ℝ≥0∞) ^ 5)⁻¹ * ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := ENNReal.tsum_mul_left
      _ = ((2 : ℝ≥0∞) ^ 5)⁻¹ * 1 := by
        congr 1
        rw [ENNReal.tsum_geometric_add_one]
        have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by norm_num
        rw [hsub, inv_inv]
        exact ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      _ = ((2 : ℝ≥0∞) ^ 5)⁻¹ := mul_one _
  have hlow : (5 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 5)⁻¹ ≤ odometerMeasure odometerTarget := by
    rw [hmeasure_eq, odometerMeasure_odometerShell_five]
    exact le_self_add
  have hhigh : odometerMeasure odometerTarget ≤ 6 * ((2 : ℝ≥0∞) ^ 5)⁻¹ := by
    rw [hmeasure_eq, odometerMeasure_odometerShell_five]
    calc 5 * ((2 : ℝ≥0∞) ^ 5)⁻¹ + ∑' k : ℕ, odometerMeasure (odometerShell (k + 6))
        ≤ 5 * ((2 : ℝ≥0∞) ^ 5)⁻¹ + ((2 : ℝ≥0∞) ^ 5)⁻¹ := add_le_add le_rfl htail_le
      _ = 6 * ((2 : ℝ≥0∞) ^ 5)⁻¹ := by ring
  constructor
  · have h := ENNReal.toReal_mono (measure_ne_top odometerMeasure odometerTarget) hlow
    have hval : ((5 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 5)⁻¹).toReal = 5 / 32 := by norm_num
    simpa [Measure.real, hval] using h
  · have h := ENNReal.toReal_mono (by finiteness) hhigh
    have hval : ((6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 5)⁻¹).toReal = 6 / 32 := by norm_num
    simpa [Measure.real, hval] using h

/-- Periodic hit lower bound for `odometerShell m` ($m \ge 6$) along any orbit segment of
length `d`. -/
theorem card_filter_iterate_mem_odometerShell_ge {m : ℕ} (hm : 6 ≤ m) (x : OdometerSpace) (d : ℕ) :
    (d / 2 ^ m) * shellBit m ≤
      (by classical exact
        ((Finset.range d).filter fun i ↦ (odometerMap^[i]) x ∈ odometerShell m).card) := by
  classical
  unfold shellBit
  split_ifs with hall
  · rw [mul_one]
    have hblock : ∀ q < d / 2 ^ m, ∃ i ∈ Finset.Ico (q * 2 ^ m) ((q + 1) * 2 ^ m),
        (odometerMap^[i]) x ∈ odometerShell m := by
      intro q hq
      let a := PiNat.binaryPrefixVal m ((odometerMap^[q * 2 ^ m]) x)
      have ha_lt : a < 2 ^ m := PiNat.binaryPrefixVal_lt m _
      have hm1_lt : m - 1 < 2 ^ m := lt_trans (by omega) Nat.lt_two_pow_self
      let r := (2 ^ m + (m - 1) - a) % 2 ^ m
      have hr_lt : r < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
      refine ⟨q * 2 ^ m + r, Finset.mem_Ico.mpr ⟨by omega, by nlinarith⟩, ?_⟩
      rw [mem_odometerShell_iff hm]
      have hbit1 : shellBit m = 1 := by unfold shellBit; split_ifs; rfl
      refine ⟨hbit1, ?_⟩
      rw [add_comm (q * 2 ^ m) r, Function.iterate_add_apply]
      have hmod := PiNat.binaryPrefixVal_odometer_iterate_mod m r ((odometerMap^[q * 2 ^ m]) x)
      change PiNat.binaryPrefixVal m ((odometerMap^[r]) ((odometerMap^[q * 2 ^ m]) x)) % 2 ^ m =
        (a + r) % 2 ^ m at hmod
      rw [Nat.mod_eq_of_lt (PiNat.binaryPrefixVal_lt m _)] at hmod
      have har : (a + r) % 2 ^ m = m - 1 := by
        have h1 : Nat.ModEq (2 ^ m) r (2 ^ m + (m - 1) - a) := Nat.mod_modEq _ _
        have h2 : Nat.ModEq (2 ^ m) (a + r) (2 ^ m + (m - 1)) := by
          have hadd := h1.add_left a
          rwa [show a + (2 ^ m + (m - 1) - a) = 2 ^ m + (m - 1) by omega] at hadd
        change (a + r) % 2 ^ m = (2 ^ m + (m - 1)) % 2 ^ m at h2
        rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hm1_lt]
      exact hmod.trans har
    let g : ℕ → ℕ := fun q ↦ if h : q < d / 2 ^ m then (hblock q h).choose else 0
    have hinj : Set.InjOn g (Finset.range (d / 2 ^ m) : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have hq₁_lt : q₁ < d / 2 ^ m := Finset.mem_range.mp hq₁
      have hq₂_lt : q₂ < d / 2 ^ m := Finset.mem_range.mp hq₂
      simp only [g, hq₁_lt, hq₂_lt, ↓reduceDIte] at heq
      have h1 := Finset.mem_Ico.mp (hblock q₁ hq₁_lt).choose_spec.1
      have h2 := Finset.mem_Ico.mp (hblock q₂ hq₂_lt).choose_spec.1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (q₁ + 1) * 2 ^ m ≤ q₂ * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
        omega
      · have : (q₂ + 1) * 2 ^ m ≤ q₁ * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
        omega
    calc (d / 2 ^ m)
        = (Finset.range (d / 2 ^ m)).card := (Finset.card_range _).symm
      _ = ((Finset.range (d / 2 ^ m)).image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.range d).filter fun i ↦ (odometerMap^[i]) x ∈ odometerShell m).card := by
        refine Finset.card_le_card fun i hi ↦ ?_
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
        have hq_lt : q < d / 2 ^ m := Finset.mem_range.mp hq
        simp only [g, hq_lt, ↓reduceDIte]
        have hspec := (hblock q hq_lt).choose_spec
        have hico := Finset.mem_Ico.mp hspec.1
        have hmul_le : (q + 1) * 2 ^ m ≤ d :=
          le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.div_mul_le_self d (2 ^ m))
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hspec.2⟩
  · simp

/-- Periodic hit lower bound for `odometerShell 5` along any orbit segment of length `d`. -/
theorem card_filter_iterate_mem_odometerShell_five_ge (x : OdometerSpace) (d : ℕ) :
    5 * (d / 32) ≤
      (by classical exact
        ((Finset.range d).filter fun i ↦ (odometerMap^[i]) x ∈ odometerShell 5).card) := by
  classical
  have h5_eq : odometerShell 5 = odometerBlock 5 := by simp [odometerShell]
  simp_rw [h5_eq]
  have hblock : ∀ (q : ℕ) (_hq : q < d / 32) (t : Fin 5),
      ∃ i ∈ Finset.Ico (q * 32) ((q + 1) * 32),
        (odometerMap^[i]) x ∈ odometerBlock 5 ∧
          PiNat.binaryPrefixVal 5 ((odometerMap^[i]) x) = t.1 := by
    intro q _hq t
    let a := PiNat.binaryPrefixVal 5 ((odometerMap^[q * 32]) x)
    have ha_lt : a < 32 := PiNat.binaryPrefixVal_lt 5 _
    let r := (32 + t.1 - a) % 32
    have hr_lt : r < 32 := Nat.mod_lt _ (by norm_num)
    refine ⟨q * 32 + r, Finset.mem_Ico.mpr ⟨by omega, by nlinarith⟩, ?_⟩
    have hval : PiNat.binaryPrefixVal 5 ((odometerMap^[q * 32 + r]) x) = t.1 := by
      rw [add_comm (q * 32) r, Function.iterate_add_apply]
      have hmod := PiNat.binaryPrefixVal_odometer_iterate_mod 5 r ((odometerMap^[q * 32]) x)
      change PiNat.binaryPrefixVal 5 ((odometerMap^[r]) ((odometerMap^[q * 32]) x)) % 32 =
        (a + r) % 32 at hmod
      rw [Nat.mod_eq_of_lt (by simpa using PiNat.binaryPrefixVal_lt 5 _)] at hmod
      have har : (a + r) % 32 = t.1 := by
        have h1 : Nat.ModEq 32 r (32 + t.1 - a) := Nat.mod_modEq _ _
        have h2 : Nat.ModEq 32 (a + r) (32 + t.1) := by
          have hadd := h1.add_left a
          rwa [show a + (32 + t.1 - a) = 32 + t.1 by omega] at hadd
        change (a + r) % 32 = (32 + t.1) % 32 at h2
        rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (lt_trans t.2 (by norm_num))]
      exact hmod.trans har
    refine ⟨?_, hval⟩
    rw [odometerBlock_mem_iff_binaryPrefixVal, hval]
    exact t.2
  let pairs := Finset.range (d / 32) ×ˢ (Finset.univ : Finset (Fin 5))
  let f : ℕ × Fin 5 → ℕ := fun p ↦
    if h : p.1 < d / 32 then (hblock p.1 h p.2).choose else 0
  have hinj : Set.InjOn f (pairs : Set (ℕ × Fin 5)) := by
    intro ⟨q₁, t₁⟩ hp₁ ⟨q₂, t₂⟩ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    simp only [f, hp₁.1, hp₂.1, ↓reduceDIte] at heq
    have h1 := (hblock q₁ hp₁.1 t₁).choose_spec
    have h2 := (hblock q₂ hp₂.1 t₂).choose_spec
    have hico1 := Finset.mem_Ico.mp h1.1
    have hico2 := Finset.mem_Ico.mp h2.1
    have hq_eq : q₁ = q₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (q₁ + 1) * 32 ≤ q₂ * 32 := Nat.mul_le_mul_right _ (by omega)
        omega
      · have : (q₂ + 1) * 32 ≤ q₁ * 32 := Nat.mul_le_mul_right _ (by omega)
        omega
    subst hq_eq
    have hval_eq := congrArg (fun k ↦ PiNat.binaryPrefixVal 5 ((odometerMap^[k]) x)) heq
    exact Prod.ext rfl (Fin.ext (h1.2.2.symm.trans (hval_eq.trans h2.2.2)))
  calc 5 * (d / 32)
      = pairs.card := by simp [pairs, mul_comm]
    _ = (pairs.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.range d).filter fun i ↦ (odometerMap^[i]) x ∈ odometerBlock 5).card := by
      refine Finset.card_le_card fun i hi ↦ ?_
      obtain ⟨⟨q, t⟩, hp, rfl⟩ := Finset.mem_image.mp hi
      rw [Finset.mem_product, Finset.mem_range] at hp
      simp only [f, hp.1, ↓reduceDIte]
      have hspec := (hblock q hp.1 t).choose_spec
      have hico := Finset.mem_Ico.mp hspec.1
      have hmul_le : (q + 1) * 32 ≤ d :=
        le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.div_mul_le_self d 32)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hspec.2.1⟩

end Papers.arxiv_2601_19058
