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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2601_19058.PressureAndLemmas

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Continuous Potentials $\psi_0, \psi_1, \psi$ and Partition Bounds
(Lemmas `\label{exist2}`–`\label{exists3}`)

This module formalizes the construction of the continuous potentials
$\psi_0, \psi_1, \psi : Z \to \mathbb{R}$ and Lemmas `\label{exist2}` and `\label{exists3}`
from Section 5 (`\label{pot}`) of Arantha Ranu,
*Failure of the Gibbs inequality for continuous potentials* (`arXiv:2601.19058`):

1. **Potentials $\psi_0, \psi_1, \psi$**:
   - `potentialPsi0` ($\psi_0(z) = -2$ if $z_0 = \beta$, $0$ if $z_0 = \alpha$),
   - `distIndexSubshiftY` (the minimal cylinder radius $k$ at which $z$ separates from $Y$,
     with $k = 0$ if $z \in Y$ and $d_Z(z, Y) = 2^{-(k-1)}$ when $z \notin Y$),
   - `potentialPsi1` ($\psi_1(z) = -12 / \sqrt{n}$ when $d_Z(z, Y) = 2^{-n}$ and $0$ when
     $z \in Y$),
   - `potentialPsi` ($\psi = \psi_0 + \psi_1$), continuity (`continuous_potentialPsi`), and
     $\int \psi \, d\mu = -2\mu([\beta]_Z)$ (`integral_potentialPsi_pushforwardMeasure`).
2. **Lemma 5.3 (`\label{exist2}`, `birkhoffSum_potentialPsi0_le`)**: for every $d \ge 1$ and
   $y \in \Phi(X)$,
   $$S_d\psi_0(y) \le -2\mu([\beta]_Z)d + 4 + 2\log_2 d \le -2\mu([\beta]_Z)d + 6 + 2\log_2 d.$$
3. **Lemma 5.4 (`\label{exists3}`, `decomposedPartitionSum_le`)**: for every $n, l \in \mathbb{N}$
   and choice $y_W \in \Phi(X) \cap [W]_Z$,
   $$Q_n^l = \sum_{n_1 + \dots + n_l = n} \prod_{i=1}^l
     \sum_{W_i \in \mathcal{L}_{n_i}(Y)} e^{S_{n_i}\psi_0(y_{W_i}) - 12\sqrt{n_i}}
     \le \left(\frac{1}{2}\right)^l e^{-2\mu([\beta]_Z)n}.$$

## Main declarations

- `Papers.arxiv_2601_19058.potentialPsi0`, `Papers.arxiv_2601_19058.distIndexSubshiftY`,
  `Papers.arxiv_2601_19058.potentialPsi1`, `Papers.arxiv_2601_19058.potentialPsi`,
- `Papers.arxiv_2601_19058.continuous_potentialPsi`,
  `Papers.arxiv_2601_19058.integral_potentialPsi_pushforwardMeasure`,
- `Papers.arxiv_2601_19058.birkhoffSum_potentialPsi0_le`,
- `Papers.arxiv_2601_19058.decomposedPartitionSum`,
  `Papers.arxiv_2601_19058.decomposedPartitionSum_le`.

## Source correspondence

Corresponds to Section 5 (`\label{pot}`, Lemmas `\label{exist2}` and `\label{exists3}`) of
`main.tex`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2601_19058

/-! ### 1. Potentials `ψ₀`, `ψ₁`, and `ψ = ψ₀ + ψ₁` -/

/-- The locally constant potential $\psi_0 : Z \to \mathbb{R}$ taking value $-2$ on $[\beta]_Z$
and $0$ on $[\alpha]_Z$. -/
def potentialPsi0 (z : FullShiftSpace) : ℝ :=
  if z 0 then -2 else 0

theorem potentialPsi0_def (z : FullShiftSpace) :
    potentialPsi0 z = if z 0 then -2 else 0 := rfl

@[simp, grind =]
theorem potentialPsi0_eq_neg_two_of_true {z : FullShiftSpace} (hz : z 0 = true) :
    potentialPsi0 z = -2 := by
  simp [potentialPsi0, hz]

@[simp, grind =]
theorem potentialPsi0_eq_zero_of_false {z : FullShiftSpace} (hz : z 0 = false) :
    potentialPsi0 z = 0 := by
  simp [potentialPsi0, hz]

theorem continuous_potentialPsi0 : Continuous potentialPsi0 := by
  rw [continuous_iff_continuousAt]
  intro z
  have hconst : ∀ z' ∈ symmCyl 1 z, potentialPsi0 z = potentialPsi0 z' := by
    intro z' hz'
    have h0 : z' 0 = z 0 := hz' 0 (by norm_num)
    simp [potentialPsi0, h0]
  have hopen : IsOpen (symmCyl 1 z) := (isClopen_symmCyl 1 z).isOpen
  exact (continuousAt_const (y := potentialPsi0 z)).congr
    (Filter.eventuallyEq_of_mem (hopen.mem_nhds (mem_symmCyl_iff.mpr fun _ _ ↦ rfl)) hconst)

theorem birkhoffSum_potentialPsi0_eq_neg_two_mul_card (d : ℕ) (z : FullShiftSpace) :
    birkhoffSum fullShiftMap potentialPsi0 d z =
      -2 * (((Finset.range d).filter fun i : ℕ ↦ z (i : ℤ) = true).card : ℝ) := by
  induction d with
  | zero => simp [birkhoffSum]
  | succ d ih =>
    rw [birkhoffSum_succ]
    simp only [Pi.add_apply, Function.comp_apply, potentialPsi0, fullShiftMap_iterate_apply,
      zero_add]
    rw [ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hzd
    · rw [Finset.card_insert_of_notMem (by simp)]
      push_cast; ring
    · ring

/-- The separation index $k \in \mathbb{N}$ of $z \in Z$ from $Y$: $0$ if $z \in Y$, and otherwise
the least $k \ge 2$ such that no point of $Y$ agrees with $z$ on coordinates $|i| < k$ (so
$\mathrm{dist}(z, Y) = 2^{-(k-1)}$). -/
noncomputable def distIndexSubshiftY (z : FullShiftSpace) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, ¬∃ y ∈ subshiftY.carrier, ∀ i : ℤ, |i| < (k : ℤ) → y i = z i then
    Nat.find h
  else 0

theorem distIndexSubshiftY_def (z : FullShiftSpace) :
    distIndexSubshiftY z = by
      classical
      exact if h : ∃ k : ℕ, ¬∃ y ∈ subshiftY.carrier, ∀ i : ℤ, |i| < (k : ℤ) → y i = z i then
        Nat.find h
      else 0 := rfl

theorem distIndexSubshiftY_eq_zero_of_mem {z : FullShiftSpace} (hz : z ∈ subshiftY.carrier) :
    distIndexSubshiftY z = 0 := by
  classical
  have hnot : ¬∃ k : ℕ, ¬∃ y ∈ subshiftY.carrier, ∀ i : ℤ, |i| < (k : ℤ) → y i = z i :=
    fun ⟨k, hk⟩ ↦ hk ⟨z, hz, fun _ _ ↦ rfl⟩
  dsimp only [distIndexSubshiftY]
  split_ifs
  rfl

theorem two_le_distIndexSubshiftY_of_not_mem {z : FullShiftSpace}
    (hz : z ∉ subshiftY.carrier) : 2 ≤ distIndexSubshiftY z := by
  classical
  have hex : ∃ k : ℕ, ¬∃ y ∈ subshiftY.carrier, ∀ i : ℤ, |i| < (k : ℤ) → y i = z i := by
    by_contra hall
    push Not at hall
    apply hz
    rw [← subshiftY.isClosed.closure_eq, mem_closure_iff]
    intro U hU hzU
    have hnhds : U ∈ 𝓝 z := hU.mem_nhds hzU
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    obtain ⟨I, t, ht, hIt⟩ := hnhds
    let k : ℕ := I.sup Int.natAbs + 1
    obtain ⟨y, hyY, hy_eq⟩ := hall k
    refine ⟨y, hIt fun i hi ↦ ?_, hyY⟩
    have hi_abs : (i.natAbs : ℤ) = |i| := Int.natCast_natAbs i
    have hsup : i.natAbs ≤ I.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hi
    have heq : y i = z i := hy_eq i (by omega)
    rw [heq]
    exact mem_of_mem_nhds (ht i)
  dsimp only [distIndexSubshiftY]
  split_ifs
  have hspec := Nat.find_spec hex
  have hne0 : Nat.find hex ≠ 0 := by
    intro h0; rw [h0] at hspec
    exact hspec ⟨allBeta, allBeta_mem_subshiftY, fun i hi ↦ by rw [abs_lt] at hi; omega⟩
  have hne1 : Nat.find hex ≠ 1 := by
    intro h1; rw [h1] at hspec
    apply hspec
    cases hz0 : z 0
    · let allOne : OdometerSpace := fun _ ↦ true
      have hbin_allOne : ∀ m : ℕ, PiNat.binaryPrefixVal m allOne = 2 ^ m - 1 := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [PiNat.binaryPrefixVal_succ, ih]
          simp only [allOne, _root_.cond, one_mul, pow_succ]
          have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          omega
      refine ⟨codingMap allOne, range_codingMap_subset_subshiftY ⟨allOne, rfl⟩, fun i hi ↦ ?_⟩
      rw [abs_lt] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      rw [hz0, codingMap_apply, zpow_zero, codingBit_eq_false_iff]
      intro hA
      obtain ⟨m, hm5, hblock⟩ := Set.mem_iUnion₂.mp hA
      obtain ⟨j, hj, hcyl⟩ := mem_odometerBlock_iff.mp hblock
      have hmod := PiNat.binaryPrefixVal_odometer_iterate_mod m j ((odometerMap.symm^[j]) allOne)
      rw [odometerMap_iterate_symm_iterate] at hmod
      have h0 : PiNat.binaryPrefixVal m ((odometerMap.symm^[j]) allOne) = 0 := by
        rw [PiNat.binaryPrefixVal_def]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hbit := mem_zeroCyl_iff.mp hcyl r (Finset.mem_range.mp hr)
        change (odometerMap.symm^[j]) allOne r = false at hbit
        rw [hbit]; simp
      rw [h0, zero_add, hbin_allOne] at hmod
      change (2 ^ m - 1) % 2 ^ m = j % 2 ^ m at hmod
      rw [Nat.mod_eq_of_lt (by omega : 2 ^ m - 1 < 2 ^ m),
        Nat.mod_eq_of_lt (lt_trans hj Nat.lt_two_pow_self)] at hmod
      have hm2 : m + 2 ≤ 2 ^ m := by
        have := Nat.lt_two_pow_self (n := m)
        omega
      omega
    · refine ⟨allBeta, allBeta_mem_subshiftY, fun i hi ↦ ?_⟩
      rw [abs_lt] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp [allBeta_apply, hz0]
  omega

theorem distIndexSubshiftY_eq_zero_iff {z : FullShiftSpace} :
    distIndexSubshiftY z = 0 ↔ z ∈ subshiftY.carrier := by
  refine ⟨fun h0 ↦ ?_, distIndexSubshiftY_eq_zero_of_mem⟩
  by_contra hz
  have h2 := two_le_distIndexSubshiftY_of_not_mem hz
  omega

theorem distIndexSubshiftY_le_of_not_mem_subshiftLanguage {z : FullShiftSpace} {L : ℕ}
    (hL : (fun i : Fin L ↦ z (i.1 : ℤ)) ∉ subshiftLanguage L) :
    distIndexSubshiftY z ≤ L := by
  classical
  have hno : ¬∃ y ∈ subshiftY.carrier, ∀ i : ℤ, |i| < (L : ℤ) → y i = z i := by
    rintro ⟨y, hyY, hy_eq⟩
    apply hL
    rw [mem_subshiftLanguage_iff]
    refine ⟨y, hyY, fun i ↦ hy_eq (i.1 : ℤ) ?_⟩
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_lt.mpr i.2
  have hex : ∃ k : ℕ, ¬∃ y ∈ subshiftY.carrier, ∀ i : ℤ, |i| < (k : ℤ) → y i = z i := ⟨L, hno⟩
  dsimp only [distIndexSubshiftY]
  split_ifs
  exact Nat.find_min' hex hno

theorem distIndexSubshiftY_eq_of_mem_symmCyl {z z' : FullShiftSpace}
    (hz : z ∉ subshiftY.carrier) (hz' : z' ∈ symmCyl (distIndexSubshiftY z) z) :
    distIndexSubshiftY z' = distIndexSubshiftY z := by
  classical
  set k := distIndexSubshiftY z
  have hex : ∃ m : ℕ, ¬∃ y ∈ subshiftY.carrier, ∀ i : ℤ, |i| < (m : ℤ) → y i = z i := by
    by_contra hno
    have hnot : ¬∃ m : ℕ, ¬∃ y ∈ subshiftY.carrier, ∀ i : ℤ, |i| < (m : ℤ) → y i = z i := hno
    have hk0 : k = 0 := by
      dsimp only [k, distIndexSubshiftY]
      split_ifs
      rfl
    exact absurd (distIndexSubshiftY_eq_zero_iff.mp hk0) hz
  have hk_def : Nat.find hex = k := by
    dsimp only [k, distIndexSubshiftY]
    split_ifs
    rfl
  have hequiv : ∀ m ≤ k,
      (∃ y ∈ subshiftY.carrier, ∀ i : ℤ, |i| < (m : ℤ) → y i = z' i) ↔
      (∃ y ∈ subshiftY.carrier, ∀ i : ℤ, |i| < (m : ℤ) → y i = z i) := by
    intro m hm
    refine exists_congr fun y ↦ and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ ?_
    rw [hz' i (by omega)]
  have hno_k : ¬∃ y ∈ subshiftY.carrier, ∀ i : ℤ, |i| < (k : ℤ) → y i = z' i := by
    rw [hequiv k le_rfl, ← hk_def]
    exact Nat.find_spec hex
  have hex' : ∃ m : ℕ, ¬∃ y ∈ subshiftY.carrier, ∀ i : ℤ, |i| < (m : ℤ) → y i = z' i := ⟨k, hno_k⟩
  dsimp only [distIndexSubshiftY]
  split_ifs
  have hfind_le : Nat.find hex' ≤ k := Nat.find_min' hex' hno_k
  refine le_antisymm hfind_le ?_
  by_contra hlt
  have hfind_lt : Nat.find hex' < k := not_le.mp hlt
  have hfind_ex : ∃ y ∈ subshiftY.carrier,
      ∀ i : ℤ, |i| < (Nat.find hex' : ℤ) → y i = z i := by
    by_contra hno'
    exact Nat.find_min hex (hk_def.symm ▸ hfind_lt) hno'
  have hspec' := Nat.find_spec hex'
  rw [hequiv (Nat.find hex') hfind_le] at hspec'
  exact hspec' hfind_ex

theorem le_distIndexSubshiftY_of_mem_symmCyl_of_mem {y z' : FullShiftSpace}
    (hy : y ∈ subshiftY.carrier) {M : ℕ} (hz' : z' ∈ symmCyl M y)
    (hz'_not : z' ∉ subshiftY.carrier) :
    M + 1 ≤ distIndexSubshiftY z' := by
  classical
  have hex' : ∃ k : ℕ, ¬∃ w ∈ subshiftY.carrier, ∀ i : ℤ, |i| < (k : ℤ) → w i = z' i := by
    by_contra hno
    have hnot : ¬∃ k : ℕ, ¬∃ w ∈ subshiftY.carrier, ∀ i : ℤ, |i| < (k : ℤ) → w i = z' i := hno
    have h0 : distIndexSubshiftY z' = 0 := by
      dsimp only [distIndexSubshiftY]
      split_ifs
      rfl
    exact hz'_not (distIndexSubshiftY_eq_zero_iff.mp h0)
  dsimp only [distIndexSubshiftY]
  split_ifs
  by_contra hlt
  have hfind_lt : Nat.find hex' < M + 1 := not_le.mp hlt
  apply Nat.find_spec hex'
  refine ⟨y, hy, fun i hi ↦ ?_⟩
  rw [abs_lt] at hi
  exact (hz' i (by rw [abs_lt]; omega)).symm

/-- The distance-penalizing potential $\psi_1 : Z \to \mathbb{R}$, equal to $0$ on $Y$ and
$-12 / \sqrt{n}$ when $\mathrm{dist}(z, Y) = 2^{-n}$ ($n = \mathrm{distIndexSubshiftY}(z) - 1$). -/
noncomputable def potentialPsi1 (z : FullShiftSpace) : ℝ := by
  classical
  exact if z ∈ subshiftY.carrier then 0
  else -12 / Real.sqrt ((distIndexSubshiftY z - 1 : ℕ) : ℝ)

theorem potentialPsi1_def (z : FullShiftSpace) :
    potentialPsi1 z = by
      classical
      exact if z ∈ subshiftY.carrier then 0
      else -12 / Real.sqrt ((distIndexSubshiftY z - 1 : ℕ) : ℝ) := rfl

theorem potentialPsi1_eq_zero_of_mem {z : FullShiftSpace} (hz : z ∈ subshiftY.carrier) :
    potentialPsi1 z = 0 := by
  classical
  unfold potentialPsi1
  split_ifs
  rfl

theorem potentialPsi1_nonpos (z : FullShiftSpace) : potentialPsi1 z ≤ 0 := by
  classical
  unfold potentialPsi1
  split_ifs
  · exact le_rfl
  · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem potentialPsi1_le_of_not_mem_subshiftLanguage {z : FullShiftSpace} {L : ℕ}
    (hL : (fun i : Fin L ↦ z (i.1 : ℤ)) ∉ subshiftLanguage L) :
    1 ≤ L ∧ potentialPsi1 z ≤ -12 / Real.sqrt (L : ℝ) := by
  classical
  have hz_not : z ∉ subshiftY.carrier := fun hzY ↦
    hL (mem_subshiftLanguage_iff.mpr ⟨z, hzY, fun _ ↦ rfl⟩)
  have hk2 := two_le_distIndexSubshiftY_of_not_mem hz_not
  have hkL := distIndexSubshiftY_le_of_not_mem_subshiftLanguage hL
  refine ⟨by omega, ?_⟩
  unfold potentialPsi1
  split_ifs
  have hsub_pos : (0 : ℝ) < ((distIndexSubshiftY z - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt ((distIndexSubshiftY z - 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr hsub_pos
  have hsqrt_le : Real.sqrt ((distIndexSubshiftY z - 1 : ℕ) : ℝ) ≤ Real.sqrt (L : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (by omega : distIndexSubshiftY z - 1 ≤ L))
  rw [div_le_div_iff₀ hsqrt_pos (lt_of_lt_of_le hsqrt_pos hsqrt_le)]
  nlinarith

theorem continuous_potentialPsi1 : Continuous potentialPsi1 := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  by_cases hzY : z ∈ subshiftY.carrier
  · obtain ⟨M_raw, hM_raw⟩ := exists_nat_ge ((12 / ε) ^ 2 + 1)
    let M := max M_raw 1
    have hM_ge1 : 1 ≤ M := le_max_right M_raw 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_gt : 12 / ε < Real.sqrt (M : ℝ) := by
      have h1 : (12 / ε) ^ 2 < (M : ℝ) := by
        have := le_trans hM_raw (Nat.cast_le.mpr (le_max_left M_raw 1))
        linarith
      have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    refine Filter.eventually_of_mem
      ((isClopen_symmCyl M z).isOpen.mem_nhds (mem_symmCyl_iff.mpr fun _ _ ↦ rfl))
      fun z' hz'_cyl ↦ ?_
    rw [potentialPsi1_eq_zero_of_mem hzY, Real.dist_eq, sub_zero]
    by_cases hz'Y : z' ∈ subshiftY.carrier
    · simp [potentialPsi1_eq_zero_of_mem hz'Y, hε]
    · have hk_ge := le_distIndexSubshiftY_of_mem_symmCyl_of_mem hzY hz'_cyl hz'Y
      classical
      unfold potentialPsi1
      split_ifs
      have hsub_ge : (M : ℝ) ≤ ((distIndexSubshiftY z' - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : M ≤ distIndexSubshiftY z' - 1)
      have hsqrt_ge : Real.sqrt (M : ℝ) ≤ Real.sqrt ((distIndexSubshiftY z' - 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt hsub_ge
      have hsqrt_pos' : 0 < Real.sqrt ((distIndexSubshiftY z' - 1 : ℕ) : ℝ) :=
        lt_of_lt_of_le (Real.sqrt_pos.mpr hM_pos) hsqrt_ge
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num) hsqrt_pos'.le),
        neg_div, neg_neg, div_lt_iff₀ hsqrt_pos']
      have hmul := (div_lt_iff₀ hε).mp hsqrt_gt
      nlinarith
  · refine Filter.eventually_of_mem
      ((isClopen_symmCyl (distIndexSubshiftY z) z).isOpen.mem_nhds
        (mem_symmCyl_iff.mpr fun _ _ ↦ rfl))
      fun z' hz'_cyl ↦ ?_
    have hk_eq := distIndexSubshiftY_eq_of_mem_symmCyl hzY hz'_cyl
    have hz'Y : z' ∉ subshiftY.carrier := by
      rw [← distIndexSubshiftY_eq_zero_iff, hk_eq]
      exact distIndexSubshiftY_eq_zero_iff.not.mpr hzY
    have hval : potentialPsi1 z' = potentialPsi1 z := by
      classical
      unfold potentialPsi1
      split_ifs
      rw [hk_eq]
    rw [hval, dist_self]
    exact hε

/-- The continuous potential $\psi = \psi_0 + \psi_1 : Z \to \mathbb{R}$ constructed in
Section 5 (`\label{pot}`). -/
noncomputable def potentialPsi (z : FullShiftSpace) : ℝ :=
  potentialPsi0 z + potentialPsi1 z

theorem potentialPsi_def (z : FullShiftSpace) :
    potentialPsi z = potentialPsi0 z + potentialPsi1 z := rfl

theorem continuous_potentialPsi : Continuous potentialPsi :=
  continuous_potentialPsi0.add continuous_potentialPsi1

theorem integral_potentialPsi_pushforwardMeasure :
    ∫ z, potentialPsi z ∂pushforwardMeasure =
      -2 * pushforwardMeasure.real (wordCyl [true]) := by
  have hae : potentialPsi =ᵐ[pushforwardMeasure] potentialPsi0 := by
    have hmem : ∀ᵐ z ∂pushforwardMeasure, z ∈ subshiftY.carrier := by
      rw [ae_iff]
      change pushforwardMeasure subshiftY.carrierᶜ = 0
      rw [measure_compl subshiftY.isClosed.measurableSet (measure_ne_top _ _),
        pushforwardMeasure_subshiftY, measure_univ, tsub_self]
    filter_upwards [hmem] with z hz
    simp [potentialPsi, potentialPsi1_eq_zero_of_mem hz]
  rw [integral_congr_ae hae]
  have h0 : potentialPsi0 = (wordCyl [true]).indicator (fun _ ↦ (-2 : ℝ)) := by
    ext z
    simp only [potentialPsi0, Set.indicator, mem_wordCyl_iff, List.length_singleton,
      Nat.lt_one_iff]
    by_cases hz0 : z 0 <;> simp [hz0]
  rw [h0, integral_indicator_const (-2 : ℝ) (measurableSet_wordCyl [true]), smul_eq_mul, mul_comm]

/-! ### 2. Lemma 5.2 (`\label{exist2}`): upper bound on `S_d ψ₀(y)` for `y ∈ Φ(X)` -/

private lemma odometerApprox_measure_diff_le {K : ℕ} (hK5 : 5 ≤ K) :
    odometerMeasure.real odometerTarget - odometerMeasure.real (odometerApprox K) ≤
      (1 : ℝ) / 2 ^ K := by
  have hmeas_shell : ∀ m : ℕ, MeasurableSet (odometerShell m) := fun m ↦ by
    rw [odometerShell_def]
    split_ifs
    · exact MeasurableSet.empty
    · exact (isClopen_odometerBlock 5).isOpen.measurableSet
    · exact (isClopen_odometerBlock m).isOpen.measurableSet.diff
        (isClopen_odometerApprox (m - 1)).isOpen.measurableSet
  have hsub : odometerApprox K ⊆ odometerTarget := odometerApprox_subset_odometerTarget K
  have hmeas_AK : MeasurableSet (odometerApprox K) :=
    (isClopen_odometerApprox K).isOpen.measurableSet
  have hsdiff_meas : odometerMeasure (odometerTarget \ odometerApprox K) =
      odometerMeasure odometerTarget - odometerMeasure (odometerApprox K) :=
    measure_sdiff hsub hmeas_AK.nullMeasurableSet (measure_ne_top _ _)
  have hsdiff_sub : odometerTarget \ odometerApprox K ⊆
      ⋃ k : ℕ, odometerShell (max 5 (K + 1) + k) := by
    intro x ⟨hxA, hxAK⟩
    rw [odometerTarget_eq_iUnion_odometerShell] at hxA
    obtain ⟨m, hm5, hxm⟩ := Set.mem_iUnion₂.mp hxA
    have hm_gt : K < m := by
      by_contra hle
      apply hxAK
      rw [odometerApprox_eq_biUnion_odometerShell]
      exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm5, by omega⟩, hxm⟩
    refine Set.mem_iUnion.mpr ⟨m - max 5 (K + 1), ?_⟩
    rwa [show max 5 (K + 1) + (m - max 5 (K + 1)) = m by omega]
  have htail_le : odometerMeasure (⋃ k : ℕ, odometerShell (max 5 (K + 1) + k)) ≤
      ((2 : ℝ≥0∞) ^ K)⁻¹ := by
    let M₀ := max 5 (K + 1)
    have hsum_le : odometerMeasure (⋃ k : ℕ, odometerShell (M₀ + k)) ≤
        ∑' k : ℕ, odometerMeasure (odometerShell (M₀ + k)) :=
      measure_iUnion_le _
    have hterm : ∀ k : ℕ, odometerMeasure (odometerShell (M₀ + k)) ≤
        ((2 : ℝ≥0∞) ^ (K + 1))⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ k := by
      intro k
      have hge6 : 6 ≤ M₀ + k := by dsimp only [M₀]; omega
      rw [odometerMeasure_odometerShell_of_six_le hge6]
      have hbit : (shellBit (M₀ + k) : ℝ≥0∞) ≤ 1 := by
        exact_mod_cast shellBit_le_one (M₀ + k)
      have hpow : (2 : ℝ≥0∞) ^ (K + 1 + k) ≤ (2 : ℝ≥0∞) ^ (M₀ + k) :=
        pow_le_pow_right₀ (by norm_num) (by dsimp only [M₀]; omega)
      calc (shellBit (M₀ + k) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (M₀ + k))⁻¹
          ≤ 1 * ((2 : ℝ≥0∞) ^ (M₀ + k))⁻¹ :=
            mul_le_mul_of_nonneg_right hbit zero_le
        _ ≤ ((2 : ℝ≥0∞) ^ (K + 1 + k))⁻¹ := by
            rw [one_mul]; exact ENNReal.inv_le_inv.mpr hpow
        _ = ((2 : ℝ≥0∞) ^ (K + 1))⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ k := by
            rw [pow_add, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
            congr 1
            exact ENNReal.inv_pow
    calc odometerMeasure (⋃ k : ℕ, odometerShell (M₀ + k))
        ≤ ∑' k : ℕ, odometerMeasure (odometerShell (M₀ + k)) := hsum_le
      _ ≤ ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (K + 1))⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ k :=
          tsum_le_tsum hterm
      _ = ((2 : ℝ≥0∞) ^ (K + 1))⁻¹ * ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k := ENNReal.tsum_mul_left
      _ = ((2 : ℝ≥0∞) ^ (K + 1))⁻¹ * 2 := by
          congr 1
          rw [ENNReal.tsum_geometric]
          have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by norm_num
          rw [hsub, inv_inv]
      _ = ((2 : ℝ≥0∞) ^ K)⁻¹ := by
          rw [pow_succ, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by norm_num)),
            mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have hreal_diff : odometerMeasure.real odometerTarget - odometerMeasure.real (odometerApprox K) =
      odometerMeasure.real (odometerTarget \ odometerApprox K) := by
    dsimp only [Measure.real]
    rw [hsdiff_meas, ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _)]
  rw [hreal_diff]
  have hmono := ENNReal.toReal_mono (by finiteness)
    ((measure_mono hsdiff_sub).trans htail_le)
  have hval : (((2 : ℝ≥0∞) ^ K)⁻¹).toReal = (1 : ℝ) / 2 ^ K := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_pow]; norm_num
  rwa [hval] at hmono

/-- **Lemma 5.3 (`\label{exist2}`)**: For every $d \ge 1$ and $y \in \Phi(X)$,
$$S_d\psi_0(y) \le -2\mu([\beta]_Z)d + 4 + 2\log_2 d.$$ -/
theorem birkhoffSum_potentialPsi0_le {d : ℕ} (hd : 1 ≤ d) {y : FullShiftSpace}
    (hy : y ∈ Set.range codingMap) :
    birkhoffSum fullShiftMap potentialPsi0 d y ≤
      -2 * pushforwardMeasure.real (wordCyl [true]) * (d : ℝ) + 4 + 2 * Real.logb 2 (d : ℝ) := by
  classical
  rcases hy with ⟨x, rfl⟩
  have hmu_eq : pushforwardMeasure.real (wordCyl [true]) = odometerMeasure.real odometerTarget := by
    have hpre : codingMap ⁻¹' wordCyl [true] = odometerTarget := by
      ext x₀
      simp only [Set.mem_preimage, mem_wordCyl_iff, List.length_singleton, Nat.lt_one_iff]
      refine ⟨fun h ↦ ?_, fun hx i hi ↦ ?_⟩
      · have h0 := h 0 rfl
        rw [codingMap_apply, Int.ofNat_zero, zpow_zero] at h0
        exact codingBit_eq_true_iff.mp h0
      · have hi0 : i = 0 := by omega
        subst hi0
        rw [codingMap_apply, Int.ofNat_zero, zpow_zero]
        exact codingBit_eq_true_iff.mpr hx
    dsimp only [Measure.real]
    rw [pushforwardMeasure_def,
      Measure.map_apply measurable_codingMap (measurableSet_wordCyl [true]), hpre]
  rw [hmu_eq, birkhoffSum_potentialPsi0_eq_neg_two_mul_card]
  have hcard_eq :
      ((Finset.range d).filter fun i : ℕ ↦ codingMap x (i : ℤ) = true).card =
        ((Finset.range d).filter fun i : ℕ ↦ (odometerMap^[i]) x ∈ odometerTarget).card := by
    congr 1
  rw [hcard_eq]
  have hmu_ub : odometerMeasure.real odometerTarget ≤ 6 / 32 := odometerTarget_measure_bounds.2
  by_cases hd32 : d < 32
  · have hlog_ge : (0 : ℝ) ≤ 2 * Real.logb 2 (d : ℝ) := by
      have : 0 ≤ Real.logb 2 (d : ℝ) :=
        Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hd)
      linarith
    have hlin : (0 : ℝ) ≤ -2 * odometerMeasure.real odometerTarget * (d : ℝ) + 4 +
        2 * Real.logb 2 (d : ℝ) := by
      by_cases hd10 : d ≤ 10
      · have hd10' : (d : ℝ) ≤ 10 := by exact_mod_cast hd10
        have hprod : odometerMeasure.real odometerTarget * (d : ℝ) ≤ (6 / 32) * 10 :=
          mul_le_mul hmu_ub hd10' (Nat.cast_nonneg d) (by norm_num)
        have hneg : -2 * (odometerMeasure.real odometerTarget * (d : ℝ)) =
            -2 * odometerMeasure.real odometerTarget * (d : ℝ) := by ring
        linarith
      · by_cases hd16 : d < 16
        · have hd15 : (d : ℝ) ≤ 15 := by exact_mod_cast (by omega : d ≤ 15)
          have hprod : odometerMeasure.real odometerTarget * (d : ℝ) ≤ (6 / 32) * 15 :=
            mul_le_mul hmu_ub hd15 (Nat.cast_nonneg d) (by norm_num)
          have hlog3 : (3 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
            have hle : Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) ≤ Real.logb 2 (d : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity)
                (by exact_mod_cast (by omega : 2 ^ 3 ≤ d))
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hle
            norm_num at hle
            exact hle
          have hneg : -2 * (odometerMeasure.real odometerTarget * (d : ℝ)) =
              -2 * odometerMeasure.real odometerTarget * (d : ℝ) := by ring
          linarith
        · have hlog4 : (4 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
            have hle : Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) ≤ Real.logb 2 (d : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity)
                (by exact_mod_cast (by omega : 2 ^ 4 ≤ d))
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hle
            norm_num at hle
            exact hle
          have hd31 : (d : ℝ) ≤ 31 := by exact_mod_cast (by omega : d ≤ 31)
          have hprod : odometerMeasure.real odometerTarget * (d : ℝ) ≤ (6 / 32) * 31 :=
            mul_le_mul hmu_ub hd31 (Nat.cast_nonneg d) (by norm_num)
          have hneg : -2 * (odometerMeasure.real odometerTarget * (d : ℝ)) =
              -2 * odometerMeasure.real odometerTarget * (d : ℝ) := by ring
          linarith
    have hnonpos :
        -2 * (((Finset.range d).filter fun i : ℕ ↦ (odometerMap^[i]) x ∈ odometerTarget).card : ℝ) ≤
          0 := by
      have hcard_nn : (0 : ℝ) ≤
          (((Finset.range d).filter fun i : ℕ ↦ (odometerMap^[i]) x ∈ odometerTarget).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
    linarith
  by_cases hd64 : d < 64
  · have h5_sub : (Finset.range d).filter (fun i : ℕ ↦ (odometerMap^[i]) x ∈ odometerShell 5) ⊆
        (Finset.range d).filter (fun i : ℕ ↦ (odometerMap^[i]) x ∈ odometerTarget) := by
      intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      rw [odometerTarget_eq_iUnion_odometerShell]
      exact Set.mem_iUnion₂.mpr ⟨5, le_rfl, hi.2⟩
    have h5_ge :
        5 ≤ ((Finset.range d).filter fun i : ℕ ↦ (odometerMap^[i]) x ∈ odometerTarget).card := by
      calc 5 = 5 * (d / 32) := by omega
        _ ≤ ((Finset.range d).filter fun i : ℕ ↦ (odometerMap^[i]) x ∈ odometerShell 5).card :=
            card_filter_iterate_mem_odometerShell_five_ge x d
        _ ≤ ((Finset.range d).filter fun i : ℕ ↦ (odometerMap^[i]) x ∈ odometerTarget).card :=
            Finset.card_le_card h5_sub
    have hlog5 : (5 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
      have hle : Real.logb 2 ((2 : ℝ) ^ (5 : ℕ)) ≤ Real.logb 2 (d : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (by exact_mod_cast (by omega : 2 ^ 5 ≤ d))
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hle
      norm_num at hle
      exact hle
    have hcard_r : (5 : ℝ) ≤
        (((Finset.range d).filter fun i : ℕ ↦ (odometerMap^[i]) x ∈ odometerTarget).card : ℝ) := by
      exact_mod_cast h5_ge
    have hd63 : (d : ℝ) ≤ 63 := by exact_mod_cast (by omega : d ≤ 63)
    have hprod : odometerMeasure.real odometerTarget * (d : ℝ) ≤ (6 / 32) * 63 :=
      mul_le_mul hmu_ub hd63 (Nat.cast_nonneg d) (by norm_num)
    have hneg : -2 * (odometerMeasure.real odometerTarget * (d : ℝ)) =
        -2 * odometerMeasure.real odometerTarget * (d : ℝ) := by ring
    linarith
  -- Main case: d ≥ 64
  have hd_ge64 : 64 ≤ d := by omega
  let K : ℕ := Nat.log 2 d
  have hK_ge6 : 6 ≤ K := by
    have : Nat.log 2 (2 ^ 6) ≤ Nat.log 2 d := Nat.log_mono_right hd_ge64
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
  have h2K_le : 2 ^ K ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hd_lt_2K1 : d < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hlogK : (K : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    have hle : Real.logb 2 ((2 : ℝ) ^ K) ≤ Real.logb 2 (d : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h2K_le)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hle
    exact hle
  let hitSet := (Finset.range d).filter fun i : ℕ ↦ (odometerMap^[i]) x ∈ odometerTarget
  let shellHit (m : ℕ) := (Finset.range d).filter fun i : ℕ ↦ (odometerMap^[i]) x ∈ odometerShell m
  have hshell_sub : ∀ m ∈ Finset.Icc 5 K, shellHit m ⊆ hitSet := by
    intro m hm i hi
    simp only [shellHit, hitSet, Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    rw [odometerTarget_eq_iUnion_odometerShell]
    exact Set.mem_iUnion₂.mpr ⟨m, (Finset.mem_Icc.mp hm).1, hi.2⟩
  have hshell_disj : (Finset.Icc 5 K : Set ℕ).PairwiseDisjoint shellHit := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [shellHit, Finset.mem_filter] at hi₁ hi₂
    exact Set.disjoint_left.mp (pairwiseDisjoint_odometerShell hne) hi₁.2 hi₂.2
  have hsum_card : ∑ m ∈ Finset.Icc 5 K, (shellHit m).card ≤ hitSet.card := by
    rw [← Finset.card_biUnion hshell_disj]
    refine Finset.card_le_card fun i hi ↦ ?_
    obtain ⟨m, hm, him⟩ := Finset.mem_biUnion.mp hi
    exact hshell_sub m hm him
  have hIcc_split : Finset.Icc 5 K = insert 5 (Finset.Icc 6 K) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h5_not_mem : (5 : ℕ) ∉ Finset.Icc 6 K := by simp
  rw [hIcc_split, Finset.sum_insert h5_not_mem] at hsum_card
  have hcard5_r : (d : ℝ) * (5 / 32) - 5 ≤ ((shellHit 5).card : ℝ) := by
    have hnat : 5 * (d / 32) ≤ (shellHit 5).card :=
      card_filter_iterate_mem_odometerShell_five_ge x d
    have hnat_r : (5 : ℝ) * ((d / 32 : ℕ) : ℝ) ≤ ((shellHit 5).card : ℝ) := by exact_mod_cast hnat
    have hdiv_gt : (d : ℝ) / 32 - 1 ≤ ((d / 32 : ℕ) : ℝ) := by
      have hmod := Nat.div_add_mod d 32
      have hmod_nat : d % 32 < 32 := Nat.mod_lt d (by norm_num)
      have hmod_lt : ((d % 32 : ℕ) : ℝ) < 32 := by exact_mod_cast hmod_nat
      have hmod_r : (32 : ℝ) * ((d / 32 : ℕ) : ℝ) + ((d % 32 : ℕ) : ℝ) = (d : ℝ) := by
        exact_mod_cast hmod
      linarith
    linarith
  have hcardm_r : ∀ m ∈ Finset.Icc 6 K,
      (d : ℝ) * ((shellBit m : ℝ) / 2 ^ m) - (shellBit m : ℝ) ≤ ((shellHit m).card : ℝ) := by
    intro m hm
    have hm6 : 6 ≤ m := (Finset.mem_Icc.mp hm).1
    have hnat : (d / 2 ^ m) * shellBit m ≤ (shellHit m).card :=
      card_filter_iterate_mem_odometerShell_ge hm6 x d
    have hnat_r : ((d / 2 ^ m : ℕ) : ℝ) * (shellBit m : ℝ) ≤ ((shellHit m).card : ℝ) := by
      exact_mod_cast hnat
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hdiv_gt : (d : ℝ) / (2 : ℝ) ^ m - 1 ≤ ((d / 2 ^ m : ℕ) : ℝ) := by
      have hmod := Nat.div_add_mod d (2 ^ m)
      have hmod_nat : d % 2 ^ m < 2 ^ m := Nat.mod_lt d (Nat.two_pow_pos m)
      have hmod_lt : ((d % 2 ^ m : ℕ) : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hmod_nat
      have hmod_r : (2 : ℝ) ^ m * ((d / 2 ^ m : ℕ) : ℝ) + ((d % 2 ^ m : ℕ) : ℝ) = (d : ℝ) := by
        exact_mod_cast hmod
      rw [sub_le_iff_le_add, div_le_iff₀ h2m_pos]
      linarith
    have hbit_nonneg : (0 : ℝ) ≤ (shellBit m : ℝ) := Nat.cast_nonneg _
    calc (d : ℝ) * ((shellBit m : ℝ) / 2 ^ m) - (shellBit m : ℝ)
        = ((d : ℝ) / 2 ^ m - 1) * (shellBit m : ℝ) := by ring
      _ ≤ ((d / 2 ^ m : ℕ) : ℝ) * (shellBit m : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv_gt hbit_nonneg
      _ ≤ ((shellHit m).card : ℝ) := hnat_r
  have hAK_meas : odometerMeasure.real (odometerApprox K) =
      5 / 32 + ∑ m ∈ Finset.Icc 6 K, (shellBit m : ℝ) / 2 ^ m := by
    have hmeas_shell : ∀ m : ℕ, MeasurableSet (odometerShell m) := fun m ↦ by
      rw [odometerShell_def]
      split_ifs
      · exact MeasurableSet.empty
      · exact (isClopen_odometerBlock 5).isOpen.measurableSet
      · exact (isClopen_odometerBlock m).isOpen.measurableSet.diff
          (isClopen_odometerApprox (m - 1)).isOpen.measurableSet
    rw [odometerApprox_eq_biUnion_odometerShell, Measure.real,
      measure_biUnion_finset (fun m₁ _ m₂ _ hne ↦ pairwiseDisjoint_odometerShell hne)
        (fun m _ ↦ hmeas_shell m),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
      hIcc_split, Finset.sum_insert h5_not_mem]
    congr 1
    · rw [odometerMeasure_odometerShell_five]; norm_num
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [odometerMeasure_odometerShell_of_six_le (Finset.mem_Icc.mp hm).1,
        ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow]
      norm_num [div_eq_mul_inv]
  have hbits_sum_le : 5 + ∑ m ∈ Finset.Icc 6 K, (shellBit m : ℝ) ≤ (K : ℝ) := by
    have h1 : ∑ m ∈ Finset.Icc 6 K, (shellBit m : ℝ) ≤ ∑ _ ∈ Finset.Icc 6 K, (1 : ℝ) :=
      Finset.sum_le_sum fun m _ ↦ by exact_mod_cast shellBit_le_one m
    rw [Finset.sum_const, Nat.card_Icc, _root_.nsmul_eq_mul, mul_one] at h1
    have hcast : ((K + 1 - 6 : ℕ) : ℝ) = (K : ℝ) - 5 := by
      have : K + 1 - 6 + 5 = K := by omega
      have h_r : ((K + 1 - 6 : ℕ) : ℝ) + 5 = (K : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hit_r : (d : ℝ) * odometerMeasure.real (odometerApprox K) - (K : ℝ) ≤ (hitSet.card : ℝ) := by
    have hsum_r : ((shellHit 5).card : ℝ) + ∑ m ∈ Finset.Icc 6 K, ((shellHit m).card : ℝ) ≤
        (hitSet.card : ℝ) := by
      exact_mod_cast hsum_card
    have hsum_m := Finset.sum_le_sum hcardm_r
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_m
    rw [hAK_meas]
    linarith
  have htail_2d : odometerMeasure.real odometerTarget - 2 / (d : ℝ) ≤
      odometerMeasure.real (odometerApprox K) := by
    have hdiff := odometerApprox_measure_diff_le (by omega : 5 ≤ K)
    have h2K : (1 : ℝ) / 2 ^ K ≤ 2 / (d : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      rw [div_le_div_iff₀ h2K_pos hd_pos, one_mul]
      have hpow : (d : ℝ) ≤ 2 * (2 : ℝ) ^ K := by
        have : d ≤ 2 * 2 ^ K := by rw [← pow_succ']; exact le_of_lt hd_lt_2K1
        exact_mod_cast this
      linarith
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hit_final : odometerMeasure.real odometerTarget * (d : ℝ) - 2 - Real.logb 2 (d : ℝ) ≤
      (hitSet.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left htail_2d hd_pos.le
    have hcancel : (d : ℝ) * (odometerMeasure.real odometerTarget - 2 / (d : ℝ)) =
        odometerMeasure.real odometerTarget * (d : ℝ) - 2 := by
      field_simp [hd_pos.ne']
    linarith
  linarith

/-! ### 3. Lemma 5.3 (`\label{exists3}`): decomposed partition sum bound -/

private lemma exp_piece_le_exp_neg_two_sqrt {m : ℕ} (hm : 1 ≤ m) :
    2 * ((m : ℝ) + 1) ^ 3 *
      Real.exp (4 + 2 * Real.logb 2 (m : ℝ) - 12 * Real.sqrt (m : ℝ)) ≤
        Real.exp (-2 * Real.sqrt (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    have hhalf := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≠ 1)
    have h1_2 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [h1_2, Real.log_inv] at hhalf
    norm_num at hhalf
    exact hhalf
  have hlog2_lt : Real.log 2 < 3 / 4 := by
    have he : (27 : ℝ) / 10 ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
      norm_num at this
      linarith
    have he3 : (16 : ℝ) < Real.exp 3 := by
      have hpow : ((27 : ℝ) / 10) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith
    have hlog := Real.log_lt_log (by norm_num) he3
    rw [Real.log_exp, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow] at hlog
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4] at hlog
    linarith
  have hlog_poly : Real.log (2 * ((m : ℝ) + 1) ^ 3) ≤ 3 + 3 * Real.log (m : ℝ) := by
    have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
    have hle : 2 * ((m : ℝ) + 1) ^ 3 ≤ 16 * (m : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hm1_le 3
      linarith
    calc Real.log (2 * ((m : ℝ) + 1) ^ 3)
        ≤ Real.log (16 * (m : ℝ) ^ 3) := Real.log_le_log (by positivity) hle
      _ = 4 * Real.log 2 + 3 * Real.log (m : ℝ) := by
          rw [Real.log_mul (by norm_num) (by positivity),
            show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
          push_cast; ring
      _ ≤ 3 + 3 * Real.log (m : ℝ) := by linarith
  have hlogb_le : 2 * Real.logb 2 (m : ℝ) ≤ 4 * Real.log (m : ℝ) := by
    rw [Real.logb]
    have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < Real.log 2)]
    nlinarith
  have hkey : 7 + 7 * Real.log (m : ℝ) ≤ 10 * Real.sqrt (m : ℝ) := by
    by_cases hm3 : m ≤ 3
    · have hlogm : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) - 2 := by
        have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
        have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        have h2 : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
          conv_lhs => rw [← hsq]
          rw [Real.log_pow]; push_cast; ring
        linarith
      have hsqrt3 : Real.sqrt (m : ℝ) ≤ 7 / 4 := by
        have hle : (m : ℝ) ≤ (7 / 4) ^ 2 := by
          have : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
          linarith
        have := Real.sqrt_le_sqrt hle
        rwa [Real.sqrt_sq (by norm_num)] at this
      linarith
    by_cases hm4 : m = 4
    · subst hm4
      rw [show ((4 : ℕ) : ℝ) = 4 by norm_num]
      have hlog4 : Real.log (4 : ℝ) < 3 / 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; linarith
      have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    by_cases hm5 : m = 5
    · subst hm5
      rw [show ((5 : ℕ) : ℝ) = 5 by norm_num]
      have hlog5 : Real.log (5 : ℝ) < 2 := by
        have he2 : (5 : ℝ) < Real.exp 2 := by
          have he1 : (27 : ℝ) / 10 ≤ Real.exp 1 := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
            norm_num at this; linarith
          have hsq : ((27 : ℝ) / 10) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
          rw [← Real.exp_nat_mul] at hsq
          norm_num at hsq; linarith
        have := Real.log_lt_log (by norm_num) he2
        rwa [Real.log_exp] at this
      have hsqrt5 : (11 : ℝ) / 5 ≤ Real.sqrt (5 : ℝ) := by
        have := Real.sqrt_le_sqrt (by norm_num : ((11 / 5 : ℝ) ^ 2) ≤ (5 : ℝ))
        rwa [Real.sqrt_sq (by norm_num)] at this
      linarith
    have hm6 : 6 ≤ m := by omega
    have hlogm : Real.log (m : ℝ) ≤ Real.sqrt (m : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt (m : ℝ) / 2)
      have hsplit : Real.log (Real.sqrt (m : ℝ)) =
          Real.log 2 + Real.log (Real.sqrt (m : ℝ) / 2) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        ring_nf
      have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
      have h2 : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]; push_cast; ring
      linarith
    have hsqrt6 : (7 : ℝ) / 3 ≤ Real.sqrt (m : ℝ) := by
      have hle : ((7 / 3 : ℝ) ^ 2) ≤ (m : ℝ) := by
        have : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
        linarith
      have := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq (by norm_num)] at this
    linarith
  rw [← Real.exp_log (by positivity : 0 < 2 * ((m : ℝ) + 1) ^ 3), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  linarith

private lemma sum_Icc_exp_neg_two_sqrt_le_half (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, Real.exp (-2 * Real.sqrt (m : ℝ)) ≤ 1 / 2 := by
  have he1 : (27 : ℝ) / 10 ≤ Real.exp 1 := by
    have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this; linarith
  have he2_gt : (7 : ℝ) < Real.exp 2 := by
    have hsq : ((27 : ℝ) / 10) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq; linarith
  have he4_gt : (53 : ℝ) < Real.exp 4 := by
    have h4 : ((27 : ℝ) / 10) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he1 4
    rw [← Real.exp_nat_mul] at h4
    norm_num at h4; linarith
  have he14_gt : (338 : ℝ) / 100 ≤ Real.exp (7 / 5) := by
    have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 5) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this; linarith
  have he28_gt : (11 : ℝ) < Real.exp (14 / 5) := by
    have hsq : ((338 : ℝ) / 100) ^ 2 ≤ (Real.exp (7 / 5)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) he14_gt 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq; linarith
  let K := Nat.sqrt n + 2
  have hsub_shell : Finset.Icc 1 n ⊆
      (Finset.Icc 1 K).biUnion fun k ↦ Finset.Ico (k ^ 2) ((k + 1) ^ 2) := by
    intro m hm
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    refine Finset.mem_biUnion.mpr ⟨Nat.sqrt m, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_Ico.mpr ⟨by simpa only [sq] using Nat.sqrt_le m,
        by simpa only [sq] using Nat.lt_succ_sqrt m⟩⟩
    · exact Nat.sqrt_pos.mpr hm1
    · have := Nat.sqrt_le_sqrt hmn
      dsimp only [K]; omega
  have hdisj_shell : (Finset.Icc 1 K : Set ℕ).PairwiseDisjoint
      (fun k ↦ Finset.Ico (k ^ 2) ((k + 1) ^ 2)) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm1 hm2
    rcases Finset.mem_Ico.mp hm1 with ⟨ha1, hb1⟩
    rcases Finset.mem_Ico.mp hm2 with ⟨ha2, hb2⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k₁ + 1) ^ 2 ≤ k₂ ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    · have : (k₂ + 1) ^ 2 ≤ k₁ ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
  have hgroup : ∑ m ∈ Finset.Icc 1 n, Real.exp (-2 * Real.sqrt (m : ℝ)) ≤
      ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2),
        Real.exp (-2 * Real.sqrt (m : ℝ)) := by
    rw [← Finset.sum_biUnion hdisj_shell]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_shell fun _ _ _ ↦ (Real.exp_pos _).le
  have hk1_bound :
      ∑ m ∈ (Finset.Ico (1 ^ 2) ((1 + 1) ^ 2) : Finset ℕ), Real.exp (-2 * Real.sqrt (m : ℝ)) ≤
        1 / 7 + 2 / 11 := by
    have hico1 : (Finset.Ico (1 ^ 2) ((1 + 1) ^ 2) : Finset ℕ) = {1, 2, 3} := by decide
    rw [hico1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    have h1 : Real.exp (-2 * Real.sqrt ((1 : ℕ) : ℝ)) ≤ 1 / 7 := by
      simp only [Nat.cast_one, Real.sqrt_one, mul_one, Real.exp_neg]
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) he2_gt.le
    have hsqrt2 : (7 : ℝ) / 5 ≤ Real.sqrt ((2 : ℕ) : ℝ) := by
      have := Real.sqrt_le_sqrt (by norm_num : ((7 / 5 : ℝ) ^ 2) ≤ ((2 : ℕ) : ℝ))
      rwa [Real.sqrt_sq (by norm_num)] at this
    have h2 : Real.exp (-2 * Real.sqrt ((2 : ℕ) : ℝ)) ≤ 1 / 11 := by
      have hexp : Real.exp (-2 * Real.sqrt ((2 : ℕ) : ℝ)) ≤ Real.exp (-(14 / 5)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg, inv_eq_one_div] at hexp
      exact hexp.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he28_gt.le)
    have h3 : Real.exp (-2 * Real.sqrt ((3 : ℕ) : ℝ)) ≤ 1 / 11 := by
      have hle :
          Real.exp (-2 * Real.sqrt ((3 : ℕ) : ℝ)) ≤ Real.exp (-2 * Real.sqrt ((2 : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr (by
          have := Real.sqrt_le_sqrt (by norm_num : ((2 : ℕ) : ℝ) ≤ ((3 : ℕ) : ℝ))
          linarith)
      exact hle.trans h2
    norm_num at h1 h2 h3 ⊢
    linarith
  let r : ℝ := 2 * Real.exp (-2)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_le : r ≤ 2 / 7 := by
    dsimp only [r]
    rw [Real.exp_neg, inv_eq_one_div]
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) he2_gt.le]
  have hk_ge2_bound : ∀ k : ℕ, 2 ≤ k →
      ∑ m ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), Real.exp (-2 * Real.sqrt (m : ℝ)) ≤
        (5 / 53) * r ^ (k - 2) := by
    intro k hk2
    have h2k1 : ((2 * k + 1 : ℕ) : ℝ) ≤ 5 * (2 : ℝ) ^ (k - 2) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      simp only [Nat.add_sub_cancel]
      induction j with
      | zero => norm_num
      | succ j ih =>
        have ih' := ih (by omega)
        have hstep : ((2 * (j + 1 + 2) + 1 : ℕ) : ℝ) ≤ 2 * ((2 * (j + 2) + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        have hpow2 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by ring
        linarith
    have hterm : ∀ m ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2),
        Real.exp (-2 * Real.sqrt (m : ℝ)) ≤ Real.exp (-2 * (k : ℝ)) := by
      intro m hm
      have hge := (Finset.mem_Ico.mp hm).1
      have hsqrt : (k : ℝ) ≤ Real.sqrt (m : ℝ) := by
        have := Real.sqrt_le_sqrt (by exact_mod_cast hge : ((k : ℝ) ^ 2) ≤ (m : ℝ))
        rwa [Real.sqrt_sq (Nat.cast_nonneg k)] at this
      exact Real.exp_le_exp.mpr (by linarith)
    have hcard_ico : (k + 1) ^ 2 - k ^ 2 = 2 * k + 1 := by ring_nf; omega
    have hsum_le : ∑ m ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), Real.exp (-2 * Real.sqrt (m : ℝ)) ≤
        ((2 * k + 1 : ℕ) : ℝ) * Real.exp (-2 * (k : ℝ)) := by
      calc ∑ m ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), Real.exp (-2 * Real.sqrt (m : ℝ))
          ≤ ∑ _ ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), Real.exp (-2 * (k : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (((k + 1) ^ 2 - k ^ 2 : ℕ) : ℝ) * Real.exp (-2 * (k : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Ico, _root_.nsmul_eq_mul]
        _ = ((2 * k + 1 : ℕ) : ℝ) * Real.exp (-2 * (k : ℝ)) := by
            rw [hcard_ico]
    have hexp_split : Real.exp (-2 * (k : ℝ)) =
        Real.exp (-4) * (Real.exp (-2)) ^ (k - 2) := by
      have hk_eq : (k : ℝ) = 2 + ((k - 2 : ℕ) : ℝ) := by
        have : 2 + (k - 2) = k := by omega
        exact_mod_cast this.symm
      rw [hk_eq, show -2 * (2 + ((k - 2 : ℕ) : ℝ)) = -4 + ((k - 2 : ℕ) : ℝ) * (-2) by ring,
        Real.exp_add, Real.exp_nat_mul]
    have he4_inv : Real.exp (-4) ≤ 1 / 53 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) he4_gt.le
    calc ∑ m ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), Real.exp (-2 * Real.sqrt (m : ℝ))
        ≤ ((2 * k + 1 : ℕ) : ℝ) * Real.exp (-2 * (k : ℝ)) := hsum_le
      _ ≤ (5 * (2 : ℝ) ^ (k - 2)) * (Real.exp (-4) * (Real.exp (-2)) ^ (k - 2)) := by
          rw [← hexp_split]
          exact mul_le_mul_of_nonneg_right h2k1 (Real.exp_pos _).le
      _ = (5 * Real.exp (-4)) * r ^ (k - 2) := by
          dsimp only [r]; rw [mul_pow]; ring
      _ ≤ (5 / 53) * r ^ (k - 2) := by
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr_nonneg (k - 2))
  have hIcc_K : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; dsimp only [K]; omega
  have h1_not_mem : (1 : ℕ) ∉ Finset.Icc 2 K := by simp
  have htail_geom : ∑ k ∈ Finset.Icc 2 K,
      ∑ m ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), Real.exp (-2 * Real.sqrt (m : ℝ)) ≤ 7 / 53 := by
    have h1 : ∑ k ∈ Finset.Icc 2 K,
        ∑ m ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), Real.exp (-2 * Real.sqrt (m : ℝ)) ≤
        ∑ k ∈ Finset.Icc 2 K, (5 / 53) * r ^ (k - 2) :=
      Finset.sum_le_sum fun k hk ↦ hk_ge2_bound k (Finset.mem_Icc.mp hk).1
    have h2 : ∑ k ∈ Finset.Icc 2 K, (5 / 53) * r ^ (k - 2) =
        (5 / 53) * ∑ j ∈ Finset.range (K - 1), r ^ j := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun k _ ↦ k - 2) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
        (fun j hj ↦ ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by omega⟩) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · rw [Finset.mem_range] at hj; dsimp only [K] at hj ⊢; omega
    have hgeom : ∑ j ∈ Finset.range (K - 1), r ^ j ≤ 7 / 5 := by
      have hpow_le :
          ∑ j ∈ Finset.range (K - 1), r ^ j ≤ ∑ j ∈ Finset.range (K - 1), ((2 : ℝ) / 7) ^ j :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hr_nonneg hr_le j
      have hsum_eq := geom_sum_eq (by norm_num : (2 : ℝ) / 7 ≠ 1) (K - 1)
      have hdiv : ((2 / 7 : ℝ) ^ (K - 1) - 1) / (2 / 7 - 1) =
          (7 / 5) * (1 - (2 / 7 : ℝ) ^ (K - 1)) := by ring
      have hnonneg : (0 : ℝ) ≤ ((2 : ℝ) / 7) ^ (K - 1) := by positivity
      linarith
    linarith
  calc ∑ m ∈ Finset.Icc 1 n, Real.exp (-2 * Real.sqrt (m : ℝ))
      ≤ ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2),
          Real.exp (-2 * Real.sqrt (m : ℝ)) := hgroup
    _ = ∑ m ∈ (Finset.Ico (1 ^ 2) ((1 + 1) ^ 2) : Finset ℕ), Real.exp (-2 * Real.sqrt (m : ℝ)) +
          ∑ k ∈ (Finset.Icc 2 K : Finset ℕ), ∑ m ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2),
            Real.exp (-2 * Real.sqrt (m : ℝ)) := by
        rw [hIcc_K, Finset.sum_insert h1_not_mem]
    _ ≤ (1 / 7 + 2 / 11) + 7 / 53 := add_le_add hk1_bound htail_geom
    _ ≤ 1 / 2 := by norm_num

private lemma finset_prod_le_of_nonneg {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- The $l$-piece decomposed partition sum
$$Q_n^l = \sum_{n_1 + \dots + n_l = n} \prod_{i=1}^l
  \sum_{W_i \in \mathcal{L}_{n_i}(Y)} e^{S_{n_i}\psi_0(y_{W_i}) - 12\sqrt{n_i}}$$
from Lemma `\label{exists3}` (`main.tex` line 787). -/
noncomputable def decomposedPartitionSum (n l : ℕ)
    (y_of : ∀ m : ℕ, (Fin m → Bool) → FullShiftSpace) : ℝ := by
  classical
  exact ∑ c ∈ (Finset.univ : Finset (Fin l → Fin (n + 1))).filter
      (fun c ↦ (∀ i : Fin l, 1 ≤ (c i).1) ∧ ∑ i : Fin l, (c i).1 = n),
    ∏ i : Fin l, ∑ W ∈ subshiftLanguage (c i).1,
      Real.exp (birkhoffSum fullShiftMap potentialPsi0 (c i).1 (y_of (c i).1 W) -
        12 * Real.sqrt (((c i).1 : ℕ) : ℝ))

/-- **Lemma 5.4 (`\label{exists3}`)**: For all $n, l \in \mathbb{N}$ and any choice of
representatives $y_W \in \Phi(X) \cap [W]_Z$,
$$Q_n^l \le \left(\frac{1}{2}\right)^l e^{-2\mu([\beta]_Z)n}.$$ -/
theorem decomposedPartitionSum_le (n l : ℕ)
    (y_of : ∀ m : ℕ, (Fin m → Bool) → FullShiftSpace)
    (hy_of : ∀ m W, W ∈ subshiftLanguage m → y_of m W ∈ Set.range codingMap) :
    decomposedPartitionSum n l y_of ≤
      ((1 : ℝ) / 2) ^ l *
        Real.exp (-2 * pushforwardMeasure.real (wordCyl [true]) * (n : ℝ)) := by
  classical
  let μβ := pushforwardMeasure.real (wordCyl [true])
  let pieceBound : ℕ → ℝ := fun m ↦
    2 * ((m : ℝ) + 1) ^ 3 *
      Real.exp (4 + 2 * Real.logb 2 (m : ℝ) - 12 * Real.sqrt (m : ℝ))
  have hpiece_nonneg : ∀ m : ℕ, 0 ≤ pieceBound m := fun m ↦ by
    dsimp only [pieceBound]; positivity
  have hinner_le : ∀ (m : ℕ), 1 ≤ m →
      ∑ W ∈ subshiftLanguage m,
        Real.exp (birkhoffSum fullShiftMap potentialPsi0 m (y_of m W) -
          12 * Real.sqrt (m : ℝ)) ≤
      Real.exp (-2 * μβ * (m : ℝ)) * pieceBound m := by
    intro m hm
    calc ∑ W ∈ subshiftLanguage m,
          Real.exp (birkhoffSum fullShiftMap potentialPsi0 m (y_of m W) -
            12 * Real.sqrt (m : ℝ))
        ≤ ∑ _ ∈ subshiftLanguage m,
            Real.exp (-2 * μβ * (m : ℝ) + 4 + 2 * Real.logb 2 (m : ℝ) -
              12 * Real.sqrt (m : ℝ)) := by
          refine Finset.sum_le_sum fun W hW ↦ Real.exp_le_exp.mpr ?_
          linarith [birkhoffSum_potentialPsi0_le hm (hy_of m W hW)]
      _ = ((subshiftLanguage m).card : ℝ) *
            Real.exp (-2 * μβ * (m : ℝ) + 4 + 2 * Real.logb 2 (m : ℝ) -
              12 * Real.sqrt (m : ℝ)) := by
          rw [Finset.sum_const, _root_.nsmul_eq_mul]
      _ ≤ (2 * ((m : ℝ) + 1) ^ 3) *
            Real.exp (-2 * μβ * (m : ℝ) + 4 + 2 * Real.logb 2 (m : ℝ) -
              12 * Real.sqrt (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact_mod_cast card_subshiftLanguage_le m
      _ = Real.exp (-2 * μβ * (m : ℝ)) * pieceBound m := by
          dsimp only [pieceBound]
          rw [show -2 * μβ * (m : ℝ) + 4 + 2 * Real.logb 2 (m : ℝ) - 12 * Real.sqrt (m : ℝ) =
              -2 * μβ * (m : ℝ) + (4 + 2 * Real.logb 2 (m : ℝ) - 12 * Real.sqrt (m : ℝ)) by ring,
            Real.exp_add]
          ring
  let compSet := (Finset.univ : Finset (Fin l → Fin (n + 1))).filter
    (fun c ↦ (∀ i : Fin l, 1 ≤ (c i).1) ∧ ∑ i : Fin l, (c i).1 = n)
  have hcomp_le : ∀ c ∈ compSet,
      (∏ i : Fin l, ∑ W ∈ subshiftLanguage (c i).1,
        Real.exp (birkhoffSum fullShiftMap potentialPsi0 (c i).1 (y_of (c i).1 W) -
          12 * Real.sqrt (((c i).1 : ℕ) : ℝ))) ≤
      Real.exp (-2 * μβ * (n : ℝ)) * ∏ i : Fin l, pieceBound (c i).1 := by
    intro c hc
    obtain ⟨hge1, hsum_n⟩ := (Finset.mem_filter.mp hc).2
    calc ∏ i : Fin l, ∑ W ∈ subshiftLanguage (c i).1,
          Real.exp (birkhoffSum fullShiftMap potentialPsi0 (c i).1 (y_of (c i).1 W) -
            12 * Real.sqrt (((c i).1 : ℕ) : ℝ))
        ≤ ∏ i : Fin l, (Real.exp (-2 * μβ * ((c i).1 : ℝ)) * pieceBound (c i).1) :=
          finset_prod_le_of_nonneg Finset.univ _ _
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
            (fun i _ ↦ hinner_le (c i).1 (hge1 i))
      _ = (∏ i : Fin l, Real.exp (-2 * μβ * ((c i).1 : ℝ))) *
            ∏ i : Fin l, pieceBound (c i).1 := Finset.prod_mul_distrib
      _ = Real.exp (-2 * μβ * (n : ℝ)) * ∏ i : Fin l, pieceBound (c i).1 := by
          congr 1
          rw [← Real.exp_sum, ← Finset.mul_sum]
          congr 2
          exact_mod_cast hsum_n
  let embed : (Fin l → Fin (n + 1)) → (Fin l → Finset.Icc 1 (max n 1)) := fun c i ↦
    ⟨max 1 (c i).1, Finset.mem_Icc.mpr ⟨le_max_left 1 _,
      max_le (le_max_right n 1) (le_trans (Nat.lt_succ_iff.mp (c i).2) (le_max_left n 1))⟩⟩
  have hembed_inj : Set.InjOn embed (compSet : Set (Fin l → Fin (n + 1))) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have h1 := (Finset.mem_filter.mp hc₁).2.1
    have h2 := (Finset.mem_filter.mp hc₂).2.1
    ext i
    have hval := congrArg Subtype.val (congrFun heq i)
    dsimp only [embed] at hval
    have hm1 : max 1 (c₁ i).1 = (c₁ i).1 := max_eq_right (h1 i)
    have hm2 : max 1 (c₂ i).1 = (c₂ i).1 := max_eq_right (h2 i)
    omega
  have hsum_prod_le : ∑ c ∈ compSet, ∏ i : Fin l, pieceBound (c i).1 ≤
      (∑ m ∈ Finset.Icc 1 (max n 1), pieceBound m) ^ l := by
    have heq_embed : ∀ c ∈ compSet,
        ∏ i : Fin l, pieceBound (c i).1 = ∏ i : Fin l, pieceBound (embed c i).1 := by
      intro c hc
      have h1 := (Finset.mem_filter.mp hc).2.1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [embed]
      rw [max_eq_right (h1 i)]
    calc ∑ c ∈ compSet, ∏ i : Fin l, pieceBound (c i).1
        = ∑ c ∈ compSet, ∏ i : Fin l, pieceBound (embed c i).1 :=
          Finset.sum_congr rfl heq_embed
      _ = ∑ d ∈ compSet.image embed, ∏ i : Fin l, pieceBound (d i).1 :=
          (Finset.sum_image (f := fun d : Fin l → Finset.Icc 1 (max n 1) ↦
            ∏ i : Fin l, pieceBound (d i).1) hembed_inj).symm
      _ ≤ ∑ d : Fin l → Finset.Icc 1 (max n 1), ∏ i : Fin l, pieceBound (d i).1 :=
          Finset.sum_le_univ_sum_of_nonneg fun d ↦
            Finset.prod_nonneg fun i _ ↦ hpiece_nonneg (d i).1
      _ = ∏ _ : Fin l, ∑ m : Finset.Icc 1 (max n 1), pieceBound m.1 :=
          (Fintype.prod_sum fun _ (m : Finset.Icc 1 (max n 1)) ↦ pieceBound m.1).symm
      _ = (∑ m ∈ Finset.Icc 1 (max n 1), pieceBound m) ^ l := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          exact Finset.sum_coe_sort (Finset.Icc 1 (max n 1)) pieceBound
  have hIcc_bound : ∑ m ∈ Finset.Icc 1 (max n 1), pieceBound m ≤ 1 / 2 := by
    calc ∑ m ∈ Finset.Icc 1 (max n 1), pieceBound m
        ≤ ∑ m ∈ Finset.Icc 1 (max n 1), Real.exp (-2 * Real.sqrt (m : ℝ)) :=
          Finset.sum_le_sum fun m hm ↦ exp_piece_le_exp_neg_two_sqrt (Finset.mem_Icc.mp hm).1
      _ ≤ 1 / 2 := sum_Icc_exp_neg_two_sqrt_le_half (max n 1)
  unfold decomposedPartitionSum
  calc ∑ c ∈ compSet, ∏ i : Fin l, ∑ W ∈ subshiftLanguage (c i).1,
        Real.exp (birkhoffSum fullShiftMap potentialPsi0 (c i).1 (y_of (c i).1 W) -
          12 * Real.sqrt (((c i).1 : ℕ) : ℝ))
      ≤ ∑ c ∈ compSet, (Real.exp (-2 * μβ * (n : ℝ)) * ∏ i : Fin l, pieceBound (c i).1) :=
        Finset.sum_le_sum hcomp_le
    _ = Real.exp (-2 * μβ * (n : ℝ)) * ∑ c ∈ compSet, ∏ i : Fin l, pieceBound (c i).1 := by
        rw [← Finset.mul_sum]
    _ ≤ Real.exp (-2 * μβ * (n : ℝ)) * (∑ m ∈ Finset.Icc 1 (max n 1), pieceBound m) ^ l :=
        mul_le_mul_of_nonneg_left hsum_prod_le (Real.exp_pos _).le
    _ ≤ Real.exp (-2 * μβ * (n : ℝ)) * ((1 : ℝ) / 2) ^ l :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun m _ ↦ hpiece_nonneg m) hIcc_bound l)
          (Real.exp_pos _).le
    _ = ((1 : ℝ) / 2) ^ l * Real.exp (-2 * μβ * (n : ℝ)) := mul_comm _ _

end Papers.arxiv_2601_19058
