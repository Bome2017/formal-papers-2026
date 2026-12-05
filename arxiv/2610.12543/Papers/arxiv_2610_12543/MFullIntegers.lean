module

/-
Source paper attribution (adapted work):
  Title: "On m-fullness in number fields"
  Authors: Michiel Horikx, Marta Pieropan
  Source: arXiv:2610.12543v1, https://arxiv.org/abs/2610.12543v1
  Copyright © 2026 Michiel Horikx, Marta Pieropan.
  License: Creative Commons Attribution 4.0 International (CC BY 4.0),
    https://creativecommons.org/licenses/by/4.0/
    Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
  Disclaimer of warranties: provided without warranties per Section 5 of CC BY 4.0.
  Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
    no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12543.GivenNorm
public import Papers.arxiv_2610_12543.MFullIdeals

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Invariants

/-!
# Asymptotics for `m`-Full Algebraic Integers of Bounded Weil Height

For a number field $K$ with ring of integers $\mathcal{O}_K$, signature $(r_1, r_2)$, torsion unit
subgroup $\mu_K$, regulator $R_K$, class group $\mathrm{Cl}(K)$, class number $h_K$, and Dedekind
zeta residue $\rho_K$ at $s = 1$, we formalize under standard Lean axioms $m$-fullness on
$\mathcal{O}_K$ (`NumberField.RingOfIntegers.IsMFull`), the Weil-height counting function $N'_m(x)$
(`NumberField.mFullIntegerHeightCount`), its principal-ideal generator fiber decomposition
(`NumberField.mFullIntegerHeightCount_eq_one_add_sum`), the leading constants $C_K$
(`NumberField.mFullArchimedeanConst`) and $C_{K, m}$ (`NumberField.mFullClassConst`), the piecewise
error scale $E$ (`NumberField.mFullIntegerHeightError`), and the asymptotic formula for $N'_m(x)$
across both archimedean regimes (`NumberField.isBigO_mFullIntegerHeightCount_sub`), together with
its $m = 1$ specialization (`NumberField.isBigO_ringOfIntegers_mulHeight₁_le_sub`) and concrete
instantiations on $\mathbb{Q}$, $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{2})$, and
$\mathbb{Q}(\sqrt{-5})$.

## Main declarations

- `NumberField.RingOfIntegers.IsMFull`, `NumberField.RingOfIntegers.isMFull_iff`,
  `NumberField.RingOfIntegers.IsMFull.mul`, `NumberField.RingOfIntegers.IsMFull.pow`,
  `NumberField.RingOfIntegers.isMFull_pow_self`.
- `NumberField.mFullIntegerHeightCount`, `NumberField.finite_mFullIntegerHeightSet`,
  `NumberField.mFullIntegerHeightCount_mono`, `NumberField.mFullIntegerHeightCount_one_eq`,
  `NumberField.mFullIntegerHeightCount_eq_zero_of_lt_one`,
  `NumberField.mFullIntegerHeightCount_eq_one_add_sum`,
  `NumberField.mFullIntegerHeightCount_eq_of_add_eq_one`.
- `NumberField.mFullArchimedeanConst`, `NumberField.mFullArchimedeanConst_eq_inv`,
  `NumberField.mFullArchimedeanConst_pos`, `NumberField.mFullClassConst`,
  `NumberField.summable_mFullClassConst_series`, `NumberField.mFullClassConst_eq_mul_tsum`,
  `NumberField.mFullClassConst_pos`, `NumberField.mFullIntegerHeightError`.
- `NumberField.isBigO_mFullIntegerHeightCount_sub_of_add_eq_one`,
  `NumberField.isBigO_mFullIntegerHeightCount_sub_of_two_le_add`,
  `NumberField.isBigO_mFullIntegerHeightCount_sub`,
  `NumberField.isBigO_ringOfIntegers_mulHeight₁_le_sub`.
- `NumberField.mFullIntegerHeightCount_rat_eq`,
  `NumberField.isBigO_mFullIntegerHeightCount_rat_sub`,
  `NumberField.isBigO_mFullIntegerHeightCount_gaussianField_two_sub`,
  `NumberField.isBigO_mFullIntegerHeightCount_realQuadraticTwo_two_sub`,
  `NumberField.isBigO_mFullIdealClassCount_negFive_two_sub`,
  `NumberField.isBigO_mFullIntegerHeightCount_negFive_two_sub`.

## Source correspondence

Formalizes Section 1 (`\label{thm:algebraic}`) and Section 5 of Michiel Horikx and Marta Pieropan,
*On `m`-fullness in number fields*, `arXiv:2610.12543v1`:
- Section 1 and Section 5 (`N'_m(x)` and principal-ideal generator fiber decomposition):
  `NumberField.RingOfIntegers.IsMFull`, `NumberField.mFullIntegerHeightCount`,
  `NumberField.mFullIntegerHeightCount_eq_one_add_sum`.
- `\label{thm:algebraic}` and Section 5 (including the `m = 1` specialization):
  `NumberField.mFullArchimedeanConst`, `NumberField.mFullClassConst`,
  `NumberField.mFullIntegerHeightError`, `NumberField.isBigO_mFullIntegerHeightCount_sub`,
  `NumberField.isBigO_ringOfIntegers_mulHeight₁_le_sub`.

Note on Section 5 (`arXiv:2610.12543v1`, line 503): distinct principal ideals can share the same
ideal norm when a prime splits (`exists_ne_isPrincipal_absNorm_eq_gaussian`), so partitioning
nonzero $m$-full algebraic integers $\alpha \in \mathcal{O}_K$ directly by the principal ideal
$\alpha \mathcal{O}_K$ they generate replaces each summand by `principalGeneratorHeightCount K I x`
(`mFullIntegerHeightCount_eq_one_add_sum`), after which the proof of `\label{thm:algebraic}` goes
through with the stated main term and error bound unchanged.
-/

public section

attribute [local instance 10] Classical.propDecidable

open Asymptotics Filter Ideal IsDedekindDomain MeasureTheory Module NumberField
  NumberField.InfinitePlace
open scoped nonZeroDivisors NumberField Topology

namespace Papers.arxiv_2610_12543

/-! ### 1. `m`-Full Algebraic Integers and Height Counting Function $N'_m(x)$ -/

namespace RingOfIntegers
section IsMFull
variable {K : Type*} [Field K]

/-- An algebraic integer $\alpha \in \mathcal{O}_K$ is $m$-full if the principal ideal
$\alpha \mathcal{O}_K$ is $m$-full (`Ideal.IsMFull m (Ideal.span {α})`). -/
def IsMFull (m : ℕ) (α : 𝓞 K) : Prop := Ideal.IsMFull m (Ideal.span {α})

theorem isMFull_def (m : ℕ) (α : 𝓞 K) : IsMFull m α = Ideal.IsMFull m (Ideal.span {α}) := by
  rw [IsMFull]
@[grind =] theorem isMFull_iff {m : ℕ} {α : 𝓞 K} :
    IsMFull m α ↔ Ideal.IsMFull m (Ideal.span {α}) := by
  rw [isMFull_def]
@[simp] theorem isMFull_zero (m : ℕ) : IsMFull m (0 : 𝓞 K) := by
  rw [isMFull_iff, Ideal.span_singleton_eq_bot.mpr rfl]; exact Ideal.isMFull_bot m
@[simp] theorem isMFull_one (m : ℕ) : IsMFull m (1 : 𝓞 K) := by
  rw [isMFull_iff, Ideal.span_singleton_one]; exact Ideal.isMFull_top m
@[simp] theorem isMFull_zero_left (α : 𝓞 K) : IsMFull 0 α := by
  rw [isMFull_iff]; exact Ideal.isMFull_zero_left _
@[simp] theorem isMFull_one_left (α : 𝓞 K) : IsMFull 1 α := by
  rw [isMFull_iff]; exact Ideal.isMFull_one_left _
@[simp] theorem isMFull_neg_iff {m : ℕ} {α : 𝓞 K} : IsMFull m (-α) ↔ IsMFull m α := by
  rw [isMFull_iff, isMFull_iff, Ideal.span_singleton_neg]

/-- Every unit of $\mathcal{O}_K$ generates $\top$ and is therefore $m$-full for all $m$. -/
theorem isMFull_of_isUnit (m : ℕ) {α : 𝓞 K} (hα : IsUnit α) : IsMFull m α := by
  rw [isMFull_iff, Ideal.span_singleton_eq_top.mpr hα]; exact Ideal.isMFull_top m
/-- Every $m_2$-full algebraic integer is $m_1$-full whenever $m_1 \le m_2$. -/
theorem IsMFull.mono {m₁ m₂ : ℕ} {α : 𝓞 K} (hm : m₁ ≤ m₂) (hα : IsMFull m₂ α) : IsMFull m₁ α := by
  rw [isMFull_iff] at hα ⊢; exact hα.mono hm
/-- The product of two $m$-full algebraic integers is $m$-full. -/
theorem IsMFull.mul {m : ℕ} {α β : 𝓞 K} (hα : IsMFull m α) (hβ : IsMFull m β) :
    IsMFull m (α * β) := by
  rw [isMFull_iff] at hα hβ ⊢; rw [← Ideal.span_singleton_mul_span_singleton]; exact hα.mul hβ
/-- Any natural power of an $m$-full algebraic integer is $m$-full. -/
theorem IsMFull.pow {m : ℕ} {α : 𝓞 K} (hα : IsMFull m α) (k : ℕ) : IsMFull m (α ^ k) := by
  rw [isMFull_iff] at hα ⊢; rw [← Ideal.span_singleton_pow]; exact hα.pow k
/-- Every $m$-th power $\alpha^m$ in $\mathcal{O}_K$ is $m$-full. -/
theorem isMFull_pow_self (m : ℕ) (α : 𝓞 K) : IsMFull m (α ^ m) := by
  rw [isMFull_iff, ← Ideal.span_singleton_pow]; exact Ideal.isMFull_pow_self m _
end IsMFull
end RingOfIntegers

section HeightCount
variable (K : Type*) [Field K] [NumberField K]

/-- The number $N'_m(x)$ of $m$-full algebraic integers $\alpha \in \mathcal{O}_K$ of relative
multiplicative Weil height at most $x$. -/
noncomputable def mFullIntegerHeightCount (m : ℕ) (x : ℝ) : ℕ :=
  ({α : 𝓞 K | RingOfIntegers.IsMFull m α ∧ Height.mulHeight₁ (α : K) ≤ x}).ncard
theorem mFullIntegerHeightCount_def (m : ℕ) (x : ℝ) :
    mFullIntegerHeightCount K m x =
      ({α : 𝓞 K | RingOfIntegers.IsMFull m α ∧ Height.mulHeight₁ (α : K) ≤ x}).ncard := by
  rw [mFullIntegerHeightCount]
/-- Northcott finiteness guard for the defining set of `mFullIntegerHeightCount K m x`. -/
theorem finite_mFullIntegerHeightSet (m : ℕ) (x : ℝ) :
    {α : 𝓞 K | RingOfIntegers.IsMFull m α ∧ Height.mulHeight₁ (α : K) ≤ x}.Finite :=
  ((NumberField.finite_setOfPred_mulHeight₁_le K x).preimage
    RingOfIntegers.coe_injective.injOn).subset fun _ h ↦ h.2

variable {K} in
/-- `mFullIntegerHeightCount K m` is monotone in the height cutoff `x`. -/
theorem mFullIntegerHeightCount_mono (m : ℕ) : Monotone (mFullIntegerHeightCount K m) :=
  fun _ y hxy ↦ Set.ncard_le_ncard (fun _ h ↦ ⟨h.1, h.2.trans hxy⟩)
    (finite_mFullIntegerHeightSet K m y)
variable {K} in
/-- Every field element has relative multiplicative Weil height at least $1$, so
`mFullIntegerHeightCount K m x` vanishes for $x < 1$. -/
theorem mFullIntegerHeightCount_eq_zero_of_lt_one {m : ℕ} {x : ℝ} (hx : x < 1) :
    mFullIntegerHeightCount K m x = 0 := by
  have hemp : {α : 𝓞 K | RingOfIntegers.IsMFull m α ∧ Height.mulHeight₁ (α : K) ≤ x} = ∅ := by
    ext α; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ hle ↦ not_lt_of_ge ((Height.one_le_mulHeight₁ (α : K)).trans hle) hx
  rw [mFullIntegerHeightCount_def, hemp, Set.ncard_empty]
/-- Every algebraic integer is $1$-full, so `mFullIntegerHeightCount K 1 x` counts all elements of
$\mathcal{O}_K$ of Weil height at most $x$. -/
@[simp] theorem mFullIntegerHeightCount_one_eq (x : ℝ) :
    mFullIntegerHeightCount K 1 x = ({α : 𝓞 K | Height.mulHeight₁ (α : K) ≤ x}).ncard := by
  rw [mFullIntegerHeightCount_def]; congr 1; ext α; simp

private noncomputable def principalMFullIdealsLE (m : ℕ) (x : ℝ) : Finset (Ideal (𝓞 K))⁰ :=
  (TauCeti.idealsLE K x).filter
    (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.IsMFull m (I : Ideal (𝓞 K)) ∧ ClassGroup.mk0 I = 1)
private theorem card_principalMFullIdealsLE (m : ℕ) (x : ℝ) :
    (principalMFullIdealsLE K m x).card = mFullIdealClassCount K m 1 x := by
  apply Nat.cast_injective (R := ℝ); rw [mFullIdealClassCount_cast_eq_sum]
  simp only [principalMFullIdealsLE, idealClassInd_def, mem_mFullIdeals_iff, Finset.sum_boole]

/-- Exact principal-ideal generator fiber decomposition for $N'_m(x)$ ($x \ge 1$): separating
$\alpha = 0$ and partitioning nonzero $m$-full elements $\alpha \in \mathcal{O}_K$ by the
principal ideal $\alpha \mathcal{O}_K$ expresses `mFullIntegerHeightCount K m x` as $1$ plus the
sum of `principalGeneratorHeightCount K I x` over principal $m$-full ideals $I$ of norm at most
$x$. -/
theorem mFullIntegerHeightCount_eq_one_add_sum (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    mFullIntegerHeightCount K m x =
      1 + ∑ I ∈ (TauCeti.idealsLE K x).filter
          (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.IsMFull m (I : Ideal (𝓞 K)) ∧ ClassGroup.mk0 I = 1),
        principalGeneratorHeightCount K I x := by
  let S₀ : Set (𝓞 K) :=
    {α : 𝓞 K | α ≠ 0 ∧ RingOfIntegers.IsMFull m α ∧ Height.mulHeight₁ (α : K) ≤ x}
  have hS₀_fin : S₀.Finite := (finite_mFullIntegerHeightSet K m x).subset fun _ h ↦ h.2
  have hins : {α : 𝓞 K | RingOfIntegers.IsMFull m α ∧ Height.mulHeight₁ (α : K) ≤ x} =
      insert (0 : 𝓞 K) S₀ := by
    ext α; simp only [S₀, Set.mem_ofPred_eq, Set.mem_insert_iff]
    rcases eq_or_ne α 0 with rfl | hα <;> simp [*]
  have h0_notMem : (0 : 𝓞 K) ∉ S₀ := fun h ↦ h.1 rfl
  let F := principalMFullIdealsLE K m x
  let fib : (Ideal (𝓞 K))⁰ → Finset (𝓞 K) :=
    fun I ↦ (finite_principalGeneratorHeightSet K I x).toFinset
  have hdisj : (F : Set (Ideal (𝓞 K))⁰).PairwiseDisjoint fib := fun I₁ _ I₂ _ hne ↦
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <| Subtype.ext <|
      ((finite_principalGeneratorHeightSet K I₁ x).mem_toFinset.mp h₁).1.symm.trans
        ((finite_principalGeneratorHeightSet K I₂ x).mem_toFinset.mp h₂).1
  have hbiUnion : ((F.biUnion fib : Finset (𝓞 K)) : Set (𝓞 K)) = S₀ := by
    ext α
    simp only [F, principalMFullIdealsLE, fib, S₀, Finset.coe_biUnion, Set.mem_iUnion,
      Finset.mem_coe, Finset.mem_filter, TauCeti.mem_normLE, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨I, ⟨_, hIm, _⟩, hspan, hle⟩ ↦ ?_, fun ⟨hα0, hαm, hle⟩ ↦ ?_⟩
    · have hα0 : α ≠ 0 := by
        rintro rfl; rw [Ideal.span_singleton_eq_bot.mpr rfl, ← Submodule.zero_eq_bot] at hspan
        exact nonZeroDivisors.ne_zero I.2 hspan.symm
      exact ⟨hα0, RingOfIntegers.isMFull_iff.mpr (hspan ▸ hIm), hle⟩
    · have hne : Ideal.span {α} ≠ 0 := by
        rw [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hα0
      let I : (Ideal (𝓞 K))⁰ := ⟨Ideal.span {α}, mem_nonZeroDivisors_of_ne_zero hne⟩
      have hprinc : (I : Ideal (𝓞 K)).IsPrincipal := ⟨α, by rw [Ideal.submodule_span_eq]⟩
      refine ⟨I, ⟨(absNorm_span_singleton_le_mulHeight₁ hα0).trans hle,
        RingOfIntegers.isMFull_iff.mp hαm, (ClassGroup.mk0_eq_one_iff I.2).mpr hprinc⟩, rfl, hle⟩
  have hcard_S₀ : S₀.ncard = ∑ I ∈ F, principalGeneratorHeightCount K I x := by
    rw [← hbiUnion, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun I _ ↦ by
      rw [principalGeneratorHeightCount_def,
        Set.ncard_eq_toFinset_card _ (finite_principalGeneratorHeightSet K I x)]
  rw [mFullIntegerHeightCount_def, hins, Set.ncard_insert_of_notMem h0_notMem hS₀_fin, add_comm,
    hcard_S₀]
  rfl

variable {K} in
/-- When $r_1 + r_2 = 1$ and $x \ge 1$, every principal ideal of norm at most $x$ has $\#\mu_K$
generators of height at most $x$, so $N'_m(x) = 1 + \#\mu_K \cdot N_{m, [\mathcal{O}_K]}(x)$. -/
theorem mFullIntegerHeightCount_eq_of_add_eq_one
    (hr : nrRealPlaces K + nrComplexPlaces K = 1) (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    mFullIntegerHeightCount K m x =
      1 + Nat.card (Units.torsion K) * mFullIdealClassCount K m 1 x := by
  rw [mFullIntegerHeightCount_eq_one_add_sum K m hx]; congr 1
  have hsum : (∑ I ∈ principalMFullIdealsLE K m x, principalGeneratorHeightCount K I x) =
      ∑ _I ∈ principalMFullIdealsLE K m x, Nat.card (Units.torsion K) :=
    Finset.sum_congr rfl fun I hI ↦ by
      obtain ⟨hIx, _, hIc⟩ := Finset.mem_filter.mp hI
      exact principalGeneratorHeightCount_eq_torsion_of_add_eq_one hr
        ((ClassGroup.mk0_eq_one_iff I.2).mp hIc) (by simpa [TauCeti.mem_normLE] using hIx)
  change (∑ I ∈ principalMFullIdealsLE K m x, _) = _
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm, card_principalMFullIdealsLE]

end HeightCount

/-! ### 2. Leading Constants $C_K$, $C_{K, m}$, and Error Scale $E$ -/

section Constants
variable (K : Type*) [Field K] [NumberField K]

private theorem one_le_nrRealPlaces_add_nrComplexPlaces :
    1 ≤ nrRealPlaces K + nrComplexPlaces K := by
  have hpos : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces] at hpos; omega

/-- The archimedean constant $C_K$ in the asymptotic count of $m$-full algebraic integers of
bounded Weil height: equals $1$ if $r_1 + r_2 = 1$ and $((r_1 + r_2 - 1)! \, R_K)^{-1}$ if
$r_1 + r_2 \ge 2$. -/
noncomputable def mFullArchimedeanConst : ℝ :=
  if nrRealPlaces K + nrComplexPlaces K = 1 then 1
  else (((nrRealPlaces K + nrComplexPlaces K - 1).factorial : ℝ) * Units.regulator K)⁻¹
theorem mFullArchimedeanConst_def :
    mFullArchimedeanConst K =
      if nrRealPlaces K + nrComplexPlaces K = 1 then 1
      else (((nrRealPlaces K + nrComplexPlaces K - 1).factorial : ℝ) * Units.regulator K)⁻¹ := by
  rw [mFullArchimedeanConst]
variable {K} in
@[simp, grind =] theorem mFullArchimedeanConst_of_eq_one
    (h : nrRealPlaces K + nrComplexPlaces K = 1) : mFullArchimedeanConst K = 1 := by
  rw [mFullArchimedeanConst_def, ite_eq_left h]
variable {K} in
@[simp, grind =] theorem mFullArchimedeanConst_of_two_le
    (h : 2 ≤ nrRealPlaces K + nrComplexPlaces K) :
    mFullArchimedeanConst K =
      (((nrRealPlaces K + nrComplexPlaces K - 1).factorial : ℝ) * Units.regulator K)⁻¹ := by
  rw [mFullArchimedeanConst_def, ite_eq_right (by omega)]

/-- Unified formula $C_K = ((r_1 + r_2 - 1)! \, R_K)^{-1}$ valid in both archimedean regimes,
since $0! = 1$ and $R_K = 1$ when $r_1 + r_2 = 1$. -/
theorem mFullArchimedeanConst_eq_inv :
    mFullArchimedeanConst K =
      (((nrRealPlaces K + nrComplexPlaces K - 1).factorial : ℝ) * Units.regulator K)⁻¹ := by
  rcases eq_or_lt_of_le (one_le_nrRealPlaces_add_nrComplexPlaces K) with heq | hlt
  · have hcard : Fintype.card (InfinitePlace K) = 1 := by
      rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, heq.symm]
    rw [mFullArchimedeanConst_of_eq_one heq.symm, heq.symm, Units.regulator_eq_one_of_rank_eq_zero K
      ((Units.rank_eq_zero_iff_card_infinitePlace_eq_one K).mpr hcard)]; norm_num
  · exact mFullArchimedeanConst_of_two_le hlt
/-- For every number field $K$, the archimedean constant `mFullArchimedeanConst K` is positive. -/
theorem mFullArchimedeanConst_pos : 0 < mFullArchimedeanConst K := by
  rw [mFullArchimedeanConst_eq_inv]
  exact inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Units.regulator_pos K))

/-- The class-group and residue-ideal constant $C_{K, m}$ in the asymptotic count of $m$-full
algebraic integers of bounded Weil height: equals $1$ when $m = 1$ and
$\#\mathrm{Cl}(K)[m] \sum_{I \in \mathcal{R}_m,\, [I] \in m\mathrm{Cl}(K)} N(I)^{-1/m}$ when
$m \ne 1$. -/
noncomputable def mFullClassConst (m : ℕ) : ℝ :=
  if m = 1 then 1
  else (Nat.card (classGroupTorsion K m) : ℝ) *
    ∑' I : {I : (Ideal (𝓞 K))⁰ //
        I ∈ mResidueIdeals K m ∧ ClassGroup.mk0 I ∈ classGroupPowRange K m},
      (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))
theorem mFullClassConst_def (m : ℕ) :
    mFullClassConst K m =
      if m = 1 then 1
      else (Nat.card (classGroupTorsion K m) : ℝ) *
        ∑' I : {I : (Ideal (𝓞 K))⁰ //
            I ∈ mResidueIdeals K m ∧ ClassGroup.mk0 I ∈ classGroupPowRange K m},
          (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by rw [mFullClassConst]
@[simp, grind =] theorem mFullClassConst_one : mFullClassConst K 1 = 1 := by
  rw [mFullClassConst_def, ite_eq_left rfl]
variable {K} in
@[simp, grind =] theorem mFullClassConst_of_ne_one {m : ℕ} (hm : m ≠ 1) :
    mFullClassConst K m =
      (Nat.card (classGroupTorsion K m) : ℝ) *
        ∑' I : {I : (Ideal (𝓞 K))⁰ //
            I ∈ mResidueIdeals K m ∧ ClassGroup.mk0 I ∈ classGroupPowRange K m},
          (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by
  rw [mFullClassConst_def, ite_eq_right hm]

/-- Summability guard for the residue-ideal Dirichlet series appearing in `mFullClassConst K m`
($1 \le m$). -/
theorem summable_mFullClassConst_series {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun I : {I : (Ideal (𝓞 K))⁰ //
        I ∈ mResidueIdeals K m ∧ ClassGroup.mk0 I ∈ classGroupPowRange K m} ↦
      (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) :=
  summable_subtype_mResidueIdeals_and_rpow_neg_inv K hm _
/-- Unified series representation of `mFullClassConst K m` valid for all $1 \le m$. -/
theorem mFullClassConst_eq_mul_tsum {m : ℕ} (hm : 1 ≤ m) :
    mFullClassConst K m =
      (Nat.card (classGroupTorsion K m) : ℝ) *
        ∑' I : {I : (Ideal (𝓞 K))⁰ //
            I ∈ mResidueIdeals K m ∧ ClassGroup.mk0 I ∈ classGroupPowRange K m},
          (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by
  rcases eq_or_ne m 1 with rfl | hne
  · rw [mFullClassConst_one]
    have htors : Nat.card (classGroupTorsion K 1) = 1 := by
      have _ : Unique (classGroupTorsion K 1) :=
        ⟨⟨1⟩, fun c ↦ Subtype.ext (by simpa using mem_classGroupTorsion_iff.mp c.2)⟩
      exact Nat.card_unique
    let i₀ : {I : (Ideal (𝓞 K))⁰ //
        I ∈ mResidueIdeals K 1 ∧ ClassGroup.mk0 I ∈ classGroupPowRange K 1} :=
      ⟨1, one_mem_mResidueIdeals 1, by rw [map_one]; exact Subgroup.one_mem _⟩
    rw [htors, Nat.cast_one, one_mul, tsum_eq_single i₀]
    · simp [i₀]
    · intro I hneI; refine absurd (Subtype.ext ?_) hneI
      let j : (Ideal (𝓞 K))⁰ := I.1; have hj : j ∈ mResidueIdeals K 1 := I.2.1
      rw [mResidueIdeals_one, Set.mem_singleton_iff] at hj; exact hj
  · exact mFullClassConst_of_ne_one hne
/-- For every $1 \le m$, the constant `mFullClassConst K m` is strictly positive. -/
theorem mFullClassConst_pos {m : ℕ} (hm : 1 ≤ m) : 0 < mFullClassConst K m := by
  rw [mFullClassConst_eq_mul_tsum K hm]
  let i₀ : {I : (Ideal (𝓞 K))⁰ //
      I ∈ mResidueIdeals K m ∧ ClassGroup.mk0 I ∈ classGroupPowRange K m} :=
    ⟨1, one_mem_mResidueIdeals m, by rw [map_one]; exact Subgroup.one_mem _⟩
  have hle := (summable_mFullClassConst_series K hm).le_tsum i₀
    fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact mul_pos (Nat.cast_pos.mpr Nat.card_pos)
    (lt_of_lt_of_le zero_lt_one (by simpa [i₀] using hle))
/-- Positivity of the leading coefficient $\#\mu_K \rho_K C_K C_{K, m} / h_K$ ($1 \le m$). -/
theorem mFullIntegerLeadingCoeff_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < (Nat.card (Units.torsion K) : ℝ) * dedekindZeta_residue K *
      mFullArchimedeanConst K * mFullClassConst K m / (classNumber K : ℝ) := by
  have _ : (0 : ℝ) < Nat.card (Units.torsion K) := Nat.cast_pos.mpr (Units.torsionOrder_pos K)
  have _ := dedekindZeta_residue_pos K; have _ := mFullArchimedeanConst_pos K
  have _ := mFullClassConst_pos K hm
  have _ : (0 : ℝ) < classNumber K := Nat.cast_pos.mpr (classNumber_pos K)
  positivity

/-- The piecewise error-scale function for `mFullIntegerHeightCount K m`:
equals $x^\nu (\log(x + 1))^\mu$ when $r_1 + r_2 = 1$ and
$x^{1/m} (\log x)^{r_1 + r_2 - 2} \log \log x$ when $r_1 + r_2 \ge 2$. -/
noncomputable def mFullIntegerHeightError (m : ℕ) (x : ℝ) : ℝ :=
  if nrRealPlaces K + nrComplexPlaces K = 1 then
    x ^ mFullErrorExp K m * Real.log (x + 1) ^ mFullLogExp K m
  else
    x ^ ((m : ℝ)⁻¹) * (Real.log x) ^ (nrRealPlaces K + nrComplexPlaces K - 2) *
      Real.log (Real.log x)
theorem mFullIntegerHeightError_def (m : ℕ) (x : ℝ) :
    mFullIntegerHeightError K m x =
      if nrRealPlaces K + nrComplexPlaces K = 1 then
        x ^ mFullErrorExp K m * Real.log (x + 1) ^ mFullLogExp K m
      else
        x ^ ((m : ℝ)⁻¹) * (Real.log x) ^ (nrRealPlaces K + nrComplexPlaces K - 2) *
          Real.log (Real.log x) := by rw [mFullIntegerHeightError]
variable {K}
@[simp, grind =] theorem mFullIntegerHeightError_of_eq_one
    (h : nrRealPlaces K + nrComplexPlaces K = 1) (m : ℕ) (x : ℝ) :
    mFullIntegerHeightError K m x = x ^ mFullErrorExp K m * Real.log (x + 1) ^ mFullLogExp K m := by
  rw [mFullIntegerHeightError_def, ite_eq_left h]
@[simp, grind =] theorem mFullIntegerHeightError_of_two_le
    (h : 2 ≤ nrRealPlaces K + nrComplexPlaces K) (m : ℕ) (x : ℝ) :
    mFullIntegerHeightError K m x =
      x ^ ((m : ℝ)⁻¹) * (Real.log x) ^ (nrRealPlaces K + nrComplexPlaces K - 2) *
        Real.log (Real.log x) := by
  rw [mFullIntegerHeightError_def, ite_eq_right (by omega)]
end Constants

/-! ### 3. Asymptotic Formula for `m`-Full Algebraic Integers of Bounded Weil Height -/

section MainAsymptotic
variable {K : Type*} [Field K] [NumberField K]

private theorem exp_exp_two_bounds {x : ℝ} (hx : Real.exp (Real.exp 2) ≤ x) :
    4 ≤ x ∧ 3 ≤ Real.log x ∧ 2 ≤ Real.log (Real.log x) := by
  have hexp2 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx4 : 4 ≤ x := by linarith [Real.add_one_le_exp (Real.exp 2)]
  have hlog : Real.exp 2 ≤ Real.log x :=
    (Real.log_exp (Real.exp 2)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hx)
  exact ⟨hx4, hexp2.trans hlog,
    (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hlog)⟩

private theorem isBigO_mFullIdealClassCount_one_sub_mFullClassConst {m : ℕ} (hm : 1 ≤ m) :
    (fun x : ℝ ↦ (mFullIdealClassCount K m 1 x : ℝ) -
        (dedekindZeta_residue K * mFullClassConst K m / (classNumber K : ℝ)) *
          x ^ ((m : ℝ)⁻¹)) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ mFullErrorExp K m * Real.log (x + 1) ^ mFullLogExp K m) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hweber := isBigO_card_idealsLE_class_sub (K := K) (1 : ClassGroup (𝓞 K))
    have hdpos : (0 : ℝ) < Module.finrank ℚ K := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    have hexp_le : 1 - (Module.finrank ℚ K : ℝ)⁻¹ ≤ mFullErrorExp K 1 := by
      rw [mFullErrorExp_eq_max (K := K) (le_refl (1 : ℕ)), Nat.cast_one,
        show 1 - (Module.finrank ℚ K : ℝ)⁻¹ =
          ((Module.finrank ℚ K : ℝ) - 1) / ((1 : ℝ) * (Module.finrank ℚ K : ℝ)) by field_simp]
      exact le_max_right _ _
    have hdom : (fun x : ℝ ↦ x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹)) =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ mFullErrorExp K 1 * Real.log (x + 1) ^ mFullLogExp K 1) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
      have hlogpow : 1 ≤ Real.log (x + 1) ^ mFullLogExp K 1 :=
        Real.one_le_rpow ((Real.log_exp 1).symm.trans_le
          (Real.log_le_log (Real.exp_pos 1) (by linarith))) (mFullLogExp_nonneg K 1)
      have hrpow_nn : 0 ≤ x ^ mFullErrorExp K 1 := Real.rpow_nonneg (zero_le_one.trans hx1) _
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx1) _),
        Real.norm_of_nonneg (mul_nonneg hrpow_nn (zero_le_one.trans hlogpow))]
      exact (Real.rpow_le_rpow_of_exponent_le hx1 hexp_le).trans
        (le_mul_of_one_le_right hrpow_nn hlogpow)
    refine (hweber.trans hdom).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hsum : (∑ J ∈ TauCeti.idealsLE K x, idealClassInd K Set.univ 1 J) =
        (mFullIdealClassCount K 1 1 x : ℝ) := by
      rw [mFullIdealClassCount_cast_eq_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [idealClassInd_def]
    rw [hsum, mFullClassConst_one, mul_one, Nat.cast_one, inv_one, Real.rpow_one]
  · refine (isBigO_mFullIdealClassCount_one_sub (K := K) hm2).congr'
      (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    rw [mFullClassConst_of_ne_one (by omega : m ≠ 1)]; ring

private theorem exists_mFullIdealClassCount_one_le_rpow {m : ℕ} (hm : 1 ≤ m) :
    ∃ C₁ > (0 : ℝ), ∀ {y : ℝ}, 0 ≤ y →
      (mFullIdealClassCount K m 1 y : ℝ) ≤ C₁ * y ^ ((m : ℝ)⁻¹) := by
  obtain ⟨C₀, hC₀⟩ := (isBigO_mFullIdealClassCount_rpow (K := K) hm 1).bound
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hC₀
  let B : ℝ := max Y₀ 1
  let C₁ : ℝ := max 1 (max C₀ (mFullIdealClassCount K m 1 B : ℝ))
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C₁, hC₁_pos, fun {y} hy ↦ ?_⟩
  rcases lt_or_ge y 1 with hlt | hy1
  · rw [mFullIdealClassCount_eq_zero_of_lt_one hlt, Nat.cast_zero]
    exact mul_nonneg hC₁_pos.le (Real.rpow_nonneg hy _)
  · rcases le_or_gt y B with hyB | hBy
    · have hmono : (mFullIdealClassCount K m 1 y : ℝ) ≤ (mFullIdealClassCount K m 1 B : ℝ) :=
        Nat.cast_le.mpr (mFullIdealClassCount_mono m 1 hyB)
      calc (mFullIdealClassCount K m 1 y : ℝ)
          ≤ (mFullIdealClassCount K m 1 B : ℝ) * 1 := by linarith
        _ ≤ C₁ * y ^ ((m : ℝ)⁻¹) := mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
            (Real.one_le_rpow hy1 (by positivity)) zero_le_one hC₁_pos.le
    · have hbound := hY₀ y ((le_max_left Y₀ 1).trans hBy.le)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg hy _)] at hbound
      exact hbound.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hy _))

private theorem sum_log_sub_absNorm_le {m : ℕ} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hcount : ∀ {y : ℝ}, 0 ≤ y → (mFullIdealClassCount K m 1 y : ℝ) ≤ C₁ * y ^ ((m : ℝ)⁻¹))
    (hm : 1 ≤ m) {x : ℝ} (hx : Real.exp (Real.exp 2) ≤ x) :
    (∑ I ∈ principalMFullIdealsLE K m x,
      (Real.log x - Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ))) ≤
      C₁ * (1 + (m : ℝ)) * x ^ ((m : ℝ)⁻¹) * Real.log (Real.log x) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hx4, hlog3, hloglog2⟩ := exp_exp_two_bounds hx
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := by linarith
  let F := principalMFullIdealsLE K m x
  let f : (Ideal (𝓞 K))⁰ → ℝ := fun I ↦ Real.log x - Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)
  set Y : ℝ := x / (Real.log x) ^ m
  have hY_pos : 0 < Y := div_pos hx_pos (pow_pos hlog_pos m)
  let P : (Ideal (𝓞 K))⁰ → Prop := fun I ↦ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ Y
  rw [show (∑ I ∈ F, (Real.log x - Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ))) = ∑ I ∈ F, f I
    from rfl, ← Finset.sum_filter_add_sum_filter_not F P]
  have hE₁ : ∑ I ∈ F.filter P, f I ≤ C₁ * x ^ ((m : ℝ)⁻¹) * Real.log (Real.log x) := by
    have hsub : F.filter P ⊆ principalMFullIdealsLE K m Y := fun I hI ↦ by
      obtain ⟨hIF, hIY⟩ := Finset.mem_filter.mp hI
      exact Finset.mem_filter.mpr ⟨(TauCeti.mem_normLE _).mpr hIY, (Finset.mem_filter.mp hIF).2⟩
    have hcard_le : ((F.filter P).card : ℝ) ≤ C₁ * Y ^ ((m : ℝ)⁻¹) :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        ((congrArg Nat.cast (card_principalMFullIdealsLE K m Y)).trans_le (hcount hY_pos.le))
    have hY_mul : Y ^ ((m : ℝ)⁻¹) * Real.log x = x ^ ((m : ℝ)⁻¹) := by
      dsimp only [Y]
      rw [Real.div_rpow hx_pos.le (pow_nonneg hlog_pos.le m), ← Real.rpow_natCast (Real.log x) m,
        Real.rpow_rpow_inv hlog_pos.le hm_ne, div_mul_cancel₀ _ hlog_pos.ne']
    calc ∑ I ∈ F.filter P, f I
        ≤ ∑ _I ∈ F.filter P, Real.log x := Finset.sum_le_sum fun I _ ↦ by
            dsimp only [f]
            linarith [Real.log_nonneg (Nat.one_le_cast.mpr
              (Ideal.absNorm_pos_of_nonZeroDivisors I))]
      _ = ((F.filter P).card : ℝ) * Real.log x := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C₁ * Y ^ ((m : ℝ)⁻¹)) * Real.log x := mul_le_mul_of_nonneg_right hcard_le hlog_pos.le
      _ = C₁ * x ^ ((m : ℝ)⁻¹) := by rw [mul_assoc, hY_mul]
      _ ≤ C₁ * x ^ ((m : ℝ)⁻¹) * Real.log (Real.log x) :=
          le_mul_of_one_le_right (mul_nonneg hC₁.le (Real.rpow_nonneg hx_pos.le _)) (by linarith)
  have hE₂ : ∑ I ∈ F.filter (fun I ↦ ¬ P I), f I ≤
      C₁ * (m : ℝ) * x ^ ((m : ℝ)⁻¹) * Real.log (Real.log x) := by
    have hlogY : Real.log x - Real.log Y = (m : ℝ) * Real.log (Real.log x) := by
      dsimp only [Y]; rw [Real.log_div hx_pos.ne' (pow_pos hlog_pos m).ne', Real.log_pow]; ring
    have hcard_le : ((F.filter (fun I ↦ ¬ P I)).card : ℝ) ≤ C₁ * x ^ ((m : ℝ)⁻¹) :=
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
        ((congrArg Nat.cast (card_principalMFullIdealsLE K m x)).trans_le (hcount hx_pos.le))
    calc ∑ I ∈ F.filter (fun I ↦ ¬ P I), f I
        ≤ ∑ _I ∈ F.filter (fun I ↦ ¬ P I), ((m : ℝ) * Real.log (Real.log x)) :=
          Finset.sum_le_sum fun I hI ↦ by
            have hgt : Y < (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) :=
              not_le.mp (Finset.mem_filter.mp hI).2
            dsimp only [f]; linarith [Real.log_le_log hY_pos hgt.le]
      _ = ((F.filter (fun I ↦ ¬ P I)).card : ℝ) * ((m : ℝ) * Real.log (Real.log x)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C₁ * x ^ ((m : ℝ)⁻¹)) * ((m : ℝ) * Real.log (Real.log x)) :=
          mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (Nat.cast_nonneg m) (by linarith))
      _ = C₁ * (m : ℝ) * x ^ ((m : ℝ)⁻¹) * Real.log (Real.log x) := by ring
  exact (add_le_add hE₁ hE₂).trans_eq (by ring)

private theorem isBigO_mFullIntegerHeightCount_sub_idealClassCount {m : ℕ} (hm : 1 ≤ m)
    (hr : 2 ≤ nrRealPlaces K + nrComplexPlaces K) :
    (fun x : ℝ ↦ (mFullIntegerHeightCount K m x : ℝ) -
        ((Nat.card (Units.torsion K) : ℝ) * mFullArchimedeanConst K) *
          (mFullIdealClassCount K m 1 x : ℝ) *
          (Real.log x) ^ (nrRealPlaces K + nrComplexPlaces K - 1))
      =O[Filter.atTop]
    (fun x : ℝ ↦ x ^ ((m : ℝ)⁻¹) * (Real.log x) ^ (nrRealPlaces K + nrComplexPlaces K - 2) *
        Real.log (Real.log x)) := by
  set r : ℕ := nrRealPlaces K + nrComplexPlaces K
  let err : ℝ → ℝ := fun x ↦ x ^ ((m : ℝ)⁻¹) * (Real.log x) ^ (r - 2) * Real.log (Real.log x)
  obtain ⟨C₁, hC₁, hcount⟩ := exists_mFullIdealClassCount_one_le_rpow (K := K) hm
  obtain ⟨C₂, hC₂, hgen⟩ := exists_abs_principalGeneratorHeightCount_sub_le K hr
  obtain ⟨C₃, hC₃, hpoly⟩ :=
    exists_abs_subsetSumPolyEval_sub_le (show 1 ≤ r - 1 by omega)
  let T : ℝ := (Nat.card (Units.torsion K) : ℝ) / Units.regulator K
  have hT_pos : 0 < T :=
    div_pos (Nat.cast_pos.mpr (Units.torsionOrder_pos K)) (Units.regulator_pos K)
  refine IsBigO.of_bound (1 + C₁ * C₂ + T * C₃ * C₁ * (1 + (m : ℝ))) ?_
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 2))] with x hx
  obtain ⟨hx4, hlog3, hloglog2⟩ := exp_exp_two_bounds hx
  have hx1 : 1 ≤ x := by linarith
  have hx2 : 2 ≤ x := by linarith
  let F := principalMFullIdealsLE K m x
  let q : (Ideal (𝓞 K))⁰ → ℝ := fun I ↦
    subsetSumPolyEval (r - 1) (Real.log x) (Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ))
  have herr_ge1 : 1 ≤ err x := by
    dsimp only [err]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx1 (by positivity))
        (one_le_pow₀ (by linarith))) (by linarith)
  have hdiff_gen : |(∑ I ∈ F, (principalGeneratorHeightCount K I x : ℝ)) - T * ∑ I ∈ F, q I| ≤
      C₁ * C₂ * err x := by
    have hrew : (∑ I ∈ F, (principalGeneratorHeightCount K I x : ℝ)) - T * ∑ I ∈ F, q I =
        ∑ I ∈ F, ((principalGeneratorHeightCount K I x : ℝ) -
          (Nat.card (Units.torsion K) : ℝ) * q I / Units.regulator K) := by
      dsimp only [T]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew]
    calc |∑ I ∈ F, _|
        ≤ ∑ I ∈ F, |(principalGeneratorHeightCount K I x : ℝ) -
            (Nat.card (Units.torsion K) : ℝ) * q I / Units.regulator K| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _I ∈ F, (C₂ * (Real.log x) ^ (r - 2)) := Finset.sum_le_sum fun I hI ↦ by
            obtain ⟨hIx, _, hIc⟩ := Finset.mem_filter.mp hI
            exact hgen I ((ClassGroup.mk0_eq_one_iff I.2).mp hIc)
              (max_le (by simpa [TauCeti.mem_normLE] using hIx) hx2)
      _ = (mFullIdealClassCount K m 1 x : ℝ) * (C₂ * (Real.log x) ^ (r - 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [F]; rw [card_principalMFullIdealsLE]
      _ ≤ (C₁ * x ^ ((m : ℝ)⁻¹)) * (C₂ * (Real.log x) ^ (r - 2)) :=
          mul_le_mul_of_nonneg_right (hcount (zero_le_one.trans hx1)) (by positivity)
      _ = C₁ * C₂ * (x ^ ((m : ℝ)⁻¹) * (Real.log x) ^ (r - 2)) := by ring
      _ ≤ C₁ * C₂ * err x := by
          dsimp only [err]
          exact mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_right (by positivity) (by linarith)) (by positivity)
  have hdiff_poly : |T * (∑ I ∈ F, q I) -
      ((Nat.card (Units.torsion K) : ℝ) * mFullArchimedeanConst K) *
        (mFullIdealClassCount K m 1 x : ℝ) * (Real.log x) ^ (r - 1)| ≤
      T * C₃ * C₁ * (1 + (m : ℝ)) * err x := by
    have hconst_eq : ((Nat.card (Units.torsion K) : ℝ) * mFullArchimedeanConst K) *
        (mFullIdealClassCount K m 1 x : ℝ) * (Real.log x) ^ (r - 1) =
        T * ∑ _I ∈ F, (((r - 1).factorial : ℝ)⁻¹ * (Real.log x) ^ (r - 1)) := by
      rw [Finset.sum_const, nsmul_eq_mul, mFullArchimedeanConst_of_two_le hr, mul_inv]
      dsimp only [F, T, r]; rw [card_principalMFullIdealsLE]; ring
    rw [hconst_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos hT_pos]
    have hsub_idx : r - 1 - 1 = r - 2 := by omega
    have hsum_poly : |∑ I ∈ F, (q I - ((r - 1).factorial : ℝ)⁻¹ * (Real.log x) ^ (r - 1))| ≤
        C₃ * (Real.log x) ^ (r - 2) *
          ∑ I ∈ F, (Real.log x - Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)) := by
      calc |∑ I ∈ F, _|
          ≤ ∑ I ∈ F, |q I - ((r - 1).factorial : ℝ)⁻¹ * (Real.log x) ^ (r - 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ I ∈ F, (C₃ * (Real.log x) ^ (r - 2) *
              (Real.log x - Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ))) :=
            Finset.sum_le_sum fun I hI ↦ by
              have h1N : (1 : ℝ) ≤ Ideal.absNorm (I : Ideal (𝓞 K)) :=
                Nat.one_le_cast.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
              have hIx : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x := by
                simpa [TauCeti.mem_normLE] using (Finset.mem_filter.mp hI).1
              simpa only [q, hsub_idx] using hpoly (Real.log_nonneg h1N)
                (Real.log_le_log (lt_of_lt_of_le zero_lt_one h1N) hIx)
        _ = C₃ * (Real.log x) ^ (r - 2) *
              ∑ I ∈ F, (Real.log x - Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)) := by
            rw [← Finset.mul_sum]
    calc T * |∑ I ∈ F, _|
        ≤ T * (C₃ * (Real.log x) ^ (r - 2) *
            (C₁ * (1 + (m : ℝ)) * x ^ ((m : ℝ)⁻¹) * Real.log (Real.log x))) :=
          mul_le_mul_of_nonneg_left (hsum_poly.trans (mul_le_mul_of_nonneg_left
            (sum_log_sub_absNorm_le hC₁ hcount hm hx) (by positivity))) hT_pos.le
      _ = T * C₃ * C₁ * (1 + (m : ℝ)) * err x := by dsimp only [err]; ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans herr_ge1),
    mFullIntegerHeightCount_eq_one_add_sum K m hx1, Nat.cast_add, Nat.cast_one, Nat.cast_sum,
    show (TauCeti.idealsLE K x).filter
      (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.IsMFull m (I : Ideal (𝓞 K)) ∧ ClassGroup.mk0 I = 1) = F
      from rfl]
  set A : ℝ := (∑ I ∈ F, (principalGeneratorHeightCount K I x : ℝ)) - T * ∑ I ∈ F, q I
  set B : ℝ := T * (∑ I ∈ F, q I) -
    ((Nat.card (Units.torsion K) : ℝ) * mFullArchimedeanConst K) *
      (mFullIdealClassCount K m 1 x : ℝ) * (Real.log x) ^ (r - 1)
  have hsplit : (1 : ℝ) + (∑ I ∈ F, (principalGeneratorHeightCount K I x : ℝ)) -
      ((Nat.card (Units.torsion K) : ℝ) * mFullArchimedeanConst K) *
        (mFullIdealClassCount K m 1 x : ℝ) * (Real.log x) ^ (r - 1) = 1 + A + B := by
    dsimp only [A, B]; ring
  rw [hsplit]
  calc |1 + A + B| ≤ (|(1 : ℝ)| + |A|) + |B| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (err x + C₁ * C₂ * err x) + T * C₃ * C₁ * (1 + (m : ℝ)) * err x := by
        rw [abs_one]; linarith
    _ = (1 + C₁ * C₂ + T * C₃ * C₁ * (1 + (m : ℝ))) * err x := by ring

private theorem isBigO_mFullError_mul_log_pow {m r : ℕ} (hm : 1 ≤ m) :
    (fun x : ℝ ↦ (x ^ mFullErrorExp K m * Real.log (x + 1) ^ mFullLogExp K m) *
        (Real.log x) ^ (r - 1)) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((m : ℝ)⁻¹) * (Real.log x) ^ (r - 2) * Real.log (Real.log x)) := by
  set δ : ℝ := (m : ℝ)⁻¹ - mFullErrorExp K m
  have hδ : 0 < δ := sub_pos.mpr (mFullErrorExp_lt_inv hm)
  have hlog_add : (fun x : ℝ ↦ Real.log (x + 1) ^ mFullLogExp K m) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ (δ / 2)) := by
    have h1 := ((isLittleO_log_rpow_rpow_atTop (mFullLogExp K m) (half_pos hδ)).comp_tendsto
      (tendsto_atTop_add_const_right atTop 1 tendsto_id)).isBigO
    refine h1.trans (IsBigO.of_bound ((2 : ℝ) ^ (δ / 2)) ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    dsimp only [Function.comp_apply, id_eq]
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), ← Real.mul_rpow (by norm_num) hx0]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (half_pos hδ).le
  have hlog_pow : (fun x : ℝ ↦ (Real.log x) ^ (r - 1)) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ (δ / 2)) :=
    (isLittleO_log_rpow_rpow_atTop ((r - 1 : ℕ) : ℝ) (half_pos hδ)).isBigO.congr'
      (Eventually.of_forall fun x ↦ Real.rpow_natCast (Real.log x) _) EventuallyEq.rfl
  have hprod : (fun x : ℝ ↦
        (x ^ mFullErrorExp K m * Real.log (x + 1) ^ mFullLogExp K m) * (Real.log x) ^ (r - 1))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ ((m : ℝ)⁻¹)) := by
    refine (((isBigO_refl (fun x : ℝ ↦ x ^ mFullErrorExp K m) atTop).mul hlog_add).mul
      hlog_pow).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]; dsimp only [δ]; ring_nf
  refine hprod.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 2))] with x hx
  obtain ⟨hx4, hlog3, hloglog2⟩ := exp_exp_two_bounds hx
  have h1 : 1 ≤ (Real.log x) ^ (r - 2) * Real.log (Real.log x) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
  have hnn : 0 ≤ x ^ ((m : ℝ)⁻¹) := Real.rpow_nonneg (by linarith) _
  rw [one_mul, Real.norm_of_nonneg hnn, mul_assoc,
    Real.norm_of_nonneg (mul_nonneg hnn (zero_le_one.trans h1))]
  exact le_mul_of_one_le_right hnn h1

/-- **Rank-zero case of the asymptotic count of $m$-full algebraic integers** ($r_1 + r_2 = 1$):
for $1 \le m$ and any number field $K$ with $r_1 + r_2 = 1$,
$$N'_m(x) = \frac{\#\mu_K \, \rho_K \, C_K \, C_{K, m}}{h_K} x^{1/m} (\log x)^{r_1 + r_2 - 1}
  + O\bigl(x^\nu (\log(x + 1))^\mu\bigr).$$ -/
theorem isBigO_mFullIntegerHeightCount_sub_of_add_eq_one {m : ℕ} (hm : 1 ≤ m)
    (hr : nrRealPlaces K + nrComplexPlaces K = 1) :
    (fun x : ℝ ↦ (mFullIntegerHeightCount K m x : ℝ) -
        ((Nat.card (Units.torsion K) : ℝ) * dedekindZeta_residue K *
          mFullArchimedeanConst K * mFullClassConst K m / (classNumber K : ℝ)) *
        x ^ ((m : ℝ)⁻¹) * (Real.log x) ^ (nrRealPlaces K + nrComplexPlaces K - 1))
      =O[Filter.atTop]
    (fun x : ℝ ↦ x ^ mFullErrorExp K m * Real.log (x + 1) ^ mFullLogExp K m) := by
  have h1_bigO : (fun _ : ℝ ↦ (1 : ℝ)) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ mFullErrorExp K m * Real.log (x + 1) ^ mFullLogExp K m) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
    have hrpow1 : 1 ≤ x ^ mFullErrorExp K m := Real.one_le_rpow hx1 (mFullErrorExp_nonneg hm)
    have hlogpow1 : 1 ≤ Real.log (x + 1) ^ mFullLogExp K m :=
      Real.one_le_rpow ((Real.log_exp 1).symm.trans_le
        (Real.log_le_log (Real.exp_pos 1) (by linarith))) (mFullLogExp_nonneg K m)
    rw [one_mul, norm_one,
      Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hrpow1) (zero_le_one.trans hlogpow1))]
    exact one_le_mul_of_one_le_of_one_le hrpow1 hlogpow1
  have hideal := (isBigO_mFullIdealClassCount_one_sub_mFullClassConst (K := K) hm).const_mul_left
    (Nat.card (Units.torsion K) : ℝ)
  refine (h1_bigO.add hideal).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [mFullIntegerHeightCount_eq_of_add_eq_one hr m hx, mFullArchimedeanConst_of_eq_one hr, hr,
    Nat.sub_self, pow_zero]
  push_cast; ring

/-- **Positive-unit-rank case of the asymptotic count of $m$-full algebraic integers**
($r_1 + r_2 \ge 2$): for $1 \le m$ and any number field $K$ with $2 \le r_1 + r_2$,
$$N'_m(x) = \frac{\#\mu_K \, \rho_K \, C_K \, C_{K, m}}{h_K} x^{1/m} (\log x)^{r_1 + r_2 - 1}
  + O\bigl(x^{1/m} (\log x)^{r_1 + r_2 - 2} \log \log x\bigr).$$ -/
theorem isBigO_mFullIntegerHeightCount_sub_of_two_le_add {m : ℕ} (hm : 1 ≤ m)
    (hr : 2 ≤ nrRealPlaces K + nrComplexPlaces K) :
    (fun x : ℝ ↦ (mFullIntegerHeightCount K m x : ℝ) -
        ((Nat.card (Units.torsion K) : ℝ) * dedekindZeta_residue K *
          mFullArchimedeanConst K * mFullClassConst K m / (classNumber K : ℝ)) *
        x ^ ((m : ℝ)⁻¹) * (Real.log x) ^ (nrRealPlaces K + nrComplexPlaces K - 1))
      =O[Filter.atTop]
    (fun x : ℝ ↦ x ^ ((m : ℝ)⁻¹) * (Real.log x) ^ (nrRealPlaces K + nrComplexPlaces K - 2) *
        Real.log (Real.log x)) := by
  set r : ℕ := nrRealPlaces K + nrComplexPlaces K
  have hstep1 := isBigO_mFullIntegerHeightCount_sub_idealClassCount (K := K) hm hr
  have hmul := ((isBigO_mFullIdealClassCount_one_sub_mFullClassConst (K := K) hm).mul
    (isBigO_refl (fun x : ℝ ↦ (Real.log x) ^ (r - 1)) atTop)).const_mul_left
    ((Nat.card (Units.torsion K) : ℝ) * mFullArchimedeanConst K)
  have hstep2 := (hmul.trans (isBigO_mFullError_mul_log_pow (K := K) (r := r) hm)).congr'
    (Eventually.of_forall fun x ↦ show _ = ((Nat.card (Units.torsion K) : ℝ) *
      mFullArchimedeanConst K) * (mFullIdealClassCount K m 1 x : ℝ) * (Real.log x) ^ (r - 1) -
      ((Nat.card (Units.torsion K) : ℝ) * dedekindZeta_residue K *
        mFullArchimedeanConst K * mFullClassConst K m / (classNumber K : ℝ)) *
        x ^ ((m : ℝ)⁻¹) * (Real.log x) ^ (r - 1) by ring) EventuallyEq.rfl
  exact (hstep1.add hstep2).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

/-- **Asymptotic count of $m$-full algebraic integers of bounded Weil height**: for every number
field $K$ and every positive integer $m \ge 1$, the number $N'_m(x)$ of $m$-full elements of
$\mathcal{O}_K$ of relative multiplicative Weil height at most $x$ satisfies
$$N'_m(x) = \frac{\#\mu_K \, \rho_K \, C_K \, C_{K, m}}{h_K}
  x^{1/m} (\log x)^{r_1 + r_2 - 1} + O\bigl(E(x)\bigr),$$
where $C_K$ is `mFullArchimedeanConst K`, $C_{K, m}$ is `mFullClassConst K m`, and $E$ is
`mFullIntegerHeightError K m`. -/
theorem isBigO_mFullIntegerHeightCount_sub {m : ℕ} (hm : 1 ≤ m) :
    (fun x : ℝ ↦ (mFullIntegerHeightCount K m x : ℝ) -
        ((Nat.card (Units.torsion K) : ℝ) * dedekindZeta_residue K *
          mFullArchimedeanConst K * mFullClassConst K m / (classNumber K : ℝ)) *
        x ^ ((m : ℝ)⁻¹) * (Real.log x) ^ (nrRealPlaces K + nrComplexPlaces K - 1))
      =O[Filter.atTop] mFullIntegerHeightError K m := by
  rcases eq_or_lt_of_le (one_le_nrRealPlaces_add_nrComplexPlaces K) with heq | hlt
  · exact (isBigO_mFullIntegerHeightCount_sub_of_add_eq_one hm heq.symm).congr' EventuallyEq.rfl
      (Eventually.of_forall fun x ↦ (mFullIntegerHeightError_of_eq_one heq.symm m x).symm)
  · exact (isBigO_mFullIntegerHeightCount_sub_of_two_le_add hm hlt).congr' EventuallyEq.rfl
      (Eventually.of_forall fun x ↦ (mFullIntegerHeightError_of_two_le hlt m x).symm)

variable (K) in
/-- **Asymptotic count of all algebraic integers of bounded Weil height ($m = 1$ specialization)**:
for every number field $K$, the number of algebraic integers $\alpha \in \mathcal{O}_K$ with
`Height.mulHeight₁ (α : K) ≤ x` satisfies
$$\#\{\alpha \in \mathcal{O}_K : H(\alpha) \le x\} =
  \frac{\#\mu_K \, \rho_K \, C_K}{h_K} x (\log x)^{r_1 + r_2 - 1}
  + O\bigl(\mathrm{mFullIntegerHeightError}\; K\; 1\; x\bigr).$$ -/
theorem isBigO_ringOfIntegers_mulHeight₁_le_sub :
    (fun x : ℝ ↦ (({α : 𝓞 K | Height.mulHeight₁ (α : K) ≤ x}).ncard : ℝ) -
        ((Nat.card (Units.torsion K) : ℝ) * dedekindZeta_residue K *
          mFullArchimedeanConst K / (classNumber K : ℝ)) *
        x * (Real.log x) ^ (nrRealPlaces K + nrComplexPlaces K - 1))
      =O[Filter.atTop] mFullIntegerHeightError K 1 := by
  refine (isBigO_mFullIntegerHeightCount_sub (K := K) (le_refl (1 : ℕ))).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [mFullIntegerHeightCount_one_eq, mFullClassConst_one, mul_one, Nat.cast_one, inv_one,
    Real.rpow_one]
end MainAsymptotic

/-! ### 4. Concrete Instantiations Across Archimedean Regimes and Nontrivial Class Groups -/

section ConcreteExamples
private theorem nrRealPlaces_add_nrComplexPlaces_rat : nrRealPlaces ℚ + nrComplexPlaces ℚ = 1 := by
  rw [← InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]; exact Fintype.card_unique
private theorem card_torsion_rat : Nat.card (Units.torsion ℚ) = 2 := by
  simpa only [Units.torsionOrder] using
    TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal Rat.isReal_infinitePlace

/-- Over $\mathbb{Q}$ ($x \ge 1$), every positive $m$-full integer contributes its two signs
$\pm n$ together with $0$, so `mFullIntegerHeightCount ℚ m x = 1 + 2 * Nat.mFullCount m x`. -/
theorem mFullIntegerHeightCount_rat_eq (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    mFullIntegerHeightCount ℚ m x = 1 + 2 * Nat.mFullCount m x := by
  have h1 : mFullIdealClassCount ℚ m 1 x = mFullIdealCount ℚ m x := by
    apply Nat.cast_injective (R := ℝ)
    rw [mFullIdealClassCount_cast_eq_sum, mFullIdealCount_cast_eq_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hprinc : (I : Ideal (𝓞 ℚ)).IsPrincipal :=
      ⟨(Ideal.absNorm (I : Ideal (𝓞 ℚ)) : 𝓞 ℚ), by
        rw [Ideal.submodule_span_eq, Rat.RingOfIntegers.ideal_span_absNorm_eq_self]⟩
    simp [idealClassInd_def, (ClassGroup.mk0_eq_one_iff I.2).mpr hprinc]
  rw [mFullIntegerHeightCount_eq_of_add_eq_one nrRealPlaces_add_nrComplexPlaces_rat m hx,
    card_torsion_rat, h1, ← Nat.mFullCount_eq_mFullIdealCount_rat (zero_le_one.trans hx)]

/-- Concrete benchmark check on $\mathcal{O}_{\mathbb{Q}}$: $(8 : \mathcal{O}_{\mathbb{Q}})$ is
$2$-full, $(6 : \mathcal{O}_{\mathbb{Q}})$ is not $2$-full, and there are $9$ squarefull rational
integers of Weil height at most $10$ ($\{0, \pm 1, \pm 4, \pm 8, \pm 9\}$). -/
theorem isMFull_rat_benchmarks :
    RingOfIntegers.IsMFull 2 (8 : 𝓞 ℚ) ∧ ¬ RingOfIntegers.IsMFull 2 (6 : 𝓞 ℚ) ∧
      mFullIntegerHeightCount ℚ 2 10 = 9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (8 : 𝓞 ℚ) = (2 : 𝓞 ℚ) ^ 3 by norm_num]
    exact (RingOfIntegers.isMFull_pow_self 3 (2 : 𝓞 ℚ)).mono (by decide : 2 ≤ 3)
  · intro h6
    let e := Rat.ringOfIntegersEquiv
    have hp2 : (Ideal.span {(2 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
    have hq2_eq : Ideal.span {(2 : 𝓞 ℚ)} = Ideal.comap e.toRingHom (Ideal.span {(2 : ℤ)}) := by
      ext z; simp only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, Ideal.mem_span_singleton,
        ← map_dvd_iff e, map_ofNat]; rfl
    have hle : Ideal.span {(6 : 𝓞 ℚ)} ≤ Ideal.span {(2 : 𝓞 ℚ)} := by
      rw [Ideal.span_singleton_le_span_singleton, ← map_dvd_iff e, map_ofNat, map_ofNat]; decide
    have hpow := (Ideal.isMFull_iff.mp (RingOfIntegers.isMFull_iff.mp h6)) _
      (hq2_eq ▸ Ideal.IsPrime.comap e.toRingHom) hle
    rw [Ideal.span_singleton_pow, show (2 : 𝓞 ℚ) ^ 2 = 4 by norm_num,
      Ideal.span_singleton_le_span_singleton, ← map_dvd_iff e, map_ofNat, map_ofNat] at hpow
    omega
  · rw [mFullIntegerHeightCount_rat_eq 2 (by norm_num), Nat.isMFull_two_eight_and_not_six.2.2]

/-- **Rational specialization of `isBigO_mFullIntegerHeightCount_sub`**: for $1 \le m$, the number
of $m$-full rational integers in $\mathcal{O}_{\mathbb{Q}}$ of Weil height at most $x$ satisfies
$$N'_m(x) = 2 x^{1/m} \prod_p \left(1 + \sum_{i = m + 1}^{2m - 1} p^{-i/m}\right)
  + O\bigl(x^{1 / (m + 1)}\bigr).$$ -/
theorem isBigO_mFullIntegerHeightCount_rat_sub {m : ℕ} (hm : 1 ≤ m) :
    (fun x : ℝ ↦ (mFullIntegerHeightCount ℚ m x : ℝ) -
        2 * x ^ ((m : ℝ)⁻¹) *
          ∏' p : Nat.Primes,
            (1 + ∑ i ∈ Finset.Icc (m + 1) (2 * m - 1), (p : ℝ) ^ (-(i : ℝ) / (m : ℝ))))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ ((1 : ℝ) / ((m : ℝ) + 1))) := by
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / ((m : ℝ) + 1))) := by
    refine IsBigO.of_bound 1 ?_; filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hrpow : 1 ≤ x ^ ((1 : ℝ) / ((m : ℝ) + 1)) := Real.one_le_rpow hx (by positivity)
    rw [one_mul, norm_one, Real.norm_of_nonneg (zero_le_one.trans hrpow)]; exact hrpow
  refine (h1.add ((Nat.isBigO_mFullCount_sub hm).const_mul_left 2)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [mFullIntegerHeightCount_rat_eq m hx]; push_cast; ring

/-- Non-rational element-level benchmark in $\mathcal{O}_{\mathbb{Q}(i)}$: for the split Gaussian
prime generator $\pi = 2 + i$ of norm $5$, $\pi^2$ is $2$-full whereas $\pi$ is not $2$-full. -/
theorem exists_gaussian_isMFull_sq_and_not_isMFull :
    ∃ π : 𝓞 GaussianField, Ideal.span {π} = (gaussianPrimePos : Ideal (𝓞 GaussianField)) ∧
      RingOfIntegers.IsMFull 2 (π ^ 2) ∧ ¬ RingOfIntegers.IsMFull 2 π := by
  obtain ⟨π, hπ'⟩ := isPrincipal_gaussianPrimePos; rw [Ideal.submodule_span_eq] at hπ'
  refine ⟨π, hπ'.symm, RingOfIntegers.isMFull_pow_self 2 π, fun hfull ↦ ?_⟩
  have hnorm5 := absNorm_gaussianPrimePos
  have hprime : (gaussianPrimePos : Ideal (𝓞 GaussianField)).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by rw [hnorm5]; exact Nat.prime_five)
  have hle :=
    (Ideal.isMFull_iff.mp (hπ'.symm ▸ RingOfIntegers.isMFull_iff.mp hfull)) _ hprime le_rfl
  have hdvd := map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hle)
  rw [map_pow, hnorm5] at hdvd; omega

/-- **Gaussian field instantiation ($K = \mathbb{Q}(i)$, $r_1 + r_2 = 1$, $\#\mu_K = 4$,
$m = 2$)**: instantiates `isBigO_mFullIntegerHeightCount_sub` with strictly positive leading
constant $4 \rho_{\mathbb{Q}(i)} C_{\mathbb{Q}(i), 2}$ and error $O(x^{1/3})$. -/
theorem isBigO_mFullIntegerHeightCount_gaussianField_two_sub :
    0 < 4 * dedekindZeta_residue GaussianField * mFullClassConst GaussianField 2 ∧
      (fun x : ℝ ↦ (mFullIntegerHeightCount GaussianField 2 x : ℝ) -
          (4 * dedekindZeta_residue GaussianField * mFullClassConst GaussianField 2) *
            x ^ ((2 : ℝ)⁻¹))
        =O[Filter.atTop] (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3)) := by
  let θ : 𝓞 GaussianField := integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -1))
  have hmin : minpoly ℤ θ = Polynomial.X ^ 2 + 1 := by
    rw [QuadraticAlgebra.minpoly_integralSqrt_omega, map_neg, map_one, sub_neg_eq_add]
  have hdeg : Module.finrank ℚ GaussianField = 2 := QuadraticAlgebra.finrank_eq_two ((-1 : ℤ) : ℚ) 0
  have hcls : classNumber GaussianField = 1 :=
    TauCeti.NumberField.GaussianRationals.classNumber_eq_one hmin
      (QuadraticAlgebra.adjoin_integralSqrt_omega (d := -1))
  refine ⟨mul_pos (mul_pos (by norm_num) (dedekindZeta_residue_pos GaussianField))
    (mFullClassConst_pos GaussianField (by decide : 1 ≤ 2)), ?_⟩
  refine (isBigO_mFullIntegerHeightCount_sub (K := GaussianField) (by decide : 1 ≤ 2)).congr'
    (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · rw [card_torsion_gaussianField,
      mFullArchimedeanConst_of_eq_one nrRealPlaces_add_nrComplexPlaces_gaussianField, hcls,
      nrRealPlaces_add_nrComplexPlaces_gaussianField]; norm_num
  · rw [mFullIntegerHeightError_of_eq_one nrRealPlaces_add_nrComplexPlaces_gaussianField,
      mFullErrorExp_of_le (by omega : Module.finrank ℚ GaussianField ≤ 2 + 1),
      mFullLogExp_of_ne (by omega : Module.finrank ℚ GaussianField ≠ 2 + 1)]; norm_num

/-- The real quadratic field $\mathbb{Q}(\sqrt{2})$ has $r_1 + r_2 = 2$ infinite places. -/
theorem nrRealPlaces_add_nrComplexPlaces_realQuadraticTwo :
    nrRealPlaces RealQuadraticTwo + nrComplexPlaces RealQuadraticTwo = 2 := by
  have hdeg : Module.finrank ℚ RealQuadraticTwo = 2 :=
    QuadraticAlgebra.finrank_eq_two ((2 : ℤ) : ℚ) 0
  have hcard := InfinitePlace.card_add_two_mul_card_eq_rank RealQuadraticTwo
  have hge := two_le_nrRealPlaces_add_nrComplexPlaces_realQuadraticTwo; omega

/-- **Real quadratic instantiation ($K = \mathbb{Q}(\sqrt{2})$, $r_1 + r_2 = 2$, $m = 2$)**:
instantiates the positive-unit-rank branch `isBigO_mFullIntegerHeightCount_sub_of_two_le_add` and
`isBigO_mFullIntegerHeightCount_sub` with strictly positive leading constant and error
$O(x^{1/2} \log \log x)$. -/
theorem isBigO_mFullIntegerHeightCount_realQuadraticTwo_two_sub :
    0 < (Nat.card (Units.torsion RealQuadraticTwo) : ℝ) * dedekindZeta_residue RealQuadraticTwo *
        (Units.regulator RealQuadraticTwo)⁻¹ * mFullClassConst RealQuadraticTwo 2 /
        (classNumber RealQuadraticTwo : ℝ) ∧
      (fun x : ℝ ↦ (mFullIntegerHeightCount RealQuadraticTwo 2 x : ℝ) -
          ((Nat.card (Units.torsion RealQuadraticTwo) : ℝ) *
            dedekindZeta_residue RealQuadraticTwo *
            (Units.regulator RealQuadraticTwo)⁻¹ * mFullClassConst RealQuadraticTwo 2 /
            (classNumber RealQuadraticTwo : ℝ)) *
          x ^ ((2 : ℝ)⁻¹) * Real.log x)
        =O[Filter.atTop] (fun x : ℝ ↦ x ^ ((2 : ℝ)⁻¹) * Real.log (Real.log x)) := by
  have hr2 := nrRealPlaces_add_nrComplexPlaces_realQuadraticTwo
  have harch : mFullArchimedeanConst RealQuadraticTwo = (Units.regulator RealQuadraticTwo)⁻¹ := by
    rw [mFullArchimedeanConst_of_two_le (by omega : 2 ≤ _), hr2]; norm_num
  have hpos := mFullIntegerLeadingCoeff_pos RealQuadraticTwo (by decide : 1 ≤ 2)
  rw [harch] at hpos; refine ⟨hpos, (isBigO_mFullIntegerHeightCount_sub (K := RealQuadraticTwo)
    (by decide : 1 ≤ 2)).congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)⟩
  · rw [harch, hr2]; norm_num
  · rw [mFullIntegerHeightError_of_two_le (by omega : 2 ≤ _), hr2]; norm_num
/-- In $K = \mathbb{Q}(\sqrt{-5})$, the ideal class group has order $2$ and nontrivial $2$-torsion
$\#\mathrm{Cl}(K)[2] = 2$, with $r_1 + r_2 = 1$. -/
theorem invariants_quadraticNegFive :
    let L := QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0
    classNumber L = 2 ∧ Nat.card (classGroupTorsion L 2) = 2 ∧
      nrRealPlaces L + nrComplexPlaces L = 1 := by
  intro L; have hcls : classNumber L = 2 := TauCeti.NumberField.SqrtNegFive.classNumber_eq_two
  have htc : IsTotallyComplex L :=
    (QuadraticAlgebra.isTotallyComplex_iff (a := ((-5 : ℤ) : ℚ))).mpr (by norm_num)
  have hr0 : nrRealPlaces L = 0 := IsTotallyComplex.nrRealPlaces_eq_zero (K := L)
  have hdeg : Module.finrank ℚ L = 2 := QuadraticAlgebra.finrank_eq_two ((-5 : ℤ) : ℚ) 0
  have hcard := InfinitePlace.card_add_two_mul_card_eq_rank L
  have htors_top : classGroupTorsion L 2 = ⊤ := by
    ext c; simp only [mem_classGroupTorsion_iff, Subgroup.mem_top, iff_true]
    exact (hcls : Fintype.card (ClassGroup (𝓞 L)) = 2) ▸ pow_card_eq_one
  refine ⟨hcls, ?_, by omega⟩; rw [htors_top]
  exact (Nat.card_congr Subgroup.topEquiv.toEquiv).trans
    ((Nat.card_eq_fintype_card (α := ClassGroup (𝓞 L))).trans hcls)
/-- **Nontrivial class-group instantiation for ideal counting ($K = \mathbb{Q}(\sqrt{-5})$,
$h_K = 2$, $m = 2$)**: instantiates `isBigO_mFullIdealClassCount_sub` on a number field with
nontrivial $2$-torsion class group (`#Cl(K)[2] = h_K = 2`). -/
theorem isBigO_mFullIdealClassCount_negFive_two_sub
    (c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))) :
    let L := QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0
    (fun x : ℝ ↦ (mFullIdealClassCount L 2 c x : ℝ) -
        x ^ ((2 : ℝ)⁻¹) * dedekindZeta_residue L *
          ∑' I : {I : (Ideal (𝓞 L))⁰ //
              I ∈ mResidueIdeals L 2 ∧ ∃ u : ClassGroup (𝓞 L), ClassGroup.mk0 I = c * u ^ 2},
            (Ideal.absNorm (I.1 : Ideal (𝓞 L)) : ℝ) ^ (-(1 : ℝ) / 2))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3)) := by
  intro L; obtain ⟨hcls, htors, _⟩ := invariants_quadraticNegFive
  have hdeg : Module.finrank ℚ L = 2 := QuadraticAlgebra.finrank_eq_two ((-5 : ℤ) : ℚ) 0
  refine (isBigO_mFullIdealClassCount_sub (K := L) (by decide : 2 ≤ 2) c).congr'
    (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · rw [htors, hcls]; norm_num
  · rw [mFullErrorExp_of_le (by omega : Module.finrank ℚ L ≤ 2 + 1),
      mFullLogExp_of_ne (by omega : Module.finrank ℚ L ≠ 2 + 1)]; norm_num
/-- **Nontrivial class-group instantiation for algebraic integer counting
($K = \mathbb{Q}(\sqrt{-5})$, $h_K = 2$, $\#\mathrm{Cl}(K)[2] = 2$, $m = 2$)**: instantiates
`isBigO_mFullIntegerHeightCount_sub` with strictly positive leading constant and error
$O(x^{1/3})$. -/
theorem isBigO_mFullIntegerHeightCount_negFive_two_sub :
    let L := QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0
    0 < (Nat.card (Units.torsion L) : ℝ) * dedekindZeta_residue L * mFullClassConst L 2 / 2 ∧
      (fun x : ℝ ↦ (mFullIntegerHeightCount L 2 x : ℝ) -
          ((Nat.card (Units.torsion L) : ℝ) * dedekindZeta_residue L * mFullClassConst L 2 / 2) *
          x ^ ((2 : ℝ)⁻¹))
        =O[Filter.atTop] (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3)) := by
  intro L; obtain ⟨hcls, _, hr1⟩ := invariants_quadraticNegFive
  have hdeg : Module.finrank ℚ L = 2 := QuadraticAlgebra.finrank_eq_two ((-5 : ℤ) : ℚ) 0
  have hpos := mFullIntegerLeadingCoeff_pos L (by decide : 1 ≤ 2)
  rw [mFullArchimedeanConst_of_eq_one hr1, mul_one, hcls, Nat.cast_ofNat] at hpos
  refine ⟨hpos, (isBigO_mFullIntegerHeightCount_sub (K := L) (by decide : 1 ≤ 2)).congr'
    (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)⟩
  · rw [mFullArchimedeanConst_of_eq_one hr1, hcls, hr1]; norm_num
  · rw [mFullIntegerHeightError_of_eq_one hr1,
      mFullErrorExp_of_le (by omega : Module.finrank ℚ L ≤ 2 + 1),
      mFullLogExp_of_ne (by omega : Module.finrank ℚ L ≠ 2 + 1)]; norm_num
end ConcreteExamples
end Papers.arxiv_2610_12543
end
