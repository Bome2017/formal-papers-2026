module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithat Konuralp Demir, "Foundations and
   Classification of Invariant Subalgebras of Grassmann Algebra", arXiv:2603.09766,
   https://arxiv.org/abs/2603.09766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09766.InvariantSubalgebras
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Formal Counterexamples for Source Discrepancies and Standing-Hypothesis Witnesses

Explicit, machine-checked counterexamples on genuine exterior algebras over arbitrary
characteristic-zero fields `K` (including algebraically closed fields of characteristic zero such
as `AlgebraicClosure ℚ`), demonstrating two mathematical discrepancies in `arXiv:2603.09766v1`:

1. **Lower summation bound in `A_{odd}` (`sec2_exteriorAlgebra.tex:22`)**:
   Summing `A_{2i+1}` from `i = 1` omits the degree-`1` subspace `A_1 = V`, so
   `A_{even} ⊔ A_{odd} ≠ ⊤` whenever `dim(V) ≥ 1`, falsifying `A = A_{even} ⊕ A_{odd}` at
   `sec2_exteriorAlgebra.tex:29`.
2. **Missing `+2`-closure and scalar summand in Theorem 5.30(b) (`sec5_properties.tex:350-367`)**:
   In dimension `n = 6` over any characteristic-zero field `K` with `j = 3`, `S = {3}`, and
   `i = 4`, the side condition `{s + i | s ∈ S, s + i ≤ n} ⊆ S` holds vacuously (`3 + 4 = 7 > 6`),
   yet neither the literal subspace `A_3 ⊕ A_4 ⊕ A_6` (which lacks `1 ∈ A_0`) nor its unital
   subalgebra completion `A_0 ⊕ A_3 ⊕ A_4 ⊕ A_6` is invariant under `Aut_K(⋀^*(K^6))`, because
   the cubic shift automorphism `e_0 ↦ e_0 + e_3 ∧ e_4 ∧ e_5` maps `e_0 ∧ e_1 ∧ e_2 ∈ A_3` to
   `e_0 ∧ e_1 ∧ e_2 + e_1 ∧ e_2 ∧ e_3 ∧ e_4 ∧ e_5`, which has a nonzero degree-`5` component.

## Main declarations

* `Papers.«arxiv-2603.09766».paperLiteralOddSubmodule`: literal `i ≥ 1` sum from
  `sec2_exteriorAlgebra.tex:22`.
* `Papers.«arxiv-2603.09766».paperLiteralOdd_misses_grade_one`: proof over any field `K` that
  `e_0 ∈ A_1` is nonzero and missed by `A_{even} ⊔ paperLiteralOddSubmodule` on `⋀^*(K^1)`.
* `Papers.«arxiv-2603.09766».paperLiteralCandidateB6`: literal candidate subspace
  `A_3 ⊔ A_4 ⊔ A_6` from Theorem 5.30(b) for `n = 6, j = 3, S = {3}, i = 4`.
* `Papers.«arxiv-2603.09766».paperLiteralCandidateB6Unital`: unital completion
  `A_0 ⊔ A_3 ⊔ A_4 ⊔ A_6`.
* `Papers.«arxiv-2603.09766».paperLiteralCandidateB6UnitalSubalgebra`: subalgebra realization of
  `A_0 ⊔ A_3 ⊔ A_4 ⊔ A_6`.
* `Papers.«arxiv-2603.09766».cubicShiftAut6`: `K`-algebra automorphism of
  `ExteriorAlgebra K (Fin 6 → K)` sending `e_0 ↦ e_0 + e_3 ∧ e_4 ∧ e_5` and fixing `e_r` for
  `r ≠ 0`.
* `Papers.«arxiv-2603.09766».paperLiteralCandidateB6_not_aut_invariant`: proof over any
  characteristic-zero field `K` that `cubicShiftAut6` maps `e_0 ∧ e_1 ∧ e_2` outside both
  `paperLiteralCandidateB6` and `paperLiteralCandidateB6Unital`.
* `Papers.«arxiv-2603.09766».paperLiteralCandidateB6UnitalSubalgebra_not_invariant`: proof that
  `paperLiteralCandidateB6UnitalSubalgebra K` is non-scalar (`≠ ⊥`) yet not `Aut`-invariant.
* `Papers.«arxiv-2603.09766».algClosed_charZero_errata_and_classification_witness`: joint
  standing-hypothesis witness over `AlgebraicClosure ℚ` (`IsAlgClosed`, `CharZero`,
  `FiniteDimensional`) verifying both errata and the sharp even-type / mixed-type classification.

## Source correspondence

Formalizes counterexamples to `sec2_exteriorAlgebra.tex:22,29` and `sec5_properties.tex:350-367`
of `arXiv:2603.09766v1`.

## Formalization notes

See `README.md#formalization-notes` for mathematical commentary and sharp repairs.
-/

public section

namespace Papers.arxiv_2603_09766

section HomogeneousComponents

private lemma decompose_coe_eq_zero_of_mem_exteriorGrade {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {k m : ℕ} (hkm : k ≠ m) {x : ExteriorAlgebra R M}
    (hx : x ∈ exteriorGrade R M k) :
    (DirectSum.decompose (exteriorGrade R M) x m : ExteriorAlgebra R M) = 0 := by
  have hdz :
      DirectSum.decompose (exteriorGrade R M) (⟨x, hx⟩ : exteriorGrade R M k) =
        DirectSum.of (fun d => exteriorGrade R M d) k ⟨x, hx⟩ :=
    DirectSum.decompose_coe (exteriorGrade R M) ⟨x, hx⟩
  change (DirectSum.decompose (exteriorGrade R M)
    ((⟨x, hx⟩ : exteriorGrade R M k) : ExteriorAlgebra R M) m : ExteriorAlgebra R M) = 0
  rw [hdz, DirectSum.of_eq_of_ne _ _ _ hkm.symm, Submodule.coe_zero]

private lemma decompose_coe_eq_self_of_mem_exteriorGrade {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {k : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ exteriorGrade R M k) :
    (DirectSum.decompose (exteriorGrade R M) x k : ExteriorAlgebra R M) = x := by
  have hdz :
      DirectSum.decompose (exteriorGrade R M) (⟨x, hx⟩ : exteriorGrade R M k) =
        DirectSum.of (fun d => exteriorGrade R M d) k ⟨x, hx⟩ :=
    DirectSum.decompose_coe (exteriorGrade R M) ⟨x, hx⟩
  change (DirectSum.decompose (exteriorGrade R M)
    ((⟨x, hx⟩ : exteriorGrade R M k) : ExteriorAlgebra R M) k : ExteriorAlgebra R M) = x
  rw [hdz, DirectSum.of_eq_same]

private lemma decompose_coe_add {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (m : ℕ) (x y : ExteriorAlgebra R M) :
    (DirectSum.decompose (exteriorGrade R M) (x + y) m : ExteriorAlgebra R M) =
      (DirectSum.decompose (exteriorGrade R M) x m : ExteriorAlgebra R M) +
        (DirectSum.decompose (exteriorGrade R M) y m : ExteriorAlgebra R M) := by
  change ((DirectSum.decomposeAddEquiv (exteriorGrade R M)) (x + y) m : ExteriorAlgebra R M) = _
  rw [map_add, DirectSum.add_apply, Submodule.coe_add,
    DirectSum.decomposeAddEquiv_apply, DirectSum.decomposeAddEquiv_apply]

end HomogeneousComponents

section OddGradingLowerBoundErratum

/-- The literal odd-grade submodule from `sec2_exteriorAlgebra.tex:22`, where the summation index
`i` starts at `1` instead of `0`, omitting grade `1`. -/
@[expose]
def paperLiteralOddSubmodule (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Submodule R (ExteriorAlgebra R M) :=
  ⨆ (i : ℕ) (_ : 1 ≤ i), exteriorGrade R M (2 * i + 1)

theorem paperLiteralOddSubmodule_def (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    paperLiteralOddSubmodule R M = ⨆ (i : ℕ) (_ : 1 ≤ i), exteriorGrade R M (2 * i + 1) :=
  rfl

private lemma mem_exteriorEven_imp_mem_iSup_even {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {u : ExteriorAlgebra R M} (hu : u ∈ (exteriorEven R M).toSubmodule) :
    u ∈ ⨆ i : ℕ, exteriorGrade R M (2 * i) := by
  let S : Submodule R (ExteriorAlgebra R M) := ⨆ i : ℕ, exteriorGrade R M (2 * i)
  have hS_le : S ≤ (exteriorEven R M).toSubmodule :=
    iSup_le (exteriorGrade_two_mul_le_exteriorEven R M)
  have hS_sup : S ⊔ exteriorOdd R M = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    induction x using DirectSum.Decomposition.inductionOn (exteriorGrade R M) with
    | zero => exact Submodule.zero_mem _
    | add _ _ hx hy => exact Submodule.add_mem _ hx hy
    | @homogeneous k y =>
      rcases Nat.even_or_odd k with ⟨i, hk⟩ | ⟨i, hk⟩
      · have hmem : (y : ExteriorAlgebra R M) ∈ exteriorGrade R M (2 * i) := by
          have hk' : k = 2 * i := by omega
          exact hk' ▸ y.2
        exact Submodule.mem_sup_left (le_iSup (fun j : ℕ => exteriorGrade R M (2 * j)) i hmem)
      · have hmem : (y : ExteriorAlgebra R M) ∈ exteriorGrade R M (2 * i + 1) := hk ▸ y.2
        exact Submodule.mem_sup_right (exteriorGrade_two_mul_add_one_le_exteriorOdd R M i hmem)
  have hu_top : u ∈ S ⊔ exteriorOdd R M := hS_sup ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at hu_top
  obtain ⟨s, hs, o, ho, rfl⟩ := hu_top
  have ho_even : o ∈ (exteriorEven R M).toSubmodule := by
    have hsub : (s + o) - s ∈ (exteriorEven R M).toSubmodule :=
      Submodule.sub_mem _ hu (hS_le hs)
    simpa only [add_sub_cancel_left] using hsub
  have ho_zero : o = 0 :=
    (Submodule.disjoint_def.mp (exteriorEven_disjoint_exteriorOdd R M)) o ho_even ho
  simpa only [ho_zero, add_zero] using hs

private lemma decompose_one_eq_zero_of_mem_sup_paperLiteralOdd {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {y : ExteriorAlgebra R M}
    (hy : y ∈ (exteriorEven R M).toSubmodule ⊔ paperLiteralOddSubmodule R M) :
    (DirectSum.decompose (exteriorGrade R M) y 1 : ExteriorAlgebra R M) = 0 := by
  rw [Submodule.mem_sup] at hy
  obtain ⟨u, hu, v, hv, rfl⟩ := hy
  rw [decompose_coe_add]
  have hu0 : (DirectSum.decompose (exteriorGrade R M) u 1 : ExteriorAlgebra R M) = 0 := by
    have hu' := mem_exteriorEven_imp_mem_iSup_even hu
    clear hu
    induction hu' using Submodule.iSup_induction' with
    | mem i z hz => exact decompose_coe_eq_zero_of_mem_exteriorGrade (by omega) hz
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ => rw [decompose_coe_add, ih₁, ih₂, add_zero]
  have hv0 : (DirectSum.decompose (exteriorGrade R M) v 1 : ExteriorAlgebra R M) = 0 := by
    rw [paperLiteralOddSubmodule_def] at hv
    induction hv using Submodule.iSup_induction' with
    | mem i w hw =>
      induction hw using Submodule.iSup_induction' with
      | mem h1 z hz => exact decompose_coe_eq_zero_of_mem_exteriorGrade (by omega) hz
      | zero => simp
      | add v₁ v₂ _ _ ih₁ ih₂ => rw [decompose_coe_add, ih₁, ih₂, add_zero]
    | zero => simp
    | add v₁ v₂ _ _ ih₁ ih₂ => rw [decompose_coe_add, ih₁, ih₂, add_zero]
  rw [hu0, hv0, add_zero]

/-- Counterexample to `sec2_exteriorAlgebra.tex:22,29` over any field `K` (including algebraically
closed fields of characteristic zero): on `ExteriorAlgebra K (Fin 1 → K)`, the basis vector
`x = ExteriorAlgebra.ι K (Pi.basisFun K (Fin 1) 0)` is nonzero and lies in
`exteriorGrade K (Fin 1 → K) 1`, yet `x ∉ (exteriorEven K (Fin 1 → K)).toSubmodule ⊔
paperLiteralOddSubmodule K (Fin 1 → K)`, so `A_{even} ⊔ A_{odd} ≠ ⊤`. -/
theorem paperLiteralOdd_misses_grade_one (K : Type*) [Field K] :
    let x : ExteriorAlgebra K (Fin 1 → K) :=
      ExteriorAlgebra.ι K (Pi.basisFun K (Fin 1) 0)
    x ≠ 0 ∧
    x ∈ exteriorGrade K (Fin 1 → K) 1 ∧
    x ∉ (exteriorEven K (Fin 1 → K)).toSubmodule ⊔ paperLiteralOddSubmodule K (Fin 1 → K) ∧
    (exteriorEven K (Fin 1 → K)).toSubmodule ⊔ paperLiteralOddSubmodule K (Fin 1 → K) ≠ ⊤ := by
  intro x
  have hx_ne : x ≠ 0 := by
    dsimp only [x]
    rw [ne_eq, ExteriorAlgebra.ι_eq_zero_iff]
    exact (Pi.basisFun K (Fin 1)).ne_zero 0
  have hx_mem : x ∈ exteriorGrade K (Fin 1 → K) 1 := by
    rw [exteriorGrade_one_eq_range_ι]
    exact ⟨Pi.basisFun K (Fin 1) 0, rfl⟩
  have hx_notMem :
      x ∉ (exteriorEven K (Fin 1 → K)).toSubmodule ⊔ paperLiteralOddSubmodule K (Fin 1 → K) := by
    intro hmem
    have h0 := decompose_one_eq_zero_of_mem_sup_paperLiteralOdd hmem
    have hself := decompose_coe_eq_self_of_mem_exteriorGrade hx_mem
    exact hx_ne (hself.symm.trans h0)
  refine ⟨hx_ne, hx_mem, hx_notMem, ?_⟩
  intro htop
  apply hx_notMem
  rw [htop]
  exact Submodule.mem_top

end OddGradingLowerBoundErratum

section InvariantClassificationErratum

/-- The candidate subspace `A_3 ⊔ A_4 ⊔ A_6` in dimension `n = 6` over `K` for `j = 3`,
`S = {3}`, and `i = 4` without the degree-`0` scalar summand or `+2`-step odd closure. -/
@[expose]
def paperLiteralCandidateB6 (K : Type*) [CommRing K] :
    Submodule K (ExteriorAlgebra K (Fin 6 → K)) :=
  exteriorGrade K (Fin 6 → K) 3 ⊔ exteriorGrade K (Fin 6 → K) 4 ⊔
    exteriorGrade K (Fin 6 → K) 6

theorem paperLiteralCandidateB6_def (K : Type*) [CommRing K] :
    paperLiteralCandidateB6 K =
      exteriorGrade K (Fin 6 → K) 3 ⊔ exteriorGrade K (Fin 6 → K) 4 ⊔
        exteriorGrade K (Fin 6 → K) 6 :=
  rfl

/-- Unital completion `A_0 ⊔ A_3 ⊔ A_4 ⊔ A_6` obtained by adjoining the scalar summand `A_0 = K`
to `paperLiteralCandidateB6 K`. -/
@[expose]
def paperLiteralCandidateB6Unital (K : Type*) [CommRing K] :
    Submodule K (ExteriorAlgebra K (Fin 6 → K)) :=
  exteriorGrade K (Fin 6 → K) 0 ⊔ paperLiteralCandidateB6 K

theorem paperLiteralCandidateB6Unital_def (K : Type*) [CommRing K] :
    paperLiteralCandidateB6Unital K =
      exteriorGrade K (Fin 6 → K) 0 ⊔ paperLiteralCandidateB6 K :=
  rfl

/-- Unital `K`-subalgebra realization of `A_0 ⊔ A_3 ⊔ A_4 ⊔ A_6` in
`ExteriorAlgebra K (Fin 6 → K)`. -/
noncomputable def paperLiteralCandidateB6UnitalSubalgebra (K : Type*) [Field K] :
    Subalgebra K (ExteriorAlgebra K (Fin 6 → K)) where
  carrier := paperLiteralCandidateB6Unital K
  add_mem' hx hy := (paperLiteralCandidateB6Unital K).add_mem hx hy
  zero_mem' := (paperLiteralCandidateB6Unital K).zero_mem
  one_mem' := by
    change (1 : ExteriorAlgebra K (Fin 6 → K)) ∈ paperLiteralCandidateB6Unital K
    rw [paperLiteralCandidateB6Unital_def]
    exact Submodule.mem_sup_left (exteriorGrade_zero_eq_range_algebraMap K (Fin 6 → K) ▸ ⟨1, rfl⟩)
  algebraMap_mem' r := by
    change algebraMap K (ExteriorAlgebra K (Fin 6 → K)) r ∈ paperLiteralCandidateB6Unital K
    rw [paperLiteralCandidateB6Unital_def]
    exact Submodule.mem_sup_left (exteriorGrade_zero_eq_range_algebraMap K (Fin 6 → K) ▸ ⟨r, rfl⟩)
  mul_mem' {x y} hx hy := by
    change x ∈ paperLiteralCandidateB6Unital K at hx
    change y ∈ paperLiteralCandidateB6Unital K at hy
    change x * y ∈ paperLiteralCandidateB6Unital K
    have hmul_B6 :
        paperLiteralCandidateB6 K * paperLiteralCandidateB6 K ≤ paperLiteralCandidateB6 K := by
      have hfin : Module.finrank K (Fin 6 → K) = 6 := Module.finrank_fin_fun K
      have hvan : ∀ a b : ℕ, 6 < a + b →
          exteriorGrade K (Fin 6 → K) a * exteriorGrade K (Fin 6 → K) b ≤
            paperLiteralCandidateB6 K := fun a b hab => by
        refine le_trans (exteriorGrade_mul_le K (Fin 6 → K) a b) ?_
        rw [exteriorGrade_eq_zero_of_finrank_lt
          (show Module.finrank K (Fin 6 → K) < a + b by rw [hfin]; exact hab)]
        exact bot_le
      have h33 : exteriorGrade K (Fin 6 → K) 3 * exteriorGrade K (Fin 6 → K) 3 ≤
          paperLiteralCandidateB6 K :=
        le_trans (exteriorGrade_mul_le K (Fin 6 → K) 3 3)
          (by rw [paperLiteralCandidateB6_def]; exact le_sup_right)
      conv_lhs => rw [paperLiteralCandidateB6_def]
      simp only [Submodule.sup_mul, Submodule.mul_sup, sup_le_iff, and_assoc]
      exact ⟨h33, hvan 4 3 (by decide), hvan 6 3 (by decide),
        hvan 3 4 (by decide), hvan 4 4 (by decide), hvan 6 4 (by decide),
        hvan 3 6 (by decide), hvan 4 6 (by decide), hvan 6 6 (by decide)⟩
    rw [paperLiteralCandidateB6Unital_def] at hx hy ⊢
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp hy
    rw [add_mul, mul_add, mul_add]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_)
    · exact Submodule.mem_sup_left
        (Nat.zero_add 0 ▸ exteriorGrade_mul_mem K (Fin 6 → K) hx₀ hy₀)
    · rw [exteriorGrade_zero_eq_range_algebraMap] at hx₀
      obtain ⟨r, rfl⟩ := hx₀
      rw [Algebra.linearMap_apply, ← Algebra.smul_def]
      exact Submodule.mem_sup_right ((paperLiteralCandidateB6 K).smul_mem r hy₁)
    · rw [exteriorGrade_zero_eq_range_algebraMap] at hy₀
      obtain ⟨r, rfl⟩ := hy₀
      rw [Algebra.linearMap_apply, ← Algebra.commutes r x₁, ← Algebra.smul_def]
      exact Submodule.mem_sup_right ((paperLiteralCandidateB6 K).smul_mem r hx₁)
    · exact Submodule.mem_sup_right (hmul_B6 (Submodule.mul_mem_mul hx₁ hy₁))

@[simp]
theorem paperLiteralCandidateB6UnitalSubalgebra_toSubmodule (K : Type*) [Field K] :
    (paperLiteralCandidateB6UnitalSubalgebra K).toSubmodule = paperLiteralCandidateB6Unital K := by
  ext x
  rfl

private noncomputable def cubicShiftElement6 (K : Type*) [Field K] :
    ExteriorAlgebra K (Fin 6 → K) :=
  let e := Pi.basisFun K (Fin 6)
  ExteriorAlgebra.ι K (e 3) * ExteriorAlgebra.ι K (e 4) * ExteriorAlgebra.ι K (e 5)

private lemma cubicShiftElement6_mem_grade_three (K : Type*) [Field K] :
    cubicShiftElement6 K ∈ exteriorGrade K (Fin 6 → K) 3 := by
  let e := Pi.basisFun K (Fin 6)
  have h1 : ∀ r : Fin 6, ExteriorAlgebra.ι K (e r) ∈ exteriorGrade K (Fin 6 → K) 1 := fun r =>
    exteriorGrade_one_eq_range_ι K (Fin 6 → K) ▸ ⟨e r, rfl⟩
  exact exteriorGrade_mul_mem K (Fin 6 → K)
    (exteriorGrade_mul_mem K (Fin 6 → K) (h1 3) (h1 4)) (h1 5)

private lemma cubicShiftElement6_mul_self (K : Type*) [Field K] [CharZero K] :
    cubicShiftElement6 K * cubicShiftElement6 K = 0 := by
  have hcomm := graded_mul_comm
    (cubicShiftElement6_mem_grade_three K) (cubicShiftElement6_mem_grade_three K)
  have hneg1 : (-1 : K) ^ (3 * 3) = -1 := by ring
  rw [hneg1, neg_one_smul] at hcomm
  have h2 : (2 : K) • (cubicShiftElement6 K * cubicShiftElement6 K) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hcomm
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma iota_mul_cubicShiftElement6_add_swap (K : Type*) [Field K] (v : Fin 6 → K) :
    ExteriorAlgebra.ι K v * cubicShiftElement6 K +
      cubicShiftElement6 K * ExteriorAlgebra.ι K v = 0 := by
  have hv : ExteriorAlgebra.ι K v ∈ exteriorGrade K (Fin 6 → K) 1 :=
    exteriorGrade_one_eq_range_ι K (Fin 6 → K) ▸ ⟨v, rfl⟩
  have hcomm := graded_mul_comm hv (cubicShiftElement6_mem_grade_three K)
  have hneg1 : (-1 : K) ^ (1 * 3) = -1 := by ring
  rw [hneg1, neg_one_smul] at hcomm
  rw [hcomm, neg_add_cancel]

private noncomputable def cubicShiftForwardMap6 (K : Type*) [Field K] :
    (Fin 6 → K) →ₗ[K] ExteriorAlgebra K (Fin 6 → K) :=
  ExteriorAlgebra.ι K + (LinearMap.proj (0 : Fin 6)).smulRight (cubicShiftElement6 K)

private noncomputable def cubicShiftInverseMap6 (K : Type*) [Field K] :
    (Fin 6 → K) →ₗ[K] ExteriorAlgebra K (Fin 6 → K) :=
  ExteriorAlgebra.ι K - (LinearMap.proj (0 : Fin 6)).smulRight (cubicShiftElement6 K)

private noncomputable def cubicShiftForwardHom6 (K : Type*) [Field K] [CharZero K] :
    ExteriorAlgebra K (Fin 6 → K) →ₐ[K] ExteriorAlgebra K (Fin 6 → K) :=
  ExteriorAlgebra.lift K
    ⟨cubicShiftForwardMap6 K, fun v => by
      simp only [cubicShiftForwardMap6, LinearMap.add_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply, add_mul, mul_add, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero,
        smul_mul_assoc, mul_smul_comm, cubicShiftElement6_mul_self K, smul_zero]
      rw [← smul_add, add_comm, iota_mul_cubicShiftElement6_add_swap K v, smul_zero]⟩

private noncomputable def cubicShiftInverseHom6 (K : Type*) [Field K] [CharZero K] :
    ExteriorAlgebra K (Fin 6 → K) →ₐ[K] ExteriorAlgebra K (Fin 6 → K) :=
  ExteriorAlgebra.lift K
    ⟨cubicShiftInverseMap6 K, fun v => by
      simp only [cubicShiftInverseMap6, LinearMap.sub_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply, sub_mul, mul_sub, ExteriorAlgebra.ι_sq_zero, zero_sub, sub_zero,
        smul_mul_assoc, mul_smul_comm, cubicShiftElement6_mul_self K, smul_zero]
      rw [← neg_add', ← smul_add, add_comm, iota_mul_cubicShiftElement6_add_swap K v,
        smul_zero, neg_zero]⟩

private lemma cubicShiftForwardHom6_apply_ι (K : Type*) [Field K] [CharZero K] (v : Fin 6 → K) :
    cubicShiftForwardHom6 K (ExteriorAlgebra.ι K v) =
      ExteriorAlgebra.ι K v + v 0 • cubicShiftElement6 K := by
  simp [cubicShiftForwardHom6, cubicShiftForwardMap6]

private lemma cubicShiftInverseHom6_apply_ι (K : Type*) [Field K] [CharZero K] (v : Fin 6 → K) :
    cubicShiftInverseHom6 K (ExteriorAlgebra.ι K v) =
      ExteriorAlgebra.ι K v - v 0 • cubicShiftElement6 K := by
  simp [cubicShiftInverseHom6, cubicShiftInverseMap6]

private lemma cubicShiftForwardHom6_cubicShiftElement6 (K : Type*) [Field K] [CharZero K] :
    cubicShiftForwardHom6 K (cubicShiftElement6 K) = cubicShiftElement6 K := by
  dsimp only [cubicShiftElement6]
  simp [cubicShiftForwardHom6_apply_ι, Pi.basisFun_apply]

private lemma cubicShiftInverseHom6_cubicShiftElement6 (K : Type*) [Field K] [CharZero K] :
    cubicShiftInverseHom6 K (cubicShiftElement6 K) = cubicShiftElement6 K := by
  dsimp only [cubicShiftElement6]
  simp [cubicShiftInverseHom6_apply_ι, Pi.basisFun_apply]

/-- The `K`-algebra automorphism of `ExteriorAlgebra K (Fin 6 → K)` sending
`e_0 ↦ e_0 + e_3 ∧ e_4 ∧ e_5` and fixing `e_r` for `r ≠ 0`. -/
noncomputable def cubicShiftAut6 (K : Type*) [Field K] [CharZero K] :
    ExteriorAlgebra K (Fin 6 → K) ≃ₐ[K] ExteriorAlgebra K (Fin 6 → K) :=
  AlgEquiv.ofAlgHom (cubicShiftForwardHom6 K) (cubicShiftInverseHom6 K)
    (by
      ext v
      simp [cubicShiftForwardHom6_apply_ι, cubicShiftInverseHom6_apply_ι,
        cubicShiftForwardHom6_cubicShiftElement6])
    (by
      ext v
      simp [cubicShiftForwardHom6_apply_ι, cubicShiftInverseHom6_apply_ι,
        cubicShiftInverseHom6_cubicShiftElement6])

theorem cubicShiftAut6_apply_ι_zero (K : Type*) [Field K] [CharZero K] :
    cubicShiftAut6 K (ExteriorAlgebra.ι K (Pi.basisFun K (Fin 6) 0)) =
      ExteriorAlgebra.ι K (Pi.basisFun K (Fin 6) 0) +
        ExteriorAlgebra.ι K (Pi.basisFun K (Fin 6) 3) *
          ExteriorAlgebra.ι K (Pi.basisFun K (Fin 6) 4) *
          ExteriorAlgebra.ι K (Pi.basisFun K (Fin 6) 5) := by
  change cubicShiftForwardHom6 K (ExteriorAlgebra.ι K (Pi.basisFun K (Fin 6) 0)) = _
  rw [cubicShiftForwardHom6_apply_ι]
  have h0 : Pi.basisFun K (Fin 6) 0 0 = 1 := by simp [Pi.basisFun_apply]
  rw [h0, one_smul]
  rfl

theorem cubicShiftAut6_apply_ι_of_ne_zero (K : Type*) [Field K] [CharZero K]
    {r : Fin 6} (hr : r ≠ 0) :
    cubicShiftAut6 K (ExteriorAlgebra.ι K (Pi.basisFun K (Fin 6) r)) =
      ExteriorAlgebra.ι K (Pi.basisFun K (Fin 6) r) := by
  change cubicShiftForwardHom6 K (ExteriorAlgebra.ι K (Pi.basisFun K (Fin 6) r)) = _
  rw [cubicShiftForwardHom6_apply_ι]
  have hr0 : Pi.basisFun K (Fin 6) r 0 = 0 := by simp [Pi.basisFun_apply, hr.symm]
  rw [hr0, zero_smul, add_zero]

/-- Verification over any field `K` that `(n = 6, j = 3, S = {3}, i = 4)` satisfies the literal
index and `+4`-closure conditions (`Odd j`, `1 ≤ j ≤ n`, `j ∈ S ⊆ [j, n]`, `Even i`,
`0 < i ≤ j + 1`, and `{s + i | s ∈ S, s + i ≤ n} ⊆ S`) while `paperLiteralCandidateB6 K` omits
`1`. -/
theorem paperLiteralCandidateB6_side_condition (K : Type*) [Field K] :
    Odd (3 : ℕ) ∧ 1 ≤ (3 : ℕ) ∧ (3 : ℕ) ≤ 6 ∧
    (3 : ℕ) ∈ ({3} : Set ℕ) ∧ ({3} : Set ℕ) ⊆ Set.Icc 3 6 ∧
    Even (4 : ℕ) ∧ 0 < (4 : ℕ) ∧ (4 : ℕ) ≤ 3 + 1 ∧
    (∀ s ∈ ({3} : Set ℕ), s + 4 ≤ 6 → s + 4 ∈ ({3} : Set ℕ)) ∧
    (1 : ExteriorAlgebra K (Fin 6 → K)) ∉ paperLiteralCandidateB6 K := by
  refine ⟨by decide, by decide, by decide, by simp, by simp, by decide, by decide, by decide,
    ?_, ?_⟩
  · intro s hs hle
    simp at hs
    omega
  · intro h1
    have hone_mem : (1 : ExteriorAlgebra K (Fin 6 → K)) ∈ exteriorGrade K (Fin 6 → K) 0 := by
      rw [exteriorGrade_zero_eq_range_algebraMap]
      exact ⟨1, rfl⟩
    have hself := decompose_coe_eq_self_of_mem_exteriorGrade hone_mem
    have hzero : (DirectSum.decompose (exteriorGrade K (Fin 6 → K))
        (1 : ExteriorAlgebra K (Fin 6 → K)) 0 : ExteriorAlgebra K (Fin 6 → K)) = 0 := by
      rw [paperLiteralCandidateB6_def, Submodule.mem_sup] at h1
      obtain ⟨u, hu, v6, hv6, huv6⟩ := h1
      rw [Submodule.mem_sup] at hu
      obtain ⟨v3, hv3, v4, hv4, rfl⟩ := hu
      rw [← huv6, decompose_coe_add, decompose_coe_add,
        decompose_coe_eq_zero_of_mem_exteriorGrade (by decide) hv3,
        decompose_coe_eq_zero_of_mem_exteriorGrade (by decide) hv4,
        decompose_coe_eq_zero_of_mem_exteriorGrade (by decide) hv6,
        add_zero, add_zero]
    exact one_ne_zero (hself.symm.trans hzero)

private lemma decompose_five_eq_zero_of_mem_paperLiteralCandidateB6Unital (K : Type*) [CommRing K]
    {y : ExteriorAlgebra K (Fin 6 → K)} (hy : y ∈ paperLiteralCandidateB6Unital K) :
    (DirectSum.decompose (exteriorGrade K (Fin 6 → K)) y 5 :
      ExteriorAlgebra K (Fin 6 → K)) = 0 := by
  rw [paperLiteralCandidateB6Unital_def, paperLiteralCandidateB6_def, Submodule.mem_sup] at hy
  obtain ⟨v0, hv0, u, hu, rfl⟩ := hy
  rw [Submodule.mem_sup] at hu
  obtain ⟨w, hw, v6, hv6, rfl⟩ := hu
  rw [Submodule.mem_sup] at hw
  obtain ⟨v3, hv3, v4, hv4, rfl⟩ := hw
  rw [decompose_coe_add, decompose_coe_add, decompose_coe_add,
    decompose_coe_eq_zero_of_mem_exteriorGrade (by decide) hv0,
    decompose_coe_eq_zero_of_mem_exteriorGrade (by decide) hv3,
    decompose_coe_eq_zero_of_mem_exteriorGrade (by decide) hv4,
    decompose_coe_eq_zero_of_mem_exteriorGrade (by decide) hv6,
    add_zero, add_zero, add_zero]

private lemma iota_swap_left (K : Type*) [Field K] (i j : Fin 6)
    (x : ExteriorAlgebra K (Fin 6 → K)) :
    ExteriorAlgebra.ι K (Pi.basisFun K (Fin 6) i) *
      (ExteriorAlgebra.ι K (Pi.basisFun K (Fin 6) j) * x) =
    -(ExteriorAlgebra.ι K (Pi.basisFun K (Fin 6) j) *
      (ExteriorAlgebra.ι K (Pi.basisFun K (Fin 6) i) * x)) := by
  rw [← mul_assoc, eq_neg_of_add_eq_zero_left
    (ExteriorAlgebra.ι_add_mul_swap (Pi.basisFun K (Fin 6) i) (Pi.basisFun K (Fin 6) j)),
    neg_mul, mul_assoc]

private lemma iota_swap_end (K : Type*) [Field K] (i j : Fin 6) :
    ExteriorAlgebra.ι K (Pi.basisFun K (Fin 6) i) *
      ExteriorAlgebra.ι K (Pi.basisFun K (Fin 6) j) =
    -(ExteriorAlgebra.ι K (Pi.basisFun K (Fin 6) j) *
      ExteriorAlgebra.ι K (Pi.basisFun K (Fin 6) i)) :=
  eq_neg_of_add_eq_zero_left
    (ExteriorAlgebra.ι_add_mul_swap (Pi.basisFun K (Fin 6) i) (Pi.basisFun K (Fin 6) j))

private lemma five_vector_basis_ne_zero (K : Type*) [Field K] :
    let e := Pi.basisFun K (Fin 6)
    ExteriorAlgebra.ι K (e 3) * ExteriorAlgebra.ι K (e 4) * ExteriorAlgebra.ι K (e 5) *
      ExteriorAlgebra.ι K (e 1) * ExteriorAlgebra.ι K (e 2) ≠ 0 := by
  intro e h0
  have h12345 :
      ExteriorAlgebra.ι K (e 1) * (ExteriorAlgebra.ι K (e 2) *
        (ExteriorAlgebra.ι K (e 3) * (ExteriorAlgebra.ι K (e 4) * ExteriorAlgebra.ι K (e 5)))) =
      0 := by
    have hperm :
        ExteriorAlgebra.ι K (e 1) * (ExteriorAlgebra.ι K (e 2) *
          (ExteriorAlgebra.ι K (e 3) * (ExteriorAlgebra.ι K (e 4) * ExteriorAlgebra.ι K (e 5)))) =
        ExteriorAlgebra.ι K (e 3) * (ExteriorAlgebra.ι K (e 4) *
          (ExteriorAlgebra.ι K (e 5) *
            (ExteriorAlgebra.ι K (e 1) * ExteriorAlgebra.ι K (e 2)))) := by
      dsimp only [e]
      rw [iota_swap_left K 2 3, iota_swap_left K 2 4, iota_swap_end K 2 5]
      simp only [mul_neg, neg_neg]
      rw [iota_swap_left K 1 3, iota_swap_left K 1 4, iota_swap_left K 1 5]
      simp only [mul_neg, neg_neg]
    simp only [mul_assoc] at h0
    exact hperm.trans h0
  have hs_card : ({1, 2, 3, 4, 5} : Finset (Fin 6)).card = 5 := by decide
  have hb_ne : e.ExteriorAlgebra ({1, 2, 3, 4, 5} : Finset (Fin 6)) ≠ 0 :=
    e.ExteriorAlgebra.ne_zero ({1, 2, 3, 4, 5} : Finset (Fin 6))
  apply hb_ne
  have hemb :
      ⇑(Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard hs_card)) =
        (![1, 2, 3, 4, 5] : Fin 5 → Fin 6) := by
    let f := Finset.orderEmbOfFin ({1, 2, 3, 4, 5} : Finset (Fin 6)) hs_card
    have h01 : (f 0 : ℕ) < f 1 := f.strictMono (by decide : (0 : Fin 5) < 1)
    have h12 : (f 1 : ℕ) < f 2 := f.strictMono (by decide : (1 : Fin 5) < 2)
    have h23 : (f 2 : ℕ) < f 3 := f.strictMono (by decide : (2 : Fin 5) < 3)
    have h34 : (f 3 : ℕ) < f 4 := f.strictMono (by decide : (3 : Fin 5) < 4)
    have hm0 : f 0 ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)) :=
      Finset.orderEmbOfFin_mem ({1, 2, 3, 4, 5} : Finset (Fin 6)) hs_card 0
    have hm4 : f 4 ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)) :=
      Finset.orderEmbOfFin_mem ({1, 2, 3, 4, 5} : Finset (Fin 6)) hs_card 4
    have h0_ge : 1 ≤ (f 0 : ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
      rcases hm0 with h | h | h | h | h <;> (rw [h]; decide)
    have h4_le : (f 4 : ℕ) ≤ 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm4
      rcases hm4 with h | h | h | h | h <;> (rw [h]; decide)
    ext j
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    change (f j : ℕ) = ((![1, 2, 3, 4, 5] : Fin 5 → Fin 6) j : ℕ)
    fin_cases j <;> simp <;> omega
  rw [ExteriorAlgebra.basis_apply_ofCard e hs_card, ExteriorAlgebra.ιMulti_family, hemb,
    ExteriorAlgebra.ιMulti_apply]
  simp only [List.ofFn_succ, Fin.isValue, Function.comp_apply, Matrix.cons_val_zero,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  exact h12345

/-- Over any field `K` of characteristic zero (`n = 6`, `j = 3`, `S = {3}`, `i = 4`), the element
`w = e_0 ∧ e_1 ∧ e_2` belongs to both `paperLiteralCandidateB6 K` and
`paperLiteralCandidateB6Unital K`, yet `cubicShiftAut6 K w` acquires a nonzero grade-`5` component
and lies outside both subspaces. -/
theorem paperLiteralCandidateB6_not_aut_invariant (K : Type*) [Field K] [CharZero K] :
    let e := Pi.basisFun K (Fin 6)
    let w : ExteriorAlgebra K (Fin 6 → K) :=
      ExteriorAlgebra.ι K (e 0) * ExteriorAlgebra.ι K (e 1) * ExteriorAlgebra.ι K (e 2)
    w ∈ paperLiteralCandidateB6 K ∧
    w ∈ paperLiteralCandidateB6Unital K ∧
    cubicShiftAut6 K w =
      w + ExteriorAlgebra.ι K (e 3) * ExteriorAlgebra.ι K (e 4) *
        ExteriorAlgebra.ι K (e 5) * ExteriorAlgebra.ι K (e 1) * ExteriorAlgebra.ι K (e 2) ∧
    cubicShiftAut6 K w ∉ paperLiteralCandidateB6 K ∧
    cubicShiftAut6 K w ∉ paperLiteralCandidateB6Unital K := by
  intro e w
  have he0 : ExteriorAlgebra.ι K (e 0) ∈ exteriorGrade K (Fin 6 → K) 1 := by
    rw [exteriorGrade_one_eq_range_ι]
    exact ⟨e 0, rfl⟩
  have he1 : ExteriorAlgebra.ι K (e 1) ∈ exteriorGrade K (Fin 6 → K) 1 := by
    rw [exteriorGrade_one_eq_range_ι]
    exact ⟨e 1, rfl⟩
  have he2 : ExteriorAlgebra.ι K (e 2) ∈ exteriorGrade K (Fin 6 → K) 1 := by
    rw [exteriorGrade_one_eq_range_ι]
    exact ⟨e 2, rfl⟩
  have hw_grade3 : w ∈ exteriorGrade K (Fin 6 → K) 3 :=
    exteriorGrade_mul_mem K (Fin 6 → K) (exteriorGrade_mul_mem K (Fin 6 → K) he0 he1) he2
  have hw_B6 : w ∈ paperLiteralCandidateB6 K := by
    rw [paperLiteralCandidateB6_def]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left hw_grade3)
  have hw_B6U : w ∈ paperLiteralCandidateB6Unital K := by
    rw [paperLiteralCandidateB6Unital_def]
    exact Submodule.mem_sup_right hw_B6
  have hmap_w :
      cubicShiftAut6 K w =
        w + ExteriorAlgebra.ι K (e 3) * ExteriorAlgebra.ι K (e 4) *
          ExteriorAlgebra.ι K (e 5) * ExteriorAlgebra.ι K (e 1) * ExteriorAlgebra.ι K (e 2) := by
    dsimp only [w, e]
    simp only [map_mul, cubicShiftAut6_apply_ι_zero,
      cubicShiftAut6_apply_ι_of_ne_zero K (by decide : (1 : Fin 6) ≠ 0),
      cubicShiftAut6_apply_ι_of_ne_zero K (by decide : (2 : Fin 6) ≠ 0), add_mul]
  let z : ExteriorAlgebra K (Fin 6 → K) :=
    ExteriorAlgebra.ι K (e 3) * ExteriorAlgebra.ι K (e 4) *
      ExteriorAlgebra.ι K (e 5) * ExteriorAlgebra.ι K (e 1) * ExteriorAlgebra.ι K (e 2)
  have hz_grade5 : z ∈ exteriorGrade K (Fin 6 → K) 5 := by
    have hz' :
        z = cubicShiftElement6 K * (ExteriorAlgebra.ι K (e 1) * ExteriorAlgebra.ι K (e 2)) := by
      dsimp only [z, cubicShiftElement6, e]
      simp only [mul_assoc]
    rw [hz']
    exact exteriorGrade_mul_mem K (Fin 6 → K) (cubicShiftElement6_mem_grade_three K)
      (exteriorGrade_mul_mem K (Fin 6 → K) he1 he2)
  have hnot_B6U : cubicShiftAut6 K w ∉ paperLiteralCandidateB6Unital K := by
    intro hmem
    have h0 := decompose_five_eq_zero_of_mem_paperLiteralCandidateB6Unital K hmem
    rw [hmap_w, decompose_coe_add,
      decompose_coe_eq_zero_of_mem_exteriorGrade (by decide) hw_grade3,
      decompose_coe_eq_self_of_mem_exteriorGrade hz_grade5, zero_add] at h0
    exact five_vector_basis_ne_zero K h0
  have hnot_B6 : cubicShiftAut6 K w ∉ paperLiteralCandidateB6 K := by
    intro hmem
    apply hnot_B6U
    rw [paperLiteralCandidateB6Unital_def]
    exact Submodule.mem_sup_right hmem
  exact ⟨hw_B6, hw_B6U, hmap_w, hnot_B6, hnot_B6U⟩

/-- Over any characteristic-zero field `K`, `paperLiteralCandidateB6UnitalSubalgebra K` is a proper
non-scalar (`≠ ⊥`) subalgebra of `ExteriorAlgebra K (Fin 6 → K)` closed under `+4` index shifts that
is nonetheless not `Aut`-invariant. -/
theorem paperLiteralCandidateB6UnitalSubalgebra_not_invariant (K : Type*) [Field K] [CharZero K] :
    paperLiteralCandidateB6UnitalSubalgebra K ≠ ⊥ ∧
      ¬IsAutInvariantSubalgebra (paperLiteralCandidateB6UnitalSubalgebra K) := by
  have h := paperLiteralCandidateB6_not_aut_invariant K
  dsimp only at h
  let e := Pi.basisFun K (Fin 6)
  let w : ExteriorAlgebra K (Fin 6 → K) :=
    ExteriorAlgebra.ι K (e 0) * ExteriorAlgebra.ι K (e 1) * ExteriorAlgebra.ι K (e 2)
  have hw_sub : w ∈ paperLiteralCandidateB6UnitalSubalgebra K := h.2.1
  have hnot_bot : paperLiteralCandidateB6UnitalSubalgebra K ≠ ⊥ := by
    intro hbot
    rw [hbot, Algebra.mem_bot] at hw_sub
    obtain ⟨r, hr⟩ := hw_sub
    have hw_max : w ∈ exteriorMaximalIdeal K (Fin 6 → K) := by
      have he0 : ExteriorAlgebra.ι K (e 0) ∈ exteriorGrade K (Fin 6 → K) 1 :=
        exteriorGrade_one_eq_range_ι K (Fin 6 → K) ▸ ⟨e 0, rfl⟩
      have he1 : ExteriorAlgebra.ι K (e 1) ∈ exteriorGrade K (Fin 6 → K) 1 :=
        exteriorGrade_one_eq_range_ι K (Fin 6 → K) ▸ ⟨e 1, rfl⟩
      have he2 : ExteriorAlgebra.ι K (e 2) ∈ exteriorGrade K (Fin 6 → K) 1 :=
        exteriorGrade_one_eq_range_ι K (Fin 6 → K) ▸ ⟨e 2, rfl⟩
      exact exteriorGrade_le_exteriorMaximalIdeal K (Fin 6 → K) (by decide)
        (exteriorGrade_mul_mem K (Fin 6 → K) (exteriorGrade_mul_mem K (Fin 6 → K) he0 he1) he2)
    have hr0 : r = 0 := by
      rw [mem_exteriorMaximalIdeal_iff, ← hr, AlgHom.commutes] at hw_max
      simpa using hw_max
    have hw0 : w = 0 := by rw [← hr, hr0, map_zero]
    have hmap0 : cubicShiftAut6 K w = 0 := by rw [hw0, map_zero]
    exact h.2.2.2.2 (hmap0 ▸ (paperLiteralCandidateB6Unital K).zero_mem)
  have hnot_inv : ¬IsAutInvariantSubalgebra (paperLiteralCandidateB6UnitalSubalgebra K) := by
    intro hinv
    have hmem := (isAutInvariantSubalgebra_iff_forall_mem _).mp hinv (cubicShiftAut6 K) w hw_sub
    exact h.2.2.2.2 hmem
  exact ⟨hnot_bot, hnot_inv⟩

/-- Joint non-vacuity witness over the algebraically closed characteristic-zero field
`K := AlgebraicClosure ℚ`: both errata refutations and nontrivial even-type and mixed-type
`Aut`-invariant subalgebras hold simultaneously under all §1.1 standing assumptions. -/
theorem algClosed_charZero_errata_and_classification_witness :
    let K := AlgebraicClosure ℚ
    IsAlgClosed K ∧ CharZero K ∧
      ((exteriorEven K (Fin 1 → K)).toSubmodule ⊔ paperLiteralOddSubmodule K (Fin 1 → K) ≠ ⊤ ∧
        IsCompl (exteriorEven K (Fin 1 → K)).toSubmodule (exteriorOdd K (Fin 1 → K))) ∧
      (∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
        2 ≤ Module.finrank K V →
        ⊥ < exteriorEven K V ∧ exteriorEven K V < ⊤ ∧
          IsAutInvariantSubalgebra (exteriorEven K V) ∧
          IsEvenTypeInvariantSubalgebra (exteriorEven K V)) ∧
      (IsAutInvariantSubalgebra (filtrationSubalgebra K (Fin 6 → K) 3) ∧
        IsMixedTypeInvariantSubalgebra (filtrationSubalgebra K (Fin 6 → K) 3)) ∧
      paperLiteralCandidateB6UnitalSubalgebra K ≠ ⊥ ∧
      ¬IsAutInvariantSubalgebra (paperLiteralCandidateB6UnitalSubalgebra K) := by
  refine ⟨inferInstance, inferInstance,
    ⟨(paperLiteralOdd_misses_grade_one _).2.2.2, exteriorEven_isCompl_exteriorOdd _ _⟩, ?_, ?_,
    (paperLiteralCandidateB6UnitalSubalgebra_not_invariant _).1,
    (paperLiteralCandidateB6UnitalSubalgebra_not_invariant _).2⟩
  · intro V _ _ _ hdim
    refine ⟨(exteriorEven_nontrivial hdim).1, (exteriorEven_nontrivial hdim).2,
      exteriorEven_invariant, ?_⟩
    rw [isEvenTypeInvariantSubalgebra_iff]
    refine ⟨2, even_two_mul 1, le_rfl, ?_⟩
    rw [exteriorEven_toSubmodule, exteriorEvenSubmodule_def]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun i => ?_
      rcases i with _ | i
      · simp
      · exact le_sup_of_le_right
          (le_iSup (fun k => exteriorGrade (AlgebraicClosure ℚ) V (2 + 2 * k)) i |>
            fun h => by simpa [Nat.mul_add, Nat.add_comm] using h)
    · refine sup_le (le_iSup (fun i => exteriorGrade (AlgebraicClosure ℚ) V (2 * i)) 0) ?_
      refine iSup_le fun k => ?_
      exact (show 2 + 2 * k = 2 * (k + 1) by omega) ▸
        le_iSup (fun i => exteriorGrade (AlgebraicClosure ℚ) V (2 * i)) (k + 1)
  · refine ⟨filtrationSubalgebra_invariant 3, ?_⟩
    rw [isMixedTypeInvariantSubalgebra_iff]
    refine ⟨3, 4, by decide, by decide, ?_, by decide, by decide, by decide, ?_⟩
    · rw [Module.finrank_fin_fun]; decide
    · rw [filtrationSubalgebra_toSubmodule_eq_iSup]
      refine le_antisymm ?_ ?_
      · refine sup_le (le_sup_of_le_left le_sup_left) (iSup₂_le fun m hm => ?_)
        rcases Nat.even_or_odd m with ⟨b, hb⟩ | ⟨b, hb⟩
        · rw [show m = 4 + 2 * (b - 2) by omega]
          exact le_sup_of_le_right
            (le_iSup (fun k => exteriorGrade (AlgebraicClosure ℚ) (Fin 6 → AlgebraicClosure ℚ)
              (4 + 2 * k)) (b - 2))
        · rw [show m = 3 + 2 * (b - 1) by omega]
          exact le_sup_of_le_left (le_sup_of_le_right
            (le_iSup (fun k => exteriorGrade (AlgebraicClosure ℚ) (Fin 6 → AlgebraicClosure ℚ)
              (3 + 2 * k)) (b - 1)))
      · refine sup_le (sup_le le_sup_left (iSup_le fun k => le_sup_of_le_right
          (le_iSup₂ (f := fun m (_ : 3 ≤ m) =>
            exteriorGrade (AlgebraicClosure ℚ) (Fin 6 → AlgebraicClosure ℚ) m)
            (3 + 2 * k) (by omega))))
          (iSup_le fun k => le_sup_of_le_right
            (le_iSup₂ (f := fun m (_ : 3 ≤ m) =>
              exteriorGrade (AlgebraicClosure ℚ) (Fin 6 → AlgebraicClosure ℚ) m)
              (4 + 2 * k) (by omega)))

end InvariantClassificationErratum

end Papers.arxiv_2603_09766
