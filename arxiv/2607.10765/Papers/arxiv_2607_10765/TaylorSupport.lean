module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithanya Rayudu, Jun Takahashi, "Spectral
   gap of Lee-Yang Hamiltonians", arXiv:2607.10765 (v1), https://arxiv.org/abs/2607.10765v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2607_10765.Defs
public import Papers.arxiv_2607_10765.LogPartition

import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
import PaperLib.Analysis.SeveralComplexVariables.Reinhardt
import Papers.arxiv_2607_10765.LeeYangZeroFree
import Papers.arxiv_2607_10765.OperatorNorms
import Papers.arxiv_2607_10765.PauliAlgebra
import Papers.arxiv_2607_10765.SuzukiFisher
import Papers.arxiv_2607_10765.TrotterBounds

/-!
# Taylor Expansion and Connected-Cluster Support of `log Z_ε(y)`

This module formalizes the origin Taylor expansion of `log Z_ε(y)` on the open unit polydisc and
the connected-cluster support lemma (`lem:taylor_support`) for Chaithanya Rayudu and Jun Takahashi,
*"Spectral gap of Lee-Yang Hamiltonians"* (`arXiv:2607.10765v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2607_10765.taylorCoeffTrotterLog`, `taylorCoeffTrotterLog_def`: origin Taylor
  coefficients of `log Z_ε(y)` indexed by multi-indices `q : Fin n → Fin M → ℕ`.
* `Papers.arxiv_2607_10765.hasSum_taylorCoeffTrotterLog`: convergent Taylor expansion of
  `trotterLogPartFn sys ε M y` on the open unit polydisc `∀ i m, ‖y i m‖ < 1`.
* `Papers.arxiv_2607_10765.sum_ge_of_taylorCoeffTrotterLog_ne_zero`: `lem:taylor_support` —
  any nonzero Taylor coefficient of `log Z_ε` supported at layers `0` and `k` has total degree
  `|q| ≥ min k (M - k) + 1`.

## Source correspondence

* `lem:taylor_support` (`main.tex:168-194`): `taylorCoeffTrotterLog`,
  `hasSum_taylorCoeffTrotterLog`, `sum_ge_of_taylorCoeffTrotterLog_ne_zero`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2607_10765

/-! ### Part 1: Flattened Polydisc Logarithm and Taylor Series -/

section TaylorSeries

variable {n : ℕ}

private noncomputable def flatTrotterLogPartFn (sys : TwoQubitSystem n) (ε : ℝ) (M : ℕ)
    (z : Fin (n * M) → ℂ) : ℂ :=
  trotterLogPartFn sys ε M (fun i m ↦ z (finProdFinEquiv (i, m)))

private lemma isCompleteReinhardt_openPolydisc (ι : Type*) :
    Complex.IsCompleteReinhardt (openPolydisc ι) := by
  rw [Complex.isCompleteReinhardt_iff]
  intro z w hz hle
  rw [mem_openPolydisc] at hz ⊢
  intro i
  exact (hle i).trans_lt (hz i)

private lemma differentiableOn_flatTrotterLogPartFn {sys : TwoQubitSystem n}
    (hsys : sys.IsLeeYang) {ε : ℝ} (hε : 0 ≤ ε) (M : ℕ) :
    DifferentiableOn ℂ (flatTrotterLogPartFn sys ε M) (openPolydisc (Fin (n * M))) := by
  let L : (Fin (n * M) → ℂ) → (Fin n × Fin M → ℂ) :=
    fun z p ↦ z (finProdFinEquiv p)
  have hL_diff : Differentiable ℂ L :=
    differentiable_pi.mpr fun p ↦ differentiable_apply (finProdFinEquiv p)
  have hL_maps : Set.MapsTo L (openPolydisc (Fin (n * M))) (openPolydisc (Fin n × Fin M)) := by
    intro z hz
    rw [mem_openPolydisc] at hz ⊢
    intro p
    exact hz (finProdFinEquiv p)
  exact (differentiableOn_trotterLogPartFn hsys hε M).comp hL_diff.differentiableOn hL_maps

private lemma flatTrotterLogPartFn_eq_polydiscLog (sys : TwoQubitSystem n) (ε : ℝ) (M : ℕ)
    (z : Fin (n * M) → ℂ) :
    flatTrotterLogPartFn sys ε M z =
      polydiscLog (fun w : Fin (n * M) → ℂ ↦
          trotterPartFn sys ε M (fun i m ↦ w (finProdFinEquiv (i, m)))) z := by
  rw [flatTrotterLogPartFn, trotterLogPartFn_def, polydiscLog_def, polydiscLog_def]
  have h0 : trotterPartFn sys ε M (fun i m ↦ (0 : Fin n × Fin M → ℂ) (i, m)) =
      trotterPartFn sys ε M (fun i m ↦ (0 : Fin (n * M) → ℂ) (finProdFinEquiv (i, m))) := rfl
  have hslice :
      (fun s : ℝ ↦
          trotterPartFn sys ε M (fun i m ↦ ((s : ℂ) • fun p : Fin n × Fin M ↦
            z (finProdFinEquiv p)) (i, m))) =
        fun s : ℝ ↦
          trotterPartFn sys ε M (fun i m ↦ ((s : ℂ) • z) (finProdFinEquiv (i, m))) := rfl
  rfl

/-- Origin Taylor coefficient `a_q` of `log Z_ε(y)` indexed by multi-indices
`q : Fin n → Fin M → ℕ` (`lem:taylor_support`). -/
noncomputable def taylorCoeffTrotterLog (sys : TwoQubitSystem n) (ε : ℝ) (M : ℕ)
    (q : Fin n → Fin M → ℕ) : ℂ :=
  Complex.holomorphicTaylorCoeff (flatTrotterLogPartFn sys ε M) 0
    (fun p ↦ q (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)

/-- Definitional unfolding of `taylorCoeffTrotterLog`. -/
theorem taylorCoeffTrotterLog_def (sys : TwoQubitSystem n) (ε : ℝ) (M : ℕ)
    (q : Fin n → Fin M → ℕ) :
    taylorCoeffTrotterLog sys ε M q =
      Complex.holomorphicTaylorCoeff
        (fun z : Fin (n * M) → ℂ ↦
          trotterLogPartFn sys ε M (fun i m ↦ z (finProdFinEquiv (i, m))))
        0 (fun p ↦ q (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) := by
  rfl

private def natGridEquiv (n M : ℕ) : (Fin (n * M) → ℕ) ≃ (Fin n → Fin M → ℕ) where
  toFun α i m := α (finProdFinEquiv (i, m))
  invFun q p := q (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  left_inv α := funext fun p ↦ by
    change α (finProdFinEquiv ((finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2)) = α p
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv q := funext fun i ↦ funext fun m ↦ by
    change q (finProdFinEquiv.symm (finProdFinEquiv (i, m))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i, m))).2 = q i m
    rw [Equiv.symm_apply_apply]

private lemma prod_finProdFinEquiv_pow {M : ℕ} (y : Fin n → Fin M → ℂ) (α : Fin (n * M) → ℕ) :
    (∏ p : Fin (n * M), (y (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) ^ α p) =
      ∏ i : Fin n, ∏ m : Fin M, y i m ^ α (finProdFinEquiv (i, m)) := by
  have h1 :
      (∏ p : Fin (n * M), (y (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) ^ α p) =
        ∏ ab : Fin n × Fin M, y ab.1 ab.2 ^ α (finProdFinEquiv ab) := by
    refine (Fintype.prod_equiv finProdFinEquiv
      (fun ab ↦ y ab.1 ab.2 ^ α (finProdFinEquiv ab))
      (fun p ↦ (y (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) ^ α p)
      fun ab ↦ ?_).symm
    simp only [Equiv.symm_apply_apply]
  exact h1.trans (Fintype.prod_prod_type _)

/-- Convergent Taylor series of `log Z_ε(y)` around `y = 0` on the open unit polydisc
(`lem:taylor_support`). -/
theorem hasSum_taylorCoeffTrotterLog {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    {ε : ℝ} (hε : 0 ≤ ε) (M : ℕ) {y : Fin n → Fin M → ℂ} (hy : ∀ i m, ‖y i m‖ < 1) :
    HasSum
      (fun q : Fin n → Fin M → ℕ ↦
        (∏ i : Fin n, ∏ m : Fin M, y i m ^ q i m) * taylorCoeffTrotterLog sys ε M q)
      (trotterLogPartFn sys ε M y) := by
  let z : Fin (n * M) → ℂ := fun p ↦ y (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  have hz_mem : z ∈ openPolydisc (Fin (n * M)) := by
    rw [mem_openPolydisc]
    intro p
    exact hy _ _
  have hsum_flat := Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
    (isOpen_openPolydisc (Fin (n * M))) (isCompleteReinhardt_openPolydisc (Fin (n * M)))
    (differentiableOn_flatTrotterLogPartFn hsys hε M) hz_mem
  have hval : flatTrotterLogPartFn sys ε M z = trotterLogPartFn sys ε M y := by
    dsimp only [flatTrotterLogPartFn, z]
    congr 1
    ext i m
    rw [Equiv.symm_apply_apply]
  rw [hval] at hsum_flat
  have hterm : (fun α : Fin (n * M) → ℕ ↦
        (∏ p : Fin (n * M), z p ^ α p) •
          Complex.holomorphicTaylorCoeff (flatTrotterLogPartFn sys ε M) 0 α) =
      fun α ↦
        (∏ i : Fin n, ∏ m : Fin M, y i m ^ (natGridEquiv n M α) i m) *
          taylorCoeffTrotterLog sys ε M (natGridEquiv n M α) := by
    ext α
    rw [smul_eq_mul, prod_finProdFinEquiv_pow]
    dsimp only [taylorCoeffTrotterLog, natGridEquiv, Equiv.coe_fn_mk]
    congr 2
    ext p
    exact congrArg α (Equiv.apply_symm_apply finProdFinEquiv p).symm
  rw [hterm] at hsum_flat
  exact ((natGridEquiv n M).hasSum_iff).mp hsum_flat

end TaylorSeries

/-! ### Part 2: Dead-Layer Cutting Factorization and `lem:taylor_support` -/

section TaylorSupport

variable {n : ℕ}

private def maskLayers {M : ℕ} (U : Finset (Fin M)) (y : Fin n → Fin M → ℂ) :
    Fin n → Fin M → ℂ :=
  fun i m ↦ if m ∈ U then y i m else 0

private lemma maskLayers_apply_of_mem {M : ℕ} {U : Finset (Fin M)} {y : Fin n → Fin M → ℂ}
    {i : Fin n} {m : Fin M} (hm : m ∈ U) : maskLayers U y i m = y i m := by
  simp [maskLayers, hm]

private lemma maskLayers_apply_of_notMem {M : ℕ} {U : Finset (Fin M)} {y : Fin n → Fin M → ℂ}
    {i : Fin n} {m : Fin M} (hm : m ∉ U) : maskLayers U y i m = 0 := by
  simp [maskLayers, hm]

private def stepFactor {M : ℕ} (hM : 0 < M) (K : QubitMat n) (y : Fin n → Fin M → ℂ)
    (x : Fin M → Fin n → Bool) (m : Fin M) : ℂ :=
  K (x m) (x ⟨(m.val + 1) % M, Nat.mod_lt _ hM⟩) *
    ∏ j : Fin n, if x m j then y j m else 1

private lemma stepFactor_eq_zero_of_layer_zero {M : ℕ} (hM : 0 < M) (K : QubitMat n)
    {y : Fin n → Fin M → ℂ} {m₀ : Fin M} (hy : ∀ j, y j m₀ = 0)
    {x : Fin M → Fin n → Bool} (hx : x m₀ ≠ fun _ ↦ false) :
    stepFactor hM K y x m₀ = 0 := by
  have hne : ∃ j₀ : Fin n, x m₀ j₀ = true := by
    by_contra! hfa
    apply hx
    ext j
    cases hxj : x m₀ j
    · rfl
    · exact absurd hxj (hfa j)
  obtain ⟨j₀, hj₀⟩ := hne
  dsimp only [stepFactor]
  have hp0 : (∏ j : Fin n, if x m₀ j then y j m₀ else 1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀, hy j₀])
  rw [hp0, mul_zero]

private lemma trotterPartFn_dead_layers_factor (sys : TwoQubitSystem n) (ε : ℝ) {M : ℕ}
    (hM : 0 < M) {m₁ m₂ : Fin M} (hm₁0 : 0 < m₁.val) (hm₁₂ : m₁.val < m₂.val)
    (y : Fin n → Fin M → ℂ) (hy₁ : ∀ j, y j m₁ = 0) (hy₂ : ∀ j, y j m₂ = 0) :
    let K : QubitMat n := (trotterHalfStep sys ε)ᴴ * trotterHalfStep sys ε
    let z₀ : Fin n → Bool := fun _ ↦ false
    let I₁ : Finset (Fin M) := Finset.univ.filter (fun m ↦ m₁.val ≤ m.val ∧ m.val < m₂.val)
    let I₂ : Finset (Fin M) := Finset.univ.filter (fun m ↦ m.val < m₁.val ∨ m₂.val ≤ m.val)
    let X₁ : Finset (Fin M → Fin n → Bool) :=
      Finset.univ.filter (fun x ↦ (∀ m ∈ I₁ᶜ, x m = z₀) ∧ x m₁ = z₀)
    let X₂ : Finset (Fin M → Fin n → Bool) :=
      Finset.univ.filter (fun x ↦ (∀ m ∈ I₂ᶜ, x m = z₀) ∧ x m₂ = z₀)
    trotterPartFn sys ε M y =
      (∑ x₁ ∈ X₁, ∏ m ∈ I₁, stepFactor hM K y x₁ m) *
        (∑ x₂ ∈ X₂, ∏ m ∈ I₂, stepFactor hM K y x₂ m) := by
  intro K z₀ I₁ I₂ X₁ X₂
  let X₁₂ : Finset (Fin M → Fin n → Bool) :=
    Finset.univ.filter (fun x ↦ x m₁ = z₀ ∧ x m₂ = z₀)
  have hdisj : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    simp only [I₁, I₂, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
    omega
  have hunion : I₁ ∪ I₂ = Finset.univ := by
    ext m
    simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hI₂_eq : I₂ = I₁ᶜ := by
    ext m
    simp only [I₁, I₂, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hI₁_eq : I₁ = I₂ᶜ := by
    ext m
    simp only [I₁, I₂, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hm₁_I₁ : m₁ ∈ I₁ := by
    simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_rfl, hm₁₂⟩
  have hm₂_I₂ : m₂ ∈ I₂ := by
    simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr le_rfl
  have hsum_restrict : trotterPartFn sys ε M y =
      ∑ x ∈ X₁₂, (∏ m ∈ I₁, stepFactor hM K y x m) * (∏ m ∈ I₂, stepFactor hM K y x m) := by
    rw [trotterPartFn_eq_sum_prod hM y (trotterHalfStep_mul_inv sys ε)
      (trotterHalfStepInv_mul sys ε)]
    change (∑ x : Fin M → Fin n → Bool, ∏ m : Fin M, stepFactor hM K y x m) = _
    rw [← Finset.sum_filter_of_ne (p := fun x ↦ x m₁ = z₀ ∧ x m₂ = z₀)]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.prod_union hdisj, hunion]
    · intro x _ hnz
      by_contra hnot
      have hx_or : x m₁ ≠ z₀ ∨ x m₂ ≠ z₀ := not_and_or.mp hnot
      rcases hx_or with hx1 | hx2
      · exact hnz (Finset.prod_eq_zero (Finset.mem_univ m₁)
          (stepFactor_eq_zero_of_layer_zero hM K hy₁ hx1))
      · exact hnz (Finset.prod_eq_zero (Finset.mem_univ m₂)
          (stepFactor_eq_zero_of_layer_zero hM K hy₂ hx2))
  have hprod_sum :
      (∑ x₁ ∈ X₁, ∏ m ∈ I₁, stepFactor hM K y x₁ m) *
        (∑ x₂ ∈ X₂, ∏ m ∈ I₂, stepFactor hM K y x₂ m) =
      ∑ p ∈ X₁ ×ˢ X₂,
        (∏ m ∈ I₁, stepFactor hM K y p.1 m) * (∏ m ∈ I₂, stepFactor hM K y p.2 m) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hsum_restrict, hprod_sum]
  let combine : (Fin M → Fin n → Bool) × (Fin M → Fin n → Bool) → (Fin M → Fin n → Bool) :=
    fun p m ↦ if m ∈ I₁ then p.1 m else p.2 m
  let split : (Fin M → Fin n → Bool) → (Fin M → Fin n → Bool) × (Fin M → Fin n → Bool) :=
    fun x ↦ (fun m ↦ if m ∈ I₁ then x m else z₀, fun m ↦ if m ∈ I₂ then x m else z₀)
  refine (Finset.sum_bij' (fun p _ ↦ combine p) (fun x _ ↦ split x) ?_ ?_ ?_ ?_ ?_).symm
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    simp only [X₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
    simp only [X₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
    simp only [X₁₂, Finset.mem_filter, Finset.mem_univ, true_and, combine]
    refine ⟨by simp [hm₁_I₁, hp1.2], ?_⟩
    have hm₂_not : m₂ ∉ I₁ := by
      rw [hI₂_eq, Finset.mem_compl] at hm₂_I₂
      exact hm₂_I₂
    simp [hm₂_not, hp2.2]
  · intro x hx
    simp only [X₁₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · simp only [X₁, Finset.mem_filter, Finset.mem_univ, true_and, split]
      refine ⟨fun m hm ↦ ?_, by simp [hm₁_I₁, hx.1]⟩
      have hm_not : m ∉ I₁ := Finset.mem_compl.mp hm
      simp [hm_not]
    · simp only [X₂, Finset.mem_filter, Finset.mem_univ, true_and, split]
      refine ⟨fun m hm ↦ ?_, by simp [hm₂_I₂, hx.2]⟩
      have hm_not : m ∉ I₂ := Finset.mem_compl.mp hm
      simp [hm_not]
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    simp only [X₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
    simp only [X₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
    ext m
    · dsimp only [split, combine]
      by_cases hm : m ∈ I₁
      · simp [hm]
      · simp [hm, hp1.1 m (Finset.mem_compl.mpr hm)]
    · dsimp only [split, combine]
      by_cases hm : m ∈ I₂
      · have hm_not : m ∉ I₁ := Finset.disjoint_right.mp hdisj hm
        simp [hm, hm_not]
      · simp [hm, hp2.1 m (Finset.mem_compl.mpr hm)]
  · intro x _
    ext m
    dsimp only [combine, split]
    by_cases hm : m ∈ I₁
    · simp [hm]
    · have hm2 : m ∈ I₂ := hI₂_eq ▸ Finset.mem_compl.mpr hm
      simp [hm, hm2]
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    simp only [X₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
    simp only [X₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
    symm
    congr 1
    · refine Finset.prod_congr rfl fun m hm ↦ ?_
      dsimp only [stepFactor, combine]
      have hm1 : m ∈ I₁ := hm
      simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and] at hm1
      let next : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ hM⟩
      have hnext_val : next.val = m.val + 1 :=
        Nat.mod_eq_of_lt (lt_of_le_of_lt hm1.2 m₂.isLt)
      have hnext_eq : combine p next = p.1 next := by
        dsimp only [combine]
        by_cases hnm : next ∈ I₁
        · simp only [hnm, ↓reduceIte]
        · simp only [hnm, ↓reduceIte]
          rcases lt_or_eq_of_le (Nat.succ_le_of_lt hm1.2) with hlt | heq
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨hm1.1.trans (by omega), by omega⟩⟩ : next ∈ I₁) hnm
          · have hm₂_next : next = m₂ := Fin.ext (hnext_val.trans heq)
            have hm₂_c : m₂ ∈ I₁ᶜ := hI₂_eq ▸ hm₂_I₂
            rw [hm₂_next, hp2.2, hp1.1 m₂ hm₂_c]
      simp only [hm, ↓reduceIte]
      change K (p.1 m) (combine p next) * _ = K (p.1 m) (p.1 next) * _
      rw [hnext_eq]
    · refine Finset.prod_congr rfl fun m hm ↦ ?_
      dsimp only [stepFactor, combine]
      have hm_not : m ∉ I₁ := Finset.disjoint_right.mp hdisj hm
      have hm2 : m ∈ I₂ := hm
      simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and] at hm2
      let next : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ hM⟩
      have hnext_eq : combine p next = p.2 next := by
        dsimp only [combine]
        by_cases hnm : next ∈ I₁
        · simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and] at hnm
          have hm1_next : next = m₁ := by
            rcases hm2 with hlt | hge
            · have hnv : next.val = m.val + 1 := Nat.mod_eq_of_lt (by omega)
              exact Fin.ext (by omega)
            · by_cases hltM : m.val + 1 < M
              · have hnv : next.val = m.val + 1 := Nat.mod_eq_of_lt hltM
                exact Fin.ext (by omega)
              · have hmM : m.val + 1 = M := by omega
                have hnv : next.val = 0 := by dsimp [next]; rw [hmM, Nat.mod_self]
                exact absurd (hm₁0.trans_le hnm.1) (by omega)
          rw [hm1_next]
          simp only [hm₁_I₁, ↓reduceIte]
          rw [hp1.2, hp2.1 m₁ (hI₁_eq ▸ hm₁_I₁)]
        · simp only [hnm, ↓reduceIte]
      simp only [hm_not, ↓reduceIte]
      change K (p.2 m) (combine p next) * _ = K (p.2 m) (p.2 next) * _
      rw [hnext_eq]

private lemma trotterPartFn_dead_layers_mul (sys : TwoQubitSystem n) (ε : ℝ) {M : ℕ}
    (hM : 0 < M) {m₁ m₂ : Fin M} (hm₁0 : 0 < m₁.val) (hm₁₂ : m₁.val < m₂.val)
    (y : Fin n → Fin M → ℂ) :
    let U₁ : Finset (Fin M) := Finset.univ.filter (fun m ↦ m₁.val < m.val ∧ m.val < m₂.val)
    let U₂ : Finset (Fin M) := Finset.univ.filter (fun m ↦ m.val < m₁.val ∨ m₂.val < m.val)
    trotterPartFn sys ε M (maskLayers (U₁ ∪ U₂) y) * trotterPartFn sys ε M 0 =
      trotterPartFn sys ε M (maskLayers U₁ y) * trotterPartFn sys ε M (maskLayers U₂ y) := by
  intro U₁ U₂
  let K : QubitMat n := (trotterHalfStep sys ε)ᴴ * trotterHalfStep sys ε
  let z₀ : Fin n → Bool := fun _ ↦ false
  let I₁ : Finset (Fin M) := Finset.univ.filter (fun m ↦ m₁.val ≤ m.val ∧ m.val < m₂.val)
  let I₂ : Finset (Fin M) := Finset.univ.filter (fun m ↦ m.val < m₁.val ∨ m₂.val ≤ m.val)
  let X₁ : Finset (Fin M → Fin n → Bool) :=
    Finset.univ.filter (fun x ↦ (∀ m ∈ I₁ᶜ, x m = z₀) ∧ x m₁ = z₀)
  let X₂ : Finset (Fin M → Fin n → Bool) :=
    Finset.univ.filter (fun x ↦ (∀ m ∈ I₂ᶜ, x m = z₀) ∧ x m₂ = z₀)
  have hm₁_U₁₂ : m₁ ∉ U₁ ∪ U₂ := by
    simp only [U₁, U₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hm₂_U₁₂ : m₂ ∉ U₁ ∪ U₂ := by
    simp only [U₁, U₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hm₁_U₁ : m₁ ∉ U₁ := fun h ↦ hm₁_U₁₂ (Finset.mem_union_left U₂ h)
  have hm₂_U₁ : m₂ ∉ U₁ := fun h ↦ hm₂_U₁₂ (Finset.mem_union_left U₂ h)
  have hm₁_U₂ : m₁ ∉ U₂ := fun h ↦ hm₁_U₁₂ (Finset.mem_union_right U₁ h)
  have hm₂_U₂ : m₂ ∉ U₂ := fun h ↦ hm₂_U₁₂ (Finset.mem_union_right U₁ h)
  have hZ12 := trotterPartFn_dead_layers_factor sys ε hM hm₁0 hm₁₂ (maskLayers (U₁ ∪ U₂) y)
    (fun j ↦ maskLayers_apply_of_notMem hm₁_U₁₂)
    (fun j ↦ maskLayers_apply_of_notMem hm₂_U₁₂)
  have hZ1 := trotterPartFn_dead_layers_factor sys ε hM hm₁0 hm₁₂ (maskLayers U₁ y)
    (fun j ↦ maskLayers_apply_of_notMem hm₁_U₁)
    (fun j ↦ maskLayers_apply_of_notMem hm₂_U₁)
  have hZ2 := trotterPartFn_dead_layers_factor sys ε hM hm₁0 hm₁₂ (maskLayers U₂ y)
    (fun j ↦ maskLayers_apply_of_notMem hm₁_U₂)
    (fun j ↦ maskLayers_apply_of_notMem hm₂_U₂)
  have hZ0 := trotterPartFn_dead_layers_factor sys ε hM hm₁0 hm₁₂ 0
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  dsimp only at hZ12 hZ1 hZ2 hZ0
  change trotterPartFn sys ε M (maskLayers (U₁ ∪ U₂) y) = _ at hZ12
  change trotterPartFn sys ε M (maskLayers U₁ y) = _ at hZ1
  change trotterPartFn sys ε M (maskLayers U₂ y) = _ at hZ2
  change trotterPartFn sys ε M 0 = _ at hZ0
  have hA₁ : (∑ x₁ ∈ X₁, ∏ m ∈ I₁, stepFactor hM K (maskLayers (U₁ ∪ U₂) y) x₁ m) =
      ∑ x₁ ∈ X₁, ∏ m ∈ I₁, stepFactor hM K (maskLayers U₁ y) x₁ m := by
    refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.prod_congr rfl fun m hm ↦ ?_
    simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hm_not_U₂ : m ∉ U₂ := by
      simp only [U₂, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have heq : ∀ j, maskLayers (U₁ ∪ U₂) y j m = maskLayers U₁ y j m := fun j ↦ by
      simp [maskLayers, Finset.mem_union, hm_not_U₂]
    simp [stepFactor, heq]
  have hA₂ : (∑ x₂ ∈ X₂, ∏ m ∈ I₂, stepFactor hM K (maskLayers (U₁ ∪ U₂) y) x₂ m) =
      ∑ x₂ ∈ X₂, ∏ m ∈ I₂, stepFactor hM K (maskLayers U₂ y) x₂ m := by
    refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.prod_congr rfl fun m hm ↦ ?_
    simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hm_not_U₁ : m ∉ U₁ := by
      simp only [U₁, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have heq : ∀ j, maskLayers (U₁ ∪ U₂) y j m = maskLayers U₂ y j m := fun j ↦ by
      simp [maskLayers, Finset.mem_union, hm_not_U₁]
    simp [stepFactor, heq]
  have hB₁ : (∑ x₁ ∈ X₁, ∏ m ∈ I₁, stepFactor hM K (maskLayers U₂ y) x₁ m) =
      ∑ x₁ ∈ X₁, ∏ m ∈ I₁, stepFactor hM K 0 x₁ m := by
    refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.prod_congr rfl fun m hm ↦ ?_
    simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hm_not_U₂ : m ∉ U₂ := by
      simp only [U₂, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have heq : ∀ j, maskLayers U₂ y j m = (0 : Fin n → Fin M → ℂ) j m := fun j ↦ by
      simp [maskLayers, hm_not_U₂]
    simp [stepFactor, heq]
  have hB₂ : (∑ x₂ ∈ X₂, ∏ m ∈ I₂, stepFactor hM K (maskLayers U₁ y) x₂ m) =
      ∑ x₂ ∈ X₂, ∏ m ∈ I₂, stepFactor hM K 0 x₂ m := by
    refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.prod_congr rfl fun m hm ↦ ?_
    simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hm_not_U₁ : m ∉ U₁ := by
      simp only [U₁, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have heq : ∀ j, maskLayers U₁ y j m = (0 : Fin n → Fin M → ℂ) j m := fun j ↦ by
      simp [maskLayers, hm_not_U₁]
    simp [stepFactor, heq]
  rw [hZ12, hZ0, hZ1, hZ2, hA₁, hA₂, hB₁, hB₂]
  ring

private def projPred {d : ℕ} (P : Fin d → Prop) [DecidablePred P] (w : Fin d → ℂ) :
    Fin d → ℂ :=
  fun p ↦ if P p then w p else 0

private lemma projPred_mem_openPolydisc {d : ℕ} (P : Fin d → Prop) [DecidablePred P]
    {w : Fin d → ℂ} (hw : w ∈ openPolydisc (Fin d)) :
    projPred P w ∈ openPolydisc (Fin d) := by
  rw [mem_openPolydisc] at hw ⊢
  intro p
  dsimp only [projPred]
  split_ifs
  · exact hw p
  · simp

private lemma differentiableOn_projPred_comp {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (openPolydisc (Fin d)))
    (P : Fin d → Prop) [DecidablePred P] :
    DifferentiableOn ℂ (fun w ↦ F (projPred P w)) (openPolydisc (Fin d)) := by
  have hproj : Differentiable ℂ (projPred P) := by
    refine differentiable_pi.mpr fun p ↦ ?_
    by_cases hp : P p
    · have heq : (fun w : Fin d → ℂ ↦ projPred P w p) = fun w ↦ w p :=
        funext fun w ↦ by simp [projPred, hp]
      rw [heq]
      exact differentiable_apply p
    · have heq : (fun w : Fin d → ℂ ↦ projPred P w p) = fun _ ↦ 0 :=
        funext fun w ↦ by simp [projPred, hp]
      rw [heq]
      exact differentiable_const (0 : ℂ)
  exact hF.comp hproj.differentiableOn fun w hw ↦ projPred_mem_openPolydisc P hw

private lemma polydiscLog_projPred_comp {d : ℕ} (F : (Fin d → ℂ) → ℂ)
    (P : Fin d → Prop) [DecidablePred P] (w : Fin d → ℂ) :
    polydiscLog (fun z ↦ F (projPred P z)) w = polydiscLog F (projPred P w) := by
  have h0_arg : projPred P 0 = 0 := funext fun p ↦ by
    dsimp only [projPred]
    split_ifs <;> rfl
  have h0 : F (projPred P 0) = F 0 := congrArg F h0_arg
  have hslice : (fun s : ℝ ↦ F (projPred P ((s : ℂ) • w))) =
      fun s : ℝ ↦ F ((s : ℂ) • projPred P w) := by
    ext s
    congr 1
    ext p
    by_cases hp : P p <;> simp [projPred, hp]
  rw [polydiscLog_def, polydiscLog_def]
  change Complex.log (F (projPred P 0)) + _ = _
  rw [h0]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [hslice, congrFun hslice t]

private lemma hasSum_monomial_projPred {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (openPolydisc (Fin d)))
    (P : Fin d → Prop) [DecidablePred P] {w : Fin d → ℂ} (hw : w ∈ openPolydisc (Fin d)) :
    HasSum
      (fun α : Fin d → ℕ ↦
        (∏ p : Fin d, w p ^ α p) •
          (if ∀ p, ¬P p → α p = 0 then Complex.holomorphicTaylorCoeff f 0 α else 0))
      (f (projPred P w)) := by
  have hsum := Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
    (isOpen_openPolydisc (Fin d)) (isCompleteReinhardt_openPolydisc (Fin d))
    hf (projPred_mem_openPolydisc P hw)
  have hterm : (fun α : Fin d → ℕ ↦
        (∏ p : Fin d, (projPred P w p) ^ α p) • Complex.holomorphicTaylorCoeff f 0 α) =
      fun α : Fin d → ℕ ↦
        (∏ p : Fin d, w p ^ α p) •
          (if ∀ p, ¬P p → α p = 0 then Complex.holomorphicTaylorCoeff f 0 α else 0) := by
    ext α
    split_ifs with hsup
    · congr 1
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      dsimp only [projPred]
      split_ifs with hp
      · rfl
      · simp [hsup p hp]
    · rw [smul_zero]
      push Not at hsup
      obtain ⟨p₀, hp₀_not, hp₀_ne⟩ := hsup
      have hp0 : (∏ p : Fin d, (projPred P w p) ^ α p) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [projPred, hp₀_not, hp₀_ne])
      rw [hp0, zero_smul]
  rwa [hterm] at hsum

private lemma taylorCoeffTrotterLog_eq_zero_of_dead_layers {sys : TwoQubitSystem n}
    (hsys : sys.IsLeeYang) {ε : ℝ} (hε : 0 ≤ ε) {M k : ℕ}
    (hk1 : 1 ≤ k) (hkM : k ≤ M - 1) (q : Fin n → Fin M → ℕ)
    (h0 : ∃ j₀ : Fin n, 1 ≤ q j₀ ⟨0, by omega⟩)
    (hk : ∃ jₖ : Fin n, 1 ≤ q jₖ ⟨k, by omega⟩)
    (hm₁ : ∃ m₁ : Fin M, 0 < m₁.val ∧ m₁.val < k ∧ ∀ j, q j m₁ = 0)
    (hm₂ : ∃ m₂ : Fin M, k < m₂.val ∧ ∀ j, q j m₂ = 0) :
    taylorCoeffTrotterLog sys ε M q = 0 := by
  have hM : 0 < M := by omega
  obtain ⟨j₀, hj₀⟩ := h0
  obtain ⟨jₖ, hjₖ⟩ := hk
  obtain ⟨m₁, hm₁0, hm₁k, hq₁⟩ := hm₁
  obtain ⟨m₂, hm₂k, hq₂⟩ := hm₂
  have hm₁₂ : m₁.val < m₂.val := hm₁k.trans hm₂k
  let U₁ : Finset (Fin M) := Finset.univ.filter (fun m ↦ m₁.val < m.val ∧ m.val < m₂.val)
  let U₂ : Finset (Fin M) := Finset.univ.filter (fun m ↦ m.val < m₁.val ∨ m₂.val < m.val)
  let F : (Fin (n * M) → ℂ) → ℂ :=
    fun w ↦ trotterPartFn sys ε M (fun i m ↦ w (finProdFinEquiv (i, m)))
  have hF_diff : DifferentiableOn ℂ F (openPolydisc (Fin (n * M))) := by
    let L : (Fin (n * M) → ℂ) → (Fin n × Fin M → ℂ) := fun w p ↦ w (finProdFinEquiv p)
    have hL_diff : Differentiable ℂ L :=
      differentiable_pi.mpr fun p ↦ differentiable_apply (finProdFinEquiv p)
    have hL_maps : Set.MapsTo L (openPolydisc (Fin (n * M))) (openPolydisc (Fin n × Fin M)) := by
      intro w hw
      rw [mem_openPolydisc] at hw ⊢
      intro p
      exact hw (finProdFinEquiv p)
    exact ((differentiableOn_trotterPartFn_pair sys ε M).differentiableOn).comp
      hL_diff.differentiableOn hL_maps
  have hF_nz : ∀ w ∈ openPolydisc (Fin (n * M)), F w ≠ 0 := by
    intro w hw
    rw [mem_openPolydisc] at hw
    exact trotterPartFn_ne_zero hsys hε M fun i m ↦ hw (finProdFinEquiv (i, m))
  let Sq : Fin (n * M) → Prop :=
    fun p ↦ 1 ≤ q (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  let P₁ : Fin (n * M) → Prop := fun p ↦ (finProdFinEquiv.symm p).2 ∈ U₁
  let P₂ : Fin (n * M) → Prop := fun p ↦ (finProdFinEquiv.symm p).2 ∈ U₂
  let P₁q : Fin (n * M) → Prop := fun p ↦ Sq p ∧ P₁ p
  let P₂q : Fin (n * M) → Prop := fun p ↦ Sq p ∧ P₂ p
  have hSq_cover : ∀ p, Sq p → P₁ p ∨ P₂ p := by
    intro p hp
    let m := (finProdFinEquiv.symm p).2
    let j := (finProdFinEquiv.symm p).1
    change 1 ≤ q j m at hp
    have hne1 : m ≠ m₁ := fun heq ↦ by rw [heq, hq₁ j] at hp; omega
    have hne2 : m ≠ m₂ := fun heq ↦ by rw [heq, hq₂ j] at hp; omega
    have hval1 : m.val ≠ m₁.val := fun h ↦ hne1 (Fin.ext h)
    have hval2 : m.val ≠ m₂.val := fun h ↦ hne2 (Fin.ext h)
    by_cases hlt1 : m.val < m₁.val
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hlt1⟩)
    · by_cases hgt2 : m₂.val < m.val
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hgt2⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by omega, by omega⟩⟩)
  have hmask_sq : ∀ w : Fin (n * M) → ℂ,
      F (projPred Sq w) =
        trotterPartFn sys ε M
          (maskLayers (U₁ ∪ U₂) (fun i m ↦ projPred Sq w (finProdFinEquiv (i, m)))) := by
    intro w
    dsimp only [F]
    congr 1
    ext i m
    by_cases hq : 1 ≤ q i m
    · have hSq : Sq (finProdFinEquiv (i, m)) := by
        dsimp only [Sq]; rwa [Equiv.symm_apply_apply]
      have hmU : m ∈ U₁ ∪ U₂ := by
        rcases hSq_cover _ hSq with hp1 | hp2
        · dsimp only [P₁] at hp1; rw [Equiv.symm_apply_apply] at hp1
          exact Finset.mem_union_left U₂ hp1
        · dsimp only [P₂] at hp2; rw [Equiv.symm_apply_apply] at hp2
          exact Finset.mem_union_right U₁ hp2
      dsimp only [maskLayers, projPred]
      simp [hmU, hSq]
    · have hSq : ¬Sq (finProdFinEquiv (i, m)) := by
        dsimp only [Sq]; rwa [Equiv.symm_apply_apply]
      dsimp only [maskLayers, projPred]
      simp [hSq]
  have hmask₁ : ∀ w : Fin (n * M) → ℂ,
      F (projPred P₁q w) =
        trotterPartFn sys ε M
          (maskLayers U₁ (fun i m ↦ projPred Sq w (finProdFinEquiv (i, m)))) := by
    intro w
    dsimp only [F]
    congr 1
    ext i m
    by_cases hmU : m ∈ U₁ <;> by_cases hq : 1 ≤ q i m
    · have hP1 : P₁q (finProdFinEquiv (i, m)) := by
        dsimp only [P₁q, P₁, Sq]; rw [Equiv.symm_apply_apply]; exact ⟨hq, hmU⟩
      have hSq : Sq (finProdFinEquiv (i, m)) := by
        dsimp only [Sq]; rwa [Equiv.symm_apply_apply]
      dsimp only [maskLayers, projPred]
      simp [hP1, hmU, hSq]
    · have hP1 : ¬P₁q (finProdFinEquiv (i, m)) := by
        dsimp only [P₁q, P₁, Sq]; rw [Equiv.symm_apply_apply]; exact fun h ↦ hq h.1
      have hSq : ¬Sq (finProdFinEquiv (i, m)) := by
        dsimp only [Sq]; rwa [Equiv.symm_apply_apply]
      dsimp only [maskLayers, projPred]
      simp [hP1, hmU, hSq]
    · have hP1 : ¬P₁q (finProdFinEquiv (i, m)) := by
        dsimp only [P₁q, P₁, Sq]; rw [Equiv.symm_apply_apply]; exact fun h ↦ hmU h.2
      dsimp only [maskLayers, projPred]
      simp [hP1, hmU]
    · have hP1 : ¬P₁q (finProdFinEquiv (i, m)) := by
        dsimp only [P₁q, P₁, Sq]; rw [Equiv.symm_apply_apply]; exact fun h ↦ hmU h.2
      dsimp only [maskLayers, projPred]
      simp [hP1, hmU]
  have hmask₂ : ∀ w : Fin (n * M) → ℂ,
      F (projPred P₂q w) =
        trotterPartFn sys ε M
          (maskLayers U₂ (fun i m ↦ projPred Sq w (finProdFinEquiv (i, m)))) := by
    intro w
    dsimp only [F]
    congr 1
    ext i m
    by_cases hmU : m ∈ U₂ <;> by_cases hq : 1 ≤ q i m
    · have hP2 : P₂q (finProdFinEquiv (i, m)) := by
        dsimp only [P₂q, P₂, Sq]; rw [Equiv.symm_apply_apply]; exact ⟨hq, hmU⟩
      have hSq : Sq (finProdFinEquiv (i, m)) := by
        dsimp only [Sq]; rwa [Equiv.symm_apply_apply]
      dsimp only [maskLayers, projPred]
      simp [hP2, hmU, hSq]
    · have hP2 : ¬P₂q (finProdFinEquiv (i, m)) := by
        dsimp only [P₂q, P₂, Sq]; rw [Equiv.symm_apply_apply]; exact fun h ↦ hq h.1
      have hSq : ¬Sq (finProdFinEquiv (i, m)) := by
        dsimp only [Sq]; rwa [Equiv.symm_apply_apply]
      dsimp only [maskLayers, projPred]
      simp [hP2, hmU, hSq]
    · have hP2 : ¬P₂q (finProdFinEquiv (i, m)) := by
        dsimp only [P₂q, P₂, Sq]; rw [Equiv.symm_apply_apply]; exact fun h ↦ hmU h.2
      dsimp only [maskLayers, projPred]
      simp [hP2, hmU]
    · have hP2 : ¬P₂q (finProdFinEquiv (i, m)) := by
        dsimp only [P₂q, P₂, Sq]; rw [Equiv.symm_apply_apply]; exact fun h ↦ hmU h.2
      dsimp only [maskLayers, projPred]
      simp [hP2, hmU]
  have hmul_eq : ∀ w : Fin (n * M) → ℂ,
      F (projPred Sq w) * trotterPartFn sys ε M 0 = F (projPred P₁q w) * F (projPred P₂q w) := by
    intro w
    rw [hmask_sq, hmask₁, hmask₂]
    exact trotterPartFn_dead_layers_mul sys ε hM hm₁0 hm₁₂ _
  have hlog_eq : ∀ w ∈ openPolydisc (Fin (n * M)),
      flatTrotterLogPartFn sys ε M (projPred Sq w) +
          Complex.log (trotterPartFn sys ε M 0) =
        flatTrotterLogPartFn sys ε M (projPred P₁q w) +
          flatTrotterLogPartFn sys ε M (projPred P₂q w) := by
    intro w hw
    have hc_diff : DifferentiableOn ℂ (fun _ : Fin (n * M) → ℂ ↦ trotterPartFn sys ε M 0)
        (openPolydisc (Fin (n * M))) := differentiable_const _ |>.differentiableOn
    have hc_nz : ∀ z ∈ openPolydisc (Fin (n * M)), trotterPartFn sys ε M 0 ≠ 0 :=
      fun _ _ ↦ (re_trotterPartFn_zero_pos sys ε M).ne' ∘ congrArg Complex.re
    have hFsq_diff := differentiableOn_projPred_comp hF_diff Sq
    have hF1_diff := differentiableOn_projPred_comp hF_diff P₁q
    have hF2_diff := differentiableOn_projPred_comp hF_diff P₂q
    have hFsq_nz : ∀ z ∈ openPolydisc (Fin (n * M)), F (projPred Sq z) ≠ 0 :=
      fun z hz ↦ hF_nz _ (projPred_mem_openPolydisc Sq hz)
    have hF1_nz : ∀ z ∈ openPolydisc (Fin (n * M)), F (projPred P₁q z) ≠ 0 :=
      fun z hz ↦ hF_nz _ (projPred_mem_openPolydisc P₁q hz)
    have hF2_nz : ∀ z ∈ openPolydisc (Fin (n * M)), F (projPred P₂q z) ≠ 0 :=
      fun z hz ↦ hF_nz _ (projPred_mem_openPolydisc P₂q hz)
    have h0_proj : ∀ (P : Fin (n * M) → Prop) [DecidablePred P],
        projPred P 0 = 0 := fun P _ ↦ funext fun p ↦ by
      dsimp only [projPred]; split_ifs <;> rfl
    have h0_im : (F (projPred Sq 0)).im = 0 := by
      rw [h0_proj]; exact im_trotterPartFn_zero sys ε M
    have h0_re : 0 < (F (projPred Sq 0)).re := by
      rw [h0_proj]; exact re_trotterPartFn_zero_pos sys ε M
    have h1_im : (F (projPred P₁q 0)).im = 0 := by
      rw [h0_proj]; exact im_trotterPartFn_zero sys ε M
    have h1_re : 0 < (F (projPred P₁q 0)).re := by
      rw [h0_proj]; exact re_trotterPartFn_zero_pos sys ε M
    have h_lhs := polydiscLog_mul hFsq_diff hFsq_nz h0_im h0_re hc_diff hc_nz hw
    have h_rhs := polydiscLog_mul hF1_diff hF1_nz h1_im h1_re hF2_diff hF2_nz hw
    have hfun_eq : (fun z ↦ F (projPred Sq z) * trotterPartFn sys ε M 0) =
        fun z ↦ F (projPred P₁q z) * F (projPred P₂q z) := funext hmul_eq
    rw [hfun_eq] at h_lhs
    have h_comb := h_lhs.symm.trans h_rhs
    have hc_log : polydiscLog (fun _ : Fin (n * M) → ℂ ↦ trotterPartFn sys ε M 0) w =
        Complex.log (trotterPartFn sys ε M 0) := by
      rw [polydiscLog_def]
      simp only [deriv_const', zero_div, intervalIntegral.integral_zero, add_zero]
    rw [polydiscLog_projPred_comp, polydiscLog_projPred_comp, polydiscLog_projPred_comp,
      ← flatTrotterLogPartFn_eq_polydiscLog, ← flatTrotterLogPartFn_eq_polydiscLog,
      ← flatTrotterLogPartFn_eq_polydiscLog, hc_log] at h_comb
    exact h_comb
  let a := Complex.holomorphicTaylorCoeff (flatTrotterLogPartFn sys ε M) 0
  let c₀ : (Fin (n * M) → ℕ) → ℂ := fun α ↦ if ∀ p, ¬Sq p → α p = 0 then a α else 0
  let c₁ : (Fin (n * M) → ℕ) → ℂ := fun α ↦ if ∀ p, ¬P₁q p → α p = 0 then a α else 0
  let c₂ : (Fin (n * M) → ℕ) → ℂ := fun α ↦ if ∀ p, ¬P₂q p → α p = 0 then a α else 0
  let c_const : (Fin (n * M) → ℕ) → ℂ :=
    fun α ↦ if α = 0 then Complex.log (trotterPartFn sys ε M 0) else 0
  have huniq := Complex.existsUnique_hasSum_monomial_of_isCompleteReinhardt
    ⟨0, zero_mem_openPolydisc (Fin (n * M))⟩
    (isOpen_openPolydisc (Fin (n * M)))
    (isCompleteReinhardt_openPolydisc (Fin (n * M)))
    (differentiableOn_projPred_comp (differentiableOn_flatTrotterLogPartFn hsys hε M) Sq)
  have hsum_lhs : ∀ w ∈ openPolydisc (Fin (n * M)),
      HasSum (fun α ↦ (∏ p, w p ^ α p) • c₀ α)
        (flatTrotterLogPartFn sys ε M (projPred Sq w)) :=
    fun w hw ↦ hasSum_monomial_projPred (differentiableOn_flatTrotterLogPartFn hsys hε M) Sq hw
  have hsum_rhs : ∀ w ∈ openPolydisc (Fin (n * M)),
      HasSum (fun α ↦ (∏ p, w p ^ α p) • (c₁ α + c₂ α - c_const α))
        (flatTrotterLogPartFn sys ε M (projPred Sq w)) := by
    intro w hw
    have hs1 := hasSum_monomial_projPred (differentiableOn_flatTrotterLogPartFn hsys hε M) P₁q hw
    have hs2 := hasSum_monomial_projPred (differentiableOn_flatTrotterLogPartFn hsys hε M) P₂q hw
    have hsc : HasSum (fun α : Fin (n * M) → ℕ ↦ (∏ p, w p ^ α p) • c_const α)
        (Complex.log (trotterPartFn sys ε M 0)) := by
      have heq : (fun α : Fin (n * M) → ℕ ↦ (∏ p, w p ^ α p) • c_const α) =
          fun α ↦ if α = 0 then Complex.log (trotterPartFn sys ε M 0) else 0 := by
        ext α
        by_cases hα : α = 0 <;> simp [c_const, hα]
      rw [heq]
      exact hasSum_ite_eq 0 _
    have hcomb := (hs1.add hs2).sub hsc
    have hgoal : flatTrotterLogPartFn sys ε M (projPred P₁q w) +
          flatTrotterLogPartFn sys ε M (projPred P₂q w) -
          Complex.log (trotterPartFn sys ε M 0) =
        flatTrotterLogPartFn sys ε M (projPred Sq w) := by
      rw [← hlog_eq w hw]
      ring
    rw [hgoal] at hcomb
    convert hcomb using 1
    ext α
    rw [smul_sub, smul_add]
  have hcoeff_eq : c₀ = fun α ↦ c₁ α + c₂ α - c_const α :=
    huniq.unique hsum_lhs hsum_rhs
  let αq : Fin (n * M) → ℕ :=
    fun p ↦ q (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  have h_lhs_val : c₀ αq = taylorCoeffTrotterLog sys ε M q := by
    have hsup : ∀ p, ¬Sq p → αq p = 0 := fun p hp ↦ by
      simp only [Sq, not_le] at hp
      exact Nat.lt_one_iff.mp hp
    change (if ∀ p, ¬Sq p → αq p = 0 then a αq else 0) = a αq
    split_ifs
    rfl
  let p₀ : Fin (n * M) := finProdFinEquiv (j₀, ⟨0, hM⟩)
  let pₖ : Fin (n * M) := finProdFinEquiv (jₖ, ⟨k, by omega⟩)
  have hc1_val : c₁ αq = 0 := by
    have hnot : ¬(∀ p, ¬P₁q p → αq p = 0) := by
      intro hall
      have hnp : ¬P₁q p₀ := by
        simp only [P₁q, P₁, p₀, U₁, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply]
        rintro ⟨_, h0, _⟩
        exact Nat.not_lt_zero _ h0
      have h0_val := hall p₀ hnp
      simp only [αq, p₀, Equiv.symm_apply_apply] at h0_val
      omega
    simp [c₁, hnot]
  have hc2_val : c₂ αq = 0 := by
    have hnot : ¬(∀ p, ¬P₂q p → αq p = 0) := by
      intro hall
      have hnp : ¬P₂q pₖ := by
        simp only [P₂q, P₂, pₖ, U₂, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply]
        rintro ⟨_, hlt | hgt⟩
        · exact Nat.lt_asymm hm₁k hlt
        · exact Nat.lt_asymm hm₂k hgt
      have hk_val := hall pₖ hnp
      simp only [αq, pₖ, Equiv.symm_apply_apply] at hk_val
      omega
    simp [c₂, hnot]
  have hcc_val : c_const αq = 0 := by
    have hne : αq ≠ 0 := by
      intro heq
      have hv := congrFun heq p₀
      simp only [αq, p₀, Equiv.symm_apply_apply, Pi.zero_apply] at hv
      omega
    simp [c_const, hne]
  have hres := congrFun hcoeff_eq αq
  rw [h_lhs_val, hc1_val, hc2_val, hcc_val] at hres
  simpa using hres

/-- **Lemma (`lem:taylor_support`)**: if the origin Taylor coefficient `a_q` of `log Z_ε(y)` is
nonzero and `supp(q)` contains a site in layer `0` and a site in layer `k` (`1 ≤ k ≤ M - 1`), then
the total degree satisfies `|q| ≥ min k (M - k) + 1`. -/
theorem sum_ge_of_taylorCoeffTrotterLog_ne_zero {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    {ε : ℝ} (hε : 0 ≤ ε) {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M - 1)
    (q : Fin n → Fin M → ℕ) (hq : taylorCoeffTrotterLog sys ε M q ≠ 0)
    (h0 : ∃ j₀ : Fin n, 1 ≤ q j₀ ⟨0, by omega⟩)
    (hk : ∃ jₖ : Fin n, 1 ≤ q jₖ ⟨k, by omega⟩) :
    min k (M - k) + 1 ≤ ∑ j : Fin n, ∑ m : Fin M, q j m := by
  have hM : 0 < M := by omega
  by_cases hm₁ : ∃ m₁ : Fin M, 0 < m₁.val ∧ m₁.val < k ∧ ∀ j, q j m₁ = 0
  · by_cases hm₂ : ∃ m₂ : Fin M, k < m₂.val ∧ ∀ j, q j m₂ = 0
    · exact absurd
        (taylorCoeffTrotterLog_eq_zero_of_dead_layers hsys hε hk1 hkM q h0 hk hm₁ hm₂) hq
    · push Not at hm₂
      let S_layers : Finset (Fin M) :=
        Finset.univ.filter (fun m ↦ m.val = 0 ∨ k ≤ m.val)
      have hlayer_pos : ∀ m ∈ S_layers, 1 ≤ ∑ j : Fin n, q j m := by
        intro m hm
        simp only [S_layers, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rcases hm with hm0 | hmk
        · obtain ⟨j₀, hj₀⟩ := h0
          have hm_eq : m = ⟨0, hM⟩ := Fin.ext hm0
          rw [hm_eq]
          exact hj₀.trans (Finset.single_le_sum (f := fun j ↦ q j ⟨0, hM⟩)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))
        · rcases eq_or_lt_of_le hmk with hmk_eq | hmk_lt
          · obtain ⟨jₖ, hjₖ⟩ := hk
            have hk_lt : k < M := by omega
            have hm_eq : m = ⟨k, hk_lt⟩ := Fin.ext hmk_eq.symm
            rw [hm_eq]
            exact hjₖ.trans (Finset.single_le_sum (f := fun j ↦ q j ⟨k, hk_lt⟩)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ jₖ))
          · obtain ⟨j, hj⟩ := hm₂ m hmk_lt
            have hj1 : 1 ≤ q j m := Nat.pos_of_ne_zero hj
            exact hj1.trans (Finset.single_le_sum (f := fun j ↦ q j m)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
      have hcard : S_layers.card = M - k + 1 := by
        let T_val : Finset ℕ := insert 0 (Finset.Ico k M)
        have hbij : S_layers.card = T_val.card := by
          refine Finset.card_bij (fun m _ ↦ m.val) ?_ ?_ ?_
          · intro m hm
            simp only [S_layers, Finset.mem_filter, Finset.mem_univ, true_and] at hm
            rcases hm with hm0 | hmk
            · simp [T_val, hm0]
            · exact Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨hmk, m.isLt⟩)
          · intro m _ m' _ hval
            exact Fin.ext hval
          · intro a ha
            simp only [T_val, Finset.mem_insert, Finset.mem_Ico] at ha
            rcases ha with rfl | ⟨hak, haM⟩
            · exact ⟨⟨0, hM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, rfl⟩
            · exact ⟨⟨a, haM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hak⟩, rfl⟩
        have h0_not : (0 : ℕ) ∉ Finset.Ico k M := by
          simp only [Finset.mem_Ico]; omega
        rw [hbij, Finset.card_insert_of_notMem h0_not, Nat.card_Ico]
      have hsum_le : M - k + 1 ≤ ∑ j : Fin n, ∑ m : Fin M, q j m := by
        calc
          M - k + 1 = ∑ _m ∈ S_layers, 1 := by simp [hcard]
          _ ≤ ∑ m ∈ S_layers, ∑ j : Fin n, q j m := Finset.sum_le_sum hlayer_pos
          _ ≤ ∑ m : Fin M, ∑ j : Fin n, q j m :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = ∑ j : Fin n, ∑ m : Fin M, q j m := Finset.sum_comm
      exact le_trans (by omega) hsum_le
  · push Not at hm₁
    let S_layers : Finset (Fin M) := Finset.univ.filter (fun m ↦ m.val ≤ k)
    have hlayer_pos : ∀ m ∈ S_layers, 1 ≤ ∑ j : Fin n, q j m := by
      intro m hm
      simp only [S_layers, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rcases Nat.eq_zero_or_pos m.val with hm0 | hm_pos
      · obtain ⟨j₀, hj₀⟩ := h0
        have hm_eq : m = ⟨0, hM⟩ := Fin.ext hm0
        rw [hm_eq]
        exact hj₀.trans (Finset.single_le_sum (f := fun j ↦ q j ⟨0, hM⟩)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))
      · rcases eq_or_lt_of_le hm with hmk | hmk_lt
        · obtain ⟨jₖ, hjₖ⟩ := hk
          have hk_lt : k < M := by omega
          have hm_eq : m = ⟨k, hk_lt⟩ := Fin.ext hmk
          rw [hm_eq]
          exact hjₖ.trans (Finset.single_le_sum (f := fun j ↦ q j ⟨k, hk_lt⟩)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ jₖ))
        · obtain ⟨j, hj⟩ := hm₁ m hm_pos hmk_lt
          have hj1 : 1 ≤ q j m := Nat.pos_of_ne_zero hj
          exact hj1.trans (Finset.single_le_sum (f := fun j ↦ q j m)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    have hcard : S_layers.card = k + 1 := by
      have hbij : S_layers.card = (Finset.range (k + 1)).card := by
        refine Finset.card_bij (fun m _ ↦ m.val) ?_ ?_ ?_
        · intro m hm
          simp only [S_layers, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact Finset.mem_range.mpr (by omega)
        · intro m _ m' _ hval
          exact Fin.ext hval
        · intro a ha
          have ha_lt : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_lt⟩, rfl⟩
      rwa [Finset.card_range] at hbij
    have hsum_le : k + 1 ≤ ∑ j : Fin n, ∑ m : Fin M, q j m := by
      calc
        k + 1 = ∑ _m ∈ S_layers, 1 := by simp [hcard]
        _ ≤ ∑ m ∈ S_layers, ∑ j : Fin n, q j m := Finset.sum_le_sum hlayer_pos
        _ ≤ ∑ m : Fin M, ∑ j : Fin n, q j m :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = ∑ j : Fin n, ∑ m : Fin M, q j m := Finset.sum_comm
    exact le_trans (by omega) hsum_le

end TaylorSupport

end Papers.arxiv_2607_10765
