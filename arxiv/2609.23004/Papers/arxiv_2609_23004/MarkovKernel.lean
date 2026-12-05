module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawen Zhang, Jingming Zhu, "Quantitative
   decomposition and approximation for quasi-local operators", arXiv:2609.23004,
   https://arxiv.org/abs/2609.23004. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23004/README.md.
-/

public import Papers.arxiv_2609_23004.Basic
public import Papers.arxiv_2609_23004.Operators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Reversible Finite-Support Markov Kernels and Symmetrized Markov Operators

This module formalizes reversible finite-support Markov kernels with positive summable reversing
weight $\nu$, edge weights, subset measures, edge boundaries, the Cheeger isoperimetric constant,
the self-adjoint symmetrized Markov operator on $\ell^2(Y; \mathbb{C})$, and the stationary
projection onto $\mathbb{C} v_\nu$. All results are proved under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2609_23004.ReversibleMarkovKernel`: reversible finite-support Markov kernel with
  positive summable reversing weight.
* `Papers.arxiv_2609_23004.ReversibleMarkovKernel.edgeWeight`,
  `Papers.arxiv_2609_23004.ReversibleMarkovKernel.nuSet`,
  `Papers.arxiv_2609_23004.ReversibleMarkovKernel.edgeBoundary`,
  `Papers.arxiv_2609_23004.ReversibleMarkovKernel.HasCheegerLowerBound`,
  `Papers.arxiv_2609_23004.ReversibleMarkovKernel.cheegerConst`:
  edge weights, subset measures, edge boundaries, and the Cheeger constant.
* `Papers.arxiv_2609_23004.ReversibleMarkovKernel.symKernel`,
  `Papers.arxiv_2609_23004.ReversibleMarkovKernel.symMarkovOp`,
  `Papers.arxiv_2609_23004.ReversibleMarkovKernel.stationaryVec`,
  `Papers.arxiv_2609_23004.ReversibleMarkovKernel.stationaryProj`:
  the self-adjoint symmetrized Markov operator and stationary projection on $\ell^2(Y; \mathbb{C})$.
* `Papers.arxiv_2609_23004.ReversibleMarkovKernel.matrixEntry_symMarkovOp`,
  `Papers.arxiv_2609_23004.ReversibleMarkovKernel.matrixEntry_symMarkovOp_eq_zero`:
  matrix entries of the symmetrized Markov operator.
-/

public section

open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2609_23004

universe u v

private theorem summable_of_finite_support {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {f : α → β} (hf : (Function.support f).Finite) : Summable f :=
  summable_of_ne_finset_zero (s := hf.toFinset) fun x hx ↦ by
    by_contra hne
    exact hx (hf.mem_toFinset.mpr hne)

/-- Any vector $g \in \ell^2(Y; \mathbb{C})$ has square-summable coordinate norms. -/
theorem ell2_summable_norm_sq {Y : Type u} (g : Ell2 Y ℂ) :
    Summable (fun x : Y ↦ ‖g x‖ ^ 2) := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).mp g.prop
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-! ## Section 1: Reversible Finite-Support Markov Kernels -/

/-- A reversible Markov kernel $\Pi$ on a discrete state space $Y$ with positive summable
reversing weight $\nu$ and finite-support transition rows. -/
structure ReversibleMarkovKernel (Y : Type u) where
  /-- Positive reversing weight $\nu(x) > 0$. -/
  nu : Y → ℝ
  /-- Positivity of the reversing weight. -/
  nu_pos : ∀ x, 0 < nu x
  /-- Summability of the reversing weight. -/
  nu_summable : Summable nu
  /-- Markov transition probabilities $\Pi(x, y) \ge 0$. -/
  Pi : Y → Y → ℝ
  /-- Nonnegativity of transition probabilities. -/
  Pi_nonneg : ∀ x y, 0 ≤ Pi x y
  /-- Each row $y \mapsto \Pi(x, y)$ has finite support. -/
  Pi_finite_support : ∀ x, (Function.support (Pi x)).Finite
  /-- Each row sums to $1$. -/
  Pi_sum_one : ∀ x, (∑' y : Y, Pi x y) = 1
  /-- Detailed balance $\Pi(x, y) \nu(x) = \Pi(y, x) \nu(y)$. -/
  reversible : ∀ x y, Pi x y * nu x = Pi y x * nu y

namespace ReversibleMarkovKernel

variable {Y : Type u} (K : ReversibleMarkovKernel Y)

theorem nu_nonneg (x : Y) : 0 ≤ K.nu x :=
  (K.nu_pos x).le

theorem Pi_summable (x : Y) : Summable (K.Pi x) :=
  summable_of_finite_support (K.Pi_finite_support x)

theorem Pi_le_one (x y : Y) : K.Pi x y ≤ 1 := by
  have h := (K.Pi_summable x).le_tsum y (fun z _ ↦ K.Pi_nonneg x z)
  rwa [K.Pi_sum_one x] at h

/-- Symmetric edge weight $w(x, y) := \Pi(x, y) \nu(x)$. -/
def edgeWeight (x y : Y) : ℝ :=
  K.Pi x y * K.nu x

lemma edgeWeight_def (x y : Y) :
    K.edgeWeight x y = K.Pi x y * K.nu x := by rfl

@[simp]
theorem edgeWeight_apply (x y : Y) :
    K.edgeWeight x y = K.Pi x y * K.nu x := by rfl

theorem edgeWeight_nonneg (x y : Y) : 0 ≤ K.edgeWeight x y :=
  mul_nonneg (K.Pi_nonneg x y) (K.nu_nonneg x)

theorem edgeWeight_symm (x y : Y) : K.edgeWeight x y = K.edgeWeight y x :=
  K.reversible x y

theorem edgeWeight_eq_zero_iff (x y : Y) : K.edgeWeight x y = 0 ↔ K.Pi x y = 0 := by
  rw [edgeWeight_apply, mul_eq_zero]
  exact or_iff_left (K.nu_pos x).ne'

theorem Pi_eq_zero_iff_symm (x y : Y) : K.Pi x y = 0 ↔ K.Pi y x = 0 := by
  rw [← K.edgeWeight_eq_zero_iff x y, K.edgeWeight_symm x y, K.edgeWeight_eq_zero_iff y x]

theorem edgeWeight_finite_support (x : Y) : (Function.support (K.edgeWeight x)).Finite := by
  refine (K.Pi_finite_support x).subset fun y hy ↦ ?_
  rw [Function.mem_support, ne_eq, K.edgeWeight_eq_zero_iff] at hy
  exact hy

theorem edgeWeight_summable (x : Y) : Summable (K.edgeWeight x) :=
  summable_of_finite_support (K.edgeWeight_finite_support x)

theorem tsum_edgeWeight (x : Y) : (∑' y : Y, K.edgeWeight x y) = K.nu x := by
  simp_rw [edgeWeight_apply]
  rw [tsum_mul_right, K.Pi_sum_one x, one_mul]

theorem summable_edgeWeight_prod : Summable (fun p : Y × Y ↦ K.edgeWeight p.1 p.2) := by
  refine (summable_prod_of_nonneg (fun p ↦ K.edgeWeight_nonneg p.1 p.2)).mpr
    ⟨fun x ↦ K.edgeWeight_summable x, ?_⟩
  simpa only [K.tsum_edgeWeight] using K.nu_summable

/-- Weight $\nu(A) := \sum_{x \in A} \nu(x)$ of a subset $A \subseteq Y$. -/
noncomputable def nuSet (A : Set Y) : ℝ :=
  ∑' x : Y, Set.indicator A K.nu x

lemma nuSet_def (A : Set Y) :
    K.nuSet A = ∑' x : Y, Set.indicator A K.nu x := by rfl

theorem summable_nu_indicator (A : Set Y) :
    Summable (Set.indicator A K.nu) :=
  K.nu_summable.indicator A

theorem nuSet_nonneg (A : Set Y) : 0 ≤ K.nuSet A := by
  refine tsum_nonneg fun x ↦ ?_
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]; exact K.nu_nonneg x
  · rw [Set.indicator_of_notMem hx]

@[simp]
theorem nuSet_empty : K.nuSet ∅ = 0 := by
  simp [nuSet]

theorem nuSet_univ : K.nuSet Set.univ = ∑' x : Y, K.nu x := by
  simp [nuSet]

theorem nuSet_mono {A B : Set Y} (hAB : A ⊆ B) : K.nuSet A ≤ K.nuSet B := by
  refine (K.summable_nu_indicator A).tsum_le_tsum (fun x ↦ ?_) (K.summable_nu_indicator B)
  by_cases hxA : x ∈ A
  · rw [Set.indicator_of_mem hxA, Set.indicator_of_mem (hAB hxA)]
  · rw [Set.indicator_of_notMem hxA]
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB]; exact K.nu_nonneg x
    · rw [Set.indicator_of_notMem hxB]

theorem nuSet_le_univ (A : Set Y) : K.nuSet A ≤ K.nuSet Set.univ :=
  K.nuSet_mono (Set.subset_univ A)

theorem nuSet_add_compl (A : Set Y) : K.nuSet A + K.nuSet Aᶜ = K.nuSet Set.univ := by
  rw [nuSet, nuSet, nuSet_univ, ← (K.summable_nu_indicator A).tsum_add (K.summable_nu_indicator Aᶜ)]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), add_zero]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hx, zero_add]

theorem nuSet_disjoint_add_le {A B : Set Y} (hAB : Disjoint A B) :
    K.nuSet A + K.nuSet B ≤ K.nuSet Set.univ := by
  have hsub : B ⊆ Aᶜ := hAB.subset_compl_left
  calc
    K.nuSet A + K.nuSet B ≤ K.nuSet A + K.nuSet Aᶜ :=
      add_le_add le_rfl (K.nuSet_mono hsub)
    _ = K.nuSet Set.univ := K.nuSet_add_compl A

theorem nuSet_finset (S : Finset Y) : K.nuSet (S : Set Y) = ∑ x ∈ S, K.nu x := by
  rw [nuSet, tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact Set.indicator_of_mem hx K.nu
  · intro x hx
    exact Set.indicator_of_notMem hx K.nu

/-- Edge boundary weight $|\partial_\Pi A|_\nu := \sum_{x \in A} \sum_{y \notin A} w(x, y)$. -/
noncomputable def edgeBoundary (A : Set Y) : ℝ :=
  ∑' x : Y, Set.indicator A (fun x ↦ ∑' y : Y, Set.indicator Aᶜ (K.edgeWeight x) y) x

lemma edgeBoundary_def (A : Set Y) :
    K.edgeBoundary A =
      ∑' x : Y, Set.indicator A (fun x ↦ ∑' y : Y, Set.indicator Aᶜ (K.edgeWeight x) y) x := by
  rfl

theorem summable_edgeBoundary_inner (A : Set Y) (x : Y) :
    Summable (Set.indicator Aᶜ (K.edgeWeight x)) :=
  (K.edgeWeight_summable x).indicator Aᶜ

theorem summable_edgeBoundary_prod (A : Set Y) :
    Summable (Set.indicator (A ×ˢ Aᶜ) (fun p : Y × Y ↦ K.edgeWeight p.1 p.2)) :=
  K.summable_edgeWeight_prod.indicator (A ×ˢ Aᶜ)

theorem edgeBoundary_eq_tsum_prod (A : Set Y) :
    K.edgeBoundary A =
      ∑' p : Y × Y, Set.indicator (A ×ˢ Aᶜ) (fun p : Y × Y ↦ K.edgeWeight p.1 p.2) p := by
  rw [edgeBoundary, (K.summable_edgeBoundary_prod A).tsum_prod]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    refine tsum_congr fun y ↦ ?_
    by_cases hy : y ∈ Aᶜ
    · rw [Set.indicator_of_mem hy,
        Set.indicator_of_mem (s := A ×ˢ Aᶜ) (Set.mk_mem_prod hx hy)]
    · rw [Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (s := A ×ˢ Aᶜ) (fun h ↦ hy h.2)]
  · rw [Set.indicator_of_notMem hx]
    symm
    exact (tsum_congr fun y ↦
      Set.indicator_of_notMem (s := A ×ˢ Aᶜ) (fun h ↦ hx h.1) _).trans tsum_zero

theorem edgeBoundary_nonneg (A : Set Y) : 0 ≤ K.edgeBoundary A := by
  refine tsum_nonneg fun x ↦ ?_
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    refine tsum_nonneg fun y ↦ ?_
    by_cases hy : y ∈ Aᶜ
    · rw [Set.indicator_of_mem hy]; exact K.edgeWeight_nonneg x y
    · rw [Set.indicator_of_notMem hy]
  · rw [Set.indicator_of_notMem hx]

theorem edgeBoundary_compl (A : Set Y) : K.edgeBoundary Aᶜ = K.edgeBoundary A := by
  rw [edgeBoundary_eq_tsum_prod, edgeBoundary_eq_tsum_prod]
  rw [← (Equiv.prodComm Y Y).tsum_eq]
  refine tsum_congr fun ⟨x, y⟩ ↦ ?_
  by_cases h : (x, y) ∈ A ×ˢ Aᶜ
  · have h' : (y, x) ∈ Aᶜ ×ˢ (Aᶜ)ᶜ := ⟨h.2, by simpa using h.1⟩
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [Set.indicator_of_mem h', Set.indicator_of_mem h, K.edgeWeight_symm y x]
  · have h' : (y, x) ∉ Aᶜ ×ˢ (Aᶜ)ᶜ := fun hm ↦ h ⟨by simpa using hm.2, hm.1⟩
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]

/-- Predicate asserting that $\kappa \ge 0$ is a lower bound on the Cheeger isoperimetric
constant of $K$: $\kappa \nu(A) \le |\partial_\Pi A|_\nu$ for all $A \subseteq Y$ with
$0 < \nu(A) \le \frac{1}{2} \nu(Y)$. -/
def HasCheegerLowerBound (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∀ A : Set Y, 0 < K.nuSet A → K.nuSet A ≤ (1 / 2) * K.nuSet Set.univ →
    κ * K.nuSet A ≤ K.edgeBoundary A

lemma hasCheegerLowerBound_def (κ : ℝ) :
    K.HasCheegerLowerBound κ =
      (0 ≤ κ ∧ ∀ A : Set Y, 0 < K.nuSet A → K.nuSet A ≤ (1 / 2) * K.nuSet Set.univ →
        κ * K.nuSet A ≤ K.edgeBoundary A) := by rfl

@[simp]
theorem hasCheegerLowerBound_iff (κ : ℝ) :
    K.HasCheegerLowerBound κ ↔
      0 ≤ κ ∧ ∀ A : Set Y, 0 < K.nuSet A → K.nuSet A ≤ (1 / 2) * K.nuSet Set.univ →
        κ * K.nuSet A ≤ K.edgeBoundary A := by rfl

theorem HasCheegerLowerBound.le_edgeBoundary {K : ReversibleMarkovKernel Y} {κ : ℝ}
    (hκ : K.HasCheegerLowerBound κ) {A : Set Y} (hA : K.nuSet A ≤ (1 / 2) * K.nuSet Set.univ) :
    κ * K.nuSet A ≤ K.edgeBoundary A := by
  rcases eq_or_lt_of_le (K.nuSet_nonneg A) with h0 | hpos
  · rw [← h0, mul_zero]
    exact K.edgeBoundary_nonneg A
  · exact hκ.2 A hpos hA

/-- The Cheeger isoperimetric constant
$\kappa(K) := \inf \{ |\partial_\Pi A|_\nu / \nu(A) : 0 < \nu(A) \le \frac{1}{2} \nu(Y) \}$. -/
noncomputable def cheegerConst : ℝ :=
  sInf {r : ℝ | ∃ A : Set Y, 0 < K.nuSet A ∧ K.nuSet A ≤ (1 / 2) * K.nuSet Set.univ ∧
    r = K.edgeBoundary A / K.nuSet A}

lemma cheegerConst_def :
    K.cheegerConst =
      sInf {r : ℝ | ∃ A : Set Y, 0 < K.nuSet A ∧ K.nuSet A ≤ (1 / 2) * K.nuSet Set.univ ∧
        r = K.edgeBoundary A / K.nuSet A} := by rfl

theorem hasCheegerLowerBound_of_le_div {κ : ℝ} (hκ0 : 0 ≤ κ)
    (h : ∀ A : Set Y, 0 < K.nuSet A → K.nuSet A ≤ (1 / 2) * K.nuSet Set.univ →
      κ ≤ K.edgeBoundary A / K.nuSet A) :
    K.HasCheegerLowerBound κ :=
  ⟨hκ0, fun A hpos hle ↦ (le_div_iff₀ hpos).mp (h A hpos hle)⟩

theorem le_cheegerConst_of_hasCheegerLowerBound {κ : ℝ} (hκ : K.HasCheegerLowerBound κ)
    (hne : {r : ℝ | ∃ A : Set Y, 0 < K.nuSet A ∧ K.nuSet A ≤ (1 / 2) * K.nuSet Set.univ ∧
      r = K.edgeBoundary A / K.nuSet A}.Nonempty) :
    κ ≤ K.cheegerConst := by
  refine le_csInf hne ?_
  rintro r ⟨A, hpos, hle, rfl⟩
  exact (le_div_iff₀ hpos).mpr (hκ.2 A hpos hle)

theorem hasCheegerLowerBound_cheegerConst :
    K.HasCheegerLowerBound K.cheegerConst := by
  refine ⟨Real.sInf_nonneg ?_, fun A hpos hle ↦ ?_⟩
  · rintro r ⟨A, hpos, -, rfl⟩
    exact div_nonneg (K.edgeBoundary_nonneg A) hpos.le
  · have hbdd : BddBelow {r : ℝ | ∃ B : Set Y, 0 < K.nuSet B ∧
        K.nuSet B ≤ (1 / 2) * K.nuSet Set.univ ∧ r = K.edgeBoundary B / K.nuSet B} := by
      refine ⟨0, ?_⟩
      rintro r ⟨B, hBpos, -, rfl⟩
      exact div_nonneg (K.edgeBoundary_nonneg B) hBpos.le
    exact (le_div_iff₀ hpos).mp (csInf_le hbdd ⟨A, hpos, hle, rfl⟩)

/-! ## Section 2: Symmetrized Markov Operator on $\ell^2(Y; \mathbb{C})$ -/

/-- The symmetrized real kernel $k(x, y) := w(x, y) / \sqrt{\nu(x)\nu(y)}$. -/
noncomputable def symKernel (x y : Y) : ℝ :=
  K.edgeWeight x y / Real.sqrt (K.nu x * K.nu y)

lemma symKernel_def (x y : Y) :
    K.symKernel x y = K.edgeWeight x y / Real.sqrt (K.nu x * K.nu y) := by rfl

theorem symKernel_nonneg (x y : Y) : 0 ≤ K.symKernel x y :=
  div_nonneg (K.edgeWeight_nonneg x y) (Real.sqrt_nonneg _)

theorem symKernel_symm (x y : Y) : K.symKernel x y = K.symKernel y x := by
  rw [symKernel, symKernel, K.edgeWeight_symm x y, mul_comm (K.nu x)]

theorem symKernel_eq_sqrt_mul_sqrt (x y : Y) :
    K.symKernel x y = Real.sqrt (K.Pi x y) * Real.sqrt (K.Pi y x) := by
  have hnu_pos : 0 < K.nu x * K.nu y := mul_pos (K.nu_pos x) (K.nu_pos y)
  have hsqrt_pos : 0 < Real.sqrt (K.nu x * K.nu y) := Real.sqrt_pos.mpr hnu_pos
  rw [symKernel, div_eq_iff hsqrt_pos.ne']
  have hsq : (K.edgeWeight x y) ^ 2 =
      (Real.sqrt (K.Pi x y) * Real.sqrt (K.Pi y x) * Real.sqrt (K.nu x * K.nu y)) ^ 2 := by
    have h1 : (K.edgeWeight x y) ^ 2 = K.edgeWeight x y * K.edgeWeight y x := by
      rw [sq, K.edgeWeight_symm x y]
    rw [h1, edgeWeight_apply, edgeWeight_apply, mul_pow, mul_pow,
      Real.sq_sqrt (K.Pi_nonneg x y), Real.sq_sqrt (K.Pi_nonneg y x),
      Real.sq_sqrt hnu_pos.le]
    ring
  have hnn1 : 0 ≤ K.edgeWeight x y := K.edgeWeight_nonneg x y
  have hnn2 : 0 ≤ Real.sqrt (K.Pi x y) * Real.sqrt (K.Pi y x) * Real.sqrt (K.nu x * K.nu y) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  nlinarith

theorem symKernel_mul_sqrt_nu (x y : Y) :
    K.symKernel x y * Real.sqrt (K.nu y) = K.Pi x y * Real.sqrt (K.nu x) := by
  rw [symKernel, edgeWeight_apply, Real.sqrt_mul (K.nu_nonneg x)]
  have hx : Real.sqrt (K.nu x) ≠ 0 := (Real.sqrt_pos.mpr (K.nu_pos x)).ne'
  have hy : Real.sqrt (K.nu y) ≠ 0 := (Real.sqrt_pos.mpr (K.nu_pos y)).ne'
  field_simp [hx, hy]
  rw [Real.sq_sqrt (K.nu_nonneg x)]

theorem symKernel_finite_support (x : Y) : (Function.support (K.symKernel x)).Finite := by
  refine (K.Pi_finite_support x).subset fun y hy ↦ ?_
  rw [Function.mem_support] at hy ⊢
  intro hPi
  apply hy
  rw [K.symKernel_eq_sqrt_mul_sqrt, hPi, Real.sqrt_zero, zero_mul]

private theorem summable_Pi_mul_norm_sq_fst (g : Ell2 Y ℂ) :
    Summable (fun p : Y × Y ↦ K.Pi p.1 p.2 * ‖g p.1‖ ^ 2) := by
  rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (K.Pi_nonneg p.1 p.2) (sq_nonneg _))]
  refine ⟨fun x ↦ ?_, ?_⟩
  · dsimp only
    exact (K.Pi_summable x).mul_right (‖g x‖ ^ 2)
  · refine (ell2_summable_norm_sq g).congr fun x ↦ ?_
    dsimp only
    rw [tsum_mul_right, K.Pi_sum_one x, one_mul]

private theorem summable_Pi_mul_norm_sq (g : Ell2 Y ℂ) :
    Summable (fun p : Y × Y ↦ K.Pi p.2 p.1 * ‖g p.2‖ ^ 2) :=
  (Equiv.prodComm Y Y).summable_iff.mpr (K.summable_Pi_mul_norm_sq_fst g)

private theorem summable_tsum_Pi_mul_norm_sq (g : Ell2 Y ℂ) :
    Summable (fun x : Y ↦ ∑' y : Y, K.Pi y x * ‖g y‖ ^ 2) := by
  have h := K.summable_Pi_mul_norm_sq g
  rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (K.Pi_nonneg p.2 p.1) (sq_nonneg _))] at h
  exact h.2

private theorem tsum_Pi_mul_norm_sq (g : Ell2 Y ℂ) :
    (∑' x : Y, ∑' y : Y, K.Pi y x * ‖g y‖ ^ 2) = ‖g‖ ^ 2 := by
  rw [← (K.summable_Pi_mul_norm_sq g).tsum_prod]
  have hcomm : (∑' p : Y × Y, K.Pi p.2 p.1 * ‖g p.2‖ ^ 2) =
      ∑' p : Y × Y, K.Pi p.1 p.2 * ‖g p.1‖ ^ 2 :=
    (Equiv.prodComm Y Y).tsum_eq (fun p : Y × Y ↦ K.Pi p.1 p.2 * ‖g p.1‖ ^ 2)
  rw [hcomm, (K.summable_Pi_mul_norm_sq_fst g).tsum_prod, ell2_norm_sq_eq_tsum]
  refine tsum_congr fun y ↦ ?_
  dsimp only
  rw [tsum_mul_right, K.Pi_sum_one y, one_mul]

private noncomputable def symMarkovOpRaw (g : Ell2 Y ℂ) (x : Y) : ℂ :=
  ∑' y : Y, (K.symKernel x y : ℂ) * g y

private theorem symMarkovOpRaw_norm_sq_le (g : Ell2 Y ℂ) (x : Y) :
    ‖K.symMarkovOpRaw g x‖ ^ 2 ≤ ∑' y : Y, K.Pi y x * ‖g y‖ ^ 2 := by
  let F : Finset Y := (K.symKernel_finite_support x).toFinset
  have hraw : K.symMarkovOpRaw g x = ∑ y ∈ F, (K.symKernel x y : ℂ) * g y := by
    rw [symMarkovOpRaw, tsum_eq_sum (s := F)]
    intro y hy
    have h0 : K.symKernel x y = 0 := by
      by_contra hne
      exact hy ((Set.Finite.mem_toFinset _).mpr hne)
    simp [h0]
  have hnorm_le : ‖K.symMarkovOpRaw g x‖ ≤
      ∑ y ∈ F, Real.sqrt (K.Pi x y) * (Real.sqrt (K.Pi y x) * ‖g y‖) := by
    rw [hraw]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (K.symKernel_nonneg x y),
      K.symKernel_eq_sqrt_mul_sqrt, mul_assoc]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
    (fun y ↦ Real.sqrt (K.Pi x y)) (fun y ↦ Real.sqrt (K.Pi y x) * ‖g y‖)
  have hsq1 : (∑ y ∈ F, Real.sqrt (K.Pi x y) ^ 2) ≤ 1 := by
    calc
      ∑ y ∈ F, Real.sqrt (K.Pi x y) ^ 2 = ∑ y ∈ F, K.Pi x y :=
        Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (K.Pi_nonneg x y)
      _ ≤ ∑' y : Y, K.Pi x y :=
        (K.Pi_summable x).sum_le_tsum F (fun y _ ↦ K.Pi_nonneg x y)
      _ = 1 := K.Pi_sum_one x
  have hsumm_x : Summable (fun y : Y ↦ K.Pi y x * ‖g y‖ ^ 2) :=
    (K.summable_Pi_mul_norm_sq g).prod_factor x
  have hsq2 : (∑ y ∈ F, (Real.sqrt (K.Pi y x) * ‖g y‖) ^ 2) ≤ ∑' y : Y, K.Pi y x * ‖g y‖ ^ 2 := by
    calc
      ∑ y ∈ F, (Real.sqrt (K.Pi y x) * ‖g y‖) ^ 2 = ∑ y ∈ F, K.Pi y x * ‖g y‖ ^ 2 := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (K.Pi_nonneg y x)]
      _ ≤ ∑' y : Y, K.Pi y x * ‖g y‖ ^ 2 :=
        hsumm_x.sum_le_tsum F (fun y _ ↦ mul_nonneg (K.Pi_nonneg y x) (sq_nonneg _))
  have hsq2_nn : 0 ≤ ∑ y ∈ F, (Real.sqrt (K.Pi y x) * ‖g y‖) ^ 2 :=
    Finset.sum_nonneg fun y _ ↦ sq_nonneg _
  calc
    ‖K.symMarkovOpRaw g x‖ ^ 2
        ≤ (∑ y ∈ F, Real.sqrt (K.Pi x y) * (Real.sqrt (K.Pi y x) * ‖g y‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ ≤ (∑ y ∈ F, Real.sqrt (K.Pi x y) ^ 2) *
          (∑ y ∈ F, (Real.sqrt (K.Pi y x) * ‖g y‖) ^ 2) := hcs
    _ ≤ 1 * (∑' y : Y, K.Pi y x * ‖g y‖ ^ 2) :=
      mul_le_mul hsq1 hsq2 hsq2_nn zero_le_one
    _ = ∑' y : Y, K.Pi y x * ‖g y‖ ^ 2 := one_mul _

private theorem symMarkovOpRaw_memℓp (g : Ell2 Y ℂ) : Memℓp (K.symMarkovOpRaw g) 2 := by
  have hdom : Summable (fun x : Y ↦ ∑' y : Y, K.Pi y x * ‖g y‖ ^ 2) :=
    K.summable_tsum_Pi_mul_norm_sq g
  have hsumm : Summable (fun x : Y ↦ ‖K.symMarkovOpRaw g x‖ ^ (2 : ℝ)) := by
    refine hdom.of_nonneg_of_le (fun x ↦ Real.rpow_nonneg (norm_nonneg _) _) fun x ↦ ?_
    simpa only [Real.rpow_two] using K.symMarkovOpRaw_norm_sq_le g x
  exact (memℓp_gen_iff (p := 2) (by norm_num)).mpr (by simpa using hsumm)

private theorem symMarkovOpRaw_norm_le (g : Ell2 Y ℂ) :
    ‖(⟨K.symMarkovOpRaw g, K.symMarkovOpRaw_memℓp g⟩ : Ell2 Y ℂ)‖ ≤ ‖g‖ := by
  have hdom : Summable (fun x : Y ↦ ∑' y : Y, K.Pi y x * ‖g y‖ ^ 2) :=
    K.summable_tsum_Pi_mul_norm_sq g
  have hsumm : Summable (fun x : Y ↦ ‖K.symMarkovOpRaw g x‖ ^ 2) :=
    ell2_summable_norm_sq ⟨K.symMarkovOpRaw g, K.symMarkovOpRaw_memℓp g⟩
  have hsq : ‖(⟨K.symMarkovOpRaw g, K.symMarkovOpRaw_memℓp g⟩ : Ell2 Y ℂ)‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [ell2_norm_sq_eq_tsum, ← K.tsum_Pi_mul_norm_sq g]
    exact hsumm.tsum_le_tsum (fun x ↦ K.symMarkovOpRaw_norm_sq_le g x) hdom
  nlinarith [norm_nonneg (⟨K.symMarkovOpRaw g, K.symMarkovOpRaw_memℓp g⟩ : Ell2 Y ℂ), norm_nonneg g]

/-- The symmetrized Markov operator $P \in \mathfrak{B}(\ell^2(Y; \mathbb{C}))$ given by
$(P g)(x) = \sum_y (w(x, y) / \sqrt{\nu(x)\nu(y)}) g(y)$. -/
noncomputable def symMarkovOp : Ell2 Y ℂ →L[ℂ] Ell2 Y ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨K.symMarkovOpRaw g, K.symMarkovOpRaw_memℓp g⟩
      map_add' := fun f g ↦ by
        ext x
        change ∑' y : Y, (K.symKernel x y : ℂ) * (f y + g y) =
          (∑' y : Y, (K.symKernel x y : ℂ) * f y) + (∑' y : Y, (K.symKernel x y : ℂ) * g y)
        have hf : Summable (fun y : Y ↦ (K.symKernel x y : ℂ) * f y) :=
          summable_of_finite_support ((K.symKernel_finite_support x).subset fun y hy ↦ by
            intro h0; exact hy (by simp [h0]))
        have hg : Summable (fun y : Y ↦ (K.symKernel x y : ℂ) * g y) :=
          summable_of_finite_support ((K.symKernel_finite_support x).subset fun y hy ↦ by
            intro h0; exact hy (by simp [h0]))
        simp_rw [mul_add]
        exact hf.tsum_add hg
      map_smul' := fun c f ↦ by
        ext x
        change ∑' y : Y, (K.symKernel x y : ℂ) * (c * f y) =
          c * ∑' y : Y, (K.symKernel x y : ℂ) * f y
        simp_rw [mul_left_comm (K.symKernel x _ : ℂ) c]
        exact tsum_mul_left }
    1
    (fun g ↦ by rw [one_mul]; exact K.symMarkovOpRaw_norm_le g)

@[simp]
theorem symMarkovOp_apply (g : Ell2 Y ℂ) (x : Y) :
    (K.symMarkovOp g) x =
      ∑' y : Y, (((K.edgeWeight x y / Real.sqrt (K.nu x * K.nu y) : ℝ) : ℂ) * g y) := by
  rfl

theorem symMarkovOp_apply_symKernel (g : Ell2 Y ℂ) (x : Y) :
    (K.symMarkovOp g) x = ∑' y : Y, (K.symKernel x y : ℂ) * g y := by
  rfl

theorem norm_symMarkovOp_le_one : ‖K.symMarkovOp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem inner_symMarkovOp_left (f g : Ell2 Y ℂ) :
    ⟪K.symMarkovOp f, g⟫_ℂ = ⟪f, K.symMarkovOp g⟫_ℂ := by
  have hprod_summ : Summable (fun p : Y × Y ↦ (K.symKernel p.1 p.2 : ℂ) * ⟪f p.2, g p.1⟫_ℂ) := by
    have h1 : Summable (fun p : Y × Y ↦ K.Pi p.1 p.2 * ‖g p.1‖ ^ 2) :=
      K.summable_Pi_mul_norm_sq_fst g
    have h2 : Summable (fun p : Y × Y ↦ K.Pi p.2 p.1 * ‖f p.2‖ ^ 2) :=
      K.summable_Pi_mul_norm_sq f
    refine ((h1.add h2).mul_left (1 / 2)).of_norm_bounded fun ⟨x, y⟩ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (K.symKernel_nonneg x y),
      K.symKernel_eq_sqrt_mul_sqrt]
    have hinner : ‖⟪f y, g x⟫_ℂ‖ ≤ ‖f y‖ * ‖g x‖ := norm_inner_le_norm (f y) (g x)
    have h0 : 0 ≤ (Real.sqrt (K.Pi x y) * ‖g x‖ - Real.sqrt (K.Pi y x) * ‖f y‖) ^ 2 := sq_nonneg _
    have hsq1 : (Real.sqrt (K.Pi x y) * ‖g x‖) ^ 2 = K.Pi x y * ‖g x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (K.Pi_nonneg x y)]
    have hsq2 : (Real.sqrt (K.Pi y x) * ‖f y‖) ^ 2 = K.Pi y x * ‖f y‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (K.Pi_nonneg y x)]
    have hmul_le : Real.sqrt (K.Pi x y) * Real.sqrt (K.Pi y x) * ‖⟪f y, g x⟫_ℂ‖ ≤
        Real.sqrt (K.Pi x y) * Real.sqrt (K.Pi y x) * (‖f y‖ * ‖g x‖) :=
      mul_le_mul_of_nonneg_left hinner (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    nlinarith
  have hlhs : ⟪K.symMarkovOp f, g⟫_ℂ =
      ∑' x : Y, ∑' y : Y, (K.symKernel x y : ℂ) * ⟪f y, g x⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun x ↦ ?_
    rw [K.symMarkovOp_apply_symKernel]
    have hfin : (Function.support (fun y : Y ↦ (K.symKernel x y : ℂ) * f y)).Finite :=
      (K.symKernel_finite_support x).subset fun y hy h0 ↦ hy (by simp [h0])
    let F := hfin.toFinset
    rw [tsum_eq_sum (s := F) (fun y hy ↦ by
      by_contra hne; exact hy ((Set.Finite.mem_toFinset _).mpr hne))]
    rw [tsum_eq_sum (s := F) (fun y hy ↦ by
      have h0 : (K.symKernel x y : ℂ) * f y = 0 := by
        by_contra hne; exact hy ((Set.Finite.mem_toFinset _).mpr hne)
      rcases mul_eq_zero.mp h0 with hk | hf
      · simp [hk]
      · simp [hf])]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have hrhs : ⟪f, K.symMarkovOp g⟫_ℂ =
      ∑' y : Y, ∑' x : Y, (K.symKernel x y : ℂ) * ⟪f y, g x⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun y ↦ ?_
    rw [K.symMarkovOp_apply_symKernel]
    have hfin : (Function.support (fun x : Y ↦ (K.symKernel y x : ℂ) * g x)).Finite :=
      (K.symKernel_finite_support y).subset fun x hx h0 ↦ hx (by simp [h0])
    let F := hfin.toFinset
    rw [tsum_eq_sum (s := F) (fun x hx ↦ by
      by_contra hne; exact hx ((Set.Finite.mem_toFinset _).mpr hne))]
    rw [tsum_eq_sum (s := F) (fun x hx ↦ by
      have h0 : (K.symKernel y x : ℂ) * g x = 0 := by
        by_contra hne; exact hx ((Set.Finite.mem_toFinset _).mpr hne)
      rw [K.symKernel_symm x y]
      rcases mul_eq_zero.mp h0 with hk | hg
      · simp [hk]
      · simp [hg])]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [K.symKernel_symm x y, RCLike.inner_apply, RCLike.inner_apply]
    ring
  rw [hlhs, hrhs, ← hprod_summ.tsum_prod]
  have hprod_swap : Summable (fun p : Y × Y ↦ (K.symKernel p.2 p.1 : ℂ) * ⟪f p.1, g p.2⟫_ℂ) :=
    (Equiv.prodComm Y Y).summable_iff.mpr hprod_summ
  rw [← hprod_swap.tsum_prod]
  exact ((Equiv.prodComm Y Y).tsum_eq
    (fun p : Y × Y ↦ (K.symKernel p.1 p.2 : ℂ) * ⟪f p.2, g p.1⟫_ℂ)).symm

@[simp]
theorem adjoint_symMarkovOp : K.symMarkovOp.adjoint = K.symMarkovOp :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun f g ↦ K.inner_symMarkovOp_left f g).symm

/-- The stationary vector $v_\nu \in \ell^2(Y; \mathbb{C})$ with $v_\nu(x) = \sqrt{\nu(x)}$. -/
noncomputable def stationaryVec : Ell2 Y ℂ :=
  ⟨fun x : Y ↦ (Real.sqrt (K.nu x) : ℂ), by
    refine (memℓp_gen_iff (p := 2) (by norm_num)).mpr ?_
    refine K.nu_summable.congr fun x ↦ ?_
    simp [Real.sq_sqrt (K.nu_nonneg x)]⟩

@[simp]
theorem stationaryVec_apply (x : Y) :
    K.stationaryVec x = (Real.sqrt (K.nu x) : ℂ) := by rfl

theorem norm_stationaryVec_sq : ‖K.stationaryVec‖ ^ 2 = K.nuSet Set.univ := by
  rw [ell2_norm_sq_eq_tsum, K.nuSet_univ]
  refine tsum_congr fun x ↦ ?_
  rw [stationaryVec_apply, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (K.nu_nonneg x)]

@[simp]
theorem symMarkovOp_stationaryVec : K.symMarkovOp K.stationaryVec = K.stationaryVec := by
  ext x
  rw [K.symMarkovOp_apply_symKernel, stationaryVec_apply]
  have hterm : ∀ y : Y, (K.symKernel x y : ℂ) * (Real.sqrt (K.nu y) : ℂ) =
      ((K.Pi x y : ℂ) * (Real.sqrt (K.nu x) : ℂ)) := fun y ↦ by
    norm_cast
    exact K.symKernel_mul_sqrt_nu x y
  simp_rw [stationaryVec_apply, hterm, tsum_mul_right]
  have hsum : (∑' y : Y, (K.Pi x y : ℂ)) = 1 := by
    rw [← Complex.ofReal_tsum, K.Pi_sum_one x, Complex.ofReal_one]
  rw [hsum, one_mul]

/-- The orthogonal projection $P_\nu$ onto $\mathbb{C} v_\nu$ in $\ell^2(Y; \mathbb{C})$. -/
noncomputable def stationaryProj : Ell2 Y ℂ →L[ℂ] Ell2 Y ℂ :=
  rankOneProj K.stationaryVec

lemma stationaryProj_def : K.stationaryProj = rankOneProj K.stationaryVec := by rfl

@[simp]
theorem symMarkovOp_comp_stationaryProj :
    K.symMarkovOp.comp K.stationaryProj = K.stationaryProj := by
  ext v x
  simp only [ContinuousLinearMap.comp_apply, stationaryProj, rankOneProj_apply, map_smul,
    K.symMarkovOp_stationaryVec]

@[simp]
theorem stationaryProj_comp_symMarkovOp :
    K.stationaryProj.comp K.symMarkovOp = K.stationaryProj := by
  ext v x
  simp only [ContinuousLinearMap.comp_apply, stationaryProj, rankOneProj_apply]
  rw [← K.inner_symMarkovOp_left, K.symMarkovOp_stationaryVec]

theorem matrixEntry_symMarkovOp (x y : Y) :
    matrixEntry K.symMarkovOp x y =
      (((K.edgeWeight x y / Real.sqrt (K.nu x * K.nu y) : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ ℂ) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  rw [matrixEntry_apply, K.symMarkovOp_apply, tsum_eq_single y]
  · simp
  · intro z hz
    simp [deltaTensor_apply_ne hz]

theorem matrixEntry_symMarkovOp_eq_zero {x y : Y} (hPi : K.Pi x y = 0) :
    matrixEntry K.symMarkovOp x y = 0 := by
  rw [K.matrixEntry_symMarkovOp]
  have h0 : K.edgeWeight x y = 0 := (K.edgeWeight_eq_zero_iff x y).mpr hPi
  rw [h0]
  simp

end ReversibleMarkovKernel

end Papers.arxiv_2609_23004
