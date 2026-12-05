module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00714.MultidimBoxKernel
public import Papers.arxiv_2604_00714.MultidimRLCont
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Transmutation Foundations, Pullback Measures, and Change of Variables (Section 7)

This module formalizes the foundational measure-theoretic definitions, change-of-variable formulas,
and sharpness/necessity counterexamples in Section 7 of Daniel Cao Labora and Marc Jornet,
*"Characterizations of fractional operators via integral transforms"*
(`arXiv:2604.00714v2`, `formato_plano_sin_color.tex`, Section 7, lines 558–720), using only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In `arXiv:2604.00714v2`, Section 7 is numbered as: Definition 7.1,
Definition 7.2, Lemma 7.3, Remark 7.4, Lemma 7.5, Theorem 7.6, Definition 7.7, Corollary 7.8,
Example 7.9, Theorem 7.10, and Remark 7.11.

## Main contents

1. **Class $\Xi$ and pullback measures**: Coordinate-wise strictly increasing maps
   (`IsBoxStrictlyIncreasing`), continuous coordinate-wise strictly increasing maps
   (`IsContinuousBoxStrictlyIncreasing`, matching the class $\Xi$ of `v2`), canonical monotone
   inverses (`boxInv`), clamped maps (`clampMap`), and the pullback box measures
   `pullbackBoxMeasure` and `pullbackOpenBoxMeasure` satisfying $(\mu \circ \phi)(E) = \mu(\phi(E))$
   for measurable $E \subseteq [a, T]$.
2. **Definitions 7.1, 7.2, and Lemma 7.3**: General kernel integrals
   (`transmutedKernelIntegral`, `kernelIntegral`), composition operator (`compOp`), and
   the three change-of-variable formulas (`lemma_7_3_pushforward_integral`,
   `lemma_7_3_injective_change_of_var`, `lemma_7_3_stieltjes_c1`).
3. **Sharpness and necessity counterexamples**:
   - `counterexample_discontinuous_phi_compOp_not_injective`: shows that the continuity assumption
     on $\phi \in \Xi$ is necessary for Lemma 7.5 by exhibiting a discontinuous
     strictly increasing map for which $Q_\phi$ vanishes on a unit-norm element of
     $\mathrm{L}^1([\phi(a), \phi(T)], \mathrm{d}x)$.
   - `counterexample_non_translation_invariant_measure_bound`: shows that translation invariance of
     $\mu$ (supplied by Lebesgue measure in Theorem 7.6) is necessary for the
     convolution norm bound `\label{moci}` by exhibiting a finite (hence $\sigma$-finite) Dirac
     measure violating it.

The $\mathrm{L}^p$ composition isometry equivalence (Lemma 7.5), boundedness and transmutation of
general kernel integral operators (Theorem 7.6), and the transmuted Riemann–Liouville operators
(Definition 7.7 and Corollary 7.8) are formalized in
`Papers.arxiv_2604_00714.TransmutationOperators`, and Example 7.9 is formalized in
`Papers.arxiv_2604_00714.TransmutationVolterraExample`.
-/

public section

namespace Papers.arxiv_2604_00714

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Coordinate-wise Strictly Increasing Maps $\Xi$ and Pullback Measures -/

/-- The class $\Xi$ of coordinate-wise strictly increasing maps on the closed box $[a, T]$:
$\phi(t) = (\phi_1(t_1), \dots, \phi_n(t_n))$ with each $\phi_i$ strictly increasing on
$[a_i, T_i]$. -/
def IsBoxStrictlyIncreasing {n : ℕ} (a T : Fin n → ℝ)
    (φ : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃ φc : Fin n → ℝ → ℝ,
    (∀ t i, φ t i = φc i (t i)) ∧
    (∀ i, StrictMonoOn (φc i) (Icc (a i) (T i)))

/-- Unfolding characterization of `IsBoxStrictlyIncreasing`. -/
lemma isBoxStrictlyIncreasing_iff {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} :
    IsBoxStrictlyIncreasing a T φ ↔
      ∃ φc : Fin n → ℝ → ℝ,
        (∀ t i, φ t i = φc i (t i)) ∧
        (∀ i, StrictMonoOn (φc i) (Icc (a i) (T i))) := by rfl

/-- Continuous coordinate-wise strictly increasing maps on $[a, T]$: each component $\phi_i$ is
both strictly increasing and continuous on $[a_i, T_i]$. -/
def IsContinuousBoxStrictlyIncreasing {n : ℕ} (a T : Fin n → ℝ)
    (φ : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃ φc : Fin n → ℝ → ℝ,
    (∀ t i, φ t i = φc i (t i)) ∧
    (∀ i, StrictMonoOn (φc i) (Icc (a i) (T i))) ∧
    (∀ i, ContinuousOn (φc i) (Icc (a i) (T i)))

/-- Unfolding characterization of `IsContinuousBoxStrictlyIncreasing`. -/
lemma isContinuousBoxStrictlyIncreasing_iff {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} :
    IsContinuousBoxStrictlyIncreasing a T φ ↔
      ∃ φc : Fin n → ℝ → ℝ,
        (∀ t i, φ t i = φc i (t i)) ∧
        (∀ i, StrictMonoOn (φc i) (Icc (a i) (T i))) ∧
        (∀ i, ContinuousOn (φc i) (Icc (a i) (T i))) := by rfl

/-- Every continuous coordinate-wise strictly increasing map belongs to $\Xi$. -/
lemma IsContinuousBoxStrictlyIncreasing.isBoxStrictlyIncreasing {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ) :
    IsBoxStrictlyIncreasing a T φ := by
  rcases hφ with ⟨φc, hcoord, hmono, _⟩
  exact ⟨φc, hcoord, hmono⟩

/-- Canonical extraction of the $i$-th scalar component of a coordinate-wise map $\phi$. -/
def boxCoord {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ)) (a : Fin n → ℝ) (i : Fin n) (u : ℝ) : ℝ :=
  φ (Function.update a i u) i

/-- Pointwise evaluation of `boxCoord`. -/
@[simp, grind =]
lemma boxCoord_apply {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ)) (a : Fin n → ℝ) (i : Fin n) (u : ℝ) :
    boxCoord φ a i u = φ (Function.update a i u) i := by rfl

lemma IsBoxStrictlyIncreasing.coord_eq {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ) (t : Fin n → ℝ)
    (i : Fin n) : φ t i = boxCoord φ a i (t i) := by
  rcases hφ with ⟨φc, hcoord, _⟩
  rw [hcoord t i, boxCoord_apply, hcoord, Function.update_self]

lemma IsBoxStrictlyIncreasing.strictMonoOn_boxCoord {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ) (i : Fin n) :
    StrictMonoOn (boxCoord φ a i) (Icc (a i) (T i)) := by
  rcases hφ with ⟨φc, hcoord, hmono⟩
  have heq : boxCoord φ a i = φc i := by
    ext u; rw [boxCoord_apply, hcoord, Function.update_self]
  rw [heq]; exact hmono i

lemma IsContinuousBoxStrictlyIncreasing.continuousOn_boxCoord {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ) (i : Fin n) :
    ContinuousOn (boxCoord φ a i) (Icc (a i) (T i)) := by
  rcases hφ with ⟨φc, hcoord, _, hcont⟩
  have heq : boxCoord φ a i = φc i := by
    ext u; rw [boxCoord_apply, hcoord, Function.update_self]
  rw [heq]; exact hcont i

/-- A coordinate-wise strictly increasing map preserves strict componentwise ordering on
$[a, T]$. -/
lemma IsBoxStrictlyIncreasing.lt_of_lt {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ)
    (haT : ∀ i, a i < T i) : ∀ i, φ a i < φ T i := fun i ↦ by
  rw [hφ.coord_eq a i, hφ.coord_eq T i]
  exact hφ.strictMonoOn_boxCoord i ⟨le_rfl, (haT i).le⟩ ⟨(haT i).le, le_rfl⟩ (haT i)

/-- A coordinate-wise strictly increasing map preserves weak componentwise ordering on $[a, T]$. -/
lemma IsBoxStrictlyIncreasing.le_of_le {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ)
    (haT : ∀ i, a i ≤ T i) : ∀ i, φ a i ≤ φ T i := fun i ↦ by
  rw [hφ.coord_eq a i, hφ.coord_eq T i]
  exact (hφ.strictMonoOn_boxCoord i).monotoneOn ⟨le_rfl, haT i⟩ ⟨haT i, le_rfl⟩ (haT i)

lemma IsContinuousBoxStrictlyIncreasing.lt_of_lt {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (haT : ∀ i, a i < T i) : ∀ i, φ a i < φ T i :=
  hφ.isBoxStrictlyIncreasing.lt_of_lt haT

lemma IsContinuousBoxStrictlyIncreasing.le_of_le {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (haT : ∀ i, a i ≤ T i) : ∀ i, φ a i ≤ φ T i :=
  hφ.isBoxStrictlyIncreasing.le_of_le haT

/-- Every $\phi \in \Xi$ is injective on the closed box $[a, T]$. -/
theorem IsBoxStrictlyIncreasing.injOn_closedBox {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ) :
    InjOn φ (closedBox a T) := by
  intro x hx y hy hxy
  ext i
  have hEq : boxCoord φ a i (x i) = boxCoord φ a i (y i) := by
    rw [← hφ.coord_eq x i, ← hφ.coord_eq y i, hxy]
  exact (hφ.strictMonoOn_boxCoord i).injOn (mem_closedBox_iff.mp hx i)
    (mem_closedBox_iff.mp hy i) hEq

/-- The image of $[a, T]$ under any $\phi \in \Xi$ lies inside $[\phi(a), \phi(T)]$. -/
lemma IsBoxStrictlyIncreasing.image_closedBox_subset {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ) :
    φ '' closedBox a T ⊆ closedBox (φ a) (φ T) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBox_iff]
  intro i
  have hxi := mem_closedBox_iff.mp hx i
  have haT : a i ≤ T i := hxi.1.trans hxi.2
  rw [hφ.coord_eq a i, hφ.coord_eq x i, hφ.coord_eq T i]
  exact ⟨(hφ.strictMonoOn_boxCoord i).monotoneOn ⟨le_rfl, haT⟩ hxi hxi.1,
    (hφ.strictMonoOn_boxCoord i).monotoneOn hxi ⟨haT, le_rfl⟩ hxi.2⟩

/-- For continuous $\phi \in \Xi$ and $t \in [a, T]$, $\phi([a, t]) = [\phi(a), \phi(t)]$. -/
theorem IsContinuousBoxStrictlyIncreasing.image_closedBox_sub {n : ℕ} {a T t : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (ht : t ∈ closedBox a T) :
    φ '' closedBox a t = closedBox (φ a) (φ t) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBox_iff]
    intro i
    have hxi := mem_closedBox_iff.mp hx i
    have hti := mem_closedBox_iff.mp ht i
    have hxa : x i ∈ Icc (a i) (T i) := ⟨hxi.1, hxi.2.trans hti.2⟩
    have haM : a i ∈ Icc (a i) (T i) := ⟨le_rfl, hti.1.trans hti.2⟩
    rw [hφ.isBoxStrictlyIncreasing.coord_eq a i, hφ.isBoxStrictlyIncreasing.coord_eq x i,
      hφ.isBoxStrictlyIncreasing.coord_eq t i]
    exact ⟨(hφ.isBoxStrictlyIncreasing.strictMonoOn_boxCoord i).monotoneOn haM hxa hxi.1,
      (hφ.isBoxStrictlyIncreasing.strictMonoOn_boxCoord i).monotoneOn hxa hti hxi.2⟩
  · intro y hy
    have hcoord_ex : ∀ i, ∃ u ∈ Icc (a i) (t i), boxCoord φ a i u = y i := by
      intro i
      have hti := mem_closedBox_iff.mp ht i
      have hsub : Icc (a i) (t i) ⊆ Icc (a i) (T i) := Icc_subset_Icc_right hti.2
      have hcont_i : ContinuousOn (boxCoord φ a i) (Icc (a i) (t i)) :=
        (hφ.continuousOn_boxCoord i).mono hsub
      have hyi := mem_closedBox_iff.mp hy i
      rw [hφ.isBoxStrictlyIncreasing.coord_eq a i,
        hφ.isBoxStrictlyIncreasing.coord_eq t i] at hyi
      exact intermediate_value_Icc hti.1 hcont_i hyi
    choose x hx_mem hx_eq using hcoord_ex
    refine ⟨x, mem_closedBox_iff.mpr hx_mem, ?_⟩
    ext i
    rw [hφ.isBoxStrictlyIncreasing.coord_eq x i, hx_eq i]

/-- For continuous $\phi \in \Xi$ with $a_i \le T_i$, $\phi([a, T]) = [\phi(a), \phi(T)]$. -/
theorem IsContinuousBoxStrictlyIncreasing.image_closedBox {n : ℕ} {a T : Fin n → ℝ}
    (haT : ∀ i, a i ≤ T i) {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : IsContinuousBoxStrictlyIncreasing a T φ) :
    φ '' closedBox a T = closedBox (φ a) (φ T) :=
  hφ.image_closedBox_sub (mem_closedBox_iff.mpr fun i ↦ ⟨haT i, le_rfl⟩)

/-- For continuous $\phi \in \Xi$ and $t \in [a, T]$, $\phi((a, t)) = (\phi(a), \phi(t))$. -/
theorem IsContinuousBoxStrictlyIncreasing.image_openBox_sub {n : ℕ} {a T t : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (ht : t ∈ closedBox a T) :
    φ '' openBox a t = openBox (φ a) (φ t) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_openBox_iff]
    intro i
    have hxi := mem_openBox_iff.mp hx i
    have hti := mem_closedBox_iff.mp ht i
    have hxa : x i ∈ Icc (a i) (T i) := ⟨hxi.1.le, hxi.2.le.trans hti.2⟩
    have haM : a i ∈ Icc (a i) (T i) := ⟨le_rfl, hti.1.trans hti.2⟩
    rw [hφ.isBoxStrictlyIncreasing.coord_eq a i, hφ.isBoxStrictlyIncreasing.coord_eq x i,
      hφ.isBoxStrictlyIncreasing.coord_eq t i]
    exact ⟨hφ.isBoxStrictlyIncreasing.strictMonoOn_boxCoord i haM hxa hxi.1,
      hφ.isBoxStrictlyIncreasing.strictMonoOn_boxCoord i hxa hti hxi.2⟩
  · intro y hy
    have hy_cl : y ∈ closedBox (φ a) (φ t) := openBox_subset_closedBox (φ a) (φ t) hy
    rw [← hφ.image_closedBox_sub ht] at hy_cl
    rcases hy_cl with ⟨x, hx, rfl⟩
    refine ⟨x, mem_openBox_iff.mpr fun i ↦ ?_, rfl⟩
    have hxi := mem_closedBox_iff.mp hx i
    have hyi := mem_openBox_iff.mp hy i
    rw [hφ.isBoxStrictlyIncreasing.coord_eq a i, hφ.isBoxStrictlyIncreasing.coord_eq x i,
      hφ.isBoxStrictlyIncreasing.coord_eq t i] at hyi
    refine ⟨lt_of_le_of_ne hxi.1 ?_, lt_of_le_of_ne hxi.2 ?_⟩
    · intro hEq; rw [hEq] at hyi; exact lt_irrefl _ hyi.1
    · intro hEq; rw [hEq] at hyi; exact lt_irrefl _ hyi.2

/-- For continuous $\phi \in \Xi$ with $a_i \le T_i$, $\phi((a, T)) = (\phi(a), \phi(T))$. -/
theorem IsContinuousBoxStrictlyIncreasing.image_openBox {n : ℕ} {a T : Fin n → ℝ}
    (haT : ∀ i, a i ≤ T i) {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : IsContinuousBoxStrictlyIncreasing a T φ) :
    φ '' openBox a T = openBox (φ a) (φ T) :=
  hφ.image_openBox_sub (mem_closedBox_iff.mpr fun i ↦ ⟨haT i, le_rfl⟩)

/-- Monotone left-inverse of a scalar function $g$ on $[a, b]$:
$g^{-1}(y) = \sup \{x \in [a, b] \mid g(x) \le y\}$ for $y \ge g(a)$ and $a$ for $y < g(a)$. -/
noncomputable def monoInvOnIcc (a b : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y < g a then a else sSup {x ∈ Icc a b | g x ≤ y}

/-- Pointwise evaluation of `monoInvOnIcc`. -/
lemma monoInvOnIcc_apply (a b : ℝ) (g : ℝ → ℝ) (y : ℝ) :
    monoInvOnIcc a b g y = if y < g a then a else sSup {x ∈ Icc a b | g x ≤ y} := by rfl

private lemma monoInvOnIcc_leftInv {a b : ℝ} {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    monoInvOnIcc a b g (g x) = x := by
  have hga : g a ≤ g x := hg.monotoneOn ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
  rw [monoInvOnIcc_apply, ite_eq_right (not_lt.mpr hga)]
  have hset : {u ∈ Icc a b | g u ≤ g x} = Icc a x := by
    ext u
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨hau, hub⟩, hgu⟩
      refine ⟨hau, le_of_not_gt fun hxu ↦ ?_⟩
      exact (not_le_of_gt (hg hx ⟨hau, hub⟩ hxu)) hgu
    · rintro ⟨hau, hux⟩
      exact ⟨⟨hau, hux.trans hx.2⟩, hg.monotoneOn ⟨hau, hux.trans hx.2⟩ hx hux⟩
  rw [hset]
  exact csSup_Icc hx.1

private lemma monoInvOnIcc_monotone {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    Monotone (monoInvOnIcc a b g) := by
  intro y₁ y₂ hy
  rw [monoInvOnIcc_apply, monoInvOnIcc_apply]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · have hmem : a ∈ {x ∈ Icc a b | g x ≤ y₂} := ⟨⟨le_rfl, hab⟩, le_of_not_gt h2⟩
    have hbdd : BddAbove {x ∈ Icc a b | g x ≤ y₂} := ⟨b, fun x hx ↦ hx.1.2⟩
    exact le_csSup hbdd hmem
  · exact absurd (lt_of_le_of_lt hy h2) h1
  · have hne : {x ∈ Icc a b | g x ≤ y₁}.Nonempty := ⟨a, ⟨le_rfl, hab⟩, le_of_not_gt h1⟩
    have hbdd : BddAbove {x ∈ Icc a b | g x ≤ y₂} := ⟨b, fun x hx ↦ hx.1.2⟩
    exact csSup_le_csSup hbdd hne fun x hx ↦ ⟨hx.1, hx.2.trans hy⟩

private lemma monotone_comp_clampCoord {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Icc a b)) :
    Monotone (fun u ↦ g (clampCoord (a := a) (b := b) u)) := by
  intro u v huv
  have hcl : clampCoord (a := a) (b := b) u ≤ clampCoord (a := a) (b := b) v :=
    show max a (min b u) ≤ max a (min b v) from max_le_max_left a (min_le_min_left b huv)
  exact hg.monotoneOn (clampCoord_mem_Icc hab u) (clampCoord_mem_Icc hab v) hcl

private lemma measurableSet_image_Icc_strictMonoOn {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Icc a b)) :
    MeasurableSet (g '' Icc a b) := by
  let gInv := monoInvOnIcc a b g
  let gClamp : ℝ → ℝ := fun u ↦ g (clampCoord (a := a) (b := b) u)
  have hEq : g '' Icc a b =
      (gInv ⁻¹' Icc a b) ∩ {y : ℝ | gClamp (gInv y) = y} := by
    ext y
    simp only [mem_image, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hinv : gInv (g x) = x := monoInvOnIcc_leftInv hg hx
      refine ⟨by rwa [hinv], ?_⟩
      change g (clampCoord (a := a) (b := b) (gInv (g x))) = g x
      rw [hinv, clampCoord_eq_self hx]
    · rintro ⟨hmem, hfix⟩
      refine ⟨gInv y, hmem, ?_⟩
      change g (clampCoord (a := a) (b := b) (gInv y)) = y at hfix
      rwa [clampCoord_eq_self hmem] at hfix
  rw [hEq]
  have hmInv : Measurable gInv := (monoInvOnIcc_monotone hab g).measurable
  have hmClamp : Measurable gClamp := (monotone_comp_clampCoord hab hg).measurable
  exact (measurableSet_Icc.preimage hmInv).inter (measurableSet_eq_fun (hmClamp.comp hmInv)
    measurable_id)

/-- Coordinate-wise monotone inverse map $\phi^{-1} : \mathbb{R}^n \to \mathbb{R}^n$ associated
to $\phi$ on $[a, T]$. -/
noncomputable def boxInv {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ)) (a T : Fin n → ℝ)
    (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ monoInvOnIcc (a i) (T i) (boxCoord φ a i) (y i)

/-- Unfolding equality for `boxInv`. -/
lemma boxInv_def {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ)) (a T : Fin n → ℝ) :
    boxInv φ a T = fun y i ↦ monoInvOnIcc (a i) (T i) (boxCoord φ a i) (y i) := by rfl

/-- Left-inverse property: `boxInv φ a T (φ x) = x` for every $x \in [a, T]$. -/
lemma boxInv_leftInv {n : ℕ} {a T : Fin n → ℝ} {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : IsBoxStrictlyIncreasing a T φ) {x : Fin n → ℝ} (hx : x ∈ closedBox a T) :
    boxInv φ a T (φ x) = x := by
  ext i
  rw [boxInv_def]
  dsimp only
  rw [hφ.coord_eq x i]
  exact monoInvOnIcc_leftInv (hφ.strictMonoOn_boxCoord i) (mem_closedBox_iff.mp hx i)

/-- Right-inverse property on the image: $\phi(\phi^{-1}(y)) = y$ for every
$y \in \phi([a, T])$. -/
lemma boxInv_rightInv_on_image {n : ℕ} {a T : Fin n → ℝ} {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : IsBoxStrictlyIncreasing a T φ) {y : Fin n → ℝ} (hy : y ∈ φ '' closedBox a T) :
    φ (boxInv φ a T y) = y := by
  rcases hy with ⟨x, hx, rfl⟩
  rw [boxInv_leftInv hφ hx]

/-- Right-inverse property for continuous $\phi \in \Xi$: $\phi(\phi^{-1}(y)) = y$ for every
$y \in [\phi(a), \phi(T)]$. -/
lemma boxInv_rightInv {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i ≤ T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    {y : Fin n → ℝ} (hy : y ∈ closedBox (φ a) (φ T)) :
    φ (boxInv φ a T y) = y := by
  rw [← hφ.image_closedBox haT] at hy
  exact boxInv_rightInv_on_image hφ.isBoxStrictlyIncreasing hy

/-- The coordinate-wise monotone inverse `boxInv φ a T` is globally Borel measurable. -/
theorem measurable_boxInv {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i ≤ T i)
    (φ : (Fin n → ℝ) → (Fin n → ℝ)) :
    Measurable (boxInv φ a T) := by
  rw [boxInv_def]
  exact Measurable.of_eval fun i ↦
    ((monoInvOnIcc_monotone (haT i) (boxCoord φ a i)).measurable).comp (measurable_pi_apply i)

/-- Clamped global version of $\phi$ on $\mathbb{R}^n$, agreeing with $\phi$ on $[a, T]$ and
globally Borel measurable for every $\phi \in \Xi$. -/
noncomputable def clampMap {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ)) {a T : Fin n → ℝ}
    (haT : ∀ i, a i ≤ T i) (t : Fin n → ℝ) : Fin n → ℝ :=
  φ (clampToClosedBox haT t)

/-- Pointwise evaluation of `clampMap`. -/
@[simp, grind =]
lemma clampMap_apply {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ)) {a T : Fin n → ℝ}
    (haT : ∀ i, a i ≤ T i) (t : Fin n → ℝ) :
    clampMap φ haT t = φ (clampToClosedBox haT t) := by rfl

lemma clampMap_eq_on_closedBox {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ)) {a T : Fin n → ℝ}
    (haT : ∀ i, a i ≤ T i) {t : Fin n → ℝ} (ht : t ∈ closedBox a T) :
    clampMap φ haT t = φ t := by
  rw [clampMap_apply, clampToClosedBox_eq_self haT ht]

/-- `clampMap φ haT` is globally Borel measurable for every $\phi \in \Xi$. -/
theorem IsBoxStrictlyIncreasing.measurable_clampMap {n : ℕ} {a T : Fin n → ℝ}
    (haT : ∀ i, a i ≤ T i) {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : IsBoxStrictlyIncreasing a T φ) :
    Measurable (clampMap φ haT) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hEq : (fun t : Fin n → ℝ ↦ clampMap φ haT t i) =
      fun t ↦ boxCoord φ a i (clampCoord (a := a i) (b := T i) (t i)) := by
    ext t
    rw [clampMap_apply, hφ.coord_eq, clampToClosedBox_apply]
  rw [hEq]
  exact ((monotone_comp_clampCoord (haT i) (hφ.strictMonoOn_boxCoord i)).measurable).comp
    (measurable_pi_apply i)

/-- For every $\phi \in \Xi$, the image $\phi([a, T])$ is Borel measurable in $\mathbb{R}^n$. -/
theorem IsBoxStrictlyIncreasing.measurableSet_image_closedBox {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ) :
    MeasurableSet (φ '' closedBox a T) := by
  by_cases haT : ∀ i, a i ≤ T i
  · have hEq : φ '' closedBox a T =
        Set.pi Set.univ (fun i ↦ boxCoord φ a i '' Icc (a i) (T i)) := by
      ext y
      simp only [mem_image, mem_closedBox_iff, mem_univ_pi]
      constructor
      · rintro ⟨x, hx, rfl⟩ i
        exact ⟨x i, hx i, (hφ.coord_eq x i).symm⟩
      · intro hy
        choose x hx_mem hx_eq using hy
        refine ⟨x, hx_mem, ?_⟩
        ext i; rw [hφ.coord_eq x i, hx_eq i]
    rw [hEq]
    exact MeasurableSet.univ_pi fun i ↦
      measurableSet_image_Icc_strictMonoOn (haT i) (hφ.strictMonoOn_boxCoord i)
  · push Not at haT
    rcases haT with ⟨i, hi⟩
    have hemp : closedBox a T = ∅ := by
      ext x; simp only [mem_closedBox_iff, mem_empty_iff_false, iff_false]
      intro h; exact hi.not_ge ((h i).1.trans (h i).2)
    rw [hemp, image_empty]
    exact MeasurableSet.empty

/-- For every $\phi \in \Xi$ (even discontinuous), the restriction of $\phi$ to $[a, T]$ is a
`MeasurableEmbedding` into $\mathbb{R}^n$. -/
theorem IsBoxStrictlyIncreasing.measurableEmbedding_restrict {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ) :
    MeasurableEmbedding (fun x : closedBox a T ↦ φ x.1) := by
  by_cases haT : ∀ i, a i ≤ T i
  · refine ⟨fun x y hxy ↦ Subtype.ext (hφ.injOn_closedBox x.2 y.2 hxy), ?_, ?_⟩
    · have hEq : (fun x : closedBox a T ↦ φ x.1) = (clampMap φ haT) ∘ Subtype.val := by
        funext x; exact (clampMap_eq_on_closedBox φ haT x.2).symm
      rw [hEq]
      exact (hφ.measurable_clampMap haT).comp measurable_subtype_coe
    · intro s hs
      have hSub : MeasurableSet ((Subtype.val : closedBox a T → Fin n → ℝ) '' s) :=
        (MeasurableEmbedding.subtype_coe (measurableSet_closedBox a T)).measurableSet_image.mpr hs
      have hIm : (fun x : closedBox a T ↦ φ x.1) '' s =
          (boxInv φ a T ⁻¹' ((Subtype.val : closedBox a T → Fin n → ℝ) '' s)) ∩
            (φ '' closedBox a T) := by
        ext y
        simp only [mem_image, Subtype.exists, mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨x, hx, hxs, rfl⟩
          refine ⟨⟨x, hx, hxs, (boxInv_leftInv hφ hx).symm⟩, ⟨x, hx, rfl⟩⟩
        · rintro ⟨⟨x, hx, hxs, hinv⟩, ⟨z, hz, rfl⟩⟩
          have hxz : x = z := hinv.trans (boxInv_leftInv hφ hz)
          subst hxz
          exact ⟨x, hx, hxs, rfl⟩
      rw [hIm]
      exact (hSub.preimage (measurable_boxInv haT φ)).inter hφ.measurableSet_image_closedBox
  · push Not at haT
    rcases haT with ⟨i, hi⟩
    have : IsEmpty (closedBox a T) := ⟨fun x ↦
      hi.not_ge ((mem_closedBox_iff.mp x.2 i).1.trans (mem_closedBox_iff.mp x.2 i).2)⟩
    refine ⟨fun x ↦ isEmptyElim x, measurable_of_empty _, fun s _ ↦ ?_⟩
    rw [Set.eq_empty_of_isEmpty s, image_empty]
    exact MeasurableSet.empty

/-- Pullback box measure $\mu \circ \phi$ supported on $[a, T]$, satisfying
$(\mu \circ \phi)(E) = \mu(\phi(E))$ for every measurable $E \subseteq [a, T]$. -/
noncomputable def pullbackBoxMeasure {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ))
    (μ : Measure (Fin n → ℝ)) (a T : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.map (Subtype.val : closedBox a T → Fin n → ℝ)
    (Measure.comap (fun x : closedBox a T ↦ φ x.1) μ)

/-- Unfolding equality for `pullbackBoxMeasure`. -/
lemma pullbackBoxMeasure_def {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ))
    (μ : Measure (Fin n → ℝ)) (a T : Fin n → ℝ) :
    pullbackBoxMeasure φ μ a T =
      Measure.map (Subtype.val : closedBox a T → Fin n → ℝ)
        (Measure.comap (fun x : closedBox a T ↦ φ x.1) μ) := by rfl

/-- Open-box restriction of the pullback measure $\mu \circ \phi$ to $(a, T)$. -/
noncomputable def pullbackOpenBoxMeasure {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ))
    (μ : Measure (Fin n → ℝ)) (a T : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  (pullbackBoxMeasure φ μ a T).restrict (openBox a T)

/-- Unfolding equality for `pullbackOpenBoxMeasure`. -/
lemma pullbackOpenBoxMeasure_def {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ))
    (μ : Measure (Fin n → ℝ)) (a T : Fin n → ℝ) :
    pullbackOpenBoxMeasure φ μ a T =
      (pullbackBoxMeasure φ μ a T).restrict (openBox a T) := by rfl

/-- Evaluation of `pullbackBoxMeasure` on any measurable set $E \subseteq \mathbb{R}^n$:
$(\mu \circ \phi)(E) = \mu(\phi(E \cap [a, T]))$. -/
theorem pullbackBoxMeasure_apply {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ)
    (μ : Measure (Fin n → ℝ)) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    pullbackBoxMeasure φ μ a T E = μ (φ '' (E ∩ closedBox a T)) := by
  rw [pullbackBoxMeasure_def, Measure.map_apply measurable_subtype_coe hE]
  have hemb := hφ.measurableEmbedding_restrict
  rw [Measure.comap_apply _ hemb.injective hemb.measurableSet_image' _
    (hE.preimage measurable_subtype_coe)]
  congr 1
  ext y
  simp only [mem_image, Subtype.exists, mem_preimage, mem_inter_iff]
  constructor
  · rintro ⟨x, hx, hxE, rfl⟩; exact ⟨x, ⟨hxE, hx⟩, rfl⟩
  · rintro ⟨x, ⟨hxE, hx⟩, rfl⟩; exact ⟨x, hx, hxE, rfl⟩

/-- Exact formula $(\mu \circ \phi)(E) = \mu(\phi(E))$ for measurable $E \subseteq [a, T]$. -/
theorem pullbackBoxMeasure_apply_of_subset {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ)
    (μ : Measure (Fin n → ℝ)) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E)
    (hsub : E ⊆ closedBox a T) :
    pullbackBoxMeasure φ μ a T E = μ (φ '' E) := by
  rw [pullbackBoxMeasure_apply hφ μ hE, inter_eq_left.mpr hsub]

/-- Exact formula $(\mu \circ \phi)(E) = \mu(\phi(E))$ for measurable $E \subseteq (a, T)$. -/
theorem pullbackOpenBoxMeasure_apply_of_subset {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ)
    (μ : Measure (Fin n → ℝ)) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E)
    (hsub : E ⊆ openBox a T) :
    pullbackOpenBoxMeasure φ μ a T E = μ (φ '' E) := by
  rw [pullbackOpenBoxMeasure_def, Measure.restrict_apply hE, inter_eq_left.mpr hsub,
    pullbackBoxMeasure_apply_of_subset hφ μ hE (hsub.trans (openBox_subset_closedBox a T))]

/-- `pullbackBoxMeasure` is concentrated on $[a, T]$. -/
lemma pullbackBoxMeasure_compl_closedBox {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ)
    (μ : Measure (Fin n → ℝ)) :
    pullbackBoxMeasure φ μ a T (closedBox a T)ᶜ = 0 := by
  rw [pullbackBoxMeasure_apply hφ μ (measurableSet_closedBox a T).compl, compl_inter_self,
    image_empty, measure_empty]

/-- Restricting `pullbackBoxMeasure` to $[a, T]$ leaves it unchanged. -/
lemma pullbackBoxMeasure_restrict_closedBox {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ)
    (μ : Measure (Fin n → ℝ)) :
    (pullbackBoxMeasure φ μ a T).restrict (closedBox a T) = pullbackBoxMeasure φ μ a T :=
  Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr (pullbackBoxMeasure_compl_closedBox hφ μ))

/-- Almost every point with respect to `pullbackBoxMeasure` lies in $[a, T]$. -/
lemma ae_mem_closedBox_pullbackBoxMeasure {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ)
    (μ : Measure (Fin n → ℝ)) :
    ∀ᵐ t ∂(pullbackBoxMeasure φ μ a T), t ∈ closedBox a T :=
  mem_ae_iff.mpr (pullbackBoxMeasure_compl_closedBox hφ μ)

/-- Almost every point with respect to `pullbackOpenBoxMeasure` lies in $(a, T)$. -/
lemma ae_mem_openBox_pullbackOpenBoxMeasure {n : ℕ} {a T : Fin n → ℝ}
    (φ : (Fin n → ℝ) → (Fin n → ℝ)) (μ : Measure (Fin n → ℝ)) :
    ∀ᵐ t ∂(pullbackOpenBoxMeasure φ μ a T), t ∈ openBox a T := by
  rw [pullbackOpenBoxMeasure_def]
  exact ae_restrict_mem (measurableSet_openBox a T)

/-- If $\mu$ is $\sigma$-finite, then so is the pullback measure `pullbackBoxMeasure φ μ a T`. -/
theorem sigmaFinite_pullbackBoxMeasure {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ)
    (μ : Measure (Fin n → ℝ)) [SigmaFinite μ] :
    SigmaFinite (pullbackBoxMeasure φ μ a T) := by
  refine ⟨⟨{
    set := fun k ↦ ((Subtype.val : closedBox a T → Fin n → ℝ) ''
      ((fun x : closedBox a T ↦ φ x.1) ⁻¹' spanningSets μ k)) ∪ (closedBox a T)ᶜ
    set_mem := fun _ ↦ trivial
    finite := fun k ↦ by
      have hmeas1 : MeasurableSet ((Subtype.val : closedBox a T → Fin n → ℝ) ''
          ((fun x : closedBox a T ↦ φ x.1) ⁻¹' spanningSets μ k)) :=
        (MeasurableEmbedding.subtype_coe (measurableSet_closedBox a T)).measurableSet_image.mpr
          ((measurableSet_spanningSets μ k).preimage hφ.measurableEmbedding_restrict.measurable)
      refine lt_of_le_of_lt (measure_union_le _ _) ?_
      rw [pullbackBoxMeasure_compl_closedBox hφ μ, add_zero]
      have hsub : ((Subtype.val : closedBox a T → Fin n → ℝ) ''
          ((fun x : closedBox a T ↦ φ x.1) ⁻¹' spanningSets μ k)) ⊆ closedBox a T := by
        rintro _ ⟨x, _, rfl⟩; exact x.2
      rw [pullbackBoxMeasure_apply_of_subset hφ μ hmeas1 hsub]
      refine lt_of_le_of_lt (measure_mono ?_) (measure_spanningSets_lt_top μ k)
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hx
    spanning := by
      ext t
      simp only [mem_iUnion, mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases ht : t ∈ closedBox a T
      · have hmem : φ t ∈ ⋃ k, spanningSets μ k := by rw [iUnion_spanningSets]; trivial
        rcases mem_iUnion.mp hmem with ⟨k, hk⟩
        exact ⟨k, Or.inl ⟨⟨t, ht⟩, hk, rfl⟩⟩
      · exact ⟨0, Or.inr ht⟩
  }⟩⟩

/-- If $\mu$ is $\sigma$-finite, then so is `pullbackOpenBoxMeasure φ μ a T`. -/
theorem sigmaFinite_pullbackOpenBoxMeasure {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ)
    (μ : Measure (Fin n → ℝ)) [SigmaFinite μ] :
    SigmaFinite (pullbackOpenBoxMeasure φ μ a T) := by
  have := sigmaFinite_pullbackBoxMeasure hφ μ
  rw [pullbackOpenBoxMeasure_def]
  infer_instance

/-- For Lebesgue measure, `pullbackBoxMeasure φ volume a T` is a finite measure for every
$\phi \in \Xi$. -/
theorem isFiniteMeasure_pullbackBoxMeasure_volume {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ) :
    IsFiniteMeasure (pullbackBoxMeasure φ volume a T) := by
  refine ⟨?_⟩
  rw [pullbackBoxMeasure_apply hφ volume MeasurableSet.univ, univ_inter]
  exact lt_of_le_of_lt (measure_mono hφ.image_closedBox_subset)
    (isCompact_closedBox (φ a) (φ T)).measure_lt_top

/-- For Lebesgue measure, `pullbackOpenBoxMeasure φ volume a T` is a finite measure. -/
theorem isFiniteMeasure_pullbackOpenBoxMeasure_volume {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ) :
    IsFiniteMeasure (pullbackOpenBoxMeasure φ volume a T) := by
  have := isFiniteMeasure_pullbackBoxMeasure_volume hφ
  rw [pullbackOpenBoxMeasure_def]
  infer_instance

/-- For continuous $\phi \in \Xi$ and Lebesgue measure, `pullbackOpenBoxMeasure` coincides with
`pullbackBoxMeasure` because $\phi([a, T] \setminus (a, T))$ is the box boundary of measure $0$. -/
theorem pullbackOpenBoxMeasure_eq_pullbackBoxMeasure_volume {n : ℕ} {a T : Fin n → ℝ}
    (haT : ∀ i, a i ≤ T i) {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : IsContinuousBoxStrictlyIncreasing a T φ) :
    pullbackOpenBoxMeasure φ volume a T = pullbackBoxMeasure φ volume a T := by
  rw [pullbackOpenBoxMeasure_def]
  refine Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr ?_)
  change pullbackBoxMeasure φ volume a T (openBox a T)ᶜ = 0
  have hcompl : (openBox a T)ᶜ ∩ closedBox a T = closedBox a T \ openBox a T := by
    ext x; simp [and_comm]
  rw [pullbackBoxMeasure_apply hφ.isBoxStrictlyIncreasing volume
    (measurableSet_openBox a T).compl, hcompl]
  have himg : φ '' (closedBox a T \ openBox a T) = closedBox (φ a) (φ T) \ openBox (φ a) (φ T) := by
    rw [image_sdiff_of_injOn hφ.isBoxStrictlyIncreasing.injOn_closedBox
      (openBox_subset_closedBox a T), hφ.image_closedBox haT, hφ.image_openBox haT]
  rw [himg]
  have hEq := volume_restrict_openBox_eq_closedBox (φ a) (φ T)
  have h0 : volume (closedBox (φ a) (φ T) \ openBox (φ a) (φ T)) =
      (volume.restrict (closedBox (φ a) (φ T))) (openBox (φ a) (φ T))ᶜ := by
    rw [Measure.restrict_apply (measurableSet_openBox (φ a) (φ T)).compl]
    congr 1; ext x; simp [and_comm]
  rw [h0, ← hEq, Measure.restrict_apply (measurableSet_openBox (φ a) (φ T)).compl,
    compl_inter_self, measure_empty]

/-- Measure-preserving property of `clampMap φ haT` from `pullbackBoxMeasure φ μ a T` onto
`μ.restrict (φ '' closedBox a T)` (holds for every $\phi \in \Xi$). -/
theorem measurePreserving_clampMap_pullbackBoxMeasure {n : ℕ} {a T : Fin n → ℝ}
    (haT : ∀ i, a i ≤ T i) {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : IsBoxStrictlyIncreasing a T φ) (μ : Measure (Fin n → ℝ)) :
    MeasurePreserving (clampMap φ haT) (pullbackBoxMeasure φ μ a T)
      (μ.restrict (φ '' closedBox a T)) := by
  refine ⟨hφ.measurable_clampMap haT, ?_⟩
  rw [pullbackBoxMeasure_def, Measure.map_map (hφ.measurable_clampMap haT) measurable_subtype_coe]
  have hcomp : clampMap φ haT ∘ (Subtype.val : closedBox a T → Fin n → ℝ) =
      fun x : closedBox a T ↦ φ x.1 := by
    funext x; exact clampMap_eq_on_closedBox φ haT x.2
  rw [hcomp, hφ.measurableEmbedding_restrict.map_comap]
  congr 1
  ext y; simp

/-- Direct `MeasurePreserving` statement for a globally measurable $\phi \in \Xi$. -/
theorem measurePreserving_pullbackBoxMeasure {n : ℕ} {a T : Fin n → ℝ}
    (haT : ∀ i, a i ≤ T i) {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : IsBoxStrictlyIncreasing a T φ) (hmeas : Measurable φ) (μ : Measure (Fin n → ℝ)) :
    MeasurePreserving φ (pullbackBoxMeasure φ μ a T) (μ.restrict (φ '' closedBox a T)) := by
  refine ⟨hmeas, ?_⟩
  have hmp := measurePreserving_clampMap_pullbackBoxMeasure haT hφ μ
  rw [← hmp.map_eq]
  refine Measure.map_congr ?_
  filter_upwards [ae_mem_closedBox_pullbackBoxMeasure hφ μ] with t ht
  exact (clampMap_eq_on_closedBox φ haT ht).symm

/-- Measure-preserving property of `clampMap φ haT` on `pullbackOpenBoxMeasure φ μ a T`. -/
theorem measurePreserving_clampMap_pullbackOpenBoxMeasure {n : ℕ} {a T : Fin n → ℝ}
    (haT : ∀ i, a i ≤ T i) {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : IsBoxStrictlyIncreasing a T φ) (μ : Measure (Fin n → ℝ)) :
    MeasurePreserving (clampMap φ haT) (pullbackOpenBoxMeasure φ μ a T)
      (μ.restrict (φ '' openBox a T)) := by
  refine ⟨hφ.measurable_clampMap haT, ?_⟩
  ext E hE
  rw [Measure.map_apply (hφ.measurable_clampMap haT) hE, pullbackOpenBoxMeasure_def,
    Measure.restrict_apply (hE.preimage (hφ.measurable_clampMap haT)),
    pullbackBoxMeasure_apply_of_subset hφ μ
      ((hE.preimage (hφ.measurable_clampMap haT)).inter (measurableSet_openBox a T))
      (inter_subset_right.trans (openBox_subset_closedBox a T)),
    Measure.restrict_apply hE]
  congr 1
  ext y
  simp only [mem_image, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨x, ⟨hxE, hxo⟩, rfl⟩
    rw [clampMap_eq_on_closedBox φ haT (openBox_subset_closedBox a T hxo)] at hxE
    exact ⟨hxE, ⟨x, hxo, rfl⟩⟩
  · rintro ⟨hyE, ⟨x, hxo, rfl⟩⟩
    refine ⟨x, ⟨?_, hxo⟩, rfl⟩
    rwa [clampMap_eq_on_closedBox φ haT (openBox_subset_closedBox a T hxo)]

/-- Measure-preserving property of `boxInv φ a T` from `μ.restrict (closedBox (φ a) (φ T))` onto
`pullbackBoxMeasure φ μ a T` for continuous $\phi \in \Xi$. -/
theorem measurePreserving_boxInv_closedBox {n : ℕ} {a T : Fin n → ℝ}
    (haT : ∀ i, a i ≤ T i) {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : IsContinuousBoxStrictlyIncreasing a T φ) (μ : Measure (Fin n → ℝ)) :
    MeasurePreserving (boxInv φ a T) (μ.restrict (closedBox (φ a) (φ T)))
      (pullbackBoxMeasure φ μ a T) := by
  refine ⟨measurable_boxInv haT φ, ?_⟩
  ext E hE
  rw [Measure.map_apply (measurable_boxInv haT φ) hE,
    Measure.restrict_apply (hE.preimage (measurable_boxInv haT φ)),
    pullbackBoxMeasure_apply hφ.isBoxStrictlyIncreasing μ hE]
  congr 1
  ext y
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨hyE, hyBox⟩
    rw [← hφ.image_closedBox haT] at hyBox
    rcases hyBox with ⟨x, hx, rfl⟩
    rw [boxInv_leftInv hφ.isBoxStrictlyIncreasing hx] at hyE
    exact ⟨x, ⟨hyE, hx⟩, rfl⟩
  · rintro ⟨x, ⟨hxE, hx⟩, rfl⟩
    refine ⟨?_, hφ.isBoxStrictlyIncreasing.image_closedBox_subset ⟨x, hx, rfl⟩⟩
    rwa [boxInv_leftInv hφ.isBoxStrictlyIncreasing hx]

/-- Measure-preserving property of `boxInv φ a T` from `μ.restrict (openBox (φ a) (φ T))` onto
`pullbackOpenBoxMeasure φ μ a T` for continuous $\phi \in \Xi$. -/
theorem measurePreserving_boxInv_openBox {n : ℕ} {a T : Fin n → ℝ}
    (haT : ∀ i, a i ≤ T i) {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : IsContinuousBoxStrictlyIncreasing a T φ) (μ : Measure (Fin n → ℝ)) :
    MeasurePreserving (boxInv φ a T) (μ.restrict (openBox (φ a) (φ T)))
      (pullbackOpenBoxMeasure φ μ a T) := by
  refine ⟨measurable_boxInv haT φ, ?_⟩
  ext E hE
  rw [Measure.map_apply (measurable_boxInv haT φ) hE,
    Measure.restrict_apply (hE.preimage (measurable_boxInv haT φ)),
    pullbackOpenBoxMeasure_def, Measure.restrict_apply hE,
    pullbackBoxMeasure_apply_of_subset hφ.isBoxStrictlyIncreasing μ
      (hE.inter (measurableSet_openBox a T))
      (inter_subset_right.trans (openBox_subset_closedBox a T))]
  congr 1
  ext y
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨hyE, hyBox⟩
    rw [← hφ.image_openBox haT] at hyBox
    rcases hyBox with ⟨x, hx, rfl⟩
    rw [boxInv_leftInv hφ.isBoxStrictlyIncreasing (openBox_subset_closedBox a T hx)] at hyE
    exact ⟨x, ⟨hyE, hx⟩, rfl⟩
  · rintro ⟨x, ⟨hxE, hx⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rwa [boxInv_leftInv hφ.isBoxStrictlyIncreasing (openBox_subset_closedBox a T hx)]
    · rw [← hφ.image_openBox haT]; exact ⟨x, hx, rfl⟩

/-! ### 2. Definitions 7.1, 7.2, and Lemma 7.3 -/

/-- **Definition 7.1 (transmuted kernel integral)**:
$I_{a,\phi} g(t) = \int_{[a, t]} K(\phi(t) - \phi(s)) g(s)\,\mathrm{d}(\mu \circ \phi)(s)$. -/
noncomputable def transmutedKernelIntegral {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ))
    (μ : Measure (Fin n → ℝ)) (a T : Fin n → ℝ)
    (K g : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) : ℝ :=
  ∫ s in closedBox a t, K (φ t - φ s) * g s ∂(pullbackBoxMeasure φ μ a T)

/-- Unfolding equality for `transmutedKernelIntegral`. -/
lemma transmutedKernelIntegral_def {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ))
    (μ : Measure (Fin n → ℝ)) (a T : Fin n → ℝ) (K g : (Fin n → ℝ) → ℝ) :
    transmutedKernelIntegral φ μ a T K g =
      fun t ↦ ∫ s in closedBox a t, K (φ t - φ s) * g s ∂(pullbackBoxMeasure φ μ a T) := by rfl

/-- Pointwise evaluation of `transmutedKernelIntegral`. -/
@[simp, grind =]
lemma transmutedKernelIntegral_apply {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ))
    (μ : Measure (Fin n → ℝ)) (a T : Fin n → ℝ) (K g : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    transmutedKernelIntegral φ μ a T K g t =
      ∫ s in closedBox a t, K (φ t - φ s) * g s ∂(pullbackBoxMeasure φ μ a T) := by rfl

/-- **Definition 7.1 (base kernel integral)**:
$I_a g(t) = \int_{[a, t]} K(t - s) g(s)\,\mathrm{d}\mu(s)$. -/
noncomputable def kernelIntegral {n : ℕ} (μ : Measure (Fin n → ℝ)) (a : Fin n → ℝ)
    (K g : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) : ℝ :=
  ∫ s in closedBox a t, K (t - s) * g s ∂μ

/-- Unfolding equality for `kernelIntegral`. -/
lemma kernelIntegral_def {n : ℕ} (μ : Measure (Fin n → ℝ)) (a : Fin n → ℝ)
    (K g : (Fin n → ℝ) → ℝ) :
    kernelIntegral μ a K g = fun t ↦ ∫ s in closedBox a t, K (t - s) * g s ∂μ := by rfl

/-- Pointwise evaluation of `kernelIntegral`. -/
@[simp, grind =]
lemma kernelIntegral_apply {n : ℕ} (μ : Measure (Fin n → ℝ)) (a : Fin n → ℝ)
    (K g : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    kernelIntegral μ a K g t = ∫ s in closedBox a t, K (t - s) * g s ∂μ := by rfl

/-- For Lebesgue measure, `kernelIntegral volume a K g` coincides with `boxConv a K g`. -/
lemma kernelIntegral_volume_eq_boxConv {n : ℕ} (a : Fin n → ℝ) (K g : (Fin n → ℝ) → ℝ)
    (t : Fin n → ℝ) :
    kernelIntegral volume a K g t = boxConv a K g t := by
  rw [kernelIntegral_apply, boxConv_apply, volume_restrict_openBox_eq_closedBox]

/-- **Definition 7.2**: the composition operator $Q_\phi f = f \circ \phi$. -/
def compOp {X Y Z : Type*} (φ : X → Y) (f : Y → Z) : X → Z := f ∘ φ

/-- Unfolding equality for `compOp`. -/
lemma compOp_def {X Y Z : Type*} (φ : X → Y) (f : Y → Z) : compOp φ f = f ∘ φ := by rfl

/-- Pointwise evaluation of `compOp`. -/
@[simp, grind =]
lemma compOp_apply {X Y Z : Type*} (φ : X → Y) (f : Y → Z) (x : X) :
    compOp φ f x = f (φ x) := by rfl

/-- **Lemma 7.3 (`\label{lemMe}`, equation `\label{fam1}`)**: pushforward change of variables
$\int_{X_2} g\,\mathrm{d}(\nu \circ \rho^{-1}) = \int_{X_1} (g \circ \rho)\,\mathrm{d}\nu$. -/
theorem lemma_7_3_pushforward_integral {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    (ν : Measure X₁) {ρ : X₁ → X₂} (hρ : Measurable ρ)
    {g : X₂ → ℝ} (hg : AEStronglyMeasurable g (Measure.map ρ ν)) :
    ∫ y, g y ∂(Measure.map ρ ν) = ∫ x, g (ρ x) ∂ν :=
  MeasureTheory.integral_map hρ.aemeasurable hg

/-- **Lemma 7.3 (`\label{lemMe}`, equation `\label{fam2}`)**: change of variables for an
injective measurable map with measurable inverse (`MeasurableEmbedding`),
$\int_{\rho(X_1)} g\,\mathrm{d}\eta = \int_{X_1} (g \circ \rho)\,\mathrm{d}(\eta \circ \rho)$. -/
theorem lemma_7_3_injective_change_of_var {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    (η : Measure X₂) {ρ : X₁ → X₂} (hρ : MeasurableEmbedding ρ) (g : X₂ → ℝ) :
    ∫ y in Set.range ρ, g y ∂η = ∫ x, g (ρ x) ∂(Measure.comap ρ η) := by
  rw [← hρ.map_comap η]
  exact hρ.integral_map g

/-- Specialization of Lemma 7.3 to a measurable subset $E \subseteq [a, T]$
and any $\phi \in \Xi$:
$\int_{\phi(E)} g\,\mathrm{d}\mu = \int_E (g \circ \phi)\,\mathrm{d}(\mu \circ \phi)$. -/
theorem setIntegral_pullbackBoxMeasure_eq {n : ℕ} {a T : Fin n → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsBoxStrictlyIncreasing a T φ)
    (μ : Measure (Fin n → ℝ)) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E)
    (hsub : E ⊆ closedBox a T) (g : (Fin n → ℝ) → ℝ) :
    ∫ y in φ '' E, g y ∂μ = ∫ x in E, g (φ x) ∂(pullbackBoxMeasure φ μ a T) := by
  have hemb := hφ.measurableEmbedding_restrict
  have hsubE : MeasurableSet ((Subtype.val : closedBox a T → Fin n → ℝ) ⁻¹' E) :=
    hE.preimage measurable_subtype_coe
  have h1 : ∫ x in E, g (φ x) ∂(pullbackBoxMeasure φ μ a T) =
      ∫ x : closedBox a T in (Subtype.val ⁻¹' E), g (φ x.1) ∂(Measure.comap
        (fun x : closedBox a T ↦ φ x.1) μ) := by
    rw [pullbackBoxMeasure_def]
    exact (MeasurableEmbedding.subtype_coe (measurableSet_closedBox a T)).setIntegral_map
      (fun x ↦ g (φ x)) E
  have h2 : ∫ y in φ '' E, g y ∂μ =
      ∫ y in (fun x : closedBox a T ↦ φ x.1) '' (Subtype.val ⁻¹' E), g y ∂μ := by
    congr 2
    ext y
    simp only [mem_image, Subtype.exists, mem_preimage]
    constructor
    · rintro ⟨x, hxE, rfl⟩; exact ⟨x, hsub hxE, hxE, rfl⟩
    · rintro ⟨x, _, hxE, rfl⟩; exact ⟨x, hxE, rfl⟩
  rw [h1, h2]
  have hmap : Measure.map (fun x : closedBox a T ↦ φ x.1)
      ((Measure.comap (fun x : closedBox a T ↦ φ x.1) μ).restrict (Subtype.val ⁻¹' E)) =
      μ.restrict ((fun x : closedBox a T ↦ φ x.1) '' (Subtype.val ⁻¹' E)) := by
    ext s hs
    rw [Measure.map_apply hemb.measurable hs, Measure.restrict_apply (hs.preimage hemb.measurable),
      Measure.comap_apply _ hemb.injective hemb.measurableSet_image' _
        ((hs.preimage hemb.measurable).inter hsubE),
      Measure.restrict_apply hs]
    congr 1
    ext y
    simp only [mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨x, ⟨hxs, hxE⟩, rfl⟩; exact ⟨hxs, ⟨x, hxE, rfl⟩⟩
    · rintro ⟨hys, ⟨x, hxE, rfl⟩⟩; exact ⟨x, ⟨hys, hxE⟩, rfl⟩
  rw [← hmap]
  exact hemb.integral_map g

/-- **Lemma 7.3 (`\label{lemMe}`, equation `\label{fam3}`)**: 1D $C^1$ Stieltjes change of
variables:
$\int_{\rho(a)}^{\rho(T)} g(y)\,\mathrm{d}y = \int_a^T g(\rho(t))\rho'(t)\,\mathrm{d}t$. -/
theorem lemma_7_3_stieltjes_c1 {a T : ℝ} {ρ g : ℝ → ℝ}
    (hderiv : ∀ x ∈ uIcc a T, HasDerivAt ρ (deriv ρ x) x)
    (hcont' : ContinuousOn (deriv ρ) (uIcc a T))
    (hg : ContinuousOn g (ρ '' uIcc a T)) :
    ∫ y in ρ a..ρ T, g y = ∫ x in a..T, g (ρ x) * deriv ρ x :=
  (intervalIntegral.integral_comp_mul_deriv' hderiv hcont' hg).symm

/-! ### 3. Sharpness and Necessity Counterexamples for Section 7 Hypotheses -/

/-- Piecewise jump map $\phi(u) = u$ for $u \le 1/2$ and $u + 1$ for $u > 1/2$. -/
noncomputable def jumpMap1D (u : ℝ) : ℝ := if u ≤ 1 / 2 then u else u + 1

/-- Pointwise evaluation of `jumpMap1D`. -/
@[simp, grind =]
lemma jumpMap1D_apply (u : ℝ) : jumpMap1D u = if u ≤ 1 / 2 then u else u + 1 := by rfl

/-- 1D coordinate-wise strictly increasing jump map on $[0, 1]$ with $\phi(0) = 0$ and
$\phi(1) = 2$, missing the entire interval $(1/2, 3/2]$. -/
noncomputable def jumpMap (t : Fin 1 → ℝ) : Fin 1 → ℝ := fun i ↦ jumpMap1D (t i)

/-- Pointwise evaluation of `jumpMap`. -/
@[simp, grind =]
lemma jumpMap_apply (t : Fin 1 → ℝ) (i : Fin 1) : jumpMap t i = jumpMap1D (t i) := by rfl

/-- `jumpMap1D` is strictly increasing on $\mathbb{R}$. -/
lemma strictMono_jumpMap1D : StrictMono jumpMap1D := by
  intro x y hxy
  rw [jumpMap1D_apply, jumpMap1D_apply]
  split_ifs with hx hy hy <;> linarith

/-- `jumpMap` is coordinate-wise strictly increasing on $[0, 1]$ (without continuity). -/
lemma jumpMap_isBoxStrictlyIncreasing :
    IsBoxStrictlyIncreasing (0 : Fin 1 → ℝ) (onesVec 1) jumpMap :=
  ⟨fun _ ↦ jumpMap1D, fun _ _ ↦ rfl, fun _ ↦ strictMono_jumpMap1D.strictMonoOn _⟩

/-- `jumpMap 0 = 0`. -/
lemma jumpMap_zero : jumpMap (0 : Fin 1 → ℝ) = 0 := by
  ext i
  rw [jumpMap_apply, jumpMap1D_apply, Pi.zero_apply]
  split_ifs <;> linarith

/-- `jumpMap 1 = 2`. -/
lemma jumpMap_onesVec : jumpMap (onesVec 1) = fun _ ↦ 2 := by
  ext i
  rw [jumpMap_apply, jumpMap1D_apply, onesVec_apply]
  split_ifs <;> linarith

/-- For `jumpMap` on $[0, 1]$, the pullback Lebesgue measure $\mathrm{volume} \circ \phi$ coincides
with Lebesgue measure restricted to $[0, 1]$. -/
lemma pullbackBoxMeasure_jumpMap_eq :
    pullbackBoxMeasure jumpMap volume (0 : Fin 1 → ℝ) (onesVec 1) =
      volume.restrict (closedBox (0 : Fin 1 → ℝ) (onesVec 1)) := by
  ext E hE
  rw [pullbackBoxMeasure_apply jumpMap_isBoxStrictlyIncreasing volume hE,
    Measure.restrict_apply hE]
  set A : Set (Fin 1 → ℝ) := {t | t 0 ≤ 1 / 2}
  have hA : MeasurableSet A := measurableSet_le (measurable_pi_apply 0) measurable_const
  let E₁ := (E ∩ closedBox (0 : Fin 1 → ℝ) (onesVec 1)) ∩ A
  let E₂ := (E ∩ closedBox (0 : Fin 1 → ℝ) (onesVec 1)) ∩ Aᶜ
  have hsplit : E ∩ closedBox (0 : Fin 1 → ℝ) (onesVec 1) = E₁ ∪ E₂ :=
    (inter_union_compl _ A).symm
  have hdisj : Disjoint E₁ E₂ :=
    disjoint_compl_right.mono inter_subset_right inter_subset_right
  have himg1 : jumpMap '' E₁ = E₁ := by
    ext y
    simp only [mem_image, E₁, A, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hx, hle⟩, rfl⟩
      have hEq : jumpMap x = x := by
        ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
        simp only [jumpMap_apply, jumpMap1D_apply, ite_eq_left_iff]; intro h; exact absurd hle h
      rw [hEq]
      exact ⟨hx, hle⟩
    · rintro ⟨hy, hle⟩
      refine ⟨y, ⟨hy, hle⟩, ?_⟩
      ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
      simp only [jumpMap_apply, jumpMap1D_apply, ite_eq_left_iff]; intro h; exact absurd hle h
  have himg2 : jumpMap '' E₂ = (fun x : Fin 1 → ℝ ↦ x + onesVec 1) '' E₂ := by
    ext y
    simp only [mem_image, E₂, A, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hx, hgt⟩, rfl⟩
      refine ⟨x, ⟨hx, hgt⟩, ?_⟩
      ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
      simp only [Pi.add_apply, onesVec_apply, jumpMap_apply, jumpMap1D_apply]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hgt).symm
    · rintro ⟨x, ⟨hx, hgt⟩, rfl⟩
      refine ⟨x, ⟨hx, hgt⟩, ?_⟩
      ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
      simp only [Pi.add_apply, onesVec_apply, jumpMap_apply, jumpMap1D_apply, ite_eq_right_iff]
      intro h; exact absurd h hgt
  have hdisjImg : Disjoint (jumpMap '' E₁) (jumpMap '' E₂) := by
    rw [himg1, himg2, Set.disjoint_left]
    rintro _ hy1 ⟨x, ⟨_, hgt⟩, rfl⟩
    have h1 : (x + onesVec 1) 0 ≤ 1 / 2 := hy1.2
    have h2 : ¬ x 0 ≤ 1 / 2 := hgt
    have h3 : (x + onesVec 1) 0 = x 0 + 1 := by simp [onesVec_apply]
    linarith
  have hE1_m : MeasurableSet E₁ := (hE.inter (measurableSet_closedBox _ _)).inter hA
  have hE2_m : MeasurableSet E₂ := (hE.inter (measurableSet_closedBox _ _)).inter hA.compl
  have himg2_m : MeasurableSet (jumpMap '' E₂) := by
    rw [himg2]
    exact (Homeomorph.addRight (onesVec 1)).measurableEmbedding.measurableSet_image.mpr hE2_m
  rw [hsplit, image_union, measure_union hdisjImg himg2_m,
    measure_union hdisj hE2_m, himg1, himg2]
  congr 1
  have hmp : MeasurePreserving (fun x : Fin 1 → ℝ ↦ x + onesVec 1) volume volume :=
    measurePreserving_add_right volume (onesVec 1)
  have hpre : (fun x : Fin 1 → ℝ ↦ x + onesVec 1) ⁻¹'
      ((fun x : Fin 1 → ℝ ↦ x + onesVec 1) '' E₂) = E₂ :=
    Set.preimage_image_eq E₂ (add_left_injective (onesVec 1))
  have hmeas_add : MeasurableSet ((fun x : Fin 1 → ℝ ↦ x + onesVec 1) '' E₂) :=
    himg2 ▸ himg2_m
  rw [← hmp.measure_preimage hmeas_add.nullMeasurableSet, hpre]

/-- One-dimensional Lebesgue measure of a closed box $[c, d] \subset \mathbb{R}^1$. -/
lemma volume_fin1_Icc (c d : ℝ) :
    volume (closedBox (fun _ : Fin 1 ↦ c) (fun _ : Fin 1 ↦ d)) = ENNReal.ofReal (d - c) := by
  rw [closedBox_def, volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc]

private lemma volume_fin1_Ioc (c d : ℝ) :
    volume (Set.pi Set.univ fun _ : Fin 1 ↦ Ioc c d) = ENNReal.ofReal (d - c) := by
  rw [volume_pi, Measure.pi_pi]
  simp [Real.volume_Ioc]

/-- **Sharpness / necessity counterexample for continuity in Lemma 7.5**:
On $[0, 1] \subset \mathbb{R}^1$ with Lebesgue measure $\mu = \mathrm{volume}$, the discontinuous
strictly increasing jump map $\phi(t) = t$ ($t \le 1/2$), $\phi(t) = t + 1$ ($t > 1/2$) satisfies
`IsBoxStrictlyIncreasing`, $\phi(0) = 0$, $\phi(1) = 2$, yet there exists
$f \in \mathrm{L}^1([0, 2], \mu)$ with $\|f\|_{\mathrm{L}^1} = 1$ (hence $f \neq 0$) whose
pullback $f \circ \phi$ vanishes $\mu \circ \phi$-almost everywhere on $[0, 1]$ (with
$\mathrm{L}^1(\mu \circ \phi)$-norm $0$). Thus $Q_\phi$ is neither isometric nor injective on
$\mathrm{L}^1([\phi(a), \phi(T)], \mu)$ when the continuity hypothesis on $\phi \in \Xi$
is dropped. -/
theorem counterexample_discontinuous_phi_compOp_not_injective :
    ∃ (φ : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (f : Lp ℝ 1 (volume.restrict (closedBox (φ (0 : Fin 1 → ℝ)) (φ (onesVec 1))))),
      IsBoxStrictlyIncreasing (0 : Fin 1 → ℝ) (onesVec 1) φ ∧
      f ≠ 0 ∧
      ‖f‖ = 1 ∧
      (∀ᵐ t ∂(pullbackBoxMeasure φ volume (0 : Fin 1 → ℝ) (onesVec 1)), compOp φ f t = 0) ∧
      ∫ t, ‖compOp φ f t‖ ∂(pullbackBoxMeasure φ volume (0 : Fin 1 → ℝ) (onesVec 1)) = 0 := by
  refine ⟨jumpMap, ?_⟩
  let S : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Ioc (1 / 2 : ℝ) (3 / 2)
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  let fFun : (Fin 1 → ℝ) → ℝ := S.indicator (fun _ ↦ 1)
  have hS_sub : S ⊆ closedBox (jumpMap (0 : Fin 1 → ℝ)) (jumpMap (onesVec 1)) := by
    intro y hy
    rw [mem_closedBox_iff, jumpMap_zero, jumpMap_onesVec]
    intro i
    have hi : y i ∈ Ioc (1 / 2 : ℝ) (3 / 2) := hy i (mem_univ i)
    rw [Pi.zero_apply]
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hmem : MemLp fFun 1
      (volume.restrict (closedBox (jumpMap (0 : Fin 1 → ℝ)) (jumpMap (onesVec 1)))) := by
    rw [memLp_one_iff_integrable]
    have hint : IntegrableOn (fun _ : Fin 1 → ℝ ↦ (1 : ℝ)) S
        (volume.restrict (closedBox (jumpMap (0 : Fin 1 → ℝ)) (jumpMap (onesVec 1)))) := by
      rw [IntegrableOn, Measure.restrict_restrict hS, inter_eq_left.mpr hS_sub]
      have : IsFiniteMeasure (volume.restrict S) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_fin1_Ioc]; exact ENNReal.ofReal_lt_top⟩
      exact integrable_const (1 : ℝ)
    exact (integrable_indicator_iff hS).mpr hint
  let f : Lp ℝ 1 (volume.restrict (closedBox (jumpMap (0 : Fin 1 → ℝ)) (jumpMap (onesVec 1)))) :=
    hmem.toLp fFun
  have hnorm : ‖f‖ = 1 := by
    rw [L1.norm_eq_integral_norm]
    have hcongr : ∫ y, ‖(f : (Fin 1 → ℝ) → ℝ) y‖
        ∂(volume.restrict (closedBox (jumpMap (0 : Fin 1 → ℝ)) (jumpMap (onesVec 1)))) =
        ∫ y, ‖fFun y‖
          ∂(volume.restrict (closedBox (jumpMap (0 : Fin 1 → ℝ)) (jumpMap (onesVec 1)))) := by
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with y hy
      rw [hy]
    rw [hcongr]
    have hnormFun : (fun y ↦ ‖fFun y‖) = S.indicator (fun _ ↦ (1 : ℝ)) := by
      ext y; by_cases hy : y ∈ S <;> simp [fFun, hy]
    rw [hnormFun, integral_indicator hS, Measure.restrict_restrict hS, inter_eq_left.mpr hS_sub,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, volume_fin1_Ioc]
    norm_num
  have hne : f ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have h01 : ∀ i : Fin 1, (0 : Fin 1 → ℝ) i ≤ onesVec 1 i := fun _ ↦ by
    rw [Pi.zero_apply, onesVec_apply]; norm_num
  have hae_zero :
      ∀ᵐ t ∂(pullbackBoxMeasure jumpMap volume (0 : Fin 1 → ℝ) (onesVec 1)),
        compOp jumpMap f t = 0 := by
    have hmp := measurePreserving_clampMap_pullbackBoxMeasure (n := 1)
      (a := 0) (T := onesVec 1) h01 jumpMap_isBoxStrictlyIncreasing volume
    have hsub_meas :
        volume.restrict (jumpMap '' closedBox (0 : Fin 1 → ℝ) (onesVec 1)) ≤
          volume.restrict (closedBox (jumpMap (0 : Fin 1 → ℝ)) (jumpMap (onesVec 1))) :=
      Measure.restrict_mono jumpMap_isBoxStrictlyIncreasing.image_closedBox_subset le_rfl
    have hae_img : ∀ᵐ y ∂(volume.restrict (jumpMap '' closedBox (0 : Fin 1 → ℝ) (onesVec 1))),
        f y = fFun y :=
      Measure.ae_le_iff_absolutelyContinuous.mpr hsub_meas.absolutelyContinuous hmem.coeFn_toLp
    have hae_pull : ∀ᵐ t ∂(pullbackBoxMeasure jumpMap volume (0 : Fin 1 → ℝ) (onesVec 1)),
        f (clampMap jumpMap h01 t) = fFun (clampMap jumpMap h01 t) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hae_img
    filter_upwards [hae_pull,
      ae_mem_closedBox_pullbackBoxMeasure jumpMap_isBoxStrictlyIncreasing volume] with t ht hbox
    rw [compOp_apply, ← clampMap_eq_on_closedBox jumpMap h01 hbox,
      ht, clampMap_eq_on_closedBox jumpMap h01 hbox]
    have hnot : jumpMap t ∉ S := by
      intro hmemS
      have h0 := hmemS 0 (mem_univ 0)
      simp only [jumpMap_apply, jumpMap1D_apply, mem_Ioc] at h0
      split_ifs at h0 with hle <;> linarith
    simp [fFun, hnot]
  refine ⟨f, jumpMap_isBoxStrictlyIncreasing, hne, hnorm, hae_zero, ?_⟩
  have hzero : ∫ t, ‖compOp jumpMap f t‖
      ∂(pullbackBoxMeasure jumpMap volume (0 : Fin 1 → ℝ) (onesVec 1)) =
      ∫ _ : Fin 1 → ℝ, (0 : ℝ)
        ∂(pullbackBoxMeasure jumpMap volume (0 : Fin 1 → ℝ) (onesVec 1)) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_zero] with t ht
    rw [ht, norm_zero]
  rw [hzero, integral_zero]

/-- **Sharpness / necessity counterexample for translation invariance in Theorem 7.6
(`\label{moci}` / `\label{th_prin}`)**:
For the non-translation-invariant Dirac measure $\mu = \delta_1$ on $[0, 1] \subset \mathbb{R}^1$
(finite, hence $\sigma$-finite), $\phi = \mathrm{id}$, $K = \mathbf{1}_{\{0\}}$, and
$g = \mathbf{1}_{\{1\}}$, we have $\|K\|_{\mathrm{L}^1(\mu)} = 0$ and $\|g\|_{\mathrm{L}^1(\mu)} =
1$,
yet $I_0 g(1) = 1$, giving
$\|I_0 g\|_{\mathrm{L}^1([0,1], \mu)} = 1 > 0 = \|g\|_{\mathrm{L}^1(\mu)}
\|K\|_{\mathrm{L}^1(\mu)}$.
This confirms that translation invariance of $\mu$ (supplied by Lebesgue measure in Theorem 7.6)
is essential for the convolution norm estimate `\label{moci}`. -/
theorem counterexample_non_translation_invariant_measure_bound :
    ∃ (μ : Measure (Fin 1 → ℝ)) (K g : (Fin 1 → ℝ) → ℝ),
      SigmaFinite μ ∧
      IntegrableOn K (closedBox (0 : Fin 1 → ℝ) (onesVec 1 - 0)) μ ∧
      IntegrableOn g (closedBox (0 : Fin 1 → ℝ) (onesVec 1)) μ ∧
      (∫ s in closedBox (0 : Fin 1 → ℝ) (onesVec 1 - 0), |K s| ∂μ) = 0 ∧
      (∫ s in closedBox (0 : Fin 1 → ℝ) (onesVec 1), |g s| ∂μ) = 1 ∧
      (∫ t in closedBox (0 : Fin 1 → ℝ) (onesVec 1),
        |kernelIntegral μ (0 : Fin 1 → ℝ) K g t| ∂μ) = 1 ∧
      (∫ s in closedBox (0 : Fin 1 → ℝ) (onesVec 1), |g s| ∂μ) *
        (∫ s in closedBox (0 : Fin 1 → ℝ) (onesVec 1 - 0), |K s| ∂μ) <
        ∫ t in closedBox (0 : Fin 1 → ℝ) (onesVec 1),
          |kernelIntegral μ (0 : Fin 1 → ℝ) K g t| ∂μ := by
  let p1 : Fin 1 → ℝ := onesVec 1
  let μ : Measure (Fin 1 → ℝ) := Measure.dirac p1
  let K : (Fin 1 → ℝ) → ℝ := ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)).indicator (fun _ ↦ 1)
  let g : (Fin 1 → ℝ) → ℝ := ({p1} : Set (Fin 1 → ℝ)).indicator (fun _ ↦ 1)
  have hp1_mem : p1 ∈ closedBox (0 : Fin 1 → ℝ) (onesVec 1) :=
    mem_closedBox_iff.mpr fun _ ↦ ⟨by simp [p1, onesVec_apply], le_rfl⟩
  have hp1_ne : p1 ≠ (0 : Fin 1 → ℝ) := by
    intro h; have := congrFun h 0; simp [p1, onesVec_apply] at this
  have hμ_restrict : μ.restrict (closedBox (0 : Fin 1 → ℝ) (onesVec 1)) = μ := by
    ext s hs
    rw [Measure.restrict_apply hs,
      Measure.dirac_apply' _ (hs.inter (measurableSet_closedBox _ _)),
      Measure.dirac_apply' _ hs]
    by_cases h : p1 ∈ s <;> simp [h, hp1_mem]
  have hsub0 : onesVec 1 - (0 : Fin 1 → ℝ) = onesVec 1 := sub_zero _
  have hK_int : ∫ s in closedBox (0 : Fin 1 → ℝ) (onesVec 1 - 0), |K s| ∂μ = 0 := by
    rw [hsub0, hμ_restrict, integral_dirac]
    simp [K, hp1_ne]
  have hg_int : ∫ s in closedBox (0 : Fin 1 → ℝ) (onesVec 1), |g s| ∂μ = 1 := by
    rw [hμ_restrict, integral_dirac]
    simp [g]
  have hIg_p1 : kernelIntegral μ (0 : Fin 1 → ℝ) K g p1 = 1 := by
    rw [kernelIntegral_apply]
    change ∫ s in closedBox (0 : Fin 1 → ℝ) (onesVec 1), K (p1 - s) * g s ∂μ = 1
    rw [hμ_restrict, integral_dirac]
    simp [K, g]
  have hIg_int : ∫ t in closedBox (0 : Fin 1 → ℝ) (onesVec 1),
      |kernelIntegral μ (0 : Fin 1 → ℝ) K g t| ∂μ = 1 := by
    rw [hμ_restrict, integral_dirac, hIg_p1]
    norm_num
  refine ⟨μ, K, g, inferInstance, ?_, ?_, hK_int, hg_int, hIg_int,
    by rw [hK_int, hg_int, hIg_int]; norm_num⟩
  · rw [IntegrableOn, hsub0, hμ_restrict]
    exact integrable_dirac (by simp)
  · rw [IntegrableOn, hμ_restrict]
    exact integrable_dirac (by simp)

end Papers.arxiv_2604_00714
