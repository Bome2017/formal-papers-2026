module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Akin, "Realizing Arbitrary Depth",
   arXiv:2606.01499v2, https://arxiv.org/abs/2606.01499v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.ChainRecurrence
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Data.Int.Interval

/-!
# Ultrametric on $\mathbb{Z}^*$, Closure Limsup, and Dynamical Relations

This module formalizes the basic metric and relational preliminaries from Section 2 of Ethan Akin,
*Realizing Arbitrary Depth* (`arXiv:2606.01499v2`), re-exported by
`Papers.«arxiv-2606.01499».Recurrence`:

1. The ultrametric `zStarDist` on the one-point compactification $\mathbb{Z}^*$ (`OnePoint ℤ`)
   compatible with the Alexandroff compactification topology, and the shift homeomorphism
   `zStarShift` ($i \mapsto i + 1$, $\infty \mapsto \infty$).
2. Closure and $\limsup$ identities for sequences of closed sets in compact topological spaces.
3. Dynamical relations and limit sets: forward orbits `orbit`, $\omega$- and $\alpha$-limit sets
   `omegaLimitSet` and `alphaLimitSet`, the wandering relation `WandersTo`, the Conley chain
   relation `ChainReaches`, transitive points `transitivePts`, and the inclusions
   $\mathcal{O}f(x) \cup \omega f(x) \subseteq \mathcal{N}f(x) \subseteq \mathcal{C}f(x)$.

## Main declarations

- `zStarWeight`, `zStarDist`, `zStarMetricSpace`, `zStarUltrametric`, `zStarShift`: ultrametric
  structure and shift homeomorphism on `OnePoint ℤ`.
- `closure_iUnion_eq_iUnion_union_limsup`, `nonempty_limsup_of_nonempty`: closure/limsup
  identities for sequences of sets.
- `orbit`, `omegaLimitSet`, `alphaLimitSet`, `WandersTo`, `ChainReaches`, `transitivePts`:
  dynamical relations and transitive points.
- `orbit_subset_wandersTo`, `omegaLimitSet_subset_wandersTo`, `wandersTo_subset_chainReaches`,
  `isRecurrentPt_restrict_omegaLimitSet`: inclusions among dynamical relations and restriction
  of a recurrent point to its $\omega$-limit set.

## Source correspondence

Corresponds to `Arbitrary_Depth-2026-rev2.tex`:

- `eq1.00`: `zStarWeight`, `zStarDist`, `zStarMetricSpace`, `zStarUltrametric`,
  `zStarDist_infty_coe`, `zStarShift`.
- `eq1.03`: `closure_iUnion_eq_iUnion_union_limsup`, `nonempty_limsup_of_nonempty`.
- `eq1.05`, `eq1.07`, `eq1.09`: `orbit`, `omegaLimitSet`, `omegaLimitSet_eq_iInter`,
  `alphaLimitSet`, `WandersTo`, `ChainReaches`, `chainReaches_iff_metric`,
  `orbit_subset_wandersTo`, `omegaLimitSet_subset_wandersTo`, `wandersTo_subset_chainReaches`,
  `transitivePts`, `isRecurrentPt_restrict_omegaLimitSet`.

-/

@[expose] public section

namespace Papers.arxiv_2606_01499

open Set Filter TopologicalSpace
open scoped Topology OnePoint Uniformity

section ZStarUltrametric

/-- Decidable equality on `OnePoint ℤ` inherited from `Option ℤ`. -/
scoped instance instDecidableEqOnePointInt : DecidableEq (OnePoint ℤ) :=
  inferInstanceAs (DecidableEq (Option ℤ))

/-- Weight function on $\mathbb{Z}^* = \mathrm{OnePoint}\,\mathbb{Z}$ sending $\infty \mapsto 0$
and $n \in \mathbb{Z} \mapsto \frac{1}{|n| + 1}$. -/
noncomputable def zStarWeight (a : OnePoint ℤ) : ℝ :=
  a.elim 0 (fun n : ℤ ↦ 1 / ((|n| : ℝ) + 1))

/-- Definitional unfolding of `zStarWeight`. -/
lemma zStarWeight_def (a : OnePoint ℤ) :
    zStarWeight a = a.elim 0 (fun n : ℤ ↦ 1 / ((|n| : ℝ) + 1)) :=
  rfl

/-- The weight of the point at infinity in $\mathbb{Z}^*$ is zero. -/
@[simp, grind =]
lemma zStarWeight_infty : zStarWeight ∞ = 0 :=
  rfl

/-- The weight of an integer $n \in \mathbb{Z}$ in $\mathbb{Z}^*$ is $1 / (|n| + 1)$. -/
@[simp, grind =]
lemma zStarWeight_coe (n : ℤ) : zStarWeight (n : OnePoint ℤ) = 1 / ((|n| : ℝ) + 1) :=
  rfl

/-- Every point of $\mathbb{Z}^*$ has nonnegative weight. -/
lemma zStarWeight_nonneg (a : OnePoint ℤ) : 0 ≤ zStarWeight a := by
  induction a using OnePoint.rec with
  | infty => simp
  | coe n => rw [zStarWeight_coe]; positivity

/-- Every integer $n \in \mathbb{Z}$ has strictly positive weight in $\mathbb{Z}^*$. -/
lemma zStarWeight_pos_coe (n : ℤ) : 0 < zStarWeight (n : OnePoint ℤ) := by
  rw [zStarWeight_coe]; positivity

/-- A point of $\mathbb{Z}^*$ has zero weight if and only if it is $\infty$. -/
@[simp]
lemma zStarWeight_eq_zero_iff {a : OnePoint ℤ} : zStarWeight a = 0 ↔ a = ∞ := by
  induction a using OnePoint.rec with
  | infty => simp
  | coe n =>
    simp only [zStarWeight_coe, OnePoint.coe_ne_infty, iff_false, one_div, inv_eq_zero]
    exact ne_of_gt (by positivity)

/-- Ultrametric distance on $\mathbb{Z}^*$ defined by $d(a, a) = 0$ and
$d(a, b) = \max(w(a), w(b))$ for $a \neq b$, where $w(\infty) = 0$ and $w(n) = 1 / (|n| + 1)$. -/
noncomputable def zStarDist (a b : OnePoint ℤ) : ℝ :=
  if a = b then 0 else max (zStarWeight a) (zStarWeight b)

/-- Definitional unfolding of `zStarDist`. -/
lemma zStarDist_def (a b : OnePoint ℤ) :
    zStarDist a b = if a = b then 0 else max (zStarWeight a) (zStarWeight b) :=
  rfl

/-- Self-distance vanishes for `zStarDist`. -/
@[simp, grind =]
lemma zStarDist_self (a : OnePoint ℤ) : zStarDist a a = 0 := by
  rw [zStarDist_def]
  exact ite_eq_left rfl

/-- Symmetry of `zStarDist`. -/
lemma zStarDist_comm (a b : OnePoint ℤ) : zStarDist a b = zStarDist b a := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [zStarDist_def, zStarDist_def, ite_eq_right hab, ite_eq_right (Ne.symm hab), max_comm]

/-- Nonnegativity of `zStarDist`. -/
lemma zStarDist_nonneg (a b : OnePoint ℤ) : 0 ≤ zStarDist a b := by
  by_cases hab : a = b
  · rw [hab, zStarDist_self]
  · rw [zStarDist_def, ite_eq_right hab]
    exact le_max_of_le_left (zStarWeight_nonneg a)

/-- Separation of points for `zStarDist`: `zStarDist a b = 0` implies `a = b`. -/
lemma eq_of_zStarDist_eq_zero {a b : OnePoint ℤ} (h : zStarDist a b = 0) : a = b := by
  by_contra hab
  rw [zStarDist_def, ite_eq_right hab] at h
  have ha : zStarWeight a = 0 :=
    le_antisymm (le_trans (le_max_left _ _) h.le) (zStarWeight_nonneg a)
  have hb : zStarWeight b = 0 :=
    le_antisymm (le_trans (le_max_right _ _) h.le) (zStarWeight_nonneg b)
  exact hab ((zStarWeight_eq_zero_iff.mp ha).trans (zStarWeight_eq_zero_iff.mp hb).symm)

/-- Strong (ultrametric) triangle inequality for `zStarDist`:
$d(a, c) \le \max(d(a, b), d(b, c))$. -/
lemma zStarDist_triangle_max (a b c : OnePoint ℤ) :
    zStarDist a c ≤ max (zStarDist a b) (zStarDist b c) := by
  by_cases hac : a = c
  · rw [hac, zStarDist_self]
    exact le_max_of_le_left (zStarDist_nonneg c b)
  · by_cases hab : a = b
    · rw [hab, zStarDist_self, max_eq_right (zStarDist_nonneg b c)]
    · by_cases hbc : b = c
      · rw [← hbc, zStarDist_self, max_eq_left (zStarDist_nonneg a b)]
      · rw [zStarDist_def, ite_eq_right hac, zStarDist_def, ite_eq_right hab,
          zStarDist_def, ite_eq_right hbc]
        exact max_le (le_max_of_le_left (le_max_left _ _))
          (le_max_of_le_right (le_max_right _ _))

/-- Triangle inequality for `zStarDist`. -/
lemma zStarDist_triangle (a b c : OnePoint ℤ) :
    zStarDist a c ≤ zStarDist a b + zStarDist b c :=
  (zStarDist_triangle_max a b c).trans
    (max_le (le_add_of_nonneg_right (zStarDist_nonneg b c))
      (le_add_of_nonneg_left (zStarDist_nonneg a b)))

/-- Distance between $\infty$ and an integer $n \in \mathbb{Z}$ equals $1 / (|n| + 1)$. -/
@[simp, grind =]
theorem zStarDist_infty_coe (n : ℤ) :
    zStarDist ∞ (n : OnePoint ℤ) = 1 / ((|n| : ℝ) + 1) := by
  rw [zStarDist_def, ite_eq_right (OnePoint.infty_ne_coe n), zStarWeight_infty, zStarWeight_coe]
  exact max_eq_right (by positivity)

/-- Compatibility of `zStarDist` with the one-point compactification topology on `OnePoint ℤ`. -/
lemma zStarDist_topology_compat (s : Set (OnePoint ℤ)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, zStarDist x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    induction x using OnePoint.rec with
    | infty =>
      have hcmp : IsCompact (((↑) : ℤ → OnePoint ℤ) ⁻¹' s)ᶜ :=
        (OnePoint.isOpen_iff_of_mem' hx).mp hs |>.1
      have hfin : (((↑) : ℤ → OnePoint ℤ) ⁻¹' s)ᶜ.Finite := isCompact_iff_finite.mp hcmp
      let M : ℕ := hfin.toFinset.sup Int.natAbs
      refine ⟨1 / ((M : ℝ) + 2), by positivity, fun y hy ↦ ?_⟩
      induction y using OnePoint.rec with
      | infty => exact hx
      | coe n =>
        by_contra hns
        have hn_le : n.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) (hfin.mem_toFinset.mpr hns)
        have h_abs_le : (|n| : ℝ) ≤ M := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast hn_le
        rw [zStarDist_infty_coe] at hy
        have hdiv : 1 / ((M : ℝ) + 2) < 1 / ((|n| : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith
    | coe n =>
      refine ⟨zStarWeight (n : OnePoint ℤ), zStarWeight_pos_coe n, fun y hy ↦ ?_⟩
      by_cases hyn : y = (n : OnePoint ℤ)
      · rwa [hyn]
      · rw [zStarDist_def, ite_eq_right (Ne.symm hyn)] at hy
        exact False.elim ((lt_irrefl _) ((le_max_left _ _).trans_lt hy))
  · intro h
    rw [OnePoint.isOpen_def]
    refine ⟨fun hinfty ↦ ?_, isOpen_discrete _⟩
    rcases h ∞ hinfty with ⟨ε, hε, hball⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hsub : (((↑) : ℤ → OnePoint ℤ) ⁻¹' s)ᶜ ⊆ (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) := by
      intro n hn
      simp only [mem_compl_iff, mem_preimage] at hn
      have hge : ε ≤ zStarDist ∞ (n : OnePoint ℤ) := by
        by_contra hlt
        exact hn (hball n (not_le.mp hlt))
      rw [zStarDist_infty_coe] at hge
      have h_abs : (|n| : ℝ) + 1 ≤ 1 / ε := by
        rw [le_div_iff₀ hε]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < (|n| : ℝ) + 1)).mp hge
        linarith
      have hn_int : |n| ≤ N :=
        Int.le_of_lt_add_one (by exact_mod_cast (by linarith : (|n| : ℝ) < (N : ℝ) + 1))
      simp only [Finset.coe_Icc, mem_Icc, abs_le.mp hn_int, and_self]
    exact isCompact_iff_finite.mpr ((Finset.finite_toSet _).subset hsub)

/-- Ultrametric `MetricSpace` structure on $\mathbb{Z}^* = \mathrm{OnePoint}\,\mathbb{Z}$ whose
induced topology coincides definitionally with the one-point compactification topology. -/
@[instance_reducible]
noncomputable scoped instance zStarMetricSpace : MetricSpace (OnePoint ℤ) :=
  MetricSpace.ofDistTopology zStarDist zStarDist_self zStarDist_comm zStarDist_triangle
    zStarDist_topology_compat (fun _ _ ↦ eq_of_zStarDist_eq_zero)

/-- Definitional formula for the metric distance on `OnePoint ℤ`. -/
@[scoped simp]
lemma zStarMetricSpace_dist (a b : OnePoint ℤ) : dist a b = zStarDist a b :=
  rfl

/-- `OnePoint ℤ` equipped with `zStarDist` is an ultrametric space. -/
scoped instance zStarUltrametric : IsUltrametricDist (OnePoint ℤ) :=
  ⟨zStarDist_triangle_max⟩

/-- Extended translation homeomorphism on $\mathbb{Z}^*$ sending $i \mapsto i + 1$ on $\mathbb{Z}$
and fixing $\infty$. -/
def zStarShift : OnePoint ℤ ≃ₜ OnePoint ℤ :=
  Homeomorph.onePointCongr
    { toFun := fun n : ℤ ↦ n + 1
      invFun := fun n : ℤ ↦ n - 1
      left_inv := fun n ↦ add_sub_cancel_right n 1
      right_inv := fun n ↦ sub_add_cancel n 1
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- Value of `zStarShift` on an integer $i \in \mathbb{Z}$. -/
@[simp, grind =]
lemma zStarShift_coe (i : ℤ) : zStarShift (i : OnePoint ℤ) = ((i + 1 : ℤ) : OnePoint ℤ) :=
  rfl

/-- `zStarShift` fixes the point at infinity. -/
@[simp, grind =]
lemma zStarShift_infty : zStarShift ∞ = ∞ :=
  rfl

/-- Value of `zStarShift.symm` on an integer $i \in \mathbb{Z}$. -/
@[simp, grind =]
lemma zStarShift_symm_coe (i : ℤ) :
    zStarShift.symm (i : OnePoint ℤ) = ((i - 1 : ℤ) : OnePoint ℤ) :=
  rfl

/-- `zStarShift.symm` fixes the point at infinity. -/
@[simp, grind =]
lemma zStarShift_symm_infty : zStarShift.symm ∞ = ∞ :=
  rfl

/-- Iterates of `zStarShift` on an integer $i \in \mathbb{Z}$. -/
@[simp]
lemma zStarShift_iterate_coe (n : ℕ) (i : ℤ) :
    zStarShift^[n] (i : OnePoint ℤ) = ((i + (n : ℤ) : ℤ) : OnePoint ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, zStarShift_coe]
    congr 1; push_cast; ring

/-- Iterates of `zStarShift` fix $\infty$. -/
@[simp]
lemma zStarShift_iterate_infty (n : ℕ) : zStarShift^[n] ∞ = ∞ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, zStarShift_infty]

end ZStarUltrametric

section ClosureLimsup

/-- For any sequence $(A_n)_{n \in \mathbb{N}}$ of closed subsets of a topological space $X$,
$\overline{\bigcup_n A_n} = \left(\bigcup_n A_n\right) \cup
\bigcap_N \overline{\bigcup_{n \ge N} A_n}$. -/
theorem closure_iUnion_eq_iUnion_union_limsup {X : Type*} [TopologicalSpace X] (A : ℕ → Set X)
    (hA : ∀ n, IsClosed (A n)) :
    closure (⋃ n, A n) = (⋃ n, A n) ∪ ⋂ N, closure (⋃ n ≥ N, A n) := by
  refine Subset.antisymm ?_ (union_subset subset_closure ?_)
  · intro x hx
    by_cases hmem : x ∈ ⋃ n, A n
    · exact Or.inl hmem
    · refine Or.inr (mem_iInter.mpr fun N ↦ ?_)
      have hsplit : (⋃ n, A n) = (⋃ n ∈ Finset.range N, A n) ∪ (⋃ n ≥ N, A n) := by
        ext y
        simp only [mem_iUnion, mem_union, Finset.mem_range, exists_prop]
        constructor
        · rintro ⟨n, hn⟩
          rcases lt_or_ge n N with hlt | hge
          · exact Or.inl ⟨n, hlt, hn⟩
          · exact Or.inr ⟨n, hge, hn⟩
        · rintro (⟨n, _, hn⟩ | ⟨n, _, hn⟩) <;> exact ⟨n, hn⟩
      rw [hsplit, closure_union, (isClosed_biUnion_finset fun n _ ↦ hA n).closure_eq] at hx
      rcases hx with hx_lt | hx_ge
      · exfalso
        rw [mem_iUnion₂] at hx_lt
        rcases hx_lt with ⟨n, _, hxn⟩
        exact hmem (mem_iUnion.mpr ⟨n, hxn⟩)
      · exact hx_ge
  · refine iInter_subset_of_subset 0 (closure_mono ?_)
    exact iUnion₂_subset fun n _ ↦ subset_iUnion A n

/-- In a compact topological space $X$, the topological $\limsup$ of any sequence of nonempty
subsets $(A_n)_{n \in \mathbb{N}}$ is nonempty. -/
theorem nonempty_limsup_of_nonempty {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (A : ℕ → Set X) (hne : ∀ n, (A n).Nonempty) :
    (⋂ N : ℕ, closure (⋃ n ≥ N, A n)).Nonempty := by
  let C : ℕ → Set X := fun N ↦ closure (⋃ n ≥ N, A n)
  have hanti : Antitone C := fun M N hMN ↦
    closure_mono (iUnion₂_mono' fun n hn ↦ ⟨n, hMN.trans hn, Subset.rfl⟩)
  have hdir : Directed (· ⊇ ·) C := fun M N ↦
    ⟨max M N, hanti (le_max_left M N), hanti (le_max_right M N)⟩
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir
    (fun N ↦ ?_) (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
  rcases hne N with ⟨x, hx⟩
  exact ⟨x, subset_closure (mem_iUnion₂.mpr ⟨N, le_rfl, hx⟩)⟩

end ClosureLimsup

section DynamicalRelations

variable {X : Type*}

/-- Iterating $g^{-1}$ after $g$ for $n$ steps recovers the identity. -/
lemma homeomorph_symm_iterate_iterate [TopologicalSpace X] (g : X ≃ₜ X) (n : ℕ) (x : X) :
    g.symm^[n] (g^[n] x) = x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply g n x, Function.iterate_succ_apply' g.symm n _,
      ih (g x), Homeomorph.symm_apply_apply]

/-- Iterating $g$ after $g^{-1}$ for $n$ steps recovers the identity. -/
lemma homeomorph_iterate_symm_iterate [TopologicalSpace X] (g : X ≃ₜ X) (n : ℕ) (x : X) :
    g^[n] (g.symm^[n] x) = x :=
  homeomorph_symm_iterate_iterate g.symm n x

/-- Equality $g^{[n]}(x) = y$ is equivalent to $g^{-[n]}(y) = x$ for a homeomorphism $g$. -/
lemma homeomorph_iterate_eq_iff [TopologicalSpace X] (g : X ≃ₜ X) (n : ℕ) (x y : X) :
    g^[n] x = y ↔ g.symm^[n] y = x := by
  constructor <;> rintro rfl
  · exact homeomorph_symm_iterate_iterate g n x
  · exact homeomorph_iterate_symm_iterate g n y

/-- Positive-time forward orbit $\mathcal{O}_f(x) = \{f^{[n]}(x) \mid n \ge 1\}$ of $x$ under
$f : X \to X$. -/
def orbit (f : X → X) (x : X) : Set X :=
  {y | ∃ n : ℕ, 1 ≤ n ∧ f^[n] x = y}

/-- Definitional unfolding of `orbit`. -/
lemma orbit_def (f : X → X) (x : X) : orbit f x = {y | ∃ n : ℕ, 1 ≤ n ∧ f^[n] x = y} :=
  rfl

/-- Membership characterization for `orbit`. -/
@[simp, grind =]
lemma mem_orbit_iff {f : X → X} {x y : X} :
    y ∈ orbit f x ↔ ∃ n : ℕ, 1 ≤ n ∧ f^[n] x = y :=
  Iff.rfl

/-- A point belongs to `Function.periodicPts f` if and only if it belongs to `orbit f x`. -/
theorem isPeriodicPt_iff_mem_orbit {f : X → X} {x : X} :
    x ∈ Function.periodicPts f ↔ x ∈ orbit f x := by
  simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
    mem_orbit_iff, Nat.succ_le_iff]

/-- Symmetry of periodic points under a homeomorphism $f : X \simeqₜ X$. -/
theorem isPeriodicPt_symm_iff [TopologicalSpace X] {f : X ≃ₜ X} {x : X} :
    x ∈ Function.periodicPts f.symm ↔ x ∈ Function.periodicPts f := by
  simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
    ← homeomorph_iterate_eq_iff f]

section LimitSets

variable [TopologicalSpace X]

/-- The $\omega$-limit set $\omega_f(x)$ of $x \in X$ under $f : X \to X$. -/
def omegaLimitSet (f : X → X) (x : X) : Set X :=
  omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x}

/-- Definitional unfolding of `omegaLimitSet`. -/
lemma omegaLimitSet_def (f : X → X) (x : X) :
    omegaLimitSet f x = omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x} :=
  rfl

/-- Tail-closure intersection formula:
$\omega_f(x) = \bigcap_{N \in \mathbb{N}} \overline{\{f^{[n]}(x) \mid n \ge N\}}$. -/
theorem omegaLimitSet_eq_iInter (f : X → X) (x : X) :
    omegaLimitSet f x = ⋂ N : ℕ, closure {y | ∃ n ≥ N, f^[n] x = y} := by
  have himg (u : Set ℕ) :
      image2 (fun n y ↦ f^[n] y) u {x} = {y | ∃ n ∈ u, f^[n] x = y} := by
    ext y; simp
  ext y
  rw [omegaLimitSet_def, omegaLimit_def, mem_iInter₂, mem_iInter]
  constructor
  · intro hy N
    have hmem := hy (Ici N) (Filter.Ici_mem_atTop N)
    rw [himg] at hmem
    simpa only [mem_Ici] using hmem
  · intro hy u hu
    rcases Filter.mem_atTop_sets.mp hu with ⟨N, hN⟩
    have hsub : {y | ∃ n ≥ N, f^[n] x = y} ⊆ image2 (fun n y ↦ f^[n] y) u {x} := by
      rintro z ⟨n, hn, rfl⟩
      exact ⟨n, hN n hn, x, rfl, rfl⟩
    exact closure_mono hsub (hy N)

/-- Positively indexed tail-closure intersection formula for `omegaLimitSet`. -/
theorem omegaLimitSet_eq_iInter_pos (f : X → X) (x : X) :
    omegaLimitSet f x = ⋂ (N : ℕ) (_ : 1 ≤ N), closure {y | ∃ n ≥ N, f^[n] x = y} := by
  rw [omegaLimitSet_eq_iInter]
  ext y
  simp only [mem_iInter]
  refine ⟨fun h N _ ↦ h N, fun h N ↦ ?_⟩
  refine closure_mono ?_ (h (max 1 N) (le_max_left 1 N))
  rintro z ⟨n, hn, rfl⟩
  exact ⟨n, le_trans (Nat.le_max_right 1 N) hn, rfl⟩

/-- Every $\omega$-limit set is closed. -/
theorem isClosed_omegaLimitSet (f : X → X) (x : X) : IsClosed (omegaLimitSet f x) :=
  isClosed_omegaLimit _ _ _

/-- In a compact space, every $\omega$-limit set is nonempty. -/
theorem nonempty_omegaLimitSet [CompactSpace X] (f : X → X) (x : X) :
    (omegaLimitSet f x).Nonempty :=
  nonempty_omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x} (singleton_nonempty x)

/-- Filter-frequent characterization of `omegaLimitSet`. -/
theorem mem_omegaLimitSet_iff_frequently {f : X → X} {x y : X} :
    y ∈ omegaLimitSet f x ↔ ∀ U ∈ 𝓝 y, ∃ᶠ n in Filter.atTop, f^[n] x ∈ U := by
  rw [omegaLimitSet_def, mem_omegaLimit_singleton_iff_mapClusterPt]
  simp_rw [mapClusterPt_iff_frequently]

/-- Open-neighborhood characterization of `omegaLimitSet`. -/
theorem mem_omegaLimitSet_iff_isOpen {f : X → X} {x y : X} :
    y ∈ omegaLimitSet f x ↔ ∀ U : Set X, IsOpen U → y ∈ U → ∀ N : ℕ, ∃ n ≥ N, f^[n] x ∈ U := by
  rw [mem_omegaLimitSet_iff_frequently]
  simp_rw [Filter.frequently_atTop]
  refine ⟨fun h U hUo hyU N ↦ h U (hUo.mem_nhds hyU) N, fun h U hU N ↦ ?_⟩
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hyV⟩
  rcases h V hVo hyV N with ⟨n, hnN, hfn⟩
  exact ⟨n, hnN, hVU hfn⟩

/-- Under a continuous map $f : X \to X$, $\omega_f(x)$ is forward invariant. -/
theorem mapsTo_omegaLimitSet {f : X → X} (hf : Continuous f) (x : X) :
    MapsTo f (omegaLimitSet f x) (omegaLimitSet f x) := by
  intro y hy
  rw [mem_omegaLimitSet_iff_frequently] at hy ⊢
  simp_rw [Filter.frequently_atTop] at hy ⊢
  intro U hU N
  rcases hy (f ⁻¹' U) (hf.continuousAt hU) N with ⟨n, hnN, hfn⟩
  exact ⟨n + 1, by omega, by rwa [Function.iterate_succ_apply']⟩

/-- For a homeomorphism $f : X \simeqₜ X$, every $\omega$-limit set is strictly invariant:
$f(\omega_f(x)) = \omega_f(x)$. -/
theorem image_omegaLimitSet_eq (f : X ≃ₜ X) (x : X) :
    f '' omegaLimitSet f x = omegaLimitSet f x := by
  refine Subset.antisymm (image_subset_iff.mpr (mapsTo_omegaLimitSet f.continuous x)) ?_
  intro y hy
  refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
  rw [mem_omegaLimitSet_iff_isOpen] at hy ⊢
  intro V hVo hfsy N
  rcases hy (f.symm ⁻¹' V) (f.symm.continuous.isOpen_preimage V hVo)
    (by simpa using hfsy) (N + 1) with ⟨n, hn, hfn⟩
  refine ⟨n - 1, by omega, ?_⟩
  rw [mem_preimage] at hfn
  have heq : f.symm (f^[n] x) = f^[n - 1] x := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Function.iterate_succ_apply']
    exact f.symm_apply_apply _
  rwa [← heq]

/-- Sequential characterization of `omegaLimitSet` in first-countable spaces. -/
theorem mem_omegaLimitSet_iff_tendsto [FirstCountableTopology X] {f : X → X} {x y : X} :
    y ∈ omegaLimitSet f x ↔
      ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ i, 1 ≤ k i) ∧
        Tendsto (fun i ↦ f^[k i] x) Filter.atTop (𝓝 y) := by
  constructor
  · intro hy
    rcases Filter.exists_antitone_basis (𝓝 y) with ⟨U, hUbasis⟩
    have hstep : ∀ (m i : ℕ), ∃ n : ℕ, m ≤ n ∧ 1 ≤ n ∧ f^[n] x ∈ U i := by
      intro m i
      have hfreq := mem_omegaLimitSet_iff_frequently.mp hy (U i) (hUbasis.mem i)
      rcases hfreq.forall_exists_of_atTop (max m 1) with ⟨n, hn, hfn⟩
      exact ⟨n, le_trans (le_max_left m 1) hn, le_trans (le_max_right m 1) hn, hfn⟩
    let k : ℕ → ℕ := Nat.rec (Classical.choose (hstep 1 0))
      (fun i ki ↦ Classical.choose (hstep (ki + 1) (i + 1)))
    have hk_spec : ∀ i, 1 ≤ k i ∧ f^[k i] x ∈ U i := by
      intro i
      induction i with
      | zero => exact ⟨(Classical.choose_spec (hstep 1 0)).2.1,
          (Classical.choose_spec (hstep 1 0)).2.2⟩
      | succ i _ =>
        have h := Classical.choose_spec (hstep (k i + 1) (i + 1))
        exact ⟨h.2.1, h.2.2⟩
    have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun i ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hstep (k i + 1) (i + 1))).1
    refine ⟨k, hk_mono, fun i ↦ (hk_spec i).1, ?_⟩
    exact hUbasis.toHasBasis.tendsto_right_iff.mpr fun i _ ↦
      Filter.eventually_atTop.mpr ⟨i, fun j hij ↦ hUbasis.antitone hij (hk_spec j).2⟩
  · rintro ⟨k, hk_mono, _, hk_tend⟩
    rw [mem_omegaLimitSet_iff_frequently]
    intro U hU
    rw [Filter.frequently_atTop]
    intro N
    rcases (hk_tend.eventually hU).exists_forall_of_atTop with ⟨I, hI⟩
    exact ⟨k (max I N), le_trans (le_max_right I N) (hk_mono.id_le _),
      hI (max I N) (le_max_left I N)⟩

/-- A point is recurrent for $f$ if and only if it belongs to its own $\omega$-limit set. -/
theorem isRecurrentPt_iff_mem_omegaLimitSet {f : X → X} {x : X} :
    Dynamics.IsRecurrentPt f x ↔ x ∈ omegaLimitSet f x :=
  Iff.rfl

/-- The $\alpha$-limit set $\alpha_f(x) = \omega_{f^{-1}}(x)$ of a homeomorphism
$f : X \simeqₜ X$. -/
def alphaLimitSet (f : X ≃ₜ X) (x : X) : Set X :=
  omegaLimitSet f.symm x

/-- Definitional unfolding of `alphaLimitSet`. -/
lemma alphaLimitSet_def (f : X ≃ₜ X) (x : X) :
    alphaLimitSet f x = omegaLimitSet f.symm x :=
  rfl

/-- `alphaLimitSet f.symm x` equals `omegaLimitSet f x`. -/
@[simp]
lemma alphaLimitSet_symm (f : X ≃ₜ X) (x : X) :
    alphaLimitSet f.symm x = omegaLimitSet f x :=
  rfl

/-- Every $\alpha$-limit set is closed. -/
theorem isClosed_alphaLimitSet (f : X ≃ₜ X) (x : X) : IsClosed (alphaLimitSet f x) :=
  isClosed_omegaLimitSet f.symm x

/-- In a compact space, every $\alpha$-limit set is nonempty. -/
theorem nonempty_alphaLimitSet [CompactSpace X] (f : X ≃ₜ X) (x : X) :
    (alphaLimitSet f x).Nonempty :=
  nonempty_omegaLimitSet f.symm x

/-- For a homeomorphism $f : X \simeqₜ X$, every $\alpha$-limit set is strictly invariant under
$f$: $f(\alpha_f(x)) = \alpha_f(x)$. -/
theorem image_alphaLimitSet_eq (f : X ≃ₜ X) (x : X) :
    f '' alphaLimitSet f x = alphaLimitSet f x := by
  have hsymm := image_omegaLimitSet_eq f.symm x
  change f.symm '' alphaLimitSet f x = alphaLimitSet f x at hsymm
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases hsymm.symm ▸ hz with ⟨w, hw, hwz⟩
    simpa [← hwz] using hw
  · intro hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    rw [← hsymm]
    exact mem_image_of_mem f.symm hy

/-- Filter-frequent characterization of `alphaLimitSet`. -/
theorem mem_alphaLimitSet_iff_frequently {f : X ≃ₜ X} {x y : X} :
    y ∈ alphaLimitSet f x ↔ ∀ U ∈ 𝓝 y, ∃ᶠ n in Filter.atTop, f.symm^[n] x ∈ U :=
  mem_omegaLimitSet_iff_frequently

/-- Sequential characterization of `alphaLimitSet` in first-countable spaces. -/
theorem mem_alphaLimitSet_iff_tendsto [FirstCountableTopology X] {f : X ≃ₜ X} {x y : X} :
    y ∈ alphaLimitSet f x ↔
      ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ i, 1 ≤ k i) ∧
        Tendsto (fun i ↦ f.symm^[k i] x) Filter.atTop (𝓝 y) :=
  mem_omegaLimitSet_iff_tendsto

end LimitSets

section WandersAndChains

variable [TopologicalSpace X]

/-- The wandering relation $y \in \mathcal{N}f(x)$: for all open neighborhoods $U$ of $x$ and
$V$ of $y$, there exist $z \in U$ and $k \ge 1$ with $f^{[k]}(z) \in V$. -/
def WandersTo (f : X → X) (x y : X) : Prop :=
  ∀ U V : Set X, IsOpen U → x ∈ U → IsOpen V → y ∈ V →
    ∃ z ∈ U, ∃ k : ℕ, 1 ≤ k ∧ f^[k] z ∈ V

/-- Definitional unfolding of `WandersTo`. -/
lemma wandersTo_def (f : X → X) (x y : X) :
    WandersTo f x y =
      (∀ U V : Set X, IsOpen U → x ∈ U → IsOpen V → y ∈ V →
        ∃ z ∈ U, ∃ k : ℕ, 1 ≤ k ∧ f^[k] z ∈ V) :=
  rfl

/-- Simp characterization of `WandersTo`. -/
@[simp, grind =]
lemma wandersTo_iff {f : X → X} {x y : X} :
    WandersTo f x y ↔
      ∀ U V : Set X, IsOpen U → x ∈ U → IsOpen V → y ∈ V →
        ∃ z ∈ U, ∃ k : ℕ, 1 ≤ k ∧ f^[k] z ∈ V :=
  Iff.rfl

/-- Neighborhood-filter characterization of `WandersTo`. -/
theorem wandersTo_iff_nhds {f : X → X} {x y : X} :
    WandersTo f x y ↔
      ∀ U ∈ 𝓝 x, ∀ V ∈ 𝓝 y, ∃ z ∈ U, ∃ k : ℕ, 1 ≤ k ∧ f^[k] z ∈ V := by
  refine ⟨fun h U hU V hV ↦ ?_, fun h U V hUo hxU hVo hyV ↦
    h U (hUo.mem_nhds hxU) V (hVo.mem_nhds hyV)⟩
  rcases mem_nhds_iff.mp hU with ⟨U', hU'U, hU'o, hxU'⟩
  rcases mem_nhds_iff.mp hV with ⟨V', hV'V, hV'o, hyV'⟩
  rcases h U' V' hU'o hxU' hV'o hyV' with ⟨z, hzU', k, hk, hfk⟩
  exact ⟨z, hU'U hzU', k, hk, hV'V hfk⟩

/-- Reflexivity of `WandersTo` characterizes `Dynamics.nonwanderingSet`. -/
theorem wandersTo_self_iff_mem_nonwanderingSet {f : X → X} {x : X} :
    WandersTo f x x ↔ x ∈ Dynamics.nonwanderingSet f := by
  rw [Dynamics.mem_nonwanderingSet_iff, Dynamics.isNonwanderingPt_iff_isOpen]
  constructor
  · intro h U hUo hxU
    rcases h U U hUo hxU hUo hxU with ⟨z, hzU, k, hk, hfk⟩
    exact ⟨k, hk, z, hzU, hfk⟩
  · intro h U V hUo hxU hVo hyV
    rcases h (U ∩ V) (hUo.inter hVo) ⟨hxU, hyV⟩ with ⟨k, hk, z, ⟨hzU, _⟩, _, hfkV⟩
    exact ⟨z, hzU, k, hk, hfkV⟩

/-- For each $x \in X$, $\mathcal{N}f(x) = \{y \mid \mathrm{WandersTo}\,f\,x\,y\}$ is closed. -/
theorem isClosed_wandersTo_left (f : X → X) (x : X) :
    IsClosed {y : X | WandersTo f x y} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  rw [mem_compl_iff, mem_ofPred_eq, wandersTo_iff] at hy
  push Not at hy
  rcases hy with ⟨U, V, hUo, hxU, hVo, hyV, hdisj⟩
  refine ⟨V, fun w hwV hwW ↦ ?_, hVo, hyV⟩
  rcases hwW U V hUo hxU hVo hwV with ⟨z, hzU, k, hk, hfk⟩
  exact hdisj z hzU k hk hfk

/-- Symmetry of `WandersTo` under a homeomorphism $f : X \simeqₜ X$. -/
theorem wandersTo_symm_iff (f : X ≃ₜ X) (x y : X) :
    WandersTo f x y ↔ WandersTo f.symm y x := by
  suffices hdir : ∀ (g : X ≃ₜ X) (a b : X), WandersTo g a b → WandersTo g.symm b a from
    ⟨hdir f x y, hdir f.symm y x⟩
  intro g a b h V U hVo hbV hUo haU
  rcases h U V hUo haU hVo hbV with ⟨z, hzU, k, hk, hfk⟩
  exact ⟨g^[k] z, hfk, k, hk, by rwa [homeomorph_symm_iterate_iterate]⟩

/-- Symmetry of nonwandering points under a homeomorphism $f : X \simeqₜ X$. -/
theorem isNonwanderingPt_symm_iff (f : X ≃ₜ X) (x : X) :
    Dynamics.IsNonwanderingPt f.symm x ↔ Dynamics.IsNonwanderingPt f x := by
  change x ∈ Dynamics.nonwanderingSet f.symm ↔ x ∈ Dynamics.nonwanderingSet f
  rw [← wandersTo_self_iff_mem_nonwanderingSet, ← wandersTo_symm_iff f,
    wandersTo_self_iff_mem_nonwanderingSet]

/-- Topological Conley chain relation $y \in \mathcal{C}f(x)$ defined using neighborhoods of the
diagonal $E \in \mathcal{N}^s(\Delta_X)$. -/
def ChainReaches (f : X → X) (x y : X) : Prop :=
  ∀ E ∈ 𝓝ˢ (Set.diagonal X), ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
    s 0 = x ∧ s (Fin.last n) = y ∧ ∀ i : Fin n, (f (s i.castSucc), s i.succ) ∈ E

/-- Definitional unfolding of `ChainReaches`. -/
lemma chainReaches_def (f : X → X) (x y : X) :
    ChainReaches f x y =
      (∀ E ∈ 𝓝ˢ (Set.diagonal X), ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
        s 0 = x ∧ s (Fin.last n) = y ∧ ∀ i : Fin n, (f (s i.castSucc), s i.succ) ∈ E) :=
  rfl

/-- Simp characterization of `ChainReaches`. -/
@[simp, grind =]
lemma chainReaches_iff {f : X → X} {x y : X} :
    ChainReaches f x y ↔
      ∀ E ∈ 𝓝ˢ (Set.diagonal X), ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
        s 0 = x ∧ s (Fin.last n) = y ∧ ∀ i : Fin n, (f (s i.castSucc), s i.succ) ∈ E :=
  Iff.rfl

/-- Metric $\varepsilon$-chain characterization of `ChainReaches` on a compact metric space. -/
theorem chainReaches_iff_metric {Y : Type*} [MetricSpace Y] [CompactSpace Y] (f : Y → Y)
    (x y : Y) :
    ChainReaches f x y ↔
      ∀ ε > 0, ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → Y,
        s 0 = x ∧ s (Fin.last n) = y ∧ ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε := by
  simp_rw [chainReaches_iff, nhdsSet_diagonal_eq_uniformity]
  constructor
  · intro h ε hε
    exact h {p : Y × Y | dist p.1 p.2 < ε} (Metric.dist_mem_uniformity hε)
  · intro h E hE
    rcases Metric.mem_uniformity_dist.mp hE with ⟨ε, hε, hεE⟩
    rcases h ε hε with ⟨n, hn, s, hs0, hsn, hsstep⟩
    exact ⟨n, hn, s, hs0, hsn, fun i ↦ hεE (hsstep i)⟩

/-- Transitivity of `ChainReaches`. -/
theorem chainReaches_trans {f : X → X} {x y z : X} (hxy : ChainReaches f x y)
    (hyz : ChainReaches f y z) : ChainReaches f x z := by
  intro E hE
  rcases hxy E hE with ⟨n₁, hn₁, s₁, hs₁0, hs₁n, hs₁step⟩
  rcases hyz E hE with ⟨n₂, hn₂, s₂, hs₂0, hs₂n, hs₂step⟩
  let s : Fin (n₁ + n₂ + 1) → X := fun j ↦
    if h : j.1 ≤ n₁ then s₁ ⟨j.1, Nat.lt_succ_of_le h⟩ else s₂ ⟨j.1 - n₁, by omega⟩
  refine ⟨n₁ + n₂, by omega, s, ?_, ?_, fun i ↦ ?_⟩
  · simp [s, hs₁0]
  · simp only [s, Fin.val_last, dite_eq_right (by omega : ¬ n₁ + n₂ ≤ n₁)]
    convert hs₂n using 2; ext; simp
  · by_cases hi : i.1 < n₁
    · have hc : s i.castSucc = s₁ ⟨i.1, by omega⟩ := by
        simp only [s, Fin.val_castSucc]; exact dite_eq_left (Nat.le_of_lt hi)
      have hs : s i.succ = s₁ ⟨i.1 + 1, by omega⟩ := by
        simp only [s, Fin.val_succ]; exact dite_eq_left hi
      rw [hc, hs]; exact hs₁step ⟨i.1, hi⟩
    · have hc : s i.castSucc = s₂ ⟨i.1 - n₁, by omega⟩ := by
        by_cases heq : i.1 = n₁
        · have h1 : (⟨i.1, Nat.lt_succ_of_le (by omega)⟩ : Fin (n₁ + 1)) = Fin.last n₁ :=
            Fin.ext (by simp [heq])
          have h2 : (⟨i.1 - n₁, by omega⟩ : Fin (n₂ + 1)) = 0 := Fin.ext (by simp; omega)
          simp only [s, Fin.val_castSucc, dite_eq_left (by omega : i.1 ≤ n₁), h1, hs₁n, h2, hs₂0]
        · simp only [s, Fin.val_castSucc]; exact dite_eq_right (by omega)
      have hs : s i.succ = s₂ ⟨i.1 - n₁ + 1, by omega⟩ := by
        simp only [s, Fin.val_succ, dite_eq_right (by omega : ¬ i.1 + 1 ≤ n₁)]
        congr 1; ext; dsimp; omega
      rw [hc, hs]; exact hs₂step ⟨i.1 - n₁, by omega⟩

/-- Symmetry of `ChainReaches` under a homeomorphism $f : X \simeqₜ X$. -/
theorem chainReaches_symm_iff (f : X ≃ₜ X) (x y : X) :
    ChainReaches f x y ↔ ChainReaches f.symm y x := by
  suffices hdir : ∀ (g : X ≃ₜ X) (a b : X), ChainReaches g a b → ChainReaches g.symm b a from
    ⟨hdir f x y, hdir f.symm y x⟩
  intro g a b hab E hE
  let h : X × X → X × X := fun p ↦ (g.symm p.2, g.symm p.1)
  have hcont : Continuous h :=
    (g.symm.continuous.comp continuous_snd).prodMk (g.symm.continuous.comp continuous_fst)
  have hF : h ⁻¹' E ∈ 𝓝ˢ (Set.diagonal X) := by
    rcases mem_nhdsSet_iff_exists.mp hE with ⟨U, hUo, hdiagU, hUE⟩
    refine mem_nhdsSet_iff_exists.mpr ⟨h ⁻¹' U, hUo.preimage hcont, fun p hp ↦ ?_,
      preimage_mono hUE⟩
    rcases p with ⟨x₁, x₂⟩
    simp only [Set.mem_diagonal_iff] at hp
    subst hp
    exact hdiagU (Set.mem_diagonal _)
  rcases hab (h ⁻¹' E) hF with ⟨n, hn, s, hs0, hsn, hsstep⟩
  let t : Fin (n + 1) → X := fun j ↦ s j.rev
  refine ⟨n, hn, t, ?_, ?_, fun i ↦ ?_⟩
  · simp [t, Fin.rev_zero, hsn]
  · simp [t, Fin.rev_last, hs0]
  · let k : Fin n := ⟨n - 1 - i.1, by omega⟩
    have h1 : i.castSucc.rev = k.succ := by ext; simp [Fin.val_rev, k]; omega
    have h2 : i.succ.rev = k.castSucc := by ext; simp [Fin.val_rev, k]; omega
    have hstep := hsstep k
    simp only [mem_preimage, h, g.symm_apply_apply] at hstep
    simpa only [t, h1, h2] using hstep

/-- On a compact uniform space, `ChainReaches f x x` agrees with `Dynamics.chainRecurrentSet f`. -/
theorem chainReaches_self_iff_mem_chainRecurrentSet {Y : Type*} [UniformSpace Y] [CompactSpace Y]
    (f : Y → Y) (x : Y) : ChainReaches f x x ↔ x ∈ Dynamics.chainRecurrentSet f := by
  rw [chainReaches_iff, nhdsSet_diagonal_eq_uniformity, Dynamics.mem_chainRecurrentSet_iff,
    Dynamics.isChainRecurrentPt_iff]

/-- Symmetry of chain-recurrent points under a homeomorphism on a compact uniform space. -/
theorem isChainRecurrentPt_symm_iff {Y : Type*} [UniformSpace Y] [CompactSpace Y] (f : Y ≃ₜ Y)
    (x : Y) : Dynamics.IsChainRecurrentPt f.symm x ↔ Dynamics.IsChainRecurrentPt f x := by
  change x ∈ Dynamics.chainRecurrentSet f.symm ↔ x ∈ Dynamics.chainRecurrentSet f
  rw [← chainReaches_self_iff_mem_chainRecurrentSet, ← chainReaches_symm_iff f,
    chainReaches_self_iff_mem_chainRecurrentSet]

/-- Every point of the positive-time forward orbit $\mathcal{O}_f(x)$ lies in $\mathcal{N}f(x)$. -/
theorem orbit_subset_wandersTo (f : X → X) (x : X) :
    orbit f x ⊆ {y | WandersTo f x y} := by
  rintro y ⟨k, hk, rfl⟩ U V _ hxU _ hyV
  exact ⟨x, hxU, k, hk, hyV⟩

/-- Every $\omega$-limit point $\omega_f(x)$ lies in $\mathcal{N}f(x)$. -/
theorem omegaLimitSet_subset_wandersTo (f : X → X) (x : X) :
    omegaLimitSet f x ⊆ {y | WandersTo f x y} := by
  intro y hy U V _ hxU hVo hyV
  rcases mem_omegaLimitSet_iff_isOpen.mp hy V hVo hyV 1 with ⟨k, hk, hfk⟩
  exact ⟨x, hxU, k, hk, hfk⟩

/-- In a Hausdorff space, for continuous $f$, $y \in \mathcal{N}f(x)$ implies
$y \in \mathcal{C}f(x)$. -/
theorem wandersTo_subset_chainReaches [T2Space X] {f : X → X} (hf : Continuous f) (x : X) :
    {y | WandersTo f x y} ⊆ {y | ChainReaches f x y} := by
  intro y hy E hE
  by_cases hxy : (f x, y) ∈ E
  · refine ⟨1, le_rfl, ![x, y], rfl, rfl, fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0]; exact hxy
  · have hne : f x ≠ y := fun heq ↦ hxy (heq ▸ subset_of_mem_nhdsSet hE (Set.mem_diagonal (f x)))
    rcases t2_separation hne with ⟨W₁, W₂, hW₁o, hW₂o, hfxW₁, hyW₂, hdisj⟩
    have hEfx : (fun w ↦ (f x, f w)) ⁻¹' E ∈ 𝓝 x :=
      (continuous_const.prodMk hf).continuousAt.preimage_mem_nhds
        (nhds_le_nhdsSet (Set.mem_diagonal (f x)) hE)
    have hEy : (fun w ↦ (w, y)) ⁻¹' E ∈ 𝓝 y :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (nhds_le_nhdsSet (Set.mem_diagonal y) hE)
    rcases mem_nhds_iff.mp (inter_mem hEfx (hf.continuousAt (hW₁o.mem_nhds hfxW₁))) with
      ⟨U, hU_sub, hUo, hxU⟩
    rcases mem_nhds_iff.mp (inter_mem hEy (hW₂o.mem_nhds hyW₂)) with ⟨V, hV_sub, hVo, hyV⟩
    rcases hy U V hUo hxU hVo hyV with ⟨z, hzU, k, hk1, hfkV⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk_eq : k = 1 := by omega
      subst hk_eq
      exact hdisj.notMem_of_mem_left (hU_sub hzU).2 (hV_sub hfkV).2
    let s : Fin (k + 1) → X := fun j ↦
      if j = 0 then x else if j = Fin.last k then y else f^[j.1] z
    have hne0 : (Fin.last k : Fin (k + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_zero] at this; omega
    refine ⟨k, hk1, s, by simp [s], by simp [s, hne0], fun i ↦ ?_⟩
    by_cases hi0 : i.1 = 0
    · have hcast0 : i.castSucc = 0 := Fin.ext hi0
      have hsucc_nelast : i.succ ≠ Fin.last k := by
        intro h; have := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_last] at this; omega
      rw [hcast0, show s 0 = x by simp [s],
        show s i.succ = f^[i.1 + 1] z by
          simp only [s, ite_eq_right (Fin.succ_ne_zero i), ite_eq_right hsucc_nelast, Fin.val_succ],
        hi0, zero_add, Function.iterate_one]
      exact (hU_sub hzU).1
    · have hcast_ne0 : i.castSucc ≠ 0 := fun h ↦
        hi0 (by simpa only [Fin.val_castSucc, Fin.val_zero] using congrArg Fin.val h)
      have hcast_nelast : i.castSucc ≠ Fin.last k := fun h ↦ by
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        exact Nat.ne_of_lt i.2 hv
      have hcast_eq : s i.castSucc = f^[i.1] z := by
        simp only [s, ite_eq_right hcast_ne0, ite_eq_right hcast_nelast, Fin.val_castSucc]
      by_cases hilast : i.1 + 1 = k
      · have hsucc_last : i.succ = Fin.last k := Fin.ext hilast
        rw [hcast_eq, hsucc_last, show s (Fin.last k) = y by simp [s, hne0],
          ← Function.iterate_succ_apply' f i.1 z, show i.1.succ = k by omega]
        exact (hV_sub hfkV).1
      · have hsucc_nelast : i.succ ≠ Fin.last k := fun h ↦
          hilast (by simpa only [Fin.val_succ, Fin.val_last] using congrArg Fin.val h)
        have hsucc_eq : s i.succ = f^[i.1 + 1] z := by
          simp only [s, ite_eq_right (Fin.succ_ne_zero i), ite_eq_right hsucc_nelast, Fin.val_succ]
        rw [hcast_eq, hsucc_eq, ← Function.iterate_succ_apply' f i.1 z]
        exact subset_of_mem_nhdsSet hE (Set.mem_diagonal _)

/-- Set of transitive points $\mathrm{Trans}_f = \{x \in X \mid \omega_f(x) = X\}$. -/
def transitivePts (f : X → X) : Set X :=
  {x : X | omegaLimitSet f x = Set.univ}

/-- Definitional unfolding of `transitivePts`. -/
lemma transitivePts_def (f : X → X) :
    transitivePts f = {x : X | omegaLimitSet f x = Set.univ} :=
  rfl

/-- Membership characterization for `transitivePts`. -/
@[simp, grind =]
lemma mem_transitivePts_iff {f : X → X} {x : X} :
    x ∈ transitivePts f ↔ omegaLimitSet f x = Set.univ :=
  Iff.rfl

omit [TopologicalSpace X] in
private lemma mapsTo_restrict_iterate_val {f : X → X} {S : Set X} (hS : MapsTo f S S)
    (n : ℕ) (x : S) : ((hS.restrict f S S)^[n] x : X) = f^[n] x.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', MapsTo.val_restrict_apply, ih]

/-- A recurrent point $x \in \mathrm{Rec}(f)$ for continuous $f$ is transitive for the
restriction $f|_{\omega_f(x)}$ on $\omega_f(x)$. -/
theorem isRecurrentPt_restrict_omegaLimitSet {f : X → X} (hf : Continuous f) {x : X}
    (hx : x ∈ Dynamics.recurrentSet f) :
    (⟨x, hx⟩ : omegaLimitSet f x) ∈
      transitivePts ((mapsTo_omegaLimitSet hf x).restrict f (omegaLimitSet f x)
        (omegaLimitSet f x)) := by
  rw [mem_transitivePts_iff, eq_univ_iff_forall]
  rintro ⟨y, hy⟩
  rw [mem_omegaLimitSet_iff_frequently]
  intro W hW
  rw [nhds_induced, Filter.mem_comap] at hW
  rcases hW with ⟨U, hU, hUW⟩
  refine (mem_omegaLimitSet_iff_frequently.mp hy U hU).mono fun n hn ↦ hUW ?_
  simpa only [mem_preimage, mapsTo_restrict_iterate_val (mapsTo_omegaLimitSet hf x) n ⟨x, hx⟩]
    using hn

end WandersAndChains

end DynamicalRelations

end Papers.arxiv_2606_01499
