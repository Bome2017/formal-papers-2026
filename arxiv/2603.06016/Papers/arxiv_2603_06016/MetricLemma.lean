module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg N. German, "On the spectrum of
   Diophantine exponents of lattices", arXiv:2603.06016, https://arxiv.org/abs/2603.06016.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2603_06016.Exponents

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.Floor

/-!
# Main Metric Lemma for Complement Lattices

For fixed $\mathbf{v}_1, \mathbf{v}_2 \in \mathbb{R}^d$ ($d \ge 3$) with positive coordinates and a
product box $\mathbf{B} \subseteq (\mathbb{R}^d)^{d-2}$ on which $(\mathbf{v}_1, \mathbf{v}_2,
\mathbf{e}_1, \dots, \mathbf{e}_{d-2})$ is linearly independent, this module formalizes
$\Lambda_{\mathbf{E}} = \mathbb{Z}\mathbf{e}_1 + \dots + \mathbb{Z}\mathbf{e}_{d-2} +
\mathbb{Z}\mathbf{v}_1 + \mathbb{Z}\mathbf{v}_2$ and proves under standard Lean axioms that for
every $\varepsilon > 0$ and Lebesgue-almost every $\mathbf{E} \in \mathbf{B}$, there exists $c > 0$
with $\Pi(\mathbf{x}) > c / \log^{1+\varepsilon}(1 + \|\mathbf{x}\|)$ outside
$\mathbb{Z}\mathbf{v}_1 + \mathbb{Z}\mathbf{v}_2$, on both cube models, together with an explicit
$d = 3$ counterexample refuting a uniform constant $c(\varepsilon) > 0$.

## Main declarations

* `Papers.arxiv_2603_06016.absShellCube`, `absShellProductCube`, `unitCube`, `unitProductCube`,
  `basisFamily`, `complementLattice`: cube models and complement lattice $\Lambda_{\mathbf{E}}$.
* `Papers.arxiv_2603_06016.ae_exists_pos_const_coordGeomMean_gt_unitProductCube`,
  `ae_exists_pos_const_coordGeomMean_gt_absShellProductCube`: repaired main metric lemma.
* `Papers.arxiv_2603_06016.not_exists_uniform_const_ae_unitProductCube`,
  `not_exists_uniform_const_ae_absShellProductCube`: $d = 3$ counterexamples to uniform $c > 0$.

## Source correspondence

* Section 6, Lemma 6, lines
  711--1062 of Oleg N. German, `arXiv:2603.06016v1`.

## Formalization Notes

* Line 728 of `arXiv:2603.06016v1` places $c = c(\varepsilon) > 0$ before "for almost every
  $\mathbf{E} \in \mathbf{B}$"; Borel--Cantelli yields $c(\mathbf{E}, \varepsilon) > 0$, and
  uniform $c > 0$ is refuted in $d = 3$ below.
* Line 716 writes $b_{i,j} \le |x_j| \le b_{i,j} + 1$ while lines 718, 946, 966, and 991 treat
  each factor as $[b_{i,j}, b_{i,j} + 1]$; both models are proved below.
* Line 859 writes $|\tau_i| \le \sigma + \tau + 2$ instead of $-(d - 2)(\sigma + \tau + 2) \le
  \tau_i \le \sigma + \tau + 2$, and line 1002 writes $\bigcap_{j=2}^d \mathcal{R}^j$ instead of
  $\bigcup_{j=2}^d \mathcal{R}^j$; both leave the volume convergence proof unaffected.
-/

@[expose] public section

open Filter Function MeasureTheory Measure Set
open scoped Topology ENNReal

namespace Papers.arxiv_2603_06016

/-! ### Cubes and the complement lattice -/
/-- Shell box $\{\mathbf{x} \in \mathbb{R}^d \mid \forall j,\, b_j \le |x_j| \le b_j + 1\}$. -/
def absShellCube {d : ℕ} (b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | ∀ j : Fin d, b j ≤ |x j| ∧ |x j| ≤ b j + 1}
theorem absShellCube_def {d : ℕ} (b : Fin d → ℝ) :
    absShellCube b = {x : Fin d → ℝ | ∀ j : Fin d, b j ≤ |x j| ∧ |x j| ≤ b j + 1} := rfl
@[simp, grind =] theorem mem_absShellCube {d : ℕ} {b x : Fin d → ℝ} :
    x ∈ absShellCube b ↔ ∀ j : Fin d, b j ≤ |x j| ∧ |x j| ≤ b j + 1 := Iff.rfl
/-- The $(d - 2)$-fold product of absolute-value shell boxes in $(\mathbb{R}^d)^{d-2}$. -/
def absShellProductCube {d : ℕ} (b : Fin (d - 2) → Fin d → ℝ) : Set (Fin (d - 2) → Fin d → ℝ) :=
  {E | ∀ i : Fin (d - 2), E i ∈ absShellCube (b i)}
theorem absShellProductCube_def {d : ℕ} (b : Fin (d - 2) → Fin d → ℝ) :
    absShellProductCube b = {E | ∀ i : Fin (d - 2), E i ∈ absShellCube (b i)} := rfl
@[simp, grind =] theorem mem_absShellProductCube {d : ℕ} {b E : Fin (d - 2) → Fin d → ℝ} :
    E ∈ absShellProductCube b ↔ ∀ i : Fin (d - 2), E i ∈ absShellCube (b i) := Iff.rfl
/-- Unit cube $\{\mathbf{x} \in \mathbb{R}^d \mid \forall j,\, b_j \le x_j \le b_j + 1\}$. -/
def unitCube {d : ℕ} (b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | ∀ j : Fin d, b j ≤ x j ∧ x j ≤ b j + 1}
theorem unitCube_def {d : ℕ} (b : Fin d → ℝ) :
    unitCube b = {x : Fin d → ℝ | ∀ j : Fin d, b j ≤ x j ∧ x j ≤ b j + 1} := rfl
@[simp, grind =] theorem mem_unitCube {d : ℕ} {b x : Fin d → ℝ} :
    x ∈ unitCube b ↔ ∀ j : Fin d, b j ≤ x j ∧ x j ≤ b j + 1 := Iff.rfl
/-- The $(d - 2)$-fold product of unit cubes in $(\mathbb{R}^d)^{d-2}$. -/
def unitProductCube {d : ℕ} (b : Fin (d - 2) → Fin d → ℝ) : Set (Fin (d - 2) → Fin d → ℝ) :=
  {E | ∀ i : Fin (d - 2), E i ∈ unitCube (b i)}
theorem unitProductCube_def {d : ℕ} (b : Fin (d - 2) → Fin d → ℝ) :
    unitProductCube b = {E | ∀ i : Fin (d - 2), E i ∈ unitCube (b i)} := rfl
@[simp, grind =] theorem mem_unitProductCube {d : ℕ} {b E : Fin (d - 2) → Fin d → ℝ} :
    E ∈ unitProductCube b ↔ ∀ i : Fin (d - 2), E i ∈ unitCube (b i) := Iff.rfl
theorem measurableSet_unitProductCube {d : ℕ} (b : Fin (d - 2) → Fin d → ℝ) :
    MeasurableSet (unitProductCube b) := by
  have heq : unitProductCube b =
      Set.univ.pi fun i : Fin (d - 2) ↦ Set.univ.pi fun j : Fin d ↦ Set.Icc (b i j) (b i j + 1) :=
    by ext E; simp [unitProductCube, unitCube, Pi.le_def, forall_and]
  exact heq ▸ MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ isClosed_Icc.measurableSet
theorem measurableSet_absShellProductCube {d : ℕ} (b : Fin (d - 2) → Fin d → ℝ) :
    MeasurableSet (absShellProductCube b) := by
  have heq : absShellProductCube b = Set.univ.pi fun i : Fin (d - 2) ↦
      Set.univ.pi fun j : Fin d ↦ abs ⁻¹' Set.Icc (b i j) (b i j + 1) := by
    ext E; simp [absShellProductCube, absShellCube]
  exact heq ▸ MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦
    isClosed_Icc.measurableSet.preimage continuous_abs.measurable
/-- Every unit cube in $\mathbb{R}^d$ has Lebesgue volume $1$. -/
theorem volume_unitCube {d : ℕ} (b : Fin d → ℝ) : MeasureTheory.volume (unitCube b) = 1 := by
  have heq : unitCube b = Set.univ.pi fun j : Fin d ↦ Set.Icc (b j) (b j + 1) := by
    ext x; simp [unitCube, Pi.le_def, forall_and]
  have h1 : ∀ j : Fin d, volume (Set.Icc (b j) (b j + 1)) = 1 := fun j ↦ by
    rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one]
  rw [heq, volume_pi_pi]; simp [h1]
/-- Every unit product cube in $(\mathbb{R}^d)^{d-2}$ has Lebesgue volume $1$. -/
theorem volume_unitProductCube {d : ℕ} (b : Fin (d - 2) → Fin d → ℝ) :
    MeasureTheory.volume (unitProductCube b) = 1 := by
  have heq : unitProductCube b = Set.univ.pi fun i : Fin (d - 2) ↦ unitCube (b i) := by
    ext E; simp [unitProductCube]
  rw [heq, volume_pi_pi]; simp [volume_unitCube]
theorem unitProductCube_subset_absShellProductCube {d : ℕ} {b : Fin (d - 2) → Fin d → ℝ}
    (hb : ∀ i j, 0 ≤ b i j) : unitProductCube b ⊆ absShellProductCube b :=
  fun E hE i j ↦ by simpa [abs_of_nonneg ((hb i j).trans (hE i j).1)] using hE i j
/-- When all lower corner coordinates $b_{i,j}$ are nonnegative, the absolute-value shell product
cube has positive Lebesgue measure. -/
theorem volume_absShellProductCube_pos {d : ℕ} {b : Fin (d - 2) → Fin d → ℝ}
    (hb : ∀ i j, 0 ≤ b i j) : 0 < MeasureTheory.volume (absShellProductCube b) :=
  (volume_unitProductCube b ▸ zero_lt_one).trans_le
    (measure_mono (unitProductCube_subset_absShellProductCube hb))
/-- The combined $d$-vector family $(\mathbf{v}_1, \mathbf{v}_2, \mathbf{e}_1, \dots,
\mathbf{e}_{d-2})$ in $\mathbb{R}^d$ for $d \ge 3$. -/
def basisFamily {d : ℕ} (hd : 3 ≤ d) (v₁ v₂ : Fin d → ℝ)
    (E : Fin (d - 2) → Fin d → ℝ) : Fin d → (Fin d → ℝ) :=
  fun k ↦ if k.val = 0 then v₁ else if k.val = 1 then v₂ else E ⟨k.val - 2, by omega⟩
theorem basisFamily_def {d : ℕ} (hd : 3 ≤ d) (v₁ v₂ : Fin d → ℝ)
    (E : Fin (d - 2) → Fin d → ℝ) (k : Fin d) : basisFamily hd v₁ v₂ E k =
      if k.val = 0 then v₁ else if k.val = 1 then v₂ else E ⟨k.val - 2, by omega⟩ := rfl
@[simp, grind =]
theorem basisFamily_zero {d : ℕ} (hd : 3 ≤ d) (v₁ v₂ : Fin d → ℝ) (E : Fin (d - 2) → Fin d → ℝ) :
    basisFamily hd v₁ v₂ E ⟨0, by omega⟩ = v₁ := by simp [basisFamily]
@[simp, grind =]
theorem basisFamily_one {d : ℕ} (hd : 3 ≤ d) (v₁ v₂ : Fin d → ℝ) (E : Fin (d - 2) → Fin d → ℝ) :
    basisFamily hd v₁ v₂ E ⟨1, by omega⟩ = v₂ := by simp [basisFamily]
@[simp, grind =]
theorem basisFamily_add_two {d : ℕ} (hd : 3 ≤ d) (v₁ v₂ : Fin d → ℝ)
    (E : Fin (d - 2) → Fin d → ℝ) (i : Fin (d - 2)) :
    basisFamily hd v₁ v₂ E ⟨i.val + 2, by omega⟩ = E i := by simp [basisFamily]
/-- The complement lattice
$\Lambda_{\mathbf{E}} = \mathbb{Z}\mathbf{e}_1 + \dots + \mathbb{Z}\mathbf{e}_{d-2} +
\mathbb{Z}\mathbf{v}_1 + \mathbb{Z}\mathbf{v}_2 \subseteq \mathbb{R}^d$. -/
def complementLattice {d : ℕ} (v₁ v₂ : Fin d → ℝ)
    (E : Fin (d - 2) → Fin d → ℝ) : Submodule ℤ (Fin d → ℝ) :=
  Submodule.span ℤ (Set.range E ∪ {v₁, v₂})
theorem complementLattice_def {d : ℕ} (v₁ v₂ : Fin d → ℝ) (E : Fin (d - 2) → Fin d → ℝ) :
    complementLattice v₁ v₂ E = Submodule.span ℤ (Set.range E ∪ {v₁, v₂}) := rfl
theorem range_basisFamily {d : ℕ} (hd : 3 ≤ d) (v₁ v₂ : Fin d → ℝ) (E : Fin (d - 2) → Fin d → ℝ) :
    Set.range (basisFamily hd v₁ v₂ E) = Set.range E ∪ {v₁, v₂} := by
  ext x; simp only [Set.mem_range, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
  · subst hk; by_cases hk0 : k.val = 0
    · right; left; simp [basisFamily, hk0]
    · by_cases hk1 : k.val = 1
      · right; right; simp [basisFamily, hk1]
      · left; exact ⟨⟨k.val - 2, by omega⟩, by simp [basisFamily, hk0, hk1]⟩
  · rintro (⟨i, rfl⟩ | rfl | rfl)
    · exact ⟨⟨i.val + 2, by omega⟩, basisFamily_add_two hd v₁ v₂ E i⟩
    · exact ⟨⟨0, by omega⟩, basisFamily_zero hd x v₂ E⟩
    · exact ⟨⟨1, by omega⟩, basisFamily_one hd v₁ x E⟩
private theorem exists_basis_complementLattice {d : ℕ} (hd : 3 ≤ d) {v₁ v₂ : Fin d → ℝ}
    {E : Fin (d - 2) → Fin d → ℝ} (hlindep : LinearIndependent ℝ (basisFamily hd v₁ v₂ E)) :
    ∃ b : Module.Basis (Fin d) ℝ (Fin d → ℝ),
      complementLattice v₁ v₂ E = Submodule.span ℤ (Set.range b) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hlindep (by simp), ?_⟩
  rw [complementLattice, ← range_basisFamily hd,
    coe_basisOfLinearIndependentOfCardEqFinrank hlindep (by simp)]
/-- When `basisFamily hd v₁ v₂ E` is $\mathbb{R}$-linearly independent, `complementLattice v₁ v₂ E`
is a discrete subgroup of $\mathbb{R}^d$. -/
theorem discreteTopology_complementLattice {d : ℕ} (hd : 3 ≤ d) {v₁ v₂ : Fin d → ℝ}
    {E : Fin (d - 2) → Fin d → ℝ} (hlindep : LinearIndependent ℝ (basisFamily hd v₁ v₂ E)) :
    DiscreteTopology (complementLattice v₁ v₂ E) := by
  obtain ⟨b, hb⟩ := exists_basis_complementLattice hd hlindep; rw [hb]; infer_instance
/-- When `basisFamily hd v₁ v₂ E` is $\mathbb{R}$-linearly independent, `complementLattice v₁ v₂ E`
is a full-rank $\mathbb{Z}$-lattice in $\mathbb{R}^d$. -/
theorem isZLattice_complementLattice {d : ℕ} (hd : 3 ≤ d) {v₁ v₂ : Fin d → ℝ}
    {E : Fin (d - 2) → Fin d → ℝ} (hlindep : LinearIndependent ℝ (basisFamily hd v₁ v₂ E))
    [DiscreteTopology (complementLattice v₁ v₂ E)] : IsZLattice ℝ (complementLattice v₁ v₂ E) := by
  obtain ⟨b, hb⟩ := exists_basis_complementLattice hd hlindep
  exact ⟨by rw [hb]; exact ZSpan.span_top b⟩
private theorem sum_basisFamily_eq {d : ℕ} (hd : 3 ≤ d) (v₁ v₂ : Fin d → ℝ)
    (E : Fin (d - 2) → Fin d → ℝ) {R : Type*} [Semiring R] [Module R (Fin d → ℝ)] (w : Fin d → R) :
    ∑ k : Fin d, w k • basisFamily hd v₁ v₂ E k = w ⟨0, by omega⟩ • v₁ + w ⟨1, by omega⟩ • v₂ +
      ∑ i : Fin (d - 2), w ⟨i.val + 2, by omega⟩ • E i := by
  obtain ⟨n₀, rfl⟩ : ∃ n₀ : ℕ, d = n₀ + 3 := ⟨d - 3, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  simp [basisFamily, Fin.succ]; rfl
theorem eq_zero_of_real_comb_eq_zero {d : ℕ} (hd : 3 ≤ d) {v₁ v₂ : Fin d → ℝ}
    {E : Fin (d - 2) → Fin d → ℝ} (hlindep : LinearIndependent ℝ (basisFamily hd v₁ v₂ E))
    {w₁ w₂ : ℝ} {wE : Fin (d - 2) → ℝ} (h : w₁ • v₁ + w₂ • v₂ + ∑ i : Fin (d - 2), wE i • E i = 0) :
    w₁ = 0 ∧ w₂ = 0 ∧ wE = 0 := by
  let p : Fin d → ℝ := fun k ↦
    if k.val = 0 then w₁ else if k.val = 1 then w₂ else wE ⟨k.val - 2, by omega⟩
  have hp : ∑ k : Fin d, p k • basisFamily hd v₁ v₂ E k = 0 := by
    rw [sum_basisFamily_eq hd]; simpa [p] using h
  have hall := Fintype.linearIndependent_iff.mp hlindep p hp
  exact ⟨by simpa [p] using hall ⟨0, by omega⟩, by simpa [p] using hall ⟨1, by omega⟩,
    funext fun i ↦ by simpa [p] using hall ⟨i.val + 2, by omega⟩⟩
theorem mem_complementLattice_iff {d : ℕ} (hd : 3 ≤ d) (v₁ v₂ : Fin d → ℝ)
    (E : Fin (d - 2) → Fin d → ℝ) (x : Fin d → ℝ) :
    x ∈ complementLattice v₁ v₂ E ↔ ∃ (z₁ z₂ : ℤ) (zE : Fin (d - 2) → ℤ),
      x = z₁ • v₁ + z₂ • v₂ + ∑ i : Fin (d - 2), zE i • E i := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [complementLattice, ← range_basisFamily hd, Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨z, rfl⟩ := hx
    exact ⟨z ⟨0, by omega⟩, z ⟨1, by omega⟩, fun i ↦ z ⟨i.val + 2, by omega⟩,
      sum_basisFamily_eq hd v₁ v₂ E z⟩
  · rintro ⟨z₁, z₂, zE, rfl⟩
    have hv₁m := Submodule.subset_span (R := ℤ)
      (Set.mem_union_right (Set.range E) (Set.mem_insert v₁ {v₂}))
    have hv₂m := Submodule.subset_span (R := ℤ)
      (Set.mem_union_right (Set.range E) (Set.mem_insert_of_mem v₁ (rfl : v₂ ∈ {v₂})))
    exact add_mem (add_mem (Submodule.smul_mem _ z₁ hv₁m) (Submodule.smul_mem _ z₂ hv₂m))
      (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ (zE i) (Submodule.subset_span (Set.mem_union_left _ ⟨i, rfl⟩)))
theorem int_comb_mem_span_pair_iff {d : ℕ} (hd : 3 ≤ d) {v₁ v₂ : Fin d → ℝ}
    {E : Fin (d - 2) → Fin d → ℝ} (hlindep : LinearIndependent ℝ (basisFamily hd v₁ v₂ E))
    (z₁ z₂ : ℤ) (zE : Fin (d - 2) → ℤ) : (z₁ • v₁ + z₂ • v₂ + ∑ i : Fin (d - 2), zE i • E i) ∈
      Submodule.span ℤ ({v₁, v₂} : Set (Fin d → ℝ)) ↔ zE = 0 := by
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
    have hsub : ((z₁ - a : ℤ) : ℝ) • v₁ + ((z₂ - b : ℤ) : ℝ) • v₂ +
        ∑ i : Fin (d - 2), (zE i : ℝ) • E i = 0 := by
      simp only [Int.cast_sub, sub_smul, Int.cast_smul_eq_zsmul]
      have h0 := sub_eq_zero.mpr hab.symm; abel_nf at h0 ⊢; exact h0
    have h3 := (eq_zero_of_real_comb_eq_zero hd hlindep hsub).2.2
    exact funext fun i ↦ Int.cast_eq_zero.mp (congrFun h3 i)
  · rintro rfl; simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact add_mem (Submodule.smul_mem _ z₁ (Submodule.subset_span (Set.mem_insert v₁ {v₂})))
      (Submodule.smul_mem _ z₂ (Submodule.subset_span (Set.mem_insert_of_mem v₁ (rfl : v₂ ∈ {v₂}))))

/-! ### Row decomposition and coordinate-slicing slab volume bounds -/
private theorem volume_row_sets {α : Type*} [Fintype α] {k : ℕ}
    (S : Fin k → Set (α → ℝ)) (hS : ∀ j : Fin k, MeasurableSet (S j)) :
    volume {E : α → Fin k → ℝ | ∀ j : Fin k, (fun i : α ↦ E i j) ∈ S j} =
      ∏ j : Fin k, volume (S j) := by
  induction k with
  | zero =>
    have h0 : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ : Fin 0 ↦ Set.univ by ext; simp,
        volume_pi_pi]; simp
    rw [show {E : α → Fin 0 → ℝ | ∀ j : Fin 0, (fun i : α ↦ E i j) ∈ S j} =
        Set.univ.pi fun _ : α ↦ (Set.univ : Set (Fin 0 → ℝ)) by ext; simp, volume_pi_pi]; simp [h0]
  | succ m ih =>
    let e₁ : (α → Fin (m + 1) → ℝ) → (α → ℝ × (Fin m → ℝ)) :=
      fun E i ↦ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0 (E i)
    have hmp : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin m → ℝ) α ∘ e₁)
        volume volume := (volume_measurePreserving_arrowProdEquivProdArrow ℝ (Fin m → ℝ) α).comp
      (volume_preserving_pi fun _ ↦ volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)
    let tailSet : Set (α → Fin m → ℝ) := {E' | ∀ j : Fin m, (fun i ↦ E' i j) ∈ S j.succ}
    have htail_meas : MeasurableSet tailSet := by
      have heq : tailSet = ⋂ j : Fin m, (fun E' : α → Fin m → ℝ ↦ fun i ↦ E' i j) ⁻¹' S j.succ :=
        by ext E'; simp [tailSet]
      exact heq ▸ MeasurableSet.iInter fun j ↦ (hS j.succ).preimage (by fun_prop)
    have hpre : (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin m → ℝ) α ∘ e₁) ⁻¹'
        (S 0 ×ˢ tailSet) = {E : α → Fin (m + 1) → ℝ | ∀ j, (fun i ↦ E i j) ∈ S j} := by
      ext E
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_prod, Set.mem_ofPred_eq,
        Fin.forall_fin_succ]
      rfl
    rw [← hpre, hmp.measure_preimage ((hS 0).prod htail_meas).nullMeasurableSet]
    change (volume.prod volume) (S 0 ×ˢ tailSet) = ∏ j : Fin (m + 1), volume (S j)
    rw [Measure.prod_prod, ih (fun j ↦ S j.succ) (fun j ↦ hS j.succ), Fin.prod_univ_succ]
private theorem volume_bounded_pi_le {m : ℕ} (J : Fin m → Set ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hJB : ∀ i, ∀ t ∈ J i, |t| ≤ B) : volume (Set.univ.pi J) ≤ ENNReal.ofReal ((2 * B) ^ m) := by
  rw [volume_pi_pi]
  calc (∏ j : Fin m, volume (J j))
      ≤ ∏ _j : Fin m, ENNReal.ofReal (2 * B) := Finset.prod_le_prod fun j _ ↦
          (measure_mono (t := Set.Icc (-B) B) fun t ht ↦ abs_le.mp (hJB j t ht)).trans_eq
            (by rw [Real.volume_Icc]; congr 1; ring)
    _ = ENNReal.ofReal ((2 * B) ^ m) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (by positivity)]
private theorem volume_real_affine_slab_le (c a r : ℝ) (ha : a ≠ 0) :
    volume {t : ℝ | |c + a * t| ≤ r} ≤ ENNReal.ofReal (2 * r / |a|) := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hsub : {t : ℝ | |c + a * t| ≤ r} ⊆ Set.Icc ((-c + r) / a) ((-c - r) / a) := fun t ht ↦ by
      rw [Set.mem_ofPred_eq, abs_le] at ht
      exact ⟨(div_le_iff_of_neg hneg).2 (by linarith), (le_div_iff_of_neg hneg).2 (by linarith)⟩
    exact (measure_mono hsub).trans_eq (by
      rw [Real.volume_Icc]; congr 1; rw [abs_of_neg hneg]; field_simp [hneg.ne]; ring)
  · have hsub : {t : ℝ | |c + a * t| ≤ r} ⊆ Set.Icc ((-c - r) / a) ((-c + r) / a) := fun t ht ↦ by
      rw [Set.mem_ofPred_eq, abs_le] at ht
      exact ⟨(div_le_iff₀ hpos).2 (by linarith), (le_div_iff₀ hpos).2 (by linarith)⟩
    exact (measure_mono hsub).trans_eq (by
      rw [Real.volume_Icc]; congr 1; rw [abs_of_pos hpos]; field_simp [hpos.ne']; ring)
private theorem volume_bounded_fin_slab_le {m : ℕ} (k : Fin (m + 1)) (J : Fin (m + 1) → Set ℝ)
    (hJ : ∀ i, MeasurableSet (J i)) {B : ℝ} (hB : 0 ≤ B) (hJB : ∀ i, ∀ t ∈ J i, |t| ≤ B)
    (c r : ℝ) (y : Fin (m + 1) → ℝ) (hyk : y k ≠ 0) :
    volume {θ : Fin (m + 1) → ℝ | (∀ i, θ i ∈ J i) ∧ |c + ∑ i, y i * θ i| ≤ r} ≤
      ENNReal.ofReal ((2 * B) ^ m * (2 * r / |y k|)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  let remBox : Set (Fin m → ℝ) := Set.univ.pi fun j : Fin m ↦ J (k.succAbove j)
  have hrem_meas : MeasurableSet remBox := MeasurableSet.univ_pi fun j ↦ hJ (k.succAbove j)
  let b : (Fin m → ℝ) → ℝ := fun z ↦ ∑ j : Fin m, y (k.succAbove j) * z j
  have hb : Measurable b := by fun_prop
  let lin : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ c + b p.2 + y k * p.1
  have hlin : Measurable lin :=
    (measurable_const.add (hb.comp measurable_snd)).add (measurable_const.mul measurable_fst)
  let S : Set (ℝ × (Fin m → ℝ)) := (Prod.fst ⁻¹' J k) ∩ (Prod.snd ⁻¹' remBox) ∩
    (lin ⁻¹' {u : ℝ | |u| ≤ r})
  have hS : MeasurableSet S :=
    (((hJ k).preimage measurable_fst).inter (hrem_meas.preimage measurable_snd)).inter
      (((isClosed_Iic (a := r)).measurableSet.preimage continuous_abs.measurable).preimage hlin)
  have hsub : {θ : Fin (m + 1) → ℝ | (∀ i, θ i ∈ J i) ∧ |c + ∑ i, y i * θ i| ≤ r} ⊆ e ⁻¹' S := by
    rintro θ ⟨hθJ, hθr⟩
    have hsum : c + ∑ j : Fin (m + 1), y j * θ j = c + b (k.removeNth θ) + y k * θ k := by
      rw [k.sum_univ_succAbove]; simp [b, Fin.removeNth]; ring
    exact ⟨⟨hθJ k, fun j _ ↦ hθJ (k.succAbove j)⟩,
      by simpa [e, S, lin, MeasurableEquiv.piFinSuccAbove_apply, hsum] using hθr⟩
  let M : ℝ≥0∞ := ENNReal.ofReal (2 * r / |y k|)
  calc volume {θ : Fin (m + 1) → ℝ | (∀ i, θ i ∈ J i) ∧ |c + ∑ i, y i * θ i| ≤ r}
      ≤ (volume.prod volume) S :=
        (measure_mono hsub).trans_eq (hmp.measure_preimage hS.nullMeasurableSet)
    _ = ∫⁻ z : Fin m → ℝ, volume ((fun t : ℝ ↦ (t, z)) ⁻¹' S) ∂volume := Measure.prod_apply_symm hS
    _ ≤ ∫⁻ _z in remBox, M ∂volume := by
        rw [← lintegral_indicator hrem_meas]; refine lintegral_mono fun z ↦ ?_
        by_cases hz : z ∈ remBox
        · have hsub2 : (fun t : ℝ ↦ (t, z)) ⁻¹' S ⊆ {t : ℝ | |(c + b z) + y k * t| ≤ r} :=
            fun _ ht ↦ ht.2
          rw [Set.indicator_of_mem hz]
          exact (measure_mono hsub2).trans (volume_real_affine_slab_le (c + b z) (y k) r hyk)
        · have hempty : (fun t : ℝ ↦ (t, z)) ⁻¹' S = ∅ :=
            Set.eq_empty_iff_forall_notMem.2 fun _ ht ↦ hz ht.1.2
          rw [Set.indicator_of_notMem hz, hempty, measure_empty]
    _ = M * volume remBox := by rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal ((2 * B) ^ m * (2 * r / |y k|)) := by
        rw [mul_comm, ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_left (volume_bounded_pi_le _ hB fun j ↦ hJB (k.succAbove j)) M
private theorem measure_biUnion_ofReal_le {α β : Type*} [MeasurableSpace β] {μ : Measure β}
    (s : Finset α) (F : α → Set β) {K c : ℝ} (hc : 0 ≤ c) (hcard : (s.card : ℝ) ≤ K)
    (hF : ∀ a ∈ s, μ (F a) ≤ ENNReal.ofReal c) : μ (⋃ a ∈ s, F a) ≤ ENNReal.ofReal (K * c) := by
  calc μ (⋃ a ∈ s, F a)
      ≤ ∑ _a ∈ s, ENNReal.ofReal c := (measure_biUnion_finset_le s F).trans (Finset.sum_le_sum hF)
    _ = (s.card : ℝ≥0∞) * ENNReal.ofReal c := by simp
    _ ≤ ENNReal.ofReal (K * c) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hc)

/-! ### Dyadic hyperbolic covering and integer counting bounds -/
private noncomputable def metricPhi (d : ℕ) (ε' t : ℝ) : ℝ :=
  1 / (Real.log (1 + t)) ^ ((d : ℝ) + ε')
private theorem metricPhi_pos_of_one_le {d : ℕ} {ε' t : ℝ} (ht : 1 ≤ t) : 0 < metricPhi d ε' t :=
  one_div_pos.mpr (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
private theorem metricPhi_anti {d : ℕ} {ε' : ℝ} (hε' : 0 ≤ (d : ℝ) + ε')
    {t₁ t₂ : ℝ} (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) : metricPhi d ε' t₂ ≤ metricPhi d ε' t₁ := by
  have hlog₁ : 0 < Real.log (1 + t₁) := Real.log_pos (by linarith)
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlog₁ _)
    (Real.rpow_le_rpow hlog₁.le (Real.log_le_log (by linarith) (by linarith)) hε')
private theorem log_one_add_two_pow_bounds {τ : ℕ} (hτ : 2 ≤ τ) :
    1 < Real.log (1 + (2 : ℝ) ^ τ) ∧ Real.log (1 + (2 : ℝ) ^ τ) ≤ (τ : ℝ) + 1 := by
  have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ τ :=
    (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2) ▸ pow_le_pow_right₀ (by norm_num) hτ
  have hgt1 : 1 < Real.log (1 + (2 : ℝ) ^ τ) :=
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (1 + (2 : ℝ) ^ τ) :=
          Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hle_exp : 1 + (2 : ℝ) ^ τ ≤ Real.exp ((τ : ℝ) + 1) := by
    calc 1 + (2 : ℝ) ^ τ ≤ (2 : ℝ) ^ (τ + 1) := by rw [pow_succ]; linarith
      _ ≤ (Real.exp 1) ^ (τ + 1) :=
          pow_le_pow_left₀ zero_le_two (by linarith [Real.exp_one_gt_d9]) (τ + 1)
      _ = Real.exp ((τ : ℝ) + 1) := by rw [← Real.exp_nat_mul, mul_one]; norm_cast
  exact ⟨hgt1, (Real.log_le_iff_le_exp (by positivity)).mpr hle_exp⟩
private theorem metricPhi_two_pow_lt_one {d : ℕ} {ε' : ℝ} (hdε : 0 < (d : ℝ) + ε')
    {τ : ℕ} (hτ : 2 ≤ τ) : metricPhi d ε' ((2 : ℝ) ^ τ) < 1 := by
  have hgt1 := (log_one_add_two_pow_bounds hτ).1
  exact (div_lt_one (Real.rpow_pos_of_pos (zero_lt_one.trans hgt1) _)).mpr
    (Real.one_lt_rpow hgt1 hdε)
private theorem finset_prod_two_zpow {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, (2 : ℝ) ^ (f i)) = (2 : ℝ) ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (by norm_num)]
private noncomputable def dyadicSigma (m d : ℕ) (ε' : ℝ) (τ₁ : ℕ) : ℤ :=
  ⌊(- Real.logb 2 (metricPhi d ε' ((2 : ℝ) ^ τ₁) / (2 : ℝ) ^ τ₁)) / (m : ℝ)⌋
private theorem dyadicSigma_spec {m d : ℕ} (hm : 2 ≤ m) {ε' : ℝ} (hdε : 0 < (d : ℝ) + ε')
    {τ₁ : ℕ} (hτ₁ : m ^ 2 + 2 ≤ τ₁) :
    let σ := dyadicSigma m d ε' τ₁
    let R := metricPhi d ε' ((2 : ℝ) ^ τ₁) / (2 : ℝ) ^ τ₁
    (2 : ℝ) ^ (-(m : ℤ) * σ - (m : ℤ)) < R ∧ R ≤ (2 : ℝ) ^ (-(m : ℤ) * σ) ∧ (m : ℤ) ≤ σ ∧
      (2 : ℝ) ^ (-(m : ℤ) * σ) ≤ (2 : ℝ) ^ m * R ∧
      σ ≤ (⌈(d : ℝ) + ε'⌉₊ + 1 : ℤ) * ((τ₁ : ℤ) + 1) := by
  intro σ R
  have hτ2 : 2 ≤ τ₁ := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hphi_pos : 0 < metricPhi d ε' ((2 : ℝ) ^ τ₁) :=
    metricPhi_pos_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hphi_lt1 : metricPhi d ε' ((2 : ℝ) ^ τ₁) < 1 := metricPhi_two_pow_lt_one hdε hτ2
  have hR_pos : 0 < R := div_pos hphi_pos (by positivity)
  have hfl_le : (σ : ℝ) * (m : ℝ) ≤ - Real.logb 2 R := (le_div_iff₀ hm_pos).mp (Int.floor_le _)
  have hlt_fl : - Real.logb 2 R < ((σ : ℝ) + 1) * (m : ℝ) :=
    (div_lt_iff₀ hm_pos).mp (Int.lt_floor_add_one _)
  have hrpow_logb : (2 : ℝ) ^ (Real.logb 2 R) = R := Real.rpow_logb zero_lt_two (by norm_num) hR_pos
  have hlow : (2 : ℝ) ^ (-(m : ℤ) * σ - (m : ℤ)) < R := by
    rw [← hrpow_logb, ← Real.rpow_intCast]
    exact (Real.rpow_lt_rpow_left_iff one_lt_two).mpr (by push_cast; linarith)
  have hupp : R ≤ (2 : ℝ) ^ (-(m : ℤ) * σ) := by
    rw [← hrpow_logb, ← Real.rpow_intCast]
    exact (Real.rpow_le_rpow_left_iff one_lt_two).mpr (by push_cast; linarith)
  have hm_le_σ : (m : ℤ) ≤ σ := by
    have h1 : R < (2 : ℝ) ^ (-(τ₁ : ℤ)) := by
      rw [zpow_neg, zpow_natCast, ← one_div]; exact div_lt_div_of_pos_right hphi_lt1 (by positivity)
    have h2 : (2 : ℝ) ^ (-(τ₁ : ℤ)) ≤ (2 : ℝ) ^ (-((m ^ 2 : ℕ) : ℤ)) :=
      (zpow_le_zpow_iff_right₀ one_lt_two).mpr (by omega)
    have hz := (zpow_lt_zpow_iff_right₀ one_lt_two).mp ((hlow.trans h1).trans_le h2)
    have hcast : ((m ^ 2 : ℕ) : ℤ) = (m : ℤ) * (m : ℤ) := by push_cast; ring
    nlinarith
  have hvol_σ : (2 : ℝ) ^ (-(m : ℤ) * σ) ≤ (2 : ℝ) ^ m * R := by
    have hdiv : (2 : ℝ) ^ (-(m : ℤ) * σ) / (2 : ℝ) ^ m ≤ R := by
      simpa [zpow_sub₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_natCast] using hlow.le
    exact (div_le_iff₀' (by positivity)).mp hdiv
  have hσ_upp : σ ≤ (⌈(d : ℝ) + ε'⌉₊ + 1 : ℤ) * ((τ₁ : ℤ) + 1) := by
    let K : ℕ := ⌈(d : ℝ) + ε'⌉₊
    have hlog_bds := log_one_add_two_pow_bounds hτ2
    have hlog_pos : 0 < Real.log (1 + (2 : ℝ) ^ τ₁) := zero_lt_one.trans hlog_bds.1
    have hlog_le_pow : Real.log (1 + (2 : ℝ) ^ τ₁) ≤ (2 : ℝ) ^ (τ₁ + 1) := hlog_bds.2.trans (by
        simpa using (show ((τ₁ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (τ₁ + 1) from
          by exact_mod_cast (Nat.lt_two_pow_self (n := τ₁ + 1)).le))
    have hrpow_le : (Real.log (1 + (2 : ℝ) ^ τ₁)) ^ ((d : ℝ) + ε') ≤ (2 : ℝ) ^ ((τ₁ + 1) * K) := by
      calc (Real.log (1 + (2 : ℝ) ^ τ₁)) ^ ((d : ℝ) + ε')
          ≤ (Real.log (1 + (2 : ℝ) ^ τ₁)) ^ (K : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlog_bds.1.le (Nat.le_ceil _)
        _ ≤ ((2 : ℝ) ^ (τ₁ + 1)) ^ (K : ℝ) :=
            Real.rpow_le_rpow hlog_pos.le hlog_le_pow (Nat.cast_nonneg K)
        _ = (2 : ℝ) ^ ((τ₁ + 1) * K) := by rw [Real.rpow_natCast, ← pow_mul]
    have hR_ge : (2 : ℝ) ^ (-(((τ₁ + 1) * K + τ₁ : ℕ) : ℤ)) ≤ R := by
      rw [show R = 1 / ((Real.log (1 + (2 : ℝ) ^ τ₁)) ^ ((d : ℝ) + ε') * (2 : ℝ) ^ τ₁) by
          simp only [R, metricPhi, div_div], zpow_neg, zpow_natCast, pow_add, ← one_div]
      exact one_div_le_one_div_of_le (mul_pos (Real.rpow_pos_of_pos hlog_pos _) (by positivity))
        (mul_le_mul_of_nonneg_right hrpow_le (by positivity))
    have hzle := (zpow_le_zpow_iff_right₀ one_lt_two).mp (hR_ge.trans hupp)
    have hm1 : 1 * σ ≤ (m : ℤ) * σ :=
      mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (m : ℤ)) (by omega : (0 : ℤ) ≤ σ)
    have hcast : (((τ₁ + 1) * K + τ₁ : ℕ) : ℤ) = ((τ₁ : ℤ) + 1) * (K : ℤ) + (τ₁ : ℤ) := by
      push_cast; ring
    nlinarith
  exact ⟨hlow, hupp, hm_le_σ, hvol_σ, hσ_upp⟩
private noncomputable def tauTupleFinset (n d : ℕ) (ε' : ℝ) (τ₁ : ℕ) : Finset (Fin (n + 1) → ℤ) :=
  let M : ℕ := ((n : ℤ) * (dyadicSigma (n + 1) d ε' τ₁ + (τ₁ : ℤ) + 2)).toNat
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)).image
    fun t : Fin n → ℤ ↦ Fin.snoc t (- ∑ i : Fin n, t i)
private theorem sum_eq_zero_of_mem_tauTupleFinset {n d : ℕ} {ε' : ℝ} {τ₁ : ℕ}
    {τ' : Fin (n + 1) → ℤ} (hτ' : τ' ∈ tauTupleFinset n d ε' τ₁) : ∑ j : Fin (n + 1), τ' j = 0 := by
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hτ'; rw [Fin.sum_univ_castSucc]; simp
private theorem exists_le_zero_of_mem_tauTupleFinset {n d : ℕ} (hn : 1 ≤ n)
    {ε' : ℝ} (hdε : 0 < (d : ℝ) + ε') {τ₁ : ℕ} (hτ₁ : (n + 1) ^ 2 + 2 ≤ τ₁)
    {τ' : Fin (n + 1) → ℤ} (hτ' : τ' ∈ tauTupleFinset n d ε' τ₁) :
    ∃ j₀ : Fin (n + 1), τ' j₀ - dyadicSigma (n + 1) d ε' τ₁ + (n : ℤ) ≤ 0 := by
  let σ := dyadicSigma (n + 1) d ε' τ₁
  have hσ_ge : (n + 1 : ℤ) ≤ σ := by
    exact_mod_cast (dyadicSigma_spec (m := n + 1) (d := d) (by omega) hdε hτ₁).2.2.1
  by_contra! hpos
  have hsum_pos : (0 : ℤ) < ∑ j : Fin (n + 1), (τ' j - σ + (n : ℤ)) :=
    Finset.sum_pos (fun j _ ↦ hpos j) Finset.univ_nonempty
  have hsum_eq : ∑ j : Fin (n + 1), (τ' j - σ + (n : ℤ)) = (n + 1 : ℤ) * ((n : ℤ) - σ) := by
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, sum_eq_zero_of_mem_tauTupleFinset hτ',
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (n + 1 : ℤ)) (by omega : (n : ℤ) - σ ≤ 0)
  omega
private theorem card_int_Icc_symm_eq (X : ℕ) :
    ((Finset.Icc (-(X : ℤ)) (X : ℤ)).card : ℝ) = 2 * (X : ℝ) + 1 := by
  rw [Int.card_Icc]
  have hto : ((((X : ℤ) + 1 - -(X : ℤ)).toNat : ℕ) : ℤ) = 2 * (X : ℤ) + 1 := by
    rw [Int.toNat_of_nonneg (by omega)]; ring
  exact_mod_cast hto
private theorem card_tauTupleFinset_le {n d : ℕ} (hn : 1 ≤ n) {ε' : ℝ} (hdε : 0 < (d : ℝ) + ε')
    {τ₁ : ℕ} (hτ₁ : (n + 1) ^ 2 + 2 ≤ τ₁) : ((tauTupleFinset n d ε' τ₁).card : ℝ) ≤
      (3 * (n : ℝ) * ((⌈(d : ℝ) + ε'⌉₊ : ℝ) + 4)) ^ n * ((τ₁ : ℝ) + 1) ^ n := by
  let σ := dyadicSigma (n + 1) d ε' τ₁
  let M : ℕ := ((n : ℤ) * (σ + (τ₁ : ℤ) + 2)).toNat
  let K : ℕ := ⌈(d : ℝ) + ε'⌉₊
  have hspec := dyadicSigma_spec (m := n + 1) (d := d) (by omega) hdε hτ₁
  have hσ_ge : (n + 1 : ℤ) ≤ σ := by exact_mod_cast hspec.2.2.1
  have hσ_real : (σ : ℝ) ≤ ((K : ℝ) + 1) * ((τ₁ : ℝ) + 1) := by exact_mod_cast hspec.2.2.2.2
  have hM_eq : (M : ℝ) = (n : ℝ) * ((σ : ℝ) + (τ₁ : ℝ) + 2) := by
    exact_mod_cast (Int.toNat_of_nonneg (mul_nonneg (by omega : 0 ≤ (n : ℤ)) (by omega)))
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hτ_real : (1 : ℝ) ≤ (τ₁ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) τ₁]
  have h2M1 : 2 * (M : ℝ) + 1 ≤ (3 * (n : ℝ) * ((K : ℝ) + 4)) * ((τ₁ : ℝ) + 1) := by
    rw [hM_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hcard_img : (tauTupleFinset n d ε' τ₁).card ≤
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)).card := Finset.card_image_le
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcard_img
  refine (show _ ≤ (2 * (M : ℝ) + 1) ^ n by
    rw [← card_int_Icc_symm_eq]; exact_mod_cast hcard_img).trans
      ((pow_le_pow_left₀ (by positivity) h2M1 n).trans_eq (mul_pow _ _ _))
private theorem exists_mem_tauTupleFinset_parallelepiped {n d : ℕ} (hn : 1 ≤ n)
    {ε' : ℝ} (hdε : 0 < (d : ℝ) + ε') {τ₁ : ℕ} (hτ₁ : (n + 1) ^ 2 + 2 ≤ τ₁)
    {u : Fin (n + 1) → ℝ} (hu_norm : ∀ j : Fin (n + 1), |u j| ≤ (2 : ℝ) ^ (τ₁ + 1))
    (hu_prod : ∏ j : Fin (n + 1), |u j| ≤ metricPhi d ε' ((2 : ℝ) ^ τ₁) / (2 : ℝ) ^ τ₁) :
    ∃ τ' ∈ tauTupleFinset n d ε' τ₁,
      ∀ j : Fin (n + 1), |u j| ≤ (2 : ℝ) ^ (τ' j - dyadicSigma (n + 1) d ε' τ₁ + (n : ℤ)) := by
  let σ := dyadicSigma (n + 1) d ε' τ₁
  let R := metricPhi d ε' ((2 : ℝ) ^ τ₁) / (2 : ℝ) ^ τ₁
  have hspec := dyadicSigma_spec (m := n + 1) (d := d) (by omega) hdε hτ₁
  have hR_gt : (2 : ℝ) ^ (-(n + 1 : ℤ) * σ - (n + 1 : ℤ)) < R := by
    push_cast at hspec; exact hspec.1
  have hR_le : R ≤ (2 : ℝ) ^ (-(n + 1 : ℤ) * σ) := by push_cast at hspec; exact hspec.2.1
  have hσ_ge : (n + 1 : ℤ) ≤ σ := by exact_mod_cast hspec.2.2.1
  have hR_pos : 0 < R := div_pos
    (metricPhi_pos_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) (by positivity)
  have hR_lt1 : R < 1 := (div_lt_one (by positivity)).mpr
    ((metricPhi_two_pow_lt_one hdε (by omega)).trans_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  let B_top : ℝ := (2 : ℝ) ^ (τ₁ + 1)
  have hB_ge1 : 1 ≤ B_top := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  let L_min : ℝ := R / B_top ^ n
  have hL_pos : 0 < L_min := div_pos hR_pos (by positivity)
  have hL_le_B : L_min ≤ B_top :=
    ((div_le_one (by positivity)).mpr (hR_lt1.le.trans (one_le_pow₀ hB_ge1))).trans hB_ge1
  let y : Fin (n + 1) → ℝ := fun j ↦ max |u j| L_min
  have hy_pos : ∀ j, 0 < y j := fun j ↦ hL_pos.trans_le (le_max_right _ _)
  have hy_le : ∀ j, y j ≤ B_top := fun j ↦ max_le (hu_norm j) hL_le_B
  have hy_prod : ∏ j : Fin (n + 1), y j ≤ R := by
    by_cases hall : ∀ j, L_min ≤ |u j|
    · exact (Finset.prod_congr rfl fun j _ ↦ max_eq_left (hall j)).trans_le hu_prod
    · push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
      have hsplit := Fin.prod_univ_succAbove y j₀
      rw [hsplit, show y j₀ = L_min from max_eq_right hj₀.le]
      have hrem : ∏ k : Fin n, y (j₀.succAbove k) ≤ B_top ^ n :=
        (Finset.prod_le_prod₀ (fun _ _ ↦ (hy_pos _).le) fun _ _ ↦ hy_le _).trans_eq
          (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
      exact (mul_le_mul_of_nonneg_left hrem hL_pos.le).trans_eq (div_mul_cancel₀ R (by positivity))
  have hL_low : (2 : ℝ) ^ (-(n + 1 : ℤ) * σ - (n + 1 : ℤ) - (n : ℤ) * ((τ₁ : ℤ) + 1)) < L_min := by
    have hBn : B_top ^ n = (2 : ℝ) ^ ((n : ℤ) * ((τ₁ : ℤ) + 1)) := by
      dsimp [B_top]; rw [← pow_mul, ← zpow_natCast]; congr 1; push_cast; ring
    rw [zpow_sub₀ (by norm_num), ← hBn]; exact div_lt_div_of_pos_right hR_gt (by positivity)
  let t : Fin n → ℤ := fun i ↦ σ + ⌈Real.logb 2 (y i.castSucc)⌉
  let τ' : Fin (n + 1) → ℤ := Fin.snoc t (- ∑ i : Fin n, t i)
  have ht_bds : ∀ i : Fin n,
      (2 : ℝ) ^ (t i - σ - 1) < y i.castSucc ∧ y i.castSucc ≤ (2 : ℝ) ^ (t i - σ) := fun i ↦ by
    let c_i : ℤ := ⌈Real.logb 2 (y i.castSucc)⌉
    have hrpow := Real.rpow_logb zero_lt_two (by norm_num) (hy_pos i.castSucc)
    rw [show t i - σ = c_i by dsimp [t, c_i]; ring, ← hrpow]; refine ⟨?_, ?_⟩
    · rw [← Real.rpow_intCast]; exact (Real.rpow_lt_rpow_left_iff one_lt_two).mpr
        (by push_cast; linarith [Int.ceil_lt_add_one (Real.logb 2 (y i.castSucc))])
    · rw [← Real.rpow_intCast]; exact (Real.rpow_le_rpow_left_iff one_lt_two).mpr (Int.le_ceil _)
  have hτ'_mem : τ' ∈ tauTupleFinset n d ε' τ₁ := by
    refine Finset.mem_image.mpr ⟨t, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_, rfl⟩
    rw [Int.toNat_of_nonneg (mul_nonneg (by omega : 0 ≤ (n : ℤ)) (by omega))]
    have hy_B : y i.castSucc ≤ (2 : ℝ) ^ ((τ₁ : ℤ) + 1) := by
      simpa [B_top, ← zpow_natCast] using hy_le i.castSucc
    have hti_upp := (zpow_lt_zpow_iff_right₀ one_lt_two).mp ((ht_bds i).1.trans_le hy_B)
    have hti_low := (zpow_lt_zpow_iff_right₀ one_lt_two).mp
      (hL_low.trans_le ((le_max_right _ _).trans (ht_bds i).2))
    exact ⟨by nlinarith, (by omega : t i ≤ σ + (τ₁ : ℤ) + 2).trans
      (le_mul_of_one_le_left (by omega) (by omega))⟩
  refine ⟨τ', hτ'_mem, fun j ↦ (le_max_left |u j| L_min).trans ?_⟩
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [show τ' (Fin.last n) = - ∑ i : Fin n, t i from Fin.snoc_last _ _]
    have hprod_low : (2 : ℝ) ^ ((∑ i : Fin n, t i) - (n : ℤ) * σ - (n : ℤ)) ≤
        ∏ i : Fin n, y i.castSucc := by
      have hexp : ∑ i : Fin n, (t i - σ - 1) = (∑ i : Fin n, t i) - (n : ℤ) * σ - (n : ℤ) := by
        simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]; ring
      rw [← hexp, ← finset_prod_two_zpow]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ((ht_bds i).1).le
    have hy_last : y (Fin.last n) ≤ (2 : ℝ) ^ (-(n + 1 : ℤ) * σ) /
        (2 : ℝ) ^ ((∑ i : Fin n, t i) - (n : ℤ) * σ - (n : ℤ)) :=
      (le_div_iff₀' (by positivity)).mpr ((mul_le_mul_of_nonneg_right hprod_low (hy_pos _).le).trans
        ((Fin.prod_univ_castSucc y).symm.trans_le (hy_prod.trans hR_le)))
    exact hy_last.trans_eq (by rw [← zpow_sub₀ (by norm_num)]; congr 1; dsimp [σ]; ring)
  · rw [show τ' i.castSucc = t i from Fin.snoc_castSucc _ _ i]
    exact ((ht_bds i).2).trans ((zpow_le_zpow_iff_right₀ one_lt_two).mpr (by dsimp [σ]; omega))
private noncomputable def validZVForCoord {n d : ℕ} (v₁ v₂ : Fin d → ℝ) (B : ℝ)
    (k : Fin d) (zE : Fin n → ℤ) (ν : ℕ) : Finset (Fin 2 → ℤ) :=
  (Finset.Icc (-(2 ^ (ν + 1) : ℤ)) (2 ^ (ν + 1) : ℤ)).biUnion fun z₂ ↦
    let c : ℝ := - (z₂ : ℝ) * v₂ k / v₁ k
    let Δ : ℝ := ((n : ℝ) * B * ‖zE‖ + 1) / v₁ k
    (Finset.Icc ⌊c - Δ⌋ ⌊c + Δ⌋).image fun z₁ : ℤ ↦ ![z₁, z₂]
private noncomputable def validZVFinset {n d : ℕ} (v₁ v₂ : Fin d → ℝ) (B : ℝ)
    (zE : Fin n → ℤ) (ν : ℕ) : Finset (Fin 2 → ℤ) :=
  Finset.univ.biUnion fun k : Fin d ↦ validZVForCoord v₁ v₂ B k zE ν
private theorem mem_validZVFinset_of_bound {n d : ℕ} {v₁ v₂ : Fin d → ℝ} {B : ℝ}
    {k : Fin d} (hv₁k : 0 < v₁ k) {zV : Fin 2 → ℤ} {zE : Fin n → ℤ} {ν : ℕ}
    (hzV_norm : ‖zV‖ ≤ (2 : ℝ) ^ (ν + 1))
    (hlin : |(zV 0 : ℝ) * v₁ k + (zV 1 : ℝ) * v₂ k| ≤ (n : ℝ) * B * ‖zE‖ + 1) :
    zV ∈ validZVFinset v₁ v₂ B zE ν := by
  refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_biUnion.mpr ⟨zV 1, ?_, ?_⟩⟩
  · have habsR : |(zV 1 : ℝ)| ≤ (2 : ℝ) ^ (ν + 1) := by
      simpa [Int.norm_eq_abs] using (norm_le_pi_norm zV 1).trans hzV_norm
    exact Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast habsR))
  · refine Finset.mem_image.mpr ⟨zV 0, Finset.mem_Icc.mpr ?_, by ext l; fin_cases l <;> rfl⟩
    let c : ℝ := - (zV 1 : ℝ) * v₂ k / v₁ k
    let Δ : ℝ := ((n : ℝ) * B * ‖zE‖ + 1) / v₁ k
    have habs := abs_le.mp hlin
    have hlow : c - Δ ≤ (zV 0 : ℝ) := by dsimp [c, Δ]; rw [← sub_div, div_le_iff₀ hv₁k]; linarith
    have hhigh : (zV 0 : ℝ) ≤ c + Δ := by dsimp [c, Δ]; rw [← add_div, le_div_iff₀ hv₁k]; linarith
    have hfl := Int.floor_mono hlow; rw [Int.floor_intCast] at hfl
    exact ⟨hfl, Int.le_floor.mpr hhigh⟩
private theorem card_validZVFinset_le {n d : ℕ} {v₁ v₂ : Fin d → ℝ}
    (hv₁ : ∀ k : Fin d, 0 < v₁ k) {B : ℝ} (hB : 0 ≤ B) {zE : Fin n → ℤ} (hzE : 1 ≤ ‖zE‖) (ν : ℕ) :
    ((validZVFinset v₁ v₂ B zE ν).card : ℝ) ≤
      (∑ k : Fin d, 3 * (2 * ((n : ℝ) * B + 1) / v₁ k + 2)) * (2 : ℝ) ^ (ν + 1) * ‖zE‖ := by
  have hcoord : ∀ k : Fin d, ((validZVForCoord v₁ v₂ B k zE ν).card : ℝ) ≤
      3 * (2 * ((n : ℝ) * B + 1) / v₁ k + 2) * (2 : ℝ) ^ (ν + 1) * ‖zE‖ := fun k ↦ by
    let Δ : ℝ := ((n : ℝ) * B * ‖zE‖ + 1) / v₁ k
    have hΔ_nn : 0 ≤ Δ := div_nonneg (by positivity) (hv₁ k).le
    have hslice : ∀ z₂ : ℤ, (((Finset.Icc ⌊- (z₂ : ℝ) * v₂ k / v₁ k - Δ⌋
        ⌊- (z₂ : ℝ) * v₂ k / v₁ k + Δ⌋).image (fun z₁ : ℤ ↦ ![z₁, z₂])).card : ℝ) ≤
          (2 * ((n : ℝ) * B + 1) / v₁ k + 2) * ‖zE‖ := fun z₂ ↦ by
      let c : ℝ := - (z₂ : ℝ) * v₂ k / v₁ k
      have hle_lh : ⌊c - Δ⌋ ≤ ⌊c + Δ⌋ := Int.floor_mono (by linarith)
      have hto : (((⌊c + Δ⌋ + 1 - ⌊c - Δ⌋).toNat : ℕ) : ℝ) = (⌊c + Δ⌋ : ℝ) + 1 - (⌊c - Δ⌋ : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ ⌊c + Δ⌋ + 1 - ⌊c - Δ⌋))
      have hcard_icc : ((Finset.Icc ⌊c - Δ⌋ ⌊c + Δ⌋).card : ℝ) ≤ 2 * Δ + 2 := by
        rw [Int.card_Icc, hto]; linarith [Int.floor_le (c + Δ), Int.lt_floor_add_one (c - Δ)]
      have hΔ_le : Δ ≤ (((n : ℝ) * B + 1) / v₁ k) * ‖zE‖ := by
        dsimp [Δ]; rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by nlinarith) (hv₁ k).le
      have h1 : (((Finset.Icc ⌊c - Δ⌋ ⌊c + Δ⌋).image (fun z₁ : ℤ ↦ ![z₁, z₂])).card : ℝ) ≤
          ((Finset.Icc ⌊c - Δ⌋ ⌊c + Δ⌋).card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
      have h2 : 2 * Δ + 2 ≤ (2 * ((n : ℝ) * B + 1) / v₁ k + 2) * ‖zE‖ :=
        calc 2 * Δ + 2 ≤ 2 * (((n : ℝ) * B + 1) / v₁ k * ‖zE‖) + 2 * ‖zE‖ := by linarith
          _ = (2 * ((n : ℝ) * B + 1) / v₁ k + 2) * ‖zE‖ := by ring
      exact h1.trans (hcard_icc.trans h2)
    have hnat_le := Nat.cast_le (α := ℝ).mpr
      (Finset.card_biUnion_le : (validZVForCoord v₁ v₂ B k zE ν).card ≤ _)
    rw [Nat.cast_sum] at hnat_le
    have hz2_card : ((Finset.Icc (-(2 ^ (ν + 1) : ℤ)) (2 ^ (ν + 1) : ℤ)).card : ℝ) ≤
        3 * (2 : ℝ) ^ (ν + 1) := by
      have h1 := card_int_Icc_symm_eq (2 ^ (ν + 1))
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (ν + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      push_cast at h1 ⊢; linarith
    have hcoeff_nn : 0 ≤ (2 * ((n : ℝ) * B + 1) / v₁ k + 2) * ‖zE‖ :=
      mul_nonneg (by linarith [div_nonneg (by positivity : 0 ≤ 2 * ((n : ℝ) * B + 1)) (hv₁ k).le])
        (by linarith)
    refine hnat_le.trans (((Finset.sum_le_sum fun z₂ _ ↦ hslice z₂).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])).trans ?_)
    linarith [mul_le_mul_of_nonneg_right hz2_card hcoeff_nn]
  have htop := Nat.cast_le (α := ℝ).mpr (Finset.card_biUnion_le (s := Finset.univ)
    (t := fun k ↦ validZVForCoord v₁ v₂ B k zE ν))
  rw [Nat.cast_sum] at htop
  exact htop.trans ((Finset.sum_le_sum fun k _ ↦ hcoord k).trans_eq (by simp [← Finset.sum_mul]))
private theorem int_pi_norm_nat {ι : Type*} [Fintype ι] [Nonempty ι] (y : ι → ℤ) :
    ∃ N : ℕ, (N : ℝ) = ‖y‖ ∧ ∃ i : ι, (y i).natAbs = N ∧ ∀ j : ι, (y j).natAbs ≤ N := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun i : ι ↦ (y i).natAbs) Finset.univ_nonempty
  let N : ℕ := (y i₀).natAbs
  have hi₀_abs : |(y i₀ : ℝ)| = (N : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  refine ⟨N, le_antisymm (by simpa [Int.norm_eq_abs, hi₀_abs] using norm_le_pi_norm y i₀)
    ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N)).mpr fun j ↦ by
      rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hi₀ j (Finset.mem_univ j)), i₀, rfl, fun j ↦ hi₀ j (Finset.mem_univ j)⟩
private def shellZEFinset (n T : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(T : ℤ)) (T : ℤ)).filter
    fun y : Fin n → ℤ ↦ ∃ i : Fin n, (y i).natAbs = T
private theorem norm_eq_of_mem_shellZEFinset {n T : ℕ} {zE : Fin n → ℤ}
    (hzE : zE ∈ shellZEFinset n T) : ‖zE‖ = (T : ℝ) ∧ ∃ i : Fin n, |(zE i : ℝ)| = (T : ℝ) := by
  simp only [shellZEFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hzE
  obtain ⟨hbox, i₀, hi₀⟩ := hzE
  have hi₀_abs : |(zE i₀ : ℝ)| = (T : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, hi₀, Int.cast_natCast]
  refine ⟨le_antisymm ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg T)).mpr fun i ↦ ?_)
    (by simpa [Int.norm_eq_abs, hi₀_abs] using norm_le_pi_norm zE i₀), i₀, hi₀_abs⟩
  rw [Int.norm_eq_abs, ← Int.cast_abs]; exact_mod_cast (abs_le.mpr (hbox i) : |zE i| ≤ (T : ℤ))
private theorem exists_mem_shellZEFinset {n : ℕ} (hn : 1 ≤ n) {zE : Fin n → ℤ} (hzE : zE ≠ 0)
    {ν : ℕ} (hnorm : ‖zE‖ < (2 : ℝ) ^ (ν + 1)) :
    ∃ T ∈ Finset.Icc 1 (2 ^ (ν + 1)), zE ∈ shellZEFinset n T := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨T, hT_eq, i₀, hi₀, hmax⟩ := int_pi_norm_nat zE
  have hT_pos : 1 ≤ T := by
    by_contra! hT0
    exact hzE (funext fun j ↦ Int.natAbs_eq_zero.mp (by have := hmax j; omega))
  have hT_le : T ≤ 2 ^ (ν + 1) :=
    (Nat.cast_lt.mp (by simpa [hT_eq] using hnorm : (T : ℝ) < ((2 ^ (ν + 1) : ℕ) : ℝ))).le
  refine ⟨T, Finset.mem_Icc.mpr ⟨hT_pos, hT_le⟩, ?_⟩
  simp only [shellZEFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  exact ⟨fun j ↦ abs_le.mp (by rw [Int.abs_eq_natAbs]; exact_mod_cast hmax j), i₀, hi₀⟩
private theorem card_shellZEFinset_le (n T : ℕ) (hT : 1 ≤ T) :
    ((shellZEFinset n T).card : ℝ) ≤ (2 * (n : ℝ) * (3 : ℝ) ^ (n - 1)) * (T : ℝ) ^ (n - 1) := by
  let face : Fin n → Finset (Fin n → ℤ) := fun i₀ ↦ Fintype.piFinset fun j : Fin n ↦
    if j = i₀ then ({-(T : ℤ), (T : ℤ)} : Finset ℤ) else Finset.Icc (-(T : ℤ)) (T : ℤ)
  have hsub : shellZEFinset n T ⊆ Finset.univ.biUnion face := fun y hy ↦ by
    simp only [shellZEFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hy
    obtain ⟨hy_box, i₀, hi₀⟩ := hy
    refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
    split_ifs with hji
    · subst hji; rw [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq (y j) with h | h <;> omega
    · exact Finset.mem_Icc.mpr (hy_box j)
  have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hface_card : ∀ i₀ : Fin n, ((face i₀).card : ℝ) ≤ 2 * (3 * (T : ℝ)) ^ (n - 1) := fun i₀ ↦ by
    dsimp only [face]; rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card, Finset.prod_ite, Finset.filter_eq', Finset.mem_univ,
      ↓reduceIte, Finset.prod_const, Finset.card_singleton, pow_one, Nat.cast_mul, Nat.cast_pow,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin]
    exact mul_le_mul (by exact_mod_cast Finset.card_insert_le (-(T : ℤ)) {(T : ℤ)})
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by rw [card_int_Icc_symm_eq]; linarith) (n - 1))
      (by positivity) zero_le_two
  have htop := Nat.cast_le (α := ℝ).mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
  rw [Nat.cast_sum] at htop
  refine htop.trans ((Finset.sum_le_sum fun i₀ _ ↦ hface_card i₀).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]; ring
private theorem sum_inv_Icc_two_pow_le (k : ℕ) :
    ∑ T ∈ Finset.Icc (1 : ℕ) (2 ^ k), (1 : ℝ) / (T : ℝ) ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    let I_head : Finset ℕ := Finset.Icc 1 (2 ^ m)
    let I_tail : Finset ℕ := Finset.Icc (2 ^ m + 1) (2 ^ (m + 1))
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) = I_head ∪ I_tail := by
      ext T; simp only [I_head, I_tail, Finset.mem_Icc, Finset.mem_union]
      have := Nat.one_le_two_pow (n := m); rw [pow_succ]; omega
    have hdisj : Disjoint I_head I_tail := Finset.disjoint_left.mpr fun T h1 h2 ↦ by
      simp only [I_head, I_tail, Finset.mem_Icc] at h1 h2; omega
    have htail : ∑ T ∈ I_tail, (1 : ℝ) / (T : ℝ) ≤ 1 := by
      have hcard : I_tail.card = 2 ^ m := by simp only [I_tail, Nat.card_Icc, pow_succ]; omega
      have hle : ∑ T ∈ I_tail, (1 : ℝ) / (T : ℝ) ≤ ∑ _T ∈ I_tail, (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) :=
        Finset.sum_le_sum fun T hT ↦ one_div_le_one_div_of_le (by positivity) (by
          have := (Finset.mem_Icc.mp hT).1; exact_mod_cast (by omega : 2 ^ m ≤ T))
      refine hle.trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      push_cast; field_simp [pow_ne_zero m (two_ne_zero : (2 : ℝ) ≠ 0)]
    rw [hsplit, Finset.sum_union hdisj]; push_cast; linarith [ih, htail]

/-! ### Borel–Cantelli proof of the main metric lemma -/
private theorem coordGeomMean_pow_eq_prod {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) :
    coordGeomMean x ^ d = ∏ k : Fin d, |x k| := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [coordGeomMean_def, ← Real.rpow_natCast _ d,
    ← Real.rpow_mul (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _),
    one_div_mul_cancel hd0, Real.rpow_one]
private theorem abs_sum_mul_le {m : ℕ} (u a : Fin m → ℝ) {U B : ℝ} (hU : 0 ≤ U)
    (hu : ∀ i, |u i| ≤ U) (ha : ∀ i, |a i| ≤ B) : |∑ i : Fin m, u i * a i| ≤ (m : ℝ) * B * U := by
  calc |∑ i : Fin m, u i * a i|
      ≤ ∑ i : Fin m, |u i| * |a i| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ _i : Fin m, U * B :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul (hu i) (ha i) (abs_nonneg _) hU
    _ = (m : ℝ) * B * U := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
private def prodBox {n d : ℕ} (I : Fin n → Fin d → Set ℝ) : Set (Fin n → Fin d → ℝ) :=
  {E | ∀ i k, E i k ∈ I i k}
private def realComb {n d : ℕ} (v₁ v₂ : Fin d → ℝ) (E : Fin n → Fin d → ℝ)
    (w : (Fin 2 → ℝ) × (Fin n → ℝ)) : Fin d → ℝ :=
  w.1 0 • v₁ + w.1 1 • v₂ + ∑ i : Fin n, w.2 i • E i
private def intComb {n d : ℕ} (v₁ v₂ : Fin d → ℝ) (E : Fin n → Fin d → ℝ)
    (z : (Fin 2 → ℤ) × (Fin n → ℤ)) : Fin d → ℝ :=
  z.1 0 • v₁ + z.1 1 • v₂ + ∑ i : Fin n, z.2 i • E i
private theorem intComb_eq_realComb {n d : ℕ} (v₁ v₂ : Fin d → ℝ) (E : Fin n → Fin d → ℝ)
    (z : (Fin 2 → ℤ) × (Fin n → ℤ)) :
    intComb v₁ v₂ E z = realComb v₁ v₂ E (fun l ↦ (z.1 l : ℝ), fun i ↦ (z.2 i : ℝ)) := by
  simp [intComb, realComb, Int.cast_smul_eq_zsmul]
private theorem norm_cast_int_pair {n : ℕ} (z : (Fin 2 → ℤ) × (Fin n → ℤ)) :
    ‖(fun l : Fin 2 ↦ (z.1 l : ℝ), fun i : Fin n ↦ (z.2 i : ℝ))‖ = ‖z‖ := by
  have h1 : ‖fun l : Fin 2 ↦ (z.1 l : ℝ)‖ = ‖z.1‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
      simpa [Int.norm_eq_abs] using norm_le_pi_norm z.1 j)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
      simpa [Int.norm_eq_abs] using norm_le_pi_norm (fun l : Fin 2 ↦ (z.1 l : ℝ)) j)
  have h2 : ‖fun i : Fin n ↦ (z.2 i : ℝ)‖ = ‖z.2‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
      simpa [Int.norm_eq_abs] using norm_le_pi_norm z.2 j)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
      simpa [Int.norm_eq_abs] using norm_le_pi_norm (fun i : Fin n ↦ (z.2 i : ℝ)) j)
  simp [Prod.norm_def, h1, h2]
private theorem exists_dyadic_norm_shift {n₀ : ℕ} (v₁ v₂ : Fin (n₀ + 3) → ℝ)
    (hv₁ : ∀ k, 0 < v₁ k) (hv₂ : ∀ k, 0 < v₂ k)
    (I : Fin (n₀ + 1) → Fin (n₀ + 3) → Set ℝ) (hI_closed : ∀ i k, IsClosed (I i k))
    {B : ℝ} (hB : 1 ≤ B) (hIB : ∀ i k, ∀ t ∈ I i k, |t| ≤ B) (hne : (prodBox I).Nonempty)
    (hlindep : ∀ E ∈ prodBox I, LinearIndependent ℝ (basisFamily (by omega) v₁ v₂ E)) :
    ∃ (η : ℕ) (c_high : ℝ), 1 ≤ c_high ∧ (∀ E ∈ prodBox I, ∀ z, ‖intComb v₁ v₂ E z‖ ≤ c_high * ‖z‖ ∧
        ‖z‖ ≤ (2 : ℝ) ^ η * ‖intComb v₁ v₂ E z‖) := by
  obtain ⟨c_low, hc_low_pos, hlow_all⟩ :
      ∃ c_low > 0, ∀ E ∈ prodBox I, ∀ w, c_low * ‖w‖ ≤ ‖realComb v₁ v₂ E w‖ := by
    have hK_eq : prodBox I = Set.univ.pi fun i ↦ Set.univ.pi fun k ↦ I i k := by
      ext E; simp [prodBox]
    have hK_cpt : IsCompact (prodBox I) := hK_eq ▸ isCompact_univ_pi fun i ↦
      isCompact_univ_pi fun k ↦
        isCompact_Icc.of_isClosed_subset (hI_closed i k) fun t ht ↦ abs_le.mp (hIB i k t ht)
    let Sph : Set ((Fin 2 → ℝ) × (Fin (n₀ + 1) → ℝ)) := Metric.sphere 0 1
    have hSph_ne : Sph.Nonempty := ⟨(![(1 : ℝ), 0], 0), by
      simp only [Sph, Metric.mem_sphere, dist_zero_right, Prod.norm_def, norm_zero]
      have h1 : ‖![(1 : ℝ), 0]‖ = 1 := le_antisymm
        ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l ↦ by fin_cases l <;> norm_num)
        (by simpa using norm_le_pi_norm (![(1 : ℝ), 0]) 0)
      rw [h1]; norm_num⟩
    have hcont : Continuous (fun p : (Fin (n₀ + 1) → Fin (n₀ + 3) → ℝ) ×
        ((Fin 2 → ℝ) × (Fin (n₀ + 1) → ℝ)) ↦ ‖realComb v₁ v₂ p.1 p.2‖) := by
      unfold realComb; fun_prop
    obtain ⟨⟨E₀, u₀⟩, ⟨hE₀, hu₀S⟩, hmin⟩ :=
      (hK_cpt.prod (isCompact_sphere 0 1)).exists_isMinOn (hne.prod hSph_ne) hcont.continuousOn
    rw [isMinOn_iff] at hmin
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [Sph] using hu₀S
    refine ⟨‖realComb v₁ v₂ E₀ u₀‖, norm_pos_iff.mpr fun h0 ↦ ?_, fun E hE w ↦ ?_⟩
    · obtain ⟨h1, h2, h3⟩ := eq_zero_of_real_comb_eq_zero (by omega) (hlindep E₀ hE₀) h0
      have hu₀0 : u₀ = 0 := Prod.ext (funext fun l ↦ by fin_cases l <;> assumption) h3
      simp [hu₀0] at hu₀_norm
    · by_cases hw : w = 0
      · simp [hw]
      · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have hwS : ‖w‖⁻¹ • w ∈ Sph := by simp [Sph, norm_smul, inv_mul_cancel₀ hwn.ne']
        have hle := hmin (E, ‖w‖⁻¹ • w) ⟨hE, hwS⟩
        have hsmul : realComb v₁ v₂ E (‖w‖⁻¹ • w) = ‖w‖⁻¹ • realComb v₁ v₂ E w := by
          ext k
          simp only [realComb, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Finset.sum_apply, mul_assoc, ← Finset.mul_sum]; ring
        rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn)] at hle
        rw [mul_comm]; exact (le_inv_mul_iff₀ hwn).mp hle
  let c_high : ℝ := ∑ k : Fin (n₀ + 3), (v₁ k + v₂ k + ((n₀ + 1 : ℕ) : ℝ) * B)
  have hc_high_ge1 : 1 ≤ c_high := by
    have h0 := Finset.single_le_sum (f := fun j ↦ v₁ j + v₂ j + ((n₀ + 1 : ℕ) : ℝ) * B)
      (fun j _ ↦ by linarith [hv₁ j, hv₂ j, show (0 : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) * B by positivity])
      (Finset.mem_univ (0 : Fin (n₀ + 3)))
    have h1 : (1 : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) * B := by
      nlinarith [show (1 : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n₀]
    linarith [hv₁ 0, hv₂ 0]
  have hupp_all : ∀ E ∈ prodBox I, ∀ w, ‖realComb v₁ v₂ E w‖ ≤ c_high * ‖w‖ := fun E hE w ↦ by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
    have hw0 : |w.1 0| ≤ ‖w‖ := (norm_le_pi_norm w.1 0).trans (norm_fst_le w)
    have hw1 : |w.1 1| ≤ ‖w‖ := (norm_le_pi_norm w.1 1).trans (norm_fst_le w)
    have hsumE := abs_sum_mul_le w.2 (fun i ↦ E i k) (norm_nonneg w)
      (fun i ↦ (norm_le_pi_norm w.2 i).trans (norm_snd_le w)) (fun i ↦ hIB i k _ (hE i k))
    have hcoord : ‖realComb v₁ v₂ E w k‖ ≤ (v₁ k + v₂ k + ((n₀ + 1 : ℕ) : ℝ) * B) * ‖w‖ := by
      simp only [realComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Real.norm_eq_abs]
      have htri := (abs_add_le (w.1 0 * v₁ k + w.1 1 * v₂ k) (∑ i, w.2 i * E i k)).trans
        (add_le_add (abs_add_le (w.1 0 * v₁ k) (w.1 1 * v₂ k)) le_rfl)
      rw [abs_mul, abs_mul, abs_of_pos (hv₁ k), abs_of_pos (hv₂ k)] at htri
      nlinarith [hv₁ k, hv₂ k]
    have hk_le := Finset.single_le_sum (f := fun j ↦ v₁ j + v₂ j + ((n₀ + 1 : ℕ) : ℝ) * B)
      (fun j _ ↦ by linarith [hv₁ j, hv₂ j,
        show (0 : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) * B by positivity]) (Finset.mem_univ k)
    exact hcoord.trans (mul_le_mul_of_nonneg_right hk_le (norm_nonneg w))
  obtain ⟨η, hη⟩ := exists_nat_gt (1 / c_low)
  have hcl : 1 ≤ c_low * (2 : ℝ) ^ η := (div_le_iff₀' hc_low_pos).mp
    (hη.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := η)).le))
  refine ⟨η, c_high, hc_high_ge1, fun E hE z ↦ ?_⟩
  rw [intComb_eq_realComb]
  let w : (Fin 2 → ℝ) × (Fin (n₀ + 1) → ℝ) := (fun l ↦ (z.1 l : ℝ), fun i ↦ (z.2 i : ℝ))
  have hwn : ‖w‖ = ‖z‖ := norm_cast_int_pair z
  refine ⟨hwn ▸ hupp_all E hE w, ?_⟩
  calc ‖z‖ ≤ (c_low * (2 : ℝ) ^ η) * ‖w‖ := hwn ▸ le_mul_of_one_le_left (norm_nonneg z) hcl
    _ = (2 : ℝ) ^ η * (c_low * ‖w‖) := by ring
    _ ≤ (2 : ℝ) ^ η * ‖realComb v₁ v₂ E w‖ :=
        mul_le_mul_of_nonneg_left (hlow_all E hE w) (by positivity)
private def parallelepipedSliceSet {n₀ : ℕ} (I : Fin (n₀ + 1) → Fin (n₀ + 3) → Set ℝ)
    (v₁ v₂ : Fin (n₀ + 3) → ℝ) (ε' : ℝ) (i₀ : Fin (n₀ + 3))
    (zV : Fin 2 → ℤ) (zE : Fin (n₀ + 1) → ℤ) (τ₁ : ℕ) (τ' : Fin (n₀ + 2) → ℤ) :
    Set (Fin (n₀ + 1) → Fin (n₀ + 3) → ℝ) :=
  {E | (∀ i k, E i k ∈ I i k) ∧ ∀ j : Fin (n₀ + 2), |intComb v₁ v₂ E (zV, zE) (i₀.succAbove j)| ≤
      (2 : ℝ) ^ (τ' j - dyadicSigma (n₀ + 2) (n₀ + 3) ε' τ₁ + (n₀ + 1 : ℤ))}
private theorem nonempty_parallelepipedSliceSet_imp_mem_validZV {n₀ : ℕ}
    {I : Fin (n₀ + 1) → Fin (n₀ + 3) → Set ℝ} {B : ℝ} (hIB : ∀ i k, ∀ t ∈ I i k, |t| ≤ B)
    {v₁ v₂ : Fin (n₀ + 3) → ℝ} (hv₁ : ∀ k, 0 < v₁ k) {ε' : ℝ} (hε' : 0 < ε')
    {i₀ : Fin (n₀ + 3)} {zV : Fin 2 → ℤ} {zE : Fin (n₀ + 1) → ℤ} {ν τ₁ : ℕ}
    (hτ₁ : (n₀ + 2) ^ 2 + 2 ≤ τ₁) (hzV_norm : ‖zV‖ ≤ (2 : ℝ) ^ (ν + 1))
    {τ' : Fin (n₀ + 2) → ℤ} (hτ' : τ' ∈ tauTupleFinset (n₀ + 1) (n₀ + 3) ε' τ₁)
    (hne : (parallelepipedSliceSet I v₁ v₂ ε' i₀ zV zE τ₁ τ').Nonempty) :
    zV ∈ validZVFinset v₁ v₂ B zE ν := by
  obtain ⟨E, hEI, hE_rem⟩ := hne
  obtain ⟨j₀, hj₀⟩ := exists_le_zero_of_mem_tauTupleFinset (by omega) (by positivity) hτ₁ hτ'
  let k := i₀.succAbove j₀
  have hcomb_le1 : |intComb v₁ v₂ E (zV, zE) k| ≤ 1 := (hE_rem j₀).trans
    (by simpa using (zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).mpr hj₀)
  have hsumE := abs_sum_mul_le (fun i ↦ (zE i : ℝ)) (fun i ↦ E i k) (norm_nonneg zE)
    (fun i ↦ by simpa [Int.norm_eq_abs] using norm_le_pi_norm zE i) (fun i ↦ hIB i k _ (hEI i k))
  let A : ℝ := (zV 0 : ℝ) * v₁ k + (zV 1 : ℝ) * v₂ k
  let S_E : ℝ := ∑ i : Fin (n₀ + 1), (zE i : ℝ) * E i k
  have hcomb_eq : intComb v₁ v₂ E (zV, zE) k = A + S_E := by
    simp [intComb, A, S_E, Pi.add_apply, Finset.sum_apply, zsmul_eq_mul]
  rw [hcomb_eq] at hcomb_le1
  have htri : |A| ≤ |A + S_E| + |S_E| :=
    (by ring_nf : |A| = |(A + S_E) - S_E|).trans_le (abs_sub _ _)
  refine mem_validZVFinset_of_bound (hv₁ k) hzV_norm ?_
  change |A| ≤ ((n₀ + 1 : ℕ) : ℝ) * B * ‖zE‖ + 1; linarith
private theorem volume_parallelepipedSliceSet_le {n₀ : ℕ}
    {I : Fin (n₀ + 1) → Fin (n₀ + 3) → Set ℝ} (hI_meas : ∀ i k, MeasurableSet (I i k))
    {B : ℝ} (hB : 0 ≤ B) (hIB : ∀ i k, ∀ t ∈ I i k, |t| ≤ B)
    (v₁ v₂ : Fin (n₀ + 3) → ℝ) {ε' : ℝ} (hε' : 0 < ε') (i₀ : Fin (n₀ + 3))
    (zV : Fin 2 → ℤ) {T : ℕ} (hT : 1 ≤ T) {zE : Fin (n₀ + 1) → ℤ}
    (hzE : zE ∈ shellZEFinset (n₀ + 1) T) {τ₁ : ℕ} (hτ₁ : (n₀ + 2) ^ 2 + 2 ≤ τ₁)
    {τ' : Fin (n₀ + 2) → ℤ} (hτ' : τ' ∈ tauTupleFinset (n₀ + 1) (n₀ + 3) ε' τ₁) :
    volume (parallelepipedSliceSet I v₁ v₂ ε' i₀ zV zE τ₁ τ') ≤
      ENNReal.ofReal (((2 * B) ^ (n₀ + 1) * ((2 * B) ^ n₀ * 2) ^ (n₀ + 2) *
        (2 : ℝ) ^ ((n₀ + 2) * (n₀ + 1) + (n₀ + 2))) *
          (metricPhi (n₀ + 3) ε' ((2 : ℝ) ^ τ₁) / (2 : ℝ) ^ τ₁) / (T : ℝ) ^ (n₀ + 2)) := by
  let σ := dyadicSigma (n₀ + 2) (n₀ + 3) ε' τ₁
  obtain ⟨-, idx_max, hidx_abs⟩ := norm_eq_of_mem_shellZEFinset hzE
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hy_ne : (zE idx_max : ℝ) ≠ 0 := by rw [← abs_ne_zero, hidx_abs]; exact hT_pos.ne'
  let S₀ : Set (Fin (n₀ + 1) → ℝ) := Set.univ.pi fun i ↦ I i i₀
  let c_fn : Fin (n₀ + 2) → ℝ := fun j ↦
    (zV 0 : ℝ) * v₁ (i₀.succAbove j) + (zV 1 : ℝ) * v₂ (i₀.succAbove j)
  let r_fn : Fin (n₀ + 2) → ℝ := fun j ↦ (2 : ℝ) ^ (τ' j - σ + (n₀ + 1 : ℤ))
  let S_rem : Fin (n₀ + 2) → Set (Fin (n₀ + 1) → ℝ) := fun j ↦
    {r | (∀ i, r i ∈ I i (i₀.succAbove j)) ∧ |c_fn j + ∑ i, (zE i : ℝ) * r i| ≤ r_fn j}
  have hS_rem_meas : ∀ j, MeasurableSet (S_rem j) := fun j ↦ by
    have h1 : MeasurableSet {r : Fin (n₀ + 1) → ℝ | ∀ i, r i ∈ I i (i₀.succAbove j)} := by
      rw [show {r : Fin (n₀ + 1) → ℝ | ∀ i, r i ∈ I i (i₀.succAbove j)} =
        Set.univ.pi fun i ↦ I i (i₀.succAbove j) by ext r; simp]
      exact MeasurableSet.univ_pi fun i ↦ hI_meas i _
    exact h1.inter ((isClosed_Iic (a := r_fn j)).measurableSet.preimage (by fun_prop))
  let S : Fin (n₀ + 3) → Set (Fin (n₀ + 1) → ℝ) := i₀.insertNth S₀ S_rem
  have hS_meas : ∀ k, MeasurableSet (S k) := i₀.forall_iff_succAbove.mpr
    ⟨by simpa [S] using MeasurableSet.univ_pi fun i ↦ hI_meas i i₀,
      fun j ↦ by simpa [S] using hS_rem_meas j⟩
  have hsub : parallelepipedSliceSet I v₁ v₂ ε' i₀ zV zE τ₁ τ' ⊆
      {E | ∀ k : Fin (n₀ + 3), (fun i ↦ E i k) ∈ S k} := fun E ⟨hEI, hE_rem⟩ ↦
    i₀.forall_iff_succAbove.mpr
      ⟨by simp only [S, Fin.insertNth_apply_same, S₀, Set.mem_pi, Set.mem_univ, forall_true_left];
          exact fun i ↦ hEI i i₀,
       fun j ↦ by
          simp only [S, Fin.insertNth_apply_succAbove, S_rem, Set.mem_ofPred_eq]
          exact ⟨fun i ↦ hEI i _,
            by simpa [intComb, c_fn, r_fn, σ, Pi.add_apply, Finset.sum_apply, zsmul_eq_mul] using
              hE_rem j⟩⟩
  have hvol_rem : ∀ j : Fin (n₀ + 2),
      volume (S_rem j) ≤ ENNReal.ofReal ((2 * B) ^ n₀ * (2 * r_fn j / (T : ℝ))) := fun j ↦ by
    have h1 := volume_bounded_fin_slab_le idx_max (fun i ↦ I i (i₀.succAbove j))
      (fun i ↦ hI_meas i _) hB (fun i ↦ hIB i _) (c_fn j) (r_fn j) (fun i ↦ (zE i : ℝ)) hy_ne
    rwa [hidx_abs] at h1
  have hprod_r : ∏ j : Fin (n₀ + 2), r_fn j ≤ (2 : ℝ) ^ ((n₀ + 2) * (n₀ + 1) + (n₀ + 2)) *
      (metricPhi (n₀ + 3) ε' ((2 : ℝ) ^ τ₁) / (2 : ℝ) ^ τ₁) := by
    have hspec := dyadicSigma_spec (m := n₀ + 2) (d := n₀ + 3) (ε' := ε')
      (by omega) (by positivity) hτ₁
    have hsum_exp : ∑ j : Fin (n₀ + 2), (τ' j - σ + (n₀ + 1 : ℤ)) =
        ((n₀ + 2 : ℕ) : ℤ) * (n₀ + 1 : ℤ) + (-(n₀ + 2 : ℤ) * σ) := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, sum_eq_zero_of_mem_tauTupleFinset hτ',
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]; push_cast; ring
    calc ∏ j : Fin (n₀ + 2), r_fn j
        = (2 : ℝ) ^ ((n₀ + 2) * (n₀ + 1)) * (2 : ℝ) ^ (-(n₀ + 2 : ℤ) * σ) := by
          rw [finset_prod_two_zpow, hsum_exp, zpow_add₀ (by norm_num), ← zpow_natCast]; congr 2
      _ ≤ (2 : ℝ) ^ ((n₀ + 2) * (n₀ + 1) + (n₀ + 2)) *
            (metricPhi (n₀ + 3) ε' ((2 : ℝ) ^ τ₁) / (2 : ℝ) ^ τ₁) := by
          rw [pow_add, mul_assoc]; exact mul_le_mul_of_nonneg_left hspec.2.2.2.1 (by positivity)
  calc volume (parallelepipedSliceSet I v₁ v₂ ε' i₀ zV zE τ₁ τ')
      ≤ ∏ k : Fin (n₀ + 3), volume (S k) := (measure_mono hsub).trans_eq (volume_row_sets S hS_meas)
    _ = volume S₀ * ∏ j : Fin (n₀ + 2), volume (S_rem j) := by
        rw [Fin.prod_univ_succAbove _ i₀]; simp [S]
    _ ≤ ENNReal.ofReal ((2 * B) ^ (n₀ + 1)) *
          ∏ j : Fin (n₀ + 2), ENNReal.ofReal ((2 * B) ^ n₀ * (2 * r_fn j / (T : ℝ))) :=
        mul_le_mul' (volume_bounded_pi_le _ hB fun i ↦ hIB i i₀)
          (Finset.prod_le_prod fun j _ ↦ hvol_rem j)
    _ ≤ ENNReal.ofReal (((2 * B) ^ (n₀ + 1) * ((2 * B) ^ n₀ * 2) ^ (n₀ + 2) *
          (2 : ℝ) ^ ((n₀ + 2) * (n₀ + 1) + (n₀ + 2))) *
            (metricPhi (n₀ + 3) ε' ((2 : ℝ) ^ τ₁) / (2 : ℝ) ^ τ₁) / (T : ℝ) ^ (n₀ + 2)) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by dsimp [r_fn]; positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hprod_eq : (∏ j : Fin (n₀ + 2), ((2 * B) ^ n₀ * (2 * r_fn j / (T : ℝ)))) =
            ((2 * B) ^ n₀ * 2) ^ (n₀ + 2) * (∏ j : Fin (n₀ + 2), r_fn j) / (T : ℝ) ^ (n₀ + 2) := by
          simp only [mul_div_assoc', ← mul_assoc, Finset.prod_div_distrib, Finset.prod_mul_distrib,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
        rw [hprod_eq, mul_div_assoc']; refine div_le_div_of_nonneg_right ?_ (by positivity)
        have := mul_le_mul_of_nonneg_left hprod_r
          (by positivity : 0 ≤ (2 * B) ^ (n₀ + 1) * ((2 * B) ^ n₀ * 2) ^ (n₀ + 2))
        linarith
private theorem volume_infinite_forbidden_eq_zero {n₀ : ℕ} (v₁ v₂ : Fin (n₀ + 3) → ℝ)
    (hv₁ : ∀ k, 0 < v₁ k) (hv₂ : ∀ k, 0 < v₂ k)
    (I : Fin (n₀ + 1) → Fin (n₀ + 3) → Set ℝ) (hI_closed : ∀ i k, IsClosed (I i k))
    {B : ℝ} (hB : 1 ≤ B) (hIB : ∀ i k, ∀ t ∈ I i k, |t| ≤ B)
    (hlindep : ∀ E ∈ prodBox I, LinearIndependent ℝ (basisFamily (by omega) v₁ v₂ E))
    {ε' : ℝ} (hε' : 0 < ε') : volume {E ∈ prodBox I | {x ∈ complementLattice v₁ v₂ E |
      x ∉ Submodule.span ℤ {v₁, v₂} ∧ 1 ≤ ‖x‖ ∧
        coordGeomMean x ^ (n₀ + 3) ≤ metricPhi (n₀ + 3) ε' ‖x‖}.Infinite} = 0 := by
  classical
  rcases (prodBox I).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  have hB0 : 0 ≤ B := by linarith
  have hI_meas : ∀ i k, MeasurableSet (I i k) := fun i k ↦ (hI_closed i k).measurableSet
  obtain ⟨η, c_high, hc_high1, hnorm_z⟩ :=
    exists_dyadic_norm_shift v₁ v₂ hv₁ hv₂ I hI_closed hB hIB hne hlindep
  let N_start : ℕ := max ((n₀ + 2) ^ 2 + 2) (η + 2)
  let sliceU (τ₁ : ℕ) (i₀ : Fin (n₀ + 3)) (τ' : Fin (n₀ + 2) → ℤ) :=
    ⋃ T ∈ Finset.Icc (1 : ℕ) (2 ^ (τ₁ + η + 1)), ⋃ zE ∈ shellZEFinset (n₀ + 1) T,
      ⋃ zV ∈ validZVFinset v₁ v₂ B zE (τ₁ + η), parallelepipedSliceSet I v₁ v₂ ε' i₀ zV zE τ₁ τ'
  let M_seq : ℕ → Set (Fin (n₀ + 1) → Fin (n₀ + 3) → ℝ) := fun τ₁ ↦
    if τ₁ < N_start then ∅ else ⋃ i₀ ∈ (Finset.univ : Finset (Fin (n₀ + 3))),
      ⋃ τ' ∈ tauTupleFinset (n₀ + 1) (n₀ + 3) ε' τ₁, sliceU τ₁ i₀ τ'
  have hsub_limsup : {E ∈ prodBox I | {x ∈ complementLattice v₁ v₂ E |
      x ∉ Submodule.span ℤ {v₁, v₂} ∧ 1 ≤ ‖x‖ ∧
        coordGeomMean x ^ (n₀ + 3) ≤ metricPhi (n₀ + 3) ε' ‖x‖}.Infinite} ⊆
      limsup M_seq atTop := by
    rintro E ⟨hE_box, hinf⟩; rw [mem_limsup_iff_frequently_mem, frequently_atTop]; intro a
    let a' : ℕ := max a N_start
    have : DiscreteTopology (complementLattice v₁ v₂ E) :=
      discreteTopology_complementLattice (by omega) (hlindep E hE_box)
    obtain ⟨x, ⟨hxΛ, hx_not_span, -, hx_phi⟩, hx_big⟩ :=
      (hinf.sdiff (finite_mem_and_norm_le (complementLattice v₁ v₂ E)
        (c_high * (2 : ℝ) ^ a'))).nonempty
    have hnorm_gt : (2 : ℝ) ^ a' < ‖x‖ := (le_mul_of_one_le_left (by positivity) hc_high1).trans_lt
      (not_le.mp fun hle ↦ hx_big ⟨hxΛ, hle⟩)
    obtain ⟨z₁, z₂, zE, rfl⟩ := (mem_complementLattice_iff (by omega) v₁ v₂ E x).mp hxΛ
    let z₀ : (Fin 2 → ℤ) × (Fin (n₀ + 1) → ℤ) := (![z₁, z₂], zE)
    let x₀ := intComb v₁ v₂ E z₀
    have hzE_ne : zE ≠ 0 := fun h0 ↦
      hx_not_span ((int_comb_mem_span_pair_iff (by omega) (hlindep E hE_box) z₁ z₂ zE).mpr h0)
    let X : ℕ := ⌊‖x₀‖⌋₊
    have hX_ge : 2 ^ a' ≤ X := Nat.le_floor
      (show ((2 ^ a' : ℕ) : ℝ) ≤ ‖x₀‖ by push_cast; exact hnorm_gt.le)
    have h2a_pos : 0 < 2 ^ a' := by positivity
    let τ₁ : ℕ := Nat.log 2 X
    have hτ₁_low_nat : 2 ^ τ₁ ≤ X := Nat.pow_log_le_self 2 (by omega)
    have hτ₁_upp_nat : X < 2 ^ (τ₁ + 1) := Nat.lt_pow_succ_log_self (by decide) X
    have ha'_le : a' ≤ τ₁ := by
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hX_ge.trans_lt hτ₁_upp_nat); omega
    have hτ₁_N : N_start ≤ τ₁ := (le_max_right a N_start).trans ha'_le
    have hτ₁_big : (n₀ + 2) ^ 2 + 2 ≤ τ₁ := (le_max_left _ _).trans hτ₁_N
    have hτ₁_low : (2 : ℝ) ^ τ₁ ≤ ‖x₀‖ :=
      (show (2 : ℝ) ^ τ₁ ≤ (X : ℝ) from by exact_mod_cast hτ₁_low_nat).trans
        (Nat.floor_le (norm_nonneg x₀))
    have hτ₁_upp : ‖x₀‖ < (2 : ℝ) ^ (τ₁ + 1) :=
      (Nat.lt_floor_add_one ‖x₀‖).trans_le (by exact_mod_cast hτ₁_upp_nat)
    have hz₀_upp : ‖z₀‖ < (2 : ℝ) ^ (τ₁ + η + 1) := by
      calc ‖z₀‖ ≤ (2 : ℝ) ^ η * ‖x₀‖ := (hnorm_z E hE_box z₀).2
        _ < (2 : ℝ) ^ η * (2 : ℝ) ^ (τ₁ + 1) := mul_lt_mul_of_pos_left hτ₁_upp (by positivity)
        _ = (2 : ℝ) ^ (τ₁ + η + 1) := by rw [← pow_add]; congr 1; omega
    obtain ⟨i₀, -, hi₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun k ↦ |x₀ k|) Finset.univ_nonempty
    have hi₀_eq : |x₀ i₀| = ‖x₀‖ := le_antisymm (norm_le_pi_norm x₀ i₀)
      ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun k ↦ hi₀_max k (Finset.mem_univ k))
    have hx₀_prod : ∏ k : Fin (n₀ + 3), |x₀ k| ≤ metricPhi (n₀ + 3) ε' ‖x₀‖ :=
      (coordGeomMean_pow_eq_prod (by omega) x₀).symm.trans_le hx_phi
    have hu_prod : (∏ j : Fin (n₀ + 2), |x₀ (i₀.succAbove j)|) ≤
        metricPhi (n₀ + 3) ε' ((2 : ℝ) ^ τ₁) / (2 : ℝ) ^ τ₁ := by
      rw [le_div_iff₀' (by positivity)]
      calc (2 : ℝ) ^ τ₁ * ∏ j : Fin (n₀ + 2), |x₀ (i₀.succAbove j)|
          ≤ |x₀ i₀| * ∏ j : Fin (n₀ + 2), |x₀ (i₀.succAbove j)| :=
            mul_le_mul_of_nonneg_right (hi₀_eq ▸ hτ₁_low)
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        _ = ∏ k : Fin (n₀ + 3), |x₀ k| := (Fin.prod_univ_succAbove (fun k ↦ |x₀ k|) i₀).symm
        _ ≤ metricPhi (n₀ + 3) ε' ((2 : ℝ) ^ τ₁) := hx₀_prod.trans
            (metricPhi_anti (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hτ₁_low)
    obtain ⟨τ', hτ'_mem, hτ'_cov⟩ := exists_mem_tauTupleFinset_parallelepiped (ε' := ε') (by omega)
      (by positivity) hτ₁_big (fun j ↦ (norm_le_pi_norm x₀ _).trans hτ₁_upp.le) hu_prod
    have hE_slice : E ∈ parallelepipedSliceSet I v₁ v₂ ε' i₀ z₀.1 z₀.2 τ₁ τ' := ⟨hE_box, hτ'_cov⟩
    obtain ⟨T, hT_Icc, hz2_shell⟩ := exists_mem_shellZEFinset (by omega) hzE_ne
      ((norm_snd_le z₀).trans_lt hz₀_upp)
    have hz1_valid : z₀.1 ∈ validZVFinset v₁ v₂ B z₀.2 (τ₁ + η) :=
      nonempty_parallelepipedSliceSet_imp_mem_validZV hIB hv₁ hε' hτ₁_big
        ((norm_fst_le z₀).trans hz₀_upp.le) hτ'_mem ⟨E, hE_slice⟩
    refine ⟨τ₁, (le_max_left a N_start).trans ha'_le, ?_⟩
    simp only [M_seq, sliceU, not_lt.mpr hτ₁_N, ↓reduceIte]
    exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_univ i₀, Set.mem_iUnion₂.mpr ⟨τ', hτ'_mem,
      Set.mem_iUnion₂.mpr ⟨T, hT_Icc, Set.mem_iUnion₂.mpr ⟨z₀.2, hz2_shell,
      Set.mem_iUnion₂.mpr ⟨z₀.1, hz1_valid, hE_slice⟩⟩⟩⟩⟩
  refine measure_mono_null hsub_limsup (measure_limsup_atTop_eq_zero ?_)
  let C_vol : ℝ := (2 * B) ^ (n₀ + 1) * ((2 * B) ^ n₀ * 2) ^ (n₀ + 2) *
    (2 : ℝ) ^ ((n₀ + 2) * (n₀ + 1) + (n₀ + 2))
  let C_ZV : ℝ := ∑ k : Fin (n₀ + 3), 3 * (2 * (((n₀ + 1 : ℕ) : ℝ) * B + 1) / v₁ k + 2)
  let C_ZE : ℝ := 2 * ((n₀ + 1 : ℕ) : ℝ) * (3 : ℝ) ^ n₀
  let C_T : ℝ := (3 * ((n₀ + 1 : ℕ) : ℝ) * ((⌈((n₀ + 3 : ℕ) : ℝ) + ε'⌉₊ : ℝ) + 4)) ^ (n₀ + 1)
  let C_log : ℝ := ((Real.log 2) ^ (((n₀ + 3 : ℕ) : ℝ) + ε'))⁻¹
  let C_final : ℝ := ((n₀ + 3 : ℕ) : ℝ) * C_T * (2 ^ (n₀ + 1) : ℝ) *
    (2 : ℝ) ^ (η + 1) * C_vol * C_ZV * C_ZE * 2 * C_log
  have hC_ZV_nn : 0 ≤ C_ZV := Finset.sum_nonneg fun k _ ↦ by
    have : 0 ≤ 2 * (((n₀ + 1 : ℕ) : ℝ) * B + 1) / v₁ k := div_nonneg (by positivity) (hv₁ k).le
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_log_nn : 0 ≤ C_log := inv_nonneg.mpr (Real.rpow_nonneg hlog2.le _)
  have hC_final_nn : 0 ≤ C_final := by positivity
  have hM_bound : ∀ τ₁ : ℕ, volume (M_seq τ₁) ≤
      ENNReal.ofReal C_final * ENNReal.ofReal ((τ₁ : ℝ) ^ (-1 - ε')) := fun τ₁ ↦ by
    by_cases hlt : τ₁ < N_start
    · simp [M_seq, hlt]
    have hτ₁_N : N_start ≤ τ₁ := not_lt.mp hlt
    have hτ₁_big : (n₀ + 2) ^ 2 + 2 ≤ τ₁ := (le_max_left _ _).trans hτ₁_N
    have hτ₁_η : η + 2 ≤ τ₁ := (le_max_right _ _).trans hτ₁_N
    have hτ₁_pos : (0 : ℝ) < (τ₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    let U_inner : ℝ := C_vol * C_ZV * C_ZE * 2 * (2 : ℝ) ^ (η + 1) *
      metricPhi (n₀ + 3) ε' ((2 : ℝ) ^ τ₁) * (τ₁ : ℝ)
    have hphi_pos : 0 < metricPhi (n₀ + 3) ε' ((2 : ℝ) ^ τ₁) :=
      metricPhi_pos_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hU_nn : 0 ≤ U_inner := by positivity
    have hinner : ∀ (i₀ : Fin (n₀ + 3)), ∀ τ' ∈ tauTupleFinset (n₀ + 1) (n₀ + 3) ε' τ₁,
        volume (sliceU τ₁ i₀ τ') ≤ ENNReal.ofReal U_inner := fun i₀ τ' hτ'_mem ↦ by
      let A_τ : ℝ := metricPhi (n₀ + 3) ε' ((2 : ℝ) ^ τ₁) / (2 : ℝ) ^ τ₁
      have hA_τ_nn : 0 ≤ A_τ := div_nonneg hphi_pos.le (by positivity)
      have hfor_T : ∀ T ∈ Finset.Icc (1 : ℕ) (2 ^ (τ₁ + η + 1)),
          volume (⋃ zE ∈ shellZEFinset (n₀ + 1) T, ⋃ zV ∈ validZVFinset v₁ v₂ B zE (τ₁ + η),
            parallelepipedSliceSet I v₁ v₂ ε' i₀ zV zE τ₁ τ') ≤
          ENNReal.ofReal (C_vol * C_ZV * C_ZE * (2 : ℝ) ^ (τ₁ + η + 1) * A_τ * (1 / (T : ℝ))) := by
        intro T hT_mem
        have hT1 : 1 ≤ T := (Finset.mem_Icc.mp hT_mem).1
        have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
        refine (measure_biUnion_ofReal_le _ _
          (c := C_vol * C_ZV * (2 : ℝ) ^ (τ₁ + η + 1) * A_τ / (T : ℝ) ^ (n₀ + 1)) (by positivity)
          (card_shellZEFinset_le (n₀ + 1) T hT1) fun zE hzE_mem ↦ ?_).trans_eq
            (congrArg ENNReal.ofReal ?_)
        · have hzE_norm : ‖zE‖ = (T : ℝ) := (norm_eq_of_mem_shellZEFinset hzE_mem).1
          have hzE_ge1 : 1 ≤ ‖zE‖ := by rw [hzE_norm]; exact_mod_cast hT1
          have hcard : ((validZVFinset v₁ v₂ B zE (τ₁ + η)).card : ℝ) ≤
              C_ZV * (2 : ℝ) ^ (τ₁ + η + 1) * (T : ℝ) := by
            have h := card_validZVFinset_le (v₂ := v₂) hv₁ hB0 hzE_ge1 (τ₁ + η); rwa [hzE_norm] at h
          refine (measure_biUnion_ofReal_le _ _ (by positivity) hcard fun zV _ ↦
            volume_parallelepipedSliceSet_le hI_meas hB0 hIB v₁ v₂ hε' i₀ zV hT1
              hzE_mem hτ₁_big hτ'_mem).trans_eq (congrArg ENNReal.ofReal ?_)
          change (C_ZV * (2 : ℝ) ^ (τ₁ + η + 1) * (T : ℝ)) * (C_vol * A_τ / (T : ℝ) ^ (n₀ + 2)) = _
          rw [pow_succ (T : ℝ) (n₀ + 1)]; field_simp [hT_pos.ne']
        · change (C_ZE * (T : ℝ) ^ n₀) * _ = _
          rw [pow_succ (T : ℝ) n₀]; field_simp [hT_pos.ne']
      calc volume (sliceU τ₁ i₀ τ')
          ≤ ∑ T ∈ Finset.Icc (1 : ℕ) (2 ^ (τ₁ + η + 1)), ENNReal.ofReal
              (C_vol * C_ZV * C_ZE * (2 : ℝ) ^ (τ₁ + η + 1) * A_τ * (1 / (T : ℝ))) :=
            (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hfor_T)
        _ ≤ ENNReal.ofReal U_inner := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun T _ ↦ by positivity), ← Finset.mul_sum]
            refine ENNReal.ofReal_le_ofReal ?_
            have hharm : ∑ T ∈ Finset.Icc (1 : ℕ) (2 ^ (τ₁ + η + 1)), (1 : ℝ) / (T : ℝ) ≤
                2 * (τ₁ : ℝ) := by
              have h1 := sum_inv_Icc_two_pow_le (τ₁ + η + 1)
              have hη_le : (η : ℝ) + 2 ≤ (τ₁ : ℝ) := by exact_mod_cast hτ₁_η
              push_cast at h1; linarith
            have hA_eq : (2 : ℝ) ^ (τ₁ + η + 1) * A_τ =
                (2 : ℝ) ^ (η + 1) * metricPhi (n₀ + 3) ε' ((2 : ℝ) ^ τ₁) := by
              dsimp [A_τ]; rw [show τ₁ + η + 1 = τ₁ + (η + 1) by omega, pow_add]
              field_simp [pow_ne_zero τ₁ (two_ne_zero : (2 : ℝ) ≠ 0)]
            calc C_vol * C_ZV * C_ZE * (2 : ℝ) ^ (τ₁ + η + 1) * A_τ *
                  ∑ T ∈ Finset.Icc (1 : ℕ) (2 ^ (τ₁ + η + 1)), (1 : ℝ) / (T : ℝ)
                = (C_vol * C_ZV * C_ZE * (2 : ℝ) ^ (η + 1) * metricPhi (n₀ + 3) ε' ((2 : ℝ) ^ τ₁)) *
                    ∑ T ∈ Finset.Icc (1 : ℕ) (2 ^ (τ₁ + η + 1)), (1 : ℝ) / (T : ℝ) := by
                  linarith [congrArg (fun u ↦ C_vol * C_ZV * C_ZE * u *
                    ∑ T ∈ Finset.Icc (1 : ℕ) (2 ^ (τ₁ + η + 1)), (1 : ℝ) / (T : ℝ)) hA_eq]
              _ ≤ (C_vol * C_ZV * C_ZE * (2 : ℝ) ^ (η + 1) *
                    metricPhi (n₀ + 3) ε' ((2 : ℝ) ^ τ₁)) * (2 * (τ₁ : ℝ)) :=
                  mul_le_mul_of_nonneg_left hharm (by positivity)
              _ = U_inner := by dsimp [U_inner]; ring
    have hcard_τ : ((tauTupleFinset (n₀ + 1) (n₀ + 3) ε' τ₁).card : ℝ) ≤
        C_T * (2 ^ (n₀ + 1) : ℝ) * (τ₁ : ℝ) ^ (n₀ + 1) := by
      have hτ₁1 : (τ₁ : ℝ) + 1 ≤ 2 * (τ₁ : ℝ) := by
        linarith [show (1 : ℝ) ≤ (τ₁ : ℝ) from by exact_mod_cast (by omega : 1 ≤ τ₁)]
      calc ((tauTupleFinset (n₀ + 1) (n₀ + 3) ε' τ₁).card : ℝ)
          ≤ C_T * ((τ₁ : ℝ) + 1) ^ (n₀ + 1) :=
            card_tauTupleFinset_le (n := n₀ + 1) (d := n₀ + 3) (ε' := ε')
              (by omega) (by positivity) hτ₁_big
        _ ≤ C_T * (2 * (τ₁ : ℝ)) ^ (n₀ + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hτ₁1 _) (by positivity)
        _ = C_T * (2 ^ (n₀ + 1) : ℝ) * (τ₁ : ℝ) ^ (n₀ + 1) := by rw [mul_pow, ← mul_assoc]
    have hphi_bound : metricPhi (n₀ + 3) ε' ((2 : ℝ) ^ τ₁) ≤
        C_log * (τ₁ : ℝ) ^ (-(((n₀ + 3 : ℕ) : ℝ) + ε')) := by
      have hlog_ge : Real.log 2 * (τ₁ : ℝ) ≤ Real.log (1 + (2 : ℝ) ^ τ₁) := by
        rw [mul_comm, ← Real.log_pow]; exact Real.log_le_log (by positivity) (by linarith)
      have hrpow_ge := Real.rpow_le_rpow (by positivity) hlog_ge
        (by positivity : 0 ≤ ((n₀ + 3 : ℕ) : ℝ) + ε')
      rw [Real.mul_rpow hlog2.le hτ₁_pos.le] at hrpow_ge
      refine (one_div_le_one_div_of_le (by positivity) hrpow_ge).trans_eq ?_
      dsimp [C_log]; rw [Real.rpow_neg hτ₁_pos.le, one_div, mul_inv]
    simp only [M_seq, hlt, ↓reduceIte]
    refine (measure_biUnion_ofReal_le _ _ (by positivity)
      (by simp : ((Finset.univ : Finset (Fin (n₀ + 3))).card : ℝ) ≤ ((n₀ + 3 : ℕ) : ℝ))
      fun i₀ _ ↦ measure_biUnion_ofReal_le _ _ hU_nn hcard_τ (hinner i₀)).trans ?_
    rw [← ENNReal.ofReal_mul hC_final_nn]; refine ENNReal.ofReal_le_ofReal ?_
    have hexp_τ : (τ₁ : ℝ) ^ (n₀ + 2) * (τ₁ : ℝ) ^ (-(((n₀ + 3 : ℕ) : ℝ) + ε')) =
        (τ₁ : ℝ) ^ (-1 - ε') := by
      rw [← Real.rpow_natCast (τ₁ : ℝ) (n₀ + 2), ← Real.rpow_add hτ₁_pos]; congr 1; push_cast; ring
    calc ((n₀ + 3 : ℕ) : ℝ) * ((C_T * (2 ^ (n₀ + 1) : ℝ) * (τ₁ : ℝ) ^ (n₀ + 1)) * U_inner)
        = (((n₀ + 3 : ℕ) : ℝ) * C_T * (2 ^ (n₀ + 1) : ℝ) * (2 : ℝ) ^ (η + 1) *
            C_vol * C_ZV * C_ZE * 2 * (τ₁ : ℝ) ^ (n₀ + 2)) *
              metricPhi (n₀ + 3) ε' ((2 : ℝ) ^ τ₁) := by
          dsimp [U_inner]; rw [pow_succ (τ₁ : ℝ) (n₀ + 1)]; ring
      _ ≤ (((n₀ + 3 : ℕ) : ℝ) * C_T * (2 ^ (n₀ + 1) : ℝ) * (2 : ℝ) ^ (η + 1) *
            C_vol * C_ZV * C_ZE * 2 * (τ₁ : ℝ) ^ (n₀ + 2)) *
              (C_log * (τ₁ : ℝ) ^ (-(((n₀ + 3 : ℕ) : ℝ) + ε'))) :=
          mul_le_mul_of_nonneg_left hphi_bound (by positivity)
      _ = C_final * (τ₁ : ℝ) ^ (-1 - ε') := by rw [← hexp_τ]; dsimp [C_final]; ring
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hM_bound)
  rw [ENNReal.tsum_mul_left]; refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  have hsum : Summable (fun ν : ℕ ↦ (ν : ℝ) ^ (-1 - ε')) := by rw [Real.summable_nat_rpow]; linarith
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun ν ↦ Real.rpow_nonneg (Nat.cast_nonneg ν) _) hsum]
  exact ENNReal.ofReal_ne_top
private theorem exists_pos_const_of_finite_forbidden {d : ℕ} (hd : 3 ≤ d)
    {v₁ v₂ : Fin d → ℝ} {E : Fin (d - 2) → Fin d → ℝ}
    (hlindep : LinearIndependent ℝ (basisFamily hd v₁ v₂ E)) {ε : ℝ}
    (hfin : {x ∈ complementLattice v₁ v₂ E | x ∉ Submodule.span ℤ {v₁, v₂} ∧ 1 ≤ ‖x‖ ∧
      coordGeomMean x ^ d ≤ metricPhi d ((d : ℝ) * ε) ‖x‖}.Finite) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ complementLattice v₁ v₂ E, x ∉ Submodule.span ℤ {v₁, v₂} →
      c / (Real.log (1 + ‖x‖)) ^ (1 + ε) < coordGeomMean x := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hgm_pos : ∀ x ∈ complementLattice v₁ v₂ E, x ∉ Submodule.span ℤ {v₁, v₂} →
      0 < coordGeomMean x := fun x hxΛ hx_not ↦ by
    have hx_ne : x ≠ 0 := fun h0 ↦ hx_not (h0 ▸ zero_mem _)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    refine lt_of_le_of_ne (coordGeomMean_nonneg x) fun hgm0 ↦ ?_
    obtain ⟨z₁, z₂, zE, hxeq⟩ := (mem_complementLattice_iff hd v₁ v₂ E x).mp hxΛ
    have hzE_ne : zE ≠ 0 := fun h0 ↦
      hx_not (hxeq ▸ (int_comb_mem_span_pair_iff hd hlindep z₁ z₂ zE).mpr h0)
    let U : ℝ := 1 + ∑ y ∈ hfin.toFinset, ‖y‖
    have hU_ge1 : 1 ≤ U := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    obtain ⟨k, hk⟩ := exists_nat_gt (U / ‖x‖)
    let m : ℤ := ((k + 1 : ℕ) : ℤ)
    have hm_gt : U < ‖m • x‖ := by
      rw [← Int.cast_smul_eq_zsmul ℝ m x, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ))]
      exact (div_lt_iff₀ hx_pos).mp (hk.trans_le (by dsimp [m]; exact_mod_cast Nat.le_succ k))
    have hm_not : m • x ∉ Submodule.span ℤ {v₁, v₂} := by
      have hm_comb : m • x = (m * z₁) • v₁ + (m * z₂) • v₂ + ∑ i, (m * zE i) • E i := by
        rw [hxeq, smul_add, smul_add, Finset.smul_sum]; simp only [mul_smul]
      rw [hm_comb, int_comb_mem_span_pair_iff hd hlindep]
      intro hm0; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hzE_ne
      exact mul_ne_zero (by omega : m ≠ 0) hi₀ (congrFun hm0 i₀)
    have hm_in : m • x ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨Submodule.smul_mem _ m hxΛ,
      hm_not, hU_ge1.trans hm_gt.le, by
        rw [coordGeomMean_zsmul hd1, ← hgm0, mul_zero, zero_pow (by omega)]
        exact (metricPhi_pos_of_one_le (hU_ge1.trans hm_gt.le)).le⟩
    have hm_le := Finset.single_le_sum (f := fun y : Fin d → ℝ ↦ ‖y‖)
      (fun y _ ↦ norm_nonneg y) hm_in
    dsimp [U] at hm_gt; linarith
  have : DiscreteTopology (complementLattice v₁ v₂ E) :=
    discreteTopology_complementLattice hd hlindep
  let T_set := {x ∈ complementLattice v₁ v₂ E | x ∉ Submodule.span ℤ {v₁, v₂} ∧ 1 ≤ ‖x‖ ∧
      coordGeomMean x ^ d ≤ metricPhi d ((d : ℝ) * ε) ‖x‖} ∪
    {x ∈ complementLattice v₁ v₂ E | x ∉ Submodule.span ℤ {v₁, v₂} ∧ ‖x‖ ≤ 1}
  have hT_fin : T_set.Finite := hfin.union
    ((finite_mem_and_norm_le (complementLattice v₁ v₂ E) 1).subset fun _ hx ↦ ⟨hx.1, hx.2.2⟩)
  let q : (Fin d → ℝ) → ℝ := fun x ↦ (1 / 2) * coordGeomMean x * (Real.log (1 + ‖x‖)) ^ (1 + ε)
  have hq_pos : ∀ x ∈ T_set, 0 < q x := fun x hxT ↦ by
    have hx_mem : x ∈ complementLattice v₁ v₂ E ∧ x ∉ Submodule.span ℤ {v₁, v₂} := by
      rcases hxT with h1 | h1 <;> exact ⟨h1.1, h1.2.1⟩
    have hx_ne : x ≠ 0 := fun h0 ↦ hx_mem.2 (h0 ▸ zero_mem _)
    exact mul_pos (mul_pos (by norm_num) (hgm_pos x hx_mem.1 hx_mem.2))
      (Real.rpow_pos_of_pos (Real.log_pos (by linarith [norm_pos_iff.mpr hx_ne])) _)
  let c : ℝ := if hne : hT_fin.toFinset.Nonempty then
      min 1 ((hT_fin.toFinset.image q).min' (hne.image q)) else 1
  have hc_pos : 0 < c := by
    dsimp [c]; split_ifs with hne
    · obtain ⟨y, hy_mem, hy_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image q))
      exact lt_min zero_lt_one (hy_eq ▸ hq_pos y (hT_fin.mem_toFinset.mp hy_mem))
    · exact zero_lt_one
  have hc_le1 : c ≤ 1 := by dsimp [c]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  refine ⟨c, hc_pos, fun x hxΛ hx_not ↦ ?_⟩
  have hx_ne : x ≠ 0 := fun h0 ↦ hx_not (h0 ▸ zero_mem _)
  have hlog_pos : 0 < Real.log (1 + ‖x‖) := Real.log_pos (by linarith [norm_pos_iff.mpr hx_ne])
  have hrpow_pos : 0 < (Real.log (1 + ‖x‖)) ^ (1 + ε) := Real.rpow_pos_of_pos hlog_pos _
  by_cases hxT : x ∈ T_set
  · have hne : hT_fin.toFinset.Nonempty := ⟨x, hT_fin.mem_toFinset.mpr hxT⟩
    have hc_le_q : c ≤ q x := by
      dsimp [c]; split_ifs
      exact (min_le_right _ _).trans
        (Finset.min'_le _ _ (Finset.mem_image_of_mem q (hT_fin.mem_toFinset.mpr hxT)))
    calc c / (Real.log (1 + ‖x‖)) ^ (1 + ε)
        ≤ q x / (Real.log (1 + ‖x‖)) ^ (1 + ε) := div_le_div_of_nonneg_right hc_le_q hrpow_pos.le
      _ = (1 / 2) * coordGeomMean x := mul_div_cancel_right₀ _ hrpow_pos.ne'
      _ < coordGeomMean x := by linarith [hgm_pos x hxΛ hx_not]
  · have hnorm_gt1 : 1 < ‖x‖ := not_le.mp fun hle ↦ hxT (Or.inr ⟨hxΛ, hx_not, hle⟩)
    have hgt_phi : metricPhi d ((d : ℝ) * ε) ‖x‖ < coordGeomMean x ^ d :=
      not_le.mp fun hle ↦ hxT (Or.inl ⟨hxΛ, hx_not, hnorm_gt1.le, hle⟩)
    have hphi_rpow : (metricPhi d ((d : ℝ) * ε) ‖x‖) ^ ((1 : ℝ) / (d : ℝ)) =
        1 / (Real.log (1 + ‖x‖)) ^ (1 + ε) := by
      dsimp [metricPhi]; rw [one_div, one_div, Real.inv_rpow (by positivity),
        ← Real.rpow_mul hlog_pos.le]; field_simp [hd_pos.ne']
    have hgm_pow : (coordGeomMean x ^ d) ^ ((1 : ℝ) / (d : ℝ)) = coordGeomMean x := by
      rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (coordGeomMean_nonneg x),
        mul_one_div_cancel hd_pos.ne', Real.rpow_one]
    have hlt_gm : 1 / (Real.log (1 + ‖x‖)) ^ (1 + ε) < coordGeomMean x := by
      rw [← hphi_rpow, ← hgm_pow]
      exact Real.rpow_lt_rpow (metricPhi_pos_of_one_le hnorm_gt1.le).le hgt_phi (by positivity)
    exact (div_le_div_of_nonneg_right hc_le1 hrpow_pos.le).trans_lt hlt_gm
private theorem ae_exists_pos_const_of_prodBox {d : ℕ} (hd : 3 ≤ d)
    (v₁ v₂ : Fin d → ℝ) (hv₁ : ∀ j : Fin d, 0 < v₁ j) (hv₂ : ∀ j : Fin d, 0 < v₂ j)
    (I : Fin (d - 2) → Fin d → Set ℝ) (hI_closed : ∀ i j, IsClosed (I i j))
    {B : ℝ} (hB : 1 ≤ B) (hIB : ∀ i j, ∀ t ∈ I i j, |t| ≤ B)
    (hlindep : ∀ E ∈ prodBox I, LinearIndependent ℝ (basisFamily hd v₁ v₂ E)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ E ∂(MeasureTheory.volume.restrict (prodBox I)), ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ complementLattice v₁ v₂ E, x ∉ Submodule.span ℤ {v₁, v₂} →
        c / (Real.log (1 + ‖x‖)) ^ (1 + ε) < coordGeomMean x := by
  obtain ⟨n₀, rfl⟩ : ∃ n₀ : ℕ, d = n₀ + 3 := ⟨d - 3, by omega⟩
  have hK_meas : MeasurableSet (prodBox I) := by
    rw [show prodBox I = Set.univ.pi fun i ↦ Set.univ.pi fun k ↦ I i k by ext E; simp [prodBox]]
    exact MeasurableSet.univ_pi fun i ↦ MeasurableSet.univ_pi fun k ↦ (hI_closed i k).measurableSet
  have hnull := volume_infinite_forbidden_eq_zero v₁ v₂ hv₁ hv₂ I hI_closed hB hIB hlindep
    (show 0 < ((n₀ + 3 : ℕ) : ℝ) * ε by positivity)
  rw [ae_iff, Measure.restrict_apply' hK_meas]
  refine measure_mono_null ?_ hnull; intro E hE
  exact ⟨hE.2, fun hfin ↦ hE.1 (exists_pos_const_of_finite_forbidden hd (hlindep E hE.2) hfin)⟩
/-- Repaired main metric lemma on `unitProductCube b`: for every $\varepsilon > 0$ and
Lebesgue-almost every $\mathbf{E} \in \mathbf{B}$, there exists $c > 0$ such that
$\Pi(\mathbf{x}) > c / \log^{1+\varepsilon}(1 + \|\mathbf{x}\|)$ outside
$\mathbb{Z}\mathbf{v}_1 + \mathbb{Z}\mathbf{v}_2$. -/
theorem ae_exists_pos_const_coordGeomMean_gt_unitProductCube {d : ℕ} (hd : 3 ≤ d)
    (v₁ v₂ : Fin d → ℝ) (hv₁ : ∀ j : Fin d, 0 < v₁ j) (hv₂ : ∀ j : Fin d, 0 < v₂ j)
    (b : Fin (d - 2) → Fin d → ℝ)
    (hlindep : ∀ E ∈ unitProductCube b, LinearIndependent ℝ (basisFamily hd v₁ v₂ E))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ E ∂(MeasureTheory.volume.restrict (unitProductCube b)), ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ complementLattice v₁ v₂ E, x ∉ Submodule.span ℤ {v₁, v₂} →
        c / (Real.log (1 + ‖x‖)) ^ (1 + ε) < coordGeomMean x := by
  let I : Fin (d - 2) → Fin d → Set ℝ := fun i j ↦ Set.Icc (b i j) (b i j + 1)
  have hIB : ∀ i j, ∀ t ∈ I i j, |t| ≤ ‖b‖ + 1 := fun i j t ht ↦ by
    have hij : |b i j| ≤ ‖b‖ := (norm_le_pi_norm (b i) j).trans (norm_le_pi_norm b i)
    exact abs_le.mpr ⟨by linarith [ht.1, neg_abs_le (b i j)],
      by linarith [ht.2, le_abs_self (b i j)]⟩
  exact ae_exists_pos_const_of_prodBox hd v₁ v₂ hv₁ hv₂ I (fun _ _ ↦ isClosed_Icc)
    (le_add_of_nonneg_left (norm_nonneg b)) hIB hlindep hε
/-- Repaired main metric lemma on `absShellProductCube b`: for every $\varepsilon > 0$ and
Lebesgue-almost every $\mathbf{E}$ in `absShellProductCube b`, there exists $c > 0$ such that
$\Pi(\mathbf{x}) > c / \log^{1+\varepsilon}(1 + \|\mathbf{x}\|)$ outside
$\mathbb{Z}\mathbf{v}_1 + \mathbb{Z}\mathbf{v}_2$. -/
theorem ae_exists_pos_const_coordGeomMean_gt_absShellProductCube {d : ℕ} (hd : 3 ≤ d)
    (v₁ v₂ : Fin d → ℝ) (hv₁ : ∀ j : Fin d, 0 < v₁ j) (hv₂ : ∀ j : Fin d, 0 < v₂ j)
    (b : Fin (d - 2) → Fin d → ℝ)
    (hlindep : ∀ E ∈ absShellProductCube b, LinearIndependent ℝ (basisFamily hd v₁ v₂ E))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ E ∂(MeasureTheory.volume.restrict (absShellProductCube b)), ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ complementLattice v₁ v₂ E, x ∉ Submodule.span ℤ {v₁, v₂} →
        c / (Real.log (1 + ‖x‖)) ^ (1 + ε) < coordGeomMean x := by
  let I : Fin (d - 2) → Fin d → Set ℝ := fun i j ↦ abs ⁻¹' Set.Icc (b i j) (b i j + 1)
  have hIB : ∀ i j, ∀ t ∈ I i j, |t| ≤ ‖b‖ + 1 := fun i j t ht ↦ by
    have hij : |b i j| ≤ ‖b‖ := (norm_le_pi_norm (b i) j).trans (norm_le_pi_norm b i)
    linarith [ht.2, le_abs_self (b i j)]
  exact ae_exists_pos_const_of_prodBox hd v₁ v₂ hv₁ hv₂ I
    (fun _ _ ↦ isClosed_Icc.preimage continuous_abs)
    (le_add_of_nonneg_left (norm_nonneg b)) hIB hlindep hε
/-- Pointwise existence consequence of the main metric lemma on `unitProductCube b`. -/
theorem exists_mem_unitProductCube_coordGeomMean_gt {d : ℕ} (hd : 3 ≤ d)
    (v₁ v₂ : Fin d → ℝ) (hv₁ : ∀ j : Fin d, 0 < v₁ j) (hv₂ : ∀ j : Fin d, 0 < v₂ j)
    (b : Fin (d - 2) → Fin d → ℝ)
    (hlindep : ∀ E ∈ unitProductCube b, LinearIndependent ℝ (basisFamily hd v₁ v₂ E))
    {ε : ℝ} (hε : 0 < ε) : ∃ E ∈ unitProductCube b, ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ complementLattice v₁ v₂ E, x ∉ Submodule.span ℤ {v₁, v₂} →
        c / (Real.log (1 + ‖x‖)) ^ (1 + ε) < coordGeomMean x := by
  have hae := ae_exists_pos_const_coordGeomMean_gt_unitProductCube hd v₁ v₂ hv₁ hv₂ b hlindep hε
  have hmem : ∀ᵐ E ∂(volume.restrict (unitProductCube b)), E ∈ unitProductCube b :=
    ae_restrict_mem (measurableSet_unitProductCube b)
  have : Filter.NeBot (MeasureTheory.ae (volume.restrict (unitProductCube b))) :=
    ae_neBot.mpr fun h0 ↦ by
      have h1 : volume (unitProductCube b) = 0 := by
        simpa [Measure.restrict_apply_univ] using congrArg (fun μ ↦ μ Set.univ) h0
      rw [volume_unitProductCube] at h1; exact one_ne_zero h1
  exact (hmem.and hae).exists

/-! ### Erratum counterexample refuting a uniform constant $c(\varepsilon) > 0$ -/
/-- First positive basis vector $\mathbf{v}_1 = (1, 1, 7/12)$ for the $d = 3$ counterexample. -/
noncomputable def erratumV₁ : Fin 3 → ℝ := ![(1 : ℝ), 1, 7 / 12]
/-- Second positive basis vector $\mathbf{v}_2 = (2, 1, 5/6)$ for the $d = 3$ counterexample. -/
noncomputable def erratumV₂ : Fin 3 → ℝ := ![(2 : ℝ), 1, 5 / 6]
/-- Lower corner $\mathbf{b}_1 = (1, 1, 10)$ of the $d = 3$ counterexample cube. -/
def erratumCubeCorner : Fin (3 - 2) → Fin 3 → ℝ := fun _ ↦ ![(1 : ℝ), 1, 10]
theorem erratumV₁_pos : ∀ j : Fin 3, 0 < erratumV₁ j := fun j ↦ by fin_cases j <;> simp [erratumV₁]
theorem erratumV₂_pos : ∀ j : Fin 3, 0 < erratumV₂ j := fun j ↦ by fin_cases j <;> simp [erratumV₂]
theorem linearIndependent_erratum_absShellProductCube : ∀ E ∈ absShellProductCube erratumCubeCorner,
      LinearIndependent ℝ (basisFamily (by decide) erratumV₁ erratumV₂ E) := by
  intro E hE; refine Fintype.linearIndependent_iff.mpr fun w hw ↦ ?_
  rw [sum_basisFamily_eq (by decide) erratumV₁ erratumV₂ E w] at hw
  have h0 : w 0 * 1 + w 1 * 2 + w 2 * E 0 0 = 0 := by
    simpa [erratumV₁, erratumV₂] using congrFun hw 0
  have h1 : w 0 * 1 + w 1 * 1 + w 2 * E 0 1 = 0 := by
    simpa [erratumV₁, erratumV₂] using congrFun hw 1
  have h2 : w 0 * (7 / 12) + w 1 * (5 / 6) + w 2 * E 0 2 = 0 := by
    simpa [erratumV₁, erratumV₂] using congrFun hw 2
  have he0 := abs_le.mp (hE 0 0).2; simp only [erratumCubeCorner, Matrix.cons_val_zero] at he0
  have he1 := abs_le.mp (hE 0 1).2
  simp only [erratumCubeCorner, Matrix.cons_val_one, Matrix.cons_val_zero] at he1
  have he2 : 10 ≤ |E 0 2| := by simpa [erratumCubeCorner] using (hE 0 2).1
  have hdet : w 2 * (E 0 2 - (1 / 3) * E 0 1 - (1 / 4) * E 0 0) = 0 := by linarith
  have hne : E 0 2 - (1 / 3) * E 0 1 - (1 / 4) * E 0 0 ≠ 0 := by
    rcases le_or_gt 0 (E 0 2) with hnn | hneg
    · rw [abs_of_nonneg hnn] at he2; linarith
    · rw [abs_of_neg hneg] at he2; linarith
  have hw2 : w 2 = 0 := (mul_eq_zero.mp hdet).resolve_right hne
  simp only [hw2, zero_mul, add_zero] at h0 h1
  have hw1 : w 1 = 0 := by linarith
  have hw0 : w 0 = 0 := by linarith
  intro k; fin_cases k <;> assumption
theorem linearIndependent_erratum_unitProductCube : ∀ E ∈ unitProductCube erratumCubeCorner,
      LinearIndependent ℝ (basisFamily (by decide) erratumV₁ erratumV₂ E) :=
  fun E hE ↦ linearIndependent_erratum_absShellProductCube E
    (unitProductCube_subset_absShellProductCube
      (fun _ j ↦ by fin_cases j <;> simp [erratumCubeCorner]) hE)
private theorem not_uniform_const_of_superset {S : Set (Fin (3 - 2) → Fin 3 → ℝ)}
    (hS_meas : MeasurableSet S) (hS_sub : unitProductCube erratumCubeCorner ⊆ S) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ᵐ E ∂(MeasureTheory.volume.restrict S),
      ∀ x ∈ complementLattice erratumV₁ erratumV₂ E, x ∉ Submodule.span ℤ {erratumV₁, erratumV₂} →
          c / (Real.log (1 + ‖x‖)) ^ (1 + (1 : ℝ)) < coordGeomMean x := by
  rintro ⟨c, hc_pos, hae⟩
  have hlog23 : 0 < Real.log 23 := Real.log_pos (by norm_num)
  let L : ℝ := c / (Real.log 23) ^ (1 + (1 : ℝ))
  have hL_pos : 0 < L := div_pos hc_pos (Real.rpow_pos_of_pos hlog23 _)
  let δ : ℝ := min (1 / 4) (L ^ 3 / 100)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_qtr : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_L : δ ≤ L ^ 3 / 100 := min_le_right _ _
  let subBox : Set (Fin (3 - 2) → Fin 3 → ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi ![Set.Icc (3 / 2 - δ) (3 / 2 + δ), Set.Icc 1 2, Set.Icc 10 11]
  have hBox_unpack : ∀ E ∈ subBox, (3 / 2 - δ ≤ E 0 0 ∧ E 0 0 ≤ 3 / 2 + δ) ∧
      (1 ≤ E 0 1 ∧ E 0 1 ≤ 2) ∧ (10 ≤ E 0 2 ∧ E 0 2 ≤ 11) := fun E hE ↦
    ⟨by simpa using hE 0 trivial 0 trivial, by simpa using hE 0 trivial 1 trivial,
     by simpa using hE 0 trivial 2 trivial⟩
  have hsub_unit : subBox ⊆ unitProductCube erratumCubeCorner := fun E hE i j ↦ by
    obtain ⟨h0, h1, h2⟩ := hBox_unpack E hE; fin_cases i; fin_cases j
    · simp only [Fin.zero_eta, erratumCubeCorner, Matrix.cons_val_zero]
      exact ⟨by linarith, by linarith⟩
    · simp only [Fin.zero_eta, Fin.mk_one, erratumCubeCorner, Matrix.cons_val_one,
        Matrix.cons_val_zero]; exact ⟨by linarith, by linarith⟩
    · simp only [Fin.zero_eta, Fin.reduceFinMk, erratumCubeCorner, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]; exact ⟨by linarith, by linarith⟩
  have hvol_pos : 0 < volume subBox := by
    rw [volume_pi_pi, Fin.prod_univ_one, volume_pi_pi, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Real.volume_Icc]
    rw [show (3 / 2 + δ) - (3 / 2 - δ) = 2 * δ by ring, show (2 : ℝ) - 1 = 1 by ring,
      show (11 : ℝ) - 10 = 1 by ring, ENNReal.ofReal_one, mul_one, mul_one]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hviol : subBox ⊆ {E | ¬ ∀ x ∈ complementLattice erratumV₁ erratumV₂ E,
      x ∉ Submodule.span ℤ {erratumV₁, erratumV₂} →
        c / (Real.log (1 + ‖x‖)) ^ (1 + (1 : ℝ)) < coordGeomMean x} ∩ S := fun E hE ↦ by
    refine ⟨?_, hS_sub (hsub_unit hE)⟩; push Not
    obtain ⟨hE0, hE1, hE2⟩ := hBox_unpack E hE
    let x : Fin 3 → ℝ := (-3 : ℤ) • erratumV₁ + (0 : ℤ) • erratumV₂ +
      ∑ i : Fin (3 - 2), (2 : ℤ) • E i
    have hxΛ : x ∈ complementLattice erratumV₁ erratumV₂ E :=
      (mem_complementLattice_iff (by decide) erratumV₁ erratumV₂ E x).mpr ⟨-3, 0, fun _ ↦ 2, rfl⟩
    have hx_not : x ∉ Submodule.span ℤ {erratumV₁, erratumV₂} := by
      rw [int_comb_mem_span_pair_iff (by decide)
        (linearIndependent_erratum_unitProductCube E (hsub_unit hE))]
      intro h0; have : (2 : ℤ) = 0 := congrFun h0 0; omega
    have hx_eval : ∀ k : Fin 3, x k = (-3 : ℝ) * erratumV₁ k + 2 * E 0 k := fun k ↦ by
      dsimp only [x]; rw [Fin.sum_univ_one]; simp only [Pi.add_apply, zsmul_eq_mul, Pi.mul_apply]
      norm_num
    have hx0 : |x 0| ≤ 2 * δ := by
      rw [hx_eval 0]; simp only [erratumV₁, Matrix.cons_val_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hx1 : |x 1| ≤ 1 := by
      rw [hx_eval 1]; simp only [erratumV₁, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hx2 : |x 2| ≤ 21 := by
      rw [hx_eval 2]; simp only [erratumV₁, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hx_norm : ‖x‖ ≤ 21 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ by
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Real.norm_eq_abs] <;>
        linarith
    have hx_ne : x ≠ 0 := fun h0 ↦ hx_not (h0 ▸ zero_mem _)
    have hlog_pos : 0 < Real.log (1 + ‖x‖) := Real.log_pos (by linarith [norm_pos_iff.mpr hx_ne])
    have hL_le_rhs : L ≤ c / (Real.log (1 + ‖x‖)) ^ (1 + (1 : ℝ)) :=
      div_le_div_of_nonneg_left hc_pos.le (Real.rpow_pos_of_pos hlog_pos _)
        (Real.rpow_le_rpow hlog_pos.le (Real.log_le_log (by positivity) (by linarith))
          (by norm_num))
    have hprod_lt : (∏ j : Fin 3, |x j|) < L ^ 3 := by
      rw [Fin.prod_univ_three]
      have hmul012 : |x 0| * |x 1| * |x 2| ≤ (2 * δ * 1) * 21 :=
        mul_le_mul (mul_le_mul hx0 hx1 (abs_nonneg _) (by positivity)) hx2
          (abs_nonneg _) (by positivity)
      linarith [show 0 < L ^ 3 by positivity]
    have hgm_lt_L : coordGeomMean x < L := by
      rw [coordGeomMean_def]
      refine (Real.rpow_lt_rpow (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hprod_lt
        (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast L 3, ← Real.rpow_mul hL_pos.le]; norm_num
    exact ⟨x, hxΛ, hx_not, (hgm_lt_L.trans_le hL_le_rhs).le⟩
  have hnull : volume ({E | ¬ ∀ x ∈ complementLattice erratumV₁ erratumV₂ E,
      x ∉ Submodule.span ℤ {erratumV₁, erratumV₂} →
        c / (Real.log (1 + ‖x‖)) ^ (1 + (1 : ℝ)) < coordGeomMean x} ∩ S) = 0 := by
    rw [← Measure.restrict_apply' hS_meas]; exact ae_iff.mp hae
  exact hvol_pos.ne' (measure_mono_null hviol hnull)
/-- Counterexample on `unitProductCube`: for $d = 3$ and $\varepsilon = 1$, there is no uniform
constant $c > 0$ valid for Lebesgue-almost every $\mathbf{E} \in \mathbf{B}$. -/
theorem not_exists_uniform_const_ae_unitProductCube : ¬ ∃ c : ℝ, 0 < c ∧
      ∀ᵐ E ∂(MeasureTheory.volume.restrict (unitProductCube erratumCubeCorner)),
        ∀ x ∈ complementLattice erratumV₁ erratumV₂ E, x ∉ Submodule.span ℤ {erratumV₁, erratumV₂} →
            c / (Real.log (1 + ‖x‖)) ^ (1 + (1 : ℝ)) < coordGeomMean x :=
  not_uniform_const_of_superset (measurableSet_unitProductCube erratumCubeCorner) Subset.rfl
/-- Counterexample on `absShellProductCube`: for $d = 3$ and $\varepsilon = 1$, there is no
uniform constant $c > 0$ valid for Lebesgue-almost every $\mathbf{E} \in \mathbf{B}$. -/
theorem not_exists_uniform_const_ae_absShellProductCube : ¬ ∃ c : ℝ, 0 < c ∧
      ∀ᵐ E ∂(MeasureTheory.volume.restrict (absShellProductCube erratumCubeCorner)),
        ∀ x ∈ complementLattice erratumV₁ erratumV₂ E, x ∉ Submodule.span ℤ {erratumV₁, erratumV₂} →
            c / (Real.log (1 + ‖x‖)) ^ (1 + (1 : ℝ)) < coordGeomMean x :=
  not_uniform_const_of_superset (measurableSet_absShellProductCube erratumCubeCorner)
    (unitProductCube_subset_absShellProductCube
      (fun _ j ↦ by fin_cases j <;> simp [erratumCubeCorner]))

end Papers.arxiv_2603_06016
