/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Terpai, "A note on numerical symmetry
   of the product-zero variety", arXiv:2607.09386 (v1), https://arxiv.org/abs/2607.09386.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Papers.arxiv_2607_09386.LeadingOrder

import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Type-A Quiver Representations, Product-Zero Variety, and Rank Strata (`arXiv:2607.09386`)

This module constructs the canonical complex linear-algebraic and Zariski-topological objects
of Tamás Terpai's *A note on numerical symmetry of the product-zero variety* (`symm.tex`,
`arXiv:2607.09386v1`, Sections 1 and 2):

1. **Quiver representation spaces and gauge action**:
   - `QuiverRep V := ∀ j : Fin n, V j.castSucc →ₗ[ℂ] V j.succ` with `finrank_quiverRep`,
   - `QuiverGauge V := ∀ j : Fin (n + 1), LinearMap.GeneralLinearGroup ℂ (V j)` acting naturally
     on `QuiverRep V` (`MulAction (QuiverGauge V) (QuiverRep V)`),
   - Prefix compositions `prefixComp A k : V 0 →ₗ[ℂ] V k` (`A_k ⋯ A_1`) and their gauge
     equivariance (`prefixComp_smul`).
2. **Product-zero variety and rank strata**:
   - `productZeroVariety V := {A | prefixComp A (Fin.last n) = 0}` (`Σ_{\vec d}`),
   - `rankStratum V r := {A | ∀ j, finrank ℂ (range (prefixComp A j)) = r j}`
     (`H_{\vec d}(\vec r)`),
   - `rankLeSet V r := {A | ∀ j, finrank ℂ (range (prefixComp A j)) ≤ r j}`,
   - Disjoint decomposition `productZeroVariety_eq_iUnion_rankStratum`, nonemptiness
     (`nonempty_rankStratum_iff`, `nonempty_productZeroVariety_iff`), and Zariski closedness
     (`isClosed_zariski_productZeroVariety`, `isClosed_zariski_rankLeSet`,
     `closure_rankStratum_inj`).
3. **Section 2 structure (`symm.tex` lines 48–54)**:
   - For `n = 1`, `rankStratum V r` is a single `QuiverGauge V`-orbit
     (`mem_rankStratum_one_iff_gaugeOrbit`, `rankStratum_one_eq_orbit`),
   - Forgetful projection `forgetLast` (`ρ : H_{\vec d}(\vec r) → H_{\vec{d'}}(\vec{r'})`),
     surjectivity (`surjOn_forgetLast_rankStratum`), fiber linear equivalence to
     `{B : Matrix (Fin d_n) (Fin r_{n-1}) ℂ | B.rank = r_n} ×
      Matrix (Fin d_n) (Fin (d_{n-1} - r_{n-1})) ℂ` (`forgetLastFiberEquiv`), and Zariski
     irreducibility of each fiber (`isIrreducible_zariski_forgetLast_fiber`).

## Source correspondence

- Product-zero variety `Σ_{\vec d}` (`symm.tex` lines 34–37): `QuiverRep`, `QuiverGauge`,
  `productZeroVariety`.
- Rank strata `H_{\vec d}(\vec r)` and decomposition (`symm.tex` lines 44–48): `rankStratum`,
  `productZeroVariety_eq_iUnion_rankStratum`, `nonempty_rankStratum_iff`.
- `n = 1` orbits and forgetful map `ρ` (`symm.tex` lines 48–54):
  `mem_rankStratum_one_iff_gaugeOrbit`, `forgetLast`, `surjOn_forgetLast_rankStratum`,
  `forgetLastFiberEquiv`, `isIrreducible_zariski_forgetLast_fiber`.

-/

@[expose] public section

namespace Papers.arxiv_2607_09386

open scoped BigOperators
open AlgebraicGeometry

/-! ### Quiver representation spaces, gauge group, and prefix compositions -/

section QuiverBasics

/-- Representation space `H_{\vec d} = Hom(V_0, V_1) × ⋯ × Hom(V_{n-1}, V_n)` for a type-`A`
quiver `V_0 → V_1 → ⋯ → V_n` of complex vector spaces. -/
abbrev QuiverRep {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] : Type _ :=
  ∀ j : Fin n, V j.castSucc →ₗ[ℂ] V j.succ

/-- Dimension of the quiver representation space `QuiverRep V` equals `ambientDim d`. -/
theorem finrank_quiverRep {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)] :
    Module.finrank ℂ (QuiverRep V) = ambientDim (fun j ↦ Module.finrank ℂ (V j)) := by
  rw [Module.finrank_pi_fintype, ambientDim_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Module.finrank_linearMap ℂ ℂ (V j.castSucc) (V j.succ)

/-- Gauge group `G_{\vec d} = GL(V_0) × ⋯ × GL(V_n)` acting on a type-`A` quiver. -/
abbrev QuiverGauge {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] : Type _ :=
  ∀ j : Fin (n + 1), LinearMap.GeneralLinearGroup ℂ (V j)

/-- Natural gauge action `(g • A)_j = g_{j+1} ∘ A_j ∘ g_j⁻¹`. -/
def gaugeAct {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (g : QuiverGauge V) (A : QuiverRep V) : QuiverRep V :=
  fun j ↦ (g j.succ).val ∘ₗ A j ∘ₗ (g j.castSucc)⁻¹.val

@[simp]
theorem gaugeAct_apply {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (g : QuiverGauge V) (A : QuiverRep V) (j : Fin n) :
    gaugeAct g A j = (g j.succ).val ∘ₗ A j ∘ₗ (g j.castSucc)⁻¹.val :=
  rfl

noncomputable instance instMulActionQuiverGauge {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] :
    MulAction (QuiverGauge V) (QuiverRep V) where
  smul := gaugeAct
  one_smul A := by
    change gaugeAct 1 A = A
    ext j v
    simp [gaugeAct]
  mul_smul g h A := by
    change gaugeAct (g * h) A = gaugeAct g (gaugeAct h A)
    ext j v
    simp [gaugeAct, mul_inv_rev]

theorem gauge_smul_def {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (g : QuiverGauge V) (A : QuiverRep V) :
    g • A = gaugeAct g A :=
  rfl

/-- Iterated prefix composition `A_k ⋯ A_1 : V_0 →ₗ[ℂ] V_k` (`A_0 ⋯ A_1 := id_{V_0}`). -/
def prefixComp {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (A : QuiverRep V) : ∀ k : Fin (n + 1), V 0 →ₗ[ℂ] V k :=
  Fin.induction (motive := fun k ↦ V 0 →ₗ[ℂ] V k) LinearMap.id fun j prev ↦ (A j).comp prev

@[simp]
theorem prefixComp_zero {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] (A : QuiverRep V) :
    prefixComp A 0 = LinearMap.id :=
  rfl

@[simp]
theorem prefixComp_succ {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] (A : QuiverRep V) (j : Fin n) :
    prefixComp A j.succ = (A j).comp (prefixComp A j.castSucc) :=
  Fin.induction_succ (motive := fun k ↦ V 0 →ₗ[ℂ] V k)
    LinearMap.id (fun j prev ↦ (A j).comp prev) j

/-- Gauge equivariance of prefix compositions:
`prefixComp (g • A) k = g_k ∘ prefixComp A k ∘ g_0⁻¹`. -/
theorem prefixComp_smul {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (g : QuiverGauge V) (A : QuiverRep V) (k : Fin (n + 1)) :
    prefixComp (g • A) k =
      (g k).val ∘ₗ prefixComp A k ∘ₗ (g 0)⁻¹.val := by
  induction k using Fin.induction with
  | zero =>
    ext v
    rw [prefixComp_zero, prefixComp_zero, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.id_apply]
    change v = ((g 0 * (g 0)⁻¹).val) v
    simp
  | succ j ih =>
    rw [prefixComp_succ, prefixComp_succ, ih, gauge_smul_def, gaugeAct_apply]
    ext v
    simp only [LinearMap.comp_apply]
    have hinv : (g j.castSucc)⁻¹.val
        ((g j.castSucc).val (prefixComp A j.castSucc ((g 0)⁻¹.val v))) =
        prefixComp A j.castSucc ((g 0)⁻¹.val v) := by
      change ((g j.castSucc)⁻¹ * g j.castSucc).val _ = _
      simp
    rw [hinv]

/-- Range of `prefixComp (g • A) k` equals `(range (prefixComp A k)).map g_k`. -/
theorem range_prefixComp_smul {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (g : QuiverGauge V) (A : QuiverRep V) (k : Fin (n + 1)) :
    LinearMap.range (prefixComp (g • A) k) =
      (LinearMap.range (prefixComp A k)).map (g k).val := by
  rw [prefixComp_smul, LinearMap.range_comp, LinearMap.range_comp]
  have hsurj : Function.Surjective (g 0)⁻¹.val := (g 0)⁻¹.toLinearEquiv.surjective
  rw [LinearMap.range_eq_top.2 hsurj, Submodule.map_top]

/-- Gauge transformations preserve all prefix ranks `finrank ℂ (range (prefixComp A k))`. -/
@[simp]
theorem finrank_range_prefixComp_smul {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (g : QuiverGauge V) (A : QuiverRep V) (k : Fin (n + 1)) :
    Module.finrank ℂ (LinearMap.range (prefixComp (g • A) k)) =
      Module.finrank ℂ (LinearMap.range (prefixComp A k)) := by
  rw [range_prefixComp_smul]
  have hcoe : (g k).val = ((g k).toLinearEquiv : V k →ₗ[ℂ] V k) := rfl
  rw [hcoe]
  exact (g k).toLinearEquiv.finrank_map_eq (LinearMap.range (prefixComp A k))

/-- For any quiver representation `A`, the sequence of prefix ranks
`j ↦ finrank ℂ (range (prefixComp A j))` is admissible for `j ↦ finrank ℂ (V j)`. -/
theorem isAdmissibleRankSeq_finrank_range_prefixComp {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (A : QuiverRep V) :
    IsAdmissibleRankSeq (fun j ↦ Module.finrank ℂ (V j))
      (fun j ↦ Module.finrank ℂ (LinearMap.range (prefixComp A j))) := by
  refine ⟨?_, ?_, fun j ↦ Submodule.finrank_le _⟩
  · dsimp only
    rw [prefixComp_zero, LinearMap.range_id, finrank_top]
  · refine Fin.antitone_iff_succ_le.2 fun j ↦ ?_
    rw [prefixComp_succ, LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _

end QuiverBasics

/-! ### Product-zero variety, rank strata, and nonemptiness -/

section Strata

/-- The product-zero variety `Σ_{\vec d} = { (A_1, ..., A_n) ∈ H_{\vec d} | A_n ⋯ A_1 = 0 }`. -/
def productZeroVariety {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] : Set (QuiverRep V) :=
  {A : QuiverRep V | prefixComp A (Fin.last n) = 0}

/-- Rank stratum `H_{\vec d}(\vec r) = { A ∈ H_{\vec d} | ∀ j, rank(A_j ⋯ A_1) = r_j }`. -/
def rankStratum {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] (r : Fin (n + 1) → ℕ) : Set (QuiverRep V) :=
  {A : QuiverRep V | ∀ j, Module.finrank ℂ (LinearMap.range (prefixComp A j)) = r j}

/-- Rank-bounded closed locus `{ A ∈ H_{\vec d} | ∀ j, rank(A_j ⋯ A_1) ≤ r_j }`. -/
def rankLeSet {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] (r : Fin (n + 1) → ℕ) : Set (QuiverRep V) :=
  {A : QuiverRep V | ∀ j, Module.finrank ℂ (LinearMap.range (prefixComp A j)) ≤ r j}

@[simp]
theorem mem_productZeroVariety_iff {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] {A : QuiverRep V} :
    A ∈ productZeroVariety V ↔ prefixComp A (Fin.last n) = 0 :=
  Iff.rfl

@[simp]
theorem mem_rankStratum_iff {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] {r : Fin (n + 1) → ℕ} {A : QuiverRep V} :
    A ∈ rankStratum V r ↔ ∀ j, Module.finrank ℂ (LinearMap.range (prefixComp A j)) = r j :=
  Iff.rfl

@[simp]
theorem mem_rankLeSet_iff {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] {r : Fin (n + 1) → ℕ} {A : QuiverRep V} :
    A ∈ rankLeSet V r ↔ ∀ j, Module.finrank ℂ (LinearMap.range (prefixComp A j)) ≤ r j :=
  Iff.rfl

theorem rankStratum_subset_rankLeSet {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] (r : Fin (n + 1) → ℕ) :
    rankStratum V r ⊆ rankLeSet V r :=
  fun _ h j ↦ (h j).le

theorem gauge_smul_mem_rankStratum {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] {r : Fin (n + 1) → ℕ}
    (g : QuiverGauge V) {A : QuiverRep V} (hA : A ∈ rankStratum V r) :
    g • A ∈ rankStratum V r := fun j ↦ by
  rw [finrank_range_prefixComp_smul]; exact hA j

theorem gauge_smul_mem_productZeroVariety {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (g : QuiverGauge V) {A : QuiverRep V} (hA : A ∈ productZeroVariety V) :
    g • A ∈ productZeroVariety V := by
  rw [mem_productZeroVariety_iff, prefixComp_smul, mem_productZeroVariety_iff.1 hA]
  ext v; simp

/-- Decomposition `H_{\vec d} = ⋃_{\vec r} H_{\vec d}(\vec r)` over admissible rank sequences. -/
theorem univ_eq_iUnion_rankStratum {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)] :
    (Set.univ : Set (QuiverRep V)) =
      ⋃ r : AdmissibleRankSeq (fun j ↦ Module.finrank ℂ (V j)), rankStratum V r.1 := by
  ext A
  refine ⟨fun _ ↦ Set.mem_iUnion.2
    ⟨⟨fun j ↦ Module.finrank ℂ (LinearMap.range (prefixComp A j)),
      isAdmissibleRankSeq_finrank_range_prefixComp A⟩, fun _ ↦ rfl⟩,
    fun _ ↦ trivial⟩

/-- Decomposition `Σ_{\vec d} = ⋃_{\vec r : r_n = 0} H_{\vec d}(\vec r)`. -/
theorem productZeroVariety_eq_iUnion_rankStratum {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)] :
    productZeroVariety V =
      ⋃ r : ZeroRankSeq (fun j ↦ Module.finrank ℂ (V j)), rankStratum V r.1.1 := by
  ext A
  constructor
  · intro hA
    have hfin0 : Module.finrank ℂ (LinearMap.range (prefixComp A (Fin.last n))) = 0 := by
      rw [mem_productZeroVariety_iff.1 hA, LinearMap.range_zero, finrank_bot]
    exact Set.mem_iUnion.2
      ⟨⟨⟨fun j ↦ Module.finrank ℂ (LinearMap.range (prefixComp A j)),
        isAdmissibleRankSeq_finrank_range_prefixComp A⟩, hfin0⟩, fun _ ↦ rfl⟩
  · intro hA
    obtain ⟨r, hr⟩ := Set.mem_iUnion.1 hA
    have hfin0 : Module.finrank ℂ (LinearMap.range (prefixComp A (Fin.last n))) = 0 :=
      (hr (Fin.last n)).trans r.2
    rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hfin0
    exact hfin0

/-- Nonemptiness of `H_{\vec d}(\vec r)` is equivalent to admissibility of `\vec r`. -/
theorem nonempty_rankStratum_iff {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (r : Fin (n + 1) → ℕ) :
    (rankStratum V r).Nonempty ↔ IsAdmissibleRankSeq (fun j ↦ Module.finrank ℂ (V j)) r := by
  constructor
  · rintro ⟨A, hA⟩
    have hadm := isAdmissibleRankSeq_finrank_range_prefixComp A
    convert hadm using 1
    exact funext fun j ↦ (hA j).symm
  · intro hr
    let d : Fin (n + 1) → ℕ := fun j ↦ Module.finrank ℂ (V j)
    let b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j) :=
      fun j ↦ Module.finBasis ℂ (V j)
    let A : QuiverRep V := fun j ↦
      (b j.castSucc).constr ℂ fun i ↦
        if hi : (i : ℕ) < r j.succ then
          b j.succ ⟨(i : ℕ), lt_of_lt_of_le hi (hr.2.2 j.succ)⟩
        else 0
    have hrange (k : Fin (n + 1)) :
        LinearMap.range (prefixComp A k) =
          Submodule.span ℂ (Set.range (b k ∘ Fin.castLE (hr.2.2 k))) := by
      induction k using Fin.induction with
      | zero =>
        rw [prefixComp_zero, LinearMap.range_id]
        have hcomp : Set.range (b 0 ∘ Fin.castLE (hr.2.2 0)) = Set.range (b 0) := by
          ext v
          refine ⟨by rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩, fun ⟨i, hi⟩ ↦ ?_⟩
          refine ⟨⟨i.1, ?_⟩, hi⟩
          rw [hr.1]; exact i.2
        rw [hcomp, (b 0).span_eq]
      | succ j ih =>
        rw [prefixComp_succ, LinearMap.range_comp, ih, Submodule.map_span]
        refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
        · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          change A j (b j.castSucc (Fin.castLE (hr.2.2 j.castSucc) i)) ∈ _
          dsimp only [A]
          rw [Module.Basis.constr_basis]
          simp only [Fin.val_castLE]
          split_ifs with his
          · exact Submodule.subset_span ⟨⟨i, his⟩, rfl⟩
          · exact Submodule.zero_mem _
        · rintro _ ⟨i, rfl⟩
          have hanti : r j.succ ≤ r j.castSucc := hr.2.1 (Fin.castSucc_le_succ j)
          refine Submodule.subset_span ⟨b j.castSucc (Fin.castLE (hr.2.2 j.castSucc)
            (Fin.castLE hanti i)), ⟨Fin.castLE hanti i, rfl⟩, ?_⟩
          dsimp only [A]
          rw [Module.Basis.constr_basis, dite_eq_left (by simp)]
          rfl
    refine ⟨A, fun k ↦ ?_⟩
    rw [hrange k]
    have hli : LinearIndependent ℂ (b k ∘ Fin.castLE (hr.2.2 k)) :=
      (b k).linearIndependent.comp _ (Fin.castLE_injective _)
    rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- `Σ_{\vec d}` is nonempty if and only if `1 ≤ n ∨ finrank ℂ (V 0) = 0`. -/
theorem nonempty_productZeroVariety_iff {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)] :
    (productZeroVariety V).Nonempty ↔ 1 ≤ n ∨ Module.finrank ℂ (V 0) = 0 := by
  rw [productZeroVariety_eq_iUnion_rankStratum, Set.nonempty_iUnion]
  constructor
  · rintro ⟨r, hr⟩
    exact (nonempty_zeroRankSeq_iff (fun j ↦ Module.finrank ℂ (V j))).1 ⟨r⟩
  · intro h
    obtain ⟨r⟩ := (nonempty_zeroRankSeq_iff (fun j ↦ Module.finrank ℂ (V j))).2 h
    exact ⟨r, (nonempty_rankStratum_iff V r.1.1).2 r.1.2⟩

end Strata

/-! ### Coordinates, polynomial equations, and Zariski closedness -/

section CoordinatesAndClosedness

/-- Coordinate index type `(j, row, col)` for `QuiverRep V` with dimensions `d`. -/
abbrev QuiverCoordIdx {n : ℕ} (d : Fin (n + 1) → ℕ) : Type :=
  Σ j : Fin n, Fin (d j.succ) × Fin (d j.castSucc)

/-- Cardinality of `QuiverCoordIdx d` equals `ambientDim d`. -/
theorem card_quiverCoordIdx {n : ℕ} (d : Fin (n + 1) → ℕ) :
    Fintype.card (QuiverCoordIdx d) = ambientDim d := by
  rw [ambientDim_def]
  simp only [QuiverCoordIdx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Linear equivalence identifying `QuiverRep V` with `QuiverCoordIdx d → ℂ` via bases `b`. -/
noncomputable def quiverCoordEquiv {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    {d : Fin (n + 1) → ℕ} (b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j)) :
    QuiverRep V ≃ₗ[ℂ] (QuiverCoordIdx d → ℂ) where
  toFun A idx := LinearMap.toMatrix (b idx.1.castSucc) (b idx.1.succ) (A idx.1) idx.2.1 idx.2.2
  invFun x j :=
    Matrix.toLin (b j.castSucc) (b j.succ)
      (Matrix.of fun row col ↦ x (⟨j, (row, col)⟩ : QuiverCoordIdx d))
  left_inv A := by
    funext j
    dsimp only
    have hmat : (Matrix.of fun row col ↦
        LinearMap.toMatrix (b j.castSucc) (b j.succ) (A j) row col) =
        LinearMap.toMatrix (b j.castSucc) (b j.succ) (A j) := rfl
    rw [hmat, Matrix.toLin_toMatrix]
  right_inv x := by
    funext ⟨j, (row, col)⟩
    dsimp only
    rw [LinearMap.toMatrix_toLin]
    rfl
  map_add' A B := by
    ext idx
    simp [Pi.add_apply]
  map_smul' c A := by
    ext idx
    simp [Pi.smul_apply]

@[simp]
theorem quiverCoordEquiv_apply {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    {d : Fin (n + 1) → ℕ} (b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j))
    (A : QuiverRep V) (idx : QuiverCoordIdx d) :
    quiverCoordEquiv b A idx =
      LinearMap.toMatrix (b idx.1.castSucc) (b idx.1.succ) (A idx.1) idx.2.1 idx.2.2 :=
  rfl

@[simp]
theorem toMatrix_quiverCoordEquiv_symm {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    {d : Fin (n + 1) → ℕ} (b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j))
    (x : QuiverCoordIdx d → ℂ) (j : Fin n) :
    LinearMap.toMatrix (b j.castSucc) (b j.succ) ((quiverCoordEquiv b).symm x j) =
      Matrix.of fun row col ↦ x (⟨j, (row, col)⟩ : QuiverCoordIdx d) := by
  change LinearMap.toMatrix (b j.castSucc) (b j.succ)
    (Matrix.toLin (b j.castSucc) (b j.succ)
      (Matrix.of fun row col ↦ x (⟨j, (row, col)⟩ : QuiverCoordIdx d))) = _
  rw [LinearMap.toMatrix_toLin]

/-- Polynomial expressing the `(i₁, i₀)` matrix entry of `prefixComp A k` in coordinates
`QuiverCoordIdx d`. -/
noncomputable def prefixEntryPoly {n : ℕ} (d : Fin (n + 1) → ℕ) :
    ∀ (k : Fin (n + 1)), Fin (d k) → Fin (d 0) → MvPolynomial (QuiverCoordIdx d) ℂ :=
  Fin.induction (motive := fun k ↦ Fin (d k) → Fin (d 0) → MvPolynomial (QuiverCoordIdx d) ℂ)
    (fun i₁ i₀ ↦ if (i₁ : ℕ) = (i₀ : ℕ) then 1 else 0)
    (fun j prev i₁ i₀ ↦
      ∑ l : Fin (d j.castSucc),
        MvPolynomial.X (⟨j, (i₁, l)⟩ : QuiverCoordIdx d) * prev l i₀)

@[simp]
theorem prefixEntryPoly_zero {n : ℕ} (d : Fin (n + 1) → ℕ) (i₁ i₀ : Fin (d 0)) :
    prefixEntryPoly d 0 i₁ i₀ = if (i₁ : ℕ) = (i₀ : ℕ) then 1 else 0 :=
  rfl

@[simp]
theorem prefixEntryPoly_succ {n : ℕ} (d : Fin (n + 1) → ℕ) (j : Fin n)
    (i₁ : Fin (d j.succ)) (i₀ : Fin (d 0)) :
    prefixEntryPoly d j.succ i₁ i₀ =
      ∑ l : Fin (d j.castSucc),
        MvPolynomial.X (⟨j, (i₁, l)⟩ : QuiverCoordIdx d) * prefixEntryPoly d j.castSucc l i₀ := by
  dsimp only [prefixEntryPoly]
  rw [Fin.induction_succ]

/-- Evaluating `prefixEntryPoly d k i₁ i₀` at `quiverCoordEquiv b A` recovers the matrix entry of
`prefixComp A k`. -/
theorem aeval_prefixEntryPoly {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    {d : Fin (n + 1) → ℕ} (b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j))
    (A : QuiverRep V) (k : Fin (n + 1)) (i₁ : Fin (d k)) (i₀ : Fin (d 0)) :
    MvPolynomial.aeval (quiverCoordEquiv b A) (prefixEntryPoly d k i₁ i₀) =
      LinearMap.toMatrix (b 0) (b k) (prefixComp A k) i₁ i₀ := by
  induction k using Fin.induction with
  | zero =>
    rw [prefixEntryPoly_zero, prefixComp_zero, LinearMap.toMatrix_id]
    by_cases h : i₁ = i₀
    · subst h; simp
    · have hv : (i₁ : ℕ) ≠ (i₀ : ℕ) := fun heq ↦ h (Fin.ext heq)
      simp [h, hv]
  | succ j ih =>
    rw [prefixEntryPoly_succ, prefixComp_succ,
      LinearMap.toMatrix_comp (b 0) (b j.castSucc) (b j.succ), Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, MvPolynomial.aeval_X, quiverCoordEquiv_apply, ih]

/-- Helper transferring Zariski closedness of a polynomial-minor zero locus along
`quiverCoordEquiv`. -/
private theorem isClosed_zariski_of_polySet {n : ℕ} {V : Fin (n + 1) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    {d : Fin (n + 1) → ℕ} (b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j))
    (P : Set (MvPolynomial (QuiverCoordIdx d) ℂ)) {S : Set (QuiverRep V)}
    (hS : ∀ A, A ∈ S ↔ ∀ p ∈ P, MvPolynomial.aeval (quiverCoordEquiv b A) p = 0) :
    @IsClosed (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) S := by
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  let _ : TopologicalSpace (QuiverCoordIdx d → ℂ) := affineZariskiTopology ℂ (QuiverCoordIdx d)
  let e := Module.zariskiHomeomorph (quiverCoordEquiv b)
  have hpre : S = e ⁻¹' MvPolynomial.zeroLocus ℂ (Ideal.span P) := by
    ext A
    rw [Set.mem_preimage, MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq]
    exact (hS A).trans (by simp [e])
  rw [hpre]
  exact (isClosed_affineZariski_zeroLocus (Ideal.span P)).preimage e.continuous

/-- The product-zero variety `Σ_{\vec d}` is Zariski closed in `QuiverRep V`. -/
theorem isClosed_zariski_productZeroVariety {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)] :
    @IsClosed (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) (productZeroVariety V) := by
  let d : Fin (n + 1) → ℕ := fun j ↦ Module.finrank ℂ (V j)
  let b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j) :=
    fun j ↦ Module.finBasis ℂ (V j)
  let P : Set (MvPolynomial (QuiverCoordIdx d) ℂ) :=
    Set.range fun p : Fin (d (Fin.last n)) × Fin (d 0) ↦
      prefixEntryPoly d (Fin.last n) p.1 p.2
  refine isClosed_zariski_of_polySet b P fun A ↦ ?_
  rw [mem_productZeroVariety_iff]
  constructor
  · rintro hA _ ⟨⟨i₁, i₀⟩, rfl⟩
    rw [aeval_prefixEntryPoly, hA, map_zero, Matrix.zero_apply]
  · intro hA
    apply (LinearMap.toMatrix (b 0) (b (Fin.last n))).injective
    rw [map_zero]
    ext i₁ i₀
    have h0 := hA _ ⟨(i₁, i₀), rfl⟩
    rwa [aeval_prefixEntryPoly] at h0

/-- Every rank-bounded locus `rankLeSet V r` is Zariski closed in `QuiverRep V`. -/
theorem isClosed_zariski_rankLeSet {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (r : Fin (n + 1) → ℕ) :
    @IsClosed (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) (rankLeSet V r) := by
  let d : Fin (n + 1) → ℕ := fun j ↦ Module.finrank ℂ (V j)
  let b : ∀ j : Fin (n + 1), Module.Basis (Fin (d j)) ℂ (V j) :=
    fun j ↦ Module.finBasis ℂ (V j)
  let minor (k : Fin (n + 1)) (row : Fin (r k + 1) ↪ Fin (d k))
      (col : Fin (r k + 1) ↪ Fin (d 0)) : MvPolynomial (QuiverCoordIdx d) ℂ :=
    ((Matrix.of fun i₁ i₀ ↦ prefixEntryPoly d k i₁ i₀).submatrix row col).det
  let P : Set (MvPolynomial (QuiverCoordIdx d) ℂ) :=
    {p | ∃ (k : Fin (n + 1)) (row : Fin (r k + 1) ↪ Fin (d k))
      (col : Fin (r k + 1) ↪ Fin (d 0)), p = minor k row col}
  refine isClosed_zariski_of_polySet b P fun A ↦ ?_
  have hrk (k : Fin (n + 1)) :
      Module.finrank ℂ (LinearMap.range (prefixComp A k)) =
        (LinearMap.toMatrix (b 0) (b k) (prefixComp A k)).rank :=
    (LinearMap.rank_toMatrix (prefixComp A k) (b 0) (b k)).symm
  have hmat (k : Fin (n + 1)) (row : Fin (r k + 1) ↪ Fin (d k))
      (col : Fin (r k + 1) ↪ Fin (d 0)) :
      MvPolynomial.aeval (quiverCoordEquiv b A) (minor k row col) =
        ((LinearMap.toMatrix (b 0) (b k) (prefixComp A k)).submatrix row col).det := by
    dsimp only [minor]
    change (MvPolynomial.aeval (quiverCoordEquiv b A)).toRingHom _ = _
    rw [RingHom.map_det]
    congr 1
    ext a c
    simp only [RingHom.mapMatrix_apply, Matrix.submatrix_apply, Matrix.map_apply,
      Matrix.of_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_prefixEntryPoly b A k (row a) (col c)
  rw [mem_rankLeSet_iff]
  constructor
  · rintro hA _ ⟨k, row, col, rfl⟩
    rw [hmat]
    have hk := hA k
    rw [hrk k, Matrix.rank_le_iff_forall_det_submatrix_eq_zero] at hk
    exact hk row col
  · intro hA k
    rw [hrk k, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    intro row col
    rw [← hmat k row col]
    exact hA _ ⟨k, row, col, rfl⟩

/-- The Zariski closure of `rankStratum V r` lies inside `rankLeSet V r`. -/
theorem closure_rankStratum_subset_rankLeSet {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (r : Fin (n + 1) → ℕ) :
    @closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) (rankStratum V r) ⊆
      rankLeSet V r := by
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  exact closure_minimal (rankStratum_subset_rankLeSet V r) (isClosed_zariski_rankLeSet V r)

/-- If `closure (rankStratum V r₁) ⊆ closure (rankStratum V r₂)` and `r₁` is admissible, then
`r₁ ≤ r₂` entrywise. -/
theorem le_of_closure_rankStratum_subset {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    {r₁ r₂ : Fin (n + 1) → ℕ}
    (hr₁ : IsAdmissibleRankSeq (fun j ↦ Module.finrank ℂ (V j)) r₁)
    (hsub : @closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) (rankStratum V r₁) ⊆
      @closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) (rankStratum V r₂)) :
    ∀ j, r₁ j ≤ r₂ j := by
  let _ : TopologicalSpace (QuiverRep V) := Module.zariskiTopology ℂ (QuiverRep V)
  obtain ⟨A, hA⟩ := (nonempty_rankStratum_iff V r₁).2 hr₁
  have hAle : A ∈ rankLeSet V r₂ :=
    closure_rankStratum_subset_rankLeSet V r₂ (hsub (subset_closure hA))
  intro j
  rw [← hA j]
  exact hAle j

/-- Admissible rank strata have distinct Zariski closures. -/
theorem closure_rankStratum_inj {n : ℕ} (V : Fin (n + 1) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)] :
    Function.Injective (fun r : AdmissibleRankSeq (fun j ↦ Module.finrank ℂ (V j)) ↦
      @closure (QuiverRep V) (Module.zariskiTopology ℂ (QuiverRep V)) (rankStratum V r.1)) := by
  intro r₁ r₂ heq
  refine Subtype.ext (funext fun j ↦ le_antisymm ?_ ?_)
  · exact le_of_closure_rankStratum_subset V r₁.2 heq.subset j
  · exact le_of_closure_rankStratum_subset V r₂.2 heq.symm.subset j

end CoordinatesAndClosedness

/-! ### Section 2 structure: `n = 1` orbits and forgetful fibration `ρ` -/

section OrbitsAndForgetfulMap

/-- Two linear maps between finite-dimensional complex spaces have equal rank if and only if they
lie in the same `GL(W) × GL(U)`-orbit. -/
private lemma exists_linearEquiv_comp_eq_of_finrank_range_eq {U W : Type*}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {f g : U →ₗ[ℂ] W} (hrank : Module.finrank ℂ (LinearMap.range f) =
      Module.finrank ℂ (LinearMap.range g)) :
    ∃ (eU : U ≃ₗ[ℂ] U) (eW : W ≃ₗ[ℂ] W), eW.toLinearMap ∘ₗ f ∘ₗ eU.symm.toLinearMap = g := by
  obtain ⟨Cf, hCf⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  obtain ⟨Cg, hCg⟩ := Submodule.exists_isCompl (LinearMap.ker g)
  obtain ⟨Rf, hRf⟩ := Submodule.exists_isCompl (LinearMap.range f)
  obtain ⟨Rg, hRg⟩ := Submodule.exists_isCompl (LinearMap.range g)
  have hker_eq : Module.finrank ℂ (LinearMap.ker f) = Module.finrank ℂ (LinearMap.ker g) := by
    have hf := f.finrank_range_add_finrank_ker
    have hg := g.finrank_range_add_finrank_ker
    omega
  have hRc_eq : Module.finrank ℂ Rf = Module.finrank ℂ Rg := by
    have hf := Submodule.finrank_add_eq_of_isCompl hRf
    have hg := Submodule.finrank_add_eq_of_isCompl hRg
    omega
  let eKer : LinearMap.ker f ≃ₗ[ℂ] LinearMap.ker g := LinearEquiv.ofFinrankEq _ _ hker_eq
  let eRan : LinearMap.range f ≃ₗ[ℂ] LinearMap.range g := LinearEquiv.ofFinrankEq _ _ hrank
  let eRc : Rf ≃ₗ[ℂ] Rg := LinearEquiv.ofFinrankEq _ _ hRc_eq
  let splitMap (T : U →ₗ[ℂ] W) (C : Submodule ℂ U) (hC : IsCompl (LinearMap.ker T) C) :
      C ≃ₗ[ℂ] LinearMap.range T :=
    LinearEquiv.ofBijective ((T.domRestrict C).codRestrict (LinearMap.range T) fun x ↦ ⟨x.1, rfl⟩)
      ⟨fun x y hxy ↦ by
        have hsub : (x : U) - y ∈ LinearMap.ker T := by
          rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
          exact congrArg Subtype.val hxy
        have hmem : (x : U) - y ∈ LinearMap.ker T ⊓ C := ⟨hsub, C.sub_mem x.2 y.2⟩
        rw [hC.disjoint.eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
        exact Subtype.ext hmem,
      fun ⟨y, u, hu⟩ ↦ by
        let p := ((LinearMap.ker T).prodEquivOfIsCompl C hC).symm u
        have hsum : (p.1 : U) + p.2 = u := by
          change (LinearMap.ker T).prodEquivOfIsCompl C hC p = u
          exact LinearEquiv.apply_symm_apply _ u
        refine ⟨p.2, Subtype.ext ?_⟩
        change T p.2 = y
        have hkp : T p.1 = 0 := LinearMap.mem_ker.1 p.1.2
        have hT := congrArg T hsum
        rw [map_add, hkp, zero_add, hu] at hT
        exact hT⟩
  let eCf : Cg ≃ₗ[ℂ] Cf :=
    ((splitMap g Cg hCg).trans eRan.symm).trans (splitMap f Cf hCf).symm
  let eU_fwd : U ≃ₗ[ℂ] U :=
    ((LinearMap.ker f).prodEquivOfIsCompl Cf hCf).symm.trans
      ((eKer.prodCongr eCf.symm).trans ((LinearMap.ker g).prodEquivOfIsCompl Cg hCg))
  let eW : W ≃ₗ[ℂ] W :=
    ((LinearMap.range f).prodEquivOfIsCompl Rf hRf).symm.trans
      ((eRan.prodCongr eRc).trans ((LinearMap.range g).prodEquivOfIsCompl Rg hRg))
  refine ⟨eU_fwd, eW, LinearMap.ext fun u ↦ ?_⟩
  let p := ((LinearMap.ker g).prodEquivOfIsCompl Cg hCg).symm u
  have hu : (p.1 : U) + p.2 = u := by
    change (LinearMap.ker g).prodEquivOfIsCompl Cg hCg p = u
    exact LinearEquiv.apply_symm_apply _ u
  have hsym : eU_fwd.symm u = (eKer.symm p.1 : U) + (eCf p.2 : U) := by
    dsimp only [eU_fwd, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
      LinearEquiv.prodCongr_symm]
    change (LinearMap.ker f).prodEquivOfIsCompl Cf hCf (eKer.symm p.1, eCf p.2) = _
    rfl
  have hf_img :
      f (eU_fwd.symm u) = (eRan.symm (⟨g p.2.1, p.2.1, rfl⟩ : LinearMap.range g) : W) := by
    rw [hsym, map_add, LinearMap.map_coe_ker, zero_add]
    have hsp := (splitMap f Cf hCf).apply_symm_apply ((eRan.symm) ((splitMap g Cg hCg) p.2))
    exact congrArg Subtype.val hsp
  let y_f : LinearMap.range f := ⟨f (eU_fwd.symm u), eU_fwd.symm u, rfl⟩
  have hf_mem : y_f = eRan.symm ⟨g p.2.1, p.2.1, rfl⟩ := Subtype.ext hf_img
  calc eW (f (eU_fwd.symm u))
      = (LinearMap.range g).prodEquivOfIsCompl Rg hRg (eRan y_f, eRc 0) := by
        dsimp only [eW, LinearEquiv.trans_apply]
        change (LinearMap.range g).prodEquivOfIsCompl Rg hRg
          ((eRan.prodCongr eRc)
            (((LinearMap.range f).prodEquivOfIsCompl Rf hRf).symm (y_f : W))) = _
        have hsym_y : ((LinearMap.range f).prodEquivOfIsCompl Rf hRf).symm (y_f : W) = (y_f, 0) :=
          ((LinearMap.range f).prodEquivOfIsCompl Rf hRf).symm_apply_eq.2 (by simp)
        rw [hsym_y]
        rfl
    _ = g p.2.1 := by
        rw [hf_mem, LinearEquiv.apply_symm_apply, map_zero]
        exact add_zero (g p.2.1)
    _ = g u := by
        rw [← hu, map_add, LinearMap.mem_ker.1 p.1.2, zero_add]

/-- For `n = 1` (`V : Fin 2 → Type*`), two quiver representations lie in the same `QuiverGauge V`
orbit if and only if their maps `A 0` and `B 0` have the same rank. -/
theorem mem_rankStratum_one_iff_gaugeOrbit {V : Fin 2 → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (A B : QuiverRep V) :
    B ∈ MulAction.orbit (QuiverGauge V) A ↔
      Module.finrank ℂ (LinearMap.range (A 0)) = Module.finrank ℂ (LinearMap.range (B 0)) := by
  constructor
  · rintro ⟨g, rfl⟩
    have h1 := finrank_range_prefixComp_smul g A 1
    have hsucc : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [hsucc, prefixComp_succ, prefixComp_succ] at h1
    change Module.finrank ℂ (LinearMap.range ((g • A) 0 ∘ₗ LinearMap.id)) =
      Module.finrank ℂ (LinearMap.range (A 0 ∘ₗ LinearMap.id)) at h1
    simpa only [LinearMap.comp_id] using h1.symm
  · intro hrank
    obtain ⟨e0, e1, hcomp⟩ := exists_linearEquiv_comp_eq_of_finrank_range_eq hrank
    let g0 := LinearMap.GeneralLinearGroup.ofLinearEquiv e0
    let g1 := LinearMap.GeneralLinearGroup.ofLinearEquiv e1
    let g : QuiverGauge V := fun j ↦ match j with
      | ⟨0, _⟩ => g0
      | ⟨1, _⟩ => g1
    refine ⟨g, funext fun j ↦ ?_⟩
    obtain rfl : j = 0 := Fin.eq_zero j
    change g1.val ∘ₗ A 0 ∘ₗ g0⁻¹.val = B 0
    have hg1 : g1.val = e1.toLinearMap := rfl
    have hg0 : g0⁻¹.val = e0.symm.toLinearMap := rfl
    rw [hg1, hg0]
    exact hcomp

/-- For `n = 1`, each nonempty rank stratum `H_{\vec d}(\vec r)` is a single
`QuiverGauge V`-orbit. -/
theorem rankStratum_one_eq_orbit {V : Fin 2 → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    {r : Fin 2 → ℕ} {A : QuiverRep V} (hA : A ∈ rankStratum V r) :
    rankStratum V r = MulAction.orbit (QuiverGauge V) A := by
  ext B
  rw [mem_rankStratum_iff, mem_rankStratum_one_iff_gaugeOrbit]
  have hsucc : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  have hp0 (X : QuiverRep V) :
      prefixComp X (0 : Fin 1).castSucc = (LinearMap.id : V (0 : Fin 1).castSucc →ₗ[ℂ] V 0) :=
    rfl
  have hA1 : Module.finrank ℂ (LinearMap.range (A 0)) = r 1 := by
    have h := hA 1
    rwa [hsucc, prefixComp_succ, hp0 A, LinearMap.comp_id] at h
  constructor
  · intro hB
    have hB1 : Module.finrank ℂ (LinearMap.range (B 0)) = r 1 := by
      have h := hB 1
      rwa [hsucc, prefixComp_succ, hp0 B, LinearMap.comp_id] at h
    exact hA1.trans hB1.symm
  · intro hrank j
    fin_cases j
    · exact hA 0
    · change Module.finrank ℂ (LinearMap.range (prefixComp B 1)) = r 1
      rw [hsucc, prefixComp_succ, hp0 B, LinearMap.comp_id]
      exact hrank.symm.trans hA1

/-- Forgetful map `ρ : H_{(d_0,...,d_{n+1})} → H_{(d_0,...,d_n)}` dropping the last edge
`A_{n+1}`. -/
def forgetLast {n : ℕ} {V : Fin (n + 2) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (A : QuiverRep V) : QuiverRep (fun j ↦ V j.castSucc) :=
  fun j ↦ A j.castSucc

@[simp]
theorem forgetLast_apply {n : ℕ} {V : Fin (n + 2) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (A : QuiverRep V) (j : Fin n) :
    forgetLast A j = A j.castSucc :=
  rfl

/-- Prefix compositions of `forgetLast A` agree with prefix compositions of `A` on
`Fin (n + 1)`. -/
theorem prefixComp_forgetLast {n : ℕ} {V : Fin (n + 2) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (A : QuiverRep V) (k : Fin (n + 1)) :
    prefixComp (forgetLast A) k = prefixComp A k.castSucc := by
  induction k using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [prefixComp_succ, ih, forgetLast_apply]
    exact (prefixComp_succ A j.castSucc).symm

/-- `forgetLast` maps `H_{\vec d}(\vec r)` into `H_{\vec{d'}}(\vec{r'})`. -/
theorem mapsTo_forgetLast_rankStratum {n : ℕ} (V : Fin (n + 2) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] (r : Fin (n + 2) → ℕ) :
    Set.MapsTo (forgetLast (V := V)) (rankStratum V r)
      (rankStratum (fun j ↦ V j.castSucc) (Fin.init r)) := by
  intro A hA k
  rw [prefixComp_forgetLast]
  exact hA k.castSucc

/-- `forgetLast : H_{\vec d}(\vec r) → H_{\vec{d'}}(\vec{r'})` is surjective whenever `\vec r`
is admissible. -/
theorem surjOn_forgetLast_rankStratum {n : ℕ} (V : Fin (n + 2) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    {r : Fin (n + 2) → ℕ}
    (hr : IsAdmissibleRankSeq (fun j ↦ Module.finrank ℂ (V j)) r) :
    Set.SurjOn (forgetLast (V := V)) (rankStratum V r)
      (rankStratum (fun j ↦ V j.castSucc) (Fin.init r)) := by
  intro A' hA'
  let U := LinearMap.range (prefixComp A' (Fin.last n))
  have hU_dim : Module.finrank ℂ U = r (Fin.last n).castSucc := hA' (Fin.last n)
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  have hle_last : r (Fin.last (n + 1)) ≤ Module.finrank ℂ U := by
    rw [hU_dim]
    exact hr.2.1 (Fin.le_last _)
  have hle_target : r (Fin.last (n + 1)) ≤ Module.finrank ℂ (V (Fin.last (n + 1))) :=
    hr.2.2 (Fin.last (n + 1))
  let bU := Module.finBasisOfFinrankEq ℂ U hU_dim
  let bV := Module.finBasis ℂ (V (Fin.last (n + 1)))
  let φU' : U →ₗ[ℂ] V (Fin.last (n + 1)) :=
    bU.constr ℂ fun i ↦
      if hi : (i : ℕ) < r (Fin.last (n + 1)) then bV ⟨i.1, lt_of_lt_of_le hi hle_target⟩ else 0
  let Alast : V (Fin.last n).castSucc →ₗ[ℂ] V (Fin.last (n + 1)) :=
    (φU'.coprod (0 : W →ₗ[ℂ] V (Fin.last (n + 1)))).comp
      (U.prodEquivOfIsCompl W hUW).symm.toLinearMap
  let motive : Fin (n + 1) → Type _ := fun j ↦ V j.castSucc →ₗ[ℂ] V j.succ
  let A : QuiverRep V := @Fin.snoc n motive A' Alast
  have hforget : forgetLast A = A' := by
    funext j
    exact Fin.snoc_castSucc (α := motive) (p := A') (x := Alast) j
  refine ⟨A, fun k ↦ ?_, hforget⟩
  induction k using Fin.lastCases with
  | cast k' =>
    rw [← prefixComp_forgetLast A k', hforget]
    exact hA' k'
  | last =>
    have hsucc : Fin.last (n + 1) = (Fin.last n).succ := rfl
    have hA_last : A (Fin.last n) = Alast := Fin.snoc_last (α := motive) (p := A') (x := Alast)
    have hUeq : LinearMap.range (prefixComp A (Fin.last n).castSucc) = U := by
      rw [← prefixComp_forgetLast A (Fin.last n), hforget]
      rfl
    rw [hsucc, prefixComp_succ, hA_last, LinearMap.range_comp, hUeq]
    have hU_map : U.map Alast = LinearMap.range φU' := by
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        let xu : U := ⟨x, hx⟩
        refine ⟨xu, ?_⟩
        dsimp only [Alast]
        have hu : (U.prodEquivOfIsCompl W hUW).symm (xu : V (Fin.last n).castSucc) = (xu, 0) :=
          (U.prodEquivOfIsCompl W hUW).symm_apply_eq.2 (by simp)
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hu]
        simp
      · rintro ⟨x, rfl⟩
        refine ⟨x.1, x.2, ?_⟩
        dsimp only [Alast]
        have hu : (U.prodEquivOfIsCompl W hUW).symm (x : V (Fin.last n).castSucc) = (x, 0) :=
          (U.prodEquivOfIsCompl W hUW).symm_apply_eq.2 (by simp)
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hu]
        simp
    change Module.finrank ℂ (U.map Alast) = r (Fin.last (n + 1))
    rw [hU_map]
    have hrange_φU' : LinearMap.range φU' =
        Submodule.span ℂ (Set.range (bV ∘ Fin.castLE hle_target)) := by
      refine le_antisymm ?_ ?_
      · rw [LinearMap.range_le_iff_comap, ← top_le_iff, ← bU.span_eq, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap]
        dsimp only [φU']
        rw [Module.Basis.constr_basis]
        split_ifs with hi
        · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
        · exact Submodule.zero_mem _
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine ⟨bU ⟨i.1, lt_of_lt_of_le i.2 (hr.2.1 (Fin.le_last _))⟩, ?_⟩
        dsimp only [φU']
        rw [Module.Basis.constr_basis, dite_eq_left (by simp)]
        rfl
    rw [hrange_φU', finrank_span_eq_card (bV.linearIndependent.comp _ (Fin.castLE_injective _)),
      Fintype.card_fin]

/-- Matrix-block linear isomorphism for the fiber of `forgetLast` over
`A' ∈ H_{\vec{d'}}(\vec{r'})`, splitting `V_n = U ⊕ W` with
`U = range(prefixComp A' (Fin.last n))`. -/
noncomputable def forgetLastFiberEquiv {n : ℕ} {V : Fin (n + 2) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    {r : Fin (n + 2) → ℕ} {A' : QuiverRep (fun j ↦ V j.castSucc)}
    (hA' : A' ∈ rankStratum (fun j ↦ V j.castSucc) (Fin.init r)) :
    (V (Fin.last n).castSucc →ₗ[ℂ] V (Fin.last (n + 1))) ≃ₗ[ℂ]
      Matrix (Fin (Module.finrank ℂ (V (Fin.last (n + 1))))) (Fin (r (Fin.last n).castSucc)) ℂ ×
      Matrix (Fin (Module.finrank ℂ (V (Fin.last (n + 1)))))
        (Fin (Module.finrank ℂ (V (Fin.last n).castSucc) - r (Fin.last n).castSucc)) ℂ :=
  let U := LinearMap.range (prefixComp A' (Fin.last n))
  have hU_dim : Module.finrank ℂ U = r (Fin.last n).castSucc := hA' (Fin.last n)
  let W := Classical.choose (Submodule.exists_isCompl U)
  have hUW : IsCompl U W := Classical.choose_spec (Submodule.exists_isCompl U)
  have hW_dim : Module.finrank ℂ W =
      Module.finrank ℂ (V (Fin.last n).castSucc) - r (Fin.last n).castSucc := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hUW
    rw [hU_dim] at hadd
    omega
  let bU := Module.finBasisOfFinrankEq ℂ U hU_dim
  let bW := Module.finBasisOfFinrankEq ℂ W hW_dim
  let bV := Module.finBasis ℂ (V (Fin.last (n + 1)))
  let e1 : (V (Fin.last n).castSucc →ₗ[ℂ] V (Fin.last (n + 1))) ≃ₗ[ℂ]
      ((U →ₗ[ℂ] V (Fin.last (n + 1))) × (W →ₗ[ℂ] V (Fin.last (n + 1)))) :=
    { toFun := fun f ↦ (f.comp U.subtype, f.comp W.subtype)
      invFun := fun p ↦ (p.1.coprod p.2).comp (U.prodEquivOfIsCompl W hUW).symm.toLinearMap
      left_inv := fun f ↦ LinearMap.ext fun v ↦ by
        let q := (U.prodEquivOfIsCompl W hUW).symm v
        have hq : (q.1 : V (Fin.last n).castSucc) + q.2 = v :=
          (U.prodEquivOfIsCompl W hUW).apply_symm_apply v
        change f q.1 + f q.2 = f v
        rw [← map_add, hq]
      right_inv := fun ⟨f₁, f₂⟩ ↦ Prod.ext
        (LinearMap.ext fun u ↦ by
          change (f₁.coprod f₂) ((U.prodEquivOfIsCompl W hUW).symm u) = f₁ u
          have hu : (U.prodEquivOfIsCompl W hUW).symm (u : V (Fin.last n).castSucc) = (u, 0) :=
            (U.prodEquivOfIsCompl W hUW).symm_apply_eq.2 (by simp)
          rw [hu]; simp)
        (LinearMap.ext fun w ↦ by
          change (f₁.coprod f₂) ((U.prodEquivOfIsCompl W hUW).symm w) = f₂ w
          have hw : (U.prodEquivOfIsCompl W hUW).symm (w : V (Fin.last n).castSucc) = (0, w) :=
            (U.prodEquivOfIsCompl W hUW).symm_apply_eq.2 (by simp)
          rw [hw]; simp)
      map_add' := fun f g ↦ rfl
      map_smul' := fun c f ↦ rfl }
  e1.trans ((LinearMap.toMatrix bU bV).prodCongr (LinearMap.toMatrix bW bV))

/-- `forgetLastFiberEquiv` sends the `forgetLast`-fiber condition
`finrank (range (Alast ∘ prefixComp A' (Fin.last n))) = r_{n+1}` to `B.rank = r_{n+1}`. -/
theorem forgetLastFiberEquiv_mem_iff {n : ℕ} {V : Fin (n + 2) → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    {r : Fin (n + 2) → ℕ} {A' : QuiverRep (fun j ↦ V j.castSucc)}
    (hA' : A' ∈ rankStratum (fun j ↦ V j.castSucc) (Fin.init r))
    (Alast : V (Fin.last n).castSucc →ₗ[ℂ] V (Fin.last (n + 1))) :
    Module.finrank ℂ (LinearMap.range (Alast.comp (prefixComp A' (Fin.last n)))) =
        r (Fin.last (n + 1)) ↔
      (forgetLastFiberEquiv hA' Alast).1.rank = r (Fin.last (n + 1)) := by
  let U := LinearMap.range (prefixComp A' (Fin.last n))
  have hU_dim : Module.finrank ℂ U = r (Fin.last n).castSucc := hA' (Fin.last n)
  let bU := Module.finBasisOfFinrankEq ℂ U hU_dim
  let bV := Module.finBasis ℂ (V (Fin.last (n + 1)))
  have hrange : LinearMap.range (Alast.comp (prefixComp A' (Fin.last n))) =
      LinearMap.range (Alast.comp U.subtype) := by
    rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
  rw [hrange]
  exact ⟨fun h ↦ (LinearMap.rank_toMatrix (Alast.comp U.subtype) bU bV).trans h,
    fun h ↦ (LinearMap.rank_toMatrix (Alast.comp U.subtype) bU bV).symm.trans h⟩

/-- Irreducibility of `{B : Matrix (Fin m) (Fin k) ℂ | B.rank = r} × Matrix (Fin m) (Fin q) ℂ`
in the Zariski topology whenever `r ≤ m` and `r ≤ k`. -/
theorem isIrreducible_zariski_matrixRankEq_prod (m k q r : ℕ) (hrm : r ≤ m) (hrk : r ≤ k) :
    @IsIrreducible (Matrix (Fin m) (Fin k) ℂ × Matrix (Fin m) (Fin q) ℂ)
      (Module.zariskiTopology ℂ (Matrix (Fin m) (Fin k) ℂ × Matrix (Fin m) (Fin q) ℂ))
      {p | p.1.rank = r} := by
  let _ : TopologicalSpace (Matrix (Fin m) (Fin k) ℂ × Matrix (Fin m) (Fin q) ℂ) :=
    Module.zariskiTopology ℂ (Matrix (Fin m) (Fin k) ℂ × Matrix (Fin m) (Fin q) ℂ)
  let τ := (Fin m × Fin k) ⊕ (Fin m × Fin q)
  let _ : TopologicalSpace (τ → ℂ) := affineZariskiTopology ℂ τ
  let σ := (Fin m × Fin r) ⊕ (Fin r × Fin k) ⊕ (Fin m × Fin q)
  let eTgt : (Matrix (Fin m) (Fin k) ℂ × Matrix (Fin m) (Fin q) ℂ) ≃ₗ[ℂ] (τ → ℂ) :=
    { toFun := fun p idx ↦ match idx with | Sum.inl (i, j) => p.1 i j | Sum.inr (i, j) => p.2 i j
      invFun := fun x ↦ (Matrix.of fun i j ↦ x (Sum.inl (i, j)),
        Matrix.of fun i j ↦ x (Sum.inr (i, j)))
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun x ↦ funext fun idx ↦ by rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ funext fun idx ↦ by rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      map_smul' := fun _ ⟨_, _⟩ ↦ funext fun idx ↦ by rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  let P : τ → MvPolynomial σ ℂ := fun idx ↦ match idx with
    | Sum.inl (i, j) =>
        ∑ t : Fin r, MvPolynomial.X (Sum.inl (i, t)) * MvPolynomial.X (Sum.inr (Sum.inl (t, j)))
    | Sum.inr (i, j) => MvPolynomial.X (Sum.inr (Sum.inr (i, j)))
  let detL (e : Fin r ↪ Fin m) : MvPolynomial σ ℂ :=
    (Matrix.of fun t s : Fin r ↦ MvPolynomial.X (Sum.inl (e t, s))).det
  let detR (c : Fin r ↪ Fin k) : MvPolynomial σ ℂ :=
    (Matrix.of fun s t : Fin r ↦ MvPolynomial.X (Sum.inr (Sum.inl (s, c t)))).det
  let U : Set (σ → ℂ) :=
    {x | (∃ e : Fin r ↪ Fin m, MvPolynomial.aeval x (detL e) ≠ 0) ∧
      (∃ c : Fin r ↪ Fin k, MvPolynomial.aeval x (detR c) ≠ 0)}
  have hU_open : @IsOpen (σ → ℂ) (affineZariskiTopology ℂ σ) U := by
    let _ : TopologicalSpace (σ → ℂ) := affineZariskiTopology ℂ σ
    have h1 : IsOpen (⋃ e : Fin r ↪ Fin m, {x : σ → ℂ | MvPolynomial.aeval x (detL e) ≠ 0}) :=
      isOpen_iUnion fun e ↦ isOpen_affineZariski_basicOpen (detL e)
    have h2 : IsOpen (⋃ c : Fin r ↪ Fin k, {x : σ → ℂ | MvPolynomial.aeval x (detR c) ≠ 0}) :=
      isOpen_iUnion fun c ↦ isOpen_affineZariski_basicOpen (detR c)
    convert h1.inter h2 using 1
    ext x; simp [U]
  have hU_ne : U.Nonempty := by
    let x₀ : σ → ℂ := fun w ↦ match w with
      | Sum.inl (i, t) => if (i : ℕ) = (t : ℕ) then 1 else 0
      | Sum.inr (Sum.inl (s, j)) => if (s : ℕ) = (j : ℕ) then 1 else 0
      | Sum.inr (Sum.inr _) => 0
    refine ⟨x₀, ⟨Fin.castLEEmb hrm, ?_⟩, ⟨Fin.castLEEmb hrk, ?_⟩⟩
    · change (MvPolynomial.aeval x₀).toRingHom (detL (Fin.castLEEmb hrm)) ≠ 0
      dsimp only [detL]
      rw [RingHom.map_det]
      have hm : ((Matrix.of fun t s : Fin r ↦
          (MvPolynomial.X (Sum.inl ((Fin.castLEEmb hrm) t, s)) : MvPolynomial σ ℂ)).map
          (MvPolynomial.aeval x₀).toRingHom) = 1 := by
        ext t s; simp [Matrix.one_apply, x₀, Fin.ext_iff]
      rw [RingHom.mapMatrix_apply, hm, Matrix.det_one]
      exact one_ne_zero
    · change (MvPolynomial.aeval x₀).toRingHom (detR (Fin.castLEEmb hrk)) ≠ 0
      dsimp only [detR]
      rw [RingHom.map_det]
      have hm : ((Matrix.of fun s t : Fin r ↦
          (MvPolynomial.X (Sum.inr (Sum.inl (s, (Fin.castLEEmb hrk) t))) : MvPolynomial σ ℂ)).map
          (MvPolynomial.aeval x₀).toRingHom) = 1 := by
        ext s t; simp [Matrix.one_apply, x₀, Fin.ext_iff]
      rw [RingHom.mapMatrix_apply, hm, Matrix.det_one]
      exact one_ne_zero
  have hU_irr : @IsIrreducible (σ → ℂ) (affineZariskiTopology ℂ σ) U :=
    isIrreducible_affineZariski_open_nonempty hU_open hU_ne
  have himg_irr := isIrreducible_affineZariski_image_poly P hU_irr
  have himg_eq :
      ((fun x idx ↦ MvPolynomial.aeval x (P idx)) '' U) = eTgt '' {p | p.1.rank = r} := by
    let getL (x : σ → ℂ) : Matrix (Fin m) (Fin r) ℂ := Matrix.of fun i t ↦ x (Sum.inl (i, t))
    let getR (x : σ → ℂ) : Matrix (Fin r) (Fin k) ℂ :=
      Matrix.of fun t j ↦ x (Sum.inr (Sum.inl (t, j)))
    let getW (x : σ → ℂ) : Matrix (Fin m) (Fin q) ℂ :=
      Matrix.of fun i j ↦ x (Sum.inr (Sum.inr (i, j)))
    have hx_mem (x : σ → ℂ) : x ∈ U ↔ (getL x).rank = r ∧ (getR x).rank = r := by
      have hL : (∃ e : Fin r ↪ Fin m, MvPolynomial.aeval x (detL e) ≠ 0) ↔ (getL x).rank = r := by
        have hle :
            (∃ e : Fin r ↪ Fin m, ((getL x).submatrix e id).det ≠ 0) ↔ r ≤ (getL x).rank := by
          rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
          exact ⟨fun ⟨e, he⟩ ↦ ⟨e, Function.Embedding.refl _, he⟩,
            fun ⟨e, c, h⟩ ↦ ⟨e, by
              have hc : Function.Bijective c := Finite.injective_iff_bijective.1 c.injective
              let π : Equiv.Perm (Fin r) := Equiv.ofBijective c hc
              have hsub : ((getL x).submatrix e id).submatrix id π = (getL x).submatrix e c := by
                ext a b; rfl
              intro h0
              rw [← hsub, Matrix.det_permute', h0, mul_zero] at h
              exact h rfl⟩⟩
        have heq_r : r ≤ (getL x).rank ↔ (getL x).rank = r :=
          ⟨fun h ↦ le_antisymm (by simpa using (getL x).rank_le_card_width) h, fun h ↦ h.ge⟩
        rw [← heq_r, ← hle]
        refine exists_congr fun e ↦ ?_
        have hdet : MvPolynomial.aeval x (detL e) = ((getL x).submatrix e id).det := by
          change (MvPolynomial.aeval x).toRingHom (detL e) = _
          dsimp only [detL]
          rw [RingHom.map_det]
          congr 1; ext a b; simp [getL]
        rw [hdet]
      have hR : (∃ c : Fin r ↪ Fin k, MvPolynomial.aeval x (detR c) ≠ 0) ↔ (getR x).rank = r := by
        have hle :
            (∃ c : Fin r ↪ Fin k, ((getR x).submatrix id c).det ≠ 0) ↔ r ≤ (getR x).rank := by
          rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
          exact ⟨fun ⟨c, hc⟩ ↦ ⟨Function.Embedding.refl _, c, hc⟩,
            fun ⟨e, c, h⟩ ↦ ⟨c, by
              have he : Function.Bijective e := Finite.injective_iff_bijective.1 e.injective
              let π : Equiv.Perm (Fin r) := Equiv.ofBijective e he
              have hsub : ((getR x).submatrix id c).submatrix π id = (getR x).submatrix e c := by
                ext a b; rfl
              intro h0
              rw [← hsub, Matrix.det_permute, h0, mul_zero] at h
              exact h rfl⟩⟩
        have heq_r : r ≤ (getR x).rank ↔ (getR x).rank = r :=
          ⟨fun h ↦ le_antisymm (by simpa using (getR x).rank_le_card_height) h, fun h ↦ h.ge⟩
        rw [← heq_r, ← hle]
        refine exists_congr fun c ↦ ?_
        have hdet : MvPolynomial.aeval x (detR c) = ((getR x).submatrix id c).det := by
          change (MvPolynomial.aeval x).toRingHom (detR c) = _
          dsimp only [detR]
          rw [RingHom.map_det]
          congr 1; ext a b; simp [getR]
        rw [hdet]
      exact and_congr hL hR
    have hP_eq (x : σ → ℂ) :
        (fun idx ↦ MvPolynomial.aeval x (P idx)) = eTgt (getL x * getR x, getW x) := by
      ext idx
      rcases idx with ⟨i, j⟩ | ⟨i, j⟩
      · simp [P, eTgt, getL, getR, Matrix.mul_apply]
      · simp [P, eTgt, getW]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hx_mem] at hx
      refine ⟨(getL x * getR x, getW x), ?_, (hP_eq x).symm⟩
      change (getL x * getR x).rank = r
      rw [Matrix.rank_mul_eq_right_of_rank_eq_card _ _ (by simpa using hx.1), hx.2]
    · rintro ⟨⟨B, W⟩, hB, rfl⟩
      change B.rank = r at hB
      obtain ⟨L₀, R₀, hLR⟩ := B.exists_eq_mul_fin_rank
      let L : Matrix (Fin m) (Fin r) ℂ := L₀.submatrix id (finCongr hB.symm)
      let R : Matrix (Fin r) (Fin k) ℂ := R₀.submatrix (finCongr hB.symm) id
      have hBLR : B = L * R := by
        ext i j
        rw [hLR, Matrix.mul_apply, Matrix.mul_apply]
        exact (Fintype.sum_equiv (finCongr hB.symm) _ _ fun _ ↦ rfl).symm
      have hL_rank : L.rank = r := by
        simpa using Matrix.rank_left_factor_eq (by simpa using hB) hBLR
      have hR_rank : R.rank = r := by
        refine le_antisymm (by simpa using R.rank_le_card_height) ?_
        have hge : B.rank ≤ R.rank := by rw [hBLR]; exact Matrix.rank_mul_le_right L R
        omega
      let x : σ → ℂ := fun w ↦ match w with
        | Sum.inl (i, t) => L i t
        | Sum.inr (Sum.inl (t, j)) => R t j
        | Sum.inr (Sum.inr (i, j)) => W i j
      have hxL : getL x = L := rfl
      have hxR : getR x = R := rfl
      have hxW : getW x = W := rfl
      refine ⟨x, (hx_mem x).2 ⟨hxL ▸ hL_rank, hxR ▸ hR_rank⟩, ?_⟩
      dsimp only
      rw [hP_eq x, hxL, hxR, hxW, ← hBLR]
  rw [himg_eq] at himg_irr
  have himg_pre := himg_irr.image (Module.zariskiHomeomorph eTgt).symm
    (Module.zariskiHomeomorph eTgt).symm.continuous.continuousOn
  have heq_set : (Module.zariskiHomeomorph eTgt).symm '' (eTgt '' {p | p.1.rank = r}) =
      {p | p.1.rank = r} := by
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      simpa using hq
    · intro hp
      exact ⟨eTgt p, ⟨p, hp, rfl⟩, by simp⟩
  rwa [heq_set] at himg_pre

/-- Each nonempty fiber of `forgetLast` over `A' ∈ H_{\vec{d'}}(\vec{r'})` is Zariski irreducible
(`symm.tex` lines 50–54). -/
theorem isIrreducible_zariski_forgetLast_fiber {n : ℕ} (V : Fin (n + 2) → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    {r : Fin (n + 2) → ℕ} (hr : IsAdmissibleRankSeq (fun j ↦ Module.finrank ℂ (V j)) r)
    {A' : QuiverRep (fun j ↦ V j.castSucc)}
    (hA' : A' ∈ rankStratum (fun j ↦ V j.castSucc) (Fin.init r)) :
    @IsIrreducible (V (Fin.last n).castSucc →ₗ[ℂ] V (Fin.last (n + 1)))
      (Module.zariskiTopology ℂ (V (Fin.last n).castSucc →ₗ[ℂ] V (Fin.last (n + 1))))
      {Alast | Module.finrank ℂ (LinearMap.range (Alast.comp (prefixComp A' (Fin.last n)))) =
        r (Fin.last (n + 1))} := by
  let e := forgetLastFiberEquiv hA'
  let dlast := Module.finrank ℂ (V (Fin.last (n + 1)))
  let rprev := r (Fin.last n).castSucc
  let dprev := Module.finrank ℂ (V (Fin.last n).castSucc)
  let rlast := r (Fin.last (n + 1))
  have hirr_mat := isIrreducible_zariski_matrixRankEq_prod dlast rprev (dprev - rprev) rlast
    (hr.2.2 (Fin.last (n + 1))) (hr.2.1 (Fin.le_last _))
  have hpre :
      {Alast | Module.finrank ℂ (LinearMap.range (Alast.comp (prefixComp A' (Fin.last n)))) =
        rlast} = e ⁻¹' {p | p.1.rank = rlast} := by
    ext Alast
    exact forgetLastFiberEquiv_mem_iff hA' Alast
  rw [hpre]
  let M := Matrix (Fin dlast) (Fin rprev) ℂ × Matrix (Fin dlast) (Fin (dprev - rprev)) ℂ
  let _ : TopologicalSpace (V (Fin.last n).castSucc →ₗ[ℂ] V (Fin.last (n + 1))) :=
    Module.zariskiTopology ℂ (V (Fin.last n).castSucc →ₗ[ℂ] V (Fin.last (n + 1)))
  let _ : TopologicalSpace M := Module.zariskiTopology ℂ M
  let _ : TopologicalSpace (Fin (Module.finrank ℂ M) → ℂ) :=
    affineZariskiTopology ℂ (Fin (Module.finrank ℂ M))
  let bTarget := Module.finBasis ℂ M
  let eCoord := (e.trans bTarget.equivFun)
  let h1 := Module.zariskiHomeomorph bTarget.equivFun
  let h2 := Module.zariskiHomeomorph eCoord
  have hpre' : e ⁻¹' {p : M | p.1.rank = rlast} =
      h2.symm '' (h1 '' {p : M | p.1.rank = rlast}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, h1, h2, eCoord]
    constructor
    · intro hx
      exact ⟨bTarget.equivFun (e x), ⟨e x, hx, rfl⟩,
        by simp [Module.zariskiHomeomorph_symm_apply]⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have he_eq : e (h2.symm (h1 y)) = y := by
        simp [h1, h2, eCoord]
      rw [he_eq]
      exact hy
  rw [hpre']
  exact (hirr_mat.image h1 h1.continuous.continuousOn).image h2.symm
    h2.symm.continuous.continuousOn

end OrbitsAndForgetfulMap

end Papers.arxiv_2607_09386
