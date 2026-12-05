module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28224.ModelSpace

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# General RKHS Equilibrium Function and Optimality Conditions

Formalization of the equilibrium function optimality criteria (`def:EquibFun`, `thm:equibCond`,
`thm:equibCondDistinct`) from Section 4 of *Norm-optimal model order reduction in reproducing kernel
Hilbert spaces* (`arXiv:2610.28224`).

## Main declarations

- `multCount`, `multCount_pos`, `multCount_le`: tuple repetition multiplicity `m_{μ_i}`.
- `equibSubspace`, `equibSubspace_coe`, `equibSubspace_eq_span_of_injective`: canonical
  `r`-dimensional model subspace `V_r(μ)` packaged as a `ClosedSubmodule`.
- `equibFun`, `equibFun_def`: general RKHS equilibrium function `D : Ω^r → ℂ^r`.
- `equibCond`: vanishing of `equibFun` yields Hermite interpolation and orthogonality at
  `G_r = P_{V_r(μ)}[G]` (`thm:equibCond`).
- `equibCondDistinct_mp`, `equibCondDistinct_iff`, `equibCondDistinct_not_iff_without_proj`:
  distinct-center equivalence under `G_r = P_{V_r}[G]` and counterexample showing the necessity of
  the projection assumption (`thm:equibCondDistinct`).

## Formalization Notes

In `thm:equibCondDistinct` (`necessary_conditions.tex:727-736`), `D(λ̃) = 0` depends only on `λ̃`
and `G`, so the backward implication requires `G_r = P_{V_r}[G]` (see
`equibCondDistinct_not_iff_without_proj`).
-/

@[expose] public section
noncomputable section

open Complex InnerProductSpace Metric Set Submodule Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2610_28224

section EquilibriumDefs

/-- Multiplicity `m_{μ_i}` counting occurrences of `μ i` in `μ : Fin r → ↥Ω` (`def:EquibFun`). -/
def multCount {Ω : Set ℂ} {r : ℕ} (μ : Fin r → ↥Ω) (i : Fin r) : ℕ :=
  (Finset.univ.filter fun l : Fin r ↦ μ l = μ i).card

theorem multCount_pos {Ω : Set ℂ} {r : ℕ} (μ : Fin r → ↥Ω) (i : Fin r) :
    1 ≤ multCount μ i :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

theorem multCount_le {Ω : Set ℂ} {r : ℕ} (μ : Fin r → ↥Ω) (i : Fin r) :
    multCount μ i ≤ r :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin r)

/-- Canonical `r`-dimensional model subspace `V_r(μ)` associated with a tuple `μ : Fin r → ↥Ω`,
packaged as a `ClosedSubmodule` (`def:EquibFun`). -/
def equibSubspace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {r : ℕ} (μ : Fin r → ↥Ω) : ClosedSubmodule ℂ H :=
  ⟨Submodule.span ℂ
      {v : H | ∃ (i : Fin r) (d : ℕ), d < multCount μ i ∧ v = conjWirtingerSlice H Ω d (μ i).1},
    by
      have hfin : Set.Finite
          {v : H | ∃ (i : Fin r) (d : ℕ),
            d < multCount μ i ∧ v = conjWirtingerSlice H Ω d (μ i).1} := by
        have hsub :
            {v : H | ∃ (i : Fin r) (d : ℕ),
              d < multCount μ i ∧ v = conjWirtingerSlice H Ω d (μ i).1} =
              Set.range (fun p : Fin r × Fin (r + 1) ↦
                if p.2.1 < multCount μ p.1 then conjWirtingerSlice H Ω p.2.1 (μ p.1).1
                else conjWirtingerSlice H Ω 0 (μ p.1).1) := by
          ext v
          constructor
          · rintro ⟨i, d, hd, rfl⟩
            have hd' : d < r + 1 := lt_of_lt_of_le hd ((multCount_le μ i).trans (Nat.le_succ r))
            exact ⟨(i, ⟨d, hd'⟩), by simp [hd]⟩
          · rintro ⟨⟨i, d⟩, rfl⟩
            by_cases hd : d.1 < multCount μ i
            · exact ⟨i, d.1, hd, by simp [hd]⟩
            · exact ⟨i, 0, multCount_pos μ i, by simp [hd]⟩
        rw [hsub]
        exact Set.finite_range _
      have : FiniteDimensional ℂ (Submodule.span ℂ _) :=
        FiniteDimensional.span_of_finite ℂ hfin
      exact Submodule.isClosed_of_finiteDimensional _⟩

/-- General RKHS equilibrium function `D : Ω^r → ℂ^r` (`def:EquibFun`). -/
def equibFun (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {r : ℕ} (G : H) (μ : Fin r → ↥Ω) (i : Fin r) : ℂ :=
  iteratedWirtingerDeriv H Ω G (multCount μ i) (μ i).1 -
    iteratedWirtingerDeriv H Ω (((equibSubspace H Ω μ : Submodule ℂ H).starProjection G : H))
      (multCount μ i) (μ i).1

end EquilibriumDefs

section EquilibriumOptimality

variable {Ω : Set ℂ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [RKHS ℂ H ↥Ω ℂ]

theorem equibSubspace_coe {r : ℕ} (μ : Fin r → ↥Ω) :
    (equibSubspace H Ω μ : Submodule ℂ H) = Submodule.span ℂ
      {v : H | ∃ (i : Fin r) (d : ℕ), d < multCount μ i ∧ v = conjWirtingerSlice H Ω d (μ i).1} :=
  rfl

theorem equibSubspace_eq_span_of_injective {r : ℕ} {μ : Fin r → ↥Ω} (hμ : Function.Injective μ) :
    (equibSubspace H Ω μ : Submodule ℂ H) =
      Submodule.span ℂ (Set.range fun i : Fin r ↦ RKHS.scalarKer H (μ i)) := by
  have hmc : ∀ i : Fin r, multCount μ i = 1 := fun i ↦ by
    have hfilt : Finset.univ.filter (fun l : Fin r ↦ μ l = μ i) = {i} := by
      ext l
      simp [hμ.eq_iff]
    rw [multCount, hfilt, Finset.card_singleton]
  rw [equibSubspace_coe]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨i, d, hd, rfl⟩
    rw [hmc i] at hd
    obtain rfl : d = 0 := Nat.lt_one_iff.mp hd
    exact ⟨i, by rw [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (μ i).2]⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i, 0, by rw [hmc i]; exact zero_lt_one,
      by rw [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (μ i).2]⟩

theorem equibFun_def {r : ℕ} (G : H) (μ : Fin r → ↥Ω) (i : Fin r) :
    equibFun H Ω G μ i =
      iteratedWirtingerDeriv H Ω G (multCount μ i) (μ i).1 -
        iteratedWirtingerDeriv H Ω (((equibSubspace H Ω μ : Submodule ℂ H).starProjection G : H))
          (multCount μ i) (μ i).1 := rfl

/-- Zero of the equilibrium function implies Hermite interpolation and orthogonality at
`G_r = P_{V_r(μ)}[G]` (`thm:equibCond`). -/
theorem equibCond {m r : ℕ} (hΩ : IsOpen Ω)
    (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω)
    (G : H) {μ : Fin r → ↥Ω} (hmult : ∀ i : Fin r, multCount μ i ≤ m)
    (heq : ∀ i : Fin r, equibFun H Ω G μ i = 0) :
    let Gr : H := ((equibSubspace H Ω μ : Submodule ℂ H).starProjection G : H)
    (∀ i : Fin r, ∀ d ≤ multCount μ i,
      iteratedWirtingerDeriv H Ω G d (μ i).1 = iteratedWirtingerDeriv H Ω Gr d (μ i).1) ∧
    (∀ H₁ ∈ (equibSubspace H Ω μ : Submodule ℂ H),
      ∀ H₂ ∈ Submodule.span ℂ
        {v : H | ∃ (i : Fin r) (d : ℕ),
          d < multCount μ i ∧ v = conjWirtingerSlice H Ω (d + 1) (μ i).1},
      ⟪G - Gr, H₁ + H₂⟫_ℂ = 0) := by
  intro Gr
  have horth_V : G - Gr ∈ (equibSubspace H Ω μ : Submodule ℂ H)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal G
  have hper_le : ∀ i : Fin r, ∀ d ≤ multCount μ i,
      ⟪G - Gr, conjWirtingerSlice H Ω d (μ i).1⟫_ℂ = 0 := by
    intro i d hd
    by_cases hdlt : d < multCount μ i
    · have hmem : conjWirtingerSlice H Ω d (μ i).1 ∈ (equibSubspace H Ω μ : Submodule ℂ H) := by
        rw [equibSubspace_coe]
        exact Submodule.subset_span ⟨i, d, hdlt, rfl⟩
      rw [inner_eq_zero_symm]
      exact (Submodule.mem_orthogonal _ _).mp horth_V _ hmem
    · obtain rfl : d = multCount μ i := by omega
      have h0 := heq i
      rw [equibFun_def, ← inner_conjWirtingerSlice_iterated_eq hΩ hm G (hmult i) (μ i).1 (μ i).2,
        ← inner_conjWirtingerSlice_iterated_eq hΩ hm Gr (hmult i) (μ i).1 (μ i).2,
        ← inner_sub_right, ← inner_conj_symm, map_eq_zero] at h0
      exact h0
  refine ⟨?_, ?_⟩
  · intro i d hd
    have hdm : d ≤ m := hd.trans (hmult i)
    rw [← sub_eq_zero, ← inner_conjWirtingerSlice_iterated_eq hΩ hm G hdm (μ i).1 (μ i).2,
      ← inner_conjWirtingerSlice_iterated_eq hΩ hm Gr hdm (μ i).1 (μ i).2,
      ← inner_sub_right, ← inner_conj_symm, hper_le i d hd, map_zero]
  · intro H₁ hH₁ H₂ hH₂
    have h1 : ⟪G - Gr, H₁⟫_ℂ = 0 := by
      rw [inner_eq_zero_symm]
      exact (Submodule.mem_orthogonal _ _).mp horth_V _ hH₁
    have h2 : ⟪G - Gr, H₂⟫_ℂ = 0 := by
      have hle : Submodule.span ℂ
          {v : H | ∃ (i : Fin r) (d : ℕ),
            d < multCount μ i ∧ v = conjWirtingerSlice H Ω (d + 1) (μ i).1} ≤
          LinearMap.ker (innerSL ℂ (G - Gr)).toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨i, d, hd, rfl⟩
        exact hper_le i (d + 1) hd
      exact hle hH₂
    rw [inner_add_right, h1, h2, add_zero]

/-- Forward direction of `thm:equibCondDistinct`: for distinct centers `lam` and any
`G_r ∈ V_r^{lam}`, `G(lam_j) = G_r(lam_j)` and `G'(lam_j) = G_r'(lam_j)` imply
`G_r = P_{V_r}[G]` and `equibFun H Ω G lam = 0`. -/
theorem equibCondDistinct_mp {r : ℕ} (G Gr : H) {lam : Fin r → ↥Ω} (hlam : Function.Injective lam)
    (hGr : Gr ∈ Submodule.span ℂ (Set.range fun j : Fin r ↦ RKHS.scalarKer H (lam j)))
    (h0 : ∀ j : Fin r, evalExt H Ω G (lam j).1 = evalExt H Ω Gr (lam j).1)
    (h1 : ∀ j : Fin r,
      iteratedWirtingerDeriv H Ω G 1 (lam j).1 = iteratedWirtingerDeriv H Ω Gr 1 (lam j).1) :
    Gr = ((equibSubspace H Ω lam : Submodule ℂ H).starProjection G : H) ∧
      ∀ j : Fin r, equibFun H Ω G lam j = 0 := by
  have hGr' : Gr ∈ (equibSubspace H Ω lam : Submodule ℂ H) := by
    rw [equibSubspace_eq_span_of_injective hlam]
    exact hGr
  have horth : G - Gr ∈ (equibSubspace H Ω lam : Submodule ℂ H)ᗮ := by
    rw [equibSubspace_eq_span_of_injective hlam, Submodule.mem_orthogonal]
    intro v hv
    have hle : Submodule.span ℂ (Set.range fun j : Fin r ↦ RKHS.scalarKer H (lam j)) ≤
        LinearMap.ker (innerSL ℂ (G - Gr)).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change ⟪G - Gr, RKHS.scalarKer H (lam j)⟫_ℂ = 0
      rw [inner_sub_left, RKHS.inner_scalarKer_right, RKHS.inner_scalarKer_right,
        ← evalExt_apply_mem G (lam j).2, ← evalExt_apply_mem Gr (lam j).2, h0 j, sub_self]
    rw [inner_eq_zero_symm]
    exact hle hv
  have hproj : Gr = ((equibSubspace H Ω lam : Submodule ℂ H).starProjection G : H) :=
    (Submodule.eq_starProjection_of_mem_orthogonal hGr' horth).symm
  refine ⟨hproj, fun j ↦ ?_⟩
  have hmc : multCount lam j = 1 := by
    have hfilt : Finset.univ.filter (fun l : Fin r ↦ lam l = lam j) = {j} := by
      ext l
      simp [hlam.eq_iff]
    rw [multCount, hfilt, Finset.card_singleton]
  rw [equibFun_def, hmc, ← hproj, h1 j, sub_self]

/-- Full equivalence of `thm:equibCondDistinct` when `G_r = P_{V_r}[G]` (distinct centers). -/
theorem equibCondDistinct_iff {m r : ℕ} (hm_pos : 1 ≤ m) (hΩ : IsOpen Ω)
    (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω)
    (G : H) {lam : Fin r → ↥Ω} (hlam : Function.Injective lam) :
    let Gr : H := ((equibSubspace H Ω lam : Submodule ℂ H).starProjection G : H)
    (∀ j : Fin r,
        evalExt H Ω G (lam j).1 = evalExt H Ω Gr (lam j).1 ∧
        iteratedWirtingerDeriv H Ω G 1 (lam j).1 = iteratedWirtingerDeriv H Ω Gr 1 (lam j).1) ↔
      (∀ j : Fin r, equibFun H Ω G lam j = 0) := by
  intro Gr
  have hmc : ∀ j : Fin r, multCount lam j = 1 := fun j ↦ by
    have hfilt : Finset.univ.filter (fun l : Fin r ↦ lam l = lam j) = {j} := by
      ext l
      simp [hlam.eq_iff]
    rw [multCount, hfilt, Finset.card_singleton]
  constructor
  · intro h
    exact (equibCondDistinct_mp G Gr hlam
      (by
        rw [← equibSubspace_eq_span_of_injective hlam]
        exact Submodule.starProjection_apply_mem _ G)
      (fun j ↦ (h j).1) (fun j ↦ (h j).2)).2
  · intro heq j
    have hcond := (equibCond hΩ hm G (fun i ↦ by rw [hmc i]; exact hm_pos) heq).1 j
    exact ⟨by simpa using hcond 0 (Nat.zero_le _),
      by simpa [hmc j] using hcond (multCount lam j) le_rfl⟩

/-- Counterexample showing that without `G_r = P_{V_r}[G]`, `equibFun H Ω G lam = 0` does not
imply `G(lam j) = G_r(lam j)` for an arbitrary order-1 `G_r ∈ V_r^{lam}`
(`thm:equibCondDistinct`). -/
theorem equibCondDistinct_not_iff_without_proj :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : RKHS ℂ H ↥(Set.univ : Set ℂ) ℂ) (G Gr : H) (lam : Fin 1 → ↥(Set.univ : Set ℂ)),
      Function.Injective lam ∧
      HasModelOrder H Set.univ 1 Gr ∧
      Gr ∈ Submodule.span ℂ (Set.range fun j ↦ RKHS.scalarKer H (lam j)) ∧
      (∀ j, equibFun H Set.univ G lam j = 0) ∧
      evalExt H Set.univ G (lam 0).1 ≠ evalExt H Set.univ Gr (lam 0).1 := by
  let H₀ := EuclideanSpace ℂ (Fin 2)
  let toFun : H₀ →ₗ[ℂ] (↥(Set.univ : Set ℂ) → ℂ) :=
    { toFun := fun c z ↦ c.ofLp 0 + c.ofLp 1 * z.1
      map_add' := fun u v ↦ by
        ext z
        have h : ∀ i : Fin 2, (u + v).ofLp i = u.ofLp i + v.ofLp i := fun _ ↦ rfl
        change (u + v).ofLp 0 + (u + v).ofLp 1 * z.1 = _
        simp only [Pi.add_apply, h]; ring
      map_smul' := fun a u ↦ by
        ext z
        have h : ∀ i : Fin 2, (a • u).ofLp i = a * u.ofLp i := fun _ ↦ rfl
        change (a • u).ofLp 0 + (a • u).ofLp 1 * z.1 = _
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h]; ring }
  let φ : Fin 2 → H₀ := EuclideanSpace.basisFun (Fin 2) ℂ
  have hφ : LinearIndependent ℂ φ :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.linearIndependent
  let H := FinDimFunctionSpace toFun φ hφ
  have hto : Function.Injective toFun := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 : toFun c ⟨0, trivial⟩ = 0 := congrFun hc ⟨0, trivial⟩
    have h1 : toFun c ⟨1, trivial⟩ = 0 := congrFun hc ⟨1, trivial⟩
    simp only [toFun, LinearMap.coe_mk, AddHom.coe_mk, mul_zero, add_zero, mul_one] at h0 h1
    ext i
    fin_cases i
    · exact h0
    · simpa [h0] using h1
  let instR : RKHS ℂ H ↥(Set.univ : Set ℂ) ℂ := FinDimFunctionSpace.rkhsOfInjective hto
  let G : H := ⟨φ 0⟩
  let lam : Fin 1 → ↥(Set.univ : Set ℂ) := fun _ ↦ ⟨0, trivial⟩
  have hinner : ∀ (i : Fin 2) (u : H), ⟪(⟨φ i⟩ : H), u⟫_ℂ = u.coords.ofLp i := fun i u ↦ by
    change ⟪EuclideanSpace.basisFun (Fin 2) ℂ i, u.coords⟫_ℂ = u.coords.ofLp i
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hG_ker : G = RKHS.scalarKer H (lam 0) := by
    ext k
    have hker : ∀ i : Fin 2, (RKHS.scalarKer H (lam 0)).coords.ofLp i =
        if i = 0 then 1 else 0 := by
      intro i
      let ei : H := ⟨φ i⟩
      rw [← hinner i (RKHS.scalarKer H (lam 0)), RKHS.inner_scalarKer_right]
      have hlam0 : (ei : ↥(Set.univ : Set ℂ) → ℂ) (lam 0) = toFun (φ i) (lam 0) := by
        have hsum : ei.toAmbient = φ i := by
          change ∑ j : Fin 2, (φ i).ofLp j • φ j = φ i
          rw [Finset.sum_eq_single i]
          · simp [φ, EuclideanSpace.basisFun_apply]
          · intro j _ hji
            simp [φ, EuclideanSpace.basisFun_apply, Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        change toFun ei.toAmbient (lam 0) = _
        rw [hsum]
      rw [hlam0]
      fin_cases i <;> simp [toFun, lam, φ, EuclideanSpace.basisFun_apply]
    fin_cases k <;> simp [hker, G, φ, EuclideanSpace.basisFun_apply]
  have hG_mem : G ∈ (equibSubspace H Set.univ lam : Submodule ℂ H) := by
    rw [equibSubspace_eq_span_of_injective (fun a b _ ↦ Subsingleton.elim a b), hG_ker]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hproj : ((equibSubspace H Set.univ lam : Submodule ℂ H).starProjection G : H) = G :=
    Submodule.starProjection_eq_self_iff.mpr hG_mem
  have heq : ∀ j : Fin 1, equibFun H Set.univ G lam j = 0 := fun j ↦ by
    rw [equibFun_def, hproj, sub_self]
  let Gr : H := (1 / 2 : ℂ) • RKHS.scalarKer H (lam 0)
  have hGr_mem : Gr ∈ Submodule.span ℂ (Set.range fun j ↦ RKHS.scalarKer H (lam j)) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hG0 : (G : ↥(Set.univ : Set ℂ) → ℂ) (lam 0) = 1 := by
    rw [← RKHS.inner_scalarKer_left, ← hG_ker, hinner 0 G]
    simp [G, φ, EuclideanSpace.basisFun_apply]
  have hGr0 : (Gr : ↥(Set.univ : Set ℂ) → ℂ) (lam 0) = 1 / 2 := by
    rw [← RKHS.inner_scalarKer_left]
    change ⟪RKHS.scalarKer H (lam 0), (1 / 2 : ℂ) • RKHS.scalarKer H (lam 0)⟫_ℂ = 1 / 2
    rw [inner_smul_right, RKHS.inner_scalarKer_left, ← hG_ker, hG0, mul_one]
  have hGr_ord : HasModelOrder H Set.univ 1 Gr := by
    refine ⟨⟨lam, fun a b _ ↦ Subsingleton.elim a b, hGr_mem⟩, fun r hr ⟨lam', _, hGr'⟩ ↦ ?_⟩
    obtain rfl : r = 0 := Nat.lt_one_iff.mp hr
    have hbot : Submodule.span ℂ (Set.range fun j : Fin 0 ↦ RKHS.scalarKer H (lam' j)) = ⊥ := by
      rw [Set.range_eq_empty, Submodule.span_empty]
    rw [hbot, Submodule.mem_bot] at hGr'
    have hzero : (Gr : ↥(Set.univ : Set ℂ) → ℂ) (lam 0) = 0 := by
      rw [hGr', RKHS.coe_zero, Pi.zero_apply]
    rw [hGr0] at hzero
    norm_num at hzero
  have hne : evalExt H Set.univ G (lam 0).1 ≠ evalExt H Set.univ Gr (lam 0).1 := by
    rw [evalExt_apply_mem G (Set.mem_univ _), evalExt_apply_mem Gr (Set.mem_univ _), hG0, hGr0]
    norm_num
  exact ⟨H, inferInstance, inferInstance, inferInstance, instR, G, Gr, lam,
    fun a b _ ↦ Subsingleton.elim a b, hGr_ord, hGr_mem, heq, hne⟩

end EquilibriumOptimality

end Papers.arxiv_2610_28224
