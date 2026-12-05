module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Chang, QuanYu Tang, "Obstructions to
   Jacobi-Finiteness of Quivers with Potentials", arXiv:2609.11200,
   https://arxiv.org/abs/2609.11200. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Filtered Spanning Estimate and Filtered Hilbert Polynomials

This module defines the filtered Hilbert polynomial
`Papers.arxiv_2609_11200.filteredHilbertPoly` for an `ℕ`-indexed filtration of a vector space and
develops its basic properties, exact-sequence additivity, telescoping quotient formula, and filtered
spanning upper bound, together with a concrete nontrivial witness on `Fin 3 → ℚ`.

## Main declarations

* `Papers.arxiv_2609_11200.filteredHilbertPoly`,
  `Papers.arxiv_2609_11200.filteredHilbertPoly_def`,
  `Papers.arxiv_2609_11200.filteredHilbertPoly_eq_sum`,
  `Papers.arxiv_2609_11200.filteredHilbertPoly_nonneg`,
  `Papers.arxiv_2609_11200.summable_filteredHilbertPoly`: the filtered Hilbert polynomial
  `∑' q, dim_K(F q / (F (q + 1) ∩ F q)) * ρ ^ q`, finite-sum reduction for nilpotent filtrations,
  and nonnegativity for `0 ≤ ρ`.
* `Papers.arxiv_2609_11200.filteredHilbertPoly_eq_of_equiv`: invariance under
  filtration-preserving linear equivalences.
* `Papers.arxiv_2609_11200.filteredHilbertPoly_eq_add_of_exact`,
  `Papers.arxiv_2609_11200.filteredHilbertPoly_eq_add`: additivity on strict short exact
  sequences of finite-dimensional filtered vector spaces.
* `Papers.arxiv_2609_11200.finrank_quotient_eq_sum_layers`,
  `Papers.arxiv_2609_11200.filteredHilbertPoly_eq_one_sub_mul_tsum`,
  `Papers.arxiv_2609_11200.filteredHilbertPoly_le_sum_pow`: layer-sum telescoping identity and
  the filtered spanning estimate `filteredHilbertPoly K F ρ ≤ ∑ l : Λ, ρ ^ d l`.
* `Papers.arxiv_2609_11200.fin3TailFiltration`,
  `Papers.arxiv_2609_11200.fin3TailFiltration_def`,
  `Papers.arxiv_2609_11200.mem_fin3TailFiltration_iff`,
  `Papers.arxiv_2609_11200.fin3TailFiltration_eq_span`,
  `Papers.arxiv_2609_11200.filteredHilbertPoly_fin3TailFiltration_one_half`,
  `Papers.arxiv_2609_11200.filteredHilbertPoly_span_fin3_one_half`,
  `Papers.arxiv_2609_11200.filteredHilbertPoly_fin3TailFiltration_le_witness`,
  `Papers.arxiv_2609_11200.filteredHilbertPoly_fin3_add_witness`: concrete `[Nontrivial]`
  witnesses on `Fin 3 → ℚ` evaluating `filteredHilbertPoly ℚ fin3TailFiltration (1 / 2) = 7 / 4`
  and verifying the filtered spanning bound and exact-sequence additivity.

## Source correspondence

* `20260910.tex` (`arXiv:2609.11200v1`):
   (filtered Hilbert polynomial and
  ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11200

section FilteredHilbertPoly

/-- The filtered Hilbert polynomial associated to an `ℕ`-indexed family of subspaces
`F : ℕ → Submodule K X` evaluated at `ρ : ℝ`. -/
noncomputable def filteredHilbertPoly (K : Type*) {X : Type*} [Field K] [AddCommGroup X]
    [Module K X] (F : ℕ → Submodule K X) (ρ : ℝ) : ℝ :=
  ∑' q : ℕ, (Module.finrank K (F q ⧸ (F (q + 1)).comap (F q).subtype) : ℝ) * ρ ^ q

/-- Definitional formula for `Papers.arxiv_2609_11200.filteredHilbertPoly`. -/
theorem filteredHilbertPoly_def (K : Type*) {X : Type*} [Field K] [AddCommGroup X]
    [Module K X] (F : ℕ → Submodule K X) (ρ : ℝ) :
    filteredHilbertPoly K F ρ =
      ∑' q : ℕ, (Module.finrank K (F q ⧸ (F (q + 1)).comap (F q).subtype) : ℝ) * ρ ^ q := by
  rfl

private lemma finrank_layer_eq_zero_of_eq_bot {K X : Type*} [Field K] [AddCommGroup X]
    [Module K X] {F : ℕ → Submodule K X} {q : ℕ} (hFq : F q = ⊥) :
    Module.finrank K (F q ⧸ (F (q + 1)).comap (F q).subtype) = 0 := by
  have : Subsingleton (F q) := by
    rw [hFq]
    infer_instance
  exact Module.finrank_zero_of_subsingleton

/-- If `F q = ⊥` for all `q ≥ N`, then `Papers.arxiv_2609_11200.filteredHilbertPoly` equals the
finite sum over `Finset.range N`. -/
theorem filteredHilbertPoly_eq_sum {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {F : ℕ → Submodule K X} {N : ℕ} (hFnil : ∀ q ≥ N, F q = ⊥) (ρ : ℝ) :
    filteredHilbertPoly K F ρ =
      ∑ q ∈ Finset.range N,
        (Module.finrank K (F q ⧸ (F (q + 1)).comap (F q).subtype) : ℝ) * ρ ^ q := by
  rw [filteredHilbertPoly_def, tsum_eq_sum]
  intro q hq
  have hqN : N ≤ q := by simpa [Finset.mem_range] using hq
  rw [finrank_layer_eq_zero_of_eq_bot (hFnil q hqN), Nat.cast_zero, zero_mul]

/-- Congruence of `Papers.arxiv_2609_11200.filteredHilbertPoly` under pointwise equality of
filtrations. -/
theorem filteredHilbertPoly_congr {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {F G : ℕ → Submodule K X} (h : ∀ q, F q = G q) (ρ : ℝ) :
    filteredHilbertPoly K F ρ = filteredHilbertPoly K G ρ := by
  rw [funext h]

/-- The filtered Hilbert polynomial of the constant `⊥` filtration is `0`. -/
@[simp]
theorem filteredHilbertPoly_bot (K : Type*) {X : Type*} [Field K] [AddCommGroup X] [Module K X]
    (ρ : ℝ) :
    filteredHilbertPoly K (fun _ : ℕ ↦ (⊥ : Submodule K X)) ρ = 0 := by
  rw [filteredHilbertPoly_eq_sum (N := 0) (fun _ _ ↦ rfl) ρ]
  simp

/-- Evaluating `Papers.arxiv_2609_11200.filteredHilbertPoly` at `ρ = 0` yields the dimension of
the zeroth graded quotient `F 0 / (F 1 ∩ F 0)`. -/
@[simp]
theorem filteredHilbertPoly_zero (K : Type*) {X : Type*} [Field K] [AddCommGroup X] [Module K X]
    (F : ℕ → Submodule K X) :
    filteredHilbertPoly K F 0 =
      (Module.finrank K (F 0 ⧸ (F 1).comap (F 0).subtype) : ℝ) := by
  rw [filteredHilbertPoly_def, tsum_eq_single 0]
  · simp
  · intro q hq
    simp [hq]

/-- If `F q = ⊥` for all sufficiently large `q`, the series defining
`Papers.arxiv_2609_11200.filteredHilbertPoly` is summable. -/
theorem summable_filteredHilbertPoly {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {F : ℕ → Submodule K X} (hFnil : ∃ N, ∀ q ≥ N, F q = ⊥) (ρ : ℝ) :
    Summable fun q : ℕ ↦
      (Module.finrank K (F q ⧸ (F (q + 1)).comap (F q).subtype) : ℝ) * ρ ^ q := by
  obtain ⟨N, hN⟩ := hFnil
  refine summable_of_ne_finset_zero (s := Finset.range N) fun q hq ↦ ?_
  have hqN : N ≤ q := by simpa [Finset.mem_range] using hq
  rw [finrank_layer_eq_zero_of_eq_bot (hN q hqN), Nat.cast_zero, zero_mul]

/-- `Papers.arxiv_2609_11200.filteredHilbertPoly` is nonnegative whenever `0 ≤ ρ`. -/
theorem filteredHilbertPoly_nonneg {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    (F : ℕ → Submodule K X) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ filteredHilbertPoly K F ρ := by
  rw [filteredHilbertPoly_def]
  exact tsum_nonneg fun q ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ q)

end FilteredHilbertPoly

section EquivAndExact

/-- A linear equivalence sending `F q` onto `G q` for every `q` preserves
`Papers.arxiv_2609_11200.filteredHilbertPoly`. -/
theorem filteredHilbertPoly_eq_of_equiv {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] {F : ℕ → Submodule K X} {G : ℕ → Submodule K Y}
    (e : X ≃ₗ[K] Y) (he : ∀ q, (F q).map (e : X →ₗ[K] Y) = G q) (ρ : ℝ) :
    filteredHilbertPoly K F ρ = filteredHilbertPoly K G ρ := by
  rw [filteredHilbertPoly_def, filteredHilbertPoly_def]
  refine tsum_congr fun q ↦ ?_
  let eqSub : F q ≃ₗ[K] G q := (e.submoduleMap (F q)).trans (LinearEquiv.ofEq _ _ (he q))
  have hmap :
      ((F (q + 1)).comap (F q).subtype).map (eqSub : F q →ₗ[K] G q) =
        (G (q + 1)).comap (G q).subtype := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      LinearEquiv.coe_coe, eqSub]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← he (q + 1)]
      exact ⟨x.1, hx, rfl⟩
    · intro hy
      have hyG : (y : Y) ∈ (F (q + 1)).map (e : X →ₗ[K] Y) := by
        simpa [he (q + 1)] using hy
      obtain ⟨x, hx, hxy⟩ := hyG
      have hxFq : x ∈ F q := by
        obtain ⟨x0, hx0, hx0y⟩ := (he q).ge y.2
        have hinj := e.injective (hx0y.trans hxy.symm)
        rwa [← hinj]
      refine ⟨⟨x, hxFq⟩, hx, Subtype.ext ?_⟩
      simpa using hxy
  rw [(Submodule.Quotient.equiv _ _ eqSub hmap).finrank_eq]

private lemma finrank_layer_eq_add_of_exact {K Z X Y : Type*} [Field K]
    [AddCommGroup Z] [Module K Z] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y]
    {ι : Z →ₗ[K] X} {μ : X →ₗ[K] Y} (hexact : LinearMap.range ι = LinearMap.ker μ)
    {FZ : ℕ → Submodule K Z} {FX : ℕ → Submodule K X} {FY : ℕ → Submodule K Y}
    (hFXanti : Antitone FX) (hFZ : ∀ q, FZ q = (FX q).comap ι)
    (hFY : ∀ q, (FX q).map μ = FY q) (q : ℕ) :
    Module.finrank K (FX q ⧸ (FX (q + 1)).comap (FX q).subtype) =
      Module.finrank K (FZ q ⧸ (FZ (q + 1)).comap (FZ q).subtype) +
        Module.finrank K (FY q ⧸ (FY (q + 1)).comap (FY q).subtype) := by
  let pZ : Submodule K (FZ q) := (FZ (q + 1)).comap (FZ q).subtype
  let pX : Submodule K (FX q) := (FX (q + 1)).comap (FX q).subtype
  let pY : Submodule K (FY q) := (FY (q + 1)).comap (FY q).subtype
  let ιq : FZ q →ₗ[K] FX q :=
    (ι.comp (FZ q).subtype).codRestrict (FX q) fun z ↦
      (hFZ q).le z.2
  let f : FZ q →ₗ[K] FX q ⧸ pX := pX.mkQ.comp ιq
  have hkerf : LinearMap.ker f = pZ := by
    ext z
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, f, pX, pZ, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.codRestrict_apply, ιq, hFZ (q + 1)]
  let μq : FX q →ₗ[K] FY q :=
    (μ.comp (FX q).subtype).codRestrict (FY q) fun x ↦ by
      rw [← hFY q]
      exact ⟨x.1, x.2, rfl⟩
  let g0 : FX q →ₗ[K] FY q ⧸ pY := pY.mkQ.comp μq
  have hpXg0 : pX ≤ LinearMap.ker g0 := by
    intro x hx
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, g0, pY, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.codRestrict_apply, μq]
    rw [← hFY (q + 1)]
    exact ⟨x.1, hx, rfl⟩
  let g : (FX q ⧸ pX) →ₗ[K] (FY q ⧸ pY) := pX.liftQ g0 hpXg0
  have hrange_g : LinearMap.range g = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨⟨y, hy⟩⟩
    have hy' : y ∈ (FX q).map μ := by simpa [hFY q] using hy
    obtain ⟨x, hx, rfl⟩ := hy'
    exact ⟨pX.mkQ ⟨x, hx⟩, rfl⟩
  have hkerg_rangef : LinearMap.ker g = LinearMap.range f := by
    apply le_antisymm
    · intro xbar hgx
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective pX xbar
      have hμx : μ x ∈ FY (q + 1) := by
        simpa [g, g0, pY, μq] using hgx
      rw [← hFY (q + 1)] at hμx
      obtain ⟨x', hx', hμx'⟩ := hμx
      have hsub_ker : x - x' ∈ LinearMap.ker μ := by
        rw [LinearMap.mem_ker, map_sub, hμx', sub_self]
      rw [← hexact] at hsub_ker
      obtain ⟨z, hz⟩ := hsub_ker
      have hx'q : x' ∈ FX q := hFXanti (Nat.le_succ q) hx'
      have hzFq : z ∈ FZ q := by
        rw [hFZ q, Submodule.mem_comap, hz]
        exact sub_mem hx hx'q
      refine ⟨⟨z, hzFq⟩, ?_⟩
      apply (Submodule.Quotient.eq pX).mpr
      change ι z - x ∈ FX (q + 1)
      rw [hz, sub_sub_cancel_left]
      exact neg_mem hx'
    · rintro _ ⟨z, rfl⟩
      simp only [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.liftQ_apply,
        LinearMap.coe_comp, Function.comp_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap, Submodule.coe_subtype, LinearMap.codRestrict_apply,
        f, g, g0, pY, μq, ιq]
      have hιz : ι z.1 ∈ LinearMap.ker μ := by
        rw [← hexact]
        exact ⟨z.1, rfl⟩
      rw [LinearMap.mem_ker] at hιz
      rw [hιz]
      exact Submodule.zero_mem _
  have hrank := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange_g, finrank_top, hkerg_rangef] at hrank
  have eZ : (FZ q ⧸ pZ) ≃ₗ[K] LinearMap.range f :=
    (Submodule.quotEquivOfEq pZ (LinearMap.ker f) hkerf.symm).trans f.quotKerEquivRange
  rw [← eZ.finrank_eq] at hrank
  dsimp only [pZ, pX, pY] at hrank
  omega

/-- Additivity of `Papers.arxiv_2609_11200.filteredHilbertPoly` along an exact pair of linear
maps `ι : Z →ₗ[K] X` and `μ : X →ₗ[K] Y` with `LinearMap.range ι = LinearMap.ker μ` and strict
filtrations. -/
theorem filteredHilbertPoly_eq_add_of_exact {K Z X Y : Type*} [Field K]
    [AddCommGroup Z] [Module K Z] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y]
    {ι : Z →ₗ[K] X} {μ : X →ₗ[K] Y} (hexact : LinearMap.range ι = LinearMap.ker μ)
    {FZ : ℕ → Submodule K Z} {FX : ℕ → Submodule K X} {FY : ℕ → Submodule K Y}
    (hFXanti : Antitone FX) (hFXnil : ∃ N, ∀ q ≥ N, FX q = ⊥)
    (hFZ : ∀ q, FZ q = (FX q).comap ι) (hFY : ∀ q, (FX q).map μ = FY q) (ρ : ℝ) :
    filteredHilbertPoly K FX ρ =
      filteredHilbertPoly K FZ ρ + filteredHilbertPoly K FY ρ := by
  obtain ⟨N, hN⟩ := hFXnil
  have hFYnil : ∀ q ≥ N, FY q = ⊥ := fun q hq ↦ by
    rw [← hFY q, hN q hq, Submodule.map_bot]
  have hFXsum := filteredHilbertPoly_eq_sum hN ρ
  have hFYsum := filteredHilbertPoly_eq_sum hFYnil ρ
  have hFZsum :
      filteredHilbertPoly K FZ ρ =
        ∑ q ∈ Finset.range N,
          (Module.finrank K (FZ q ⧸ (FZ (q + 1)).comap (FZ q).subtype) : ℝ) * ρ ^ q := by
    rw [filteredHilbertPoly_def, tsum_eq_sum]
    intro q hq
    have hqN : N ≤ q := by simpa [Finset.mem_range] using hq
    have htop : (FZ (q + 1)).comap (FZ q).subtype = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hιz : ι z.1 = 0 := by
        simpa [Submodule.mem_comap] using (hN q hqN).le ((hFZ q).le z.2)
      change z.1 ∈ FZ (q + 1)
      exact (hFZ (q + 1)).ge (by simp [Submodule.mem_comap, hιz])
    have hsub : Subsingleton (FZ q ⧸ (FZ (q + 1)).comap (FZ q).subtype) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, zero_mul]
  rw [hFXsum, hFZsum, hFYsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq := finrank_layer_eq_add_of_exact hexact hFXanti hFZ hFY q
  rw [hq, Nat.cast_add, add_mul]

/-- Additivity of `Papers.arxiv_2609_11200.filteredHilbertPoly` along a strict short exact
sequence `0 → L → X → Y → 0` with `L = LinearMap.ker μ`. -/
theorem filteredHilbertPoly_eq_add {K X Y : Type*} [Field K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y]
    {μ : X →ₗ[K] Y} {L : Submodule K X} (hL : L = LinearMap.ker μ)
    {FX : ℕ → Submodule K X} {FL : ℕ → Submodule K L} {FY : ℕ → Submodule K Y}
    (hFXanti : Antitone FX) (hFXnil : ∃ N, ∀ q ≥ N, FX q = ⊥)
    (hFL : ∀ q, FL q = (FX q).comap L.subtype) (hFY : ∀ q, (FX q).map μ = FY q) (ρ : ℝ) :
    filteredHilbertPoly K FX ρ =
      filteredHilbertPoly K FL ρ + filteredHilbertPoly K FY ρ :=
  filteredHilbertPoly_eq_add_of_exact (L.range_subtype.trans hL) hFXanti hFXnil hFL hFY ρ

end EquivAndExact

section FilteredSpanning

/-- The quotient dimension `dim_K (X / F q)` equals the sum of the first `q` graded layer
dimensions `∑ k < q, dim_K (F k / F (k + 1))`. -/
theorem finrank_quotient_eq_sum_layers {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] {F : ℕ → Submodule K X} (hF0 : F 0 = ⊤) (hFanti : Antitone F)
    (q : ℕ) :
    Module.finrank K (X ⧸ F q) =
      ∑ k ∈ Finset.range q, Module.finrank K (F k ⧸ (F (k + 1)).comap (F k).subtype) := by
  induction q with
  | zero =>
    have hsub : Subsingleton (X ⧸ F 0) := Submodule.Quotient.subsingleton_iff.mpr hF0
    simp [Module.finrank_zero_of_subsingleton]
  | succ q ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 := (F (q + 1)).finrank_quotient_add_finrank
    have h2 := (F q).finrank_quotient_add_finrank
    have h3 := ((F (q + 1)).comap (F q).subtype).finrank_quotient_add_finrank
    have hmap : ((F (q + 1)).comap (F q).subtype).map (F q).subtype = F (q + 1) := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr (hFanti (Nat.le_succ q))]
    have hdim : Module.finrank K ((F (q + 1)).comap (F q).subtype) =
        Module.finrank K (F (q + 1)) := by
      rw [← Submodule.finrank_map_subtype_eq, hmap]
    omega

private lemma hasSum_ite_le_pow {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    HasSum (fun q : ℕ ↦ if k ≤ q then ρ ^ q else 0) (ρ ^ k * (1 - ρ)⁻¹) := by
  rw [← hasSum_nat_add_iff' k]
  have hlt : (∑ i ∈ Finset.range k, if k ≤ i then ρ ^ i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun hk ↦
      False.elim ((not_le_of_gt (Finset.mem_range.mp hi)) hk)
  rw [hlt, sub_zero]
  have hgeom : HasSum (fun m : ℕ ↦ ρ ^ k * ρ ^ m) (ρ ^ k * (1 - ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (ρ ^ k)
  refine hgeom.congr_fun fun m ↦ ?_
  have hle : k ≤ m + k := Nat.le_add_left k m
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle)), add_comm m k, pow_add]

private lemma hasSum_finrank_quotient_mul_pow {K X : Type*} [Field K] [AddCommGroup X]
    [Module K X] [FiniteDimensional K X] {F : ℕ → Submodule K X}
    (hF0 : F 0 = ⊤) (hFanti : Antitone F) (hFnil : ∃ N, ∀ q ≥ N, F q = ⊥)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun q : ℕ ↦ (Module.finrank K (X ⧸ F (q + 1)) : ℝ) * ρ ^ q)
      (filteredHilbertPoly K F ρ * (1 - ρ)⁻¹) := by
  obtain ⟨N, hN⟩ := hFnil
  rw [filteredHilbertPoly_eq_sum hN ρ, Finset.sum_mul]
  have hsum :
      HasSum
        (fun q : ℕ ↦
          ∑ k ∈ Finset.range N,
            (Module.finrank K (F k ⧸ (F (k + 1)).comap (F k).subtype) : ℝ) *
              (if k ≤ q then ρ ^ q else 0))
        (∑ k ∈ Finset.range N,
          (Module.finrank K (F k ⧸ (F (k + 1)).comap (F k).subtype) : ℝ) *
            (ρ ^ k * (1 - ρ)⁻¹)) :=
    hasSum_sum fun k _ ↦ (hasSum_ite_le_pow hρ0 hρ1 k).mul_left _
  have hsum' :
      HasSum
        (fun q : ℕ ↦
          ∑ k ∈ Finset.range N,
            (Module.finrank K (F k ⧸ (F (k + 1)).comap (F k).subtype) : ℝ) *
              (if k ≤ q then ρ ^ q else 0))
        (∑ k ∈ Finset.range N,
          (Module.finrank K (F k ⧸ (F (k + 1)).comap (F k).subtype) : ℝ) * ρ ^ k * (1 - ρ)⁻¹) := by
    convert hsum using 2 with k
    ring
  refine hsum'.congr_fun fun q ↦ ?_
  rw [finrank_quotient_eq_sum_layers hF0 hFanti (q + 1), Nat.cast_sum, Finset.sum_mul]
  let g : ℕ → ℝ := fun k ↦
    (Module.finrank K (F k ⧸ (F (k + 1)).comap (F k).subtype) : ℝ) * ρ ^ q
  have hleft :
      ∑ k ∈ Finset.range (q + 1), g k =
        ∑ k ∈ Finset.range N, (if k ≤ q then g k else 0) := by
    have hsplit1 :
        ∑ k ∈ Finset.range (q + 1), g k =
          ∑ k ∈ (Finset.range (q + 1)).filter (· < N), g k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hknot ↦ ?_
      have hkN : N ≤ k := by
        simpa [Finset.mem_filter, hk, not_lt] using hknot
      simp [g, finrank_layer_eq_zero_of_eq_bot (hN k hkN)]
    have hsplit2 :
        ∑ k ∈ Finset.range N, (if k ≤ q then g k else 0) =
          ∑ k ∈ (Finset.range N).filter (· ≤ q), g k := by
      rw [← Finset.sum_filter]
    have hfeq :
        (Finset.range (q + 1)).filter (· < N) = (Finset.range N).filter (· ≤ q) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hsplit1, hsplit2, hfeq]
  convert hleft using 2 with k
  split_ifs <;> simp [g]

/-- Telescoping identity expressing `Papers.arxiv_2609_11200.filteredHilbertPoly` as `(1 - ρ)`
times the generating series of quotient dimensions `dim_K (X / F (q + 1))`. -/
theorem filteredHilbertPoly_eq_one_sub_mul_tsum {K X : Type*} [Field K] [AddCommGroup X]
    [Module K X] [FiniteDimensional K X] {F : ℕ → Submodule K X}
    (hF0 : F 0 = ⊤) (hFanti : Antitone F) (hFnil : ∃ N, ∀ q ≥ N, F q = ⊥)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    filteredHilbertPoly K F ρ =
      (1 - ρ) * ∑' q : ℕ, (Module.finrank K (X ⧸ F (q + 1)) : ℝ) * ρ ^ q := by
  have hs := hasSum_finrank_quotient_mul_pow hF0 hFanti hFnil hρ0.le hρ1
  rw [hs.tsum_eq]
  have hne : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.ne'
  field_simp [hne]

private lemma finrank_quotient_le_card_filter {K X : Type*} [Field K] [AddCommGroup X]
    [Module K X] {F : ℕ → Submodule K X} (hFanti : Antitone F)
    {Λ : Type*} [Fintype Λ] {z : Λ → X} (hzSpan : Submodule.span K (Set.range z) = ⊤)
    {d : Λ → ℕ} (hzMem : ∀ l : Λ, z l ∈ F (d l)) (q : ℕ) :
    Module.finrank K (X ⧸ F (q + 1)) ≤ (Finset.univ.filter fun l : Λ ↦ d l ≤ q).card := by
  classical
  let S : Finset Λ := Finset.univ.filter fun l : Λ ↦ d l ≤ q
  let v : S → X ⧸ F (q + 1) := fun l ↦ (F (q + 1)).mkQ (z l.1)
  have hvSpan : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    have htopQ : (⊤ : Submodule K X).map (F (q + 1)).mkQ = ⊤ := by
      rw [Submodule.map_top, Submodule.range_mkQ]
    rw [← htopQ, ← hzSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    by_cases hl : d l ≤ q
    · exact Submodule.subset_span ⟨⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩, rfl⟩
    · have hle : q + 1 ≤ d l := by omega
      have hmem : z l ∈ F (q + 1) := hFanti hle (hzMem l)
      have hzero : (F (q + 1)).mkQ (z l) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hmem
      rw [hzero]
      exact Submodule.zero_mem _
  have hle := finrank_le_of_span_eq_top hvSpan
  exact hle.trans_eq (Fintype.card_coe S)

/-- Filtered spanning estimate: for a finite-dimensional filtered space with `F 0 = ⊤`,
`Antitone F`, and `∃ N, ∀ q ≥ N, F q = ⊥`, if `(z l)_{l ∈ Λ}` spans `X` with `z l ∈ F (d l)`,
then `filteredHilbertPoly K F ρ ≤ ∑ l : Λ, ρ ^ d l` for `0 < ρ < 1`. -/
theorem filteredHilbertPoly_le_sum_pow {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] {F : ℕ → Submodule K X}
    (hF0 : F 0 = ⊤) (hFanti : Antitone F) (hFnil : ∃ N, ∀ q ≥ N, F q = ⊥)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {Λ : Type*} [Fintype Λ] {z : Λ → X} (hzSpan : Submodule.span K (Set.range z) = ⊤)
    {d : Λ → ℕ} (hzMem : ∀ l : Λ, z l ∈ F (d l)) :
    filteredHilbertPoly K F ρ ≤ ∑ l : Λ, ρ ^ d l := by
  classical
  have htele := filteredHilbertPoly_eq_one_sub_mul_tsum hF0 hFanti hFnil hρ0 hρ1
  have hsLHS : Summable fun q : ℕ ↦ (Module.finrank K (X ⧸ F (q + 1)) : ℝ) * ρ ^ q :=
    (hasSum_finrank_quotient_mul_pow hF0 hFanti hFnil hρ0.le hρ1).summable
  have hsRHS :
      HasSum (fun q : ℕ ↦ ((Finset.univ.filter fun l : Λ ↦ d l ≤ q).card : ℝ) * ρ ^ q)
        ((∑ l : Λ, ρ ^ d l) * (1 - ρ)⁻¹) := by
    have hsum :
        HasSum (fun q : ℕ ↦ ∑ l : Λ, if d l ≤ q then ρ ^ q else 0)
          (∑ l : Λ, ρ ^ d l * (1 - ρ)⁻¹) :=
      hasSum_sum fun l _ ↦ hasSum_ite_le_pow hρ0.le hρ1 (d l)
    rw [← Finset.sum_mul] at hsum
    refine hsum.congr_fun fun q ↦ ?_
    simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  have hle_tsum :
      (∑' q : ℕ, (Module.finrank K (X ⧸ F (q + 1)) : ℝ) * ρ ^ q) ≤
        ∑' q : ℕ, ((Finset.univ.filter fun l : Λ ↦ d l ≤ q).card : ℝ) * ρ ^ q := by
    refine hsLHS.tsum_le_tsum (fun q ↦ ?_) hsRHS.summable
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (finrank_quotient_le_card_filter hFanti hzSpan hzMem q))
      (pow_nonneg hρ0.le q)
  have h1sub : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1.le
  have hne : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.ne'
  calc
    filteredHilbertPoly K F ρ
        = (1 - ρ) * ∑' q : ℕ, (Module.finrank K (X ⧸ F (q + 1)) : ℝ) * ρ ^ q := htele
    _ ≤ (1 - ρ) * ∑' q : ℕ, ((Finset.univ.filter fun l : Λ ↦ d l ≤ q).card : ℝ) * ρ ^ q :=
      mul_le_mul_of_nonneg_left hle_tsum h1sub
    _ = (1 - ρ) * ((∑ l : Λ, ρ ^ d l) * (1 - ρ)⁻¹) := by rw [hsRHS.tsum_eq]
    _ = ∑ l : Λ, ρ ^ d l := by field_simp [hne]

end FilteredSpanning

section Witness

/-- Concrete decreasing filtration on `Fin 3 → ℚ`, where level `q` consists of vectors vanishing
on coordinates `i < q`. -/
def fin3TailFiltration (q : ℕ) : Submodule ℚ (Fin 3 → ℚ) where
  carrier := {x | ∀ i : Fin 3, i.1 < q → x i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' i _ := rfl
  smul_mem' c x hx i hi := by simp [hx i hi]

/-- Definitional formula for `Papers.arxiv_2609_11200.fin3TailFiltration`. -/
theorem fin3TailFiltration_def (q : ℕ) :
    (fin3TailFiltration q : Set (Fin 3 → ℚ)) = {x | ∀ i : Fin 3, i.1 < q → x i = 0} := by
  rfl

@[simp, grind =]
theorem mem_fin3TailFiltration_iff (q : ℕ) (x : Fin 3 → ℚ) :
    x ∈ fin3TailFiltration q ↔ ∀ i : Fin 3, i.1 < q → x i = 0 :=
  Iff.rfl

/-- `Papers.arxiv_2609_11200.fin3TailFiltration` coincides with the span of the standard basis
vectors at indices `q ≤ i.1`. -/
theorem fin3TailFiltration_eq_span (q : ℕ) :
    fin3TailFiltration q =
      Submodule.span ℚ {v : Fin 3 → ℚ | ∃ i : Fin 3, q ≤ i.1 ∧ v = Pi.single i 1} := by
  apply le_antisymm
  · intro x hx
    have hsum : x = ∑ i : Fin 3, x i • Pi.single i (1 : ℚ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hqi : q ≤ i.1
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hqi, rfl⟩)
    · have hiq : i.1 < q := Nat.lt_of_not_le hqi
      rw [hx i hiq, zero_smul]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, hqi, rfl⟩ j hj
    have hne : j ≠ i := fun h ↦ by
      rw [h] at hj
      omega
    simp [Pi.single_eq_of_ne hne]

private lemma fin3TailFiltration_eq_top_zero : fin3TailFiltration 0 = ⊤ := by
  ext x
  simp

private lemma fin3TailFiltration_antitone : Antitone fin3TailFiltration := by
  intro m n hmn x hx i hi
  exact hx i (lt_of_lt_of_le hi hmn)

private lemma fin3TailFiltration_eq_bot_of_three_le (q : ℕ) (hq : 3 ≤ q) :
    fin3TailFiltration q = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  ext i
  exact hx i (lt_of_lt_of_le i.isLt hq)

private lemma finrank_fin3TailFiltration_layer {q : ℕ} (hq : q < 3) :
    Module.finrank ℚ
      (fin3TailFiltration q ⧸
        (fin3TailFiltration (q + 1)).comap (fin3TailFiltration q).subtype) = 1 := by
  let idx : Fin 3 := ⟨q, hq⟩
  let ev : fin3TailFiltration q →ₗ[ℚ] ℚ :=
    { toFun := fun x ↦ x.1 idx
      map_add' := fun x y ↦ rfl
      map_smul' := fun c x ↦ rfl }
  have hev_surj : Function.Surjective ev := by
    intro c
    have hmem : c • Pi.single idx (1 : ℚ) ∈ fin3TailFiltration q := by
      rw [mem_fin3TailFiltration_iff]
      intro i hi
      have hne : i ≠ idx := fun h ↦ by
        rw [h] at hi
        exact Nat.lt_irrefl _ hi
      simp [Pi.single_eq_of_ne hne]
    refine ⟨⟨c • Pi.single idx (1 : ℚ), hmem⟩, ?_⟩
    simp [ev]
  have hker : LinearMap.ker ev =
      (fin3TailFiltration (q + 1)).comap (fin3TailFiltration q).subtype := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
      mem_fin3TailFiltration_iff, ev, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro h i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hiq | hieq
      · exact x.2 i hiq
      · have : i = idx := Fin.ext hieq
        rwa [this]
    · intro h
      exact h idx (Nat.lt_succ_self q)
  have e :
      (fin3TailFiltration q ⧸
        (fin3TailFiltration (q + 1)).comap (fin3TailFiltration q).subtype) ≃ₗ[ℚ] ℚ :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (ev.quotKerEquivOfSurjective hev_surj)
  rw [e.finrank_eq, Module.finrank_self]

/-- Exact evaluation of `Papers.arxiv_2609_11200.filteredHilbertPoly` at `ρ = 1 / 2` on the
nontrivial space `Fin 3 → ℚ` equipped with `Papers.arxiv_2609_11200.fin3TailFiltration`. -/
theorem filteredHilbertPoly_fin3TailFiltration_one_half :
    filteredHilbertPoly ℚ fin3TailFiltration (1 / 2) = 7 / 4 := by
  rw [filteredHilbertPoly_eq_sum fin3TailFiltration_eq_bot_of_three_le (1 / 2)]
  have h0 := finrank_fin3TailFiltration_layer (q := 0) (by decide)
  have h1 := finrank_fin3TailFiltration_layer (q := 1) (by decide)
  have h2 := finrank_fin3TailFiltration_layer (q := 2) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [h0, h1, h2]
  norm_num

/-- Exact evaluation of `Papers.arxiv_2609_11200.filteredHilbertPoly` at `ρ = 1 / 2` on the span
presentation of `Papers.arxiv_2609_11200.fin3TailFiltration` on `Fin 3 → ℚ`. -/
theorem filteredHilbertPoly_span_fin3_one_half :
    filteredHilbertPoly ℚ
      (fun q ↦ Submodule.span ℚ {v : Fin 3 → ℚ | ∃ i : Fin 3, q ≤ i.1 ∧ v = Pi.single i 1})
      (1 / 2) = 7 / 4 := by
  rw [← filteredHilbertPoly_congr fin3TailFiltration_eq_span]
  exact filteredHilbertPoly_fin3TailFiltration_one_half

/-- Non-vacuity verification of `Papers.arxiv_2609_11200.filteredHilbertPoly_le_sum_pow` on the
concrete nontrivial space `Fin 3 → ℚ` spanned by the standard basis vectors `Pi.single i 1`. -/
theorem filteredHilbertPoly_fin3TailFiltration_le_witness :
    filteredHilbertPoly ℚ fin3TailFiltration (1 / 2) ≤
      ∑ i : Fin 3, (1 / 2 : ℝ) ^ i.1 := by
  have hzSpan : Submodule.span ℚ (Set.range fun i : Fin 3 ↦ Pi.single i (1 : ℚ)) = ⊤ := by
    have hb := (Pi.basisFun ℚ (Fin 3)).span_eq
    convert hb using 2
    ext i
    simp [Pi.basisFun_apply]
  have hzMem : ∀ i : Fin 3, Pi.single i (1 : ℚ) ∈ fin3TailFiltration i.1 := by
    intro i j hj
    have hne : j ≠ i := fun h ↦ by
      rw [h] at hj
      exact Nat.lt_irrefl _ hj
    simp [Pi.single_eq_of_ne hne]
  exact filteredHilbertPoly_le_sum_pow fin3TailFiltration_eq_top_zero fin3TailFiltration_antitone
    ⟨3, fin3TailFiltration_eq_bot_of_three_le⟩ (by norm_num) (by norm_num) hzSpan hzMem

/-- Non-vacuity verification of `Papers.arxiv_2609_11200.filteredHilbertPoly_eq_add` on the
coordinate projection `Fin 3 → ℚ` onto `Fin 2 → ℚ` sending `x ↦ (x 0, x 1)`. -/
theorem filteredHilbertPoly_fin3_add_witness (ρ : ℝ) :
    let μ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
      { toFun := fun x i ↦ x i.castSucc
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let L := LinearMap.ker μ
    filteredHilbertPoly ℚ fin3TailFiltration ρ =
      filteredHilbertPoly ℚ (fun q ↦ (fin3TailFiltration q).comap L.subtype) ρ +
        filteredHilbertPoly ℚ (fun q ↦ (fin3TailFiltration q).map μ) ρ := by
  intro μ L
  exact filteredHilbertPoly_eq_add (L := L) rfl fin3TailFiltration_antitone
    ⟨3, fin3TailFiltration_eq_bot_of_three_le⟩ (fun _ ↦ rfl) (fun _ ↦ rfl) ρ

end Witness

end Papers.arxiv_2609_11200
