module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bang-Yen Chen, Sharief Deshmukh, Nasser Bin
   Turki, Alina-Daniela Vîlcu, Gabriel-Eduard Vîlcu, "A Rigidity Theorem for Flat Graph
   Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions",
   arXiv:2609.27646, https://arxiv.org/abs/2609.27646. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Variable-Returns-to-Scale Cobb--Douglas Production Models

This module formalizes Section 2 of *A Rigidity Theorem for Flat Graph Hypersurfaces of
Variable-Returns-to-Scale Cobb--Douglas Production Functions* (`arXiv:2609.27646`), introducing
the positive orthant, relative positive homogeneity on open sets, variable-exponent Cobb--Douglas
production functions, the local return-to-scale index, the differential output elasticity
identity, and the characterization of homogeneous models.

## Main declarations

- **Orthant & relative homogeneity**: `Papers.arxiv_2609_27646.posOrthant`,
  `Papers.arxiv_2609_27646.mem_posOrthant_iff`,
  `Papers.arxiv_2609_27646.isOpen_posOrthant`,
  `Papers.arxiv_2609_27646.convex_posOrthant`,
  `Papers.arxiv_2609_27646.isPreconnected_posOrthant`,
  `Papers.arxiv_2609_27646.posOrthant_nonempty`,
  `Papers.arxiv_2609_27646.IsHomogeneousOn`,
  `Papers.arxiv_2609_27646.isHomogeneousOn_def`,
  `Papers.arxiv_2609_27646.isHomogeneousOn_iff`,
  `Papers.arxiv_2609_27646.IsHomogeneousOn.mono_set`.
- **Cobb--Douglas functions & return-to-scale index**:
  `Papers.arxiv_2609_27646.cobbDouglasFun`,
  `Papers.arxiv_2609_27646.cobbDouglasFun_def`,
  `Papers.arxiv_2609_27646.cobbDouglasFun_apply`,
  `Papers.arxiv_2609_27646.cobbDouglasFun_pos`,
  `Papers.arxiv_2609_27646.contDiffOn_cobbDouglasFun`,
  `Papers.arxiv_2609_27646.localReturnToScaleIndex`,
  `Papers.arxiv_2609_27646.localReturnToScaleIndex_def`,
  `Papers.arxiv_2609_27646.localReturnToScaleIndex_apply`,
  `Papers.arxiv_2609_27646.contDiffOn_localReturnToScaleIndex`.
- **Variable-returns-to-scale models**: `Papers.arxiv_2609_27646.IsVrsCobbDouglas`,
  `Papers.arxiv_2609_27646.isVrsCobbDouglas_iff`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.isOpen`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.isPreconnected`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.subset_posOrthant`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.pos_A`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.contDiffOn_f`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.isHomogeneousOn_f`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.eq_cobbDouglasFun`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.pos`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.contDiffOn`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.scaling_eq`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.log_eq`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.elasticity_eq`.
- **Homogeneous characterization**:
  `Papers.arxiv_2609_27646.isHomogeneousOn_iff_const_localReturnToScaleIndex`,
  `Papers.arxiv_2609_27646.isHomogeneousOn_iff_forall_eq_of_nonempty`.

## Source correspondence

From `A_Rigidity_Theorem_for_Flat_Graph_Hypersurfaces.tex`
(Section 2):
- Positive orthant and `Y` (`\eqref{generalCD}`): `Papers.arxiv_2609_27646.posOrthant`,
  `Papers.arxiv_2609_27646.cobbDouglasFun`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas`.
- Degree-zero and degree-`\beta` relative homogeneity (`\eqref{homdegreezero}`):
  `Papers.arxiv_2609_27646.IsHomogeneousOn`.
- Differential output elasticity identity (Section 2, line 226):
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.elasticity_eq`.
- Local return-to-scale index (`\eqref{r-t-s-index}`):
  `Papers.arxiv_2609_27646.localReturnToScaleIndex`.
- Homogeneous characterization:
  `Papers.arxiv_2609_27646.isHomogeneousOn_iff_const_localReturnToScaleIndex`,
  `Papers.arxiv_2609_27646.isHomogeneousOn_iff_forall_eq_of_nonempty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_27646

noncomputable section

open Set Filter Topology
open scoped ContDiff

private lemma contDiffOn_coord {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ∞ω}
    (α : Fin n) : ContDiffOn ℝ m (fun x : EuclideanSpace ℝ (Fin n) ↦ x α) U := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj α
  have h : (fun x : EuclideanSpace ℝ (Fin n) ↦ x α) = ⇑L := rfl
  rw [h]
  exact L.contDiff.contDiffOn

/-! ### Positive orthant and relative homogeneity -/

/-- The positive orthant `ℝ₊ⁿ = {x ∈ ℝⁿ | ∀ α, 0 < x α}` in `EuclideanSpace ℝ (Fin n)`. -/
def posOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ α : Fin n, 0 < x α}

/-- Unfolding identity for `Papers.arxiv_2609_27646.posOrthant`. -/
theorem posOrthant_def (n : ℕ) :
    posOrthant n = {x : EuclideanSpace ℝ (Fin n) | ∀ α : Fin n, 0 < x α} :=
  rfl

@[simp]
theorem mem_posOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ posOrthant n ↔ ∀ α : Fin n, 0 < x α :=
  Iff.rfl

/-- The positive orthant `posOrthant n` is open in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_posOrthant (n : ℕ) : IsOpen (posOrthant n) := by
  have hEq : posOrthant n = ⋂ α : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 < x α} := by
    ext x
    simp [mem_posOrthant_iff]
  rw [hEq]
  refine isOpen_iInter_of_finite fun α ↦ ?_
  exact isOpen_Ioi.preimage (EuclideanSpace.proj α).continuous

/-- The positive orthant `posOrthant n` is convex over `ℝ`. -/
theorem convex_posOrthant (n : ℕ) : Convex ℝ (posOrthant n) := by
  intro x hx y hy a b ha hb hab α
  have hxα : 0 < x α := hx α
  have hyα : 0 < y α := hy α
  rcases eq_or_lt_of_le ha with rfl | haPos
  · have hbOne : b = 1 := by linarith
    simpa [hbOne] using hyα
  · have haTerm : 0 < a * x α := mul_pos haPos hxα
    have hbTerm : 0 ≤ b * y α := mul_nonneg hb hyα.le
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using add_pos_of_pos_of_nonneg
      haTerm hbTerm

/-- The positive orthant `posOrthant n` is preconnected. -/
theorem isPreconnected_posOrthant (n : ℕ) : IsPreconnected (posOrthant n) :=
  (convex_posOrthant n).isPreconnected

/-- The positive orthant `posOrthant n` is nonempty for every `n : ℕ`. -/
theorem posOrthant_nonempty (n : ℕ) : (posOrthant n).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)), fun α ↦ by simp⟩

/-- Relative positive homogeneity of degree `β` on a set `U ⊆ EuclideanSpace ℝ (Fin n)`, without
requiring `U` to be dilation invariant. -/
def IsHomogeneousOn {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ U, ∀ t : ℝ, 0 < t → t • x ∈ U → F (t • x) = t ^ β * F x

/-- Unfolding identity for `Papers.arxiv_2609_27646.IsHomogeneousOn`. -/
theorem isHomogeneousOn_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsHomogeneousOn U β F =
      ∀ x ∈ U, ∀ t : ℝ, 0 < t → t • x ∈ U → F (t • x) = t ^ β * F x :=
  rfl

@[simp]
theorem isHomogeneousOn_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsHomogeneousOn U β F ↔
      ∀ x ∈ U, ∀ t : ℝ, 0 < t → t • x ∈ U → F (t • x) = t ^ β * F x :=
  Iff.rfl

/-- Relative homogeneity passes to subsets. -/
theorem IsHomogeneousOn.mono_set {n : ℕ} {U V : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsHomogeneousOn U β F) (hVU : V ⊆ U) :
    IsHomogeneousOn V β F :=
  fun _ hx t ht htx ↦ hF _ (hVU hx) t ht (hVU htx)

/-! ### Cobb--Douglas functions and local return-to-scale index -/

/-- Variable-exponent Cobb--Douglas production function
`x ↦ A * ∏ α, (x α) ^ (f α x)`. -/
def cobbDouglasFun {n : ℕ} (A : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  A * ∏ α : Fin n, (x α) ^ (f α x)

/-- Unfolding identity for `Papers.arxiv_2609_27646.cobbDouglasFun`. -/
theorem cobbDouglasFun_def {n : ℕ} (A : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    cobbDouglasFun A f = fun x ↦ A * ∏ α : Fin n, (x α) ^ (f α x) :=
  rfl

@[simp]
theorem cobbDouglasFun_apply {n : ℕ} (A : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    cobbDouglasFun A f x = A * ∏ α : Fin n, (x α) ^ (f α x) :=
  rfl

/-- A Cobb--Douglas production function with `A > 0` takes strictly positive values on the
positive orthant. -/
theorem cobbDouglasFun_pos {n : ℕ} {A : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hA : 0 < A) (hx : x ∈ posOrthant n) :
    0 < cobbDouglasFun A f x := by
  rw [cobbDouglasFun_apply]
  refine mul_pos hA (Finset.prod_pos fun α _ ↦ ?_)
  exact Real.rpow_pos_of_pos (hx α) _

/-- If each exponent field `f α` is `C^m` on `U ⊆ posOrthant n`, then `cobbDouglasFun A f` is
`C^m` on `U`. -/
theorem contDiffOn_cobbDouglasFun {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ∞ω}
    {A : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (hU : U ⊆ posOrthant n)
    (hf : ∀ α : Fin n, ContDiffOn ℝ m (f α) U) :
    ContDiffOn ℝ m (cobbDouglasFun A f) U := by
  have hFactor : ∀ α ∈ (Finset.univ : Finset (Fin n)),
      ContDiffOn ℝ m (fun x : EuclideanSpace ℝ (Fin n) ↦ (x α) ^ (f α x)) U := by
    intro α _
    have hExp : ContDiffOn ℝ m (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (f α x * Real.log (x α))) U := by
      refine ContDiffOn.exp ((hf α).mul ?_)
      exact ContDiffOn.log (contDiffOn_coord α) fun x hx ↦ (hU hx α).ne'
    refine hExp.congr fun x hx ↦ ?_
    rw [Real.rpow_def_of_pos (hU hx α), mul_comm]
  have hProd : ContDiffOn ℝ m (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∏ α : Fin n, (x α) ^ (f α x)) U :=
    contDiffOn_prod hFactor
  exact (contDiffOn_const (c := A)).mul hProd

/-- Local return-to-scale index `r(x) = ∑ α, f α x` of a variable-exponent Cobb--Douglas model. -/
def localReturnToScaleIndex {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ α : Fin n, f α x

/-- Unfolding identity for `Papers.arxiv_2609_27646.localReturnToScaleIndex`. -/
theorem localReturnToScaleIndex_def {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    localReturnToScaleIndex f = fun x ↦ ∑ α : Fin n, f α x :=
  rfl

@[simp]
theorem localReturnToScaleIndex_apply {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    localReturnToScaleIndex f x = ∑ α : Fin n, f α x :=
  rfl

/-- If each exponent field `f α` is `C^m` on `U`, then `localReturnToScaleIndex f` is `C^m` on
`U`. -/
theorem contDiffOn_localReturnToScaleIndex {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {m : ℕ∞ω} {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ α : Fin n, ContDiffOn ℝ m (f α) U) :
    ContDiffOn ℝ m (localReturnToScaleIndex f) U := by
  simpa only [localReturnToScaleIndex_def] using ContDiffOn.sum fun α _ ↦ hf α

/-! ### Variable-returns-to-scale Cobb--Douglas models -/

/-- A variable-returns-to-scale Cobb--Douglas production function `Y` on an open connected domain
`U ⊆ posOrthant n`, with scale parameter `A > 0` and `C²`, degree-zero homogeneous exponent fields
`f α`. -/
def IsVrsCobbDouglas {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (A : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (Y : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsOpen U ∧ IsPreconnected U ∧ U ⊆ posOrthant n ∧ 0 < A ∧
    (∀ α : Fin n, ContDiffOn ℝ 2 (f α) U) ∧
    (∀ α : Fin n, IsHomogeneousOn U 0 (f α)) ∧
    ∀ x ∈ U, Y x = cobbDouglasFun A f x

@[simp]
theorem isVrsCobbDouglas_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {Y : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsVrsCobbDouglas U A f Y ↔
      IsOpen U ∧ IsPreconnected U ∧ U ⊆ posOrthant n ∧ 0 < A ∧
        (∀ α : Fin n, ContDiffOn ℝ 2 (f α) U) ∧
        (∀ α : Fin n, IsHomogeneousOn U 0 (f α)) ∧
        ∀ x ∈ U, Y x = cobbDouglasFun A f x :=
  Iff.rfl

section IsVrsCobbDouglasAPI

variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {A : ℝ}
  {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {Y : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The domain `U` of a `VRS` Cobb--Douglas model is open. -/
theorem IsVrsCobbDouglas.isOpen (hY : IsVrsCobbDouglas U A f Y) : IsOpen U :=
  hY.1

/-- The domain `U` of a `VRS` Cobb--Douglas model is preconnected. -/
theorem IsVrsCobbDouglas.isPreconnected (hY : IsVrsCobbDouglas U A f Y) : IsPreconnected U :=
  hY.2.1

/-- The domain `U` of a `VRS` Cobb--Douglas model lies in the positive orthant. -/
theorem IsVrsCobbDouglas.subset_posOrthant (hY : IsVrsCobbDouglas U A f Y) : U ⊆ posOrthant n :=
  hY.2.2.1

/-- The scale factor `A` of a `VRS` Cobb--Douglas model is strictly positive. -/
theorem IsVrsCobbDouglas.pos_A (hY : IsVrsCobbDouglas U A f Y) : 0 < A :=
  hY.2.2.2.1

/-- Each exponent field `f α` of a `VRS` Cobb--Douglas model is `C²` on `U`. -/
theorem IsVrsCobbDouglas.contDiffOn_f (hY : IsVrsCobbDouglas U A f Y) (α : Fin n) :
    ContDiffOn ℝ 2 (f α) U :=
  hY.2.2.2.2.1 α

/-- Each exponent field `f α` of a `VRS` Cobb--Douglas model is homogeneous of degree zero on
`U`. -/
theorem IsVrsCobbDouglas.isHomogeneousOn_f (hY : IsVrsCobbDouglas U A f Y) (α : Fin n) :
    IsHomogeneousOn U 0 (f α) :=
  hY.2.2.2.2.2.1 α

/-- On `U`, the production function `Y` coincides with `cobbDouglasFun A f`. -/
theorem IsVrsCobbDouglas.eq_cobbDouglasFun (hY : IsVrsCobbDouglas U A f Y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    Y x = cobbDouglasFun A f x :=
  hY.2.2.2.2.2.2 x hx

/-- A variable-returns-to-scale Cobb--Douglas production function is strictly positive on `U`. -/
theorem IsVrsCobbDouglas.pos (hY : IsVrsCobbDouglas U A f Y) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) : 0 < Y x := by
  rw [hY.eq_cobbDouglasFun hx]
  exact cobbDouglasFun_pos hY.pos_A (hY.subset_posOrthant hx)

/-- A variable-returns-to-scale Cobb--Douglas production function is `C²` on `U`. -/
theorem IsVrsCobbDouglas.contDiffOn (hY : IsVrsCobbDouglas U A f Y) : ContDiffOn ℝ 2 Y U :=
  (contDiffOn_cobbDouglasFun hY.subset_posOrthant hY.contDiffOn_f).congr
    fun _ hx ↦ hY.eq_cobbDouglasFun hx

/-- Common rescaling law: `Y (t • x) = t ^ r(x) * Y x` whenever `x, t • x ∈ U` and `t > 0`. -/
theorem IsVrsCobbDouglas.scaling_eq (hY : IsVrsCobbDouglas U A f Y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) {t : ℝ} (ht : 0 < t) (htx : t • x ∈ U) :
    Y (t • x) = t ^ localReturnToScaleIndex f x * Y x := by
  have hxPos : ∀ α : Fin n, 0 < x α := hY.subset_posOrthant hx
  have hfHom : ∀ α : Fin n, f α (t • x) = f α x := fun α ↦ by
    simpa [Real.rpow_zero] using hY.isHomogeneousOn_f α x hx t ht htx
  rw [hY.eq_cobbDouglasFun htx, cobbDouglasFun_apply, hY.eq_cobbDouglasFun hx,
    cobbDouglasFun_apply, localReturnToScaleIndex_apply]
  have hProd : (∏ α : Fin n, ((t • x) α) ^ (f α (t • x))) =
      (∏ α : Fin n, t ^ (f α x)) * (∏ α : Fin n, (x α) ^ (f α x)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [hfHom α, PiLp.smul_apply, smul_eq_mul, Real.mul_rpow ht.le (hxPos α).le]
  rw [hProd, ← Real.rpow_sum_of_pos ht]
  ring

/-- Logarithmic form on `U`: `log (Y x) = log A + ∑ α, f α x * log (x α)`. -/
theorem IsVrsCobbDouglas.log_eq (hY : IsVrsCobbDouglas U A f Y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    Real.log (Y x) = Real.log A + ∑ α : Fin n, f α x * Real.log (x α) := by
  have hxPos : ∀ α : Fin n, 0 < x α := hY.subset_posOrthant hx
  have hProdPos : 0 < ∏ α : Fin n, (x α) ^ (f α x) :=
    Finset.prod_pos fun α _ ↦ Real.rpow_pos_of_pos (hxPos α) _
  rw [hY.eq_cobbDouglasFun hx, cobbDouglasFun_apply, Real.log_mul hY.pos_A.ne' hProdPos.ne',
    Real.log_prod (fun α _ ↦ (Real.rpow_pos_of_pos (hxPos α) _).ne')]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  exact Real.log_rpow (hxPos α) _

/-- Differential output elasticity identity on `U`:
`(x i / Y x) * ∂_i Y(x) = f i x + x i * ∑ α, ∂_i f_α(x) * log (x α)`. -/
theorem IsVrsCobbDouglas.elasticity_eq (hY : IsVrsCobbDouglas U A f Y) :
    ∀ x ∈ U, ∀ i : Fin n,
      (x i / Y x) * fderiv ℝ Y x (EuclideanSpace.single i 1) =
        f i x + x i * ∑ α : Fin n,
          fderiv ℝ (f α) x (EuclideanSpace.single i 1) * Real.log (x α) := by
  intro x hx i
  have hU_nhds : U ∈ 𝓝 x := hY.isOpen.mem_nhds hx
  have hxPos : ∀ α : Fin n, 0 < x α := hY.subset_posOrthant hx
  have hEv : (fun y ↦ Real.log (Y y)) =ᶠ[𝓝 x]
      fun y ↦ Real.log A + ∑ α : Fin n, f α y * Real.log (y α) :=
    eventually_of_mem hU_nhds fun y hy ↦ hY.log_eq hy
  have hFderivEq := hEv.fderiv_eq (𝕜 := ℝ)
  have hDiffY : DifferentiableAt ℝ Y x :=
    (hY.contDiffOn.contDiffAt hU_nhds).differentiableAt (by decide)
  have hDiffF : ∀ α : Fin n, DifferentiableAt ℝ (f α) x := fun α ↦
    ((hY.contDiffOn_f α).contDiffAt hU_nhds).differentiableAt (by decide)
  have hDiffLog : ∀ α : Fin n,
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log (y α)) x := fun α ↦
    (EuclideanSpace.proj α).differentiableAt.log (hxPos α).ne'
  have hLHS : fderiv ℝ (fun y ↦ Real.log (Y y)) x (EuclideanSpace.single i 1) =
      (Y x)⁻¹ * fderiv ℝ Y x (EuclideanSpace.single i 1) := by
    rw [fderiv.log hDiffY (hY.pos hx).ne', smul_apply, smul_eq_mul]
  have hRHS : fderiv ℝ (fun y ↦ Real.log A + ∑ α : Fin n, f α y * Real.log (y α)) x
      (EuclideanSpace.single i 1) =
      f i x * (x i)⁻¹ +
        ∑ α : Fin n, fderiv ℝ (f α) x (EuclideanSpace.single i 1) * Real.log (x α) := by
    rw [fderiv_const_add, fderiv_fun_sum (A := fun α y ↦ f α y * Real.log (y α))
      (fun α _ ↦ (hDiffF α).mul (hDiffLog α)), sum_apply]
    have hTerm : ∀ α : Fin n,
        fderiv ℝ (fun y ↦ f α y * Real.log (y α)) x (EuclideanSpace.single i 1) =
          f α x * ((x α)⁻¹ * EuclideanSpace.single i (1 : ℝ) α) +
            fderiv ℝ (f α) x (EuclideanSpace.single i 1) * Real.log (x α) := by
      intro α
      let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj α
      have hLogFderiv : fderiv ℝ (fun y ↦ Real.log (y α)) x = (x α)⁻¹ • L := by
        have hEq : (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log (y α)) =
            fun y ↦ Real.log (L y) := rfl
        rw [hEq, fderiv.log L.differentiableAt (hxPos α).ne', L.fderiv]
        rfl
      rw [fderiv_fun_mul (hDiffF α) (hDiffLog α), add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, hLogFderiv, smul_apply, smul_eq_mul, mul_comm (Real.log (x α))]
      rfl
    simp_rw [hTerm, Finset.sum_add_distrib]
    congr 1
    have hSingle : ∀ α : Fin n,
        f α x * ((x α)⁻¹ * EuclideanSpace.single i (1 : ℝ) α) =
          if α = i then f i x * (x i)⁻¹ else 0 := by
      intro α
      rw [EuclideanSpace.single, PiLp.single_apply]
      split_ifs with hα
      · subst hα
        simp
      · simp
    simp only [Finset.sum_congr rfl fun α _ ↦ hSingle α, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have hApplied := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single i 1)) hFderivEq
  rw [hLHS, hRHS] at hApplied
  have hMul := congrArg (fun z : ℝ ↦ x i * z) hApplied
  have hxiNe : x i ≠ 0 := (hxPos i).ne'
  calc
    (x i / Y x) * fderiv ℝ Y x (EuclideanSpace.single i 1)
        = x i * ((Y x)⁻¹ * fderiv ℝ Y x (EuclideanSpace.single i 1)) := by ring
    _ = x i * (f i x * (x i)⁻¹ +
          ∑ α : Fin n, fderiv ℝ (f α) x (EuclideanSpace.single i 1) * Real.log (x α)) := hMul
    _ = f i x + x i * ∑ α : Fin n,
          fderiv ℝ (f α) x (EuclideanSpace.single i 1) * Real.log (x α) := by
      rw [mul_add, ← mul_assoc, mul_comm (x i) (f i x), mul_assoc, mul_inv_cancel₀ hxiNe, mul_one]

end IsVrsCobbDouglasAPI

/-! ### Characterization of homogeneous models (Proposition 2.1) -/

/-- A variable-returns-to-scale Cobb--Douglas production function is homogeneous of a given degree
`β` on `U` if and only if its local return-to-scale index equals `β` everywhere on `U`. -/
theorem IsVrsCobbDouglas.isHomogeneousOn_deg_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {A : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {Y : EuclideanSpace ℝ (Fin n) → ℝ}
    (hY : IsVrsCobbDouglas U A f Y) (β : ℝ) :
    IsHomogeneousOn U β Y ↔ ∀ x ∈ U, localReturnToScaleIndex f x = β := by
  constructor
  · intro hHom x hx
    have hU_mem : (fun t : ℝ ↦ t • x) ⁻¹' U ∈ 𝓝 (1 : ℝ) := by
      have hCont : Continuous (fun t : ℝ ↦ t • x) := continuous_id.smul continuous_const
      refine hCont.continuousAt.preimage_mem_nhds ?_
      simpa using hY.isOpen.mem_nhds hx
    have hIoi_mem : Ioi (0 : ℝ) ∈ 𝓝 (1 : ℝ) := isOpen_Ioi.mem_nhds zero_lt_one
    obtain ⟨δ, hδPos, hδBall⟩ := Metric.mem_nhds_iff.mp (inter_mem hU_mem hIoi_mem)
    set t : ℝ := 1 + δ / 2
    have htMem : t ∈ Metric.ball (1 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, show t - 1 = δ / 2 by ring, abs_of_pos (half_pos hδPos)]
      linarith
    have htx : t • x ∈ U := (hδBall htMem).1
    have htPos : 0 < t := (hδBall htMem).2
    have htOneLt : 1 < t := by
      dsimp [t]
      linarith
    have hScale : t ^ localReturnToScaleIndex f x * Y x = t ^ β * Y x := by
      rw [← hY.scaling_eq hx htPos htx, hHom x hx t htPos htx]
    have hPowEq : t ^ localReturnToScaleIndex f x = t ^ β :=
      mul_right_cancel₀ (hY.pos hx).ne' hScale
    have hLogEq := congrArg Real.log hPowEq
    rw [Real.log_rpow htPos, Real.log_rpow htPos] at hLogEq
    have hLogPos : 0 < Real.log t := Real.log_pos htOneLt
    exact mul_right_cancel₀ hLogPos.ne' hLogEq
  · intro hConst x hx t ht htx
    rw [hY.scaling_eq hx ht htx, hConst x hx]

/-- A variable-returns-to-scale Cobb--Douglas production function is homogeneous on `U` if and
only if its local return-to-scale index is constant on `U`. -/
theorem isHomogeneousOn_iff_const_localReturnToScaleIndex {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {A : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ} (hY : IsVrsCobbDouglas U A f Y) :
    (∃ β : ℝ, IsHomogeneousOn U β Y) ↔ ∃ β : ℝ, ∀ x ∈ U, localReturnToScaleIndex f x = β :=
  exists_congr fun β ↦ hY.isHomogeneousOn_deg_iff β

/-- On a nonempty domain `U`, a variable-returns-to-scale Cobb--Douglas production function is
homogeneous if and only if its local return-to-scale index takes the same value at all pairs of
points in `U`. -/
theorem isHomogeneousOn_iff_forall_eq_of_nonempty {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {A : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ} (hY : IsVrsCobbDouglas U A f Y) (hU : U.Nonempty) :
    (∃ β : ℝ, IsHomogeneousOn U β Y) ↔
      ∀ x ∈ U, ∀ y ∈ U, localReturnToScaleIndex f x = localReturnToScaleIndex f y := by
  rw [isHomogeneousOn_iff_const_localReturnToScaleIndex hY]
  constructor
  · rintro ⟨β, hβ⟩ x hx y hy
    rw [hβ x hx, hβ y hy]
  · intro hAll
    obtain ⟨x₀, hx₀⟩ := hU
    exact ⟨localReturnToScaleIndex f x₀, fun x hx ↦ hAll x hx x₀ hx₀⟩

end

end Papers.arxiv_2609_27646
