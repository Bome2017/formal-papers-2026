module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Schachermayer, Josef Teichmann,
   Valentin Tissot-Daguette, "An Elementary Proof of the Hambly-Lyons Uniqueness Theorem",
   arXiv:2609.12283, https://arxiv.org/abs/2609.12283. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2609_12283.CompactTree
public import Papers.arxiv_2609_12283.StieltjesIntegral
public import TauCeti.Topology.Circle.Degree

/-!
# Planar Lévy Area and Winding Numbers of Continuous Loops

This module formalizes the planar Lévy area (`levyArea`) and the topological winding number
(`windingNumberBV`) of continuous planar loops via circle covering degrees (`Circle.degree`),
vanishing of winding numbers along tree-like paths, and stability under small perturbations, in
standard Lean axioms.

## Main declarations

- `planarX`, `planarY`, `toComplex`, `ofComplex`: coordinate projections and isometric
  identification between `EuclideanSpace ℝ (Fin 2)` and `ℂ`.
- `levyArea`: the planar Lévy area `(1 / 2) * (∫_0^1 x dy - ∫_0^1 y dx)`, together with
  `levyArea_const`, `levyArea_eq_stieltjesIntegral_sub_start`, `levyArea_add_const`,
  `levyArea_sub_const`, `levyArea_reparam`, `levyArea_symm`, `abs_levyArea_le`, and
  `tendsto_levyArea_of_tendstoUniformly`.
- `unitCircleElem`, `unitLoop`, `windingNumberBV`: normalized direction loop and winding number
  `Circle.degree` around a point outside the trace of a continuous planar loop.
- `windingNumberBV_eq_zero_of_isTreeLikePath`, `windingNumberBV_eq_of_norm_sub_lt`,
  `unitCirclePath`, `windingNumberBV_unitCircle`, `windingNumberBV_eq_zero_of_outside_ball`,
  `windingNumberBV_eq_zero_of_lt_norm`: core topological properties of `windingNumberBV`.

## Source correspondence

Citing Walter Schachermayer, Josef Teichmann, and Valentin Tissot-Daguette, *An Elementary Proof of
the Hambly--Lyons Uniqueness Theorem* (`arXiv:2609.12283`,
`hambly_lyons_20260528.tex`):
- Section 2, Equation `\label{eq:LevyArea}`: `planarX`, `planarY`,
  `levyArea`, `levyArea_def`, `levyArea_const`, `levyArea_eq_stieltjesIntegral_sub_start`,
  `levyArea_add_const`, `levyArea_sub_const`, `levyArea_reparam`, `levyArea_symm`,
  `abs_levyArea_le`, `tendsto_levyArea_of_tendstoUniformly`.
- Section 2, Equation `\label{eq:LevyvsWinding}` (winding number
  definition): `toComplex`, `ofComplex`, `unitCircleElem`, `unitLoop`, `windingNumberBV`.
- Section 3, Lemma `\label{lem:2DTreeLikeLemma}` (zero winding number on
  tree-like paths): `windingNumberBV_eq_zero_of_isTreeLikePath`.
- Section 4, Lemma `\label{lem:subinterval}` (perturbation
  invariance, unit circle degree, and outside-ball vanishing): `windingNumberBV_eq_of_norm_sub_lt`,
  `unitCirclePath`, `windingNumberBV_unitCircle`, `windingNumberBV_eq_zero_of_outside_ball`,
  `windingNumberBV_eq_zero_of_lt_norm`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2609_12283

/-! ### Planar coordinates, complex identification, and Lévy area -/

/-- First coordinate of a planar path `γ : I → EuclideanSpace ℝ (Fin 2)`, extended constantly
outside `[0, 1]`. -/
@[expose] noncomputable def planarX (γ : I → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Set.IccExtend zero_le_one (fun s : I ↦ γ s 0) t

/-- Second coordinate of a planar path `γ : I → EuclideanSpace ℝ (Fin 2)`, extended constantly
outside `[0, 1]`. -/
@[expose] noncomputable def planarY (γ : I → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Set.IccExtend zero_le_one (fun s : I ↦ γ s 1) t

@[simp]
theorem planarX_apply (γ : I → EuclideanSpace ℝ (Fin 2)) (t : I) :
    planarX γ t = γ t 0 :=
  Set.IccExtend_of_mem zero_le_one (fun s : I ↦ γ s 0) t.2

@[simp]
theorem planarY_apply (γ : I → EuclideanSpace ℝ (Fin 2)) (t : I) :
    planarY γ t = γ t 1 :=
  Set.IccExtend_of_mem zero_le_one (fun s : I ↦ γ s 1) t.2

private lemma continuous_coord_fin2 (i : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) := by
  refine LipschitzWith.continuous (K := 1) fun x y ↦ ?_
  rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ENNReal.coe_one, one_mul,
    ← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← PiLp.sub_apply, PiLp.norm_eq_of_L2]
  have hsq : ‖(x - y) i‖ ^ 2 ≤ ∑ j : Fin 2, ‖(x - y) j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖(x - y) j‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  calc
    ‖(x - y) i‖ = √(‖(x - y) i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(∑ j : Fin 2, ‖(x - y) j‖ ^ 2) := Real.sqrt_le_sqrt hsq

theorem continuous_planarX {γ : I → EuclideanSpace ℝ (Fin 2)} (hγ : Continuous γ) :
    Continuous (planarX γ) :=
  ((continuous_coord_fin2 0).comp hγ).Icc_extend'

theorem continuous_planarY {γ : I → EuclideanSpace ℝ (Fin 2)} (hγ : Continuous γ) :
    Continuous (planarY γ) :=
  ((continuous_coord_fin2 1).comp hγ).Icc_extend'

theorem eVariationOn_planarX_le (γ : I → EuclideanSpace ℝ (Fin 2)) :
    eVariationOn (planarX γ) (Set.Icc 0 1) ≤ eVariationOn γ Set.univ := by
  have heq : eVariationOn (planarX γ) (Set.Icc 0 1) =
      eVariationOn (fun t : I ↦ γ t 0) Set.univ := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
      let v : ℕ → I := fun k ↦ ⟨u k, hus k⟩
      have hv : Monotone v := fun i j hij ↦ Subtype.mk_le_mk.mpr (hu hij)
      calc
        ∑ k ∈ Finset.range n, edist (planarX γ (u (k + 1))) (planarX γ (u k))
          = ∑ k ∈ Finset.range n, edist (γ (v (k + 1)) 0) (γ (v k) 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have h1 : u (k + 1) = (v (k + 1) : ℝ) := rfl
            have h2 : u k = (v k : ℝ) := rfl
            rw [h1, h2, planarX_apply, planarX_apply]
        _ ≤ eVariationOn (fun t : I ↦ γ t 0) Set.univ :=
            eVariationOn.sum_le (f := fun t : I ↦ γ t 0) hv fun _ ↦ Set.mem_univ _
    · refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
      calc
        ∑ k ∈ Finset.range n, edist (γ (u (k + 1)) 0) (γ (u k) 0)
          = ∑ k ∈ Finset.range n, edist (planarX γ (u (k + 1))) (planarX γ (u k)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [planarX_apply, planarX_apply]
        _ ≤ eVariationOn (planarX γ) (Set.Icc 0 1) :=
            eVariationOn.sum_le (f := planarX γ) (u := fun i ↦ (u i : ℝ))
              (fun i j hij ↦ Subtype.coe_le_coe.mpr (hu hij)) fun i ↦ (u i).2
  rw [heq]
  refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
  calc
    ∑ k ∈ Finset.range n, edist (γ (u (k + 1)) 0) (γ (u k) 0)
      ≤ ∑ k ∈ Finset.range n, edist (γ (u (k + 1))) (γ (u k)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← ofReal_norm, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← PiLp.sub_apply, PiLp.norm_eq_of_L2]
        have hsq : ‖(γ (u (k + 1)) - γ (u k)) 0‖ ^ 2 ≤
            ∑ j : Fin 2, ‖(γ (u (k + 1)) - γ (u k)) j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖(γ (u (k + 1)) - γ (u k)) j‖ ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ 0)
        calc
          ‖(γ (u (k + 1)) - γ (u k)) 0‖
            = √(‖(γ (u (k + 1)) - γ (u k)) 0‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ √(∑ j : Fin 2, ‖(γ (u (k + 1)) - γ (u k)) j‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ ≤ eVariationOn γ Set.univ := eVariationOn.sum_le (f := γ) hu fun _ ↦ Set.mem_univ _

theorem eVariationOn_planarY_le (γ : I → EuclideanSpace ℝ (Fin 2)) :
    eVariationOn (planarY γ) (Set.Icc 0 1) ≤ eVariationOn γ Set.univ := by
  have heq : eVariationOn (planarY γ) (Set.Icc 0 1) =
      eVariationOn (fun t : I ↦ γ t 1) Set.univ := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
      let v : ℕ → I := fun k ↦ ⟨u k, hus k⟩
      have hv : Monotone v := fun i j hij ↦ Subtype.mk_le_mk.mpr (hu hij)
      calc
        ∑ k ∈ Finset.range n, edist (planarY γ (u (k + 1))) (planarY γ (u k))
          = ∑ k ∈ Finset.range n, edist (γ (v (k + 1)) 1) (γ (v k) 1) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have h1 : u (k + 1) = (v (k + 1) : ℝ) := rfl
            have h2 : u k = (v k : ℝ) := rfl
            rw [h1, h2, planarY_apply, planarY_apply]
        _ ≤ eVariationOn (fun t : I ↦ γ t 1) Set.univ :=
            eVariationOn.sum_le (f := fun t : I ↦ γ t 1) hv fun _ ↦ Set.mem_univ _
    · refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
      calc
        ∑ k ∈ Finset.range n, edist (γ (u (k + 1)) 1) (γ (u k) 1)
          = ∑ k ∈ Finset.range n, edist (planarY γ (u (k + 1))) (planarY γ (u k)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [planarY_apply, planarY_apply]
        _ ≤ eVariationOn (planarY γ) (Set.Icc 0 1) :=
            eVariationOn.sum_le (f := planarY γ) (u := fun i ↦ (u i : ℝ))
              (fun i j hij ↦ Subtype.coe_le_coe.mpr (hu hij)) fun i ↦ (u i).2
  rw [heq]
  refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
  calc
    ∑ k ∈ Finset.range n, edist (γ (u (k + 1)) 1) (γ (u k) 1)
      ≤ ∑ k ∈ Finset.range n, edist (γ (u (k + 1))) (γ (u k)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← ofReal_norm, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← PiLp.sub_apply, PiLp.norm_eq_of_L2]
        have hsq : ‖(γ (u (k + 1)) - γ (u k)) 1‖ ^ 2 ≤
            ∑ j : Fin 2, ‖(γ (u (k + 1)) - γ (u k)) j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖(γ (u (k + 1)) - γ (u k)) j‖ ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ 1)
        calc
          ‖(γ (u (k + 1)) - γ (u k)) 1‖
            = √(‖(γ (u (k + 1)) - γ (u k)) 1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ √(∑ j : Fin 2, ‖(γ (u (k + 1)) - γ (u k)) j‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ ≤ eVariationOn γ Set.univ := eVariationOn.sum_le (f := γ) hu fun _ ↦ Set.mem_univ _

theorem IsContBV.isContBVOn_planarX {γ : I → EuclideanSpace ℝ (Fin 2)} (hγ : IsContBV γ) :
    IsContBVOn (planarX γ) 0 1 :=
  (isContBVOn_iff (planarX γ) 0 1).mpr
    ⟨(continuous_planarX hγ.continuous).continuousOn,
      ne_top_of_le_ne_top hγ.boundedVariationOn (eVariationOn_planarX_le γ)⟩

theorem IsContBV.isContBVOn_planarY {γ : I → EuclideanSpace ℝ (Fin 2)} (hγ : IsContBV γ) :
    IsContBVOn (planarY γ) 0 1 :=
  (isContBVOn_iff (planarY γ) 0 1).mpr
    ⟨(continuous_planarY hγ.continuous).continuousOn,
      ne_top_of_le_ne_top hγ.boundedVariationOn (eVariationOn_planarY_le γ)⟩

/-- Canonical identification of `EuclideanSpace ℝ (Fin 2)` with `ℂ`. -/
@[expose] def toComplex (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨p 0, p 1⟩

/-- Inverse identification of `ℂ` with `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def ofComplex (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.re, z.im]

@[simp]
theorem toComplex_re (p : EuclideanSpace ℝ (Fin 2)) : (toComplex p).re = p 0 :=
  rfl

@[simp]
theorem toComplex_im (p : EuclideanSpace ℝ (Fin 2)) : (toComplex p).im = p 1 :=
  rfl

@[simp]
theorem ofComplex_apply_zero (z : ℂ) : ofComplex z 0 = z.re :=
  rfl

@[simp]
theorem ofComplex_apply_one (z : ℂ) : ofComplex z 1 = z.im :=
  rfl

@[simp]
theorem toComplex_ofComplex (z : ℂ) : toComplex (ofComplex z) = z := by
  apply Complex.ext <;> rfl

@[simp]
theorem ofComplex_toComplex (p : EuclideanSpace ℝ (Fin 2)) : ofComplex (toComplex p) = p := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem toComplex_zero : toComplex 0 = 0 := by
  apply Complex.ext <;> rfl

@[simp]
theorem toComplex_add (p q : EuclideanSpace ℝ (Fin 2)) :
    toComplex (p + q) = toComplex p + toComplex q := by
  apply Complex.ext <;> rfl

@[simp]
theorem toComplex_sub (p q : EuclideanSpace ℝ (Fin 2)) :
    toComplex (p - q) = toComplex p - toComplex q := by
  apply Complex.ext <;> rfl

@[simp]
theorem toComplex_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    toComplex (c • p) = c • toComplex p := by
  apply Complex.ext <;> simp

theorem norm_toComplex (p : EuclideanSpace ℝ (Fin 2)) : ‖toComplex p‖ = ‖p‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

theorem isometry_toComplex : Isometry toComplex := by
  let f : EuclideanSpace ℝ (Fin 2) →+ ℂ :=
    { toFun := toComplex
      map_zero' := toComplex_zero
      map_add' := toComplex_add }
  exact AddMonoidHomClass.isometry_of_norm f norm_toComplex

theorem continuous_toComplex : Continuous toComplex :=
  isometry_toComplex.continuous

theorem continuous_ofComplex : Continuous ofComplex := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im

/-! #### Planar Lévy area -/

/-- The **Lévy area** of a planar path `γ : I → EuclideanSpace ℝ (Fin 2)`, defined as the
anti-symmetric part `(1 / 2) * (∫_0^1 γ¹ dγ² - ∫_0^1 γ² dγ¹)` of its second-level signature. -/
@[expose] noncomputable def levyArea (γ : I → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) *
    (stieltjesIntegral (planarX γ) (planarY γ) 0 1 -
      stieltjesIntegral (planarY γ) (planarX γ) 0 1)

theorem levyArea_def (γ : I → EuclideanSpace ℝ (Fin 2)) :
    levyArea γ =
      (1 / 2 : ℝ) *
        (stieltjesIntegral (planarX γ) (planarY γ) 0 1 -
          stieltjesIntegral (planarY γ) (planarX γ) 0 1) :=
  rfl

@[simp]
theorem levyArea_const (p : EuclideanSpace ℝ (Fin 2)) :
    levyArea (fun _ : I ↦ p) = 0 := by
  have hx : planarX (fun _ : I ↦ p) = fun _ : ℝ ↦ p 0 := by
    ext t
    simp [planarX, Set.IccExtend]
  have hy : planarY (fun _ : I ↦ p) = fun _ : ℝ ↦ p 1 := by
    ext t
    simp [planarY, Set.IccExtend]
  simp [levyArea_def, hx, hy]

/-- For a closed continuous bounded-variation planar loop, `levyArea γ` equals
`∫_0^1 (γ¹_t - γ¹_0) dγ²_t`. -/
theorem levyArea_eq_stieltjesIntegral_sub_start {γ : I → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsContBV γ) (hclosed : γ 0 = γ 1) :
    levyArea γ = stieltjesIntegral (fun t ↦ planarX γ t - γ 0 0) (planarY γ) 0 1 := by
  have hx := hγ.isContBVOn_planarX
  have hy := hγ.isContBVOn_planarY
  have hibp := stieltjesIntegral_add_symm zero_le_one hx hy
  have hx0 : planarX γ 0 = γ 0 0 := planarX_apply γ 0
  have hx1 : planarX γ 1 = γ 1 0 := planarX_apply γ 1
  have hy0 : planarY γ 0 = γ 0 1 := planarY_apply γ 0
  have hy1 : planarY γ 1 = γ 1 1 := planarY_apply γ 1
  have hxy_zero : planarX γ 1 * planarY γ 1 - planarX γ 0 * planarY γ 0 = 0 := by
    rw [hx0, hx1, hy0, hy1, hclosed, sub_self]
  have harea : levyArea γ = stieltjesIntegral (planarX γ) (planarY γ) 0 1 := by
    rw [levyArea_def]
    linarith
  rw [harea, stieltjesIntegral_sub_left hx.continuousOn continuousOn_const,
    stieltjesIntegral_const_left (γ 0 0) zero_le_one hy, hy0, hy1, hclosed, sub_self, mul_zero,
    sub_zero]

theorem levyArea_add_const {γ : I → EuclideanSpace ℝ (Fin 2)} (hγ : IsContBV γ)
    (hclosed : γ 0 = γ 1) (c : EuclideanSpace ℝ (Fin 2)) :
    levyArea (fun t ↦ γ t + c) = levyArea γ := by
  have hγc : IsContBV (fun t ↦ γ t + c) := by
    refine (isContBV_iff (fun t ↦ γ t + c)).mpr ⟨hγ.continuous.add continuous_const,
      ne_top_of_le_ne_top hγ.boundedVariationOn ?_⟩
    have heq : eVariationOn (fun t ↦ γ t + c) Set.univ = eVariationOn γ Set.univ := by
      simp [eVariationOn]
    rw [heq]
  have hclosed_c : γ 0 + c = γ 1 + c := by rw [hclosed]
  rw [levyArea_eq_stieltjesIntegral_sub_start hγc hclosed_c,
    levyArea_eq_stieltjesIntegral_sub_start hγ hclosed]
  have hleft : Set.EqOn (fun t ↦ planarX (fun s ↦ γ s + c) t - (γ 0 + c) 0)
      (fun t ↦ planarX γ t - γ 0 0) (Set.Icc 0 1) := by
    intro t ht
    let s : I := ⟨t, ht⟩
    change planarX (fun u ↦ γ u + c) s - (γ 0 + c) 0 = planarX γ s - γ 0 0
    simp only [planarX_apply, PiLp.add_apply]
    ring
  have hright : Set.EqOn (planarY (fun s ↦ γ s + c)) (fun t ↦ planarY γ t + c 1) (Set.Icc 0 1) := by
    intro t ht
    let s : I := ⟨t, ht⟩
    change planarY (fun u ↦ γ u + c) s = planarY γ s + c 1
    simp only [planarY_apply, PiLp.add_apply]
  rw [stieltjesIntegral_congr_left hleft, stieltjesIntegral_congr_right hright,
    stieltjesIntegral_add_right (f := fun t ↦ planarX γ t - γ 0 0)
      (hγ.isContBVOn_planarX.continuousOn.sub continuousOn_const)
      hγ.isContBVOn_planarY (IsContBVOn.const (c 1) 0 1),
    stieltjesIntegral_const_right, add_zero]

theorem levyArea_sub_const {γ : I → EuclideanSpace ℝ (Fin 2)} (hγ : IsContBV γ)
    (hclosed : γ 0 = γ 1) (c : EuclideanSpace ℝ (Fin 2)) :
    levyArea (fun t ↦ γ t - c) = levyArea γ := by
  simpa [sub_eq_add_neg] using levyArea_add_const hγ hclosed (-c)

theorem levyArea_reparam {γ : I → EuclideanSpace ℝ (Fin 2)} (hγ : IsContBV γ)
    {φ : I → I} (hφ_cont : Continuous φ) (hφ_mono : Monotone φ) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) :
    levyArea (γ ∘ φ) = levyArea γ := by
  let ψ : ℝ → ℝ := Set.IccExtend zero_le_one (fun s : I ↦ (φ s : ℝ))
  have hψ_cont : Continuous ψ := (continuous_subtype_val.comp hφ_cont).Icc_extend'
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 1) := by
    intro s hs t ht hst
    have h1 : ψ s = (φ ⟨s, hs⟩ : ℝ) := Set.IccExtend_of_mem zero_le_one _ hs
    have h2 : ψ t = (φ ⟨t, ht⟩ : ℝ) := Set.IccExtend_of_mem zero_le_one _ ht
    rw [h1, h2]
    exact Subtype.coe_le_coe.mpr (hφ_mono (Subtype.mk_le_mk.mpr hst))
  have hψ0 : ψ 0 = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
    dsimp [ψ]
    rw [Set.IccExtend_of_mem zero_le_one _ h0]
    exact congrArg Subtype.val hφ0
  have hψ1 : ψ 1 = 1 := by
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
    dsimp [ψ]
    rw [Set.IccExtend_of_mem zero_le_one _ h1]
    exact congrArg Subtype.val hφ1
  have hX : Set.EqOn (planarX (γ ∘ φ)) (planarX γ ∘ ψ) (Set.Icc 0 1) := by
    intro t ht
    let s : I := ⟨t, ht⟩
    change planarX (γ ∘ φ) s = planarX γ (ψ s)
    have hψs : ψ s = (φ s : ℝ) := Set.IccExtend_of_mem zero_le_one _ ht
    rw [planarX_apply, Function.comp_apply, hψs, planarX_apply]
  have hY : Set.EqOn (planarY (γ ∘ φ)) (planarY γ ∘ ψ) (Set.Icc 0 1) := by
    intro t ht
    let s : I := ⟨t, ht⟩
    change planarY (γ ∘ φ) s = planarY γ (ψ s)
    have hψs : ψ s = (φ s : ℝ) := Set.IccExtend_of_mem zero_le_one _ ht
    rw [planarY_apply, Function.comp_apply, hψs, planarY_apply]
  rw [levyArea_def, levyArea_def,
    stieltjesIntegral_congr_left hX, stieltjesIntegral_congr_right hY,
    stieltjesIntegral_comp_monotoneOn zero_le_one hψ_cont.continuousOn hψ_mono hψ0 hψ1
      hγ.isContBVOn_planarX.continuousOn hγ.isContBVOn_planarY,
    stieltjesIntegral_congr_left hY, stieltjesIntegral_congr_right hX,
    stieltjesIntegral_comp_monotoneOn zero_le_one hψ_cont.continuousOn hψ_mono hψ0 hψ1
      hγ.isContBVOn_planarY.continuousOn hγ.isContBVOn_planarX]

/-- Time-reversal `t ↦ γ (1 - t)` negates the planar Lévy area. -/
theorem levyArea_symm {γ : I → EuclideanSpace ℝ (Fin 2)} (hγ : IsContBV γ) :
    levyArea (fun t : I ↦ γ (σ t)) = -levyArea γ := by
  let γrev : I → EuclideanSpace ℝ (Fin 2) := fun t ↦ γ (σ t)
  have hγrev : IsContBV γrev := by
    have hσ_cont : Continuous (fun t : I ↦ σ t) :=
      Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
    refine (isContBV_iff γrev).mpr ⟨hγ.continuous.comp hσ_cont,
      ne_top_of_le_ne_top hγ.boundedVariationOn ?_⟩
    refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
    let v : ℕ → I := fun k ↦ σ (u (n - min k n))
    have hv : Monotone v := by
      intro i j hij
      dsimp [v]
      have hmin : min i n ≤ min j n :=
        Nat.le_min.mpr ⟨(Nat.min_le_left i n).trans hij, Nat.min_le_right i n⟩
      have hsub : (u (n - min j n) : ℝ) ≤ (u (n - min i n) : ℝ) :=
        Subtype.coe_le_coe.mpr (hu (Nat.sub_le_sub_left hmin n))
      exact Subtype.mk_le_mk.mpr (sub_le_sub_left hsub 1)
    have hsum : ∑ k ∈ Finset.range n, edist (γrev (u (k + 1))) (γrev (u k)) =
        ∑ k ∈ Finset.range n, edist (γ (v (k + 1))) (γ (v k)) := by
      rw [← Finset.sum_range_reflect (fun k ↦ edist (γ (v (k + 1))) (γ (v k))) n]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < n := Finset.mem_range.mp hk
      have h1 : n - 1 - k < n :=
        Nat.lt_of_le_of_lt (Nat.sub_le (n - 1) k)
          (Nat.sub_lt (Nat.zero_lt_of_lt hk') Nat.zero_lt_one)
      have h2 : n - 1 - k + 1 = n - k := by omega
      have hmin1 : min (n - 1 - k + 1) n = n - k := by rw [h2]; exact Nat.min_eq_left (by omega)
      have hmin2 : min (n - 1 - k) n = n - 1 - k := Nat.min_eq_left h1.le
      have hsub1 : n - (n - k) = k := by omega
      have hsub2 : n - (n - 1 - k) = k + 1 := by omega
      dsimp [v, γrev]
      rw [hmin1, hmin2, hsub1, hsub2, edist_comm]
    rw [hsum]
    exact eVariationOn.sum_le (f := γ) hv fun _ ↦ Set.mem_univ _
  have hrev_integral : ∀ (f g : ℝ → ℝ) (frev grev : ℝ → ℝ),
      IsContBVOn f 0 1 → IsContBVOn g 0 1 → IsContBVOn frev 0 1 → IsContBVOn grev 0 1 →
      (∀ t : I, frev t = f (σ t)) → (∀ t : I, grev t = g (σ t)) →
      stieltjesIntegral frev grev 0 1 = -stieltjesIntegral f g 0 1 := by
    intro f g frev grev hf hg hfrev hgrev hfeq hgeq
    have hS_left := tendsto_stieltjesSum_uniform zero_le_one hfrev.continuousOn hgrev
    let m (n : ℕ) : ℕ := max n 1
    let τ (n k : ℕ) : ℝ := (k : ℝ) / (m n : ℝ)
    let ξ (n k : ℕ) : ℝ := τ n (k + 1)
    have hm_pos (n : ℕ) : (0 : ℝ) < (m n : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right n 1))
    have hm_ne (n : ℕ) : (m n : ℝ) ≠ 0 := (hm_pos n).ne'
    have hτ_mono (n : ℕ) : Monotone (τ n) := fun i j hij ↦ by
      dsimp [τ]
      gcongr
    have hτ_zero (n : ℕ) : τ n 0 = 0 := by simp [τ]
    have hτ_end (n : ℕ) : τ n (m n) = 1 := div_self (hm_ne n)
    have hξ (n k : ℕ) (_ : k < m n) : ξ n k ∈ Set.Icc (τ n k) (τ n (k + 1)) :=
      ⟨hτ_mono n (Nat.le_succ k), le_rfl⟩
    have hmesh (n k : ℕ) (_ : k < m n) : τ n (k + 1) - τ n k ≤ 1 / (m n : ℝ) := by
      dsimp [τ]
      push_cast
      have hcalc : ((k : ℝ) + 1) / (m n : ℝ) - (k : ℝ) / (m n : ℝ) = 1 / (m n : ℝ) := by ring
      exact hcalc.le
    have hδ : Tendsto (fun n : ℕ ↦ 1 / (m n : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun n ↦ Nat.le_max_left n 1) tendsto_id))
    have hS_right := tendsto_stieltjesSum_tagged zero_le_one hf.continuousOn hg
      hτ_mono hτ_zero hτ_end hξ hmesh hδ
    have hmatch : ∀ n : ℕ, 1 ≤ n →
        (∑ k ∈ Finset.range n,
          frev (0 + (k : ℝ) * (1 - 0) / (n : ℝ)) *
            (grev (0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (n : ℝ)) -
              grev (0 + (k : ℝ) * (1 - 0) / (n : ℝ)))) =
        -(∑ k ∈ Finset.range (m n), f (ξ n k) * (g (τ n (k + 1)) - g (τ n k))) := by
      intro n hn
      have hmn : m n = n := Nat.max_eq_left hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      let s : ℕ → I := fun k ↦
        ⟨min ((k : ℝ) / (n : ℝ)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
      have hs_val : ∀ k ≤ n, (s k : ℝ) = (k : ℝ) / (n : ℝ) := fun k hk ↦
        min_eq_left ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hk))
      have hrev_val : ∀ k ≤ n, (σ (s k) : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
        intro k hk
        rw [unitInterval.coe_symm_eq, hs_val k hk, Nat.cast_sub hk]
        field_simp [hn_ne]
      have hsum_eq :
          (∑ k ∈ Finset.range n,
            frev (0 + (k : ℝ) * (1 - 0) / (n : ℝ)) *
              (grev (0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (n : ℝ)) -
                grev (0 + (k : ℝ) * (1 - 0) / (n : ℝ)))) =
          ∑ k ∈ Finset.range n,
            f (s (n - k)) * (g (s (n - (k + 1))) - g (s (n - k))) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k < n := Finset.mem_range.mp hk
        have h1 : 0 + (k : ℝ) * (1 - 0) / (n : ℝ) = (s k : ℝ) := by
          rw [hs_val k hk'.le]; ring
        have h2 : 0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (n : ℝ) = (s (k + 1) : ℝ) := by
          rw [hs_val (k + 1) hk']; ring
        rw [h1, h2, hfeq (s k), hgeq (s (k + 1)), hgeq (s k)]
        have hs1 : (σ (s k) : ℝ) = (s (n - k) : ℝ) := by
          rw [hrev_val k hk'.le, hs_val (n - k) (Nat.sub_le n k)]
        have hs2 : (σ (s (k + 1)) : ℝ) = (s (n - (k + 1)) : ℝ) := by
          rw [hrev_val (k + 1) hk', hs_val (n - (k + 1)) (Nat.sub_le n (k + 1))]
        rw [hs1, hs2]
      rw [hsum_eq, ← Finset.sum_range_reflect
        (fun k ↦ f (s (n - k)) * (g (s (n - (k + 1))) - g (s (n - k)))) n]
      simp only [hmn]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < n := Finset.mem_range.mp hk
      have ha : n - (n - 1 - k) = k + 1 := by omega
      have hb : n - (n - 1 - k + 1) = k := by omega
      have hτk : τ n k = (s k : ℝ) := by
        dsimp [τ]; rw [hmn, hs_val k hk'.le]
      have hτk1 : τ n (k + 1) = (s (k + 1) : ℝ) := by
        dsimp [τ]; rw [hmn, hs_val (k + 1) hk']
      rw [ha, hb]
      change f (s (k + 1)) * (g (s k) - g (s (k + 1))) =
        -(f (τ n (k + 1)) * (g (τ n (k + 1)) - g (τ n k)))
      rw [hτk, hτk1]
      ring
    refine tendsto_nhds_unique (hS_left.congr' ?_) hS_right.neg
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact hmatch n hn
  have hXY := hrev_integral (planarX γ) (planarY γ) (planarX γrev) (planarY γrev)
    hγ.isContBVOn_planarX hγ.isContBVOn_planarY hγrev.isContBVOn_planarX hγrev.isContBVOn_planarY
    (fun t ↦ by
      have hσt : (1 - (t : ℝ)) = ((σ t : I) : ℝ) := rfl
      dsimp [γrev]
      rw [planarX_apply, hσt, planarX_apply])
    (fun t ↦ by
      have hσt : (1 - (t : ℝ)) = ((σ t : I) : ℝ) := rfl
      dsimp [γrev]
      rw [planarY_apply, hσt, planarY_apply])
  have hYX := hrev_integral (planarY γ) (planarX γ) (planarY γrev) (planarX γrev)
    hγ.isContBVOn_planarY hγ.isContBVOn_planarX hγrev.isContBVOn_planarY hγrev.isContBVOn_planarX
    (fun t ↦ by
      have hσt : (1 - (t : ℝ)) = ((σ t : I) : ℝ) := rfl
      dsimp [γrev]
      rw [planarY_apply, hσt, planarY_apply])
    (fun t ↦ by
      have hσt : (1 - (t : ℝ)) = ((σ t : I) : ℝ) := rfl
      dsimp [γrev]
      rw [planarX_apply, hσt, planarX_apply])
  change levyArea γrev = -levyArea γ
  rw [levyArea_def, levyArea_def, hXY, hYX]
  ring

theorem abs_levyArea_le {γ : I → EuclideanSpace ℝ (Fin 2)} (hγ : IsContBV γ)
    {M : ℝ} (hM : ∀ t : I, ‖γ t‖ ≤ M) :
    |levyArea γ| ≤ M * (eVariationOn γ Set.univ).toReal := by
  have hM_coord : ∀ (i : Fin 2) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      |Set.IccExtend zero_le_one (fun s : I ↦ γ s i) t| ≤ M := by
    intro i t ht
    rw [Set.IccExtend_of_mem zero_le_one _ ht]
    let s : I := ⟨t, ht⟩
    calc
      |γ s i| = ‖γ s i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖γ s‖ := by
          rw [PiLp.norm_eq_of_L2]
          have hsq : ‖γ s i‖ ^ 2 ≤ ∑ j : Fin 2, ‖γ s j‖ ^ 2 :=
            Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖γ s j‖ ^ 2)
              (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
          calc
            ‖γ s i‖ = √(‖γ s i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ √(∑ j : Fin 2, ‖γ s j‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ ≤ M := hM s
  have hvarX : (eVariationOn (planarX γ) (Set.Icc 0 1)).toReal ≤
      (eVariationOn γ Set.univ).toReal :=
    ENNReal.toReal_mono hγ.boundedVariationOn (eVariationOn_planarX_le γ)
  have hvarY : (eVariationOn (planarY γ) (Set.Icc 0 1)).toReal ≤
      (eVariationOn γ Set.univ).toReal :=
    ENNReal.toReal_mono hγ.boundedVariationOn (eVariationOn_planarY_le γ)
  have hM_nonneg : 0 ≤ M := (norm_nonneg (γ 0)).trans (hM 0)
  have h1 : |stieltjesIntegral (planarX γ) (planarY γ) 0 1| ≤
      M * (eVariationOn γ Set.univ).toReal :=
    (abs_stieltjesIntegral_le zero_le_one hγ.isContBVOn_planarY (hM_coord 0)).trans
      (mul_le_mul_of_nonneg_left hvarY hM_nonneg)
  have h2 : |stieltjesIntegral (planarY γ) (planarX γ) 0 1| ≤
      M * (eVariationOn γ Set.univ).toReal :=
    (abs_stieltjesIntegral_le zero_le_one hγ.isContBVOn_planarX (hM_coord 1)).trans
      (mul_le_mul_of_nonneg_left hvarX hM_nonneg)
  rw [levyArea_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    (1 / 2 : ℝ) *
        |stieltjesIntegral (planarX γ) (planarY γ) 0 1 -
          stieltjesIntegral (planarY γ) (planarX γ) 0 1|
      ≤ (1 / 2 : ℝ) *
          (|stieltjesIntegral (planarX γ) (planarY γ) 0 1| +
            |stieltjesIntegral (planarY γ) (planarX γ) 0 1|) := by
          gcongr
          exact abs_sub _ _
    _ ≤ (1 / 2 : ℝ) * (M * (eVariationOn γ Set.univ).toReal +
          M * (eVariationOn γ Set.univ).toReal) := by gcongr
    _ = M * (eVariationOn γ Set.univ).toReal := by ring

/-- Lévy area is continuous under uniform convergence along paths with uniformly bounded total
variation. -/
theorem tendsto_levyArea_of_tendstoUniformly
    {γn : ℕ → I → EuclideanSpace ℝ (Fin 2)} {γ : I → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsContBV γ) (hγn : ∀ n, IsContBV (γn n))
    {V : ℝ} (hV : ∀ n, (eVariationOn (γn n) Set.univ).toReal ≤ V)
    (hunif : TendstoUniformly γn γ Filter.atTop) :
    Tendsto (fun n ↦ levyArea (γn n)) Filter.atTop (𝓝 (levyArea γ)) := by
  have hstieltjes_lim : ∀ (fn gn : ℕ → ℝ → ℝ) (f g : ℝ → ℝ),
      (∀ n, IsContBVOn (fn n) 0 1) → (∀ n, IsContBVOn (gn n) 0 1) →
      IsContBVOn f 0 1 → IsContBVOn g 0 1 →
      (∀ n, (eVariationOn (gn n) (Set.Icc 0 1)).toReal ≤ V) →
      TendstoUniformlyOn fn f Filter.atTop (Set.Icc 0 1) →
      TendstoUniformlyOn gn g Filter.atTop (Set.Icc 0 1) →
      Tendsto (fun n ↦ stieltjesIntegral (fn n) (gn n) 0 1) Filter.atTop
        (𝓝 (stieltjesIntegral f g 0 1)) := by
    intro fn gn f g hfn hgn hf hg hVgn hfunif hgunif
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg.trans (hVgn 0)
    let Vf : ℝ := (eVariationOn f (Set.Icc 0 1)).toReal
    have hVf_nonneg : 0 ≤ Vf := ENNReal.toReal_nonneg
    obtain ⟨Mf0, hMf0⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    set Mf : ℝ := max Mf0 0
    have hMf_nonneg : 0 ≤ Mf := le_max_right Mf0 0
    have hMf : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ Mf := fun x hx ↦
      (hMf0 x hx).trans (le_max_left Mf0 0)
    let C : ℝ := V + Vf + 2 * Mf + 1
    have hC_pos : 0 < C := by positivity
    let δ : ℝ := ε / C
    have hδ_pos : 0 < δ := div_pos hε hC_pos
    have hfunif' := Metric.tendstoUniformlyOn_iff.mp hfunif δ hδ_pos
    have hgunif' := Metric.tendstoUniformlyOn_iff.mp hgunif δ hδ_pos
    filter_upwards [hfunif', hgunif'] with n hfn_δ hgn_δ
    have hdecomp : stieltjesIntegral (fn n) (gn n) 0 1 - stieltjesIntegral f g 0 1 =
        stieltjesIntegral (fun t ↦ fn n t - f t) (gn n) 0 1 +
          ((f 1 * (gn n 1 - g 1) - f 0 * (gn n 0 - g 0)) -
            stieltjesIntegral (fun t ↦ gn n t - g t) f 0 1) := by
      have h1 : stieltjesIntegral (fn n) (gn n) 0 1 - stieltjesIntegral f (gn n) 0 1 =
          stieltjesIntegral (fun t ↦ fn n t - f t) (gn n) 0 1 :=
        (stieltjesIntegral_sub_left (hfn n).continuousOn hf.continuousOn).symm
      have h2 : stieltjesIntegral f (gn n) 0 1 - stieltjesIntegral f g 0 1 =
          stieltjesIntegral f (fun t ↦ gn n t - g t) 0 1 :=
        (stieltjesIntegral_sub_right hf.continuousOn (hgn n) hg).symm
      have h3 := stieltjesIntegral_add_symm zero_le_one hf ((hgn n).sub hg)
      linarith
    have hb1 : |stieltjesIntegral (fun t ↦ fn n t - f t) (gn n) 0 1| ≤ δ * V := by
      refine (abs_stieltjesIntegral_le zero_le_one (hgn n) fun t ht ↦ ?_).trans
        (mul_le_mul_of_nonneg_left (hVgn n) hδ_pos.le)
      rw [← Real.dist_eq, dist_comm]
      exact (hfn_δ t ht).le
    have hb2 : |stieltjesIntegral (fun t ↦ gn n t - g t) f 0 1| ≤ δ * Vf := by
      refine abs_stieltjesIntegral_le zero_le_one hf fun t ht ↦ ?_
      rw [← Real.dist_eq, dist_comm]
      exact (hgn_δ t ht).le
    have hb3 : |f 1 * (gn n 1 - g 1) - f 0 * (gn n 0 - g 0)| ≤ 2 * Mf * δ := by
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
      have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
      have hg0 : |gn n 0 - g 0| ≤ δ := by rw [← Real.dist_eq, dist_comm]; exact (hgn_δ 0 h0).le
      have hg1 : |gn n 1 - g 1| ≤ δ := by rw [← Real.dist_eq, dist_comm]; exact (hgn_δ 1 h1).le
      calc
        |f 1 * (gn n 1 - g 1) - f 0 * (gn n 0 - g 0)|
          ≤ |f 1 * (gn n 1 - g 1)| + |f 0 * (gn n 0 - g 0)| := abs_sub _ _
        _ = |f 1| * |gn n 1 - g 1| + |f 0| * |gn n 0 - g 0| := by rw [abs_mul, abs_mul]
        _ ≤ Mf * δ + Mf * δ := by
            gcongr
            · exact hMf 1 h1
            · exact hMf 0 h0
        _ = 2 * Mf * δ := by ring
    have htri :
        |stieltjesIntegral (fun t ↦ fn n t - f t) (gn n) 0 1 +
            ((f 1 * (gn n 1 - g 1) - f 0 * (gn n 0 - g 0)) -
              stieltjesIntegral (fun t ↦ gn n t - g t) f 0 1)| ≤
          |stieltjesIntegral (fun t ↦ fn n t - f t) (gn n) 0 1| +
            (|f 1 * (gn n 1 - g 1) - f 0 * (gn n 0 - g 0)| +
              |stieltjesIntegral (fun t ↦ gn n t - g t) f 0 1|) :=
      le_trans (abs_add_le _ _) (add_le_add le_rfl (abs_sub _ _))
    rw [Real.dist_eq, hdecomp]
    calc
      |stieltjesIntegral (fun t ↦ fn n t - f t) (gn n) 0 1 +
          ((f 1 * (gn n 1 - g 1) - f 0 * (gn n 0 - g 0)) -
            stieltjesIntegral (fun t ↦ gn n t - g t) f 0 1)|
        ≤ |stieltjesIntegral (fun t ↦ fn n t - f t) (gn n) 0 1| +
            (|f 1 * (gn n 1 - g 1) - f 0 * (gn n 0 - g 0)| +
              |stieltjesIntegral (fun t ↦ gn n t - g t) f 0 1|) := htri
      _ ≤ δ * V + (2 * Mf * δ + δ * Vf) := by gcongr
      _ < δ * C := by dsimp [C]; nlinarith
      _ = ε := div_mul_cancel₀ ε hC_pos.ne'
  have hunifX : TendstoUniformlyOn (fun n ↦ planarX (γn n)) (planarX γ)
      Filter.atTop (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff] at *
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hunif ε hε] with n hn t ht
    let s : I := ⟨t, ht⟩
    change dist (planarX γ s) (planarX (γn n) s) < ε
    rw [planarX_apply, planarX_apply]
    refine lt_of_le_of_lt ?_ (hn s)
    rw [Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs, ← PiLp.sub_apply, PiLp.norm_eq_of_L2]
    have hsq : ‖(γ s - γn n s) 0‖ ^ 2 ≤ ∑ j : Fin 2, ‖(γ s - γn n s) j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖(γ s - γn n s) j‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ 0)
    calc
      ‖(γ s - γn n s) 0‖ = √(‖(γ s - γn n s) 0‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(∑ j : Fin 2, ‖(γ s - γn n s) j‖ ^ 2) := Real.sqrt_le_sqrt hsq
  have hunifY : TendstoUniformlyOn (fun n ↦ planarY (γn n)) (planarY γ)
      Filter.atTop (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff] at *
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hunif ε hε] with n hn t ht
    let s : I := ⟨t, ht⟩
    change dist (planarY γ s) (planarY (γn n) s) < ε
    rw [planarY_apply, planarY_apply]
    refine lt_of_le_of_lt ?_ (hn s)
    rw [Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs, ← PiLp.sub_apply, PiLp.norm_eq_of_L2]
    have hsq : ‖(γ s - γn n s) 1‖ ^ 2 ≤ ∑ j : Fin 2, ‖(γ s - γn n s) j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖(γ s - γn n s) j‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ 1)
    calc
      ‖(γ s - γn n s) 1‖ = √(‖(γ s - γn n s) 1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(∑ j : Fin 2, ‖(γ s - γn n s) j‖ ^ 2) := Real.sqrt_le_sqrt hsq
  have h1 := hstieltjes_lim (fun n ↦ planarX (γn n)) (fun n ↦ planarY (γn n))
    (planarX γ) (planarY γ)
    (fun n ↦ (hγn n).isContBVOn_planarX) (fun n ↦ (hγn n).isContBVOn_planarY)
    hγ.isContBVOn_planarX hγ.isContBVOn_planarY
    (fun n ↦ (ENNReal.toReal_mono (hγn n).boundedVariationOn (eVariationOn_planarY_le (γn n))).trans
      (hV n))
    hunifX hunifY
  have h2 := hstieltjes_lim (fun n ↦ planarY (γn n)) (fun n ↦ planarX (γn n))
    (planarY γ) (planarX γ)
    (fun n ↦ (hγn n).isContBVOn_planarY) (fun n ↦ (hγn n).isContBVOn_planarX)
    hγ.isContBVOn_planarY hγ.isContBVOn_planarX
    (fun n ↦ (ENNReal.toReal_mono (hγn n).boundedVariationOn (eVariationOn_planarX_le (γn n))).trans
      (hV n))
    hunifY hunifX
  simpa only [levyArea_def] using (tendsto_const_nhds.mul (h1.sub h2))

/-! ### Winding number of continuous planar loops (`windingNumberBV`) -/

/-- Normalize a nonzero complex number `z ≠ 0` to an element of `Circle`. -/
@[expose] noncomputable def unitCircleElem (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ‖z‖, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)])⟩

@[simp]
theorem coe_unitCircleElem (z : ℂ) (hz : z ≠ 0) :
    (unitCircleElem z hz : ℂ) = z / ‖z‖ :=
  rfl

/-- Difference from a point outside the trace of a planar curve is nonzero. -/
theorem toComplex_sub_ne_zero {γ : I → EuclideanSpace ℝ (Fin 2)} {z₀ : ℂ}
    (hz₀ : z₀ ∉ Set.range (toComplex ∘ γ)) (t : I) :
    toComplex (γ t) - z₀ ≠ 0 :=
  fun h ↦ hz₀ ⟨t, sub_eq_zero.mp h⟩

/-- The normalized unit-circle loop `t ↦ (γ(t) - z₀) / ‖γ(t) - z₀‖` for a continuous closed
planar curve avoiding `z₀`. -/
@[expose] noncomputable def unitLoop (γ : I → EuclideanSpace ℝ (Fin 2)) (hγ : Continuous γ)
    (hclosed : γ 0 = γ 1) (z₀ : ℂ) (hz₀ : z₀ ∉ Set.range (toComplex ∘ γ)) :
    Path (unitCircleElem (toComplex (γ 0) - z₀) (toComplex_sub_ne_zero hz₀ 0))
      (unitCircleElem (toComplex (γ 0) - z₀) (toComplex_sub_ne_zero hz₀ 0)) where
  toFun t := unitCircleElem (toComplex (γ t) - z₀) (toComplex_sub_ne_zero hz₀ t)
  continuous_toFun := by
    have hdiff : Continuous (fun t : I ↦ toComplex (γ t) - z₀) :=
      (continuous_toComplex.comp hγ).sub continuous_const
    exact Continuous.subtype_mk
      (hdiff.div (Complex.continuous_ofReal.comp hdiff.norm)
        (fun t ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (toComplex_sub_ne_zero hz₀ t))))
      (fun t ↦ (unitCircleElem (toComplex (γ t) - z₀) (toComplex_sub_ne_zero hz₀ t)).2)
  source' := rfl
  target' := by
    apply Circle.ext
    simp [hclosed]

@[simp]
theorem unitLoop_apply (γ : I → EuclideanSpace ℝ (Fin 2)) (hγ : Continuous γ)
    (hclosed : γ 0 = γ 1) (z₀ : ℂ) (hz₀ : z₀ ∉ Set.range (toComplex ∘ γ)) (t : I) :
    unitLoop γ hγ hclosed z₀ hz₀ t =
      unitCircleElem (toComplex (γ t) - z₀) (toComplex_sub_ne_zero hz₀ t) :=
  rfl

/-- The topological winding number `Wind_{z₀}(γ) ∈ ℤ` of a continuous closed planar loop `γ`
around a point `z₀` outside its trace, defined as the circle degree of `(γ - z₀) / ‖γ - z₀‖`. -/
@[expose] noncomputable def windingNumberBV (γ : I → EuclideanSpace ℝ (Fin 2)) (hγ : Continuous γ)
    (hclosed : γ 0 = γ 1) (z₀ : ℂ) (hz₀ : z₀ ∉ Set.range (toComplex ∘ γ)) : ℤ :=
  Circle.degree (unitLoop γ hγ hclosed z₀ hz₀)

theorem windingNumberBV_def (γ : I → EuclideanSpace ℝ (Fin 2)) (hγ : Continuous γ)
    (hclosed : γ 0 = γ 1) (z₀ : ℂ) (hz₀ : z₀ ∉ Set.range (toComplex ∘ γ)) :
    windingNumberBV γ hγ hclosed z₀ hz₀ = Circle.degree (unitLoop γ hγ hclosed z₀ hz₀) :=
  rfl

/-- Every tree-like planar loop has zero winding number around every point outside its trace. -/
theorem windingNumberBV_eq_zero_of_isTreeLikePath {β : I → EuclideanSpace ℝ (Fin 2)}
    (hβ : IsTreeLikePath β) (hclosed : β 0 = β 1) (z₀ : ℂ)
    (hz₀ : z₀ ∉ Set.range (toComplex ∘ β)) :
    windingNumberBV β hβ.continuous hclosed z₀ hz₀ = 0 := by
  obtain ⟨θ, hθ⟩ := Circle.exists_lift (unitLoop β hβ.continuous hclosed z₀ hz₀)
  let u : I → ℂ := fun t ↦ ↑(Real.log ‖toComplex (β t) - z₀‖) + ↑(θ t) * Complex.I
  have hdiff_cont : Continuous (fun t : I ↦ toComplex (β t) - z₀) :=
    (continuous_toComplex.comp hβ.continuous).sub continuous_const
  have hdiff_ne : ∀ t : I, toComplex (β t) - z₀ ≠ 0 := toComplex_sub_ne_zero hz₀
  have hu_cont : Continuous u :=
    (Complex.continuous_ofReal.comp
      (hdiff_cont.norm.log fun t ↦ norm_ne_zero_iff.mpr (hdiff_ne t))).add
      ((Complex.continuous_ofReal.comp θ.continuous).mul continuous_const)
  have hu_exp : ∀ t : I, Complex.exp (u t) = toComplex (β t) - z₀ := by
    intro t
    dsimp [u]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr (hdiff_ne t)),
      ← Circle.coe_exp, hθ t, unitLoop_apply, coe_unitCircleElem]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hdiff_ne t)))
  have hu_eq : u 1 = u 0 :=
    exp_lift_eq_endpoints_of_isTreeLikePath hβ
      (continuous_toComplex.sub continuous_const) hdiff_ne hu_cont hu_exp
  have hθ_eq : θ 1 = θ 0 := by
    have him := congrArg Complex.im hu_eq
    simpa [u] using him
  refine Circle.degree_eq_of_sub_eq (unitLoop β hβ.continuous hclosed z₀ hz₀) θ.continuous hθ ?_
  rw [hθ_eq, sub_self, Int.cast_zero, zero_mul]

/-- Perturbation invariance ("dog-on-a-leash"): if `‖γ₁(t) - γ₂(t)‖ < ‖γ₂(t) - z₀‖` for all
`t ∈ [0, 1]`, then `γ₁` and `γ₂` have the same winding number around `z₀`. -/
theorem windingNumberBV_eq_of_norm_sub_lt {γ₁ γ₂ : I → EuclideanSpace ℝ (Fin 2)}
    (hγ₁ : Continuous γ₁) (hclosed₁ : γ₁ 0 = γ₁ 1)
    (hγ₂ : Continuous γ₂) (hclosed₂ : γ₂ 0 = γ₂ 1)
    (z₀ : ℂ) (hz₁ : z₀ ∉ Set.range (toComplex ∘ γ₁)) (hz₂ : z₀ ∉ Set.range (toComplex ∘ γ₂))
    (hlt : ∀ t : I, ‖toComplex (γ₁ t) - toComplex (γ₂ t)‖ < ‖toComplex (γ₂ t) - z₀‖) :
    windingNumberBV γ₁ hγ₁ hclosed₁ z₀ hz₁ = windingNumberBV γ₂ hγ₂ hclosed₂ z₀ hz₂ := by
  refine Circle.degree_eq_of_norm_sub_lt (unitLoop γ₁ hγ₁ hclosed₁ z₀ hz₁)
    (unitLoop γ₂ hγ₂ hclosed₂ z₀ hz₂) (fun _ ↦ rfl) (fun _ ↦ rfl) fun t ↦ ?_
  have heq : (toComplex (γ₁ t) - z₀) - (toComplex (γ₂ t) - z₀) =
      toComplex (γ₁ t) - toComplex (γ₂ t) := by ring
  rw [heq]
  exact hlt t

/-- Standard counterclockwise unit circle loop `t ↦ (cos(2πt), sin(2πt))`. -/
@[expose] noncomputable def unitCirclePath : I → EuclideanSpace ℝ (Fin 2) :=
  fun t ↦ ofComplex (Circle.exp (2 * Real.pi * t))

theorem continuous_unitCirclePath : Continuous unitCirclePath :=
  continuous_ofComplex.comp
    (continuous_subtype_val.comp
      (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)))

theorem unitCirclePath_closed : unitCirclePath 0 = unitCirclePath 1 := by
  simp [unitCirclePath, Circle.exp_two_pi]

theorem zero_notMem_range_unitCirclePath : (0 : ℂ) ∉ Set.range (toComplex ∘ unitCirclePath) := by
  rintro ⟨t, ht⟩
  simp only [Function.comp_apply, unitCirclePath, toComplex_ofComplex] at ht
  exact Circle.coe_ne_zero _ ht

theorem windingNumberBV_unitCircle :
    windingNumberBV unitCirclePath continuous_unitCirclePath unitCirclePath_closed 0
      zero_notMem_range_unitCirclePath = 1 := by
  rw [windingNumberBV, ← Circle.degree_expLoop]
  refine Circle.degree_congr _ Circle.expLoop fun t ↦ ?_
  apply Circle.ext
  rw [unitLoop_apply, coe_unitCircleElem, Circle.expLoop_apply]
  have hnorm : ‖(Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ)‖ = 1 := Circle.norm_coe _
  simp only [unitCirclePath, toComplex_ofComplex, sub_zero, hnorm, Complex.ofReal_one, div_one]

/-- Any continuous closed loop contained strictly inside the open disk `{w | ‖w‖ < ‖z₀‖}` has
winding number `0` around `z₀`. -/
theorem windingNumberBV_eq_zero_of_outside_ball {γ : I → EuclideanSpace ℝ (Fin 2)}
    (hγ : Continuous γ) (hclosed : γ 0 = γ 1) (z₀ : ℂ)
    (hz₀ : z₀ ∉ Set.range (toComplex ∘ γ))
    (hout : ∀ t : I, ‖toComplex (γ t)‖ < ‖z₀‖) :
    windingNumberBV γ hγ hclosed z₀ hz₀ = 0 := by
  have hz₀_ne : z₀ ≠ 0 := by
    intro h
    have h0 := hout 0
    rw [h, norm_zero] at h0
    exact not_lt_of_ge (norm_nonneg _) h0
  refine Circle.degree_eq_zero_of_forall_ne (c := unitCircleElem z₀ hz₀_ne)
    (unitLoop γ hγ hclosed z₀ hz₀) fun t heq ↦ ?_
  have hcoe := congrArg (fun c : Circle ↦ (c : ℂ)) heq
  rw [unitLoop_apply, coe_unitCircleElem, coe_unitCircleElem] at hcoe
  have hdiff_ne : toComplex (γ t) - z₀ ≠ 0 := toComplex_sub_ne_zero hz₀ t
  have hnorm_pos : 0 < ‖toComplex (γ t) - z₀‖ := norm_pos_iff.mpr hdiff_ne
  have hz_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
  have hrel : (toComplex (γ t) - z₀) * (‖z₀‖ : ℂ) = z₀ * (‖toComplex (γ t) - z₀‖ : ℂ) := by
    rw [div_eq_div_iff (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')
      (Complex.ofReal_ne_zero.mpr hz_pos.ne')] at hcoe
    exact hcoe
  have hγt : toComplex (γ t) * (‖z₀‖ : ℂ) =
      z₀ * ((‖toComplex (γ t) - z₀‖ + ‖z₀‖ : ℝ) : ℂ) := by
    push_cast
    linear_combination hrel
  have hnorm_eq := congrArg norm hγt
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hz_pos.le,
    Real.norm_of_nonneg (add_nonneg hnorm_pos.le hz_pos.le)] at hnorm_eq
  nlinarith [hout t]

/-- Any continuous closed loop contained strictly inside `{w | ‖w - c‖ < ‖z₀ - c‖}` has
winding number `0` around `z₀`. -/
theorem windingNumberBV_eq_zero_of_lt_norm {γ : I → EuclideanSpace ℝ (Fin 2)}
    (hγ : Continuous γ) (hclosed : γ 0 = γ 1) (c z₀ : ℂ)
    (hz₀ : z₀ ∉ Set.range (toComplex ∘ γ))
    (hout : ∀ t : I, ‖toComplex (γ t) - c‖ < ‖z₀ - c‖) :
    windingNumberBV γ hγ hclosed z₀ hz₀ = 0 := by
  let γ' : I → EuclideanSpace ℝ (Fin 2) := fun t ↦ γ t - ofComplex c
  have hγ' : Continuous γ' := hγ.sub continuous_const
  have hclosed' : γ' 0 = γ' 1 := by simp [γ', hclosed]
  have hz₀' : z₀ - c ∉ Set.range (toComplex ∘ γ') := by
    rintro ⟨t, ht⟩
    simp only [Function.comp_apply, γ', toComplex_sub, toComplex_ofComplex] at ht
    exact hz₀ ⟨t, sub_left_inj.mp ht⟩
  have hdeg : windingNumberBV γ hγ hclosed z₀ hz₀ =
      windingNumberBV γ' hγ' hclosed' (z₀ - c) hz₀' := by
    refine Circle.degree_congr _ _ fun t ↦ ?_
    apply Circle.ext
    simp [γ']
  rw [hdeg]
  refine windingNumberBV_eq_zero_of_outside_ball hγ' hclosed' (z₀ - c) hz₀' fun t ↦ ?_
  simpa [γ'] using hout t

end Papers.arxiv_2609_12283
