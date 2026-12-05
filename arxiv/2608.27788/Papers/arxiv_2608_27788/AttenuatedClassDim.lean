module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximiliano Vazquez, "Default-Distance
   Entropy and Metric Dimension in Finite Geometries", arXiv:2608.27788,
   https://arxiv.org/abs/2608.27788. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.AttenuatedSpace
public import PaperLib.Combinatorics.AssociationScheme.ClassDimension
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2608_27788.BilinearMetricDim
public import Papers.arxiv_2608_27788.EntropyCodes
public import Papers.arxiv_2608_27788.GrassmannMetricDim

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection

/-!
# Class Dimension of Attenuated-Space Association Schemes

This module formalizes the fiberwise default-distance entropy lower bound, fixed-rank joint
asymptotics, and exact rank-one class dimension for attenuated-space association schemes over
finite fields from Maximiliano Vazquez, *Default-Distance Entropy and Metric Dimension in Finite
Geometries* (`arXiv:2608.27788`), under standard Lean axioms:

1. **Coordinate attenuated spaces and Grassmann intersection probabilities**:
   `attenuatedSingularFin`, `attenuatedComplFin`, `attenuatedSubspaceFin`, `attenuatedSchemeFin`,
   `grassmannInterProb`, `prob_finrank_inf_eq_grassmannInterProb`, and `attenuatedFiberDenom`.
2. **Fiberwise response entropy and general class-dimension lower bound**:
   `fiber_response_entropy_eq`, `sum_grassmannInterProb_mul_rankEntropy_pos`,
   `thm_attenuated_fiber`, and `thm_attenuated_fiber_fin`.
3. **Fixed-rank joint asymptotics along `Filter.atTop ×ˢ Filter.atTop`**:
   `tendsto_grassmannInterProb_one_mul_pow`, `sum_grassmannInterProb_Icc_two_le`,
   `tendsto_attenuatedFiberDenom_div`, `attenuated_classDim_lower_asymptotic`,
   `attenuated_classDim_le`, `attenuated_classDim_isTheta`, and `cor_attenuated_fixedrank`.
4. **Exact rank-one class dimension and asymptotic sharpness**:
   `obs_rank_one_subspace`, `obs_rank_one`, `obs_rank_one_real`, and
   `tendsto_classDim_attenuatedSchemeFin_one_div_pow`, together with finite non-vacuity witnesses
   over `ZMod 2`.

## Source correspondence

* `default_distance.tex`:
  * : `grassmannInterProb`,
    `prob_finrank_inf_eq_grassmannInterProb`, `fiber_response_entropy_eq`,
    `sum_grassmannInterProb_mul_rankEntropy_pos`, `thm_attenuated_fiber`,
    `thm_attenuated_fiber_fin`.
  * : `tendsto_grassmannInterProb_one_mul_pow`,
    `sum_grassmannInterProb_Icc_two_le`, `tendsto_attenuatedFiberDenom_div`,
    `attenuated_classDim_lower_asymptotic`, `attenuated_classDim_le`,
    `attenuated_classDim_isTheta`, `cor_attenuated_fixedrank`.
  * : `obs_rank_one_subspace`, `obs_rank_one`, `obs_rank_one_real`,
    `tendsto_classDim_attenuatedSchemeFin_one_div_pow`.
-/

public section

namespace Papers.arxiv_2608_27788

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Asymptotics

/-! ### 1. Standard Coordinate Attenuated Space and Grassmann Intersection Probabilities -/

section CoordinateModelAndProbabilities

/-- Canonical `l`-dimensional singular subspace `0 × (Fin l → F)` inside
`(Fin n → F) × (Fin l → F)` for the coordinate attenuated space over `F`. -/
def attenuatedSingularFin (F : Type*) [Field F] (n l : ℕ) :
    Submodule F ((Fin n → F) × (Fin l → F)) :=
  LinearMap.range (LinearMap.inr F (Fin n → F) (Fin l → F))

/-- Definitional expansion of `attenuatedSingularFin`. -/
theorem attenuatedSingularFin_def (F : Type*) [Field F] (n l : ℕ) :
    attenuatedSingularFin F n l =
      LinearMap.range (LinearMap.inr F (Fin n → F) (Fin l → F)) := by rfl

/-- Canonical `n`-dimensional complement `(Fin n → F) × 0` to `attenuatedSingularFin F n l` inside
`(Fin n → F) × (Fin l → F)`. -/
def attenuatedComplFin (F : Type*) [Field F] (n l : ℕ) :
    Submodule F ((Fin n → F) × (Fin l → F)) :=
  LinearMap.range (LinearMap.inl F (Fin n → F) (Fin l → F))

/-- Definitional expansion of `attenuatedComplFin`. -/
theorem attenuatedComplFin_def (F : Type*) [Field F] (n l : ℕ) :
    attenuatedComplFin F n l =
      LinearMap.range (LinearMap.inl F (Fin n → F) (Fin l → F)) := by rfl

/-- `attenuatedComplFin F n l` and `attenuatedSingularFin F n l` are complementary subspaces of
`(Fin n → F) × (Fin l → F)`. -/
theorem isCompl_attenuatedComplFin_attenuatedSingularFin (F : Type*) [Field F] (n l : ℕ) :
    IsCompl (attenuatedComplFin F n l) (attenuatedSingularFin F n l) := by
  rw [attenuatedComplFin_def, attenuatedSingularFin_def]
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext ⟨x, y⟩
    simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.inl_apply, LinearMap.inr_apply,
      Prod.mk.injEq, Submodule.mem_bot]
    exact ⟨fun ⟨⟨_, rfl, hy0⟩, ⟨_, hx0, _⟩⟩ ↦ Prod.ext hx0.symm hy0.symm, fun h ↦ by
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩⟩
  · ext ⟨x, y⟩
    simp only [Submodule.mem_top, iff_true]
    have hx : (x, (0 : Fin l → F)) ∈ LinearMap.range (LinearMap.inl F (Fin n → F) (Fin l → F)) :=
      ⟨x, rfl⟩
    have hy : ((0 : Fin n → F), y) ∈ LinearMap.range (LinearMap.inr F (Fin n → F) (Fin l → F)) :=
      ⟨y, rfl⟩
    simpa using Submodule.add_mem_sup hx hy

/-- Dimension of `attenuatedSingularFin F n l` is `l`. -/
@[simp]
theorem finrank_attenuatedSingularFin (F : Type*) [Field F] (n l : ℕ) :
    Module.finrank F (attenuatedSingularFin F n l) = l := by
  rw [attenuatedSingularFin_def, LinearMap.finrank_range_of_inj LinearMap.inr_injective,
    Module.finrank_fin_fun]

/-- Dimension of `attenuatedComplFin F n l` is `n`. -/
@[simp]
theorem finrank_attenuatedComplFin (F : Type*) [Field F] (n l : ℕ) :
    Module.finrank F (attenuatedComplFin F n l) = n := by
  rw [attenuatedComplFin_def, LinearMap.finrank_range_of_inj LinearMap.inl_injective,
    Module.finrank_fin_fun]

/-- Quotient dimension `finrank V - finrank E` for `attenuatedSingularFin F n l` is `n`. -/
theorem finrank_sub_attenuatedSingularFin (F : Type*) [Field F] (n l : ℕ) :
    Module.finrank F ((Fin n → F) × (Fin l → F)) -
        Module.finrank F (attenuatedSingularFin F n l) = n := by
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
    finrank_attenuatedSingularFin, Nat.add_sub_cancel]

/-- Vertex type `Ω_m` of `m`-dimensional attenuated subspaces in the canonical coordinate space
`(Fin n → F) × (Fin l → F)` relative to `attenuatedSingularFin F n l`. -/
abbrev attenuatedSubspaceFin (F : Type*) [Field F] (n l m : ℕ) : Type _ :=
  AssociationScheme.AttenuatedSubspace (attenuatedSingularFin F n l) m

/-- Definitional expansion of `attenuatedSubspaceFin`. -/
theorem attenuatedSubspaceFin_def (F : Type*) [Field F] (n l m : ℕ) :
    attenuatedSubspaceFin F n l m =
      AssociationScheme.AttenuatedSubspace (attenuatedSingularFin F n l) m := by rfl

/-- Relation family of the coordinate attenuated-space association scheme on `(Fin n → F) ×
(Fin l → F)` with parameters `(n, l, m)`. -/
abbrev attenuatedSchemeFin (F : Type*) [Field F] (n l m : ℕ) :
    AssociationScheme.AttenuatedRelIndex
      (Module.finrank F ((Fin n → F) × (Fin l → F)) -
        Module.finrank F (attenuatedSingularFin F n l))
      (Module.finrank F (attenuatedSingularFin F n l)) m →
    Set (attenuatedSubspaceFin F n l m × attenuatedSubspaceFin F n l m) :=
  AssociationScheme.attenuatedSchemeRel (attenuatedSingularFin F n l) m

/-- Definitional expansion of `attenuatedSchemeFin`. -/
theorem attenuatedSchemeFin_def (F : Type*) [Field F] (n l m : ℕ) :
    attenuatedSchemeFin F n l m =
      AssociationScheme.attenuatedSchemeRel (attenuatedSingularFin F n l) m := by rfl

/-- Closed-form Grassmann intersection probability
`p_r = q^((m - r)^2) [m; r]_q [n - m; m - r]_q / [n; m]_q` that a uniformly chosen `m`-subspace of
an `n`-dimensional space over `𝔽_q` meets a fixed `m`-subspace in dimension `r`. -/
noncomputable def grassmannInterProb (q n m r : ℕ) : ℝ :=
  ((q : ℝ) ^ ((m - r) ^ 2) * (qBinom q m r : ℝ) * (qBinom q (n - m) (m - r) : ℝ)) /
    (qBinom q n m : ℝ)

/-- Definitional expansion of `grassmannInterProb`. -/
theorem grassmannInterProb_def (q n m r : ℕ) :
    grassmannInterProb q n m r =
      ((q : ℝ) ^ ((m - r) ^ 2) * (qBinom q m r : ℝ) * (qBinom q (n - m) (m - r) : ℝ)) /
        (qBinom q n m : ℝ) := by rfl

/-- `grassmannInterProb q n m r` is always nonnegative. -/
theorem grassmannInterProb_nonneg (q n m r : ℕ) : 0 ≤ grassmannInterProb q n m r := by
  rw [grassmannInterProb_def]
  exact div_nonneg
    (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg q) _)
      (qBinom_nonneg (Nat.cast_nonneg q) m r))
      (qBinom_nonneg (Nat.cast_nonneg q) (n - m) (m - r)))
    (qBinom_nonneg (Nat.cast_nonneg q) n m)

/-- If `m < r`, then `grassmannInterProb q n m r = 0`. -/
theorem grassmannInterProb_eq_zero_of_lt (q n : ℕ) {m r : ℕ} (hmr : m < r) :
    grassmannInterProb q n m r = 0 := by
  rw [grassmannInterProb_def, qBinom_eq_zero_of_lt _ hmr, mul_zero, zero_mul, zero_div]

/-- If `n < m`, then `grassmannInterProb q n m r = 0`. -/
theorem grassmannInterProb_eq_zero_of_n_lt (q : ℕ) {n m : ℕ} (hnm : n < m) (r : ℕ) :
    grassmannInterProb q n m r = 0 := by
  rw [grassmannInterProb_def, qBinom_eq_zero_of_lt _ hnm, div_zero]

/-- At `r = m` with `2 ≤ q` and `m ≤ n`, `grassmannInterProb q n m m = 1 / [n; m]_q > 0`. -/
theorem grassmannInterProb_self_pos {q n m : ℕ} (hq : 2 ≤ q) (hmn : m ≤ n) :
    0 < grassmannInterProb q n m m := by
  rw [grassmannInterProb_def, Nat.sub_self, sq, Nat.zero_mul, pow_zero, qBinom_self,
    qBinom_zero_right, one_mul, mul_one]
  exact div_pos zero_lt_one (qBinom_pos (by positivity : (0 : ℝ) ≤ q) hmn)

/-- **Uniform Grassmann intersection probability formula**: for any finite-dimensional vector
space `W` over a finite field `F` and any fixed `m`-dimensional subspace
`T : grassmannSubspaces F W m`, the probability under `uniformMeasure` that a uniformly chosen
`m`-subspace `U` satisfies `finrank (U ⊓ T) = r` equals
`grassmannInterProb (Fintype.card F) (finrank F W) m r`. -/
theorem prob_finrank_inf_eq_grassmannInterProb {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {m : ℕ}
    (T : grassmannSubspaces F W m) [Fintype (grassmannSubspaces F W m)]
    [MeasurableSpace (grassmannSubspaces F W m)]
    [DiscreteMeasurableSpace (grassmannSubspaces F W m)] (r : ℕ) :
    (@uniformMeasure (grassmannSubspaces F W m) _ ⟨T⟩ _).real
        {U : grassmannSubspaces F W m | Module.finrank F ↥(U.1 ⊓ T.1) = r} =
      grassmannInterProb (Fintype.card F) (Module.finrank F W) m r := by
  classical
  let G_m := grassmannSubspaces F W m
  let _ : Nonempty G_m := ⟨T⟩
  by_cases hrm : r ≤ m
  · have hcard_tot : Fintype.card G_m = qBinom (Fintype.card F) (Module.finrank F W) m := by
      rw [← Nat.card_eq_fintype_card, Submodule.natCard_finrank_eq m, Nat.card_eq_fintype_card]
    have hcard_ev :
        (Finset.univ.filter (· ∈ {U : G_m | Module.finrank F ↥(U.1 ⊓ T.1) = r})).card =
          qBinom (Fintype.card F) m r *
            qBinom (Fintype.card F) (Module.finrank F W - m) (m - r) *
            Fintype.card F ^ ((m - r) ^ 2) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      let e : {U : G_m // U ∈ {U : G_m | Module.finrank F ↥(U.1 ⊓ T.1) = r}} ≃
          {b : Submodule F W // Module.finrank F b = m ∧ Module.finrank F ↥(b ⊓ T.1) = r} :=
        ⟨fun ⟨U, hU⟩ ↦ ⟨U.1, U.2, hU⟩, fun ⟨b, hbm, hbr⟩ ↦ ⟨⟨b, hbm⟩, hbr⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr e, Submodule.natCard_finrank_eq_and_finrank_inf_eq T.1 hrm,
        T.2, Nat.card_eq_fintype_card, sq]
    rw [uniformMeasure_real_set, hcard_ev, hcard_tot, grassmannInterProb_def]
    simp only [Nat.cast_mul, Nat.cast_pow, qBinom_natCast]; ring
  · have hmr : m < r := Nat.lt_of_not_ge hrm
    have hempty : {U : G_m | Module.finrank F ↥(U.1 ⊓ T.1) = r} = ∅ := by
      ext U; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hle := (Submodule.finrank_mono (inf_le_left : U.1 ⊓ T.1 ≤ U.1)).trans_eq U.2
      omega
    rw [hempty, measureReal_empty, grassmannInterProb_eq_zero_of_lt _ _ hmr]

/-- Averaged fiber entropy denominator `D_{n, l} = ∑ r ∈ Icc 1 m, p_r * H_r` for an attenuated
space of parameters `(n, l, m)` over `F`. -/
noncomputable def attenuatedFiberDenom (F : Type*) [Field F] [Fintype F] (n l m : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 m,
    grassmannInterProb (Fintype.card F) n m r * uniformMatrixRankEntropy F l r

/-- Definitional expansion of `attenuatedFiberDenom`. -/
theorem attenuatedFiberDenom_def (F : Type*) [Field F] [Fintype F] (n l m : ℕ) :
    attenuatedFiberDenom F n l m =
      ∑ r ∈ Finset.Icc 1 m,
        grassmannInterProb (Fintype.card F) n m r * uniformMatrixRankEntropy F l r := by rfl

/-- Boundary specialization at `n = m`: when `1 ≤ m`, the Grassmannian has a single subspace so
`p_m = 1` and `p_r = 0` for `r < m`, giving `attenuatedFiberDenom F m l m = H_m`. -/
theorem attenuatedFiberDenom_self (F : Type*) [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m)
    (l : ℕ) :
    attenuatedFiberDenom F m l m = uniformMatrixRankEntropy F l m := by
  rw [attenuatedFiberDenom_def, Finset.sum_eq_single m]
  · rw [grassmannInterProb_def, Nat.sub_self, sq, Nat.zero_mul, pow_zero, qBinom_self,
      qBinom_zero_right, one_mul, mul_one, div_one, one_mul]
  · intro r hr hrm
    have hlt : 0 < m - r := by have := (Finset.mem_Icc.mp hr).2; omega
    rw [grassmannInterProb_def, Nat.sub_self, qBinom_eq_zero_of_lt _ hlt, mul_zero, zero_div,
      zero_mul]
  · exact fun hm_not ↦ False.elim (hm_not (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩))

end CoordinateModelAndProbabilities

/-! ### 2. Fiberwise Response Entropy and General Lower Bound -/

section FiberEntropyBound

private lemma card_field_ge_two_att (F : Type*) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Nat.succ_le_of_lt Fintype.one_lt_card

private lemma cast_card_field_gt_one_att (F : Type*) [Field F] [Fintype F] :
    (1 : ℝ) < (Fintype.card F : ℝ) := by
  have h2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast card_field_ge_two_att F
  linarith

private lemma cast_card_field_pos_att (F : Type*) [Field F] [Fintype F] :
    (0 : ℝ) < (Fintype.card F : ℝ) :=
  zero_lt_one.trans (cast_card_field_gt_one_att F)

private lemma map_surjective_addMonoidHom_uniformMeasure {G₁ G₂ : Type*}
    [AddCommGroup G₁] [Fintype G₁] [MeasurableSpace G₁] [DiscreteMeasurableSpace G₁]
    [AddCommGroup G₂] [Fintype G₂] [MeasurableSpace G₂]
    (ψ : G₁ →+ G₂) (hψ : Function.Surjective ψ) :
    (uniformMeasure G₁).map ψ = uniformMeasure G₂ := by
  classical
  have hψm : Measurable (ψ : G₁ → G₂) := Measurable.of_discrete
  let sec : G₂ → G₁ := fun y ↦ (hψ y).choose
  have hsec : ∀ y : G₂, ψ (sec y) = y := fun y ↦ (hψ y).choose_spec
  let eTot : G₂ × ψ.ker ≃ G₁ :=
    { toFun := fun p ↦ sec p.1 + p.2.1
      invFun := fun x ↦ (ψ x, ⟨x - sec (ψ x), by
        rw [AddMonoidHom.mem_ker, map_sub, hsec (ψ x), sub_self]⟩)
      left_inv := fun ⟨y, k, hk⟩ ↦ by
        have hy : ψ (sec y + k) = y := by rw [map_add, hsec y, show ψ k = 0 from hk, add_zero]
        ext; · exact hy
        · dsimp only; rw [hy, add_sub_cancel_left]
      right_inv := fun x ↦ add_sub_cancel (sec (ψ x)) x }
  have hcard_tot : Fintype.card G₁ = Fintype.card G₂ * Fintype.card ψ.ker := by
    rw [Fintype.card_congr eTot.symm, Fintype.card_prod]
  have hcard_fib : ∀ y : G₂,
      (Finset.univ.filter (fun x : G₁ ↦ y = ψ x)).card = Fintype.card ψ.ker := fun y ↦ by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      ⟨fun ⟨x, hx⟩ ↦ ⟨x - sec y, by rw [AddMonoidHom.mem_ker, map_sub, ← hx, hsec y, sub_self]⟩,
       fun k ↦ ⟨sec y + k.1, by rw [map_add, hsec y, k.2, add_zero]⟩,
       fun x ↦ Subtype.ext (add_sub_cancel (sec y) x.1),
       fun k ↦ Subtype.ext (add_sub_cancel_left (sec y) k.1)⟩
  rw [uniformMeasure_def, uniformMeasure_def, PMF.toMeasure_map (ψ : G₁ → G₂) _ hψm]
  congr 1; ext y
  rw [PMF.map_apply, PMF.uniformFintype_apply, tsum_fintype]
  have hsum : (∑ x : G₁, if y = ψ x then (PMF.uniformFintype G₁) x else 0) =
      ((Finset.univ.filter (fun x : G₁ ↦ y = ψ x)).card : ℝ≥0∞) * (Fintype.card G₁ : ℝ≥0∞)⁻¹ := by
    simp only [PMF.uniformFintype_apply]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hker_ne0 : (Fintype.card ψ.ker : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hker_top : (Fintype.card ψ.ker : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hG₂_ne0 : (Fintype.card G₂ : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hG₂_top : (Fintype.card G₂ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hsum, hcard_fib y, hcard_tot, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl hG₂_ne0) (Or.inl hG₂_top), mul_comm (Fintype.card G₂ : ℝ≥0∞)⁻¹,
    ← mul_assoc, ENNReal.mul_inv_cancel hker_ne0 hker_top, one_mul]

private lemma surjective_comp_inclusion {F W E : Type*} [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup E] [Module F E] {A U : Submodule F W} (hAU : A ≤ U) :
    Function.Surjective (fun f : U →ₗ[F] E ↦ f.comp (Submodule.inclusion hAU)) := by
  let ι : A →ₗ[F] U := Submodule.inclusion hAU
  let R : Submodule F U := LinearMap.range ι
  let eR : A ≃ₗ[F] R := LinearEquiv.ofBijective ι.rangeRestrict
    ⟨fun _ _ h ↦ Submodule.inclusion_injective hAU (congrArg Subtype.val h),
     LinearMap.surjective_rangeRestrict ι⟩
  obtain ⟨C, hRC⟩ := R.exists_isCompl
  intro g
  refine ⟨g.comp (eR.symm.toLinearMap.comp (R.projectionOnto C hRC)), LinearMap.ext fun a ↦ ?_⟩
  have ha : (eR a : U) = ι a := rfl
  change g (eR.symm (R.projectionOnto C hRC (ι a))) = g a
  rw [← ha, Submodule.projectionOnto_apply_left hRC (eR a), eR.symm_apply_apply]

/-- **Fiberwise landmark response entropy**: for any complement `W` to `E`, any base `m`-subspace
`U` of `W`, and any landmark `s : AttenuatedSubspace E m`, when `X` is chosen uniformly from the
fiber `attenuatedFiber hWE U`, the base-2 Shannon entropy of the relation index `relIndex ... s X`
equals `uniformMatrixRankEntropy F (finrank F E) (finrank F (U ⊓ π(s)))`. -/
theorem fiber_response_entropy_eq {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (U : {U : Submodule F W // Module.finrank F U = m})
    [Fintype (AssociationScheme.attenuatedFiber hWE U)]
    [MeasurableSpace (AssociationScheme.attenuatedFiber hWE U)]
    [DiscreteMeasurableSpace (AssociationScheme.attenuatedFiber hWE U)]
    [MeasurableSpace
      (AssociationScheme.AttenuatedRelIndex
        (Module.finrank F V - Module.finrank F E) (Module.finrank F E) m)]
    [DiscreteMeasurableSpace
      (AssociationScheme.AttenuatedRelIndex
        (Module.finrank F V - Module.finrank F E) (Module.finrank F E) m)]
    (s : AssociationScheme.AttenuatedSubspace E m) :
    shannonEntropyBaseTwo
        (fun X : AssociationScheme.attenuatedFiber hWE U ↦
          AssociationScheme.relIndex (AssociationScheme.attenuatedSchemeRel E m)
            (AssociationScheme.existsUnique_mem_attenuatedSchemeRel E m) s X.1)
        (@uniformMeasure (AssociationScheme.attenuatedFiber hWE U) _
          ⟨(AssociationScheme.attenuatedFiberEquiv hWE U).symm 0⟩ _) =
      uniformMatrixRankEntropy F (Module.finrank F E)
        (Module.finrank F ↥(U.1 ⊓ (AssociationScheme.attenuatedProj hWE s).1)) := by
  classical
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  let F_U := AssociationScheme.attenuatedFiber hWE U
  let _ : Nonempty F_U := ⟨(AssociationScheme.attenuatedFiberEquiv hWE U).symm 0⟩
  let T := AssociationScheme.attenuatedProj hWE s
  let h : T.1 →ₗ[F] E := AssociationScheme.attenuatedSlope hWE s
  let A : Submodule F W := U.1 ⊓ T.1
  let r : ℕ := Module.finrank F A
  let l : ℕ := Module.finrank F E
  let hA : A →ₗ[F] E := h.comp (Submodule.inclusion inf_le_right)
  let res : (U.1 →ₗ[F] E) →+ (A →ₗ[F] E) :=
    ⟨⟨fun f ↦ f.comp (Submodule.inclusion inf_le_left), LinearMap.zero_comp _⟩,
      fun _ _ ↦ LinearMap.add_comp _ _ _⟩
  let rk : F_U → ℕ := fun X ↦
    Module.finrank F (LinearMap.range (res (AssociationScheme.attenuatedFiberEquiv hWE U X) - hA))
  have hrel_val : ∀ X : F_U,
      (AssociationScheme.relIndex (AssociationScheme.attenuatedSchemeRel E m)
          (AssociationScheme.existsUnique_mem_attenuatedSchemeRel E m) s X.1).1 =
        (m - r, rk X) := fun X ↦ by
    let f : U.1 →ₗ[F] E := AssociationScheme.attenuatedFiberEquiv hWE U X
    have hX_eq : X.1 = AssociationScheme.attenuatedGraph hWE U f :=
      (congrArg Subtype.val ((AssociationScheme.attenuatedFiberEquiv hWE U).symm_apply_apply X)
        ).symm.trans (AssociationScheme.attenuatedFiberEquiv_symm_apply hWE U f)
    have hs_eq : s = AssociationScheme.attenuatedGraph hWE T h := by
      have h1 := (AssociationScheme.attenuatedGraphEquiv hWE).symm_apply_apply s
      rw [AssociationScheme.attenuatedGraphEquiv_apply,
        AssociationScheme.attenuatedGraphEquiv_symm_apply] at h1
      exact h1.symm
    rw [AssociationScheme.relIndex_attenuatedSchemeRel_eq_of_isCompl hWE m s X.1,
      (AssociationScheme.mem_attenuatedFiber hWE).mp X.2,
      show T.1 ⊓ U.1 = A from inf_comm T.1 U.1]
    have hinf : Module.finrank F ↥(s.1 ⊓ X.1.1) = r - rk X := by
      rw [inf_comm s.1 X.1.1]; conv_lhs => rw [hX_eq, hs_eq]
      exact AssociationScheme.finrank_inf_attenuatedGraph hWE U T f h
    have hrk_le : rk X ≤ r := by
      have := LinearMap.finrank_range_add_finrank_ker
        (res (AssociationScheme.attenuatedFiberEquiv hWE U X) - hA)
      dsimp only [rk, r]; omega
    rw [hinf]; exact Prod.ext rfl (by omega)
  have hent_rk :
      shannonEntropyBaseTwo
        (fun X : F_U ↦ AssociationScheme.relIndex (AssociationScheme.attenuatedSchemeRel E m)
          (AssociationScheme.existsUnique_mem_attenuatedSchemeRel E m) s X.1)
        (uniformMeasure F_U) = shannonEntropyBaseTwo rk (uniformMeasure F_U) := by
    have h1 := (shannonEntropyBaseTwo_comp_inj (P := uniformMeasure F_U)
      (f := Subtype.val) Subtype.val_injective (Measurable.of_discrete (f := fun X : F_U ↦
        AssociationScheme.relIndex (AssociationScheme.attenuatedSchemeRel E m)
          (AssociationScheme.existsUnique_mem_attenuatedSchemeRel E m) s X.1))).symm
    rw [show (fun ω : F_U ↦
        (AssociationScheme.relIndex (AssociationScheme.attenuatedSchemeRel E m)
          (AssociationScheme.existsUnique_mem_attenuatedSchemeRel E m) s ω.1).1) =
        fun ω : F_U ↦ (m - r, rk ω) from funext hrel_val] at h1
    exact h1.trans (shannonEntropyBaseTwo_comp_inj (P := uniformMeasure F_U)
      (X := rk) (f := fun k : ℕ ↦ (m - r, k)) (fun _ _ hk ↦ (Prod.mk.inj hk).2)
      Measurable.of_discrete)
  change shannonEntropyBaseTwo _ (uniformMeasure F_U) = _
  rw [hent_rk]
  let bA : Module.Basis (Fin r) F A := Module.finBasis F A
  let bE : Module.Basis (Fin l) F E := Module.finBasis F E
  let eMat : (A →ₗ[F] E) ≃ Matrix (Fin l) (Fin r) F := (LinearMap.toMatrix bA bE).toEquiv
  let _ : Fintype (U.1 →ₗ[F] E) :=
    Fintype.ofEquiv F_U (AssociationScheme.attenuatedFiberEquiv hWE U)
  let _ : Fintype (A →ₗ[F] E) := Fintype.ofEquiv (Matrix (Fin l) (Fin r) F) eMat.symm
  let _ : MeasurableSpace (U.1 →ₗ[F] E) := ⊤
  let _ : MeasurableSpace (A →ₗ[F] E) := ⊤
  have : DiscreteMeasurableSpace (U.1 →ₗ[F] E) := ⟨fun _ ↦ trivial⟩
  have : DiscreteMeasurableSpace (A →ₗ[F] E) := ⟨fun _ ↦ trivial⟩
  let Φ : F_U → (A →ₗ[F] E) :=
    (Equiv.subRight hA) ∘ res ∘ (AssociationScheme.attenuatedFiberEquiv hWE U)
  have hmap_Φ : (uniformMeasure F_U).map Φ = uniformMeasure (A →ₗ[F] E) := by
    have hm1 : Measurable (AssociationScheme.attenuatedFiberEquiv hWE U : F_U → (U.1 →ₗ[F] E)) :=
      Measurable.of_discrete
    have hm2 : Measurable (res : (U.1 →ₗ[F] E) → (A →ₗ[F] E)) := Measurable.of_discrete
    have hm3 : Measurable (Equiv.subRight hA : (A →ₗ[F] E) → (A →ₗ[F] E)) :=
      Measurable.of_discrete
    rw [show Φ = (Equiv.subRight hA) ∘ (res ∘ AssociationScheme.attenuatedFiberEquiv hWE U)
        from rfl, ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1,
      map_equiv_uniformMeasure_of_equiv (AssociationScheme.attenuatedFiberEquiv hWE U),
      map_surjective_addMonoidHom_uniformMeasure res (surjective_comp_inclusion inf_le_left),
      map_equiv_uniformMeasure (Equiv.subRight hA)]
  have hent_hom : shannonEntropyBaseTwo rk (uniformMeasure F_U) =
      shannonEntropyBaseTwo (fun φ : A →ₗ[F] E ↦ Module.finrank F (LinearMap.range φ))
        (uniformMeasure (A →ₗ[F] E)) := by
    refine shannonEntropyBaseTwo_congr_map ?_
    rw [show rk = (fun φ : A →ₗ[F] E ↦ Module.finrank F (LinearMap.range φ)) ∘ Φ from rfl,
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap_Φ]
  rw [hent_hom, show (fun φ : A →ₗ[F] E ↦ Module.finrank F (LinearMap.range φ)) =
      fun φ ↦ (eMat φ).rank from funext fun φ ↦ by
    dsimp [eMat]
    rw [Matrix.rank_eq_finrank_range_toLin (LinearMap.toMatrix bA bE φ) bE bA,
      Matrix.toLin_toMatrix]]
  exact shannonEntropyBaseTwo_rank_of_equiv_uniformMeasure eMat

/-- Grassmannian averaging identity: for any fixed `m`-subspace `T` of an `n`-dimensional space
`W` over `F`, the sum of `uniformMatrixRankEntropy F l (finrank (U ⊓ T))` over all
`U ∈ Gr_F(W, m)` equals `[n; m]_q * attenuatedFiberDenom F n l m`. -/
theorem sum_grassmann_uniformMatrixRankEntropy_eq {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {m : ℕ}
    [Fintype (grassmannSubspaces F W m)]
    (T : grassmannSubspaces F W m) (l : ℕ) :
    (∑ U : grassmannSubspaces F W m,
        uniformMatrixRankEntropy F l (Module.finrank F ↥(U.1 ⊓ T.1))) =
      (qBinom (Fintype.card F) (Module.finrank F W) m : ℝ) *
        attenuatedFiberDenom F (Module.finrank F W) l m := by
  classical
  let G_m := grassmannSubspaces F W m
  let _ : Nonempty G_m := ⟨T⟩
  let _ : MeasurableSpace G_m := ⊤
  have : DiscreteMeasurableSpace G_m := ⟨fun _ ↦ trivial⟩
  let n := Module.finrank F W
  let q := Fintype.card F
  have hmn : m ≤ n := T.2 ▸ Submodule.finrank_le T.1
  have hcard_tot : (Fintype.card G_m : ℝ) = (qBinom q n m : ℝ) := by
    rw [← qBinom_natCast]
    exact_mod_cast (Nat.card_eq_fintype_card (α := G_m)).symm.trans
      ((Submodule.natCard_finrank_eq (F := F) (V := W) m).trans
        (by rw [Nat.card_eq_fintype_card]))
  have hpart : (Finset.univ : Finset G_m) =
      (Finset.range (m + 1)).biUnion
        (fun r ↦ Finset.univ.filter (fun U : G_m ↦ Module.finrank F ↥(U.1 ⊓ T.1) = r)) := by
    ext U; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      true_and, true_iff]
    refine ⟨Module.finrank F ↥(U.1 ⊓ T.1), ?_, rfl⟩
    have := (Submodule.finrank_mono (inf_le_left : U.1 ⊓ T.1 ≤ U.1)).trans_eq U.2; omega
  have hdisj : (↑(Finset.range (m + 1)) : Set ℕ).PairwiseDisjoint
      (fun r ↦ Finset.univ.filter (fun U : G_m ↦ Module.finrank F ↥(U.1 ⊓ T.1) = r)) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]
  have hfib_sum : ∀ r ∈ Finset.range (m + 1),
      (∑ U ∈ Finset.univ.filter (fun U : G_m ↦ Module.finrank F ↥(U.1 ⊓ T.1) = r),
          uniformMatrixRankEntropy F l (Module.finrank F ↥(U.1 ⊓ T.1))) =
        (qBinom q n m : ℝ) * (grassmannInterProb q n m r * uniformMatrixRankEntropy F l r) := by
    intro r _
    rw [Finset.sum_congr rfl fun U hU ↦ by rw [(Finset.mem_filter.mp hU).2],
      Finset.sum_const, nsmul_eq_mul]
    have hprob := prob_finrank_inf_eq_grassmannInterProb T r
    rw [uniformMeasure_real_set, hcard_tot] at hprob
    have hqb_pos : 0 < (qBinom q n m : ℝ) := qBinom_pos (Nat.cast_nonneg q) hmn
    have hcard_r :
        ((Finset.univ.filter (fun U : G_m ↦ Module.finrank F ↥(U.1 ⊓ T.1) = r)).card : ℝ) =
          (qBinom q n m : ℝ) * grassmannInterProb q n m r :=
      ((div_eq_iff hqb_pos.ne').mp hprob).trans (mul_comm _ _)
    rw [hcard_r, mul_assoc]
  rw [Finset.sum_congr rfl hfib_sum, ← Finset.mul_sum]
  congr 1
  have hrange_eq : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange_eq, Finset.sum_insert (by simp), uniformMatrixRankEntropy_zero_right, mul_zero,
    zero_add, attenuatedFiberDenom_def]

/-- Whenever `1 ≤ l`, `1 ≤ m`, and `m ≤ n`, the denominator `attenuatedFiberDenom F n l m` is
strictly positive because the `r = m` term satisfies `p_m > 0` and `H_m > 0`. -/
theorem sum_grassmannInterProb_mul_rankEntropy_pos (F : Type*) [Field F] [Fintype F]
    {n l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) (hmn : m ≤ n) :
    0 < ∑ r ∈ Finset.Icc 1 m,
      grassmannInterProb (Fintype.card F) n m r * uniformMatrixRankEntropy F l r := by
  refine lt_of_lt_of_le
    (mul_pos (grassmannInterProb_self_pos (card_field_ge_two_att F) hmn)
      (uniformMatrixRankEntropy_pos F hl hm))
    (Finset.single_le_sum
      (fun r _ ↦ mul_nonneg (grassmannInterProb_nonneg (Fintype.card F) n m r)
        (uniformMatrixRankEntropy_nonneg F l r))
      (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩))

/-- **Fiberwise entropy lower bound for attenuated-space association schemes** (general `(V, E)`
form): if `∑ r ∈ Icc 1 m, p_r * H_r > 0`, then the class dimension of `attenuatedSchemeRel E m` is
at least `m * finrank E * log₂ |F| / ∑ r ∈ Icc 1 m, p_r * H_r`. -/
theorem thm_attenuated_fiber {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (E : Submodule F V) (m : ℕ)
    (hpos : 0 < ∑ r ∈ Finset.Icc 1 m,
      grassmannInterProb (Fintype.card F)
        (Module.finrank F V - Module.finrank F E) m r *
        uniformMatrixRankEntropy F (Module.finrank F E) r) :
    ((m : ℝ) * (Module.finrank F E : ℝ) * Real.logb 2 (Fintype.card F)) /
      (∑ r ∈ Finset.Icc 1 m,
        grassmannInterProb (Fintype.card F)
          (Module.finrank F V - Module.finrank F E) m r *
          uniformMatrixRankEntropy F (Module.finrank F E) r) ≤
      (AssociationScheme.classDim (AssociationScheme.attenuatedSchemeRel E m) : ℝ) := by
  classical
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  let n := Module.finrank F V - Module.finrank F E
  let l := Module.finrank F E
  let q := Fintype.card F
  have hmn : m ≤ n := by
    by_contra hlt
    exact hpos.ne' (Finset.sum_eq_zero fun r _ ↦ by
      rw [grassmannInterProb_eq_zero_of_n_lt q (Nat.lt_of_not_ge hlt) r, zero_mul])
  obtain ⟨W, hEW⟩ := E.exists_isCompl
  have hWE : IsCompl W E := hEW.symm
  have hWdim : Module.finrank F W = n := by
    have := Submodule.finrank_add_eq_of_isCompl hWE; omega
  let Ω_m := AssociationScheme.AttenuatedSubspace E m
  let I_m := AssociationScheme.AttenuatedRelIndex n l m
  let _ : Fintype Ω_m := Fintype.ofFinite Ω_m
  let _ : MeasurableSpace Ω_m := ⊤
  let _ : MeasurableSpace I_m := ⊤
  have : DiscreteMeasurableSpace Ω_m := ⟨fun _ ↦ trivial⟩
  have : DiscreteMeasurableSpace I_m := ⟨fun _ ↦ trivial⟩
  obtain ⟨S, hScard, hSres⟩ :=
    AssociationScheme.exists_finset_card_eq_classDim
      (AssociationScheme.attenuatedSchemeRel_diag E m)
  let G_W := grassmannSubspaces F W m
  let _ : Fintype G_W := Fintype.ofFinite G_W
  have hfib_ineq : ∀ U : G_W, (m : ℝ) * (l : ℝ) * Real.logb 2 q ≤
      ∑ s ∈ S, uniformMatrixRankEntropy F l
        (Module.finrank F ↥(U.1 ⊓ (AssociationScheme.attenuatedProj hWE s).1)) := fun U ↦ by
    let F_U := AssociationScheme.attenuatedFiber hWE U
    let _ : Fintype F_U := Fintype.ofFinite F_U
    let _ : Nonempty F_U := ⟨(AssociationScheme.attenuatedFiberEquiv hWE U).symm 0⟩
    have hcard_FU : Fintype.card F_U = q ^ (m * l) := by
      rw [← Nat.card_eq_fintype_card, AssociationScheme.natCard_attenuatedFiber hWE U,
        Nat.card_eq_fintype_card]
    have hlog_FU : Real.logb 2 (Fintype.card F_U) = (m : ℝ) * (l : ℝ) * Real.logb 2 q := by
      rw [hcard_FU, Nat.cast_pow, Real.logb_pow, Nat.cast_mul, mul_assoc]
    have hcode := fiber_set_uniform_rel_code_entropy_le_of_isClassResolving
      (AssociationScheme.existsUnique_mem_attenuatedSchemeRel E m) F_U hSres
    rw [hlog_FU] at hcode
    exact hcode.trans_eq (Finset.sum_congr rfl fun s _ ↦ fiber_response_entropy_eq hWE U s)
  have hsum_GW := Finset.sum_le_sum (s := (Finset.univ : Finset G_W)) fun U _ ↦ hfib_ineq U
  have hcard_GW : (Fintype.card G_W : ℝ) = (qBinom q n m : ℝ) := by
    rw [← qBinom_natCast]
    exact_mod_cast (Nat.card_eq_fintype_card (α := G_W)).symm.trans
      ((Submodule.natCard_finrank_eq (F := F) (V := W) m).trans
        (by rw [hWdim, Nat.card_eq_fintype_card]))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_GW, Finset.sum_comm] at hsum_GW
  have hinner : ∀ s ∈ S,
      (∑ U : G_W, uniformMatrixRankEntropy F l
          (Module.finrank F ↥(U.1 ⊓ (AssociationScheme.attenuatedProj hWE s).1))) =
        (qBinom q n m : ℝ) * attenuatedFiberDenom F n l m := fun s _ ↦ by
    simpa [G_W, hWdim] using
      sum_grassmann_uniformMatrixRankEntropy_eq (AssociationScheme.attenuatedProj hWE s) l
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hScard] at hsum_GW
  have hqb_pos : 0 < (qBinom q n m : ℝ) := qBinom_pos (Nat.cast_nonneg q) hmn
  have hcancel : (m : ℝ) * (l : ℝ) * Real.logb 2 q ≤
      (AssociationScheme.classDim (AssociationScheme.attenuatedSchemeRel E m) : ℝ) *
        attenuatedFiberDenom F n l m := by nlinarith
  exact (div_le_iff₀ hpos).mpr hcancel

/-- Coordinate `(n, l, m)` form of `thm_attenuated_fiber` on `attenuatedSchemeFin F n l m`. -/
theorem thm_attenuated_fiber_fin (F : Type*) [Field F] [Fintype F] (n l m : ℕ)
    (hpos : 0 < ∑ r ∈ Finset.Icc 1 m,
      grassmannInterProb (Fintype.card F) n m r * uniformMatrixRankEntropy F l r) :
    ((m : ℝ) * (l : ℝ) * Real.logb 2 (Fintype.card F)) /
      (∑ r ∈ Finset.Icc 1 m,
        grassmannInterProb (Fintype.card F) n m r * uniformMatrixRankEntropy F l r) ≤
      (AssociationScheme.classDim (attenuatedSchemeFin F n l m) : ℝ) := by
  have hpos' : 0 < ∑ r ∈ Finset.Icc 1 m,
      grassmannInterProb (Fintype.card F)
        (Module.finrank F ((Fin n → F) × (Fin l → F)) -
          Module.finrank F (attenuatedSingularFin F n l)) m r *
        uniformMatrixRankEntropy F (Module.finrank F (attenuatedSingularFin F n l)) r := by
    rwa [finrank_sub_attenuatedSingularFin, finrank_attenuatedSingularFin]
  have h := thm_attenuated_fiber (attenuatedSingularFin F n l) m hpos'
  conv at h => lhs; rw [finrank_sub_attenuatedSingularFin, finrank_attenuatedSingularFin]
  exact h

/-- Non-degenerate corollary of `thm_attenuated_fiber` when `1 ≤ finrank E`, `1 ≤ m`, and
`m ≤ finrank V - finrank E` (where positivity of the denominator is automatic). -/
theorem thm_attenuated_fiber_of_pos {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (E : Submodule F V) {m : ℕ}
    (hl : 1 ≤ Module.finrank F E) (hm : 1 ≤ m)
    (hmn : m ≤ Module.finrank F V - Module.finrank F E) :
    ((m : ℝ) * (Module.finrank F E : ℝ) * Real.logb 2 (Fintype.card F)) /
      (∑ r ∈ Finset.Icc 1 m,
        grassmannInterProb (Fintype.card F)
          (Module.finrank F V - Module.finrank F E) m r *
          uniformMatrixRankEntropy F (Module.finrank F E) r) ≤
      (AssociationScheme.classDim (AssociationScheme.attenuatedSchemeRel E m) : ℝ) :=
  thm_attenuated_fiber E m (sum_grassmannInterProb_mul_rankEntropy_pos F hl hm hmn)

/-- Non-degenerate coordinate corollary of `thm_attenuated_fiber_fin` when `1 ≤ l`, `1 ≤ m`, and
`m ≤ n`. -/
theorem thm_attenuated_fiber_fin_of_pos (F : Type*) [Field F] [Fintype F] {n l m : ℕ}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((m : ℝ) * (l : ℝ) * Real.logb 2 (Fintype.card F)) /
      (∑ r ∈ Finset.Icc 1 m,
        grassmannInterProb (Fintype.card F) n m r * uniformMatrixRankEntropy F l r) ≤
      (AssociationScheme.classDim (attenuatedSchemeFin F n l m) : ℝ) :=
  thm_attenuated_fiber_fin F n l m (sum_grassmannInterProb_mul_rankEntropy_pos F hl hm hmn)

end FiberEntropyBound

/-! ### 3. Exact Rank-One Class Dimension -/

section RankOneClassDimension

private lemma natCast_qBinom_one_eq_att {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (qBinom q n 1 : ℝ) = ((q : ℝ) ^ n - 1) / ((q : ℝ) - 1) := by
  have hq1 : 1 ≤ q := by omega
  have hqn1 : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
  have hcast : (qBinom q n 1 : ℝ) * ((q : ℝ) - 1) = (q : ℝ) ^ n - 1 := by
    have h := congrArg (Nat.cast (R := ℝ)) (qBinom_one_right_mul_sub_one q n)
    rwa [Nat.cast_mul, qBinom_natCast, Nat.cast_sub hq1, Nat.cast_sub hqn1, Nat.cast_pow,
      Nat.cast_one] at h
  have hqne : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  exact eq_div_of_mul_eq hqne hcast

private lemma finrank_inf_eq_zero_of_ne_one_att {F M : Type*} [Field F] [AddCommGroup M]
    [Module F M] [FiniteDimensional F M] {A B : Submodule F M}
    (hA : Module.finrank F A = 1) (hB : Module.finrank F B = 1) (hne : A ≠ B) :
    Module.finrank F ↥(A ⊓ B) = 0 := by
  have hle : Module.finrank F ↥(A ⊓ B) ≤ 1 := (Submodule.finrank_mono inf_le_left).trans_eq hA
  by_contra h0
  have h1 : Module.finrank F ↥(A ⊓ B) = 1 := by omega
  exact hne ((Submodule.eq_of_le_of_finrank_eq inf_le_left (h1.trans hA.symm)).symm.trans
    (Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans hB.symm)))

/-- In rank `m = 1`, class-resolving sets of `attenuatedSchemeRel E 1` coincide with
class-resolving sets of the 3-class fiber partition relation `fiberPartitionRel (attenuatedProj
hWE)` into diagonal, same-fiber non-diagonal, and different-fiber pairs. -/
theorem isClassResolving_attenuatedSchemeRel_one_iff {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {W E : Submodule F V}
    (hWE : IsCompl W E) (S : Set (AssociationScheme.AttenuatedSubspace E 1)) :
    AssociationScheme.IsClassResolving (AssociationScheme.attenuatedSchemeRel E 1) S ↔
      AssociationScheme.IsClassResolving
        (AssociationScheme.fiberPartitionRel (AssociationScheme.attenuatedProj hWE)) S := by
  rw [AssociationScheme.isClassResolving_iff_relIndex
        (AssociationScheme.existsUnique_mem_attenuatedSchemeRel E 1),
      AssociationScheme.isClassResolving_iff_relIndex
        (AssociationScheme.existsUnique_mem_fiberPartitionRel
          (AssociationScheme.attenuatedProj hWE))]
  refine forall₃_congr fun X Y _ ↦ exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  rw [not_iff_not]
  let idxAtt := AssociationScheme.relIndex (AssociationScheme.attenuatedSchemeRel E 1)
    (AssociationScheme.existsUnique_mem_attenuatedSchemeRel E 1)
  let idxFib := AssociationScheme.relIndex
    (AssociationScheme.fiberPartitionRel (AssociationScheme.attenuatedProj (m := 1) hWE))
    (AssociationScheme.existsUnique_mem_fiberPartitionRel
      (AssociationScheme.attenuatedProj (m := 1) hWE))
  let enc : Fin 3 → ℕ × ℕ := fun i ↦ if i = 0 then (0, 0) else if i = 1 then (0, 1) else (1, 0)
  have henc : Function.Injective enc := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [enc] at h ⊢
  have hchar : ∀ Z : AssociationScheme.AttenuatedSubspace E 1,
      (idxAtt s Z).1 = enc (idxFib s Z) := fun Z ↦ by
    rw [AssociationScheme.relIndex_attenuatedSchemeRel_eq_of_isCompl hWE 1 s Z]
    by_cases hsZ : s = Z
    · subst hsZ
      have hf : idxFib s s = 0 := AssociationScheme.relIndex_unique _
        ((AssociationScheme.mem_fiberPartitionRel_zero _ _).mpr rfl)
      rw [hf, inf_idem, inf_idem, (AssociationScheme.attenuatedProj hWE s).2, s.2.1]; simp [enc]
    · by_cases hproj :
          AssociationScheme.attenuatedProj hWE s = AssociationScheme.attenuatedProj hWE Z
      · have hf : idxFib s Z = 1 := AssociationScheme.relIndex_unique _
          ((AssociationScheme.mem_fiberPartitionRel_one _ _).mpr ⟨hsZ, hproj⟩)
        rw [hf, hproj, inf_idem, (AssociationScheme.attenuatedProj hWE Z).2,
          finrank_inf_eq_zero_of_ne_one_att s.2.1 Z.2.1 (fun h ↦ hsZ (Subtype.ext h))]
        simp [enc]
      · have hf : idxFib s Z = 2 := AssociationScheme.relIndex_unique _
          ((AssociationScheme.mem_fiberPartitionRel_two _ _).mpr hproj)
        rw [hf, finrank_inf_eq_zero_of_ne_one_att (AssociationScheme.attenuatedProj hWE s).2
            (AssociationScheme.attenuatedProj hWE Z).2 (fun h ↦ hproj (Subtype.ext h))]
        simp [enc]
  change idxAtt s X = idxAtt s Y ↔ idxFib s X = idxFib s Y
  rw [Subtype.ext_iff, hchar X, hchar Y, henc.eq_iff]

private lemma classDim_attenuatedSchemeRel_one_eq_fiberPartitionRel
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {W E : Submodule F V} (hWE : IsCompl W E) :
    AssociationScheme.classDim (AssociationScheme.attenuatedSchemeRel E 1) =
      AssociationScheme.classDim
        (AssociationScheme.fiberPartitionRel
          (AssociationScheme.attenuatedProj (m := 1) hWE)) := by
  rw [AssociationScheme.classDim_def, AssociationScheme.classDim_def]
  congr 1; ext k
  exact exists_congr fun S ↦ and_congr_right fun _ ↦
    isClassResolving_attenuatedSchemeRel_one_iff hWE (S : Set _)

/-- In rank `m = 1`, the class dimension of `attenuatedSchemeRel E 1` equals the metric dimension
of the complete multipartite graph whose parts are the projection fibers of `attenuatedProj`. -/
theorem classDim_attenuatedSchemeRel_one_eq_metricDim_completeMultipartiteGraph
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {W E : Submodule F V} (hWE : IsCompl W E) :
    AssociationScheme.classDim (AssociationScheme.attenuatedSchemeRel E 1) =
      (SimpleGraph.completeMultipartiteGraph
        (fun U : {U : Submodule F W // Module.finrank F U = 1} ↦
          {X : AssociationScheme.AttenuatedSubspace E 1 //
            AssociationScheme.attenuatedProj hWE X = U})).metricDim :=
  (classDim_attenuatedSchemeRel_one_eq_fiberPartitionRel hWE).trans
    (AssociationScheme.classDim_fiberPartitionRel_eq_metricDim
      (AssociationScheme.attenuatedProj (m := 1) hWE))

/-- **Exact rank-one class dimension** (general `(V, E)` form): for any finite field `F` and
subspace `E ≤ V` with `1 ≤ finrank V - finrank E` and `1 ≤ finrank E`,
`classDim (attenuatedSchemeRel E 1) = (|F| ^ finrank E - 1) * [finrank V - finrank E; 1]_|F|`. -/
theorem obs_rank_one_subspace {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (E : Submodule F V)
    (hn : 1 ≤ Module.finrank F V - Module.finrank F E) (hl : 1 ≤ Module.finrank F E) :
    AssociationScheme.classDim (AssociationScheme.attenuatedSchemeRel E 1) =
      (Fintype.card F ^ Module.finrank F E - 1) *
        qBinom (Fintype.card F) (Module.finrank F V - Module.finrank F E) 1 := by
  classical
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨W, hEW⟩ := E.exists_isCompl
  have hWE : IsCompl W E := hEW.symm
  let n := Module.finrank F V - Module.finrank F E
  let l := Module.finrank F E
  let q := Fintype.card F
  have hWdim : Module.finrank F W = n := by
    have := Submodule.finrank_add_eq_of_isCompl hWE; omega
  let ι := {U : Submodule F W // Module.finrank F U = 1}
  let Ω_1 := AssociationScheme.AttenuatedSubspace E 1
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype Ω_1 := Fintype.ofFinite Ω_1
  have hcard_ι : Fintype.card ι = qBinom q n 1 := by
    rw [← Nat.card_eq_fintype_card, Submodule.natCard_finrank_eq 1, hWdim,
      Nat.card_eq_fintype_card]
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · change 1 = n at hn1
    have h1 : Fintype.card ι = 1 := by rw [hcard_ι, ← hn1, qBinom_self]
    have hcard_Ω : Fintype.card Ω_1 = q ^ l := by
      rw [← Nat.card_eq_fintype_card, AssociationScheme.natCard_attenuatedSubspace E 1,
        one_mul, Nat.card_eq_fintype_card]
      change q ^ l * qBinom q n 1 = q ^ l; rw [← hn1, qBinom_self, mul_one]
    rw [classDim_attenuatedSchemeRel_one_eq_fiberPartitionRel hWE,
      AssociationScheme.classDim_fiberPartitionRel_of_card_eq_one h1, hcard_Ω]
    change q ^ l - 1 = (q ^ l - 1) * qBinom q n 1; rw [← hn1, qBinom_self, mul_one]
  · have hpart_card : ∀ U : ι,
        Fintype.card {X : Ω_1 // AssociationScheme.attenuatedProj hWE X = U} = q ^ l := fun U ↦ by
      rw [← Nat.card_eq_fintype_card]
      have h1 : Nat.card (AssociationScheme.attenuatedFiber hWE U) = q ^ l := by
        simpa [l, q, Nat.card_eq_fintype_card] using
          AssociationScheme.natCard_attenuatedFiber hWE U
      exact (Nat.card_congr
        (Equiv.subtypeEquivRight fun X ↦ (AssociationScheme.mem_attenuatedFiber hWE).symm)).trans
        h1
    have hpart_ge_two : ∀ U : ι,
        2 ≤ Fintype.card {X : Ω_1 // AssociationScheme.attenuatedProj hWE X = U} := fun U ↦ by
      rw [hpart_card U]
      have hq2 : 2 ≤ q := card_field_ge_two_att F
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ q ^ 1 := Nat.pow_le_pow_left hq2 1
        _ ≤ q ^ l := Nat.pow_le_pow_right (by omega) hl
    rw [classDim_attenuatedSchemeRel_one_eq_metricDim_completeMultipartiteGraph hWE,
      SimpleGraph.metricDim_completeMultipartiteGraph_of_two_le _ hpart_ge_two]
    simp_rw [hpart_card]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_ι, mul_comm]

/-- Real division formula for `obs_rank_one_subspace`. -/
theorem obs_rank_one_subspace_real {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (E : Submodule F V)
    (hn : 1 ≤ Module.finrank F V - Module.finrank F E) (hl : 1 ≤ Module.finrank F E) :
    (AssociationScheme.classDim (AssociationScheme.attenuatedSchemeRel E 1) : ℝ) =
      ((Fintype.card F : ℝ) ^ Module.finrank F E - 1) *
        (((Fintype.card F : ℝ) ^ (Module.finrank F V - Module.finrank F E) - 1) /
          ((Fintype.card F : ℝ) - 1)) := by
  have hql : 1 ≤ Fintype.card F ^ Module.finrank F E := Nat.one_le_pow _ _ Fintype.card_pos
  rw [obs_rank_one_subspace E hn hl, Nat.cast_mul, Nat.cast_sub hql, Nat.cast_pow, Nat.cast_one,
    qBinom_natCast, natCast_qBinom_one_eq_att (card_field_ge_two_att F)]

/-- **Exact rank-one class dimension** (coordinate `ℕ` formula): for any finite field `F` and all
`1 ≤ n`, `1 ≤ l`,
`classDim (attenuatedSchemeFin F n l 1) = (|F| ^ l - 1) * qBinom |F| n 1`. -/
theorem obs_rank_one (F : Type*) [Field F] [Fintype F] {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) :
    AssociationScheme.classDim (attenuatedSchemeFin F n l 1) =
      (Fintype.card F ^ l - 1) * qBinom (Fintype.card F) n 1 := by
  have hn' : 1 ≤ Module.finrank F ((Fin n → F) × (Fin l → F)) -
      Module.finrank F (attenuatedSingularFin F n l) := by rwa [finrank_sub_attenuatedSingularFin]
  have hl' : 1 ≤ Module.finrank F (attenuatedSingularFin F n l) := by
    rwa [finrank_attenuatedSingularFin]
  have h := obs_rank_one_subspace (attenuatedSingularFin F n l) hn' hl'
  conv at h => rhs; rw [finrank_sub_attenuatedSingularFin, finrank_attenuatedSingularFin]
  exact h

/-- **Exact rank-one class dimension** (coordinate `ℝ` division formula): for any finite field `F`
and all `1 ≤ n`, `1 ≤ l`,
`(classDim (attenuatedSchemeFin F n l 1) : ℝ) = (|F| ^ l - 1) * ((|F| ^ n - 1) / (|F| - 1))`. -/
theorem obs_rank_one_real (F : Type*) [Field F] [Fintype F] {n l : ℕ}
    (hn : 1 ≤ n) (hl : 1 ≤ l) :
    (AssociationScheme.classDim (attenuatedSchemeFin F n l 1) : ℝ) =
      ((Fintype.card F : ℝ) ^ l - 1) *
        (((Fintype.card F : ℝ) ^ n - 1) / ((Fintype.card F : ℝ) - 1)) := by
  have hql : 1 ≤ Fintype.card F ^ l := Nat.one_le_pow l _ Fintype.card_pos
  rw [obs_rank_one F hn hl, Nat.cast_mul, Nat.cast_sub hql, Nat.cast_pow, Nat.cast_one,
    qBinom_natCast, natCast_qBinom_one_eq_att (card_field_ge_two_att F)]

end RankOneClassDimension

/-! ### 4. Fixed-Rank Joint Asymptotics -/

section FixedRankAsymptotics

private lemma tendsto_prod_one_sub_inv_pow {Q : ℝ} (hQ : 1 < Q) (k r : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∏ j ∈ Finset.range r, (1 - Q⁻¹ ^ (n - k - j)))
      Filter.atTop (nhds 1) := by
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  induction r with
  | zero => simp
  | succ r ih =>
    simp_rw [Finset.prod_range_succ]
    have hsub : Filter.Tendsto (fun n : ℕ ↦ n - k - r) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + k + r, fun _ hn ↦ by omega⟩
    have hpow : Filter.Tendsto (fun n : ℕ ↦ Q⁻¹ ^ (n - k - r)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hQ0.le)
        (inv_lt_one_of_one_lt₀ hQ)).comp hsub
    simpa [mul_one, sub_zero] using ih.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow)

/-- **Dominant `r = 1` Grassmann intersection probability asymptotic**: for `2 ≤ q` and `1 ≤ m`,
`grassmannInterProb q n m 1 * q ^ n → (q ^ m - 1) ^ 2 / (q - 1)` as `n → ∞`. -/
theorem tendsto_grassmannInterProb_one_mul_pow {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun n : ℕ ↦ grassmannInterProb q n m 1 * (q : ℝ) ^ n)
      Filter.atTop (nhds (((q : ℝ) ^ m - 1) ^ 2 / ((q : ℝ) - 1))) := by
  let Q : ℝ := q
  have hQ1 : 1 < Q := by dsimp only [Q]; exact_mod_cast (show 1 < q by omega)
  have hQ0 : 0 < Q := zero_lt_one.trans hQ1
  let C : ℝ := (Q ^ m - 1) ^ 2 / (Q - 1)
  let P₁ : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.range (m - 1), (1 - Q⁻¹ ^ (n - m - j))
  let P₂ : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.range m, (1 - Q⁻¹ ^ (n - j))
  have hP₁ : Filter.Tendsto P₁ Filter.atTop (nhds 1) :=
    tendsto_prod_one_sub_inv_pow hQ1 m (m - 1)
  have hP₂ : Filter.Tendsto P₂ Filter.atTop (nhds 1) := by
    simpa [P₂] using tendsto_prod_one_sub_inv_pow hQ1 0 m
  have hlim : Filter.Tendsto (fun n : ℕ ↦ C * P₁ n / P₂ n) Filter.atTop (nhds C) := by
    have h0 := ((tendsto_const_nhds (x := C)).mul hP₁).div hP₂ one_ne_zero
    rwa [mul_one, div_one] at h0
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * m)] with n hn2m
  have hmn : m ≤ n := by omega
  have hmn1 : m - 1 ≤ n - m := by omega
  let D : ℕ → ℝ := fun r ↦ ∏ j ∈ Finset.range r, (1 - Q⁻¹ ^ (j + 1))
  have hDm_eq : D m = D (m - 1) * (1 - Q⁻¹ ^ m) := by
    have hm_succ : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_succ]
    dsimp only [D]; rw [Finset.prod_range_succ, ← hm_succ]
  have hDm1_ne : D (m - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr
      (pow_lt_one₀ (inv_nonneg.mpr hQ0.le) (inv_lt_one_of_one_lt₀ hQ1) (Nat.succ_ne_zero j)).ne'
  have h1mQ_ne : 1 - Q⁻¹ ^ m ≠ 0 := sub_ne_zero.mpr
    (pow_lt_one₀ (inv_nonneg.mpr hQ0.le) (inv_lt_one_of_one_lt₀ hQ1) (by omega : m ≠ 0)).ne'
  have hP₂_ne : P₂ n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr
    (pow_lt_one₀ (inv_nonneg.mpr hQ0.le) (inv_lt_one_of_one_lt₀ hQ1)
      (by have := Finset.mem_range.mp hj; omega : n - j ≠ 0)).ne'
  have hexp : (m - 1) ^ 2 + (m - 1) * (n - m - (m - 1)) + n = m * (n - m) + m := by
    let k := m - 1; let d := n - m
    have hm_k : m = k + 1 := by omega
    have hn_eq : n = d + (k + 1) := by omega
    calc (m - 1) ^ 2 + (m - 1) * (n - m - (m - 1)) + n
        = k ^ 2 + k * (d - k) + (d + (k + 1)) := by rw [← hn_eq]
      _ = k * (k + (d - k)) + d + k + 1 := by ring
      _ = (k + 1) * d + (k + 1) := by rw [Nat.add_sub_of_le hmn1]; ring
      _ = m * (n - m) + m := by rw [← hm_k]
  have hQm_mul : Q ^ m * (1 - Q⁻¹ ^ m) = Q ^ m - 1 := by
    rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hQ0.ne', one_pow]
  have hQm1_ne : Q - 1 ≠ 0 := sub_ne_zero.mpr hQ1.ne'
  have hpow_ne : Q ^ (m * (n - m)) ≠ 0 := pow_ne_zero _ hQ0.ne'
  rw [grassmannInterProb_def, natCast_qBinom_one_eq_att hq m,
    qBinom_eq_pow_mul_prod_div_prod hQ1 hmn1, qBinom_eq_pow_mul_prod_div_prod hQ1 hmn]
  change C * P₁ n / P₂ n =
    (Q ^ ((m - 1) ^ 2) * ((Q ^ m - 1) / (Q - 1)) *
      (Q ^ ((m - 1) * (n - m - (m - 1))) * P₁ n / D (m - 1))) /
      (Q ^ (m * (n - m)) * P₂ n / D m) * Q ^ n
  rw [hDm_eq]
  have hnum_pow : Q ^ ((m - 1) ^ 2) * Q ^ ((m - 1) * (n - m - (m - 1))) * Q ^ n =
      Q ^ (m * (n - m)) * Q ^ m := by rw [← pow_add, ← pow_add, hexp, pow_add]
  dsimp only [C]; field_simp; simp only [one_div]
  calc (Q ^ m - 1) ^ 2 * P₁ n * Q ^ (m * (n - m))
      = (Q ^ m - 1) * P₁ n * (Q ^ (m * (n - m)) * Q ^ m) * (1 - Q⁻¹ ^ m) := by
          rw [sq, ← hQm_mul]; ring
    _ = (Q ^ m - 1) * P₁ n * Q ^ ((m - 1) ^ 2) *
          Q ^ ((m - 1) * (n - m - (m - 1))) * (1 - Q⁻¹ ^ m) * Q ^ n := by rw [← hnum_pow]; ring

/-- **Union bound on higher Grassmann intersection strata `r ≥ 2`**: over any finite field `F`
(`q = |F|`), for all `n, m : ℕ`,
`∑ r ∈ Icc 2 m, grassmannInterProb q n m r ≤ [m; 2]_q * [n - 2; m - 2]_q / [n; m]_q`. -/
theorem sum_grassmannInterProb_Icc_two_le (F : Type*) [Field F] [Fintype F] (n m : ℕ) :
    (∑ r ∈ Finset.Icc 2 m, grassmannInterProb (Fintype.card F) n m r) ≤
      (qBinom (Fintype.card F) m 2 : ℝ) *
        (qBinom (Fintype.card F) (n - 2) (m - 2) : ℝ) /
        (qBinom (Fintype.card F) n m : ℝ) := by
  let q := Fintype.card F
  by_cases hm2 : 2 ≤ m
  · by_cases hmn : m ≤ n
    · classical
      let W := Fin n → F
      have hWdim : Module.finrank F W = n := Module.finrank_fin_fun F
      obtain ⟨T₀, _, hT₀⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F W)
        (h := m) (by rw [finrank_top, hWdim]; exact hmn)
      let T : grassmannSubspaces F W m := ⟨T₀, hT₀⟩
      let G_m := grassmannSubspaces F W m
      let _ : Fintype G_m := Fintype.ofFinite G_m
      let _ : Nonempty G_m := ⟨T⟩
      let _ : MeasurableSpace G_m := ⊤
      have : DiscreteMeasurableSpace G_m := ⟨fun _ ↦ trivial⟩
      let P : Measure G_m := uniformMeasure G_m
      have hsum_prob : (∑ r ∈ Finset.Icc 2 m, grassmannInterProb q n m r) =
          P.real {U : G_m | 2 ≤ Module.finrank F ↥(U.1 ⊓ T.1)} := by
        have hbiU : {U : G_m | 2 ≤ Module.finrank F ↥(U.1 ⊓ T.1)} =
            ⋃ r ∈ Finset.Icc 2 m, {U : G_m | Module.finrank F ↥(U.1 ⊓ T.1) = r} := by
          ext U; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
          exact ⟨fun h2 ↦ ⟨_, ⟨h2, (Submodule.finrank_mono inf_le_left).trans_eq U.2⟩, rfl⟩,
            fun ⟨_, ⟨hr2, _⟩, hUr⟩ ↦ hUr ▸ hr2⟩
        have hdisj : (↑(Finset.Icc 2 m) : Set ℕ).PairwiseDisjoint
            (fun r ↦ {U : G_m | Module.finrank F ↥(U.1 ⊓ T.1) = r}) :=
          fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
        rw [hbiU, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hp := prob_finrank_inf_eq_grassmannInterProb T r; rw [hWdim] at hp; exact hp.symm
      let M_T := {M : Submodule F W // M ≤ T.1 ∧ Module.finrank F M = 2}
      let _ : Fintype M_T := Fintype.ofFinite M_T
      have hsub : {U : G_m | 2 ≤ Module.finrank F ↥(U.1 ⊓ T.1)} ⊆
          ⋃ M ∈ (Finset.univ : Finset M_T), {U : G_m | M.1 ≤ U.1} := fun U hU ↦ by
        obtain ⟨M, hMinf, hMdim⟩ := Submodule.exists_le_and_finrank_eq (U.1 ⊓ T.1) (h := 2) hU
        exact Set.mem_iUnion₂.mpr
          ⟨⟨M, hMinf.trans inf_le_right, hMdim⟩, Finset.mem_univ _, hMinf.trans inf_le_left⟩
      have hcard_tot : Fintype.card G_m = qBinom q n m := by
        rw [← Nat.card_eq_fintype_card, Submodule.natCard_finrank_eq m, hWdim,
          Nat.card_eq_fintype_card]
      have hcard_MT : Fintype.card M_T = qBinom q m 2 := by
        rw [← Nat.card_eq_fintype_card, Submodule.natCard_le_and_finrank_eq T.1 2, T.2,
          Nat.card_eq_fintype_card]
      have hprob_M : ∀ M ∈ (Finset.univ : Finset M_T), P.real {U : G_m | M.1 ≤ U.1} =
          (qBinom q (n - 2) (m - 2) : ℝ) / (qBinom q n m : ℝ) := fun M _ ↦ by
        have hcard_ev :
            (Finset.univ.filter (· ∈ {U : G_m | M.1 ≤ U.1})).card = qBinom q (n - 2) (m - 2) := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          let e : {U : G_m // U ∈ {U : G_m | M.1 ≤ U.1}} ≃
              {b : Submodule F W // M.1 ≤ b ∧ b ≤ (⊤ : Submodule F W) ∧
                Module.finrank F b = Module.finrank F M.1 + (m - 2)} :=
            ⟨fun ⟨U, hMU⟩ ↦ ⟨U.1, hMU, le_top, by rw [U.2, M.2.2]; omega⟩,
             fun ⟨b, hMb, _, hb⟩ ↦ ⟨⟨b, by rw [hb, M.2.2]; omega⟩, hMb⟩,
             fun _ ↦ rfl, fun _ ↦ rfl⟩
          rw [Nat.card_congr e,
            Submodule.natCard_le_and_le_and_finrank_eq (le_top : M.1 ≤ ⊤) (m - 2),
            finrank_top, hWdim, M.2.2, Nat.card_eq_fintype_card]
        rw [uniformMeasure_real_set, hcard_ev, hcard_tot, qBinom_natCast, qBinom_natCast]
      rw [hsum_prob]
      calc P.real {U : G_m | 2 ≤ Module.finrank F ↥(U.1 ⊓ T.1)}
          ≤ P.real (⋃ M ∈ (Finset.univ : Finset M_T), {U : G_m | M.1 ≤ U.1}) :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ M ∈ (Finset.univ : Finset M_T), P.real {U : G_m | M.1 ≤ U.1} :=
            measureReal_biUnion_finset_le Finset.univ (fun M : M_T ↦ {U : G_m | M.1 ≤ U.1})
        _ = (qBinom q m 2 : ℝ) * (qBinom q (n - 2) (m - 2) : ℝ) / (qBinom q n m : ℝ) := by
            rw [Finset.sum_congr rfl hprob_M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              hcard_MT, qBinom_natCast, mul_div_assoc]
    · have hnm : n < m := Nat.lt_of_not_ge hmn
      rw [Finset.sum_eq_zero fun r _ ↦ grassmannInterProb_eq_zero_of_n_lt q hnm r,
        qBinom_eq_zero_of_lt _ hnm, div_zero]
  · have hm_lt : m < 2 := Nat.lt_of_not_ge hm2
    rw [Finset.Icc_eq_empty_of_lt hm_lt, Finset.sum_empty, qBinom_eq_zero_of_lt _ hm_lt,
      zero_mul, zero_div]

/-- Explicit `O_{q, m}(q ^ (-2n))` upper bound on `∑ r ∈ Icc 2 m, grassmannInterProb q n m r`
valid for all `n, m : ℕ`. -/
theorem sum_grassmannInterProb_Icc_two_le_pow (F : Type*) [Field F] [Fintype F] (n m : ℕ) :
    (∑ r ∈ Finset.Icc 2 m, grassmannInterProb (Fintype.card F) n m r) ≤
      ((qBinom (Fintype.card F) m 2 : ℝ) * qBinomConst (Fintype.card F : ℝ) *
        (Fintype.card F : ℝ) ^ (2 * m)) *
        ((Fintype.card F : ℝ) ^ (2 * n))⁻¹ := by
  let Q : ℝ := Fintype.card F
  have hQ0 : 0 < Q := cast_card_field_pos_att F
  have hC_pos : 0 < qBinomConst Q := qBinomConst_pos (cast_card_field_gt_one_att F)
  have hqb_m2_nonneg : 0 ≤ (qBinom (Fintype.card F) m 2 : ℝ) := qBinom_nonneg hQ0.le m 2
  have hrhs_nonneg :
      0 ≤ ((qBinom (Fintype.card F) m 2 : ℝ) * qBinomConst Q * Q ^ (2 * m)) *
        (Q ^ (2 * n))⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg hqb_m2_nonneg hC_pos.le) (pow_nonneg hQ0.le _))
      (inv_nonneg.mpr (pow_nonneg hQ0.le _))
  by_cases hm2 : 2 ≤ m
  · by_cases hmn : m ≤ n
    · have hm2n2 : m - 2 ≤ n - 2 := by omega
      have hup := natCast_qBinom_le_qBinomConst_mul_pow (card_field_ge_two_att F) hm2n2
      rw [qBinom_natCast, show n - 2 - (m - 2) = n - m by omega] at hup
      have hlo := natCast_pow_mul_sub_le_qBinom (card_field_ge_two_att F) hmn
      rw [qBinom_natCast] at hlo
      have hpow_pos : 0 < Q ^ (m * (n - m)) := pow_pos hQ0 _
      have hrat_le :
          (qBinom (Fintype.card F) (n - 2) (m - 2) : ℝ) / (qBinom (Fintype.card F) n m : ℝ) ≤
            (qBinomConst Q * Q ^ ((m - 2) * (n - m))) / Q ^ (m * (n - m)) :=
        (div_le_div_of_nonneg_right hup (hpow_pos.trans_le hlo).le).trans
          (div_le_div_of_nonneg_left (mul_nonneg hC_pos.le (pow_nonneg hQ0.le _)) hpow_pos hlo)
      have hexp : (m - 2) * (n - m) + 2 * n = 2 * m + m * (n - m) := by
        have hm_eq : m = (m - 2) + 2 := by omega
        have hn_eq : n = (n - m) + m := by omega
        calc (m - 2) * (n - m) + 2 * n
            = (m - 2) * (n - m) + 2 * ((n - m) + m) := by rw [← hn_eq]
          _ = ((m - 2) + 2) * (n - m) + 2 * m := by ring
          _ = 2 * m + m * (n - m) := by rw [← hm_eq]; ring
      have hpow_rat :
          (qBinomConst Q * Q ^ ((m - 2) * (n - m))) / Q ^ (m * (n - m)) =
            qBinomConst Q * Q ^ (2 * m) * (Q ^ (2 * n))⁻¹ := by
        have h1 : Q ^ (m * (n - m)) ≠ 0 := hpow_pos.ne'
        have h2 : Q ^ (2 * n) ≠ 0 := (pow_pos hQ0 (2 * n)).ne'
        field_simp; rw [← pow_add, hexp, pow_add, mul_comm]
      refine (sum_grassmannInterProb_Icc_two_le F n m).trans ?_
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hrat_le hqb_m2_nonneg).trans_eq (by rw [hpow_rat]; ring)
    · rw [Finset.sum_eq_zero fun r _ ↦
        grassmannInterProb_eq_zero_of_n_lt _ (Nat.lt_of_not_ge hmn) r]
      exact hrhs_nonneg
  · rw [Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge hm2), Finset.sum_empty]
    exact hrhs_nonneg

/-- Asymptotic `O_{q, m}(q ^ (-2n))` bound on `∑ r ∈ Icc 2 m, grassmannInterProb q n m r`. -/
theorem sum_grassmannInterProb_Icc_two_isBigO (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    (fun n : ℕ ↦ ∑ r ∈ Finset.Icc 2 m, grassmannInterProb (Fintype.card F) n m r)
      =O[Filter.atTop]
      (fun n : ℕ ↦ (Fintype.card F : ℝ) ^ (-(2 * (n : ℤ)))) := by
  let Q : ℝ := Fintype.card F
  refine IsBigO.of_bound
    ((qBinom (Fintype.card F) m 2 : ℝ) * qBinomConst Q * Q ^ (2 * m))
    (Filter.Eventually.of_forall fun n ↦ ?_)
  have hnonneg : 0 ≤ ∑ r ∈ Finset.Icc 2 m, grassmannInterProb (Fintype.card F) n m r :=
    Finset.sum_nonneg fun r _ ↦ grassmannInterProb_nonneg _ n m r
  have hzpow : Q ^ (-(2 * (n : ℤ))) = (Q ^ (2 * n))⁻¹ := by
    rw [show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [Real.norm_of_nonneg hnonneg, hzpow,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (cast_card_field_pos_att F).le _))]
  exact sum_grassmannInterProb_Icc_two_le_pow F n m

/-- **Joint asymptotic limit of the averaged fiber entropy `attenuatedFiberDenom`**: for any
finite field `F` (`q = |F|`) and fixed `m ≥ 1`,
`D_{n, l} / (l * q ^ (-(n + l)) * log₂ q) → (q ^ m - 1) ^ 2 / (q - 1)` along
`Filter.atTop ×ˢ Filter.atTop`. -/
theorem tendsto_attenuatedFiberDenom_div (F : Type*) [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun nl : ℕ × ℕ ↦
        attenuatedFiberDenom F nl.1 nl.2 m /
          ((nl.2 : ℝ) * (Fintype.card F : ℝ) ^ (-((nl.1 + nl.2 : ℕ) : ℤ)) *
            Real.logb 2 (Fintype.card F)))
      (Filter.atTop ×ˢ Filter.atTop)
      (nhds (((Fintype.card F : ℝ) ^ m - 1) ^ 2 / ((Fintype.card F : ℝ) - 1))) := by
  let Q : ℝ := Fintype.card F
  have hQ0 : 0 < Q := cast_card_field_pos_att F
  have hlogQ : 0 < Real.logb 2 Q := Real.logb_pos one_lt_two (cast_card_field_gt_one_att F)
  let C : ℝ := (Q ^ m - 1) ^ 2 / (Q - 1)
  let den : ℕ × ℕ → ℝ := fun nl ↦
    (nl.2 : ℝ) * Q ^ (-((nl.1 + nl.2 : ℕ) : ℤ)) * Real.logb 2 Q
  let term₁ : ℕ × ℕ → ℝ := fun nl ↦
    (grassmannInterProb (Fintype.card F) nl.1 m 1 * uniformMatrixRankEntropy F nl.2 1) / den nl
  let term₂ : ℕ × ℕ → ℝ := fun nl ↦
    (∑ r ∈ Finset.Icc 2 m,
      grassmannInterProb (Fintype.card F) nl.1 m r * uniformMatrixRankEntropy F nl.2 r) / den nl
  have hsplit : ∀ nl : ℕ × ℕ,
      attenuatedFiberDenom F nl.1 nl.2 m / den nl = term₁ nl + term₂ nl := fun nl ↦ by
    have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [attenuatedFiberDenom_def, hIcc, Finset.sum_insert (by simp), add_div]
  have hterm₁ : Filter.Tendsto term₁ (Filter.atTop ×ˢ Filter.atTop) (nhds C) := by
    have hp1 : Filter.Tendsto
        (fun nl : ℕ × ℕ ↦ grassmannInterProb (Fintype.card F) nl.1 m 1 * Q ^ nl.1)
        (Filter.atTop ×ˢ Filter.atTop) (nhds C) :=
      (tendsto_grassmannInterProb_one_mul_pow (card_field_ge_two_att F) hm).comp tendsto_fst
    have hH1 : Filter.Tendsto
        (fun nl : ℕ × ℕ ↦ uniformMatrixRankEntropy F nl.2 1 /
          ((nl.2 : ℝ) * Q ^ (-(nl.2 : ℤ)) * Real.logb 2 Q))
        (Filter.atTop ×ˢ Filter.atTop) (nhds 1) :=
      (tendsto_uniformMatrixRankEntropy_one_right_div F).comp Filter.tendsto_snd
    have hprod : Filter.Tendsto
        (fun nl : ℕ × ℕ ↦ (grassmannInterProb (Fintype.card F) nl.1 m 1 * Q ^ nl.1) *
          (uniformMatrixRankEntropy F nl.2 1 /
            ((nl.2 : ℝ) * Q ^ (-(nl.2 : ℤ)) * Real.logb 2 Q)))
        (Filter.atTop ×ˢ Filter.atTop) (nhds C) := by simpa [mul_one] using hp1.mul hH1
    refine hprod.congr' ?_
    filter_upwards [Filter.tendsto_snd.eventually (Filter.eventually_ge_atTop 1)] with nl hnl2
    dsimp only [term₁, den]
    rw [show Q ^ (-((nl.1 + nl.2 : ℕ) : ℤ)) = (Q ^ nl.1)⁻¹ * Q ^ (-(nl.2 : ℤ)) by
      rw [Nat.cast_add, neg_add, zpow_add₀ hQ0.ne', zpow_neg, zpow_natCast]]
    have hl_ne : (nl.2 : ℝ) ≠ 0 := by exact_mod_cast (show nl.2 ≠ 0 by omega)
    have hQn_ne : Q ^ nl.1 ≠ 0 := pow_ne_zero _ hQ0.ne'
    have hQl_ne : Q ^ (-(nl.2 : ℤ)) ≠ 0 := (zpow_pos hQ0 _).ne'
    have hlog_ne : Real.logb 2 Q ≠ 0 := hlogQ.ne'
    field_simp
  have hterm₂ : Filter.Tendsto term₂ (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
    obtain ⟨C_H, hCH_pos, L₀, hCH_bound⟩ := exists_uniformMatrixRankEntropy_le_of_le F m
    let K_p : ℝ := (qBinom (Fintype.card F) m 2 : ℝ) * qBinomConst Q * Q ^ (2 * m)
    let ub : ℕ × ℕ → ℝ := fun nl ↦ (K_p * C_H) * (Q⁻¹) ^ nl.1
    have hub_lim : Filter.Tendsto ub (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
      have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hQ0.le)
        (inv_lt_one_of_one_lt₀ (cast_card_field_gt_one_att F))
      have h1d : Filter.Tendsto (fun n : ℕ ↦ (K_p * C_H) * (Q⁻¹) ^ n) Filter.atTop (nhds 0) := by
        simpa [mul_zero] using (tendsto_const_nhds (x := K_p * C_H)).mul hpow0
      exact h1d.comp Filter.tendsto_fst
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim ?_ ?_
    · exact Filter.Eventually.of_forall fun nl ↦ div_nonneg
        (Finset.sum_nonneg fun r _ ↦ mul_nonneg (grassmannInterProb_nonneg _ nl.1 m r)
          (uniformMatrixRankEntropy_nonneg F nl.2 r))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hQ0.le _)) hlogQ.le)
    · filter_upwards [Filter.tendsto_snd.eventually (Filter.eventually_ge_atTop (max L₀ 1))]
        with nl hnl2
      have hL₀ : L₀ ≤ nl.2 := (le_max_left L₀ 1).trans hnl2
      have hl1 : 1 ≤ nl.2 := (le_max_right L₀ 1).trans hnl2
      let B_l : ℝ := (nl.2 : ℝ) * Q ^ (-(nl.2 : ℤ)) * Real.logb 2 Q
      have hBl_pos : 0 < B_l := mul_pos (mul_pos (by exact_mod_cast hl1) (zpow_pos hQ0 _)) hlogQ
      have hden_pos : 0 < den nl :=
        mul_pos (mul_pos (by exact_mod_cast hl1) (zpow_pos hQ0 _)) hlogQ
      have hnum_le :
          (∑ r ∈ Finset.Icc 2 m,
              grassmannInterProb (Fintype.card F) nl.1 m r * uniformMatrixRankEntropy F nl.2 r) ≤
            (∑ r ∈ Finset.Icc 2 m, grassmannInterProb (Fintype.card F) nl.1 m r) *
              (C_H * B_l) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun r hr ↦ ?_
        rcases Finset.mem_Icc.mp hr with ⟨hr2, hrm⟩
        have hHr : uniformMatrixRankEntropy F nl.2 r ≤ C_H * B_l := by
          have := hCH_bound nl.2 hL₀ r (by omega) hrm; dsimp only [B_l]; linarith
        exact mul_le_mul_of_nonneg_left hHr (grassmannInterProb_nonneg _ nl.1 m r)
      have htot_le :
          (∑ r ∈ Finset.Icc 2 m,
              grassmannInterProb (Fintype.card F) nl.1 m r * uniformMatrixRankEntropy F nl.2 r) ≤
            (K_p * (Q ^ (2 * nl.1))⁻¹) * (C_H * B_l) :=
        hnum_le.trans (mul_le_mul_of_nonneg_right
          (sum_grassmannInterProb_Icc_two_le_pow F nl.1 m) (mul_nonneg hCH_pos.le hBl_pos.le))
      refine (div_le_div_of_nonneg_right htot_le hden_pos.le).trans_eq ?_
      rw [show den nl = (Q ^ nl.1)⁻¹ * B_l by
        dsimp only [den, B_l]
        rw [Nat.cast_add, neg_add, zpow_add₀ hQ0.ne', zpow_neg, zpow_natCast]; ring]
      dsimp only [ub]
      rw [inv_pow, show 2 * nl.1 = nl.1 + nl.1 by omega, pow_add]
      have hBl_ne : B_l ≠ 0 := hBl_pos.ne'
      have hQn_ne : Q ^ nl.1 ≠ 0 := pow_ne_zero _ hQ0.ne'
      field_simp
  have hadd : Filter.Tendsto (fun nl ↦ term₁ nl + term₂ nl)
      (Filter.atTop ×ˢ Filter.atTop) (nhds C) := by simpa [add_zero] using hterm₁.add hterm₂
  exact hadd.congr' (Filter.Eventually.of_forall fun nl ↦ (hsplit nl).symm)

/-- **Asymptotic class-dimension lower bound for attenuated spaces along `atTop ×ˢ atTop`**: for
any finite field `F` (`q = |F|`) and fixed `m ≥ 1`, as `(n, l) → (∞, ∞)`,
`classDim (attenuatedSchemeFin F n l m) ≥ (m (q - 1) / (q ^ m - 1) ^ 2 + o(1)) q ^ (n + l)`. -/
theorem attenuated_classDim_lower_asymptotic (F : Type*) [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ o : ℕ × ℕ → ℝ,
      Filter.Tendsto o (Filter.atTop ×ˢ Filter.atTop) (nhds 0) ∧
      ∀ᶠ nl in Filter.atTop ×ˢ Filter.atTop,
        ((m : ℝ) * ((Fintype.card F : ℝ) - 1) / ((Fintype.card F : ℝ) ^ m - 1) ^ 2 + o nl) *
          (Fintype.card F : ℝ) ^ (nl.1 + nl.2) ≤
          (AssociationScheme.classDim (attenuatedSchemeFin F nl.1 nl.2 m) : ℝ) := by
  let Q : ℝ := Fintype.card F
  have hQ1 : 1 < Q := cast_card_field_gt_one_att F
  have hQ0 : 0 < Q := cast_card_field_pos_att F
  have hlogQ : 0 < Real.logb 2 Q := Real.logb_pos one_lt_two hQ1
  let C : ℝ := (Q ^ m - 1) ^ 2 / (Q - 1)
  have hC_pos : 0 < C :=
    div_pos (sq_pos_of_pos (sub_pos.mpr (one_lt_pow₀ hQ1 (by omega)))) (sub_pos.mpr hQ1)
  let c₀ : ℝ := (m : ℝ) * (Q - 1) / (Q ^ m - 1) ^ 2
  let normD : ℕ × ℕ → ℝ := fun nl ↦
    attenuatedFiberDenom F nl.1 nl.2 m /
      ((nl.2 : ℝ) * Q ^ (-((nl.1 + nl.2 : ℕ) : ℤ)) * Real.logb 2 Q)
  have hnormD : Filter.Tendsto normD (Filter.atTop ×ˢ Filter.atTop) (nhds C) :=
    tendsto_attenuatedFiberDenom_div F hm
  let o : ℕ × ℕ → ℝ := fun nl ↦ (m : ℝ) / normD nl - c₀
  refine ⟨o, ?_, ?_⟩
  · have hdiv := (tendsto_const_nhds (x := (m : ℝ))).div hnormD hC_pos.ne'
    rw [show (m : ℝ) / C = c₀ by dsimp only [C, c₀]; field_simp] at hdiv
    have hsub := hdiv.sub (tendsto_const_nhds (x := c₀))
    rwa [sub_self] at hsub
  · filter_upwards [Filter.tendsto_fst.eventually (Filter.eventually_ge_atTop m),
      Filter.tendsto_snd.eventually (Filter.eventually_ge_atTop 1)] with nl hnl1 hnl2
    have hpos_D : 0 < attenuatedFiberDenom F nl.1 nl.2 m :=
      sum_grassmannInterProb_mul_rankEntropy_pos F hnl2 hm hnl1
    have hfib := thm_attenuated_fiber_fin F nl.1 nl.2 m hpos_D
    rw [← attenuatedFiberDenom_def] at hfib
    refine (le_of_eq ?_).trans hfib
    dsimp only [c₀, o, normD]; rw [zpow_neg, zpow_natCast]
    have hl_ne : (nl.2 : ℝ) ≠ 0 := by exact_mod_cast (show nl.2 ≠ 0 by omega)
    have hD_ne : attenuatedFiberDenom F nl.1 nl.2 m ≠ 0 := hpos_D.ne'
    have hQnl_ne : Q ^ (nl.1 + nl.2) ≠ 0 := pow_ne_zero _ hQ0.ne'
    have hlog_ne : Real.logb 2 Q ≠ 0 := hlogQ.ne'
    field_simp; ring

/-- General `(V, E)` Guo--Li--Wang incidence-rank upper bound on the class dimension of
`attenuatedSchemeRel E m` in terms of `Fintype.card F`. -/
theorem attenuated_classDim_subspace_le {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (E : Submodule F V) (m : ℕ) :
    AssociationScheme.classDim (AssociationScheme.attenuatedSchemeRel E m) ≤
      Fintype.card F ^ Module.finrank F E *
        qBinom (Fintype.card F) (Module.finrank F V - Module.finrank F E) 1 := by
  simpa only [Nat.card_eq_fintype_card] using
    AssociationScheme.classDim_attenuatedSchemeRel_le E m

/-- Coordinate Guo--Li--Wang incidence-rank upper bound on the class dimension of
`attenuatedSchemeFin F n l m`:
`classDim (attenuatedSchemeFin F n l m) ≤ |F| ^ l * qBinom |F| n 1`. -/
theorem attenuated_classDim_le (F : Type*) [Field F] [Fintype F] (n l m : ℕ) :
    AssociationScheme.classDim (attenuatedSchemeFin F n l m) ≤
      Fintype.card F ^ l * qBinom (Fintype.card F) n 1 := by
  have h := attenuated_classDim_subspace_le (attenuatedSingularFin F n l) m
  conv at h => rhs; rw [finrank_sub_attenuatedSingularFin, finrank_attenuatedSingularFin]
  exact h

/-- **Tight joint asymptotic order `Θ_{q, m}(q ^ (n + l))` for attenuated-space class dimension**:
for any finite field `F` (`q = |F|`) and fixed `m ≥ 1`,
`classDim (attenuatedSchemeFin F n l m) = Θ(q ^ (n + l))` along `Filter.atTop ×ˢ Filter.atTop`. -/
theorem attenuated_classDim_isTheta (F : Type*) [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m) :
    (fun nl : ℕ × ℕ ↦
        (AssociationScheme.classDim (attenuatedSchemeFin F nl.1 nl.2 m) : ℝ))
      =Θ[Filter.atTop ×ˢ Filter.atTop]
      (fun nl : ℕ × ℕ ↦ (Fintype.card F : ℝ) ^ (nl.1 + nl.2)) := by
  let Q : ℝ := Fintype.card F
  have hQ1 : 1 < Q := cast_card_field_gt_one_att F
  have hQ0 : 0 < Q := cast_card_field_pos_att F
  constructor
  · refine IsBigO.of_bound (1 / (Q - 1)) ?_
    rcases eq_or_lt_of_le hm with rfl | hm2
    · filter_upwards [Filter.tendsto_fst.eventually (Filter.eventually_ge_atTop 1),
        Filter.tendsto_snd.eventually (Filter.eventually_ge_atTop 1)] with nl hnl1 hnl2
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (pow_nonneg hQ0.le _), obs_rank_one_real F hnl1 hnl2]
      have hQn_le : (Q ^ nl.1 - 1) / (Q - 1) ≤ Q ^ nl.1 / (Q - 1) :=
        div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hQ1).le
      have hQn_div_nonneg : 0 ≤ (Q ^ nl.1 - 1) / (Q - 1) :=
        div_nonneg (sub_nonneg.mpr (one_le_pow₀ hQ1.le)) (sub_pos.mpr hQ1).le
      calc (Q ^ nl.2 - 1) * ((Q ^ nl.1 - 1) / (Q - 1))
          ≤ Q ^ nl.2 * ((Q ^ nl.1 - 1) / (Q - 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) hQn_div_nonneg
        _ ≤ Q ^ nl.2 * (Q ^ nl.1 / (Q - 1)) :=
            mul_le_mul_of_nonneg_left hQn_le (pow_nonneg hQ0.le _)
        _ = 1 / (Q - 1) * Q ^ (nl.1 + nl.2) := by rw [pow_add]; ring
    · filter_upwards [Filter.tendsto_fst.eventually (Filter.eventually_ge_atTop (m + 1))]
        with nl _
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hQ0.le _)]
      have hle : (AssociationScheme.classDim (attenuatedSchemeFin F nl.1 nl.2 m) : ℝ) ≤
          Q ^ nl.2 * (qBinom (Fintype.card F) nl.1 1 : ℝ) := by
        rw [← qBinom_natCast]; dsimp only [Q]; exact_mod_cast attenuated_classDim_le F nl.1 nl.2 m
      rw [natCast_qBinom_one_eq_att (card_field_ge_two_att F) nl.1] at hle
      refine hle.trans ?_
      have hQn_le : (Q ^ nl.1 - 1) / (Q - 1) ≤ Q ^ nl.1 / (Q - 1) :=
        div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hQ1).le
      exact (mul_le_mul_of_nonneg_left hQn_le (pow_nonneg hQ0.le _)).trans_eq
        (by rw [pow_add]; ring)
  · let c₀ : ℝ := (m : ℝ) * (Q - 1) / (Q ^ m - 1) ^ 2
    have hc₀_pos : 0 < c₀ :=
      div_pos (mul_pos (by exact_mod_cast hm) (sub_pos.mpr hQ1))
        (sq_pos_of_pos (sub_pos.mpr (one_lt_pow₀ hQ1 (by omega))))
    obtain ⟨o, ho, hev⟩ := attenuated_classDim_lower_asymptotic F hm
    refine IsBigO.of_bound (2 / c₀) ?_
    filter_upwards [hev, ho.eventually (Ioi_mem_nhds (by linarith : -(c₀ / 2) < 0))] with
      nl hlb ho_nl
    have hQnl_pos : 0 < Q ^ (nl.1 + nl.2) := pow_pos hQ0 _
    have hhalf : (c₀ / 2) * Q ^ (nl.1 + nl.2) ≤
        (AssociationScheme.classDim (attenuatedSchemeFin F nl.1 nl.2 m) : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith) hQnl_pos.le).trans hlb
    rw [Real.norm_of_nonneg hQnl_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _),
      div_mul_eq_mul_div, le_div_iff₀ hc₀_pos]
    linarith

/-- **Fixed-rank joint asymptotics for attenuated-space association schemes** (combined
corollary): for any finite field `F` (`q = |F|`) and fixed `m ≥ 1`:
1. `classDim (attenuatedSchemeFin F n l m) ≥ (m (q - 1) / (q ^ m - 1) ^ 2 + o(1)) q ^ (n + l)`
   along `Filter.atTop ×ˢ Filter.atTop`;
2. `classDim (attenuatedSchemeFin F n l m) ≤ q ^ l * qBinom q n 1` for all `n, l : ℕ`;
3. `classDim (attenuatedSchemeFin F n l m) = Θ(q ^ (n + l))` along
   `Filter.atTop ×ˢ Filter.atTop`. -/
theorem cor_attenuated_fixedrank (F : Type*) [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m) :
    (∃ o : ℕ × ℕ → ℝ,
      Filter.Tendsto o (Filter.atTop ×ˢ Filter.atTop) (nhds 0) ∧
      ∀ᶠ nl in Filter.atTop ×ˢ Filter.atTop,
        ((m : ℝ) * ((Fintype.card F : ℝ) - 1) / ((Fintype.card F : ℝ) ^ m - 1) ^ 2 + o nl) *
          (Fintype.card F : ℝ) ^ (nl.1 + nl.2) ≤
          (AssociationScheme.classDim (attenuatedSchemeFin F nl.1 nl.2 m) : ℝ)) ∧
    (∀ n l : ℕ,
      AssociationScheme.classDim (attenuatedSchemeFin F n l m) ≤
        Fintype.card F ^ l * qBinom (Fintype.card F) n 1) ∧
    ((fun nl : ℕ × ℕ ↦
        (AssociationScheme.classDim (attenuatedSchemeFin F nl.1 nl.2 m) : ℝ))
      =Θ[Filter.atTop ×ˢ Filter.atTop]
      (fun nl : ℕ × ℕ ↦ (Fintype.card F : ℝ) ^ (nl.1 + nl.2))) :=
  ⟨attenuated_classDim_lower_asymptotic F hm,
   fun n l ↦ attenuated_classDim_le F n l m,
   attenuated_classDim_isTheta F hm⟩

/-- **Asymptotic sharpness in rank one**: as `(n, l) → (∞, ∞)` along
`Filter.atTop ×ˢ Filter.atTop`,
`(classDim (attenuatedSchemeFin F n l 1) : ℝ) / |F| ^ (n + l) → 1 / (|F| - 1)`, matching the
leading lower-bound constant `(1 * (|F| - 1)) / (|F| ^ 1 - 1) ^ 2 = 1 / (|F| - 1)` of
`cor_attenuated_fixedrank`. -/
theorem tendsto_classDim_attenuatedSchemeFin_one_div_pow (F : Type*) [Field F] [Fintype F] :
    Filter.Tendsto
      (fun nl : ℕ × ℕ ↦
        (AssociationScheme.classDim (attenuatedSchemeFin F nl.1 nl.2 1) : ℝ) /
          (Fintype.card F : ℝ) ^ (nl.1 + nl.2))
      (Filter.atTop ×ˢ Filter.atTop)
      (nhds (1 / ((Fintype.card F : ℝ) - 1))) := by
  let Q : ℝ := Fintype.card F
  have hQ1 : 1 < Q := cast_card_field_gt_one_att F
  have hQ0 : 0 < Q := cast_card_field_pos_att F
  have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hQ0.le)
    (inv_lt_one_of_one_lt₀ hQ1)
  have h1d : Filter.Tendsto (fun k : ℕ ↦ 1 - (Q⁻¹) ^ k) Filter.atTop (nhds 1) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow0
  have hprod : Filter.Tendsto
      (fun nl : ℕ × ℕ ↦ (1 - (Q⁻¹) ^ nl.2) * ((1 - (Q⁻¹) ^ nl.1) / (Q - 1)))
      (Filter.atTop ×ˢ Filter.atTop) (nhds (1 / (Q - 1))) := by
    simpa [one_mul] using
      (h1d.comp Filter.tendsto_snd).mul ((h1d.comp Filter.tendsto_fst).div_const (Q - 1))
  refine hprod.congr' ?_
  filter_upwards [Filter.tendsto_fst.eventually (Filter.eventually_ge_atTop 1),
    Filter.tendsto_snd.eventually (Filter.eventually_ge_atTop 1)] with nl hnl1 hnl2
  rw [obs_rank_one_real F hnl1 hnl2, pow_add, inv_pow, inv_pow]
  dsimp only [Q]
  have hQn_ne : (Fintype.card F : ℝ) ^ nl.1 ≠ 0 := pow_ne_zero _ hQ0.ne'
  have hQl_ne : (Fintype.card F : ℝ) ^ nl.2 ≠ 0 := pow_ne_zero _ hQ0.ne'
  have hQ1_ne : (Fintype.card F : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hQ1.ne'
  field_simp

end FixedRankAsymptotics

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete intended-domain witness over `F = ZMod 2` in rank `m = 1`: verifies the exact
evaluation `classDim (attenuatedSchemeFin (ZMod 2) 3 2 1) = 21`, the real division formula, and
joint `Θ(2 ^ (n + l))` growth along `Filter.atTop ×ˢ Filter.atTop`. -/
theorem exists_attenuated_rank_one_witness_zmod_two :
    AssociationScheme.classDim (attenuatedSchemeFin (ZMod 2) 3 2 1) = 21 ∧
      (AssociationScheme.classDim (attenuatedSchemeFin (ZMod 2) 3 2 1) : ℝ) =
        ((2 : ℝ) ^ 2 - 1) * (((2 : ℝ) ^ 3 - 1) / ((2 : ℝ) - 1)) ∧
      ((fun nl : ℕ × ℕ ↦
          (AssociationScheme.classDim (attenuatedSchemeFin (ZMod 2) nl.1 nl.2 1) : ℝ))
        =Θ[Filter.atTop ×ˢ Filter.atTop]
        (fun nl : ℕ × ℕ ↦ (2 : ℝ) ^ (nl.1 + nl.2))) := by
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hcardR : (Fintype.card (ZMod 2) : ℝ) = 2 := by rw [hcard]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [obs_rank_one (ZMod 2) (by decide) (by decide), hcard, qBinom_two_three_one]; norm_num
  · simpa [hcardR] using obs_rank_one_real (ZMod 2) (n := 3) (l := 2) (by decide) (by decide)
  · simpa [hcardR] using attenuated_classDim_isTheta (ZMod 2) (m := 1) (by decide)

/-- Concrete intended-domain witness over `F = ZMod 2` in rank `m = 2`: verifies strict positivity
of `attenuatedFiberDenom (ZMod 2) 3 2 2`, the fiberwise entropy lower bound and Guo--Li--Wang
upper bound at `(n, l) = (3, 2)`, and joint `Θ(2 ^ (n + l))` growth along
`Filter.atTop ×ˢ Filter.atTop`. -/
theorem exists_attenuated_rank_two_witness_zmod_two :
    0 < attenuatedFiberDenom (ZMod 2) 3 2 2 ∧
      (4 : ℝ) / attenuatedFiberDenom (ZMod 2) 3 2 2 ≤
        (AssociationScheme.classDim (attenuatedSchemeFin (ZMod 2) 3 2 2) : ℝ) ∧
      AssociationScheme.classDim (attenuatedSchemeFin (ZMod 2) 3 2 2) ≤ 28 ∧
      ((fun nl : ℕ × ℕ ↦
          (AssociationScheme.classDim (attenuatedSchemeFin (ZMod 2) nl.1 nl.2 2) : ℝ))
        =Θ[Filter.atTop ×ˢ Filter.atTop]
        (fun nl : ℕ × ℕ ↦ (2 : ℝ) ^ (nl.1 + nl.2))) := by
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hcardR : (Fintype.card (ZMod 2) : ℝ) = 2 := by rw [hcard]; norm_num
  have hpos : 0 < attenuatedFiberDenom (ZMod 2) 3 2 2 := by
    rw [attenuatedFiberDenom_def]
    exact sum_grassmannInterProb_mul_rankEntropy_pos (ZMod 2) (by decide) (by decide) (by decide)
  refine ⟨hpos, ?_, ?_, ?_⟩
  · have hfib := thm_attenuated_fiber_fin (ZMod 2) 3 2 2 (by rwa [← attenuatedFiberDenom_def])
    rw [← attenuatedFiberDenom_def, hcardR, Real.logb_self_eq_one one_lt_two] at hfib
    norm_num at hfib; exact hfib
  · have hle := attenuated_classDim_le (ZMod 2) 3 2 2
    rwa [hcard, qBinom_two_three_one] at hle
  · simpa [hcardR] using attenuated_classDim_isTheta (ZMod 2) (m := 2) (by decide)

end NonVacuityWitnesses

end Papers.arxiv_2608_27788
