module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron De Clercq, Merijn Moody, Clélia de
   Mulatier, "Modeling Discrete Data with High-Order Vector Potts Models", arXiv:2606.03429
   (v1), https://arxiv.org/abs/2606.03429. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2606_03429.FourierAnalysis
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Comparison with Other Discrete and Continuous Spin Models

This module formalizes the three mathematical comparison results from Section 2.2 of Aaron De
Clercq, Merijn Moody, and Clélia de Mulatier, *"Modeling Discrete Data with High-Order Vector
Potts Models"* (`arXiv:2606.03429v1`):

* `planarPotts_tendsto_xyHamiltonian`: continuous XY model limit $q \to \infty$ of the planar Potts
  Hamiltonian with one-body cosine fields under angle discretization
  $\alpha_j(q) = \lfloor q\theta_j / (2\pi) \rfloor \bmod q$.
* `pairwiseModelOps`, `card_pairwiseModelOps`, `generalizedPairwisePotts_eq_complexEnergy_of_param`,
  `generalizedPairwisePotts_eq_const_add_complexEnergy`: representation of the generalized pairwise
  Potts model (`Eq:Ex:Potts:stat_inference`) on $n(q - 1) + |\mathrm{edges}|(q - 1)^2$ one-body and
  two-body spin operators, together with parameter counting and additive-constant gauge absorption.
* `hyperedgeDelta_range_subset`, `standardHighOrderPottsHamiltonian_not_complete`: non-completeness
  of the high-order standard Potts model (`eq:PottsModel:standard`) for $q > 2$ via the subspace
  dimension bound $\dim \mathrm{span}\{\delta_e\} \le 2^n < q^n =
  \dim \mathbb{R}[(\mathbb{Z}/q\mathbb{Z})^n]$.

## Source correspondence

* Section 2.2 (`ex:vector_Potts`, continuous XY limit): `planarPotts_tendsto_xyHamiltonian`.
* Section 2.2 (`Eq:Ex:Potts:stat_inference`): `pairwiseModelOps`, `card_pairwiseModelOps`,
  `generalizedPairwisePotts_eq_complexEnergy_of_param`,
  `generalizedPairwisePotts_eq_const_add_complexEnergy`.
* Section 2.2 (`eq:PottsModel:standard`): `hyperedgeDelta_range_subset`,
  `standardHighOrderPottsHamiltonian_not_complete`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2606_03429

/-! ### Section 2.2: Continuous XY limit of the planar Potts model -/

private lemma cos_two_pi_intCast_div {q : ℕ} [NeZero q] (k : ℤ) :
    Real.cos (2 * Real.pi * ((k : ZMod q).val : ℝ) / q) = Real.cos (2 * Real.pi * (k : ℝ) / q) := by
  have hre := congrArg Complex.re (spinVar_intCast_eq_exp (q := q) k)
  have h1 : (spinVar (k : ZMod q)).re =
      Real.cos (2 * Real.pi * ((k : ZMod q).val : ℝ) / q) := by
    rw [spinVar_def,
      show 2 * Real.pi * Complex.I * ((k : ZMod q).val : ℂ) / q =
        ((2 * Real.pi * ((k : ZMod q).val : ℝ) / q : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have h2 : (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / q)).re =
      Real.cos (2 * Real.pi * (k : ℝ) / q) := by
    rw [show 2 * Real.pi * Complex.I * (k : ℂ) / q =
      ((2 * Real.pi * (k : ℝ) / q : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  linarith

/-- Continuous XY limit of the planar Potts model with one-body external field as $q \to \infty$
under $\alpha_j(q) = \lfloor q \theta_j / (2\pi) \rfloor \bmod q$ (Section 2.2). -/
theorem planarPotts_tendsto_xyHamiltonian {n : ℕ} (edges : Finset (Fin n × Fin n))
    (J : Fin n × Fin n → ℝ) (h : Fin n → ℝ) (θ : Fin n → ℝ) :
    let α : (q : ℕ) → ColorState q n :=
      fun q j ↦ (Int.floor ((q : ℝ) * θ j / (2 * Real.pi)) : ZMod q)
    Filter.Tendsto
      (fun q : ℕ ↦ planarPottsHamiltonian edges J (α q) -
        ∑ j : Fin n, h j * realSpinOpCos (oneBodyVec j 1) (α q))
      Filter.atTop (nhds (xyHamiltonian edges J h θ)) := by
  intro α
  let angle : ℕ → Fin n → ℝ := fun q j ↦
    2 * Real.pi * ((Int.floor ((q : ℝ) * θ j / (2 * Real.pi)) : ℤ) : ℝ) / q
  have hangle : ∀ j : Fin n, Filter.Tendsto (fun q ↦ angle q j) Filter.atTop (nhds (θ j)) := by
    intro j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)))
      tendsto_const_nhds (Filter.eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩)
    · have hlt := Int.lt_floor_add_one ((q : ℝ) * θ j / (2 * Real.pi))
      have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 2 * Real.pi / q)
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hqn : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
      dsimp [angle]; field_simp [hpi, hqn] at hmul ⊢; linarith
    · have hle := Int.floor_le ((q : ℝ) * θ j / (2 * Real.pi))
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * Real.pi / q)
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hqn : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
      dsimp [angle]; field_simp [hpi, hqn] at hmul ⊢; linarith
  have hsum : ∀ {ι : Type} (s : Finset ι) {f : ℕ → ι → ℝ} {g : ι → ℝ},
      (∀ i ∈ s, Filter.Tendsto (fun q ↦ f q i) Filter.atTop (nhds (g i))) →
      Filter.Tendsto (fun q ↦ ∑ i ∈ s, f q i) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
    intro ι s f g hf; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hev : (fun q : ℕ ↦ (-∑ e ∈ edges, J e * Real.cos (angle q e.1 - angle q e.2)) -
      ∑ j : Fin n, h j * Real.cos (angle q j)) =ᶠ[Filter.atTop]
      (fun q : ℕ ↦ planarPottsHamiltonian edges J (α q) -
        ∑ j : Fin n, h j * realSpinOpCos (oneBodyVec j 1) (α q)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩
    have : NeZero q := ⟨Nat.ne_of_gt hq⟩
    dsimp only; rw [planarPottsHamiltonian_def]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun e _ ↦ congrArg (J e * ·) ?_
      have hsub : α q e.1 - α q e.2 =
          ((Int.floor ((q : ℝ) * θ e.1 / (2 * Real.pi)) -
            Int.floor ((q : ℝ) * θ e.2 / (2 * Real.pi)) : ℤ) : ZMod q) := by
        dsimp [α]; push_cast; rfl
      rw [hsub, cos_two_pi_intCast_div, Int.cast_sub]; congr 1; dsimp [angle]; ring
    · refine Finset.sum_congr rfl fun j _ ↦ congrArg (h j * ·) ?_
      rw [realSpinOpCos_eq_cos, oneBodyVec_def, colorDot_single_right, mul_one]
      exact (cos_two_pi_intCast_div _).symm
  have hT1 : Filter.Tendsto
      (fun q ↦ ∑ e ∈ edges, J e * Real.cos (angle q e.1 - angle q e.2))
      Filter.atTop (nhds (∑ e ∈ edges, J e * Real.cos (θ e.1 - θ e.2))) :=
    hsum edges fun e _ ↦ (Real.continuous_cos.continuousAt.tendsto.comp
      ((hangle e.1).sub (hangle e.2))).const_mul (J e)
  have hT2 : Filter.Tendsto (fun q ↦ ∑ j : Fin n, h j * Real.cos (angle q j))
      Filter.atTop (nhds (∑ j : Fin n, h j * Real.cos (θ j))) :=
    hsum Finset.univ fun j _ ↦
      (Real.continuous_cos.continuousAt.tendsto.comp (hangle j)).const_mul (h j)
  rw [xyHamiltonian_def]
  exact (hT1.neg.sub hT2).congr' hev

/-! ### Section 2.2: Generalized pairwise Potts model representation -/

/-- The $n(q - 1) + |\mathrm{edges}|(q - 1)^2$ one-body and two-body spin operators indexing a
generalized pairwise Potts model (`Eq:Ex:Potts:stat_inference`, Section 2.2). -/
def pairwiseModelOps {q n : ℕ} [NeZero q] (edges : Finset (Fin n × Fin n)) :
    Finset (InteractionVec q n) :=
  (Finset.univ.biUnion fun j : Fin n ↦
    (Finset.univ.erase (0 : ZMod q)).image fun m ↦ oneBodyVec j m) ∪
  (edges.biUnion fun e ↦
    (Finset.univ.erase (0 : ZMod q)).biUnion fun mi ↦
      (Finset.univ.erase (0 : ZMod q)).image fun mj ↦ twoBodyVec e.1 e.2 mi mj)

theorem pairwiseModelOps_def {q n : ℕ} [NeZero q] (edges : Finset (Fin n × Fin n)) :
    pairwiseModelOps (q := q) edges =
      (Finset.univ.biUnion fun j : Fin n ↦
        (Finset.univ.erase (0 : ZMod q)).image fun m ↦ oneBodyVec j m) ∪
      (edges.biUnion fun e ↦
        (Finset.univ.erase (0 : ZMod q)).biUnion fun mi ↦
          (Finset.univ.erase (0 : ZMod q)).image fun mj ↦ twoBodyVec e.1 e.2 mi mj) := by
  rfl

private lemma interactionSupport_oneBodyVec {q n : ℕ} {j : Fin n} {m : ZMod q} (hm : m ≠ 0) :
    interactionSupport (oneBodyVec j m) = {j} := by
  ext k; by_cases hk : k = j <;> simp [mem_interactionSupport, oneBodyVec_def, hk, hm]

private lemma interactionSupport_twoBodyVec {q n : ℕ} {i j : Fin n} {mi mj : ZMod q}
    (hij : i < j) (hmi : mi ≠ 0) (hmj : mj ≠ 0) :
    interactionSupport (twoBodyVec i j mi mj) = {i, j} := by
  ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp [mem_interactionSupport, twoBodyVec_def, hki, hkj, hmi, hmj, hij.ne, hij.ne']

/-- Cardinality of `pairwiseModelOps`: for directed edges `e.1 < e.2`, there are
$n(q - 1) + |\mathrm{edges}|(q - 1)^2$ distinct operators. -/
theorem card_pairwiseModelOps {q n : ℕ} [NeZero q] {edges : Finset (Fin n × Fin n)}
    (hedges : ∀ e ∈ edges, e.1 < e.2) :
    (pairwiseModelOps (q := q) edges).card = n * (q - 1) + edges.card * (q - 1) ^ 2 := by
  classical
  let U : Finset (ZMod q) := Finset.univ.erase 0
  let S₁ : Finset (InteractionVec q n) := (Finset.univ ×ˢ U).image fun p ↦ oneBodyVec p.1 p.2
  let S₂ : Finset (InteractionVec q n) :=
    (edges ×ˢ (U ×ˢ U)).image fun p ↦ twoBodyVec p.1.1 p.1.2 p.2.1 p.2.2
  have hS1 : (Finset.univ.biUnion fun j : Fin n ↦ U.image fun m ↦ oneBodyVec j m) = S₁ := by
    ext μ; simp [S₁, U]
  have hS2 : (edges.biUnion fun e ↦ U.biUnion fun mi ↦ U.image fun mj ↦
      twoBodyVec e.1 e.2 mi mj) = S₂ := by
    ext μ; simp [S₂, U, Prod.exists, and_assoc]
  have hDisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun μ h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨⟨j, m⟩, hjm, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨e, mi, mj⟩, hemm, hEq⟩
    have hmem := Finset.mem_product.mp hjm
    have hmem2 := Finset.mem_product.mp hemm
    have hmem3 := Finset.mem_product.mp hmem2.2
    have hord := congrArg interactionOrder hEq
    simp only [interactionOrder_def,
      interactionSupport_oneBodyVec (Finset.mem_erase.mp hmem.2).1,
      interactionSupport_twoBodyVec (hedges e hmem2.1) (Finset.mem_erase.mp hmem3.1).1
        (Finset.mem_erase.mp hmem3.2).1] at hord
    rw [Finset.card_singleton, Finset.card_pair (hedges e hmem2.1).ne] at hord; omega
  have hInj1 : Set.InjOn (fun p : Fin n × ZMod q ↦ oneBodyVec p.1 p.2)
      ((Finset.univ ×ˢ U : Finset (Fin n × ZMod q)) : Set (Fin n × ZMod q)) := by
    rintro ⟨j₁, m₁⟩ hm₁ ⟨j₂, m₂⟩ hm₂ hEq
    have hs := congrArg interactionSupport hEq
    rw [interactionSupport_oneBodyVec (Finset.mem_erase.mp (Finset.mem_product.mp hm₁).2).1,
      interactionSupport_oneBodyVec (Finset.mem_erase.mp (Finset.mem_product.mp hm₂).2).1] at hs
    have hj : j₁ = j₂ := Finset.singleton_injective hs
    subst hj
    have hm := congrFun hEq j₁
    simp only [oneBodyVec_def, Pi.single_eq_same] at hm
    exact Prod.ext rfl hm
  have hInj2 : Set.InjOn (fun p : (Fin n × Fin n) × (ZMod q × ZMod q) ↦
      twoBodyVec p.1.1 p.1.2 p.2.1 p.2.2)
      ((edges ×ˢ (U ×ˢ U) : Finset ((Fin n × Fin n) × (ZMod q × ZMod q))) :
        Set ((Fin n × Fin n) × (ZMod q × ZMod q))) := by
    rintro ⟨e₁, mi₁, mj₁⟩ hm₁ ⟨e₂, mi₂, mj₂⟩ hm₂ hEq
    have h1 := Finset.mem_product.mp hm₁
    have h2 := Finset.mem_product.mp hm₂
    have h1p := Finset.mem_product.mp h1.2
    have h2p := Finset.mem_product.mp h2.2
    have he1 := hedges e₁ h1.1; have he2 := hedges e₂ h2.1
    have hs := congrArg interactionSupport hEq
    rw [interactionSupport_twoBodyVec he1 (Finset.mem_erase.mp h1p.1).1
          (Finset.mem_erase.mp h1p.2).1,
      interactionSupport_twoBodyVec he2 (Finset.mem_erase.mp h2p.1).1
        (Finset.mem_erase.mp h2p.2).1] at hs
    have hm11 : e₁.1 ∈ ({e₂.1, e₂.2} : Finset (Fin n)) := hs ▸ by simp
    have hm12 : e₁.2 ∈ ({e₂.1, e₂.2} : Finset (Fin n)) := hs ▸ by simp
    have hm21 : e₂.1 ∈ ({e₁.1, e₁.2} : Finset (Fin n)) := hs.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm11 hm12 hm21
    have he : e₁ = e₂ := Prod.ext (by omega) (by omega)
    subst he
    have hmi := congrFun hEq e₁.1
    have hmj := congrFun hEq e₁.2
    simp only [twoBodyVec_def, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne he1.ne, Pi.single_eq_of_ne he1.ne', add_zero, zero_add] at hmi hmj
    exact Prod.ext rfl (Prod.ext hmi hmj)
  have hU : U.card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod q)), Finset.card_univ, ZMod.card]
  rw [pairwiseModelOps_def, hS1, hS2, Finset.card_union_of_disjoint hDisj,
    Finset.card_image_of_injOn hInj1, Finset.card_image_of_injOn hInj2,
    Finset.card_product, Finset.card_product, Finset.card_product,
    Finset.card_univ, Fintype.card_fin, hU, sq]

private lemma sum_mul_spinOp_neg_eq_zero {q n : ℕ} [NeZero q] (A : Finset (Fin n))
    {f : ColorState q n → ℂ} (hf : ∀ α β, (∀ i ∈ A, α i = β i) → f α = f β)
    {μ : InteractionVec q n} {k : Fin n} (hk : k ∉ A) (hμk : μ k ≠ 0) :
    (∑ α : ColorState q n, f α * spinOp (-μ) α) = 0 := by
  have hmul : (∑ α : ColorState q n, f α * spinOp (-μ) α) * spinVar (-μ k) =
      ∑ α : ColorState q n, f α * spinOp (-μ) α := by
    rw [Finset.sum_mul]
    have hshift : (∑ α : ColorState q n, f α * spinOp (-μ) α * spinVar (-μ k)) =
        ∑ α : ColorState q n, f (α + Pi.single k 1) * spinOp (-μ) (α + Pi.single k 1) := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hfun : f (α + Pi.single k 1) = f α := hf (α + Pi.single k 1) α fun i hi ↦ by
        have hne : i ≠ k := fun h ↦ hk (h ▸ hi)
        simp [Pi.add_apply, Pi.single_eq_of_ne hne]
      have hsp : spinOp (-μ) (α + Pi.single k 1) = spinOp (-μ) α * spinVar (-μ k) := by
        rw [spinOp_def, spinOp_def, colorDot_add_left, colorDot_single_left, one_mul, spinVar_add]
        rfl
      rw [hfun, hsp, mul_assoc]
    rw [hshift]
    exact Equiv.sum_comp (Equiv.addRight (Pi.single k (1 : ZMod q) : ColorState q n))
      (fun α : ColorState q n ↦ f α * spinOp (-μ) α)
  have hsub : (∑ α : ColorState q n, f α * spinOp (-μ) α) * (spinVar (-μ k) - 1) = 0 := by
    linear_combination hmul
  have hne : spinVar (-μ k) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
    neg_ne_zero.mpr hμk (spinVar_injective (h.trans spinVar_zero.symm))
  exact (mul_eq_zero.mp hsub).resolve_right hne

/-- When the fields `h` and couplings `J` of a generalized pairwise Potts Hamiltonian are
explicitly parametrized by one-body and two-body spin parameters `g`
(`1_GeneralizationVectorPotts.tex:481-494`), the Hamiltonian equals
`complexEnergy (pairwiseModelOps edges) g α` without any extra constant shift. -/
theorem generalizedPairwisePotts_eq_complexEnergy_of_param {q n : ℕ} [NeZero q]
    {edges : Finset (Fin n × Fin n)} (hedges : ∀ e ∈ edges, e.1 < e.2)
    (g : InteractionVec q n → ℂ) (α : ColorState q n) :
    let h : Fin n → ZMod q → ℂ := fun j a ↦
      ∑ m ∈ Finset.univ.erase (0 : ZMod q), g (oneBodyVec j m) * spinVar (m * a)
    let J : Fin n → Fin n → ZMod q → ZMod q → ℂ := fun i j a b ↦
      ∑ mi ∈ Finset.univ.erase (0 : ZMod q),
        ∑ mj ∈ Finset.univ.erase (0 : ZMod q),
          g (twoBodyVec i j mi mj) * spinVar (mi * a + mj * b)
    generalizedPairwisePottsHamiltonian edges J h α =
      complexEnergy (pairwiseModelOps edges) g α := by
  classical
  intro h J
  let U : Finset (ZMod q) := Finset.univ.erase 0
  let S₁ : Finset (InteractionVec q n) :=
    Finset.univ.biUnion fun j : Fin n ↦ U.image fun m ↦ oneBodyVec j m
  let S₂ : Finset (InteractionVec q n) :=
    edges.biUnion fun e ↦ U.biUnion fun mi ↦ U.image fun mj ↦ twoBodyVec e.1 e.2 mi mj
  have hDisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun μ h1 h2 ↦ by
    rcases Finset.mem_biUnion.mp h1 with ⟨j, _, hj⟩
    rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨e, he, h2'⟩
    rcases Finset.mem_biUnion.mp h2' with ⟨mi, hmi, h2''⟩
    rcases Finset.mem_image.mp h2'' with ⟨mj, hmj, hEq⟩
    have hord := congrArg interactionOrder hEq
    simp only [interactionOrder_def, interactionSupport_oneBodyVec (Finset.mem_erase.mp hm).1,
      interactionSupport_twoBodyVec (hedges e he) (Finset.mem_erase.mp hmi).1
        (Finset.mem_erase.mp hmj).1] at hord
    rw [Finset.card_singleton, Finset.card_pair (hedges e he).ne] at hord; omega
  have hsum1 : (∑ i : Fin n, h i (α i)) = ∑ μ ∈ S₁, g μ * spinOp μ α := by
    have hdisj_i : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun j ↦ U.image fun m ↦ oneBodyVec j m) := fun j₁ _ j₂ _ hne ↦
      Finset.disjoint_left.mpr fun μ h1 h2 ↦ by
        rcases Finset.mem_image.mp h1 with ⟨m₁, hm₁, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨m₂, hm₂, hEq⟩
        have hs := congrArg interactionSupport hEq
        rw [interactionSupport_oneBodyVec (Finset.mem_erase.mp hm₁).1,
          interactionSupport_oneBodyVec (Finset.mem_erase.mp hm₂).1] at hs
        exact hne (Finset.singleton_injective hs.symm)
    rw [Finset.sum_biUnion hdisj_i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_image (fun m₁ _ m₂ _ hEq ↦ by simpa [oneBodyVec_def] using congrFun hEq j)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [spinOp_oneBodyVec, mul_comm (α j) m]
  have hsum2 : (∑ e ∈ edges, J e.1 e.2 (α e.1) (α e.2)) = ∑ μ ∈ S₂, g μ * spinOp μ α := by
    have hdisj_e : (edges : Set (Fin n × Fin n)).PairwiseDisjoint
        (fun e ↦ U.biUnion fun mi ↦ U.image fun mj ↦ twoBodyVec e.1 e.2 mi mj) := by
      intro e₁ he₁ e₂ he₂ hne
      refine Finset.disjoint_left.mpr fun μ h1 h2 ↦ ?_
      rcases Finset.mem_biUnion.mp h1 with ⟨mi₁, hmi₁, h1'⟩
      rcases Finset.mem_image.mp h1' with ⟨mj₁, hmj₁, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨mi₂, hmi₂, h2'⟩
      rcases Finset.mem_image.mp h2' with ⟨mj₂, hmj₂, hEq⟩
      have hs := congrArg interactionSupport hEq
      rw [interactionSupport_twoBodyVec (hedges e₁ he₁) (Finset.mem_erase.mp hmi₁).1
            (Finset.mem_erase.mp hmj₁).1,
        interactionSupport_twoBodyVec (hedges e₂ he₂) (Finset.mem_erase.mp hmi₂).1
          (Finset.mem_erase.mp hmj₂).1] at hs
      have hm11 : e₁.1 ∈ ({e₂.1, e₂.2} : Finset (Fin n)) := hs ▸ by simp
      have hm12 : e₁.2 ∈ ({e₂.1, e₂.2} : Finset (Fin n)) := hs ▸ by simp
      have hm21 : e₂.1 ∈ ({e₁.1, e₁.2} : Finset (Fin n)) := hs.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm11 hm12 hm21
      have he1 := hedges e₁ he₁; have he2 := hedges e₂ he₂
      exact hne (Prod.ext (by omega) (by omega))
    rw [Finset.sum_biUnion hdisj_e]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he1 := hedges e he
    have hdisj_mi : (U : Set (ZMod q)).PairwiseDisjoint
        (fun mi ↦ U.image fun mj ↦ twoBodyVec e.1 e.2 mi mj) := by
      intro mi₁ _ mi₂ _ hne
      refine Finset.disjoint_left.mpr fun μ h1 h2 ↦ ?_
      rcases Finset.mem_image.mp h1 with ⟨mj₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨mj₂, _, hEq⟩
      have hmi := congrFun hEq e.1
      simp only [twoBodyVec_def, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne he1.ne, add_zero] at hmi
      exact hne hmi.symm
    rw [Finset.sum_biUnion hdisj_mi]
    refine Finset.sum_congr rfl fun mi _ ↦ ?_
    rw [Finset.sum_image (fun mj₁ _ mj₂ _ hEq ↦ by
      have hmj := congrFun hEq e.2
      simp only [twoBodyVec_def, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne he1.ne', zero_add] at hmj
      exact hmj)]
    refine Finset.sum_congr rfl fun mj _ ↦ ?_
    rw [spinOp_twoBodyVec, mul_comm (α e.1) mi, mul_comm (α e.2) mj]
  rw [generalizedPairwisePottsHamiltonian_def, hsum1, hsum2, complexEnergy_def,
    pairwiseModelOps_def, Finset.sum_union hDisj, add_comm]

/-- Every generalized pairwise Potts Hamiltonian (`Eq:Ex:Potts:stat_inference`) with directed
edges `e.1 < e.2` agrees up to an additive constant with a spin-model `complexEnergy` supported on
the $n(q - 1) + |\mathrm{edges}|(q - 1)^2$ operators `pairwiseModelOps edges` (Section 2.2). -/
theorem generalizedPairwisePotts_eq_const_add_complexEnergy {q n : ℕ} [NeZero q]
    {edges : Finset (Fin n × Fin n)} (hedges : ∀ e ∈ edges, e.1 < e.2)
    (J : Fin n → Fin n → ZMod q → ZMod q → ℂ) (h : Fin n → ZMod q → ℂ) :
    ∃ (c : ℂ) (g : InteractionVec q n → ℂ), ∀ α : ColorState q n,
      generalizedPairwisePottsHamiltonian edges J h α =
        c + complexEnergy (pairwiseModelOps edges) g α := by
  let F := generalizedPairwisePottsHamiltonian edges J h
  let g := discreteFourierTransform F
  refine ⟨g 0, g, fun α ↦ ?_⟩
  have hexp : F α = g 0 + ∑ μ ∈ Finset.univ.erase (0 : InteractionVec q n), g μ * spinOp μ α := by
    have hinv := inverseFourierTransform_discreteFourierTransform F α
    rw [inverseFourierTransform_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : InteractionVec q n))] at hinv
    simpa [g] using hinv.symm
  have hsub : pairwiseModelOps (q := q) edges ⊆ Finset.univ.erase 0 := fun μ hμ ↦ by
    refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩
    subst h0
    simp only [pairwiseModelOps_def, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and, and_true] at hμ
    rcases hμ with ⟨j, m, hm, heq⟩ | ⟨e, he, mi, hmi, mj, hmj, heq⟩
    · have heq0 := congrFun heq j
      simp only [oneBodyVec_def, Pi.single_eq_same, Pi.zero_apply] at heq0
      exact hm heq0
    · have heq0 := congrFun heq e.1
      simp only [twoBodyVec_def, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (hedges e he).ne, add_zero, Pi.zero_apply] at heq0
      exact hmi heq0
  have hzero : ∀ μ ∈ Finset.univ.erase (0 : InteractionVec q n),
      μ ∉ pairwiseModelOps (q := q) edges → g μ * spinOp μ α = 0 := by
    intro μ hμ hnot; rw [mul_eq_zero]; left
    have hμ0 : μ ≠ 0 := (Finset.mem_erase.mp hμ).1
    dsimp [g]; rw [discreteFourierTransform_eq_sum]
    simp only [F, generalizedPairwisePottsHamiltonian_def, add_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := edges),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have hE : ∀ e ∈ edges, (∑ β : ColorState q n, J e.1 e.2 (β e.1) (β e.2) * spinOp (-μ) β) =
        0 := fun e he ↦ by
      by_cases hex : ∃ k, k ∉ ({e.1, e.2} : Finset (Fin n)) ∧ μ k ≠ 0
      · rcases hex with ⟨k, hk, hμk⟩
        exact sum_mul_spinOp_neg_eq_zero {e.1, e.2}
          (fun α β hab ↦ by rw [hab e.1 (by simp), hab e.2 (by simp)]) hk hμk
      · push Not at hex
        have hdecomp : μ = twoBodyVec e.1 e.2 (μ e.1) (μ e.2) := by
          rw [twoBodyVec_def]
          ext k; by_cases h1 : k = e.1 <;> by_cases h2 : k = e.2
          · exact absurd (h1.symm.trans h2) (hedges e he).ne
          · subst h1; simp [Pi.single_eq_of_ne h2]
          · subst h2; simp [Pi.single_eq_of_ne h1]
          · simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, hex k (by simp [h1, h2])]
        exfalso; apply hnot
        simp only [pairwiseModelOps_def, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        by_cases h1 : μ e.1 = 0 <;> by_cases h2 : μ e.2 = 0
        · rw [h1, h2, twoBodyVec_def, Pi.single_zero, Pi.single_zero, add_zero] at hdecomp
          exact absurd hdecomp hμ0
        · left; refine ⟨e.2, μ e.2, h2, ?_⟩
          rw [oneBodyVec_def]; rw [h1, twoBodyVec_def, Pi.single_zero, zero_add] at hdecomp
          exact hdecomp.symm
        · left; refine ⟨e.1, μ e.1, h1, ?_⟩
          rw [oneBodyVec_def]; rw [h2, twoBodyVec_def, Pi.single_zero, add_zero] at hdecomp
          exact hdecomp.symm
        · right; exact ⟨e, he, μ e.1, h1, μ e.2, h2, hdecomp.symm⟩
    have hH : ∀ i : Fin n, (∑ β : ColorState q n, h i (β i) * spinOp (-μ) β) = 0 := fun i ↦ by
      by_cases hex : ∃ k, k ∉ ({i} : Finset (Fin n)) ∧ μ k ≠ 0
      · rcases hex with ⟨k, hk, hμk⟩
        exact sum_mul_spinOp_neg_eq_zero {i} (fun α β hab ↦ by rw [hab i (by simp)]) hk hμk
      · push Not at hex
        have hdecomp : μ = oneBodyVec i (μ i) := by
          ext k; by_cases hk : k = i
          · subst hk; simp [oneBodyVec_def]
          · simp [oneBodyVec_def, Pi.single_eq_of_ne hk, hex k (by simp [hk])]
        have hμi : μ i ≠ 0 := fun hi ↦ hμ0 (by simpa [hi, oneBodyVec_def] using hdecomp)
        exfalso; apply hnot
        simp only [pairwiseModelOps_def, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        left; exact ⟨i, μ i, hμi, hdecomp.symm⟩
    rw [Finset.sum_eq_zero hE, Finset.sum_eq_zero fun i _ ↦ hH i, add_zero, mul_zero]
  change F α = _
  rw [hexp, ← Finset.sum_subset hsub hzero, complexEnergy_def]

/-! ### Section 2.2: High-order standard Potts model non-completeness -/

/-- Every hyperedge Kronecker delta $\delta_e$ takes only the two values $\{0, 1\}$. -/
theorem hyperedgeDelta_range_subset {q n : ℕ} (e : Finset (Fin n)) :
    Set.range (hyperedgeDelta (q := q) e) ⊆ ({0, 1} : Set ℝ) := by
  rintro _ ⟨α, rfl⟩
  rw [hyperedgeDelta_def]
  split_ifs <;> simp

/-- Non-completeness of the high-order standard Potts model for $q > 2$ (`eq:PottsModel:standard`,
Section 2.2): the span of all $2^n$ hyperedge delta functions has dimension at most $2^n < q^n =
\dim \mathbb{R}[(\mathbb{Z}/q\mathbb{Z})^n]$, so some real function is not representable. -/
theorem standardHighOrderPottsHamiltonian_not_complete {q n : ℕ} (hn : 1 ≤ n) (hq : 2 < q) :
    Module.finrank ℝ (Submodule.span ℝ
      (Set.range (fun e : Finset (Fin n) ↦ hyperedgeDelta (q := q) e))) ≤ 2 ^ n ∧
      2 ^ n < q ^ n ∧
      q ^ n = Module.finrank ℝ (ColorState q n → ℝ) ∧
      ∃ f : ColorState q n → ℝ,
        ∀ (E : Finset (Finset (Fin n))) (J : Finset (Fin n) → ℝ),
          f ≠ standardHighOrderPottsHamiltonian E J := by
  have : NeZero q := ⟨by omega⟩
  let S := Submodule.span ℝ (Set.range (fun e : Finset (Fin n) ↦ hyperedgeDelta (q := q) e))
  have hfin : Module.finrank ℝ S ≤ 2 ^ n := by
    refine (finrank_span_le_card
      (Set.range fun e : Finset (Fin n) ↦ hyperedgeDelta (q := q) e)).trans ?_
    rw [Set.toFinset_range]
    calc (Finset.univ.image (fun e : Finset (Fin n) ↦ hyperedgeDelta (q := q) e)).card
      _ ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_image_le
      _ = 2 ^ n := by simp [Fintype.card_finset]
  have hlt : 2 ^ n < q ^ n := Nat.pow_lt_pow_left hq (Nat.ne_of_gt hn)
  have hdim : q ^ n = Module.finrank ℝ (ColorState q n → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨hfin, hlt, hdim, ?_⟩
  have hne : S ≠ ⊤ := fun htop ↦ by
    have hle : Module.finrank ℝ (↥(⊤ : Submodule ℝ (ColorState q n → ℝ))) ≤
        Module.finrank ℝ S := Submodule.finrank_mono (le_of_eq htop.symm)
    rw [LinearEquiv.finrank_eq Submodule.topEquiv, ← hdim] at hle; omega
  have hnot : ¬∀ f : ColorState q n → ℝ, f ∈ S :=
    fun hall ↦ hne ((Submodule.eq_top_iff' (p := S)).mpr hall)
  rcases not_forall.mp hnot with ⟨f, hfS⟩
  refine ⟨f, fun E J heq ↦ hfS ?_⟩
  have hmem : standardHighOrderPottsHamiltonian E J ∈ S := by
    rw [show standardHighOrderPottsHamiltonian E J =
        -∑ e ∈ E, J e • hyperedgeDelta (q := q) e by
      ext α; simp [standardHighOrderPottsHamiltonian_def]]
    exact Submodule.neg_mem S (Submodule.sum_mem S fun e _ ↦
      Submodule.smul_mem S (J e) (Submodule.subset_span ⟨e, rfl⟩))
  exact heq ▸ hmem

end Papers.arxiv_2606_03429
