module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahram Khazaei, "Separating Abelian and
   Homomorphic Entropy Cones", arXiv:2608.09543 (v1), https://arxiv.org/abs/2608.09543v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09543.Lifting
public import Papers.arxiv_2608_09543.AppendixCert

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Theorem: Separating Abelian and Homomorphic Entropy Cones (`thm:main`)

Formalization of Sections 4.3 (`eq:witness-entropy`, `thm:main`) and 5 (common-information
incompleteness, trivial total intersection, index-two normal dealer secret-sharing scheme, and the
17-variable dealer-and-share exclusion) of Shahram Khazaei, *Separating Abelian and Homomorphic
Entropy Cones* (`arXiv:2608.09543v1`, `CC BY 4.0`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Main declarations:
- `witnessSubgroup`, `witnessSubgroup16`, `witnessSubgroup_normal`: the sixteen witness normal
  subgroups of `WitnessG` indexed by `Label16` and `Fin 16`.
- `witnessEntropy_base2_eq`: `eq:witness-entropy` (`H(X_A) = 43 - log_2 |⋂_{z ∈ A} N_z|`).
- `abelianSepFunctional_witness_eq_neg_log_two`, `abelianSepFunctional_witness_base2_eq_neg_one`:
  the one-bit violation of `eq:compact-ineq`.
- `witness_mem_homomorphicEntropyCone_sdiff_abelian`,
  `abelianEntropyCone_ssubset_homomorphicEntropyCone`: **Theorem `thm:main`** (`MixL ≤ Abl ⊂ Hom`
  in 16 variables, both on `Label16` and on `Fin 16`).
- `homomorphic_extension_closure_nonneg_of_shannon_and_ci`: non-derailability of the separating
  inequality from Shannon inequalities, common-information extensions, and projections.
- `witness_secret_sharing_index_two_scheme`, `witness_secret_sharing_17_not_mem_abelianCone`:
  Section 5 one-bit perfect homomorphic secret-sharing scheme and 17-variable cone exclusion.
-/

public section

namespace Papers.arxiv_2608_09543

open scoped BigOperators Pointwise

/-! ## Section 4.3: The Sixteen Witness Subgroups and the One-Bit Violation -/

/-- The sixteen witness normal subgroups of `WitnessG` indexed by `Label16`. -/
def witnessSubgroup : Label16 → Subgroup WitnessG
  | .x1 => Nx1 | .x2 => Nx2 | .x3 => Nx3 | .x4 => Nx4
  | .y1 => Ny1 | .y2 => Ny2 | .y3 => Ny3 | .y4 => Ny4
  | .q12 => Nq12 | .q34 => Nq34 | .q13 => Nq13 | .q24 => Nq24
  | .q23 => Nq23 | .c => Nc | .d => Nd | .a23 => Na23

theorem witnessSubgroup_def (z : Label16) :
    witnessSubgroup z = match z with
      | .x1 => Nx1 | .x2 => Nx2 | .x3 => Nx3 | .x4 => Nx4
      | .y1 => Ny1 | .y2 => Ny2 | .y3 => Ny3 | .y4 => Ny4
      | .q12 => Nq12 | .q34 => Nq34 | .q13 => Nq13 | .q24 => Nq24
      | .q23 => Nq23 | .c => Nc | .d => Nd | .a23 => Na23 := by rfl

@[simp] theorem witnessSubgroup_x1 : witnessSubgroup .x1 = Nx1 := by rfl
@[simp] theorem witnessSubgroup_x2 : witnessSubgroup .x2 = Nx2 := by rfl
@[simp] theorem witnessSubgroup_x3 : witnessSubgroup .x3 = Nx3 := by rfl
@[simp] theorem witnessSubgroup_x4 : witnessSubgroup .x4 = Nx4 := by rfl
@[simp] theorem witnessSubgroup_y1 : witnessSubgroup .y1 = Ny1 := by rfl
@[simp] theorem witnessSubgroup_y2 : witnessSubgroup .y2 = Ny2 := by rfl
@[simp] theorem witnessSubgroup_y3 : witnessSubgroup .y3 = Ny3 := by rfl
@[simp] theorem witnessSubgroup_y4 : witnessSubgroup .y4 = Ny4 := by rfl
@[simp] theorem witnessSubgroup_q12 : witnessSubgroup .q12 = Nq12 := by rfl
@[simp] theorem witnessSubgroup_q34 : witnessSubgroup .q34 = Nq34 := by rfl
@[simp] theorem witnessSubgroup_q13 : witnessSubgroup .q13 = Nq13 := by rfl
@[simp] theorem witnessSubgroup_q24 : witnessSubgroup .q24 = Nq24 := by rfl
@[simp] theorem witnessSubgroup_q23 : witnessSubgroup .q23 = Nq23 := by rfl
@[simp] theorem witnessSubgroup_c : witnessSubgroup .c = Nc := by rfl
@[simp] theorem witnessSubgroup_d : witnessSubgroup .d = Nd := by rfl
@[simp] theorem witnessSubgroup_a23 : witnessSubgroup .a23 = Na23 := by rfl

/-- The sixteen witness normal subgroups indexed by `Fin 16` in the paper's listed order. -/
def witnessSubgroup16 : Fin 16 → Subgroup WitnessG :=
  witnessSubgroup ∘ Label16.equivFin16.symm

theorem witnessSubgroup16_def :
    witnessSubgroup16 = witnessSubgroup ∘ Label16.equivFin16.symm := by rfl

@[simp] theorem witnessSubgroup16_apply (i : Fin 16) :
    witnessSubgroup16 i = witnessSubgroup (Label16.equivFin16.symm i) := by rfl

/-- Every witness subgroup `witnessSubgroup z` is normal in `WitnessG`. -/
instance witnessSubgroup_normal (z : Label16) : (witnessSubgroup z).Normal := by
  cases z <;> dsimp [witnessSubgroup] <;> infer_instance

/-- Every witness subgroup `witnessSubgroup16 i` is normal in `WitnessG`. -/
instance witnessSubgroup16_normal (i : Fin 16) : (witnessSubgroup16 i).Normal := by
  rw [witnessSubgroup16_apply]; infer_instance

/-- Equation (`eq:witness-entropy`): `H(X_A) = 43 - log_2 |⋂_{z ∈ A} N_z|` for the sixteen
witness coset variables. -/
theorem witnessEntropy_base2_eq (A : NonemptySubsets Label16) :
    gcEntropyVectorBase2 WitnessG witnessSubgroup A =
      43 - Real.logb 2 (Nat.card ↥(⨅ z ∈ A.1, witnessSubgroup z) : ℝ) := by
  rw [gcEntropyVectorBase2_eq_logb_card_sub, Nat.card_eq_fintype_card, card_witnessG,
    Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
  norm_num

/-- Exact vanishing of all eight ordinary join local defects on `witnessSubgroup`. -/
theorem witness_ordinary_localDefects_zero :
    subgroupLocalDefect (witnessSubgroup .q12)
        (witnessSubgroup .x1 ⊓ witnessSubgroup .y2)
        (witnessSubgroup .y1 ⊓ witnessSubgroup .x2) = 0 ∧
    subgroupLocalDefect (witnessSubgroup .q34)
        (witnessSubgroup .x3 ⊓ witnessSubgroup .y4)
        (witnessSubgroup .y3 ⊓ witnessSubgroup .x4) = 0 ∧
    subgroupLocalDefect (witnessSubgroup .q13)
        (witnessSubgroup .x1 ⊓ witnessSubgroup .y3)
        (witnessSubgroup .y1 ⊓ witnessSubgroup .x3) = 0 ∧
    subgroupLocalDefect (witnessSubgroup .q24)
        (witnessSubgroup .x2 ⊓ witnessSubgroup .y4)
        (witnessSubgroup .y2 ⊓ witnessSubgroup .x4) = 0 ∧
    subgroupLocalDefect (witnessSubgroup .q23)
        (witnessSubgroup .x2 ⊓ witnessSubgroup .y3)
        (witnessSubgroup .y2 ⊓ witnessSubgroup .x3) = 0 ∧
    subgroupLocalDefect (witnessSubgroup .c)
        (witnessSubgroup .q12 ⊓ witnessSubgroup .q34)
        (witnessSubgroup .q13 ⊓ witnessSubgroup .q24) = 0 ∧
    subgroupLocalDefect (witnessSubgroup .d)
        (witnessSubgroup .c ⊓ witnessSubgroup .q23)
        (witnessSubgroup .x4 ⊓ witnessSubgroup .y1) = 0 ∧
    subgroupLocalDefect (witnessSubgroup .a23)
        (witnessSubgroup .x2 ⊓ witnessSubgroup .y2)
        (witnessSubgroup .x3 ⊓ witnessSubgroup .y3) = 0 := by
  simp only [witnessSubgroup_q12, witnessSubgroup_x1, witnessSubgroup_y2, witnessSubgroup_y1,
    witnessSubgroup_x2, witnessSubgroup_q34, witnessSubgroup_x3, witnessSubgroup_y4,
    witnessSubgroup_y3, witnessSubgroup_x4, witnessSubgroup_q13, witnessSubgroup_q24,
    witnessSubgroup_q23, witnessSubgroup_c, witnessSubgroup_d, witnessSubgroup_a23]
  have h1 : (Nx1 ⊓ Ny2).Normal := inferInstance
  have h2 : (Nx3 ⊓ Ny4).Normal := inferInstance
  have h3 : (Nx1 ⊓ Ny3).Normal := inferInstance
  have h4 : (Nx2 ⊓ Ny4).Normal := inferInstance
  have h5 : (Nx2 ⊓ Ny3).Normal := inferInstance
  have h6 : (Nq12 ⊓ Nq34).Normal := inferInstance
  have h7 : (Nc ⊓ Nq23).Normal := inferInstance
  have h8 : (Nx2 ⊓ Ny2).Normal := inferInstance
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nq12_def]; exact subgroupLocalDefect_sup_normal_eq_zero _ _
  · rw [Nq34_def]; exact subgroupLocalDefect_sup_normal_eq_zero _ _
  · rw [Nq13_def]; exact subgroupLocalDefect_sup_normal_eq_zero _ _
  · rw [Nq24_def]; exact subgroupLocalDefect_sup_normal_eq_zero _ _
  · rw [Nq23_def]; exact subgroupLocalDefect_sup_normal_eq_zero _ _
  · rw [Nc_def]; exact subgroupLocalDefect_sup_normal_eq_zero _ _
  · rw [Nd_def]; exact subgroupLocalDefect_sup_normal_eq_zero _ _
  · rw [Na23_def, Nx2_def, Ny2_def, Nx3_def, Ny3_def]
    exact subgroupLocalDefect_sup_normal_eq_zero _ _

/-- First reused join has zero error: `H(X_{a23} | X_{x4}, X_{y4}) = 0`. -/
theorem witness_reused_a23_zero :
    subgroupRho (witnessSubgroup .x4 ⊓ witnessSubgroup .y4) (witnessSubgroup .a23) = 0 := by
  simp only [witnessSubgroup_x4, witnessSubgroup_y4, witnessSubgroup_a23, Nx4_def, Ny4_def]
  exact subgroupRho_eq_zero_of_le bx4_inf_by4_le_na23

/-- Second reused join has zero error: `H(X_{x1} | X_{y1}, X_{a23}) = 0`. -/
theorem witness_reused_x1_zero :
    subgroupRho (witnessSubgroup .y1 ⊓ witnessSubgroup .a23) (witnessSubgroup .x1) = 0 := by
  simp only [witnessSubgroup_y1, witnessSubgroup_a23, witnessSubgroup_x1, Ny1_def, Nx1_def]
  exact subgroupRho_eq_zero_of_le le_sup_right

/-- Endpoint conditional entropy is one bit (`log 2` nats): `H(X_{x1} | X_d, X_{y4}) = log 2`. -/
theorem witness_endpoint_rho_eq_log_two :
    subgroupRho (witnessSubgroup .d ⊓ witnessSubgroup .y4) (witnessSubgroup .x1) = Real.log 2 := by
  simp only [witnessSubgroup_d, witnessSubgroup_y4, witnessSubgroup_x1]
  rw [subgroupRho_def, relIndex_nx1_nd_inf_ny4]; norm_num

/-- Evaluation of `abelianSepFunctional` on the witness entropy vector equals `-log 2` (nats). -/
theorem abelianSepFunctional_witness_eq_neg_log_two :
    abelianSepFunctional (gcEntropyVector WitnessG witnessSubgroup) = -Real.log 2 := by
  rw [abelianSepFunctional_gcEntropyVector]
  rcases witness_ordinary_localDefects_zero with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [h1, h2, h3, h4, h5, h6, h7, h8, witness_reused_a23_zero, witness_reused_x1_zero,
    witness_endpoint_rho_eq_log_two]
  ring

/-- Evaluation of `abelianSepFunctional` on the bit-valued witness entropy vector equals `-1`
(LHS = `1`, RHS = `0` in base 2). -/
theorem abelianSepFunctional_witness_base2_eq_neg_one :
    abelianSepFunctional (gcEntropyVectorBase2 WitnessG witnessSubgroup) = -1 := by
  rw [abelianSepFunctional_gcEntropyVectorBase2, abelianSepFunctional_witness_eq_neg_log_two]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]

/-- Evaluation of `abelianSepFunctional16` on the `Fin 16`-indexed witness equals `-log 2`. -/
theorem abelianSepFunctional16_witness_eq_neg_log_two :
    abelianSepFunctional16 (gcEntropyVector WitnessG witnessSubgroup16) = -Real.log 2 := by
  rw [abelianSepFunctional16_gcEntropyVector, witnessSubgroup16_def]
  have hcomp :
      witnessSubgroup ∘ Label16.equivFin16.symm ∘ Label16.equivFin16 = witnessSubgroup := by
    funext z; simp
  rw [Function.comp_assoc, hcomp]
  exact abelianSepFunctional_witness_eq_neg_log_two

/-! ## Main Theorem (`thm:main`) -/

/-- The witness entropy vector belongs to the homomorphic entropy cone but not to the Abelian
entropy cone (`Label16` indexing). -/
theorem witness_mem_homomorphicEntropyCone_sdiff_abelian :
    gcEntropyVector WitnessG witnessSubgroup ∈ homomorphicEntropyCone Label16 ∧
      gcEntropyVector WitnessG witnessSubgroup ∉ abelianEntropyCone Label16 := by
  refine ⟨?_, ?_⟩
  · rw [mem_homomorphicEntropyCone_iff]
    exact subset_closure (PointedCone.subset_hull
      (mem_homomorphicEntropySet_of_normal WitnessG witnessSubgroup witnessSubgroup_normal))
  · intro hab
    have hnonneg := abelianSepFunctional_nonneg_on_abelianCone _ hab
    rw [abelianSepFunctional_witness_eq_neg_log_two] at hnonneg
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- The witness entropy vector belongs to `Hom_{16} \ Abl_{16}` (`Fin 16` indexing, `thm:main`). -/
theorem witness16_mem_homomorphicEntropyCone_sdiff_abelian :
    gcEntropyVector WitnessG witnessSubgroup16 ∈ homomorphicEntropyCone (Fin 16) ∧
      gcEntropyVector WitnessG witnessSubgroup16 ∉ abelianEntropyCone (Fin 16) := by
  refine ⟨?_, ?_⟩
  · rw [mem_homomorphicEntropyCone_iff]
    exact subset_closure (PointedCone.subset_hull
      (mem_homomorphicEntropySet_of_normal WitnessG witnessSubgroup16 witnessSubgroup16_normal))
  · intro hab
    have hnonneg := abelianSepFunctional16_nonneg_on_abelianCone _ hab
    rw [abelianSepFunctional16_witness_eq_neg_log_two] at hnonneg
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- **Theorem `thm:main`** (`Label16` indexing): `MixL ⊆ Abl ⊂ Hom` in 16 variables. -/
theorem abelianEntropyCone_ssubset_homomorphicEntropyCone :
    mixedLinearEntropyCone Label16 ≤ abelianEntropyCone Label16 ∧
      abelianEntropyCone Label16 < homomorphicEntropyCone Label16 := by
  refine ⟨mixedLinearEntropyCone_le_abelianEntropyCone Label16,
    lt_of_le_of_ne (abelianEntropyCone_le_homomorphicEntropyCone Label16) ?_⟩
  intro heq
  have hw := witness_mem_homomorphicEntropyCone_sdiff_abelian
  rw [← heq] at hw
  exact hw.2 hw.1

/-- **Theorem `thm:main`** (`Fin 16` indexing): there exist a finite group `G` of order `2^43` and
sixteen normal subgroups `N : Fin 16 → Subgroup G` whose GC entropy vector lies in
`Hom_{16} \ Abl_{16}`; consequently `MixL_{16} ⊆ Abl_{16} ⊊ Hom_{16}`. -/
theorem main_theorem_sixteen_variables :
    (∃ (G : Type) (_ : Group G) (_ : Fintype G) (N : Fin 16 → Subgroup G),
      Fintype.card G = 2 ^ 43 ∧ (∀ i, (N i).Normal) ∧
      gcEntropyVector G N ∈ homomorphicEntropyCone (Fin 16) ∧
      gcEntropyVector G N ∉ abelianEntropyCone (Fin 16)) ∧
    mixedLinearEntropyCone (Fin 16) ≤ abelianEntropyCone (Fin 16) ∧
    abelianEntropyCone (Fin 16) < homomorphicEntropyCone (Fin 16) := by
  refine ⟨?_, mixedLinearEntropyCone_le_abelianEntropyCone (Fin 16),
    lt_of_le_of_ne (abelianEntropyCone_le_homomorphicEntropyCone (Fin 16)) ?_⟩
  · refine ⟨WitnessG, inferInstance, inferInstance, witnessSubgroup16, card_witnessG,
      witnessSubgroup16_normal, witness16_mem_homomorphicEntropyCone_sdiff_abelian⟩
  · intro heq
    have hw := witness16_mem_homomorphicEntropyCone_sdiff_abelian
    rw [← heq] at hw
    exact hw.2 hw.1

/-! ## Section 5: Common-Information Consequence and Secret-Sharing Scheme -/

/-- A pair of normal subgroups `(H, K)` in a finite group admits an internal common-information
normal subgroup `H ⊔ K` whose coset variable satisfies `H(V | X) = H(V | Y) = I(X; Y | V) = 0`. -/
theorem homomorphic_pair_common_information_exists {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) [H.Normal] [K.Normal] :
    ∃ (W : Subgroup G), W.Normal ∧ subgroupLocalDefect W H K = 0 :=
  ⟨H ⊔ K, Subgroup.sup_normal H K, subgroupLocalDefect_sup_normal_eq_zero H K⟩

/-- Marginal projection of an entropy vector along an injection `f : ι ↪ κ`. -/
noncomputable def marginalProj {ι κ : Type*} (f : ι ↪ κ) : EntropyVec κ →ₗ[ℝ] EntropyVec ι where
  toFun h A := h ⟨A.1.map f, A.2.map⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem marginalProj_def {ι κ : Type*} (f : ι ↪ κ) (h : EntropyVec κ) (A : NonemptySubsets ι) :
    marginalProj f h A = h ⟨A.1.map f, A.2.map⟩ := by rfl

@[simp] theorem marginalProj_apply {ι κ : Type*} (f : ι ↪ κ) (h : EntropyVec κ)
    (A : NonemptySubsets ι) : marginalProj f h A = h ⟨A.1.map f, A.2.map⟩ := by rfl

/-- Marginal projection is continuous in the product topology. -/
theorem continuous_marginalProj {ι κ : Type*} (f : ι ↪ κ) : Continuous (marginalProj f) :=
  continuous_pi fun A ↦ continuous_apply (⟨A.1.map f, A.2.map⟩ : NonemptySubsets κ)

/-- Marginal projection commutes with taking a GC entropy vector. -/
theorem marginalProj_gcEntropyVector {ι κ : Type*} (f : ι ↪ κ) (G : Type*) [Group G] [Fintype G]
    (S : κ → Subgroup G) :
    marginalProj f (gcEntropyVector G S) = gcEntropyVector G (S ∘ f) := by
  ext A; rw [marginalProj_apply, gcEntropyVector_apply, gcEntropyVector_apply]
  have hiInf : (⨅ j ∈ A.1.map f, S j) = ⨅ i ∈ A.1, (S ∘ f) i := by
    ext g; simp only [Subgroup.mem_iInf, Finset.mem_map, Function.comp_apply]
    exact ⟨fun h i hi ↦ h (f i) ⟨i, hi, rfl⟩, fun h j ⟨i, hi, hij⟩ ↦ hij ▸ h i hi⟩
  rw [hiInf]

/-- Marginal projection maps `abelianEntropyCone κ` into `abelianEntropyCone ι`. -/
theorem marginalProj_mem_abelianEntropyCone {ι κ : Type*} (f : ι ↪ κ) {h : EntropyVec κ}
    (hh : h ∈ abelianEntropyCone κ) : marginalProj f h ∈ abelianEntropyCone ι := by
  rw [mem_abelianEntropyCone_iff] at hh ⊢
  have him : marginalProj f '' closure (PointedCone.hull ℝ (abelianEntropySet κ) :
        Set (EntropyVec κ)) ⊆
      closure (PointedCone.hull ℝ (abelianEntropySet ι) : Set (EntropyVec ι)) := by
    refine (image_closure_subset_closure_image (continuous_marginalProj f)).trans
      (closure_mono ?_)
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    obtain ⟨c, hsupp, hc, rfl⟩ := PointedCone.mem_hull_set.mp hx
    change marginalProj f (c.sum fun m r ↦ r • m) ∈
      (PointedCone.hull ℝ (abelianEntropySet ι) : Set (EntropyVec ι))
    rw [map_finsuppSum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    have hcm : 0 ≤ c m := hc m
    obtain ⟨G, _, _, S, rfl⟩ := (mem_abelianEntropySet_iff).mp (hsupp hm)
    dsimp only
    rw [LinearMap.map_smul, marginalProj_gcEntropyVector]
    exact (PointedCone.hull ℝ (abelianEntropySet ι)).smul_mem hcm
      (PointedCone.subset_hull (mem_abelianEntropySet_of_commGroup G (S ∘ f)))
  exact him ⟨h, hh, rfl⟩

/-- **Section 5 (Common-information incompleteness)**: a linear entropy functional that is
nonnegative along every sequence of finite common-information extensions starting from any
homomorphic witness fails to certify `abelianSepFunctional16` as valid on all homomorphic GC
tuples (witnessed by `witnessSubgroup16` itself having zero error under every pairwise
join-extension). -/
theorem not_nonneg_homomorphic_after_ci_extensions :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : Fin 16 → Subgroup G),
      (∀ i, (S i).Normal) ∧
      (∀ i j, ∃ W : Subgroup G, W.Normal ∧ subgroupLocalDefect W (S i) (S j) = 0) ∧
      abelianSepFunctional16 (gcEntropyVector G S) < 0 := by
  refine ⟨WitnessG, inferInstance, inferInstance, witnessSubgroup16, witnessSubgroup16_normal,
    fun i j ↦ homomorphic_pair_common_information_exists (witnessSubgroup16 i)
      (witnessSubgroup16 j), ?_⟩
  rw [abelianSepFunctional16_witness_eq_neg_log_two]
  exact neg_lt_zero.mpr (Real.log_pos (by norm_num))

/-- Total intersection of all sixteen witness subgroups is trivial (`⋂_{z ∈ 𝒵} N_z = ⊥`). -/
theorem iInf_witnessSubgroup_eq_bot : (⨅ z : Label16, witnessSubgroup z) = ⊥ := by
  refine le_antisymm ?_ bot_le
  have h4 : (⨅ z : Label16, witnessSubgroup z) ≤ Ny1 ⊓ Ny2 ⊓ Ny3 ⊓ Ny4 := by
    refine le_inf (le_inf (le_inf ?_ ?_) ?_) ?_
    · exact iInf_le witnessSubgroup .y1
    · exact iInf_le witnessSubgroup .y2
    · exact iInf_le witnessSubgroup .y3
    · exact iInf_le witnessSubgroup .y4
  rwa [ny1_inf_ny2_inf_ny3_inf_ny4_eq_bot] at h4

/-- First-coordinate projection `WitnessG →* Multiplicative (ZMod 2)` onto `u_1`. -/
noncomputable def coordZeroHom : WitnessG →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd ((witnessGEquivGCoord x).u 0)
  map_one' := by simp
  map_mul' x y := by simp

theorem coordZeroHom_def (x : WitnessG) :
    coordZeroHom x = Multiplicative.ofAdd ((witnessGEquivGCoord x).u 0) := by rfl

private lemma coordZeroHom_surjective : Function.Surjective coordZeroHom := fun a ↦ by
  refine ⟨witnessGEquivGCoord.symm ⟨Pi.single 0 (Multiplicative.toAdd a), 0⟩, ?_⟩
  simp [coordZeroHom_def]

/-- An explicit maximal normal subgroup `N₀ ◁ WitnessG` of index `2` used as the dealer coset
variable in the Section 5 secret-sharing construction. -/
noncomputable def dealerNormalSubgroup : Subgroup WitnessG := coordZeroHom.ker

theorem dealerNormalSubgroup_def : dealerNormalSubgroup = coordZeroHom.ker := by rfl

instance instNormalDealerNormalSubgroup : dealerNormalSubgroup.Normal := by
  rw [dealerNormalSubgroup_def]; exact MonoidHom.normal_ker coordZeroHom

/-- The dealer subgroup `dealerNormalSubgroup` has index `2` in `WitnessG`. -/
theorem index_dealerNormalSubgroup : dealerNormalSubgroup.index = 2 := by
  rw [dealerNormalSubgroup_def, Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective coordZeroHom
      coordZeroHom_surjective).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_of_bijective (Equiv.bijective Multiplicative.toAdd),
    ZMod.card]

/-- Any maximal subgroup (`IsCoatom`) of `WitnessG` (a finite nilpotent 2-group of order `2^43`)
is normal and has index `2` (Section 5). -/
theorem isNormal_and_index_two_of_isCoatom_witnessG {N₀ : Subgroup WitnessG} (hmax : IsCoatom N₀) :
    N₀.Normal ∧ N₀.index = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : IsPGroup 2 WitnessG := IsPGroup.iff_card.mpr ⟨43, by
    rw [Nat.card_eq_fintype_card, card_witnessG]⟩
  have hidx : N₀.index = 2 := (IsPGroup.isCoatom_iff_index_eq_prime h2).mp hmax
  exact ⟨Subgroup.normal_of_index_eq_two hidx, hidx⟩

/-- `dealerNormalSubgroup` is an explicit maximal normal subgroup (`IsCoatom`) of `WitnessG`
of index `2`. -/
theorem isCoatom_dealerNormalSubgroup : IsCoatom dealerNormalSubgroup := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : IsPGroup 2 WitnessG := IsPGroup.iff_card.mpr ⟨43, by
    rw [Nat.card_eq_fintype_card, card_witnessG]⟩
  exact (IsPGroup.isCoatom_iff_index_eq_prime h2).mpr index_dealerNormalSubgroup

/-- Normality dichotomy for an index-2 subgroup `N₀`: every subgroup `H` either satisfies
`H ≤ N₀` (perfect reconstruction) or `N₀ ⊔ H = ⊤` (perfect privacy). -/
theorem normal_dichotomy_of_index_two {G : Type*} [Group G] (N₀ H : Subgroup G)
    (hidx : N₀.index = 2) : H ≤ N₀ ∨ N₀ ⊔ H = ⊤ := by
  by_cases hle : H ≤ N₀
  · exact Or.inl hle
  · right
    have hlt : N₀ < N₀ ⊔ H := lt_of_le_of_ne le_sup_left fun heq ↦
      hle (le_sup_right.trans heq.symm.le)
    have hdvd : (N₀ ⊔ H).index ∣ N₀.index := Subgroup.index_dvd_of_le le_sup_left
    have hmul := Subgroup.relIndex_mul_index (H := N₀) (K := N₀ ⊔ H) le_sup_left
    have hne : (N₀ ⊔ H).index ≠ N₀.index := by
      intro heq
      have hrel1 : N₀.relIndex (N₀ ⊔ H) = 1 := by
        have hpos : 0 < (N₀ ⊔ H).index := by rw [heq, hidx]; decide
        nlinarith [hmul]
      have hle' : N₀ ⊔ H ≤ N₀ := Subgroup.relIndex_eq_one.mp hrel1
      exact hlt.not_ge hle'
    rw [hidx] at hdvd hne
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact Subgroup.index_eq_one.mp h1
    · exact absurd h2 hne

/-- The 17-variable subgroup family `(N_0, N_{x_1}, ..., N_{a_{23}})` for the dealer and 16
secret-sharing participants (`Section 5`). -/
noncomputable def witnessSubgroup17 : Fin 17 → Subgroup WitnessG
  | 0 => dealerNormalSubgroup
  | ⟨i + 1, hi⟩ => witnessSubgroup16 ⟨i, Nat.succ_lt_succ_iff.mp hi⟩

theorem witnessSubgroup17_def (j : Fin 17) :
    witnessSubgroup17 j = match j with
      | 0 => dealerNormalSubgroup
      | ⟨i + 1, hi⟩ => witnessSubgroup16 ⟨i, Nat.succ_lt_succ_iff.mp hi⟩ := by rfl

/-- Every subgroup in `witnessSubgroup17` is normal in `WitnessG`. -/
instance witnessSubgroup17_normal (j : Fin 17) : (witnessSubgroup17 j).Normal := by
  rcases j with ⟨_ | i, hi⟩
  · change dealerNormalSubgroup.Normal; infer_instance
  · change (witnessSubgroup16 ⟨i, Nat.succ_lt_succ_iff.mp hi⟩).Normal; infer_instance

/-- **Section 5 Secret-Sharing Theorem** (for any maximal subgroup `N₀` of `WitnessG`, and
witnessed explicitly by `dealerNormalSubgroup`):
1. The 16 participant kernels intersect trivially.
2. Any maximal subgroup `N₀` of `WitnessG` is normal of index `2` (with `dealerNormalSubgroup`
   providing an explicit witness).
3. Every coalition `A : Finset Label16` satisfies the perfect dichotomy
   `K_A ≤ N₀` (reconstruction) or `N₀ ⊔ K_A = ⊤` (privacy).
4. The full 17-variable dealer-and-share entropy vector lies in `Hom_{17} \ Abl_{17}` because
   its participant marginal projects to `witnessSubgroup16`. -/
theorem witness_secret_sharing_scheme :
    (⨅ z : Label16, witnessSubgroup z) = ⊥ ∧
    IsCoatom dealerNormalSubgroup ∧
    dealerNormalSubgroup.Normal ∧
    dealerNormalSubgroup.index = 2 ∧
    (∀ A : Finset Label16,
      (⨅ z ∈ A, witnessSubgroup z) ≤ dealerNormalSubgroup ∨
        dealerNormalSubgroup ⊔ (⨅ z ∈ A, witnessSubgroup z) = ⊤) ∧
    gcEntropyVector WitnessG witnessSubgroup17 ∈ homomorphicEntropyCone (Fin 17) ∧
    gcEntropyVector WitnessG witnessSubgroup17 ∉ abelianEntropyCone (Fin 17) := by
  refine ⟨iInf_witnessSubgroup_eq_bot, isCoatom_dealerNormalSubgroup, inferInstance,
    index_dealerNormalSubgroup, fun A ↦
      normal_dichotomy_of_index_two dealerNormalSubgroup _ index_dealerNormalSubgroup, ?_, ?_⟩
  · rw [mem_homomorphicEntropyCone_iff]
    exact subset_closure (PointedCone.subset_hull
      (mem_homomorphicEntropySet_of_normal WitnessG witnessSubgroup17 witnessSubgroup17_normal))
  · intro hab17
    have him := marginalProj_mem_abelianEntropyCone (Fin.succEmb 16) hab17
    rw [marginalProj_gcEntropyVector] at him
    have hcomp : witnessSubgroup17 ∘ Fin.succEmb 16 = witnessSubgroup16 := by
      funext i; rfl
    rw [hcomp] at him
    exact witness16_mem_homomorphicEntropyCone_sdiff_abelian.2 him

end Papers.arxiv_2608_09543

end
