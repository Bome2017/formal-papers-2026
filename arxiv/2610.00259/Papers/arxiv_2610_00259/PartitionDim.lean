module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Xie, "Derivative and multiplicity loci
   of elementary symmetric polynomials in positive characteristic", arXiv:2610.00259,
   https://arxiv.org/abs/2610.00259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00259.Defs

import PaperLib.AlgebraicGeometry.Variety.GenericSequence
import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# Affine Zariski Dimension and Component-Cover Infrastructure

This module develops affine Zariski dimension, irreducibility, and component-cover theorems
for partition spaces $D_\pi$ and coordinate subspaces $V_S$ used throughout Ying Xie,
*Derivative and multiplicity loci of elementary symmetric polynomials in positive characteristic*
(`arXiv:2610.00259`).
-/

public section

namespace Papers.arxiv_2610_00259

open MvPolynomial TopologicalSpace

/-! ## Part A: Zariski Topology, Dimension, and Component-Cover Infrastructure -/

private theorem topologicalKrullDim_subspace_mono {X : Type*} [TopologicalSpace X] {S T : Set X}
    (hST : S ⊆ T) :
    @topologicalKrullDim {x // x ∈ S} _ ≤ @topologicalKrullDim {x // x ∈ T} _ :=
  (Topology.IsEmbedding.inclusion hST).isInducing.topologicalKrullDim_le

private theorem topologicalKrullDim_iUnion_le {X α : Type*} [TopologicalSpace X] [Finite α]
    {Z : α → Set X} (hZ : ∀ a, IsClosed (Z a)) {S : Set X} (hS : S ⊆ ⋃ a, Z a) :
    @topologicalKrullDim {x // x ∈ S} _ ≤ ⨆ a, @topologicalKrullDim {x // x ∈ Z a} _ := by
  refine (topologicalKrullDim_subspace_mono hS).trans ?_
  let U := {x : X // x ∈ ⋃ a, Z a}
  let W : α → Set U := fun a ↦ ((↑) : U → X) ⁻¹' Z a
  have hW_closed (a : α) : IsClosed (W a) := (hZ a).preimage continuous_subtype_val
  have hW_cover (y : U) : ∃ a, y ∈ W a := by
    have hy : y.1 ∈ ⋃ a, Z a := y.2
    rw [Set.mem_iUnion] at hy
    exact hy
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isClosed W hW_closed hW_cover]
  refine iSup_le fun a ↦ le_iSup_of_le a ?_
  rw [Topology.IsEmbedding.subtypeVal.topologicalKrullDim_preimage (Z a)]
  exact topologicalKrullDim_subspace_mono Set.inter_subset_left

private theorem topologicalKrullDim_affineZariski_eq {K σ : Type*} [Field K] [Finite σ]
    [Infinite K] :
    @topologicalKrullDim (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) =
      (Nat.card σ : WithBot ℕ∞) := by
  classical
  refine le_antisymm AlgebraicGeometry.topologicalKrullDim_affineZariski_le ?_
  let _ : TopologicalSpace (σ → K) := AlgebraicGeometry.affineZariskiTopology K σ
  let _ : Fintype σ := Fintype.ofFinite σ
  let n : ℕ := Nat.card σ
  let e : Fin n ≃ σ := (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := σ)).symm).symm
  let W : Fin (n + 1) → Submodule K (σ → K) := fun k ↦
    { carrier := {x : σ → K | ∀ i : Fin n, (k : ℕ) ≤ (i : ℕ) → x (e i) = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      smul_mem' := fun c x hx i hi ↦ by simp [hx i hi] }
  let chainFun : Fin (n + 1) → IrreducibleCloseds (σ → K) := fun k ↦
    ⟨(W k : Set (σ → K)), AlgebraicGeometry.isIrreducible_affineZariski_submodule (W k),
      AlgebraicGeometry.isClosed_affineZariski_submodule (W k)⟩
  have hchain : StrictMono chainFun := by
    intro k l hkl
    refine lt_of_le_of_ne ?_ fun heq ↦ ?_
    · intro x hx i hi
      exact hx i (le_trans (Nat.le_of_lt hkl) hi)
    · let k₀ : Fin n := ⟨(k : ℕ), Nat.lt_of_lt_of_le hkl (Nat.lt_succ_iff.1 l.2)⟩
      let pt : σ → K := Pi.single (e k₀) 1
      have hpt_l : pt ∈ W l := by
        intro i hi
        have hlt_i : (k₀ : ℕ) < (i : ℕ) := Nat.lt_of_lt_of_le hkl hi
        have hne : e i ≠ e k₀ := e.injective.ne (Fin.ne_of_gt hlt_i)
        simp [pt, hne]
      have hpt_k : pt ∈ W k := by
        have hmem : pt ∈ (chainFun l : Set (σ → K)) := hpt_l
        rwa [← heq] at hmem
      have h1 : pt (e k₀) = 0 := hpt_k k₀ le_rfl
      simp [pt] at h1
  let c : LTSeries (IrreducibleCloseds (σ → K)) :=
    ⟨n, fun k ↦ chainFun k, fun _ ↦ hchain Fin.castSucc_lt_succ⟩
  rw [topologicalKrullDim]
  exact Order.LTSeries.length_le_krullDim c

private theorem continuous_affineZariski_poly {K σ τ : Type*} [Field K]
    (P : τ → MvPolynomial σ K) :
    @Continuous (σ → K) (τ → K)
      (AlgebraicGeometry.affineZariskiTopology K σ)
      (AlgebraicGeometry.affineZariskiTopology K τ)
      (fun x j => MvPolynomial.aeval x (P j)) := by
  let _ : TopologicalSpace (σ → K) := AlgebraicGeometry.affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := AlgebraicGeometry.affineZariskiTopology K τ
  rw [continuous_iff_isClosed]
  intro Z hZ
  obtain ⟨I, rfl⟩ := AlgebraicGeometry.isClosed_affineZariski_iff.mp hZ
  rw [AlgebraicGeometry.isClosed_affineZariski_iff]
  refine ⟨Ideal.span (MvPolynomial.aeval P '' (I : Set (MvPolynomial τ K))), ?_⟩
  ext x
  rw [MvPolynomial.zeroLocus_span, Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff]
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun q _ => ?_
  have hcomp := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := K) P (MvPolynomial.aeval x)) q
  change MvPolynomial.aeval x (MvPolynomial.aeval P q) =
    MvPolynomial.aeval (fun j => MvPolynomial.aeval x (P j)) q at hcomp
  rw [hcomp]

private noncomputable def coordSubmodule (K : Type*) [Field K] {n : ℕ} (S : Finset (Fin n)) :
    Submodule K (Fin n → K) where
  carrier := coordSubspace K S
  add_mem' hx hy := mem_coordSubspace_iff.mpr fun j hj => by
    simp [mem_coordSubspace_iff.mp hx j hj, mem_coordSubspace_iff.mp hy j hj]
  zero_mem' := mem_coordSubspace_iff.mpr fun _ _ => rfl
  smul_mem' c x hx := mem_coordSubspace_iff.mpr fun j hj => by
    simp [mem_coordSubspace_iff.mp hx j hj]

/-- A chosen representative index in block `B` of the partition `π`. -/
noncomputable def partRep {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (B : π.parts) : Fin n :=
  (π.nonempty_of_mem_parts B.2).choose

/-- The chosen representative `partRep π B` lies in `B`. -/
theorem partRep_mem {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (B : π.parts) : partRep π B ∈ B.1 :=
  (π.nonempty_of_mem_parts B.2).choose_spec

/-- The block of `π` containing coordinate index `i`. -/
def partBlk {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) : π.parts :=
  ⟨π.part i, π.part_mem.mpr (Finset.mem_univ i)⟩

/-- If `i ∈ B`, then the block `partBlk π i` equals `B`. -/
theorem partBlk_eq {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    {B : π.parts} {i : Fin n} (hi : i ∈ B.1) : partBlk π i = B :=
  Subtype.ext (π.part_eq_of_mem B.2 hi)

/-- Every coordinate index `i` belongs to `partBlk π i`. -/
theorem mem_partBlk {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) : i ∈ (partBlk π i).1 :=
  π.mem_part_self.mpr (Finset.mem_univ i)

/-- The point with constant value `y B` on each block `B` lies in `partitionSpace K π`. -/
theorem blockPoint_mem {K : Type*} {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (y : π.parts → K) :
    (fun i => y (partBlk π i)) ∈ partitionSpace K π :=
  mem_partitionSpace_iff.mpr fun B hB i hi j hj => by
    rw [partBlk_eq π (B := ⟨B, hB⟩) hi, partBlk_eq π (B := ⟨B, hB⟩) hj]

/-- Every partition space $D_\pi \subseteq \mathbb{A}^n_K$ is Zariski-closed. -/
theorem isClosed_partitionSpace {K : Type*} [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    @IsClosed (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n))
      (partitionSpace K π) := by
  rw [← coe_partitionSubmodule]
  exact AlgebraicGeometry.isClosed_affineZariski_submodule (partitionSubmodule K π)

/-- Over an infinite field $K$, every partition space $D_\pi \subseteq \mathbb{A}^n_K$ is
Zariski-irreducible. -/
theorem isIrreducible_partitionSpace {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    @IsIrreducible (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n))
      (partitionSpace K π) := by
  rw [← coe_partitionSubmodule]
  exact AlgebraicGeometry.isIrreducible_affineZariski_submodule (partitionSubmodule K π)

/-- Every coordinate subspace $V_S \subseteq \mathbb{A}^n_K$ is Zariski-closed. -/
theorem isClosed_coordSubspace {K : Type*} [Field K] {n : ℕ} (S : Finset (Fin n)) :
    @IsClosed (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n))
      (coordSubspace K S) := by
  rw [coordSubspace_def]
  exact AlgebraicGeometry.isClosed_affineZariski_zeroLocus _

/-- Over an infinite field $K$, every coordinate subspace $V_S \subseteq \mathbb{A}^n_K$ is
Zariski-irreducible. -/
theorem isIrreducible_coordSubspace {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (S : Finset (Fin n)) :
    @IsIrreducible (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n))
      (coordSubspace K S) := by
  have h : (coordSubmodule K S : Set (Fin n → K)) = coordSubspace K S := rfl
  rw [← h]
  exact AlgebraicGeometry.isIrreducible_affineZariski_submodule (coordSubmodule K S)

/-- Over an infinite field $K$, the affine Zariski dimension of a partition space $D_\pi$ equals
its number of blocks $|\pi|$. -/
theorem affineDim_partitionSpace {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    affineDim (partitionSpace K π) = (π.parts.card : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin n → K) := AlgebraicGeometry.affineZariskiTopology K (Fin n)
  let _ : TopologicalSpace (π.parts → K) := AlgebraicGeometry.affineZariskiTopology K π.parts
  let toFun : {x // x ∈ partitionSpace K π} → (π.parts → K) := fun x B => x.1 (partRep π B)
  let invFun : (π.parts → K) → {x // x ∈ partitionSpace K π} := fun y =>
    ⟨fun i => y (partBlk π i), blockPoint_mem π y⟩
  have hto : Continuous toFun := by
    have h : Continuous (fun x : Fin n → K => fun B : π.parts => x (partRep π B)) := by
      simpa using continuous_affineZariski_poly (K := K)
        (fun B : π.parts => (MvPolynomial.X (partRep π B) : MvPolynomial (Fin n) K))
    exact h.comp continuous_subtype_val
  have hinv : Continuous invFun := by
    refine Continuous.subtype_mk ?_ _
    simpa using continuous_affineZariski_poly (K := K)
      (fun i : Fin n => (MvPolynomial.X (partBlk π i) : MvPolynomial π.parts K))
  let e : {x // x ∈ partitionSpace K π} ≃ₜ (π.parts → K) :=
    { toFun := toFun, invFun := invFun
      left_inv := fun x => Subtype.ext <| funext fun i =>
        mem_partitionSpace_iff.mp x.2 _ (partBlk π i).2 _ (partRep_mem π _) _ (mem_partBlk π i)
      right_inv := fun y => funext fun B => by simp [toFun, invFun, partBlk_eq π (partRep_mem π B)]
      continuous_toFun := hto, continuous_invFun := hinv }
  calc
    affineDim (partitionSpace K π)
        = @topologicalKrullDim (π.parts → K) (AlgebraicGeometry.affineZariskiTopology K π.parts) :=
      e.isHomeomorph.topologicalKrullDim_eq
    _ = (Nat.card π.parts : WithBot ℕ∞) :=
      topologicalKrullDim_affineZariski_eq
    _ = (π.parts.card : WithBot ℕ∞) := by simp

/-- Over an infinite field $K$, the affine Zariski dimension of a coordinate subspace $V_S$ equals
$|S|$. -/
theorem affineDim_coordSubspace {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (S : Finset (Fin n)) :
    affineDim (coordSubspace K S) = (S.card : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin n → K) := AlgebraicGeometry.affineZariskiTopology K (Fin n)
  let _ : TopologicalSpace (S → K) := AlgebraicGeometry.affineZariskiTopology K S
  let toFun : {x // x ∈ coordSubspace K S} → (S → K) := fun x i => x.1 i.1
  let invFun : (S → K) → {x // x ∈ coordSubspace K S} := fun y =>
    ⟨fun j => if h : j ∈ S then y ⟨j, h⟩ else 0,
      mem_coordSubspace_iff.mpr fun j hj => by simp [hj]⟩
  have hto : Continuous toFun := by
    have h : Continuous (fun x : Fin n → K => fun i : S => x i.1) := by
      simpa using continuous_affineZariski_poly (K := K)
        (fun i : S => (MvPolynomial.X i.1 : MvPolynomial (Fin n) K))
    exact h.comp continuous_subtype_val
  have hinv : Continuous invFun := by
    refine Continuous.subtype_mk ?_ _
    let P : Fin n → MvPolynomial S K := fun j => if h : j ∈ S then MvPolynomial.X ⟨j, h⟩ else 0
    have h : Continuous (fun y : S → K => fun j : Fin n => MvPolynomial.aeval y (P j)) :=
      continuous_affineZariski_poly (K := K) P
    have hfun : (fun y : S → K => fun j : Fin n => MvPolynomial.aeval y (P j)) =
        fun y j => if h : j ∈ S then y ⟨j, h⟩ else 0 := by
      funext y j; dsimp [P]; split_ifs <;> simp
    rw [hfun] at h
    exact h
  let e : {x // x ∈ coordSubspace K S} ≃ₜ (S → K) :=
    { toFun := toFun, invFun := invFun
      left_inv := fun x => Subtype.ext <| funext fun j => by
        by_cases hj : j ∈ S
        · simp [toFun, invFun, hj]
        · simp [invFun, hj, mem_coordSubspace_iff.mp x.2 j hj]
      right_inv := fun y => funext fun i => by simp [toFun, invFun, i.2]
      continuous_toFun := hto, continuous_invFun := hinv }
  calc
    affineDim (coordSubspace K S)
        = @topologicalKrullDim (S → K) (AlgebraicGeometry.affineZariskiTopology K S) :=
      e.isHomeomorph.topologicalKrullDim_eq
    _ = (Nat.card S : WithBot ℕ∞) := topologicalKrullDim_affineZariski_eq
    _ = (S.card : WithBot ℕ∞) := by simp

/-- Over an infinite field $K$, the single-large-block space associated to a proper subset
$S \subsetneq [n]$ has affine Zariski dimension $|S| + 1$. -/
theorem affineDim_singleLargeBlockSpace {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (S : Finset (Fin n)) (hS : S ≠ Finset.univ) :
    affineDim (singleLargeBlockSpace K S) = ((S.card + 1 : ℕ) : WithBot ℕ∞) := by
  rw [← partitionSpace_singleLargeBlockPartition K S hS, affineDim_partitionSpace,
    card_parts_singleLargeBlockPartition S hS]

/-- Two set partitions of $[n]$ with the same number of blocks whose partition spaces satisfy
$D_{\pi_1} \subseteq D_{\pi_2}$ must be equal. -/
theorem eq_of_partitionSpace_subset_of_card_eq {K : Type*} [Field K] {n : ℕ}
    {π₁ π₂ : Finpartition (Finset.univ : Finset (Fin n))}
    (hcard : π₁.parts.card = π₂.parts.card)
    (hsub : partitionSpace K π₁ ⊆ partitionSpace K π₂) :
    π₁ = π₂ := by
  have hind : ∀ A ∈ π₁.parts, (fun i : Fin n => if i ∈ A then (1 : K) else 0) ∈
      partitionSpace K π₁ := fun A hA => mem_partitionSpace_iff.mpr fun C hC i hi j hj => by
    by_cases hCA : C = A
    · subst hCA; simp [hi, hj]
    · have hdisj : Disjoint C A := π₁.supIndep.pairwiseDisjoint hC hA hCA
      simp [Finset.disjoint_left.mp hdisj hi, Finset.disjoint_left.mp hdisj hj]
  have hcontain : ∀ B ∈ π₂.parts, ∃ A ∈ π₁.parts, B ⊆ A := by
    intro B hB
    obtain ⟨b, hb⟩ := π₂.nonempty_of_mem_parts hB
    refine ⟨π₁.part b, π₁.part_mem.mpr (Finset.mem_univ b), fun j hj => ?_⟩
    have hf := mem_partitionSpace_iff.mp
      (hsub (hind _ (π₁.part_mem.mpr (Finset.mem_univ b)))) B hB j hj b hb
    have hbA : b ∈ π₁.part b := π₁.mem_part_self.mpr (Finset.mem_univ b)
    simp only [hbA, ↓reduceIte] at hf
    by_contra hjA
    simp only [hjA, ↓reduceIte] at hf
    exact zero_ne_one hf
  let g : π₂.parts → π₁.parts := fun B =>
    ⟨(hcontain B.1 B.2).choose, (hcontain B.1 B.2).choose_spec.1⟩
  have hg_sub : ∀ B : π₂.parts, B.1 ⊆ (g B).1 := fun B => (hcontain B.1 B.2).choose_spec.2
  have hg_surj : Function.Surjective g := fun A => by
    obtain ⟨a, ha⟩ := π₁.nonempty_of_mem_parts A.2
    refine ⟨partBlk π₂ a, Subtype.ext ?_⟩
    exact π₁.eq_of_mem_parts (g _).2 A.2 (hg_sub _ (mem_partBlk π₂ a)) ha
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, by simp [Fintype.card_coe, hcard]⟩
  have hg_eq : ∀ B : π₂.parts, B.1 = (g B).1 := fun B =>
    Finset.Subset.antisymm (hg_sub B) fun a ha => by
      have hgg : g (partBlk π₂ a) = g B :=
        Subtype.ext (π₁.eq_of_mem_parts (g _).2 (g B).2 (hg_sub _ (mem_partBlk π₂ a)) ha)
      exact (hg_bij.1 hgg) ▸ mem_partBlk π₂ a
  ext B
  refine ⟨fun hB => ?_, fun hB => ?_⟩
  · obtain ⟨B₂, hB₂⟩ := hg_surj ⟨B, hB⟩
    have : B = B₂.1 := by rw [hg_eq B₂, hB₂]
    exact this ▸ B₂.2
  · have : B = (g ⟨B, hB⟩).1 := hg_eq ⟨B, hB⟩
    exact this ▸ (g ⟨B, hB⟩).2

/-- A subset covered by $r$-block partition spaces has affine Zariski dimension at most $r$. -/
theorem affineDim_le_of_subset_iUnion_partitionSpace {K : Type*} [Field K] [Infinite K]
    {n r : ℕ} {Z : Set (Fin n → K)}
    (hcov : Z ⊆ ⋃ π : {π : Finpartition (Finset.univ : Finset (Fin n)) // π.parts.card = r},
      partitionSpace K π.1) :
    affineDim Z ≤ (r : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin n → K) := AlgebraicGeometry.affineZariskiTopology K (Fin n)
  refine (topologicalKrullDim_iUnion_le
    (fun π : {π : Finpartition (Finset.univ : Finset (Fin n)) // π.parts.card = r} =>
      isClosed_partitionSpace (K := K) π.1) hcov).trans ?_
  refine iSup_le fun π => ?_
  change affineDim (partitionSpace K π.1) ≤ (r : WithBot ℕ∞)
  rw [affineDim_partitionSpace, π.2]

private lemma isIrreducible_subset_iUnion_closed {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {F : ι → Set X} (hF : ∀ i, IsClosed (F i)) {U : Set X} (hU : IsIrreducible U)
    (hcov : U ⊆ ⋃ i, F i) : ∃ i, U ⊆ F i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have haux : ∀ S : Finset ι, U ⊆ ⋃ i ∈ S, F i → ∃ i ∈ S, U ⊆ F i := fun S => by
    induction S using Finset.induction_on with
    | empty => intro hsub; obtain ⟨x, hx⟩ := hU.nonempty; simpa using hsub hx
    | @insert a s ha ih =>
      intro hsub
      have hsub' : U ⊆ F a ∪ ⋃ i ∈ s, F i := fun x hx => by
        have hmem := hsub hx
        simp only [Set.mem_iUnion, Finset.mem_insert] at hmem
        rcases hmem with ⟨i, rfl | his, hxi⟩
        · exact Or.inl hxi
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, his, hxi⟩)
      have hcl : IsClosed (⋃ i ∈ s, F i) := isClosed_biUnion_finset fun i _ => hF i
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hU.isPreirreducible
          _ _ (hF a) hcl hsub' with hFa | hs
      · exact ⟨a, Finset.mem_insert_self a s, hFa⟩
      · obtain ⟨i, his, hi⟩ := ih hs; exact ⟨i, Finset.mem_insert_of_mem his, hi⟩
  obtain ⟨i, _, hi⟩ := haux Finset.univ (by simpa using hcov)
  exact ⟨i, hi⟩

private lemma isIrreducible_preimage_subtypeVal {X : Type*} [TopologicalSpace X]
    {V W : Set X} (hW : IsIrreducible W) (hWV : W ⊆ V) :
    IsIrreducible (((↑) : {x // x ∈ V} → X) ⁻¹' W) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hW.nonempty; exact ⟨⟨x, hWV hx⟩, hx⟩
  · intro u v hu hv hAu hAv
    obtain ⟨u', hu', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hu
    obtain ⟨v', hv', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hv
    obtain ⟨x, hxA, hxu⟩ := hAu; obtain ⟨y, hyA, hyv⟩ := hAv
    obtain ⟨z, hzW, hzu, hzv⟩ := hW.isPreirreducible u' v' hu' hv' ⟨x.1, hxA, hxu⟩ ⟨y.1, hyA, hyv⟩
    exact ⟨⟨z, hWV hzW⟩, hzW, hzu, hzv⟩

private lemma chain_length_succ_le_affineDim_of_ssubset {K : Type*} [Field K] {n : ℕ}
    {Z V : Set (Fin n → K)}
    (hZ : @IsClosed (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n)) Z)
    (hV_irr : @IsIrreducible (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n)) V)
    (s : LTSeries (@IrreducibleCloseds {x // x ∈ Z}
      (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology K (Fin n)))))
    (htop_ssub : Subtype.val '' (s (Fin.last s.length) : Set {x // x ∈ Z}) ⊂ V) :
    ((s.length + 1 : ℕ) : WithBot ℕ∞) ≤ affineDim V := by
  let _ : TopologicalSpace (Fin n → K) := AlgebraicGeometry.affineZariskiTopology K (Fin n)
  have hsubV : ∀ i : Fin (s.length + 1), Subtype.val '' (s i : Set {x // x ∈ Z}) ⊆ V := fun i =>
    (Set.image_mono (s.monotone (Fin.le_last i))).trans htop_ssub.1
  let mapElem : Fin (s.length + 1) → IrreducibleCloseds {x // x ∈ V} := fun i =>
    { carrier := Subtype.val ⁻¹' (Subtype.val '' (s i : Set {x // x ∈ Z}))
      isIrreducible' := isIrreducible_preimage_subtypeVal
        ((s i).isIrreducible.image Subtype.val continuous_subtype_val.continuousOn) (hsubV i)
      isClosed' := by
        obtain ⟨F, hF, hFs⟩ := isClosed_induced_iff.mp (s i).isClosed
        have himg : Subtype.val '' (s i : Set {x // x ∈ Z}) = Z ∩ F := by
          ext x; constructor
          · rintro ⟨⟨y, hyZ⟩, hy, rfl⟩; rw [← hFs] at hy; exact ⟨hyZ, hy⟩
          · rintro ⟨hxZ, hxF⟩; refine ⟨⟨x, hxZ⟩, ?_, rfl⟩; rw [← hFs]; exact hxF
        rw [himg]
        exact (hZ.inter hF).preimage continuous_subtype_val }
  let topElem : IrreducibleCloseds {x // x ∈ V} :=
    { carrier := Set.univ
      isIrreducible' := by
        simpa [Set.preimage_eq_univ_iff] using
          isIrreducible_preimage_subtypeVal hV_irr Set.Subset.rfl
      isClosed' := isClosed_univ }
  let c : LTSeries (IrreducibleCloseds {x // x ∈ V}) :=
    { length := s.length + 1
      toFun := Fin.snoc mapElem topElem
      step := fun i => by
        by_cases hi : (i : ℕ) < s.length
        · have hi1 : (i.castSucc : Fin (s.length + 2)) =
              (⟨i, by omega⟩ : Fin (s.length + 1)).castSucc := rfl
          have hi2 : (i.succ : Fin (s.length + 2)) =
              (⟨i + 1, by omega⟩ : Fin (s.length + 1)).castSucc := rfl
          rw [hi1, hi2, Fin.snoc_castSucc, Fin.snoc_castSucc]
          have hlt : s ⟨i, by omega⟩ < s ⟨i + 1, by omega⟩ :=
            s.strictMono (by change (i : ℕ) < i + 1; omega)
          refine lt_of_le_of_ne (Set.preimage_mono (Set.image_mono hlt.le)) fun heq => hlt.ne ?_
          apply IrreducibleCloseds.ext
          refine Set.Subset.antisymm hlt.le fun x hx => ?_
          have hmem := (Set.ext_iff.mp heq
            ⟨x.1, hsubV ⟨i + 1, by omega⟩ ⟨x, hx, rfl⟩⟩).mpr ⟨x, hx, rfl⟩
          obtain ⟨x', hx', hxx'⟩ := hmem
          exact Subtype.ext hxx' ▸ hx'
        · have hil : (i : ℕ) = s.length := by omega
          have hi1 : i.castSucc = (Fin.last s.length).castSucc := by ext; simpa using hil
          have hi2 : i.succ = Fin.last (s.length + 1) := by ext; simp [hil]
          rw [hi1, hi2, Fin.snoc_castSucc, Fin.snoc_last]
          refine lt_of_le_of_ne (Set.subset_univ _) fun heq => htop_ssub.2 fun v hv => ?_
          have : (⟨v, hv⟩ : {x // x ∈ V}) ∈ (mapElem (Fin.last s.length) : Set {x // x ∈ V}) := by
            rw [heq]; trivial
          exact this }
  exact Order.LTSeries.length_le_krullDim c

/-- A proper Zariski-closed irreducible subset of a Zariski-closed irreducible set of dimension $r$
has strictly smaller affine Zariski dimension. -/
theorem strict_lt_affineDim_of_ssubset_closed_irreducible {K : Type*} [Field K] {n r : ℕ}
    {T V : Set (Fin n → K)}
    (hssub : T ⊂ V)
    (hT_closed : @IsClosed (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n)) T)
    (hT_irr : @IsIrreducible (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n)) T)
    (hV_irr : @IsIrreducible (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n)) V)
    (hV_dim : affineDim V = (r : WithBot ℕ∞)) :
    affineDim T < (r : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin n → K) := AlgebraicGeometry.affineZariskiTopology K (Fin n)
  have hstep : ∀ s : LTSeries (IrreducibleCloseds {x // x ∈ T}),
      ((s.length + 1 : ℕ) : WithBot ℕ∞) ≤ (r : WithBot ℕ∞) := fun s =>
    (chain_length_succ_le_affineDim_of_ssubset hT_closed hV_irr s
      (lt_of_le_of_lt (Subtype.coe_image_subset T _) hssub)).trans_eq hV_dim
  have hrpos : 1 ≤ r := by
    let s0 : LTSeries (IrreducibleCloseds {x // x ∈ T}) :=
      { length := 0
        toFun := fun _ =>
          { carrier := Set.univ
            isIrreducible' := by
              simpa [Set.preimage_eq_univ_iff] using
                isIrreducible_preimage_subtypeVal hT_irr Set.Subset.rfl
            isClosed' := isClosed_univ }
        step := fun i => Fin.elim0 i }
    exact_mod_cast hstep s0
  change (⨆ s : LTSeries (IrreducibleCloseds {x // x ∈ T}), (s.length : WithBot ℕ∞)) <
    (r : WithBot ℕ∞)
  have hlt : ((r - 1 : ℕ) : WithBot ℕ∞) < (r : WithBot ℕ∞) := by
    exact_mod_cast Nat.sub_lt hrpos Nat.zero_lt_one
  refine lt_of_le_of_lt (iSup_le fun s => ?_) hlt
  have hle : s.length + 1 ≤ r := by exact_mod_cast hstep s
  exact_mod_cast (show s.length ≤ r - 1 by omega)

/-- Component-cover principle (`main.tex:335-337`): if a Zariski-closed set $Z$ is covered by
$r$-block partition spaces, its $r$-dimensional irreducible components are precisely those
$r$-block partition spaces contained in $Z$. -/
theorem mem_extremalComponents_iff_of_subset_iUnion_partitionSpace {K : Type*} [Field K]
    [Infinite K] {n r : ℕ} {Z T : Set (Fin n → K)}
    (hZ : @IsClosed (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n)) Z)
    (hcov : Z ⊆ ⋃ π : {π : Finpartition (Finset.univ : Finset (Fin n)) // π.parts.card = r},
      partitionSpace K π.1) :
    (T ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents Z ∧
        affineDim T = (r : WithBot ℕ∞)) ↔
      ∃ π : Finpartition (Finset.univ : Finset (Fin n)),
        π.parts.card = r ∧ partitionSpace K π ⊆ Z ∧ T = partitionSpace K π := by
  let _ : TopologicalSpace (Fin n → K) := AlgebraicGeometry.affineZariskiTopology K (Fin n)
  constructor
  · rintro ⟨hTcomp, hTdim⟩
    rw [AlgebraicGeometry.mem_affineZariskiIrreducibleComponents_iff] at hTcomp
    have hT_closed : IsClosed T := by
      have hcl_le := hTcomp.2 (closure T) (closure_minimal hTcomp.1.1 hZ) hTcomp.1.2.closure
        subset_closure
      exact closure_eq_iff_isClosed.mp (hcl_le.antisymm subset_closure)
    obtain ⟨⟨π, hπr⟩, hTπ⟩ := isIrreducible_subset_iUnion_closed
      (fun π : {π : Finpartition (Finset.univ : Finset (Fin n)) // π.parts.card = r} =>
        isClosed_partitionSpace (K := K) π.1)
      hTcomp.1.2 (hTcomp.1.1.trans hcov)
    have hTeq : T = partitionSpace K π := by
      by_contra hne
      have hlt := strict_lt_affineDim_of_ssubset_closed_irreducible
        (lt_of_le_of_ne hTπ hne) hT_closed hTcomp.1.2 (isIrreducible_partitionSpace π)
        (by rw [affineDim_partitionSpace, hπr])
      exact (ne_of_lt hlt) hTdim
    exact ⟨π, hπr, hTeq ▸ hTcomp.1.1, hTeq⟩
  · rintro ⟨π, hπr, hπZ, rfl⟩
    refine ⟨?_, by rw [affineDim_partitionSpace, hπr]⟩
    rw [AlgebraicGeometry.mem_affineZariskiIrreducibleComponents_iff]
    refine ⟨⟨hπZ, isIrreducible_partitionSpace π⟩, fun U hUZ hUirr hπU => ?_⟩
    obtain ⟨⟨π', hπ'r⟩, hUπ'⟩ := isIrreducible_subset_iUnion_closed
      (fun π : {π : Finpartition (Finset.univ : Finset (Fin n)) // π.parts.card = r} =>
        isClosed_partitionSpace (K := K) π.1)
      hUirr (hUZ.trans hcov)
    exact (eq_of_partitionSpace_subset_of_card_eq (hπr.trans hπ'r.symm) (hπU.trans hUπ')) ▸ hUπ'

/-- Dimension dichotomy (`main.tex:333-344`): if $Z$ is Zariski-closed, covered by $r$-block
partition spaces ($r \ge 1$), and contains an $(r-1)$-dimensional coordinate subspace, then
$\dim Z = r$ if some $r$-block partition space lies in $Z$, and $\dim Z = r - 1$ otherwise. -/
theorem affineDim_eq_of_subset_iUnion_partitionSpace {K : Type*} [Field K] [Infinite K]
    {n r : ℕ} (hr : 1 ≤ r) {Z : Set (Fin n → K)}
    [Decidable (∃ π : Finpartition (Finset.univ : Finset (Fin n)),
      π.parts.card = r ∧ partitionSpace K π ⊆ Z)]
    (hZ : @IsClosed (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n)) Z)
    (hcov : Z ⊆ ⋃ π : {π : Finpartition (Finset.univ : Finset (Fin n)) // π.parts.card = r},
      partitionSpace K π.1)
    (hlow : ∃ S : Finset (Fin n), S.card = r - 1 ∧ coordSubspace K S ⊆ Z) :
    affineDim Z =
      if (∃ π : Finpartition (Finset.univ : Finset (Fin n)),
          π.parts.card = r ∧ partitionSpace K π ⊆ Z) then
        (r : WithBot ℕ∞)
      else ((r - 1 : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin n → K) := AlgebraicGeometry.affineZariskiTopology K (Fin n)
  split_ifs with hex
  · obtain ⟨π, hπr, hπZ⟩ := hex
    refine le_antisymm (affineDim_le_of_subset_iUnion_partitionSpace hcov) ?_
    have hge := topologicalKrullDim_subspace_mono hπZ
    change affineDim (partitionSpace K π) ≤ affineDim Z at hge
    rwa [affineDim_partitionSpace, hπr] at hge
  · refine le_antisymm ?_ ?_
    · change (⨆ s : LTSeries (IrreducibleCloseds {x // x ∈ Z}), (s.length : WithBot ℕ∞)) ≤
        ((r - 1 : ℕ) : WithBot ℕ∞)
      refine iSup_le fun s => ?_
      let U : Set (Fin n → K) := Subtype.val '' (s (Fin.last s.length) : Set {x // x ∈ Z})
      have hU_sub : U ⊆ Z := Subtype.coe_image_subset Z _
      have hU_irr : IsIrreducible U :=
        (s (Fin.last s.length)).isIrreducible.image Subtype.val continuous_subtype_val.continuousOn
      obtain ⟨⟨π, hπr⟩, hUπ⟩ := isIrreducible_subset_iUnion_closed
        (fun π : {π : Finpartition (Finset.univ : Finset (Fin n)) // π.parts.card = r} =>
          isClosed_partitionSpace (K := K) π.1)
        hU_irr (hU_sub.trans hcov)
      have hUne : U ≠ partitionSpace K π := fun h => hex ⟨π, hπr, h ▸ hU_sub⟩
      have hle := chain_length_succ_le_affineDim_of_ssubset hZ (isIrreducible_partitionSpace π) s
        (lt_of_le_of_ne hUπ hUne)
      rw [affineDim_partitionSpace, hπr] at hle
      have hnat : s.length + 1 ≤ r := by exact_mod_cast hle
      exact_mod_cast (show s.length ≤ r - 1 by omega)
    · obtain ⟨S, hScard, hSZ⟩ := hlow
      have hge := topologicalKrullDim_subspace_mono hSZ
      change affineDim (coordSubspace K S) ≤ affineDim Z at hge
      rwa [affineDim_coordSubspace, hScard] at hge

/-! ## Part B: Coordinate Subspace Containment -/

/-- Every coordinate subspace $V_S$ with $|S| + q < d$ lies in $Z_{q+1}(e_d)$
(`main.tex:333-334, 357-358`). -/
theorem coordSubspace_subset_multLocus {K : Type*} [Field K] {n d q : ℕ}
    {S : Finset (Fin n)} (hS : S.card + q < d) :
    coordSubspace K S ⊆ multLocus K n d (q + 1) := by
  intro x hx
  rw [mem_multLocus_iff]
  intro I hI
  rw [pderivFinset_esymm_of_le (by omega : I.card ≤ d), esymmSubset_def, map_sum]
  refine Finset.sum_eq_zero fun J hJ => ?_
  have hJcard : J.card = d - I.card := (Finset.mem_powersetCard.mp hJ).2
  have hnot : ¬ J ⊆ S := fun hsub => by have := Finset.card_le_card hsub; omega
  obtain ⟨j, hjJ, hjS⟩ := Finset.not_subset.mp hnot
  rw [map_prod]
  exact Finset.prod_eq_zero hjJ (by simpa using mem_coordSubspace_iff.mp hx j hjS)

/-- Every coordinate subspace $V_S$ with $|S| + q < d$ lies in $C_q(e_d)$
(`main.tex:333-334, 357-358`). -/
theorem coordSubspace_subset_derivLocus {K : Type*} [Field K] {n d q : ℕ}
    {S : Finset (Fin n)} (hS : S.card + q < d) :
    coordSubspace K S ⊆ derivLocus K n d q :=
  (coordSubspace_subset_multLocus hS).trans (multLocus_subset_derivLocus K n d q)


end Papers.arxiv_2610_00259
