module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Henheik, Marius Lemm, Tom Wessel,
   "Response theory at low temperature for weakly interacting quantum spin systems",
   arXiv:2610.25249 (v1), https://arxiv.org/abs/2610.25249. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25249.WeaklyInteractingLI
public import PaperLib.Probability.StatisticalMechanics.PolymerExpansion

/-!
# Product-Basis Trace Factorization for Multi-Slice Cluster Expansions

This module formalizes the exact product-basis trace factorization
(`ProductBasisTraceFactorization`) for multi-slice Duhamel/Möbius cluster expansions of
`WeaklyInteractingSystem` (`arXiv:2610.25249v1`), under standard Lean axioms:

- **Product-basis trace factorization (`trace_sliceProd_eq_prod_polymerWeight`,
  `trace_sliceProd_mul_localEmbed_eq`)**:
  conjugates multi-slice cluster products by the product eigenbasis `productUnitary`, proving
  exact factorization of `trace (sliceProd ...)` into products of `polymerWeight` and
  `polymerKernel` for all `M ≥ 1`.
- **Gibbs expectation cluster-ratio formula (`trace_exp_eq_polymerPartitionZ`,
  `gibbs_trace_eq_sum_polymerKernel_ratio`)**:
  expresses `tr(e^{-\beta H_0^Y})` as `polymerPartitionZ` and `tr(\rho_\beta^Y A)` as a sum over
  boundary-touching compatible polymer sets weighted by `polymerKernel` and partition-function
  ratios.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_25249

open Complex Finset Matrix NormedSpace SimpleGraph TauCeti.QuantumSpin
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

/-- Local decidable equality instance for space-time cells. -/
local instance instDecidableEqSpaceTimeCellConv {D : ℕ} (Λ : Finset (Fin D → ℤ)) (M : ℕ) :
    DecidableEq (SpaceTimeCell Λ M) :=
  inferInstanceAs (DecidableEq ((Fin M × Λ) ⊕ (Fin M × Λ)))

/-! ### 1. Product-Basis Trace Factorization -/

section ProductBasisTraceFactorization

private lemma mem_bulkSupp_iff' {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ) (U : Finset Λ) (z : Λ) :
    z ∈ bulkSupp Λ R U ↔ ∃ x ∈ U, z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x := by
  change z ∈ U.biUnion (fun x => graphBall (latticeInducedGraph Λ) (R : ℝ) x) ↔ _
  exact Finset.mem_biUnion

private lemma polymers_subset_univ {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ) (Y : Finset Λ) :
    Polymers Λ R M Y ⊆ Polymers Λ R M Finset.univ := fun γ hγ => by
  have hm := (mem_Polymers_iff Λ R M Y γ).mp hγ
  refine (mem_Polymers_iff Λ R M Finset.univ γ).mpr ⟨fun c hc => ?_, hm.2⟩
  have hcv := hm.1 hc; rw [validCells_def] at hcv ⊢
  rcases Finset.mem_union.mp hcv with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
    have hbp := (mem_bulkSites_iff Λ R Y p.2).mp (Finset.mem_product.mp hp).2
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr
      ⟨Finset.mem_univ _, (mem_bulkSites_iff Λ R Finset.univ p.2).mpr
        ⟨Finset.mem_univ _, hbp.2.1, Finset.subset_univ _⟩⟩, rfl⟩)
  · rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)

private def conjProd {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) (Y : Finset Λ)
    (B : LocalAlg (Fin q) Y) : LocalAlg (Fin q) Y :=
  (productUnitary sys Y)ᴴ * B * productUnitary sys Y

private lemma conjProd_one {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) (Y : Finset Λ) :
    conjProd sys Y 1 = 1 := by
  dsimp only [conjProd]; rw [Matrix.mul_one]
  exact Unitary.coe_star_mul_self ⟨productUnitary sys Y, productUnitary_mem_unitaryGroup sys Y⟩

private lemma conjProd_mul {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) (Y : Finset Λ)
    (B₁ B₂ : LocalAlg (Fin q) Y) :
    conjProd sys Y (B₁ * B₂) = conjProd sys Y B₁ * conjProd sys Y B₂ := by
  dsimp only [conjProd]
  have hUU : productUnitary sys Y * (productUnitary sys Y)ᴴ = 1 :=
    Unitary.coe_mul_star_self ⟨productUnitary sys Y, productUnitary_mem_unitaryGroup sys Y⟩
  calc (productUnitary sys Y)ᴴ * (B₁ * B₂) * productUnitary sys Y
      = (productUnitary sys Y)ᴴ * B₁ * (productUnitary sys Y * (productUnitary sys Y)ᴴ) *
          B₂ * productUnitary sys Y := by rw [hUU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

private lemma conjProd_sliceProd {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) (Y : Finset Λ) :
    ∀ (M : ℕ) (f : Fin M → LocalAlg (Fin q) Y),
      conjProd sys Y (sliceProd M f) = sliceProd M (fun m => conjProd sys Y (f m))
  | 0, _ => by simp only [sliceProd_zero, conjProd_one]
  | M + 1, f => by simp only [sliceProd_succ, conjProd_mul, conjProd_sliceProd sys Y M]

private lemma trace_conjProd {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) (Y : Finset Λ) (B : LocalAlg (Fin q) Y) :
    (conjProd sys Y B).trace = B.trace := by
  dsimp only [conjProd]
  have hUU : productUnitary sys Y * (productUnitary sys Y)ᴴ = 1 :=
    Unitary.coe_mul_star_self ⟨productUnitary sys Y, productUnitary_mem_unitaryGroup sys Y⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]

private lemma localEmbed_trans' {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    {X Y Z : Finset Λ} (h₁ : X ⊆ Y) (h₂ : Y ⊆ Z) (A : LocalAlg S X) :
    localEmbed h₂ (localEmbed h₁ A) = localEmbed (h₁.trans h₂) A := by
  simp only [localEmbed_def, inclusion_inclusion]

private lemma onSiteProdOp_mul {D q : ℕ} {Λ : Finset (Fin D → ℤ)}
    (f g : Λ → Matrix (Fin q) (Fin q) ℂ) (S : Finset Λ) :
    onSiteProdOp f S * onSiteProdOp g S = onSiteProdOp (fun z => f z * g z) S := by
  ext σ τ
  rw [Matrix.mul_apply, onSiteProdOp_apply]
  simp_rw [onSiteProdOp_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun (z : S) (c : Fin q) => f z.1 (σ z) c * g z.1 c (τ z)).symm

private lemma conjProd_localEmbed {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) {S Y : Finset Λ} (hSY : S ⊆ Y)
    (B : LocalAlg (Fin q) S) :
    conjProd sys Y (localEmbed hSY B) = localEmbed hSY (conjProd sys S B) := by
  let e := configurationEquiv (S := Fin q) hSY
  have hprod_split : ∀ (ρ τ : Y → Fin q),
      productUnitary sys Y ρ τ =
        productUnitary sys S (Finset.restrict₂ (π := fun _ => Fin q) hSY ρ)
          (Finset.restrict₂ (π := fun _ => Fin q) hSY τ) *
        ∏ z : {z : Y // z.1 ∉ S}, onSiteBasisUnitary sys z.1.1.1 (ρ z.1) (τ z.1) := fun ρ τ => by
    rw [productUnitary_apply, productUnitary_apply,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun z : Y => z.1 ∈ S)]
    congr 1
    · exact (Finset.prod_bij (fun (z : S) _ => (⟨z.1, hSY z.2⟩ : Y))
        (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩)
        (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun w hw => ⟨⟨w.1, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
    · exact (Finset.prod_bij (fun (z : {z : Y // z.1 ∉ S}) _ => z.1)
        (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun w hw => ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
  ext σ τ; dsimp only [conjProd]; rw [Matrix.mul_apply, localEmbed_apply]
  simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, localEmbed_apply]
  have hL : (∑ x : Y → Fin q, (∑ y : Y → Fin q, star (productUnitary sys Y y σ) *
        if ∀ z : Y, z.1 ∉ S → y z = x z then
          B (Finset.restrict₂ (π := fun _ => Fin q) hSY y)
            (Finset.restrict₂ (π := fun _ => Fin q) hSY x) else 0) *
        productUnitary sys Y x τ) =
      (∑ ρ₁ : S → Fin q, ∑ ρ₂ : S → Fin q,
        star (productUnitary sys S ρ₁ (Finset.restrict₂ (π := fun _ => Fin q) hSY σ)) * B ρ₁ ρ₂ *
          productUnitary sys S ρ₂ (Finset.restrict₂ (π := fun _ => Fin q) hSY τ)) *
      (∑ ζ : {z : Y // z.1 ∉ S} → Fin q, ∏ z : {z : Y // z.1 ∉ S},
        star (onSiteBasisUnitary sys z.1.1.1 (ζ z) (σ z.1)) *
          onSiteBasisUnitary sys z.1.1.1 (ζ z) (τ z.1)) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hinner : ∀ (ρ₂ : S → Fin q) (ζ₂ : {z : Y // z.1 ∉ S} → Fin q),
        (∑ y : Y → Fin q, star (productUnitary sys Y y σ) *
          if ∀ z : Y, z.1 ∉ S → y z = e.symm (ρ₂, ζ₂) z then
            B (Finset.restrict₂ (π := fun _ => Fin q) hSY y)
              (Finset.restrict₂ (π := fun _ => Fin q) hSY (e.symm (ρ₂, ζ₂))) else 0) *
          productUnitary sys Y (e.symm (ρ₂, ζ₂)) τ =
        (∑ ρ₁ : S → Fin q,
          star (productUnitary sys S ρ₁ (Finset.restrict₂ (π := fun _ => Fin q) hSY σ)) * B ρ₁ ρ₂ *
            productUnitary sys S ρ₂ (Finset.restrict₂ (π := fun _ => Fin q) hSY τ)) *
        (∏ z : {z : Y // z.1 ∉ S}, star (onSiteBasisUnitary sys z.1.1.1 (ζ₂ z) (σ z.1)) *
          onSiteBasisUnitary sys z.1.1.1 (ζ₂ z) (τ z.1)) := fun ρ₂ ζ₂ => by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
      have hrest : ∀ ρ ζ,
          Finset.restrict₂ (π := fun _ => Fin q) hSY (e.symm (ρ, ζ)) = ρ := fun ρ ζ =>
        funext fun s =>
          configurationEquiv_symm_apply_of_mem hSY (ρ, ζ) (i := ⟨s.1, hSY s.2⟩) s.2
      have hagree : ∀ ρ₁ ζ₁, (∀ z : Y, z.1 ∉ S → e.symm (ρ₁, ζ₁) z = e.symm (ρ₂, ζ₂) z) ↔
          ζ₁ = ζ₂ := fun ρ₁ ζ₁ =>
        ⟨fun H => funext fun z => by
          have hz := H z.1 z.2
          rwa [configurationEquiv_symm_apply_of_notMem hSY _ z.2,
            configurationEquiv_symm_apply_of_notMem hSY _ z.2] at hz,
         fun hζ z hz => by
          rw [configurationEquiv_symm_apply_of_notMem hSY _ hz,
            configurationEquiv_symm_apply_of_notMem hSY _ hz, hζ]⟩
      have hnotmem_apply : ∀ ρ ζ (z : {z : Y // z.1 ∉ S}), e.symm (ρ, ζ) z.1 = ζ z :=
        fun ρ ζ z => configurationEquiv_symm_apply_of_notMem hSY (ρ, ζ) z.2
      rw [Finset.sum_eq_single ζ₂]
      · simp only [hagree, ↓reduceIte, hrest, hprod_split, star_mul', hnotmem_apply]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ρ₁ _ => ?_
        rw [star_prod]
        calc (star (productUnitary sys S ρ₁ (Finset.restrict₂ (π := fun _ => Fin q) hSY σ)) *
                ∏ x, star (onSiteBasisUnitary sys x.1.1.1 (ζ₂ x) (σ x.1))) *
              B ρ₁ ρ₂ *
              (productUnitary sys S ρ₂ (Finset.restrict₂ (π := fun _ => Fin q) hSY τ) *
                ∏ x, onSiteBasisUnitary sys x.1.1.1 (ζ₂ x) (τ x.1))
            = star (productUnitary sys S ρ₁ (Finset.restrict₂ (π := fun _ => Fin q) hSY σ)) *
                B ρ₁ ρ₂ *
                productUnitary sys S ρ₂ (Finset.restrict₂ (π := fun _ => Fin q) hSY τ) *
                ((∏ x, star (onSiteBasisUnitary sys x.1.1.1 (ζ₂ x) (σ x.1))) *
                  ∏ x, onSiteBasisUnitary sys x.1.1.1 (ζ₂ x) (τ x.1)) := by ring
          _ = _ := by rw [← Finset.prod_mul_distrib]
      · intro ζ₁ _ hne; refine Finset.sum_eq_zero fun ρ₁ _ => ?_
        rw [ite_eq_right_iff.mpr (fun h => absurd ((hagree ρ₁ ζ₁).mp h) hne), mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    simp_rw [hinner, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    congr 1
    exact Finset.sum_comm
  rw [hL]
  have hS_part : (∑ ρ₁ : S → Fin q, ∑ ρ₂ : S → Fin q,
        star (productUnitary sys S ρ₁ (Finset.restrict₂ (π := fun _ => Fin q) hSY σ)) * B ρ₁ ρ₂ *
          productUnitary sys S ρ₂ (Finset.restrict₂ (π := fun _ => Fin q) hSY τ)) =
      ((productUnitary sys S)ᴴ * B * productUnitary sys S)
        (Finset.restrict₂ (π := fun _ => Fin q) hSY σ)
        (Finset.restrict₂ (π := fun _ => Fin q) hSY τ) := by
    rw [Matrix.mul_apply, Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ₂ _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ρ₁ _ => by simp [Matrix.conjTranspose_apply]
  have hcompl : (∑ ζ : {z : Y // z.1 ∉ S} → Fin q, ∏ z : {z : Y // z.1 ∉ S},
        star (onSiteBasisUnitary sys z.1.1.1 (ζ z) (σ z.1)) *
          onSiteBasisUnitary sys z.1.1.1 (ζ z) (τ z.1)) =
      if ∀ z : Y, z.1 ∉ S → σ z = τ z then (1 : ℂ) else 0 := by
    rw [← Fintype.prod_sum fun (z : {z : Y // z.1 ∉ S}) (c : Fin q) =>
      star (onSiteBasisUnitary sys z.1.1.1 c (σ z.1)) *
        onSiteBasisUnitary sys z.1.1.1 c (τ z.1)]
    have hsite : ∀ z : {z : Y // z.1 ∉ S}, (∑ c : Fin q,
        star (onSiteBasisUnitary sys z.1.1.1 c (σ z.1)) *
          onSiteBasisUnitary sys z.1.1.1 c (τ z.1)) =
        if σ z.1 = τ z.1 then (1 : ℂ) else 0 := fun z => by
      let Uz : unitaryGroup (Fin q) ℂ :=
        ⟨onSiteBasisUnitary sys z.1.1.1, onSiteBasisUnitary_mem_unitaryGroup sys z.1.1.1⟩
      simpa [Uz, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun (Unitary.coe_star_mul_self Uz) (σ z.1)) (τ z.1)
    simp_rw [hsite]
    by_cases hc : ∀ z : Y, z.1 ∉ S → σ z = τ z
    · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
      exact Finset.prod_eq_one fun z _ => by simp [hc z.1 z.2]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
      push Not at hc; obtain ⟨z₀, hz₀, hne⟩ := hc
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨z₀, hz₀⟩) (by simp [hne])
  rw [hS_part, hcompl]; split_ifs
  · rw [mul_one]; rfl
  · rw [mul_zero]

private lemma localEmbed_mul_disjoint_apply {Λ S : Type*} [DecidableEq Λ] [Fintype S]
    [DecidableEq S] {S₁ S₂ Y : Finset Λ} (h₁ : S₁ ⊆ Y) (h₂ : S₂ ⊆ Y) (hdisj : Disjoint S₁ S₂)
    (B₁ : LocalAlg S S₁) (B₂ : LocalAlg S S₂) (σ τ : Y → S) :
    (localEmbed h₁ B₁ * localEmbed h₂ B₂) σ τ =
      if ∀ z : Y, z.1 ∉ S₁ ∪ S₂ → σ z = τ z then
        B₁ (Finset.restrict₂ (π := fun _ => S) h₁ σ) (Finset.restrict₂ (π := fun _ => S) h₁ τ) *
          B₂ (Finset.restrict₂ (π := fun _ => S) h₂ σ)
            (Finset.restrict₂ (π := fun _ => S) h₂ τ) else 0 := by
  rw [Matrix.mul_apply]; simp_rw [localEmbed_apply]
  let ρ₀ : Y → S := fun z => if z.1 ∈ S₁ then τ z else σ z
  by_cases hcond : ∀ z : Y, z.1 ∉ S₁ ∪ S₂ → σ z = τ z
  · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), Finset.sum_eq_single ρ₀]
    · have hc1 : ∀ z : Y, z.1 ∉ S₁ → σ z = ρ₀ z := fun z hz => by simp [ρ₀, hz]
      have hc2 : ∀ z : Y, z.1 ∉ S₂ → ρ₀ z = τ z := fun z hz => by
        dsimp only [ρ₀]; by_cases hz1 : z.1 ∈ S₁
        · simp [hz1]
        · simp only [hz1, ↓reduceIte]; exact hcond z fun hm => (Finset.mem_union.mp hm).elim hz1 hz
      have hr1 : Finset.restrict₂ (π := fun _ => S) h₁ ρ₀ =
          Finset.restrict₂ (π := fun _ => S) h₁ τ := funext fun z => by
        simp [Finset.restrict₂, ρ₀, z.2]
      have hr2 : Finset.restrict₂ (π := fun _ => S) h₂ ρ₀ =
          Finset.restrict₂ (π := fun _ => S) h₂ σ := funext fun z => by
        simp [Finset.restrict₂, ρ₀, Finset.disjoint_right.mp hdisj z.2]
      rw [ite_eq_left_iff.mpr (fun h => absurd hc1 h),
        ite_eq_left_iff.mpr (fun h => absurd hc2 h), hr1, hr2]
    · intro ρ _ hne
      by_cases hc1 : ∀ z : Y, z.1 ∉ S₁ → σ z = ρ z
      · by_cases hc2 : ∀ z : Y, z.1 ∉ S₂ → ρ z = τ z
        · exfalso; apply hne; funext z; dsimp only [ρ₀]; by_cases hz1 : z.1 ∈ S₁
          · simp only [hz1, ↓reduceIte]; exact hc2 z (Finset.disjoint_left.mp hdisj hz1)
          · simp only [hz1, ↓reduceIte]; exact (hc1 z hz1).symm
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hc2), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hc1), zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    by_cases hc1 : ∀ z : Y, z.1 ∉ S₁ → σ z = ρ z
    · have hnot2 : ¬ ∀ z : Y, z.1 ∉ S₂ → ρ z = τ z := fun hc2 => hcond fun z hz =>
        (hc1 z fun h => hz (Finset.mem_union_left _ h)).trans
          (hc2 z fun h => hz (Finset.mem_union_right _ h))
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot2), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hc1), zero_mul]

private lemma sliceProd_apply_eq_sum {D q : ℕ} {Λ : Finset (Fin D → ℤ)} {Y : Finset Λ} :
    ∀ (M : ℕ) (F : Fin M → LocalAlg (Fin q) Y) (σ₀ σM : Y → Fin q),
      sliceProd M F σ₀ σM =
        ∑ σ ∈ Finset.univ.filter
          (fun f : Fin (M + 1) → (Y → Fin q) => f 0 = σ₀ ∧ f (Fin.last M) = σM),
          ∏ m : Fin M, F m (σ m.castSucc) (σ m.succ)
  | 0, F, σ₀, σM => by
    simp only [sliceProd_zero, Fin.prod_univ_zero, Matrix.one_apply]
    by_cases h : σ₀ = σM
    · subst h
      have hsing : Finset.univ.filter
          (fun f : Fin 1 → (Y → Fin q) => f 0 = σ₀ ∧ f (Fin.last 0) = σ₀) = {fun _ => σ₀} := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hf => funext fun i => by rw [Fin.eq_zero i]; exact hf.1,
          fun hf => by subst hf; exact ⟨rfl, rfl⟩⟩
      simp only [hsing, Finset.sum_singleton, ↓reduceIte]
    · have hemp : Finset.univ.filter
          (fun f : Fin 1 → (Y → Fin q) => f 0 = σ₀ ∧ f (Fin.last 0) = σM) = ∅ := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; rintro ⟨h1, h2⟩; exact h (h1.symm.trans h2)
      rw [hemp, Finset.sum_empty, ite_eq_right_iff.mpr (fun e => absurd e h)]
  | M + 1, F, σ₀, σM => by
    rw [sliceProd_succ, Matrix.mul_apply]
    simp_rw [sliceProd_apply_eq_sum M (fun m => F m.succ), Finset.mul_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter
        (fun f : Fin (M + 2) → (Y → Fin q) => f 0 = σ₀ ∧ f (Fin.last (M + 1)) = σM))
      (t := (Finset.univ : Finset (Y → Fin q)))
      (g := fun f => f 1)
      (f := fun f => ∏ m : Fin (M + 1), F m (f m.castSucc) (f m.succ))
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl fun x _ =>
      Finset.sum_bij (fun f _ => Fin.cons (α := fun _ => Y → Fin q) σ₀ f) ?_ ?_ ?_ ?_
    · intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨hf0, hfM⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_⟩, ?_⟩
      · rw [show Fin.last (M + 1) = (Fin.last M).succ from Fin.ext rfl, Fin.cons_succ]
        exact hfM
      · rw [show (1 : Fin (M + 2)) = (0 : Fin (M + 1)).succ from Fin.ext (by simp), Fin.cons_succ]
        exact hf0
    · intro f₁ _ f₂ _ heq
      exact funext fun i => by simpa using congrFun heq i.succ
    · intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hf', hf1⟩
      rcases (Finset.mem_filter.mp hf').2 with ⟨hf0, hfM⟩
      refine ⟨fun i => f i.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        funext fun i => Fin.cases (by simp [hf0]) (fun _ => by simp) i⟩
      · simpa using hf1
      · change f (Fin.last M).succ = σM
        rw [show (Fin.last M).succ = Fin.last (M + 1) from Fin.ext rfl]; exact hfM
    · intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨hf0, _⟩
      rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ, hf0]

private lemma sliceProd_mul_trace_eq_sum {D q : ℕ} {Λ : Finset (Fin D → ℤ)} {Y : Finset Λ}
    (M : ℕ) (F : Fin M → LocalAlg (Fin q) Y) (B : LocalAlg (Fin q) Y) :
    (sliceProd M F * B).trace =
      ∑ σ : Fin (M + 1) → (Y → Fin q),
        (∏ m : Fin M, F m (σ m.castSucc) (σ m.succ)) * B (σ (Fin.last M)) (σ 0) := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, sliceProd_apply_eq_sum, Finset.sum_mul]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin (M + 1) → Y → Fin q)))
    (t := (Finset.univ : Finset ((Y → Fin q) × (Y → Fin q))))
    (g := fun σ => (σ 0, σ (Fin.last M)))
    (f := fun σ => (∏ m : Fin M, F m (σ m.castSucc) (σ m.succ)) * B (σ (Fin.last M)) (σ 0))
    (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr ?_ fun σ hσ => ?_
  · ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
  · rcases Prod.ext_iff.mp (Finset.mem_filter.mp hσ).2 with ⟨h0, hM⟩
    dsimp only at h0 hM
    rw [h0, hM]

/-- Active spatial sites of a cell configuration `C` at time slice `m`. -/
private def sliceActive {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ) {M : ℕ}
    (C : Finset (SpaceTimeCell Λ M)) (m : Fin M) : Finset Λ :=
  (C.filter fun c => cellTime c = m).biUnion (cellSupp Λ R)

private lemma sliceActive_eq_union {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ)
    {Y : Finset Λ} {C : Finset (SpaceTimeCell Λ M)}
    (hC : C ⊆ validCells Λ R M Y) (hno : isNonOverlappingExcited Λ R M C) (m : Fin M) :
    sliceActive Λ R C m = bulkSupp Λ R (sliceU Λ R Y C m) ∪ sliceE Λ R Y C m := by
  ext z
  simp only [sliceActive, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_union,
    mem_bulkSupp_iff', mem_sliceU_iff, mem_sliceE_iff, Finset.mem_sdiff]
  constructor
  · rintro ⟨c, ⟨hcC, hcm⟩, hzc⟩
    have hcv := hC hcC; rw [validCells_def] at hcv
    rcases Finset.mem_union.mp hcv with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨⟨m', x⟩, hmx, rfl⟩
      rw [cellTime_inl] at hcm; subst hcm; rw [cellSupp_inl] at hzc
      exact Or.inl ⟨x, ⟨(Finset.mem_product.mp hmx).2, hcC⟩, hzc⟩
    · rcases Finset.mem_image.mp h2 with ⟨⟨m', z'⟩, hmz, rfl⟩
      rw [cellTime_inr] at hcm; subst hcm; rw [cellSupp_inr, Finset.mem_singleton] at hzc
      subst hzc
      refine Or.inr ⟨⟨(Finset.mem_product.mp hmz).2, fun hball => ?_⟩, hcC⟩
      rcases hball with ⟨x, ⟨_, hxc⟩, hbx⟩
      exact (isNonOverlappingExcited_def Λ R M C).mp hno m' z hcC x hxc hbx
  · rintro (⟨x, ⟨_, hxc⟩, hzx⟩ | ⟨⟨_, _⟩, hzc⟩)
    · exact ⟨Sum.inl (m, x), ⟨hxc, cellTime_inl _⟩, by rw [cellSupp_inl]; exact hzx⟩
    · exact ⟨Sum.inr (m, z), ⟨hzc, cellTime_inr _⟩,
        by rw [cellSupp_inr]; exact Finset.mem_singleton_self z⟩

private lemma conjProd_sliceTerm_apply {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) (Y : Finset Λ) (τ : ℝ)
    {U E : Finset Λ} (hU : bulkSupp Λ R U ⊆ Y) (σ σ' : Y → Fin q) :
    conjProd sys Y (sliceTerm sys Y τ U E) σ σ' =
      (if ∀ z : Y, z.1 ∉ bulkSupp Λ R U → σ z = σ' z then
          conjProd sys (bulkSupp Λ R U) (sliceDelta sys τ U)
            (Finset.restrict₂ (π := fun _ => Fin q) hU σ)
            (Finset.restrict₂ (π := fun _ => Fin q) hU σ') else 0) *
      ∏ z : {z : Λ // z ∈ Y \ bulkSupp Λ R U},
        (if z.1 ∈ E then
          if (σ' ⟨z.1, Finset.sdiff_subset z.2⟩).1 = 0 then (0 : ℂ)
          else ((Real.exp (-τ * onSiteEigenval sys z.1.1
            (σ' ⟨z.1, Finset.sdiff_subset z.2⟩)) : ℝ) : ℂ)
        else if (σ' ⟨z.1, Finset.sdiff_subset z.2⟩).1 = 0 then (1 : ℂ) else 0) := by
  rw [sliceTerm_def]; simp only [hU, ↓reduceDIte]
  rw [conjProd_mul, conjProd_localEmbed sys hU]
  let d : Λ → Fin q → ℂ := fun z i =>
    if z ∈ E then
      if i.1 = 0 then 0 else ((Real.exp (-τ * onSiteEigenval sys z.1 i) : ℝ) : ℂ)
    else if i.1 = 0 then 1 else 0
  have hdiag : conjProd sys Y (localEmbed (Finset.sdiff_subset : Y \ bulkSupp Λ R U ⊆ Y)
      (onSiteProdOp
        (fun z => if z ∈ E then onSiteExcitedExp sys τ z.1 else onSiteGroundProj sys z.1)
        (Y \ bulkSupp Λ R U))) =
      Matrix.diagonal fun ρ : Y → Fin q =>
        ∏ z : {z : Λ // z ∈ Y \ bulkSupp Λ R U}, d z.1 (ρ ⟨z.1, Finset.sdiff_subset z.2⟩) :=
    onSiteProdOp_conj_productUnitary sys Finset.sdiff_subset _ d fun z _ => by
      dsimp only [d]; by_cases hz : z ∈ E
      · simp only [hz, ↓reduceIte]; rfl
      · simp only [hz, ↓reduceIte]; rfl
  rw [hdiag, Matrix.mul_diagonal, localEmbed_apply]

private lemma conjProd_sliceTerm_eq_zero_of_notMem_active {D q R : ℕ} {Cint a : ℝ}
    {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ)
    {M : ℕ} (Y : Finset Λ) (τ : ℝ) {C : Finset (SpaceTimeCell Λ M)}
    (hC : C ⊆ validCells Λ R M Y) (hno : isNonOverlappingExcited Λ R M C) (m : Fin M)
    (σ σ' : Y → Fin q) {z : Y} (hz : z.1 ∉ sliceActive Λ R C m)
    (hne : (σ z).1 ≠ 0 ∨ (σ' z).1 ≠ 0) :
    conjProd sys Y (sliceTerm sys Y τ (sliceU Λ R Y C m) (sliceE Λ R Y C m)) σ σ' = 0 := by
  have hU_sub : bulkSupp Λ R (sliceU Λ R Y C m) ⊆ Y :=
    bulkSupp_subset_of_subset_bulkSites Λ R fun x hx => ((mem_sliceU_iff Λ R Y C m x).mp hx).1
  rw [sliceActive_eq_union Λ R M hC hno m, Finset.mem_union, not_or] at hz
  rw [conjProd_sliceTerm_apply sys Y τ hU_sub]
  by_cases heq : σ z = σ' z
  · have hσ' : (σ' z).1 ≠ 0 := hne.elim (fun h => heq ▸ h) id
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz.1⟩⟩)
      (by simp [hz.2, hσ']), mul_zero]
  · rw [ite_eq_right_iff.mpr (fun H => absurd (H z hz.1) heq), zero_mul]

private lemma conjProd_sliceTerm_union_apply {D q R : ℕ} {Cint a : ℝ}
    {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ) (hq : 2 ≤ q)
    {M : ℕ} (Y : Finset Λ) (τ : ℝ) {C₁ C₂ : Finset (SpaceTimeCell Λ M)}
    (hC₁ : C₁ ⊆ validCells Λ R M Y) (hC₂ : C₂ ⊆ validCells Λ R M Y)
    (hno₁ : isNonOverlappingExcited Λ R M C₁) (hno₂ : isNonOverlappingExcited Λ R M C₂)
    (hcomp : ∀ c₁ ∈ C₁, ∀ c₂ ∈ C₂, ¬ cellIncompat Λ R M c₁ c₂) (m : Fin M)
    (σ σ' σ₁ σ₁' σ₂ σ₂' : Y → Fin q)
    (hsplit : ∀ z : Y,
      (z.1 ∈ sliceActive Λ R C₂ m →
        σ₁ z = ⟨0, by omega⟩ ∧ σ₁' z = ⟨0, by omega⟩ ∧ σ₂ z = σ z ∧ σ₂' z = σ' z) ∧
      (z.1 ∉ sliceActive Λ R C₂ m →
        σ₁ z = σ z ∧ σ₁' z = σ' z ∧ σ₂ z = ⟨0, by omega⟩ ∧ σ₂' z = ⟨0, by omega⟩)) :
    conjProd sys Y (sliceTerm sys Y τ (sliceU Λ R Y (C₁ ∪ C₂) m) (sliceE Λ R Y (C₁ ∪ C₂) m)) σ σ' =
      conjProd sys Y (sliceTerm sys Y τ (sliceU Λ R Y C₁ m) (sliceE Λ R Y C₁ m)) σ₁ σ₁' *
      conjProd sys Y (sliceTerm sys Y τ (sliceU Λ R Y C₂ m) (sliceE Λ R Y C₂ m)) σ₂ σ₂' := by
  let U₁ := sliceU Λ R Y C₁ m; let U₂ := sliceU Λ R Y C₂ m
  let E₁ := sliceE Λ R Y C₁ m; let E₂ := sliceE Λ R Y C₂ m
  let S₁ := bulkSupp Λ R U₁; let S₂ := bulkSupp Λ R U₂
  have hU_eq : sliceU Λ R Y (C₁ ∪ C₂) m = U₁ ∪ U₂ := by
    ext x; simp only [U₁, U₂, Finset.mem_union, mem_sliceU_iff]; tauto
  have hA_disj : Disjoint (sliceActive Λ R C₁ m) (sliceActive Λ R C₂ m) := by
    rw [Finset.disjoint_left]; intro z hz₁ hz₂
    rcases Finset.mem_biUnion.mp hz₁ with ⟨c₁, hc₁, hzc₁⟩
    rcases Finset.mem_biUnion.mp hz₂ with ⟨c₂, hc₂, hzc₂⟩
    exact hcomp c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1
      ((cellIncompat_def Λ R M c₁ c₂).mpr
        ⟨Finset.not_disjoint_iff.mpr ⟨z, hzc₁, hzc₂⟩,
          (cyclicTimeAdj_def M _ _).mpr
            (Or.inl ((Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm))⟩)
  have hA₁ := sliceActive_eq_union Λ R M hC₁ hno₁ m
  have hA₂ := sliceActive_eq_union Λ R M hC₂ hno₂ m
  have hS_disj : Disjoint S₁ S₂ :=
    hA_disj.mono (hA₁ ▸ Finset.subset_union_left) (hA₂ ▸ Finset.subset_union_left)
  have hE_eq : sliceE Λ R Y (C₁ ∪ C₂) m = E₁ ∪ E₂ := by
    ext z; simp only [E₁, E₂, Finset.mem_union, mem_sliceE_iff, Finset.mem_sdiff, hU_eq,
      bulkSupp_union]
    refine ⟨fun ⟨⟨hzY, hzS⟩, h⟩ => h.elim (fun h1 => Or.inl ⟨⟨hzY, fun hs => hzS (Or.inl hs)⟩, h1⟩)
        (fun h2 => Or.inr ⟨⟨hzY, fun hs => hzS (Or.inr hs)⟩, h2⟩),
      fun h => h.elim (fun ⟨⟨hzY, hzS₁⟩, h1⟩ => ⟨⟨hzY, fun hu => hu.elim hzS₁ fun hS₂ =>
        Finset.disjoint_left.mp hA_disj
          (hA₁ ▸ Finset.mem_union_right _ ((mem_sliceE_iff Λ R Y C₁ m z).mpr
            ⟨Finset.mem_sdiff.mpr ⟨hzY, hzS₁⟩, h1⟩)) (hA₂ ▸ Finset.mem_union_left _ hS₂)⟩,
              Or.inl h1⟩)
        (fun ⟨⟨hzY, hzS₂⟩, h2⟩ => ⟨⟨hzY, fun hu => hu.elim (fun hS₁ =>
          Finset.disjoint_left.mp hA_disj (hA₁ ▸ Finset.mem_union_left _ hS₁)
            (hA₂ ▸ Finset.mem_union_right _ ((mem_sliceE_iff Λ R Y C₂ m z).mpr
              ⟨Finset.mem_sdiff.mpr ⟨hzY, hzS₂⟩, h2⟩))) hzS₂⟩, Or.inr h2⟩)⟩
  have hU₁_sub : S₁ ⊆ Y := bulkSupp_subset_of_subset_bulkSites Λ R fun x hx =>
    ((mem_sliceU_iff Λ R Y C₁ m x).mp hx).1
  have hU₂_sub : S₂ ⊆ Y := bulkSupp_subset_of_subset_bulkSites Λ R fun x hx =>
    ((mem_sliceU_iff Λ R Y C₂ m x).mp hx).1
  have hU_sub : bulkSupp Λ R (U₁ ∪ U₂) ⊆ Y := by
    rw [bulkSupp_union]; exact Finset.union_subset hU₁_sub hU₂_sub
  rw [hU_eq, hE_eq, conjProd_sliceTerm_apply sys Y τ hU_sub,
    conjProd_sliceTerm_apply sys Y τ hU₁_sub, conjProd_sliceTerm_apply sys Y τ hU₂_sub]
  have hDelta : conjProd sys (bulkSupp Λ R (U₁ ∪ U₂)) (sliceDelta sys τ (U₁ ∪ U₂)) =
      localEmbed (bulkSupp_mono Λ R Finset.subset_union_left)
        (conjProd sys S₁ (sliceDelta sys τ U₁)) *
      localEmbed (bulkSupp_mono Λ R Finset.subset_union_right)
        (conjProd sys S₂ (sliceDelta sys τ U₂)) := by
    dsimp only [S₁, S₂]
    rw [sliceDelta_union_of_disjoint sys τ hS_disj, conjProd_mul,
      conjProd_localEmbed sys (bulkSupp_mono Λ R Finset.subset_union_left),
      conjProd_localEmbed sys (bulkSupp_mono Λ R Finset.subset_union_right)]
  have hDelta_ent : (if ∀ z : Y, z.1 ∉ bulkSupp Λ R (U₁ ∪ U₂) → σ z = σ' z then
        conjProd sys (bulkSupp Λ R (U₁ ∪ U₂)) (sliceDelta sys τ (U₁ ∪ U₂))
          (Finset.restrict₂ (π := fun _ => Fin q) hU_sub σ)
          (Finset.restrict₂ (π := fun _ => Fin q) hU_sub σ') else 0) =
      (if ∀ z : Y, z.1 ∉ S₁ → σ₁ z = σ₁' z then
          conjProd sys S₁ (sliceDelta sys τ U₁)
            (Finset.restrict₂ (π := fun _ => Fin q) hU₁_sub σ₁)
            (Finset.restrict₂ (π := fun _ => Fin q) hU₁_sub σ₁') else 0) *
      (if ∀ z : Y, z.1 ∉ S₂ → σ₂ z = σ₂' z then
          conjProd sys S₂ (sliceDelta sys τ U₂)
            (Finset.restrict₂ (π := fun _ => Fin q) hU₂_sub σ₂)
            (Finset.restrict₂ (π := fun _ => Fin q) hU₂_sub σ₂') else 0) := by
    have hiff : (∀ z : Y, z.1 ∉ bulkSupp Λ R (U₁ ∪ U₂) → σ z = σ' z) ↔
        ((∀ z : Y, z.1 ∉ S₁ → σ₁ z = σ₁' z) ∧ (∀ z : Y, z.1 ∉ S₂ → σ₂ z = σ₂' z)) := by
      rw [bulkSupp_union]; refine ⟨fun h => ⟨fun z hz₁ => ?_, fun z hz₂ => ?_⟩, fun ⟨h1,
        h2⟩ z hz => ?_⟩
      · by_cases hzA : z.1 ∈ sliceActive Λ R C₂ m
        · rcases (hsplit z).1 hzA with ⟨ha, hb, _, _⟩; rw [ha, hb]
        · rcases (hsplit z).2 hzA with ⟨ha, hb, _, _⟩; rw [ha, hb]
          exact h z fun hu => (Finset.mem_union.mp hu).elim hz₁ fun hS₂ =>
            hzA (hA₂ ▸ Finset.mem_union_left _ hS₂)
      · by_cases hzA : z.1 ∈ sliceActive Λ R C₂ m
        · rcases (hsplit z).1 hzA with ⟨_, _, ha, hb⟩; rw [ha, hb]
          exact h z fun hu => (Finset.mem_union.mp hu).elim (fun hS₁ =>
            Finset.disjoint_left.mp hA_disj (hA₁ ▸ Finset.mem_union_left _ hS₁) hzA) hz₂
        · rcases (hsplit z).2 hzA with ⟨_, _, ha, hb⟩; rw [ha, hb]
      · rw [Finset.mem_union, not_or] at hz
        by_cases hzA : z.1 ∈ sliceActive Λ R C₂ m
        · rcases (hsplit z).1 hzA with ⟨_, _, ha, hb⟩; rw [← ha, ← hb]; exact h2 z hz.2
        · rcases (hsplit z).2 hzA with ⟨ha, hb, _, _⟩; rw [← ha, ← hb]; exact h1 z hz.1
    by_cases hcond : ∀ z : Y, z.1 ∉ bulkSupp Λ R (U₁ ∪ U₂) → σ z = σ' z
    · rcases hiff.mp hcond with ⟨hc1, hc2⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
        ite_eq_left_iff.mpr (fun h => absurd hc1 h),
        ite_eq_left_iff.mpr (fun h => absurd hc2 h), hDelta,
        localEmbed_mul_disjoint_apply _ _ hS_disj]
      rw [ite_eq_left_iff.mpr (fun h => absurd (fun z hz =>
        False.elim (hz (by simpa only [bulkSupp_union] using z.2))) h)]
      congr 1
      · congr 1
        · exact funext fun z => ((hsplit ⟨z.1, hU₁_sub z.2⟩).2
            (Finset.disjoint_left.mp hA_disj (hA₁ ▸ Finset.mem_union_left _ z.2))).1.symm
        · exact funext fun z => ((hsplit ⟨z.1, hU₁_sub z.2⟩).2
            (Finset.disjoint_left.mp hA_disj (hA₁ ▸ Finset.mem_union_left _ z.2))).2.1.symm
      · congr 1
        · exact funext fun z =>
            ((hsplit ⟨z.1, hU₂_sub z.2⟩).1 (hA₂ ▸ Finset.mem_union_left _ z.2)).2.2.1.symm
        · exact funext fun z =>
            ((hsplit ⟨z.1, hU₂_sub z.2⟩).1 (hA₂ ▸ Finset.mem_union_left _ z.2)).2.2.2.symm
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      by_cases hc1 : ∀ z : Y, z.1 ∉ S₁ → σ₁ z = σ₁' z
      · rw [ite_eq_right_iff.mpr (fun h => False.elim (hcond (hiff.mpr ⟨hc1, h⟩))), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hc1), zero_mul]
  let dFun (S E : Finset Λ) (ρ : Y → Fin q) (z : Y) : ℂ :=
    if z.1 ∈ S then 1
    else if z.1 ∈ E then
      if (ρ z).1 = 0 then 0 else ((Real.exp (-τ * onSiteEigenval sys z.1.1 (ρ z)) : ℝ) : ℂ)
    else if (ρ z).1 = 0 then 1 else 0
  have hprod_rew : ∀ (S E : Finset Λ) (ρ : Y → Fin q),
      (∏ z : {z : Λ // z ∈ Y \ S},
        if z.1 ∈ E then
          if (ρ ⟨z.1, Finset.sdiff_subset z.2⟩).1 = 0 then (0 : ℂ)
          else ((Real.exp (-τ * onSiteEigenval sys z.1.1
            (ρ ⟨z.1, Finset.sdiff_subset z.2⟩)) : ℝ) : ℂ)
        else if (ρ ⟨z.1, Finset.sdiff_subset z.2⟩).1 = 0 then (1 : ℂ) else 0) =
      ∏ z : Y, dFun S E ρ z := fun S E ρ => by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun z : Y => z.1 ∉ S),
      Finset.prod_eq_one (s := Finset.univ.filter (fun z : Y => ¬ z.1 ∉ S))
        (fun z hz => by simp [dFun, not_not.mp (Finset.mem_filter.mp hz).2]), mul_one]
    exact Finset.prod_bij (fun z _ => (⟨z.1, Finset.sdiff_subset z.2⟩ : Y))
      (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp z.2).2⟩)
      (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
      (fun w hw => ⟨⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩⟩,
        Finset.mem_univ _, rfl⟩)
      fun z _ => by simp [dFun, (Finset.mem_sdiff.mp z.2).2]
  have hdiag_fac : (∏ z : Y, dFun (bulkSupp Λ R (U₁ ∪ U₂)) (E₁ ∪ E₂) σ' z) =
      (∏ z : Y, dFun S₁ E₁ σ₁' z) * (∏ z : Y, dFun S₂ E₂ σ₂' z) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun z _ => ?_
    dsimp only [dFun]; rw [show bulkSupp Λ R (U₁ ∪ U₂) = S₁ ∪ S₂ from bulkSupp_union Λ R U₁ U₂]
    by_cases hzA : z.1 ∈ sliceActive Λ R C₂ m
    · rcases (hsplit z).1 hzA with ⟨_, h1', _, h2'⟩
      have hz1 : z.1 ∉ S₁ := fun h => Finset.disjoint_left.mp hA_disj
        (hA₁ ▸ Finset.mem_union_left _ h) hzA
      have hzE1 : z.1 ∉ E₁ := fun h => Finset.disjoint_left.mp hA_disj
        (hA₁ ▸ Finset.mem_union_right _ h) hzA
      rw [h1', h2']; by_cases hzS2 : z.1 ∈ S₂
      · simp [hz1, hzE1, hzS2]
      · have hzE2 : z.1 ∈ E₂ := by rw [hA₂, Finset.mem_union] at hzA; exact hzA.resolve_left hzS2
        simp [hz1, hzE1, hzS2, hzE2]
    · rcases (hsplit z).2 hzA with ⟨_, h1', _, h2'⟩
      have hz2 : z.1 ∉ S₂ := fun h => hzA (hA₂ ▸ Finset.mem_union_left _ h)
      have hzE2 : z.1 ∉ E₂ := fun h => hzA (hA₂ ▸ Finset.mem_union_right _ h)
      rw [h1', h2']; by_cases hzS1 : z.1 ∈ S₁ <;> by_cases hzE1 : z.1 ∈ E₁ <;>
        simp [hzS1, hzE1, hz2, hzE2]
  rw [hprod_rew, hprod_rew, hprod_rew, hDelta_ent, hdiag_fac]; ring

/-- Master trace factorization for a union of two mutually compatible cell sets `C₁ ∪ C₂`, where
`C₂` does not touch the observable boundary of `X` at slices `0` and `M - 1`. -/
private lemma trace_sliceProd_union_mul_localEmbed_eq {D q R : ℕ} {Cint a : ℝ}
    {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ) (hq : 2 ≤ q)
    {M : ℕ} (hM : 0 < M) (Y : Finset Λ) (τ : ℝ) {X : Finset Λ} (hXY : X ⊆ Y)
    (A : LocalAlg (Fin q) X) {C₁ C₂ : Finset (SpaceTimeCell Λ M)}
    (hC₁ : C₁ ⊆ validCells Λ R M Y) (hC₂ : C₂ ⊆ validCells Λ R M Y)
    (hno₁ : isNonOverlappingExcited Λ R M C₁) (hno₂ : isNonOverlappingExcited Λ R M C₂)
    (hcomp : ∀ c₁ ∈ C₁, ∀ c₂ ∈ C₂, ¬ cellIncompat Λ R M c₁ c₂)
    (hbd : ∀ c₂ ∈ C₂,
      (cellTime c₂ = ⟨0, hM⟩ ∨ cellTime c₂ = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) →
      Disjoint (cellSupp Λ R c₂) X) :
    (sliceProd M (fun m => sliceTerm sys Y τ (sliceU Λ R Y (C₁ ∪ C₂) m)
        (sliceE Λ R Y (C₁ ∪ C₂) m)) * localEmbed hXY A).trace =
      (sliceProd M (fun m => sliceTerm sys Y τ (sliceU Λ R Y C₁ m)
          (sliceE Λ R Y C₁ m)) * localEmbed hXY A).trace *
      (sliceProd M (fun m => sliceTerm sys Y τ (sliceU Λ R Y C₂ m)
          (sliceE Λ R Y C₂ m))).trace := by
  classical
  have hC12 : C₁ ∪ C₂ ⊆ validCells Λ R M Y := Finset.union_subset hC₁ hC₂
  have hno12 : isNonOverlappingExcited Λ R M (C₁ ∪ C₂) := by
    rw [isNonOverlappingExcited_def]
    intro m z hz x hx hbx
    rcases Finset.mem_union.mp hz with hz1 | hz2 <;> rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact (isNonOverlappingExcited_def Λ R M C₁).mp hno₁ m z hz1 x hx1 hbx
    · exact hcomp (Sum.inr (m, z)) hz1 (Sum.inl (m, x)) hx2
        ((cellIncompat_def Λ R M _ _).mpr
          ⟨Finset.not_disjoint_iff.mpr
            ⟨z, by rw [cellSupp_inr]; exact Finset.mem_singleton_self z,
              by rw [cellSupp_inl]; exact hbx⟩,
            (cyclicTimeAdj_def M _ _).mpr (Or.inl (by rw [cellTime_inr, cellTime_inl]))⟩)
    · exact hcomp (Sum.inl (m, x)) hx1 (Sum.inr (m, z)) hz2
        ((cellIncompat_def Λ R M _ _).mpr
          ⟨Finset.not_disjoint_iff.mpr
            ⟨z, by rw [cellSupp_inl]; exact hbx,
              by rw [cellSupp_inr]; exact Finset.mem_singleton_self z⟩,
            (cyclicTimeAdj_def M _ _).mpr (Or.inl (by rw [cellTime_inl, cellTime_inr]))⟩)
    · exact (isNonOverlappingExcited_def Λ R M C₂).mp hno₂ m z hz2 x hx2 hbx
  let T (C : Finset (SpaceTimeCell Λ M)) (m : Fin M) : LocalAlg (Fin q) Y :=
    conjProd sys Y (sliceTerm sys Y τ (sliceU Λ R Y C m) (sliceE Λ R Y C m))
  let B : LocalAlg (Fin q) Y := localEmbed hXY (conjProd sys X A)
  have htr_rew : ∀ (C : Finset (SpaceTimeCell Λ M)) (Q : LocalAlg (Fin q) Y),
      (sliceProd M (fun m => sliceTerm sys Y τ (sliceU Λ R Y C m) (sliceE Λ R Y C m)) * Q).trace =
      ∑ σ : Fin (M + 1) → (Y → Fin q),
        (∏ m : Fin M, T C m (σ m.castSucc) (σ m.succ)) * conjProd sys Y Q (σ (Fin.last M)) (σ 0) :=
    fun C Q => by
      rw [← trace_conjProd sys Y, conjProd_mul, conjProd_sliceProd]
      exact sliceProd_mul_trace_eq_sum M (T C) (conjProd sys Y Q)
  rw [htr_rew (C₁ ∪ C₂), htr_rew C₁, ← Matrix.mul_one (sliceProd M _), htr_rew C₂,
    conjProd_localEmbed sys hXY, conjProd_one]
  let m0 : Fin M := ⟨0, hM⟩
  let mLast : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
  let q₀ : Fin q := ⟨0, by omega⟩
  let isC2Var (k : Fin (M + 1)) (z : Y) : Prop :=
    if hk : 0 < k.1 ∧ k.1 < M then
      z.1 ∈ sliceActive Λ R C₂ ⟨k.1 - 1, by omega⟩ ∧ z.1 ∈ sliceActive Λ R C₂ ⟨k.1, hk.2⟩
    else
      z.1 ∉ X ∧ z.1 ∈ sliceActive Λ R C₂ mLast ∧ z.1 ∈ sliceActive Λ R C₂ m0
  have hA_disj : ∀ m₁ m₂ : Fin M, cyclicTimeAdj M m₁ m₂ →
      Disjoint (sliceActive Λ R C₁ m₁) (sliceActive Λ R C₂ m₂) := fun m₁ m₂ ht => by
    rw [Finset.disjoint_left]; intro z hz₁ hz₂
    rcases Finset.mem_biUnion.mp hz₁ with ⟨c₁, hc₁, hzc₁⟩
    rcases Finset.mem_biUnion.mp hz₂ with ⟨c₂, hc₂, hzc₂⟩
    exact hcomp c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1
      ((cellIncompat_def Λ R M c₁ c₂).mpr
        ⟨Finset.not_disjoint_iff.mpr ⟨z, hzc₁, hzc₂⟩,
          (Finset.mem_filter.mp hc₁).2.symm ▸ (Finset.mem_filter.mp hc₂).2.symm ▸ ht⟩)
  have hbd_disj : ∀ z : Y, z.1 ∈ X →
      z.1 ∉ sliceActive Λ R C₂ m0 ∧ z.1 ∉ sliceActive Λ R C₂ mLast := fun z hzX => by
    constructor <;> intro hzA <;>
    · rcases Finset.mem_biUnion.mp hzA with ⟨c₂, hc₂, hzc₂⟩
      exact Finset.disjoint_left.mp (hbd c₂ (Finset.mem_filter.mp hc₂).1
        (by simp [(Finset.mem_filter.mp hc₂).2, m0, mLast])) hzc₂ hzX
  have hprod0 : ∀ {C : Finset (SpaceTimeCell Λ M)} (hC : C ⊆ validCells Λ R M Y)
      (hno : isNonOverlappingExcited Λ R M C) (σ : Fin (M + 1) → Y → Fin q)
      (m : Fin M) {z : Y} (hz : z.1 ∉ sliceActive Λ R C m)
      (hne : (σ m.castSucc z).1 ≠ 0 ∨ (σ m.succ z).1 ≠ 0) (w : ℂ),
      (∏ m' : Fin M, T C m' (σ m'.castSucc) (σ m'.succ)) * w = 0 := by
    intro C hC hno σ m z hz hne _
    rw [Finset.prod_eq_zero (Finset.mem_univ m)
      (conjProd_sliceTerm_eq_zero_of_notMem_active sys Y τ hC hno m _ _ hz hne), zero_mul]
  let f1 (σ : Fin (M + 1) → Y → Fin q) : ℂ :=
    (∏ m : Fin M, T C₁ m (σ m.castSucc) (σ m.succ)) * B (σ (Fin.last M)) (σ 0)
  let f2 (σ : Fin (M + 1) → Y → Fin q) : ℂ :=
    (∏ m : Fin M, T C₂ m (σ m.castSucc) (σ m.succ)) *
      (1 : LocalAlg (Fin q) Y) (σ (Fin.last M)) (σ 0)
  let f12 (σ : Fin (M + 1) → Y → Fin q) : ℂ :=
    (∏ m : Fin M, T (C₁ ∪ C₂) m (σ m.castSucc) (σ m.succ)) * B (σ (Fin.last M)) (σ 0)
  have hmL_succ : mLast.succ = Fin.last M := Fin.ext (by dsimp [mLast]; omega)
  have hm0_cs : m0.castSucc = 0 := Fin.ext rfl
  have hf1_zero : ∀ σ, (∃ k z, isC2Var k z ∧ σ k z ≠ q₀) → f1 σ = 0 := by
    rintro σ ⟨k, z, hkC2, hne⟩; have hne0 : (σ k z).1 ≠ 0 := fun h0 => hne (Fin.ext h0)
    dsimp only [f1]
    by_cases hk : 0 < k.1 ∧ k.1 < M
    · simp only [isC2Var, hk, and_self, ↓reduceDIte] at hkC2
      exact hprod0 hC₁ hno₁ σ ⟨k.1, hk.2⟩
        (Finset.disjoint_right.mp (hA_disj _ _ ((cyclicTimeAdj_def M _ _).mpr (Or.inl rfl))) hkC2.2)
        (Or.inl (by simpa [Fin.castSucc] using hne0)) _
    · simp only [isC2Var, hk, ↓reduceDIte] at hkC2
      have hk0M : k = 0 ∨ k = Fin.last M := by
        have := k.isLt; by_cases h0 : k.1 = 0
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (by rw [Fin.val_last]; omega))
      rcases hk0M with rfl | rfl
      · exact hprod0 hC₁ hno₁ σ m0
          (Finset.disjoint_right.mp
            (hA_disj _ _ ((cyclicTimeAdj_def M _ _).mpr (Or.inl rfl))) hkC2.2.2)
          (Or.inl (by rw [hm0_cs]; exact hne0)) _
      · exact hprod0 hC₁ hno₁ σ mLast
          (Finset.disjoint_right.mp
            (hA_disj _ _ ((cyclicTimeAdj_def M _ _).mpr (Or.inl rfl))) hkC2.2.1)
          (Or.inr (by rw [hmL_succ]; exact hne0)) _
  have hf2_zero : ∀ σ, (∃ k z, ¬ isC2Var k z ∧ σ k z ≠ q₀) → f2 σ = 0 := by
    rintro σ ⟨k, z, hnotC2, hne⟩; have hne0 : (σ k z).1 ≠ 0 := fun h0 => hne (Fin.ext h0)
    dsimp only [f2]
    by_cases hk : 0 < k.1 ∧ k.1 < M
    · simp only [isC2Var, hk, and_self, ↓reduceDIte, not_and] at hnotC2
      by_cases hprev : z.1 ∈ sliceActive Λ R C₂ ⟨k.1 - 1, by omega⟩
      · exact hprod0 hC₂ hno₂ σ ⟨k.1, hk.2⟩ (hnotC2 hprev)
          (Or.inl (by simpa [Fin.castSucc] using hne0)) _
      · exact hprod0 hC₂ hno₂ σ ⟨k.1 - 1, by omega⟩ hprev
          (Or.inr (by rw [show (⟨k.1 - 1, by omega⟩ : Fin M).succ = k from
            Fin.ext (by simp; omega)]; exact hne0)) _
    · simp only [isC2Var, hk, ↓reduceDIte] at hnotC2
      by_cases heq0M : σ (Fin.last M) = σ 0
      · have hne_both : (σ 0 z).1 ≠ 0 ∧ (σ (Fin.last M) z).1 ≠ 0 := by
          have := k.isLt; by_cases h0 : k.1 = 0
          · have hk0 : k = 0 := Fin.ext h0; subst hk0; exact ⟨hne0, by rw [heq0M]; exact hne0⟩
          · have hkM : k = Fin.last M := Fin.ext (by rw [Fin.val_last]; omega); subst hkM
            exact ⟨by rw [← heq0M]; exact hne0, hne0⟩
        by_cases hm0 : z.1 ∈ sliceActive Λ R C₂ m0
        · exact hprod0 hC₂ hno₂ σ mLast
            (fun hL => hnotC2 ⟨fun hX => (hbd_disj z hX).1 hm0, hL, hm0⟩)
            (Or.inr (by rw [hmL_succ]; exact hne_both.2)) _
        · exact hprod0 hC₂ hno₂ σ m0 hm0 (Or.inl (by rw [hm0_cs]; exact hne_both.1)) _
      · rw [Matrix.one_apply_ne heq0M, mul_zero]
  let S1 := Finset.univ.filter fun σ : Fin (M + 1) → Y → Fin q => ∀ k z, isC2Var k z → σ k z = q₀
  let S2 := Finset.univ.filter fun σ : Fin (M + 1) → Y → Fin q => ∀ k z, ¬ isC2Var k z → σ k z = q₀
  have hsum1 : (∑ σ, f1 σ) = ∑ σ ∈ S1, f1 σ :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hnot => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
      obtain ⟨k, z, hk, hne⟩ := hnot; exact hf1_zero σ ⟨k, z, hk, hne⟩).symm
  have hsum2 : (∑ σ, f2 σ) = ∑ σ ∈ S2, f2 σ :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hnot => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
      obtain ⟨k, z, hk, hne⟩ := hnot; exact hf2_zero σ ⟨k, z, hk, hne⟩).symm
  change (∑ σ, f12 σ) = (∑ σ, f1 σ) * ∑ σ, f2 σ
  rw [hsum1, hsum2, Finset.sum_mul_sum, ← Finset.sum_product']
  let split1 (σ : Fin (M + 1) → Y → Fin q) : Fin (M + 1) → Y → Fin q :=
    fun k z => if isC2Var k z then q₀ else σ k z
  let split2 (σ : Fin (M + 1) → Y → Fin q) : Fin (M + 1) → Y → Fin q :=
    fun k z => if isC2Var k z then σ k z else q₀
  refine Finset.sum_bij (fun σ _ => (split1 σ, split2 σ)) ?_ ?_ ?_ ?_
  · intro σ _; exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k z h => by simp [split1, h]⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k z h => by simp [split2, h]⟩⟩
  · intro σ₁ _ σ₂ _ heq; rcases Prod.mk.inj heq with ⟨h1, h2⟩; funext k z
    by_cases h : isC2Var k z
    · simpa [split2, h] using congrFun (congrFun h2 k) z
    · simpa [split1, h] using congrFun (congrFun h1 k) z
  · intro p hp; rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    refine ⟨fun k z => if isC2Var k z then p.2 k z else p.1 k z, Finset.mem_univ _, ?_⟩
    ext k z
    · dsimp only [split1]; by_cases h : isC2Var k z
      · simp [h, (Finset.mem_filter.mp hp1).2 k z h]
      · simp [h]
    · dsimp only [split2]; by_cases h : isC2Var k z
      · simp [h]
      · simp [h, (Finset.mem_filter.mp hp2).2 k z h]
  · intro σ _
    by_cases hgood : ∀ (m : Fin M) (z : Y), z.1 ∈ sliceActive Λ R C₂ m →
        (¬ isC2Var m.castSucc z → σ m.castSucc z = q₀) ∧ (¬ isC2Var m.succ z → σ m.succ z = q₀)
    · have hprod_eq : ∀ m : Fin M, T (C₁ ∪ C₂) m (σ m.castSucc) (σ m.succ) =
          T C₁ m (split1 σ m.castSucc) (split1 σ m.succ) *
          T C₂ m (split2 σ m.castSucc) (split2 σ m.succ) := fun m =>
        conjProd_sliceTerm_union_apply sys hq Y τ hC₁ hC₂ hno₁ hno₂ hcomp m _ _ _ _ _ _ fun z =>
          ⟨fun hzA => by
            have hg := hgood m z hzA
            refine ⟨?_, ?_, ?_, ?_⟩
            · by_cases h : isC2Var m.castSucc z
              · simp [split1, q₀, h]
              · simp [split1, q₀, h, hg.1 h]
            · by_cases h : isC2Var m.succ z
              · simp [split1, q₀, h]
              · simp [split1, q₀, h, hg.2 h]
            · by_cases h : isC2Var m.castSucc z
              · simp [split2, h]
              · simp [split2, h, hg.1 h]
            · by_cases h : isC2Var m.succ z
              · simp [split2, h]
              · simp [split2, h, hg.2 h],
           fun hzA => by
            have hn1 : ¬ isC2Var m.castSucc z := by
              dsimp only [isC2Var]; split_ifs with hk
              · rintro ⟨_, h2⟩; exact hzA h2
              · have hm0 : m = m0 := Fin.ext (by have := m.isLt; simp [Fin.castSucc] at hk; omega)
                rintro ⟨_, _, h0⟩; exact hzA (hm0 ▸ h0)
            have hn2 : ¬ isC2Var m.succ z := by
              dsimp only [isC2Var]; split_ifs with hk
              · rintro ⟨h1, _⟩; exact hzA (by simpa [Fin.succ] using h1)
              · have hmL : m = mLast := Fin.ext (by
                  have := m.isLt; simp [Fin.succ] at hk; dsimp [mLast]; omega)
                rintro ⟨_, hL, _⟩; exact hzA (hmL ▸ hL)
            simp [split1, split2, q₀, hn1, hn2]⟩
      have hB_eq : B (σ (Fin.last M)) (σ 0) =
          B (split1 σ (Fin.last M)) (split1 σ 0) *
          (1 : LocalAlg (Fin q) Y) (split2 σ (Fin.last M)) (split2 σ 0) := by
        dsimp only [B]; rw [localEmbed_apply, localEmbed_apply, Matrix.one_apply]
        have his0M : ∀ z : Y, isC2Var (Fin.last M) z ↔ isC2Var 0 z := fun z => by
          dsimp only [isC2Var]
          have h1 : ¬ (0 < (Fin.last M).1 ∧ (Fin.last M).1 < M) := by simp [Fin.val_last]
          have h2 : ¬ (0 < (0 : Fin (M + 1)).1 ∧ (0 : Fin (M + 1)).1 < M) := by simp
          simp only [h1, h2, ↓reduceDIte]
        have hnotX : ∀ z : Y, z.1 ∈ X → ¬ isC2Var 0 z := fun z hzX h => by
          dsimp only [isC2Var] at h
          have h0 : ¬ (0 < (0 : Fin (M + 1)).1 ∧ (0 : Fin (M + 1)).1 < M) := by simp
          simp only [h0, ↓reduceDIte] at h; exact h.1 hzX
        have hagree : (∀ z : Y, z.1 ∉ X → σ (Fin.last M) z = σ 0 z) ↔
            ((∀ z : Y, z.1 ∉ X → split1 σ (Fin.last M) z = split1 σ 0 z) ∧
             split2 σ (Fin.last M) = split2 σ 0) := by
          refine ⟨fun h => ⟨fun z hz => ?_, funext fun z => ?_⟩, fun ⟨h1, h2⟩ z hz => ?_⟩
          · dsimp only [split1]; by_cases hc : isC2Var 0 z <;> simp [hc, his0M, h z hz]
          · dsimp only [split2]; by_cases hc : isC2Var 0 z
            · simp [hc, his0M, h z (fun hX => hnotX z hX hc)]
            · simp [hc, his0M]
          · by_cases hc : isC2Var 0 z
            · have := congrFun h2 z; dsimp only [split2] at this
              simpa [hc, his0M] using this
            · have := h1 z hz; dsimp only [split1] at this
              simpa [hc, his0M] using this
        have hr1 : Finset.restrict₂ (π := fun _ => Fin q) hXY (split1 σ (Fin.last M)) =
            Finset.restrict₂ (π := fun _ => Fin q) hXY (σ (Fin.last M)) := funext fun z => by
          simp [Finset.restrict₂, split1, his0M, hnotX ⟨z.1, hXY z.2⟩ z.2]
        have hr2 : Finset.restrict₂ (π := fun _ => Fin q) hXY (split1 σ 0) =
            Finset.restrict₂ (π := fun _ => Fin q) hXY (σ 0) :=
          funext fun z => by
          simp [Finset.restrict₂, split1, hnotX ⟨z.1, hXY z.2⟩ z.2]
        by_cases hcond : ∀ z : Y, z.1 ∉ X → σ (Fin.last M) z = σ 0 z
        · rcases hagree.mp hcond with ⟨hc1, hc2⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
            ite_eq_left_iff.mpr (fun h => absurd hc1 h),
            ite_eq_left_iff.mpr (fun h => absurd hc2 h), hr1, hr2, mul_one]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
          by_cases hc1 : ∀ z : Y, z.1 ∉ X → split1 σ (Fin.last M) z = split1 σ 0 z
          · rw [ite_eq_right_iff.mpr (fun h => False.elim (hcond (hagree.mpr ⟨hc1, h⟩))), mul_zero]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hc1), zero_mul]
      dsimp only [f12, f1, f2]; simp_rw [hprod_eq, Finset.prod_mul_distrib, hB_eq]; ring
    · push Not at hgood; obtain ⟨m, z, hzA, hbad⟩ := hgood
      have hbad' : (¬ isC2Var m.castSucc z ∧ σ m.castSucc z ≠ q₀) ∨
          (¬ isC2Var m.succ z ∧ σ m.succ z ≠ q₀) := by
        by_cases h1 : ¬ isC2Var m.castSucc z → σ m.castSucc z = q₀
        · exact Or.inr (hbad h1)
        · push Not at h1; exact Or.inl h1
      have hnot1 : z.1 ∉ sliceActive Λ R C₁ m :=
        Finset.disjoint_right.mp
          (hA_disj m m ((cyclicTimeAdj_def M m m).mpr (Or.inl rfl))) hzA
      have hR0 : f1 (split1 σ) = 0 := by
        dsimp only [f1]
        rcases hbad' with ⟨hnot, hne⟩ | ⟨hnot, hne⟩
        · exact hprod0 hC₁ hno₁ (split1 σ) m hnot1
            (Or.inl (by
              dsimp only [split1]
              rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
              exact fun h0 => hne (Fin.ext h0))) _
        · exact hprod0 hC₁ hno₁ (split1 σ) m hnot1
            (Or.inr (by
              dsimp only [split1]
              rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
              exact fun h0 => hne (Fin.ext h0))) _
      have hA_un : ∀ m', z.1 ∉ sliceActive Λ R C₁ m' → z.1 ∉ sliceActive Λ R C₂ m' →
          z.1 ∉ sliceActive Λ R (C₁ ∪ C₂) m' := fun m' h1 h2 => by
        simp only [sliceActive, Finset.filter_union, Finset.union_biUnion, Finset.mem_union,
          not_or]; exact ⟨h1, h2⟩
      have hL0 : f12 σ = 0 := by
        dsimp only [f12]
        rcases hbad' with ⟨hnot, hne⟩ | ⟨hnot, hne⟩
        · have hne0 : (σ m.castSucc z).1 ≠ 0 := fun h0 => hne (Fin.ext h0)
          by_cases hm0 : m.1 = 0
          · have hm_eq : m = m0 := Fin.ext hm0; subst hm_eq
            have hzX : z.1 ∉ X := fun hX => (hbd_disj z hX).1 hzA
            have hmL2 : z.1 ∉ sliceActive Λ R C₂ mLast := fun hL => hnot (by
              dsimp only [isC2Var]
              have hk0 : ¬ (0 < m0.castSucc.1 ∧ m0.castSucc.1 < M) := by simp [m0]
              simp only [hk0, ↓reduceDIte]; exact ⟨hzX, hL, hzA⟩)
            have hadj : cyclicTimeAdj M mLast m0 :=
              (cyclicTimeAdj_def M mLast m0).mpr (Or.inr (Or.inl (by
                dsimp [mLast, m0]; rw [show M - 1 + 1 = M by omega, Nat.mod_self])))
            by_cases hagree : σ (Fin.last M) z = σ 0 z
            · exact hprod0 hC12 hno12 σ mLast
                (hA_un mLast (Finset.disjoint_right.mp (hA_disj mLast m0 hadj) hzA) hmL2)
                (Or.inr (by rw [hmL_succ, hagree]; rwa [hm0_cs] at hne0)) _
            · dsimp only [B]; rw [localEmbed_apply,
                ite_eq_right_iff.mpr (fun H => absurd (H z hzX) hagree), mul_zero]
          · let mPrev : Fin M := ⟨m.1 - 1, by omega⟩
            have hprev2 : z.1 ∉ sliceActive Λ R C₂ mPrev := fun hP => hnot (by
              dsimp only [isC2Var]
              have hk : 0 < m.castSucc.1 ∧ m.castSucc.1 < M := ⟨by simp; omega, m.isLt⟩
              simp only [hk, and_self, ↓reduceDIte]; exact ⟨hP, hzA⟩)
            have hadj : cyclicTimeAdj M mPrev m :=
              (cyclicTimeAdj_def M mPrev m).mpr (Or.inr (Or.inl (by
                dsimp [mPrev]; rw [show m.1 - 1 + 1 = m.1 by omega, Nat.mod_eq_of_lt m.isLt])))
            exact hprod0 hC12 hno12 σ mPrev
              (hA_un mPrev (Finset.disjoint_right.mp (hA_disj mPrev m hadj) hzA) hprev2)
              (Or.inr (by
                rw [show mPrev.succ = m.castSucc from Fin.ext (by simp [mPrev]; omega)]
                exact hne0)) _
        · have hne0 : (σ m.succ z).1 ≠ 0 := fun h0 => hne (Fin.ext h0)
          by_cases hmL : m.1 + 1 = M
          · have hm_eq : m = mLast := Fin.ext (by dsimp [mLast]; omega); subst hm_eq
            have hzX : z.1 ∉ X := fun hX => (hbd_disj z hX).2 hzA
            have hm02 : z.1 ∉ sliceActive Λ R C₂ m0 := fun h0 => hnot (by
              dsimp only [isC2Var]
              have hkL : ¬ (0 < mLast.succ.1 ∧ mLast.succ.1 < M) := by simp [mLast]; omega
              simp only [hkL, ↓reduceDIte]; exact ⟨hzX, hzA, h0⟩)
            have hadj : cyclicTimeAdj M m0 mLast :=
              (cyclicTimeAdj_def M m0 mLast).mpr (Or.inr (Or.inr (by
                dsimp [mLast, m0]; rw [show M - 1 + 1 = M by omega, Nat.mod_self])))
            by_cases hagree : σ (Fin.last M) z = σ 0 z
            · exact hprod0 hC12 hno12 σ m0
                (hA_un m0 (Finset.disjoint_right.mp (hA_disj m0 mLast hadj) hzA) hm02)
                (Or.inl (by rw [hm0_cs, ← hagree, ← hmL_succ]; exact hne0)) _
            · dsimp only [B]; rw [localEmbed_apply,
                ite_eq_right_iff.mpr (fun H => absurd (H z hzX) hagree), mul_zero]
          · let mNext : Fin M := ⟨m.1 + 1, by omega⟩
            have hnext2 : z.1 ∉ sliceActive Λ R C₂ mNext := fun hN => hnot (by
              dsimp only [isC2Var]
              have hk : 0 < m.succ.1 ∧ m.succ.1 < M := ⟨by simp, by simp; omega⟩
              simp only [hk, and_self, ↓reduceDIte]; exact ⟨by simpa [Fin.succ] using hzA, hN⟩)
            have hadj : cyclicTimeAdj M mNext m :=
              (cyclicTimeAdj_def M mNext m).mpr
                (Or.inr (Or.inr (by dsimp [mNext]; exact Nat.mod_eq_of_lt (by omega))))
            exact hprod0 hC12 hno12 σ mNext
              (hA_un mNext (Finset.disjoint_right.mp (hA_disj mNext m hadj) hzA) hnext2)
              (Or.inl (by rw [show mNext.castSucc = m.succ from Fin.ext rfl]; exact hne0)) _
      dsimp only; rw [hL0, hR0, zero_mul]

/-- Support-shrinking identity: when `C ⊆ validCells Λ R M Z` and `X ⊆ Z ⊆ Y` (`M > 0`), all
sites in `Y \ Z` remain in the on-site ground state and drop out of the trace. -/
private lemma trace_sliceProd_shrink_support {D q R : ℕ} {Cint a : ℝ}
    {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ) (hq : 2 ≤ q)
    {M : ℕ} (hM : 0 < M) {X Z Y : Finset Λ} (hXZ : X ⊆ Z) (hZY : Z ⊆ Y) (τ : ℝ)
    (A : LocalAlg (Fin q) X) {C : Finset (SpaceTimeCell Λ M)}
    (hC : C ⊆ validCells Λ R M Z) :
    (sliceProd M (fun m => sliceTerm sys Y τ (sliceU Λ R Y C m) (sliceE Λ R Y C m)) *
        localEmbed (hXZ.trans hZY) A).trace =
      (sliceProd M (fun m => sliceTerm sys Z τ (sliceU Λ R Z C m) (sliceE Λ R Z C m)) *
        localEmbed hXZ A).trace := by
  classical
  have hU_eq : ∀ m, sliceU Λ R Y C m = sliceU Λ R Z C m := fun m => by
    ext x; simp only [mem_sliceU_iff]; refine ⟨fun ⟨_, hxC⟩ => ?_, fun ⟨hxZ, hxC⟩ => ?_⟩
    · have hcv := hC hxC; rw [validCells_def] at hcv
      rcases Finset.mem_union.mp hcv with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨p, hp, hpeq⟩
        exact ⟨(Prod.mk.inj (Sum.inl.inj hpeq)).2 ▸ (Finset.mem_product.mp hp).2, hxC⟩
      · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    · have hf := (mem_bulkSites_iff Λ R Z x).mp hxZ
      exact ⟨(mem_bulkSites_iff Λ R Y x).mpr ⟨hZY hf.1, hf.2.1, hf.2.2.trans hZY⟩, hxC⟩
  have hE_eq : ∀ m, sliceE Λ R Y C m = sliceE Λ R Z C m := fun m => by
    ext z; simp only [mem_sliceE_iff, hU_eq m, Finset.mem_sdiff]
    refine ⟨fun ⟨⟨_, hnot⟩, hzC⟩ => ?_, fun ⟨⟨hzZ, hnot⟩, hzC⟩ => ⟨⟨hZY hzZ, hnot⟩, hzC⟩⟩
    have hcv := hC hzC; rw [validCells_def] at hcv
    rcases Finset.mem_union.mp hcv with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩; cases h
    · rcases Finset.mem_image.mp h2 with ⟨p, hp, hpeq⟩
      exact ⟨⟨(Prod.mk.inj (Sum.inr.inj hpeq)).2 ▸ (Finset.mem_product.mp hp).2, hnot⟩, hzC⟩
  let P_YZ : LocalAlg (Fin q) Y :=
    localEmbed (Finset.sdiff_subset : Y \ Z ⊆ Y)
      (onSiteProdOp (fun z => onSiteGroundProj sys z.1) (Y \ Z))
  have hslice_eq : ∀ m, sliceTerm sys Y τ (sliceU Λ R Y C m) (sliceE Λ R Y C m) =
      localEmbed hZY (sliceTerm sys Z τ (sliceU Λ R Z C m) (sliceE Λ R Z C m)) * P_YZ := fun m => by
    rw [hU_eq m, hE_eq m]
    let U := sliceU Λ R Z C m; let E := sliceE Λ R Z C m
    have hUZ : bulkSupp Λ R U ⊆ Z := bulkSupp_subset_of_subset_bulkSites Λ R fun x hx =>
      ((mem_sliceU_iff Λ R Z C m x).mp hx).1
    rw [sliceTerm_def, sliceTerm_def]
    split_ifs with hUY
    · rw [map_mul, localEmbed_trans', Matrix.mul_assoc]; congr 1; rw [localEmbed_trans']
      have hE_sub : E ⊆ Z :=
        fun z hz => (Finset.mem_sdiff.mp ((mem_sliceE_iff Λ R Z C m z).mp hz).1).1
      have hdisj : Disjoint (Z \ bulkSupp Λ R U) (Y \ Z) :=
        Finset.disjoint_left.mpr fun z hz1 hz2 =>
          (Finset.mem_sdiff.mp hz2).2 (Finset.mem_sdiff.mp hz1).1
      ext σ τ'; rw [localEmbed_apply, localEmbed_mul_disjoint_apply _ _ hdisj]
      have hunion : (Z \ bulkSupp Λ R U) ∪ (Y \ Z) = Y \ bulkSupp Λ R U := by
        ext z; simp only [Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => ⟨hZY h1, h2⟩)
            (fun ⟨h1, h2⟩ => ⟨h1, fun hU => h2 (hUZ hU)⟩),
          fun ⟨h1, h2⟩ => if hz : z ∈ Z then Or.inl ⟨hz, h2⟩ else Or.inr ⟨h1, hz⟩⟩
      rw [hunion]; split_ifs with hcond
      · let dFun (z : Λ) : ℂ :=
          (if z ∈ E then onSiteExcitedExp sys τ z.1 else onSiteGroundProj sys z.1)
            (if hz : z ∈ Y then σ ⟨z, hz⟩ else ⟨0, by omega⟩)
            (if hz : z ∈ Y then τ' ⟨z, hz⟩ else ⟨0, by omega⟩)
        have hLHS : onSiteProdOp
              (fun z => if z ∈ E then onSiteExcitedExp sys τ z.1 else onSiteGroundProj sys z.1)
              (Y \ bulkSupp Λ R U)
              (Finset.restrict₂ (π := fun _ => Fin q) Finset.sdiff_subset σ)
              (Finset.restrict₂ (π := fun _ => Fin q) Finset.sdiff_subset τ') =
            ∏ z ∈ Y \ bulkSupp Λ R U, dFun z := by
          rw [onSiteProdOp_apply, ← Finset.prod_coe_sort (Y \ bulkSupp Λ R U)]
          refine Finset.prod_congr rfl fun z _ => ?_
          have hzY : z.1 ∈ Y := (Finset.mem_sdiff.mp z.2).1
          dsimp only [dFun, Finset.restrict₂]
          simp only [hzY, ↓reduceDIte]
        have hRHS1 : onSiteProdOp
              (fun z => if z ∈ E then onSiteExcitedExp sys τ z.1 else onSiteGroundProj sys z.1)
              (Z \ bulkSupp Λ R U)
              (Finset.restrict₂ (π := fun _ => Fin q) (Finset.sdiff_subset.trans hZY) σ)
              (Finset.restrict₂ (π := fun _ => Fin q) (Finset.sdiff_subset.trans hZY) τ') =
            ∏ z ∈ Z \ bulkSupp Λ R U, dFun z := by
          rw [onSiteProdOp_apply, ← Finset.prod_coe_sort (Z \ bulkSupp Λ R U)]
          refine Finset.prod_congr rfl fun z _ => ?_
          have hzY : z.1 ∈ Y := hZY (Finset.mem_sdiff.mp z.2).1
          dsimp only [dFun, Finset.restrict₂]
          simp only [hzY, ↓reduceDIte]
        have hRHS2 : onSiteProdOp (fun z => onSiteGroundProj sys z.1) (Y \ Z)
              (Finset.restrict₂ (π := fun _ => Fin q) Finset.sdiff_subset σ)
              (Finset.restrict₂ (π := fun _ => Fin q) Finset.sdiff_subset τ') =
            ∏ z ∈ Y \ Z, dFun z := by
          rw [onSiteProdOp_apply, ← Finset.prod_coe_sort (Y \ Z)]
          refine Finset.prod_congr rfl fun z _ => ?_
          have hzs := Finset.mem_sdiff.mp z.2
          have hnotE : z.1 ∉ E := fun hE => hzs.2 (hE_sub hE)
          dsimp only [dFun, Finset.restrict₂]
          simp only [hnotE, ↓reduceIte, hzs.1, ↓reduceDIte]
        rw [hLHS, hRHS1, hRHS2, ← hunion, Finset.prod_union hdisj]
      · rfl
    · exact absurd (hUZ.trans hZY) hUY
  have hP_idem : P_YZ * P_YZ = P_YZ := by
    dsimp only [P_YZ]; rw [← map_mul, onSiteProdOp_mul]
    simp_rw [onSiteGroundProj_mul_self]
  have hP_comm : ∀ B : LocalAlg (Fin q) Z, localEmbed hZY B * P_YZ = P_YZ * localEmbed hZY B :=
    fun B => commute_inclusion_inclusion hZY Finset.sdiff_subset Finset.disjoint_sdiff B _
  have hprod_eq : ∀ (k : ℕ) (_ : 0 < k) (g : Fin k → LocalAlg (Fin q) Z),
      sliceProd k (fun m => localEmbed hZY (g m) * P_YZ) =
        localEmbed hZY (sliceProd k g) * P_YZ := by
    intro k; induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ g; rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [sliceProd_succ, sliceProd_zero, Matrix.mul_one]
      · rw [sliceProd_succ, sliceProd_succ, map_mul, ih hk (fun m => g m.succ),
          Matrix.mul_assoc, ← Matrix.mul_assoc P_YZ, ← hP_comm, Matrix.mul_assoc,
          Matrix.mul_assoc, hP_idem]
  simp_rw [hslice_eq]
  rw [hprod_eq M hM (fun m => sliceTerm sys Z τ (sliceU Λ R Z C m) (sliceE Λ R Z C m))]
  let G : LocalAlg (Fin q) Z :=
    sliceProd M (fun m => sliceTerm sys Z τ (sliceU Λ R Z C m) (sliceE Λ R Z C m)) *
      localEmbed hXZ A
  have hrew : localEmbed hZY (sliceProd M fun m =>
        sliceTerm sys Z τ (sliceU Λ R Z C m) (sliceE Λ R Z C m)) * P_YZ *
      localEmbed (hXZ.trans hZY) A = localEmbed hZY G * P_YZ := by
    rw [← localEmbed_trans' hXZ hZY A, Matrix.mul_assoc, ← hP_comm, ← Matrix.mul_assoc, ← map_mul]
  rw [hrew, ← trace_conjProd sys Y, conjProd_mul, conjProd_localEmbed sys hZY]
  have hP_diag : conjProd sys Y P_YZ = Matrix.diagonal fun σ : Y → Fin q =>
      ∏ z : {z : Λ // z ∈ Y \ Z}, if (σ ⟨z.1, Finset.sdiff_subset z.2⟩).1 = 0 then (1 : ℂ) else 0 :=
    onSiteProdOp_conj_productUnitary sys Finset.sdiff_subset _
      (fun _ i => if i.1 = 0 then (1 : ℂ) else 0) (fun _ _ => rfl)
  rw [hP_diag, Matrix.trace, ← trace_conjProd sys Z G, Matrix.trace]
  simp_rw [Matrix.diag_apply, Matrix.mul_diagonal, localEmbed_apply]
  let e := configurationEquiv (S := Fin q) hZY
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σZ _ => ?_
  let ζ₀ : {z : Y // z.1 ∉ Z} → Fin q := fun _ => ⟨0, by omega⟩
  rw [Finset.sum_eq_single ζ₀]
  · have hrest : Finset.restrict₂ (π := fun _ => Fin q) hZY (e.symm (σZ, ζ₀)) = σZ :=
      funext fun z =>
        configurationEquiv_symm_apply_of_mem hZY (σZ, ζ₀) (i := ⟨z.1, hZY z.2⟩) z.2
    have hprod1 : (∏ z : {z : Λ // z ∈ Y \ Z},
        if (e.symm (σZ, ζ₀) ⟨z.1, Finset.sdiff_subset z.2⟩).1 = 0 then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun z _ => by
        rw [configurationEquiv_symm_apply_of_notMem hZY (σZ, ζ₀) (Finset.mem_sdiff.mp z.2).2]
        simp [ζ₀]
    rw [ite_eq_left_iff.mpr (fun h => absurd (fun _ _ => trivial) h), hrest, hprod1, mul_one]
  · intro ζ _ hne; obtain ⟨w, hw⟩ := Function.ne_iff.mp hne
    have hw0 : (ζ w).1 ≠ 0 := fun h0 => hw (Fin.ext h0)
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨w.1.1, Finset.mem_sdiff.mpr ⟨w.1.2, w.2⟩⟩) (by
      rw [configurationEquiv_symm_apply_of_notMem hZY (σZ, ζ) w.2]; simp [hw0]), mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Exact factorization of the multi-slice trace over a compatible polymer collection `Γ`:
`\mathrm{tr}(\prod_{m=0}^{M-1} \mathrm{sliceTerm}(U_m, E_m)) =
  \prod_{\gamma \in \Gamma} w(\gamma)`. -/
theorem trace_sliceProd_eq_prod_polymerWeight {D q R : ℕ} {Cint a : ℝ}
    {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ) (hq : 2 ≤ q)
    {M : ℕ} (hM : 0 < M) (Y : Finset Λ) (τ : ℝ)
    {Γ : Finset (Finset (SpaceTimeCell Λ M))} (hΓ : Γ ∈ compatPolymerSets Λ R M Y) :
    (sliceProd M (fun m => sliceTerm sys Y τ
        (sliceU Λ R Y (Γ.biUnion id) m) (sliceE Λ R Y (Γ.biUnion id) m))).trace =
      ∏ γ ∈ Γ, polymerWeight sys τ γ := by
  induction Γ using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty, Finset.prod_empty]
    have h0 := trace_sliceProd_shrink_support sys hq hM (Finset.empty_subset ∅)
      (Finset.empty_subset Y) τ (1 : LocalAlg (Fin q) ∅) (Finset.empty_subset _)
    rw [map_one, map_one, Matrix.mul_one, Matrix.mul_one] at h0; rw [h0]
    have hterm : ∀ m : Fin M, sliceTerm sys ∅ τ (sliceU Λ R ∅ ∅ m) (sliceE Λ R ∅ ∅ m) = 1 :=
      fun m => by
        have hU0 : sliceU Λ R ∅ ∅ m = ∅ := by ext x; simp [mem_sliceU_iff]
        have hsub0 : bulkSupp Λ R ∅ ⊆ ∅ := fun z hz => by
          rcases (mem_bulkSupp_iff' Λ R ∅ z).mp hz with ⟨x, hx, _⟩
          exact False.elim (Finset.notMem_empty x hx)
        rw [hU0, sliceTerm_def]; simp only [hsub0, ↓reduceDIte]; ext σ τ'
        have h1 : σ = τ' := funext fun z => absurd z.2 (Finset.notMem_empty z.1)
        subst h1; rw [sliceDelta_empty, map_one, Matrix.one_mul, localEmbed_apply,
          onSiteProdOp_apply, Matrix.one_apply_eq]
        rw [ite_eq_left_iff.mpr fun h => absurd (fun _ _ => rfl) h]
        let _ : IsEmpty {z : Λ // z ∈ (∅ : Finset Λ) \ bulkSupp Λ R ∅} :=
          ⟨fun z => Finset.notMem_empty z.1 (Finset.sdiff_subset z.2)⟩
        exact Fintype.prod_empty _
    simp_rw [hterm]
    have hsp1 : sliceProd M (fun _ => (1 : LocalAlg (Fin q) (∅ : Finset Λ))) = 1 := by
      clear h0 hterm hM hΓ; induction M with
      | zero => rw [sliceProd_zero]
      | succ k ih => rw [sliceProd_succ, Matrix.one_mul, ih]
    rw [hsp1, Matrix.trace_one, Fintype.card_fun, Fintype.card_coe, Finset.card_empty, pow_zero,
      Nat.cast_one]
  | @insert γ Γ' hγ_not ih =>
    rcases (mem_compatPolymerSets_iff Λ R M Y (insert γ Γ')).mp hΓ with ⟨hsub, hcomp⟩
    have hΓ' : Γ' ∈ compatPolymerSets Λ R M Y :=
      (mem_compatPolymerSets_iff Λ R M Y Γ').mpr ⟨fun η hη => hsub (Finset.mem_insert_of_mem hη),
        fun p hp => hcomp p (Finset.mem_offDiag.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_offDiag.mp hp).1,
           Finset.mem_insert_of_mem (Finset.mem_offDiag.mp hp).2.1,
           (Finset.mem_offDiag.mp hp).2.2⟩)⟩
    have hγ_Y := hsub (Finset.mem_insert_self γ Γ')
    have hγ_mem := (mem_Polymers_iff Λ R M Y γ).mp hγ_Y
    have hC₁ : Γ'.biUnion id ⊆ validCells Λ R M Y := Finset.biUnion_subset.mpr fun η hη =>
      ((mem_Polymers_iff Λ R M Y η).mp (hsub (Finset.mem_insert_of_mem hη))).1
    have hno₁ : isNonOverlappingExcited Λ R M (Γ'.biUnion id) := by
      rw [isNonOverlappingExcited_def]
      intro m z hz x hx hbx
      rcases Finset.mem_biUnion.mp hz with ⟨η₁, hη₁, hz₁⟩
      rcases Finset.mem_biUnion.mp hx with ⟨η₂, hη₂, hx₂⟩
      by_cases heq : η₁ = η₂
      · subst heq; exact (isNonOverlappingExcited_def Λ R M η₁).mp ((mem_Polymers_iff Λ R M Y η₁).mp
          (hsub (Finset.mem_insert_of_mem hη₁))).2.2.2 m z hz₁ x hx₂ hbx
      · exact hcomp (η₁, η₂) (Finset.mem_offDiag.mpr
          ⟨Finset.mem_insert_of_mem hη₁, Finset.mem_insert_of_mem hη₂, heq⟩)
          ((polymerIncompat_def Λ R M _ _).mpr ⟨Sum.inr (m, z), hz₁, Sum.inl (m, x), hx₂,
            (cellIncompat_def Λ R M _ _).mpr
              ⟨Finset.not_disjoint_iff.mpr
                ⟨z, by rw [cellSupp_inr]; exact Finset.mem_singleton_self z,
                  by rw [cellSupp_inl]; exact hbx⟩,
                (cyclicTimeAdj_def M _ _).mpr (Or.inl (by rw [cellTime_inr, cellTime_inl]))⟩⟩)
    have hcomp_γ : ∀ c₁ ∈ Γ'.biUnion id, ∀ c₂ ∈ γ, ¬ cellIncompat Λ R M c₁ c₂ := by
      intro c₁ hc₁ c₂ hc₂ hinc; rcases Finset.mem_biUnion.mp hc₁ with ⟨η, hη, hc₁η⟩
      exact hcomp (η, γ) (Finset.mem_offDiag.mpr
        ⟨Finset.mem_insert_of_mem hη, Finset.mem_insert_self γ Γ',
          fun e => hγ_not ((show η = γ from e) ▸ hη)⟩)
        ((polymerIncompat_def Λ R M _ _).mpr ⟨c₁, hc₁η, c₂, hc₂, hinc⟩)
    have hunion : (insert γ Γ').biUnion id = Γ'.biUnion id ∪ γ := by
      rw [Finset.biUnion_insert, Finset.union_comm]; rfl
    rw [hunion, Finset.prod_insert hγ_not]
    have hfac := trace_sliceProd_union_mul_localEmbed_eq sys hq hM Y τ (Finset.empty_subset Y)
      (1 : LocalAlg (Fin q) ∅) hC₁ hγ_mem.1 hno₁ hγ_mem.2.2.2 hcomp_γ
      (fun _ _ _ => Finset.disjoint_empty_right _)
    rw [map_one, Matrix.mul_one, Matrix.mul_one] at hfac
    rw [hfac, ih hΓ', mul_comm]; congr 1
    have hγ_univ := polymers_subset_univ Λ R M Y hγ_Y
    have hsh := trace_sliceProd_shrink_support sys hq hM
      (Finset.empty_subset (polymerSupp Λ R γ)) ((mem_polymers_sub_iff Λ R M hγ_univ).mp hγ_Y) τ
      (1 : LocalAlg (Fin q) ∅)
      ((mem_Polymers_iff Λ R M (polymerSupp Λ R γ) γ).mp
        ((mem_polymers_sub_iff Λ R M hγ_univ).mpr Subset.rfl)).1
    rw [map_one, map_one, Matrix.mul_one, Matrix.mul_one] at hsh
    rw [hsh, polymerWeight_def, polymerOp_def]

/-- Exact factorization of the multi-slice observable trace into `polymerKernel` on the
boundary-touching polymers `Γ_X` and `∏ γ ∈ Γ \ Γ_X, polymerWeight sys τ γ` on the exterior. -/
theorem trace_sliceProd_mul_localEmbed_eq {D q R : ℕ} {Cint a : ℝ}
    {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ) (hq : 2 ≤ q)
    {M : ℕ} (hM : 0 < M) (Y : Finset Λ) (τ : ℝ) {X : Finset Λ} (hXY : X ⊆ Y)
    (A : LocalAlg (Fin q) X) {Γ : Finset (Finset (SpaceTimeCell Λ M))}
    (hΓ : Γ ∈ compatPolymerSets Λ R M Y) :
    let Γ_X := Γ.filter (touchesBoundary Λ R hM X)
    let Γ_ext := Γ \ Γ_X
    (sliceProd M (fun m => sliceTerm sys Y τ
        (sliceU Λ R Y (Γ.biUnion id) m) (sliceE Λ R Y (Γ.biUnion id) m)) *
      localEmbed hXY A).trace =
      polymerKernel sys τ A Γ_X * ∏ γ ∈ Γ_ext, polymerWeight sys τ γ := by
  intro Γ_X Γ_ext
  rcases (mem_compatPolymerSets_iff Λ R M Y Γ).mp hΓ with ⟨hsub, hcomp⟩
  have hΓ_X_sub : Γ_X ⊆ Γ := Finset.filter_subset _ _
  have hΓ_ext_sub : Γ_ext ⊆ Γ := Finset.sdiff_subset
  have hΓ_ext_mem : Γ_ext ∈ compatPolymerSets Λ R M Y :=
    (mem_compatPolymerSets_iff Λ R M Y Γ_ext).mpr
      ⟨hΓ_ext_sub.trans hsub, fun p hp => hcomp p (Finset.mem_offDiag.mpr
        ⟨hΓ_ext_sub (Finset.mem_offDiag.mp hp).1,
         hΓ_ext_sub (Finset.mem_offDiag.mp hp).2.1, (Finset.mem_offDiag.mp hp).2.2⟩)⟩
  have hno_sub : ∀ {Δ : Finset (Finset (SpaceTimeCell Λ M))}, Δ ⊆ Γ →
      Δ.biUnion id ⊆ validCells Λ R M Y ∧ isNonOverlappingExcited Λ R M (Δ.biUnion id) := by
    intro Δ hΔ
    refine ⟨Finset.biUnion_subset.mpr fun γ hγ =>
      ((mem_Polymers_iff Λ R M Y γ).mp (hsub (hΔ hγ))).1, ?_⟩
    rw [isNonOverlappingExcited_def]
    intro m z hz x hx hbx
    rcases Finset.mem_biUnion.mp hz with ⟨γ₁, hγ₁, hz₁⟩
    rcases Finset.mem_biUnion.mp hx with ⟨γ₂, hγ₂, hx₂⟩
    by_cases heq : γ₁ = γ₂
    · subst heq
      exact (isNonOverlappingExcited_def Λ R M γ₁).mp
        ((mem_Polymers_iff Λ R M Y γ₁).mp (hsub (hΔ hγ₁))).2.2.2 m z hz₁ x hx₂ hbx
    · exact hcomp (γ₁, γ₂) (Finset.mem_offDiag.mpr ⟨hΔ hγ₁, hΔ hγ₂, heq⟩)
        ((polymerIncompat_def Λ R M _ _).mpr ⟨Sum.inr (m, z), hz₁, Sum.inl (m, x), hx₂,
          (cellIncompat_def Λ R M _ _).mpr
            ⟨Finset.not_disjoint_iff.mpr
              ⟨z, by rw [cellSupp_inr]; exact Finset.mem_singleton_self z,
                by rw [cellSupp_inl]; exact hbx⟩,
              (cyclicTimeAdj_def M _ _).mpr (Or.inl (by rw [cellTime_inr, cellTime_inl]))⟩⟩)
  have hC₁ := hno_sub hΓ_X_sub; have hC₂ := hno_sub hΓ_ext_sub
  have hcomp12 : ∀ c₁ ∈ Γ_X.biUnion id, ∀ c₂ ∈ Γ_ext.biUnion id, ¬ cellIncompat Λ R M c₁ c₂ := by
    intro c₁ hc₁ c₂ hc₂ hinc
    rcases Finset.mem_biUnion.mp hc₁ with ⟨γ₁, hγ₁, hc₁'⟩
    rcases Finset.mem_biUnion.mp hc₂ with ⟨γ₂, hγ₂, hc₂'⟩
    exact hcomp (γ₁, γ₂) (Finset.mem_offDiag.mpr
      ⟨hΓ_X_sub hγ₁, hΓ_ext_sub hγ₂,
        fun e => (Finset.mem_sdiff.mp hγ₂).2 ((show γ₁ = γ₂ from e) ▸ hγ₁)⟩)
      ((polymerIncompat_def Λ R M _ _).mpr ⟨c₁, hc₁', c₂, hc₂', hinc⟩)
  have hbd2 : ∀ c₂ ∈ Γ_ext.biUnion id,
      (cellTime c₂ = ⟨0, hM⟩ ∨ cellTime c₂ = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) →
      Disjoint (cellSupp Λ R c₂) X := by
    intro c₂ hc₂ htime; rcases Finset.mem_biUnion.mp hc₂ with ⟨γ₂, hγ₂, hc₂'⟩
    by_contra hnd
    exact (Finset.mem_sdiff.mp hγ₂).2 (Finset.mem_filter.mpr
      ⟨hΓ_ext_sub hγ₂, (touchesBoundary_def Λ R hM X γ₂).mpr ⟨c₂, hc₂', htime, hnd⟩⟩)
  have hunion : Γ.biUnion id = Γ_X.biUnion id ∪ Γ_ext.biUnion id := by
    conv_lhs => rw [← Finset.union_sdiff_of_subset hΓ_X_sub]
    exact Finset.union_biUnion
  rw [hunion, trace_sliceProd_union_mul_localEmbed_eq sys hq hM Y τ hXY A hC₁.1 hC₂.1 hC₁.2 hC₂.2
    hcomp12 hbd2, trace_sliceProd_eq_prod_polymerWeight sys hq hM Y τ hΓ_ext_mem]
  congr 1
  let X_star := X ∪ Γ_X.biUnion (polymerSupp Λ R)
  have hXstar_sub_Y : X_star ⊆ Y := Finset.union_subset hXY (Finset.biUnion_subset.mpr fun γ hγ =>
    (mem_polymers_sub_iff Λ R M (polymers_subset_univ Λ R M Y (hsub (hΓ_X_sub hγ)))).mp
      (hsub (hΓ_X_sub hγ)))
  have hCX_valid : Γ_X.biUnion id ⊆ validCells Λ R M X_star := by
    intro c hc; rcases Finset.mem_biUnion.mp hc with ⟨γ, hγ, hcγ⟩
    have hγ_univ := polymers_subset_univ Λ R M Y (hsub (hΓ_X_sub hγ))
    have hsupp_sub : polymerSupp Λ R γ ⊆ X_star :=
      (Finset.subset_biUnion_of_mem (polymerSupp Λ R) hγ).trans Finset.subset_union_right
    exact ((mem_Polymers_iff Λ R M X_star γ).mp
      ((mem_polymers_sub_iff Λ R M hγ_univ).mpr hsupp_sub)).1 hcγ
  rw [polymerKernel_def]
  exact trace_sliceProd_shrink_support sys hq hM Finset.subset_union_left hXstar_sub_Y τ A hCX_valid

/-- Exact polymer partition-function identity for `tr(e^{-β H_0^Y})`. -/
theorem trace_exp_eq_polymerPartitionZ {D q R : ℕ} {Cint a : ℝ}
    {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ) (hq : 2 ≤ q)
    {M : ℕ} (hM : 0 < M) (Y : Finset Λ) (β : ℝ) :
    (NormedSpace.exp ((-β : ℂ) • sys.interaction.localHamiltonian Y)).trace =
      ProbabilityTheory.polymerPartitionZ (polymerIncompat Λ R M)
        (polymerWeight sys (β / (M : ℝ))) (Polymers Λ R M Y) := by
  have htau_eq : (-(β / (M : ℝ)) : ℂ) = -(((β / (M : ℝ) : ℝ) : ℂ)) := by push_cast; ring
  rw [exp_neg_smul_eq_sliceProd Y _ hM β]
  simp_rw [htau_eq]
  rw [sliceProd_exp_eq_sum_cells sys hq Y M (β / (M : ℝ)), Matrix.trace_sum,
    sum_cells_eq_sum_compat_polymers, ProbabilityTheory.polymerPartitionZ_def]
  rw [Finset.sum_congr rfl fun Γ hΓ =>
    trace_sliceProd_eq_prod_polymerWeight sys hq hM Y (β / (M : ℝ)) hΓ]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext Γ
  simp only [mem_compatPolymerSets_iff, Finset.mem_filter, Finset.mem_powerset, Finset.mem_offDiag]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun γ₁ hγ₁ γ₂ hγ₂ hne => h2 (γ₁, γ₂) ⟨hγ₁, hγ₂, hne⟩⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun p ⟨h1', h2', hne⟩ => h2 p.1 h1' p.2 h2' hne⟩⟩

/-- Forbidden polymers incompatible with either the observable boundary of `X` or with `Γ_X`. -/
def forbiddenPolymers {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ) (hM : 0 < M)
    (X : Finset Λ) (Γ_X : Finset (Finset (SpaceTimeCell Λ M))) :
    Finset (Finset (SpaceTimeCell Λ M)) :=
  (Polymers Λ R M Finset.univ).filter fun η =>
    touchesBoundary Λ R hM X η ∨ ∃ γ ∈ Γ_X, polymerIncompat Λ R M γ η

theorem forbiddenPolymers_def {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ) (hM : 0 < M)
    (X : Finset Λ) (Γ_X : Finset (Finset (SpaceTimeCell Λ M))) :
    forbiddenPolymers Λ R M hM X Γ_X =
      (Polymers Λ R M Finset.univ).filter fun η =>
        touchesBoundary Λ R hM X η ∨ ∃ γ ∈ Γ_X, polymerIncompat Λ R M γ η := by
  unfold forbiddenPolymers; rfl

/-- Exact cluster-expansion formula for the Gibbs expectation `\mathrm{tr}(\rho_\beta^Y A)` in
terms of `polymerKernel` and partition-function ratios. -/
theorem gibbs_trace_eq_sum_polymerKernel_ratio {D q R : ℕ} {Cint a : ℝ}
    {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ) (hq : 2 ≤ q)
    {M : ℕ} (hM : 0 < M) {X Y : Finset Λ} (hXY : X ⊆ Y) (A : LocalAlg (Fin q) X) (β : ℝ) :
    let τ := β / (M : ℝ)
    let Z := ProbabilityTheory.polymerPartitionZ (polymerIncompat Λ R M) (polymerWeight sys τ)
    (gibbsDensityMatrix (sys.interaction.localHamiltonian Y) β * localEmbed hXY A).trace =
      ∑ Γ_X ∈ (compatPolymerSets Λ R M Y).filter (fun Γ_X => ∀ γ ∈ Γ_X, touchesBoundary Λ R hM X γ),
        polymerKernel sys τ A Γ_X *
          (Z (Polymers Λ R M Y \ forbiddenPolymers Λ R M hM X Γ_X) / Z (Polymers Λ R M Y)) := by
  intro τ Z
  have hneg_smul : -(β • sys.interaction.localHamiltonian Y) =
      ((-β : ℂ) • sys.interaction.localHamiltonian Y) := by
    ext σ τ'; simp [Complex.real_smul]
  rw [gibbsDensityMatrix_eq_trace_inv_smul_exp (sys.interaction.isHermitian_localHamiltonian Y) β,
    hneg_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    trace_exp_eq_polymerPartitionZ sys hq hM Y β]
  have hnum : (NormedSpace.exp ((-β : ℂ) • sys.interaction.localHamiltonian Y) *
        localEmbed hXY A).trace =
      ∑ Γ_X ∈ (compatPolymerSets Λ R M Y).filter (fun Γ_X => ∀ γ ∈ Γ_X, touchesBoundary Λ R hM X γ),
        polymerKernel sys τ A Γ_X *
          Z (Polymers Λ R M Y \ forbiddenPolymers Λ R M hM X Γ_X) := by
    have htau_eq : (-(β / (M : ℝ)) : ℂ) = -((τ : ℝ) : ℂ) := by dsimp [τ]; push_cast; ring
    rw [exp_neg_smul_eq_sliceProd Y _ hM β]
    simp_rw [htau_eq]
    rw [sliceProd_exp_eq_sum_cells sys hq Y M τ, Finset.sum_mul, Matrix.trace_sum,
      sum_cells_eq_sum_compat_polymers]
    rw [Finset.sum_congr rfl fun Γ hΓ => trace_sliceProd_mul_localEmbed_eq sys hq hM Y τ hXY A hΓ]
    have hmap : ∀ Γ ∈ compatPolymerSets Λ R M Y,
        Γ.filter (touchesBoundary Λ R hM X) ∈
          (compatPolymerSets Λ R M Y).filter (fun Γ_X => ∀ γ ∈ Γ_X,
            touchesBoundary Λ R hM X γ) := by
      intro Γ hΓ; rcases (mem_compatPolymerSets_iff Λ R M Y Γ).mp hΓ with ⟨hsub, hcomp⟩
      exact Finset.mem_filter.mpr ⟨(mem_compatPolymerSets_iff Λ R M Y _).mpr
        ⟨(Finset.filter_subset _ _).trans hsub, fun p hp => hcomp p (Finset.mem_offDiag.mpr
          ⟨(Finset.filter_subset _ _) (Finset.mem_offDiag.mp hp).1,
           (Finset.filter_subset _ _) (Finset.mem_offDiag.mp hp).2.1,
           (Finset.mem_offDiag.mp hp).2.2⟩)⟩, fun γ hγ => (Finset.mem_filter.mp hγ).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun Γ_X hΓ_X => ?_
    dsimp only [Z]
    have hZ_sum_eq :
        ProbabilityTheory.polymerPartitionZ (polymerIncompat Λ R M) (polymerWeight sys τ)
          (Polymers Λ R M Y \ forbiddenPolymers Λ R M hM X Γ_X) =
        ∑ Γ ∈ @Finset.filter _
            (fun Γ => ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → ¬ polymerIncompat Λ R M γ₁ γ₂)
            (Classical.decPred _)
            (Polymers Λ R M Y \ forbiddenPolymers Λ R M hM X Γ_X).powerset,
          ∏ γ ∈ Γ, polymerWeight sys τ γ := by
      rw [ProbabilityTheory.polymerPartitionZ_def]
      congr 2
    rw [hZ_sum_eq, Finset.mul_sum]
    rcases Finset.mem_filter.mp hΓ_X with ⟨hΓ_X_comp, hΓ_X_bd⟩
    rcases (mem_compatPolymerSets_iff Λ R M Y Γ_X).mp hΓ_X_comp with ⟨hΓ_X_sub, hΓ_X_inc⟩
    refine Finset.sum_bij (fun Γ _ => Γ \ Γ_X) ?_ ?_ ?_ fun Γ hΓ => by
      rw [(Finset.mem_filter.mp hΓ).2]
    · intro Γ hΓ
      rcases Finset.mem_filter.mp hΓ with ⟨hΓc, hfilt⟩
      rcases (mem_compatPolymerSets_iff Λ R M Y Γ).mp hΓc with ⟨hΓsub, hΓinc⟩
      refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_powerset.mpr fun η hη => ?_,
         fun γ₁ hγ₁ γ₂ hγ₂ hne => hΓinc (γ₁, γ₂) (Finset.mem_offDiag.mpr
           ⟨Finset.sdiff_subset hγ₁, Finset.sdiff_subset hγ₂, hne⟩)⟩
      rcases Finset.mem_sdiff.mp hη with ⟨hηΓ, hηnot⟩
      refine Finset.mem_sdiff.mpr ⟨hΓsub hηΓ, fun hforb => ?_⟩
      rcases (Finset.mem_filter.mp hforb).2 with htb | ⟨γ, hγX, hinc⟩
      · exact hηnot (hfilt ▸ Finset.mem_filter.mpr ⟨hηΓ, htb⟩)
      · exact hΓinc (γ, η) (Finset.mem_offDiag.mpr
          ⟨(Finset.filter_subset _ _) (hfilt.symm ▸ hγX), hηΓ,
            fun e => hηnot ((show γ = η from e) ▸ hγX)⟩) hinc
    · intro Γ₁ h₁ Γ₂ h₂ heq
      have hs1 : Γ_X ⊆ Γ₁ := (Finset.mem_filter.mp h₁).2 ▸ Finset.filter_subset _ _
      have hs2 : Γ_X ⊆ Γ₂ := (Finset.mem_filter.mp h₂).2 ▸ Finset.filter_subset _ _
      rw [← Finset.union_sdiff_of_subset hs1, ← Finset.union_sdiff_of_subset hs2, heq]
    · intro Γ_ext hΓ_ext
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hΓ_ext with ⟨hsub_e, hinc_e⟩
      have hsub_e' := Finset.mem_powerset.mp hsub_e
      have hdisj : Disjoint Γ_X Γ_ext := Finset.disjoint_left.mpr fun γ hγX hγe =>
        (Finset.mem_sdiff.mp (hsub_e' hγe)).2 (Finset.mem_filter.mpr
          ⟨polymers_subset_univ Λ R M Y (hΓ_X_sub hγX), Or.inl (hΓ_X_bd γ hγX)⟩)
      refine ⟨Γ_X ∪ Γ_ext, Finset.mem_filter.mpr ⟨(mem_compatPolymerSets_iff Λ R M Y _).mpr
        ⟨Finset.union_subset hΓ_X_sub (hsub_e'.trans Finset.sdiff_subset), fun p hp => ?_⟩, ?_⟩,
        Finset.union_sdiff_cancel_left hdisj⟩
      · rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
        rcases Finset.mem_union.mp h1 with h1X | h1e <;>
          rcases Finset.mem_union.mp h2 with h2X | h2e
        · exact hΓ_X_inc p (Finset.mem_offDiag.mpr ⟨h1X, h2X, hne⟩)
        · exact fun hinc => (Finset.mem_sdiff.mp (hsub_e' h2e)).2 (Finset.mem_filter.mpr
            ⟨polymers_subset_univ Λ R M Y ((hsub_e'.trans Finset.sdiff_subset) h2e),
             Or.inr ⟨p.1, h1X, hinc⟩⟩)
        · exact fun hinc => (Finset.mem_sdiff.mp (hsub_e' h1e)).2 (Finset.mem_filter.mpr
            ⟨polymers_subset_univ Λ R M Y ((hsub_e'.trans Finset.sdiff_subset) h1e),
             Or.inr ⟨p.2, h2X, (instSymmPolymerIncompat Λ R M).symm _ _ hinc⟩⟩)
        · exact hinc_e p.1 h1e p.2 h2e hne
      · ext γ; simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨h, htb⟩ => h.elim id fun he => False.elim ((Finset.mem_sdiff.mp (hsub_e' he)).2
            (Finset.mem_filter.mpr
              ⟨polymers_subset_univ Λ R M Y ((hsub_e'.trans Finset.sdiff_subset) he), Or.inl htb⟩)),
          fun hX => ⟨Or.inl hX, hΓ_X_bd γ hX⟩⟩
  rw [hnum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by dsimp only [Z, τ]; ring

end ProductBasisTraceFactorization

end Papers.arxiv_2610_25249
