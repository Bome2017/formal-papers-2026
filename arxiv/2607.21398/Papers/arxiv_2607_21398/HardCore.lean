module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianqiang Li, Zhuowei Liu, "A Hard-Core
   Subshift Whose Sofic Mean Dimension Depends on the Sofic Approximation", arXiv:2607.21398,
   https://arxiv.org/abs/2607.21398. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21398.Defs
public import PaperLib.Dynamics.SoficMeanDimension.OpenCover

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Lattice

/-!
# Properties of the Hard-Core Subshift and Model-Dimension Formula

This module formalizes Section 3 and Theorem 1.1 of Xianqiang Li and Zhuowei Liu's
*"A Hard-Core Subshift Whose Sofic Mean Dimension Depends on the Sofic Approximation"*
(`arXiv:2607.21398v1`, `math.DS`):

1. Safe-symbol gluing (`hardCoreGlue`, `hardCore_glue`) and topological mixing of the free-group
   action on `HardCoreSubshift r` (`isTopologicallyMixing_hardCoreSubshift`, Proposition 3.1).
2. Exact cube microstate construction (`exactCubeWeight`, `exactCubeMap`) on an independent set
   of an action graph, equivariance (`exactCubeMap_smul`), topological embedding into every
   microstate space (`isEmbedding_exactCubeMap`), and sup-metric isometry under
   `rootCoordPseudometric r` (`prodDistInfty_rootCoordPseudometric_exactCubeMap`, Lemma 3.2).
3. Topological and metric mean dimension lower bounds by `indepRatioLimsup d σ`
   (`indepRatioLimsup_le_soficMeanDim`, `indepRatioLimsup_le_soficLowerMetricMeanDimWith`,
   Proposition 3.3 and Corollary 3.4).
4. Threshold sparsity lemma for microstates (`exists_subset_isActionGraphIndep_thresholdVertices`,
   `thresholdVertices_card_le`, Lemma 3.5) and the matching metric mean dimension upper bound
   (`soficUpperMetricMeanDimWith_le_indepRatioLimsup`, Proposition 3.6).
5. The model-dimension formula (`model_dimension_formula`, Theorem 1.1).

## Main declarations

- `Papers.arxiv_2607_21398.hardCoreGlue`, `Papers.arxiv_2607_21398.hardCore_glue`,
  `Papers.arxiv_2607_21398.isTopologicallyMixing_hardCoreSubshift`: safe-symbol gluing and
  topological mixing.
- `Papers.arxiv_2607_21398.exactCubeWeight`, `Papers.arxiv_2607_21398.exactCubeMap`,
  `Papers.arxiv_2607_21398.exactCubeMap_smul`,
  `Papers.arxiv_2607_21398.exactCubeMap_mem_soficMapSet`,
  `Papers.arxiv_2607_21398.isEmbedding_exactCubeMap`,
  `Papers.arxiv_2607_21398.prodDistInfty_rootCoordPseudometric_exactCubeMap`,
  `Papers.arxiv_2607_21398.isometry_exactCubeMap`: exact cube microstates.
- `Papers.arxiv_2607_21398.indepRatioLimsup_le_soficMeanDim`,
  `Papers.arxiv_2607_21398.indepRatioLimsup_le_soficLowerMetricMeanDimWith`,
  `Papers.arxiv_2607_21398.indepRatioLimsup_le_soficUpperMetricMeanDimWith`: lower bounds.
- `Papers.arxiv_2607_21398.generatorInvFinset`,
  `Papers.arxiv_2607_21398.thresholdVertices`,
  `Papers.arxiv_2607_21398.exists_subset_isActionGraphIndep_thresholdVertices`,
  `Papers.arxiv_2607_21398.thresholdVertices_card_le`: threshold lemma.
- `Papers.arxiv_2607_21398.soficUpperMetricMeanDimWith_le_indepRatioLimsup`,
  `Papers.arxiv_2607_21398.soficLowerMetricMeanDimWith_le_indepRatioLimsup`,
  `Papers.arxiv_2607_21398.model_dimension_formula`: upper bounds and full coincidence formula.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.21398v1`):

- Section 3.1 (`prop:mixing`): `hardCoreGlue`, `hardCore_glue`,
  `isTopologicallyMixing_hardCoreSubshift`.
- Section 3.2 (`lem:exact-cube`, `prop:top-lower`, `prop:metric-lower`): `exactCubeWeight`,
  `exactCubeMap`, `exactCubeMap_smul`, `exactCubeMap_mem_soficMapSet`,
  `isEmbedding_exactCubeMap`, `prodDistInfty_rootCoordPseudometric_exactCubeMap`,
  `isometry_exactCubeMap`, `indepRatioLimsup_le_soficMeanDim`,
  `indepRatioLimsup_le_soficLowerMetricMeanDimWith`,
  `indepRatioLimsup_le_soficUpperMetricMeanDimWith`.
- Section 3.3 (`lem:threshold`, `prop:metric-upper`): `generatorInvFinset`, `thresholdVertices`,
  `exists_subset_isActionGraphIndep_thresholdVertices`, `thresholdVertices_card_le`,
  `soficUpperMetricMeanDimWith_le_indepRatioLimsup`,
  `soficLowerMetricMeanDimWith_le_indepRatioLimsup`.
- Section 1 & Section 3.3 (`thm:model-formula`): `model_dimension_formula`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2607_21398

/-! ### 1. Safe-symbol gluing and topological mixing -/

section Mixing

private lemma freeGroup_cayley_edge_gen {r : ℕ} (g : FreeGroup (Fin r)) (j : Fin r) :
    (cayleySimpleGraph (Set.range (FreeGroup.of : Fin r → FreeGroup (Fin r)))).Adj
      g (g * FreeGroup.of j) :=
  cayleySimpleGraph_freeGroupGenerators.mpr ⟨j, Or.inl rfl⟩

/-- Gluing two hard-core configurations supported on finite sets `A, B ⊆ F_r` separated by
graph distance at least two in the Cayley graph, extending by the safe symbol `0` elsewhere. -/
noncomputable def hardCoreGlue {r : ℕ} (A B : Finset (FreeGroup (Fin r)))
    (hsep : ∀ a ∈ A, ∀ b ∈ B,
      ¬ (cayleySimpleGraph (Set.range (FreeGroup.of : Fin r → FreeGroup (Fin r)))).Adj a b)
    (x y : HardCoreSubshift r) : HardCoreSubshift r :=
  HardCoreSubshift.mkOfFn
    (fun g ↦ if g ∈ A then x.coord g else if g ∈ B then y.coord g else ⟨0, le_rfl, zero_le_one⟩)
    fun g j ↦ by
      have hadj := freeGroup_cayley_edge_gen g j
      by_cases hgA : g ∈ A
      · by_cases hhA : g * FreeGroup.of j ∈ A
        · simp [hgA, hhA, x.hardCore g j]
        · by_cases hhB : g * FreeGroup.of j ∈ B
          · exact False.elim (hsep g hgA _ hhB hadj)
          · simp [hgA, hhA, hhB]
      · by_cases hgB : g ∈ B
        · by_cases hhA : g * FreeGroup.of j ∈ A
          · exact False.elim (hsep _ hhA g hgB hadj.symm)
          · by_cases hhB : g * FreeGroup.of j ∈ B
            · simp [hgA, hgB, hhA, hhB, y.hardCore g j]
            · simp [hgA, hgB, hhA, hhB]
        · simp [hgA, hgB]

theorem hardCoreGlue_coord {r : ℕ} {A B : Finset (FreeGroup (Fin r))}
    (hsep : ∀ a ∈ A, ∀ b ∈ B,
      ¬ (cayleySimpleGraph (Set.range (FreeGroup.of : Fin r → FreeGroup (Fin r)))).Adj a b)
    (x y : HardCoreSubshift r) (g : FreeGroup (Fin r)) :
    (hardCoreGlue A B hsep x y).coord g =
      if g ∈ A then x.coord g else if g ∈ B then y.coord g else ⟨0, le_rfl, zero_le_one⟩ :=
  HardCoreSubshift.mkOfFn_coord _ _ g

@[simp, grind =]
theorem hardCoreGlue_coord_left {r : ℕ} {A B : Finset (FreeGroup (Fin r))}
    (hsep : ∀ a ∈ A, ∀ b ∈ B,
      ¬ (cayleySimpleGraph (Set.range (FreeGroup.of : Fin r → FreeGroup (Fin r)))).Adj a b)
    (x y : HardCoreSubshift r) {g : FreeGroup (Fin r)} (hg : g ∈ A) :
    (hardCoreGlue A B hsep x y).coord g = x.coord g := by
  rw [hardCoreGlue_coord]
  exact ite_eq_left_iff.mpr fun h ↦ (h hg).elim

@[simp, grind =]
theorem hardCoreGlue_coord_right {r : ℕ} {A B : Finset (FreeGroup (Fin r))}
    (hdisj : Disjoint A B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B,
      ¬ (cayleySimpleGraph (Set.range (FreeGroup.of : Fin r → FreeGroup (Fin r)))).Adj a b)
    (x y : HardCoreSubshift r) {g : FreeGroup (Fin r)} (hg : g ∈ B) :
    (hardCoreGlue A B hsep x y).coord g = y.coord g := by
  have hgA : g ∉ A := Finset.disjoint_right.mp hdisj hg
  rw [hardCoreGlue_coord, ite_eq_right_iff.mpr fun h ↦ (hgA h).elim]
  exact ite_eq_left_iff.mpr fun h ↦ (h hg).elim

@[simp, grind =]
theorem hardCoreGlue_coord_outside {r : ℕ} {A B : Finset (FreeGroup (Fin r))}
    (hsep : ∀ a ∈ A, ∀ b ∈ B,
      ¬ (cayleySimpleGraph (Set.range (FreeGroup.of : Fin r → FreeGroup (Fin r)))).Adj a b)
    (x y : HardCoreSubshift r) {g : FreeGroup (Fin r)} (hgA : g ∉ A) (hgB : g ∉ B) :
    (hardCoreGlue A B hsep x y).coord g = ⟨0, le_rfl, zero_le_one⟩ := by
  rw [hardCoreGlue_coord, ite_eq_right_iff.mpr fun h ↦ (hgA h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hgB h).elim]

/-- Safe-symbol gluing lemma for legal finite patterns `p, q` on finite sets `A, B ⊆ F_r` with no
Cayley edge between `A` and `B`. -/
theorem hardCore_glue {r : ℕ} (A B : Finset (FreeGroup (Fin r)))
    (hdisj : Disjoint A B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B,
      ¬ (cayleySimpleGraph (Set.range (FreeGroup.of : Fin r → FreeGroup (Fin r)))).Adj a b)
    (p q : FreeGroup (Fin r) → Set.Icc (0 : ℝ) 1)
    (hp : ∃ x : HardCoreSubshift r, ∀ a ∈ A, p a = x.coord a)
    (hq : ∃ y : HardCoreSubshift r, ∀ b ∈ B, q b = y.coord b) :
    ∃ z : HardCoreSubshift r,
      (∀ a ∈ A, z.coord a = p a) ∧
      (∀ b ∈ B, z.coord b = q b) ∧
      (∀ g, g ∉ A → g ∉ B → z.coord g = ⟨0, le_rfl, zero_le_one⟩) := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hq
  refine ⟨hardCoreGlue A B hsep x y, fun a ha ↦ ?_, fun b hb ↦ ?_, fun g hgA hgB ↦ ?_⟩
  · rw [hardCoreGlue_coord_left _ _ _ ha, hx a ha]
  · rw [hardCoreGlue_coord_right hdisj _ _ _ hb, hy b hb]
  · exact hardCoreGlue_coord_outside _ _ _ hgA hgB

private lemma exists_finset_cylinder_mem_open {r : ℕ} {U : Set (HardCoreSubshift r)}
    (hU : IsOpen U) {x₀ : HardCoreSubshift r} (hx₀ : x₀ ∈ U) :
    ∃ A : Finset (FreeGroup (Fin r)),
      ∀ z : HardCoreSubshift r, (∀ a ∈ A, z.coord a = x₀.coord a) → z ∈ U := by
  let φ : HardCoreSubshift r → (FreeGroup (Fin r) → Set.Icc (0 : ℝ) 1) :=
    Subtype.val ∘ ⇑(hardCoreHomeomorph r)
  have hφ_emb : Topology.IsEmbedding φ :=
    Topology.IsEmbedding.subtypeVal.comp (hardCoreHomeomorph r).isEmbedding
  obtain ⟨W, hW_open, hW_eq⟩ := hφ_emb.isInducing.isOpen_iff.mp hU
  have hx₀W : φ x₀ ∈ W := by
    rw [← Set.mem_preimage, hW_eq]
    exact hx₀
  obtain ⟨A, t, ht, hpi⟩ := isOpen_pi_iff.mp hW_open (φ x₀) hx₀W
  refine ⟨A, fun z hz ↦ ?_⟩
  rw [← hW_eq]
  refine hpi fun a ha ↦ ?_
  have hza : φ z a = z.coord a := by
    simp [φ, HardCoreSubshift.coord_def, hardCoreHomeomorph_apply]
  have hx0a : φ x₀ a = x₀.coord a := by
    simp [φ, HardCoreSubshift.coord_def, hardCoreHomeomorph_apply]
  rw [hza, hz a ha, ← hx0a]
  exact (ht a ha).2

/-- The free-group shift action `FreeGroup (Fin r) ↷ HardCoreSubshift r` is topologically
mixing. -/
theorem isTopologicallyMixing_hardCoreSubshift (r : ℕ) :
    MulAction.IsTopologicallyMixing (FreeGroup (Fin r)) (HardCoreSubshift r) := by
  classical
  rw [MulAction.isTopologicallyMixing_iff_smul_inter]
  intro U V hU hUne hV hVne
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨y₀, hy₀⟩ := hVne
  obtain ⟨A, hA⟩ := exists_finset_cylinder_mem_open hU hx₀
  obtain ⟨B, hB⟩ := exists_finset_cylinder_mem_open hV hy₀
  let S₁ : Finset (FreeGroup (Fin r)) :=
    insert 1 ((Finset.univ.image (FreeGroup.of : Fin r → FreeGroup (Fin r))) ∪
      (Finset.univ.image fun j : Fin r ↦ (FreeGroup.of j)⁻¹))
  let K : Finset (FreeGroup (Fin r)) :=
    (B ×ˢ (A ×ˢ S₁)).image fun p ↦ p.1 * p.2.2 * p.2.1⁻¹
  refine ⟨K, fun g hgK ↦ ?_⟩
  let B' : Finset (FreeGroup (Fin r)) := B.image fun b ↦ g⁻¹ * b
  have hdisj : Disjoint A B' := by
    rw [Finset.disjoint_left]
    intro a ha hb'
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hb'
    have hg_eq : g = b * 1 * a⁻¹ := by
      have h1 : g * a = b := by rw [← hba, mul_inv_cancel_left]
      rw [mul_one, ← h1, mul_inv_cancel_right]
    apply hgK
    exact Finset.mem_image.mpr ⟨(b, a, 1),
      Finset.mem_product.mpr ⟨hb, Finset.mem_product.mpr ⟨ha, Finset.mem_insert_self _ _⟩⟩,
      hg_eq.symm⟩
  have hsep : ∀ a ∈ A, ∀ b' ∈ B',
      ¬ (cayleySimpleGraph (Set.range (FreeGroup.of : Fin r → FreeGroup (Fin r)))).Adj a b' := by
    intro a ha b' hb' hadj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    rcases cayleySimpleGraph_freeGroupGenerators.mp hadj with ⟨j, heq | heq⟩
    · have hg_eq : g = b * (FreeGroup.of j)⁻¹ * a⁻¹ := by
        have h1 : b = g * (a * FreeGroup.of j) := by rw [← heq, mul_inv_cancel_left]
        calc g = g * (a * FreeGroup.of j) * (FreeGroup.of j)⁻¹ * a⁻¹ := by
                simp [mul_assoc]
          _ = b * (FreeGroup.of j)⁻¹ * a⁻¹ := by rw [← h1]
      apply hgK
      refine Finset.mem_image.mpr ⟨(b, a, (FreeGroup.of j)⁻¹),
        Finset.mem_product.mpr ⟨hb, Finset.mem_product.mpr ⟨ha, ?_⟩⟩, hg_eq.symm⟩
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    · have hg_eq : g = b * FreeGroup.of j * a⁻¹ := by
        have h1 : b = g * (a * (FreeGroup.of j)⁻¹) := by rw [← heq, mul_inv_cancel_left]
        calc g = g * (a * (FreeGroup.of j)⁻¹) * FreeGroup.of j * a⁻¹ := by
                simp [mul_assoc]
          _ = b * FreeGroup.of j * a⁻¹ := by rw [← h1]
      apply hgK
      refine Finset.mem_image.mpr ⟨(b, a, FreeGroup.of j),
        Finset.mem_product.mpr ⟨hb, Finset.mem_product.mpr ⟨ha, ?_⟩⟩, hg_eq.symm⟩
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  let z := hardCoreGlue A B' hsep x₀ (g⁻¹ • y₀)
  refine ⟨g • z, Set.mem_smul_set.mpr ⟨z, hA z fun a ha ↦ ?_, rfl⟩, hB (g • z) fun b hb ↦ ?_⟩
  · exact hardCoreGlue_coord_left hsep x₀ (g⁻¹ • y₀) ha
  · have hmem : g⁻¹ * b ∈ B' := Finset.mem_image_of_mem _ hb
    rw [HardCoreSubshift.smul_coord, hardCoreGlue_coord_right hdisj hsep x₀ (g⁻¹ • y₀) hmem,
      HardCoreSubshift.smul_coord, inv_inv, mul_inv_cancel_left]

end Mixing

/-! ### 2. Exact cube microstates -/

section ExactCube

/-- Weight vector $a_z : V \to [0, 1]$ extending $z \in [0, 1]^I$ by $0$ outside $I$. -/
noncomputable def exactCubeWeight {V : Type*} (I : Set V) (z : I → Set.Icc (0 : ℝ) 1)
    (v : V) : Set.Icc (0 : ℝ) 1 :=
  let := Classical.propDecidable
  if hv : v ∈ I then z ⟨v, hv⟩ else ⟨0, le_rfl, zero_le_one⟩

theorem exactCubeWeight_def {V : Type*} (I : Set V) (z : I → Set.Icc (0 : ℝ) 1) (v : V) :
    exactCubeWeight I z v =
      let := Classical.propDecidable
      if hv : v ∈ I then z ⟨v, hv⟩ else ⟨0, le_rfl, zero_le_one⟩ := by rfl

@[simp, grind =]
theorem exactCubeWeight_mem {V : Type*} {I : Set V} {z : I → Set.Icc (0 : ℝ) 1} {v : V}
    (hv : v ∈ I) : exactCubeWeight I z v = z ⟨v, hv⟩ := by
  classical
  simp [exactCubeWeight_def, hv]

@[simp, grind =]
theorem exactCubeWeight_notMem {V : Type*} {I : Set V} {z : I → Set.Icc (0 : ℝ) 1} {v : V}
    (hv : v ∉ I) : exactCubeWeight I z v = ⟨0, le_rfl, zero_le_one⟩ := by
  classical
  simp [exactCubeWeight_def, hv]

/-- Exact cube microstate map $\Phi_z : V \to X_{\mathrm{hc}}$ associated to an action
homomorphism $\sigma : F_r \to \mathrm{Sym}(V)$, an independent set $I \subseteq V$, and
$z \in [0, 1]^I$, defined by $\Phi_z(v)_g = a_z(\sigma(g^{-1}) v)$. -/
noncomputable def exactCubeMap {r : ℕ} {V : Type*} (σ : FreeGroup (Fin r) →* Equiv.Perm V)
    (I : Set V) (hI : IsActionGraphIndep σ I) (z : I → Set.Icc (0 : ℝ) 1) (v : V) :
    HardCoreSubshift r :=
  HardCoreSubshift.mkOfFn (fun g ↦ exactCubeWeight I z (σ g⁻¹ v)) fun g j ↦ by
    have hinv : σ (g * FreeGroup.of j)⁻¹ v = σ (FreeGroup.of j)⁻¹ (σ g⁻¹ v) := by
      rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply]
    rw [hinv]
    by_cases h1 : σ g⁻¹ v ∈ I
    · have h2 : σ (FreeGroup.of j)⁻¹ (σ g⁻¹ v) ∉ I := fun hmem ↦
        isActionGraphIndep_iff_inv.mp hI _ h1 _ hmem j rfl
      rw [exactCubeWeight_notMem h2]
      simp
    · rw [exactCubeWeight_notMem h1]
      simp

theorem exactCubeMap_def {r : ℕ} {V : Type*} (σ : FreeGroup (Fin r) →* Equiv.Perm V)
    (I : Set V) (hI : IsActionGraphIndep σ I) (z : I → Set.Icc (0 : ℝ) 1) (v : V) :
    exactCubeMap σ I hI z v =
      HardCoreSubshift.mkOfFn (fun g ↦ exactCubeWeight I z (σ g⁻¹ v)) fun g j ↦ by
        have hinv : σ (g * FreeGroup.of j)⁻¹ v = σ (FreeGroup.of j)⁻¹ (σ g⁻¹ v) := by
          rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply]
        rw [hinv]
        by_cases h1 : σ g⁻¹ v ∈ I
        · have h2 : σ (FreeGroup.of j)⁻¹ (σ g⁻¹ v) ∉ I := fun hmem ↦
            isActionGraphIndep_iff_inv.mp hI _ h1 _ hmem j rfl
          rw [exactCubeWeight_notMem h2]
          simp
        · rw [exactCubeWeight_notMem h1]
          simp := by rfl

@[simp, grind =]
theorem exactCubeMap_coord {r : ℕ} {V : Type*} (σ : FreeGroup (Fin r) →* Equiv.Perm V)
    (I : Set V) (hI : IsActionGraphIndep σ I) (z : I → Set.Icc (0 : ℝ) 1) (v : V)
    (g : FreeGroup (Fin r)) :
    (exactCubeMap σ I hI z v).coord g = exactCubeWeight I z (σ g⁻¹ v) := by
  exact HardCoreSubshift.mkOfFn_coord _ _ g

theorem exactCubeMap_smul {r : ℕ} {V : Type*} (σ : FreeGroup (Fin r) →* Equiv.Perm V)
    (I : Set V) (hI : IsActionGraphIndep σ I) (z : I → Set.Icc (0 : ℝ) 1)
    (h : FreeGroup (Fin r)) (v : V) :
    exactCubeMap σ I hI z (σ h v) = h • exactCubeMap σ I hI z v := by
  refine HardCoreSubshift.ext_coord fun g ↦ ?_
  rw [exactCubeMap_coord, HardCoreSubshift.smul_coord, exactCubeMap_coord]
  congr 1
  rw [mul_inv_rev, inv_inv, map_mul, Equiv.Perm.mul_apply]

theorem exactCubeMap_mem_soficMapSet {r d : ℕ}
    (σ : FreeGroup (Fin r) →* Equiv.Perm (Fin d))
    (I : Set (Fin d)) (hI : IsActionGraphIndep σ I) (z : I → Set.Icc (0 : ℝ) 1)
    {ρ : HardCoreSubshift r → HardCoreSubshift r → ℝ}
    (hρ : TopologicalSpace.IsContinuousPseudometricFn ρ)
    (F : Finset (FreeGroup (Fin r))) {δ : ℝ} (hδ : 0 < δ) :
    exactCubeMap σ I hI z ∈
      Dynamics.soficMapSet (FreeGroup (Fin r)) ρ F δ (fun g ↦ σ g) := by
  rw [Dynamics.mem_soficMapSet_iff]
  intro s _
  have hcomp : exactCubeMap σ I hI z ∘ σ s = fun k ↦ s • exactCubeMap σ I hI z k :=
    funext fun k ↦ exactCubeMap_smul σ I hI z s k
  rw [hcomp, Dynamics.prodDistL2_self hρ.dist_self]
  exact hδ.le

theorem continuous_exactCubeMap {r : ℕ} {V : Type*} (σ : FreeGroup (Fin r) →* Equiv.Perm V)
    (I : Set V) (hI : IsActionGraphIndep σ I) :
    Continuous (exactCubeMap σ I hI) := by
  classical
  refine continuous_pi fun v ↦ continuous_iff_hardCore_coord.mpr fun g ↦ ?_
  simp only [exactCubeMap_coord]
  by_cases hmem : σ g⁻¹ v ∈ I
  · have heq : (fun z : I → Set.Icc (0 : ℝ) 1 ↦ exactCubeWeight I z (σ g⁻¹ v)) =
        fun z ↦ z ⟨σ g⁻¹ v, hmem⟩ := funext fun z ↦ exactCubeWeight_mem hmem
    rw [heq]
    exact continuous_apply (⟨σ g⁻¹ v, hmem⟩ : I)
  · have heq : (fun z : I → Set.Icc (0 : ℝ) 1 ↦ exactCubeWeight I z (σ g⁻¹ v)) =
        fun _ ↦ (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) :=
      funext fun z ↦ exactCubeWeight_notMem hmem
    rw [heq]
    exact continuous_const

theorem injective_exactCubeMap {r : ℕ} {V : Type*} (σ : FreeGroup (Fin r) →* Equiv.Perm V)
    (I : Set V) (hI : IsActionGraphIndep σ I) :
    Function.Injective (exactCubeMap σ I hI) := by
  intro z z' hzz'
  funext ⟨v, hv⟩
  have hcoord : (exactCubeMap σ I hI z v).coord 1 = (exactCubeMap σ I hI z' v).coord 1 :=
    congrArg (fun φ ↦ (φ v).coord 1) hzz'
  simpa [exactCubeMap_coord, inv_one, map_one, hv] using hcoord

/-- Map sending $z \in [0, 1]^I$ to the exact cube microstate $\Phi_z$ viewed in
`Dynamics.soficMapSet`. -/
noncomputable def exactCubeMicrostateMap {r d : ℕ}
    (σ : FreeGroup (Fin r) →* Equiv.Perm (Fin d))
    (I : Set (Fin d)) (hI : IsActionGraphIndep σ I)
    {ρ : HardCoreSubshift r → HardCoreSubshift r → ℝ}
    (hρ : TopologicalSpace.IsContinuousPseudometricFn ρ)
    (F : Finset (FreeGroup (Fin r))) {δ : ℝ} (hδ : 0 < δ) :
    (I → Set.Icc (0 : ℝ) 1) →
      ↥(Dynamics.soficMapSet (FreeGroup (Fin r)) ρ F δ (fun g ↦ σ g)) :=
  fun z ↦ ⟨exactCubeMap σ I hI z, exactCubeMap_mem_soficMapSet σ I hI z hρ F hδ⟩

theorem exactCubeMicrostateMap_def {r d : ℕ}
    (σ : FreeGroup (Fin r) →* Equiv.Perm (Fin d))
    (I : Set (Fin d)) (hI : IsActionGraphIndep σ I)
    {ρ : HardCoreSubshift r → HardCoreSubshift r → ℝ}
    (hρ : TopologicalSpace.IsContinuousPseudometricFn ρ)
    (F : Finset (FreeGroup (Fin r))) {δ : ℝ} (hδ : 0 < δ) :
    exactCubeMicrostateMap σ I hI hρ F hδ =
      fun z ↦ ⟨exactCubeMap σ I hI z, exactCubeMap_mem_soficMapSet σ I hI z hρ F hδ⟩ := by rfl

@[simp, grind =]
theorem exactCubeMicrostateMap_apply {r d : ℕ}
    (σ : FreeGroup (Fin r) →* Equiv.Perm (Fin d))
    (I : Set (Fin d)) (hI : IsActionGraphIndep σ I)
    {ρ : HardCoreSubshift r → HardCoreSubshift r → ℝ}
    (hρ : TopologicalSpace.IsContinuousPseudometricFn ρ)
    (F : Finset (FreeGroup (Fin r))) {δ : ℝ} (hδ : 0 < δ)
    (z : I → Set.Icc (0 : ℝ) 1) :
    (exactCubeMicrostateMap σ I hI hρ F hδ z).1 = exactCubeMap σ I hI z := by rfl

theorem isEmbedding_exactCubeMap {r d : ℕ}
    (σ : FreeGroup (Fin r) →* Equiv.Perm (Fin d))
    (I : Set (Fin d)) (hI : IsActionGraphIndep σ I)
    {ρ : HardCoreSubshift r → HardCoreSubshift r → ℝ}
    (hρ : TopologicalSpace.IsContinuousPseudometricFn ρ)
    (F : Finset (FreeGroup (Fin r))) {δ : ℝ} (hδ : 0 < δ) :
    Topology.IsEmbedding (exactCubeMicrostateMap σ I hI hρ F hδ) := by
  have hcont : Continuous (exactCubeMicrostateMap σ I hI hρ F hδ) :=
    (continuous_exactCubeMap σ I hI).subtype_mk _
  have hinj : Function.Injective (exactCubeMicrostateMap σ I hI hρ F hδ) :=
    fun z z' h ↦ injective_exactCubeMap σ I hI (congrArg Subtype.val h)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

theorem prodDistInfty_rootCoordPseudometric_exactCubeMap {r d : ℕ}
    (σ : FreeGroup (Fin r) →* Equiv.Perm (Fin d))
    (I : Set (Fin d)) (hI : IsActionGraphIndep σ I) [Fintype I]
    (z z' : I → Set.Icc (0 : ℝ) 1) :
    Dynamics.prodDistInfty (rootCoordPseudometric r)
      (exactCubeMap σ I hI z) (exactCubeMap σ I hI z') = dist z z' := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : Subsingleton (I → Set.Icc (0 : ℝ) 1) :=
      ⟨fun a b ↦ funext fun v ↦ Fin.elim0 v.1⟩
    rw [Subsingleton.elim z z', dist_self, Dynamics.prodDistInfty_zero]
  · refine le_antisymm ?_ ?_
    · rw [Dynamics.prodDistInfty_le_iff hd]
      intro v
      rw [rootCoordPseudometric_apply, exactCubeMap_coord, exactCubeMap_coord, inv_one, map_one,
        Equiv.Perm.coe_one, id_eq]
      by_cases hv : v ∈ I
      · rw [exactCubeWeight_mem hv, exactCubeWeight_mem hv]
        exact dist_le_pi_dist z z' ⟨v, hv⟩
      · rw [exactCubeWeight_notMem hv, exactCubeWeight_notMem hv, sub_self, abs_zero]
        exact dist_nonneg
    · rw [dist_pi_le_iff (Dynamics.prodDistInfty_nonneg
        (isContinuousPseudometricFn_rootCoordPseudometric r).nonneg _ _)]
      rintro ⟨v, hv⟩
      calc dist (z ⟨v, hv⟩) (z' ⟨v, hv⟩)
          = rootCoordPseudometric r (exactCubeMap σ I hI z v) (exactCubeMap σ I hI z' v) := by
              rw [rootCoordPseudometric_apply, exactCubeMap_coord, exactCubeMap_coord, inv_one,
                map_one, Equiv.Perm.coe_one, id_eq, exactCubeWeight_mem hv,
                exactCubeWeight_mem hv]
              rfl
        _ ≤ Dynamics.prodDistInfty (rootCoordPseudometric r)
              (exactCubeMap σ I hI z) (exactCubeMap σ I hI z') :=
            Dynamics.le_prodDistInfty _ _ _ v

/-- Non-instance pseudometric space on `Fin d → HardCoreSubshift r` induced by
`Dynamics.prodDistInfty (rootCoordPseudometric r)`. -/
@[instance_reducible] noncomputable def prodInftyRootPseudoMetricSpace (r d : ℕ) :
    PseudoMetricSpace (Fin d → HardCoreSubshift r) where
  dist := Dynamics.prodDistInfty (rootCoordPseudometric r)
  dist_self :=
    Dynamics.prodDistInfty_self (isContinuousPseudometricFn_rootCoordPseudometric r).dist_self
  dist_comm :=
    Dynamics.prodDistInfty_comm (isContinuousPseudometricFn_rootCoordPseudometric r).dist_comm
  dist_triangle :=
    Dynamics.prodDistInfty_triangle
      (isContinuousPseudometricFn_rootCoordPseudometric r).dist_triangle
  edist_dist _ _ := rfl

theorem isometry_exactCubeMap {r d : ℕ}
    (σ : FreeGroup (Fin r) →* Equiv.Perm (Fin d))
    (I : Set (Fin d)) (hI : IsActionGraphIndep σ I) [Fintype I] :
    @Isometry (I → Set.Icc (0 : ℝ) 1) (Fin d → HardCoreSubshift r)
      inferInstance (prodInftyRootPseudoMetricSpace r d).toPseudoEMetricSpace
      (exactCubeMap σ I hI) := by
  intro z z'
  rw [@edist_dist _ (prodInftyRootPseudoMetricSpace r d)
    (exactCubeMap σ I hI z) (exactCubeMap σ I hI z'), edist_dist]
  change ENNReal.ofReal (Dynamics.prodDistInfty (rootCoordPseudometric r)
      (exactCubeMap σ I hI z) (exactCubeMap σ I hI z')) =
    ENNReal.ofReal (dist z z')
  rw [prodDistInfty_rootCoordPseudometric_exactCubeMap]

end ExactCube

/-! ### 3. Topological and metric lower bounds -/

section LowerBound

/-- Two-element open cover `{ {x | x_e < 2/3}, {x | x_e > 1/3} }` of `HardCoreSubshift r`
pulled back from `Topology.cubeBinaryCover`. -/
noncomputable def hardCoreRootCover (r : ℕ) : Finset (Set (HardCoreSubshift r)) :=
  Topology.finsetCoverPreimage (fun x : HardCoreSubshift r ↦ x.coord 1) Topology.cubeBinaryCover

theorem hardCoreRootCover_def (r : ℕ) :
    hardCoreRootCover r =
      Topology.finsetCoverPreimage (fun x : HardCoreSubshift r ↦ x.coord 1)
        Topology.cubeBinaryCover := by rfl

@[simp, grind =]
theorem mem_hardCoreRootCover_iff {r : ℕ} {U : Set (HardCoreSubshift r)} :
    U ∈ hardCoreRootCover r ↔
      U = {x : HardCoreSubshift r | (x.coord 1 : ℝ) < 2 / 3} ∨
        U = {x : HardCoreSubshift r | 1 / 3 < (x.coord 1 : ℝ)} := by
  rw [hardCoreRootCover_def, Topology.mem_finsetCoverPreimage_iff]
  constructor
  · rintro ⟨V, hV, rfl⟩
    rcases Topology.mem_cubeBinaryCover_iff.mp hV with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, Topology.mem_cubeBinaryCover_iff.mpr (Or.inl rfl), rfl⟩
    · exact ⟨_, Topology.mem_cubeBinaryCover_iff.mpr (Or.inr rfl), rfl⟩

theorem isOpen_mem_hardCoreRootCover {r : ℕ} {U : Set (HardCoreSubshift r)}
    (hU : U ∈ hardCoreRootCover r) : IsOpen U :=
  Topology.isOpen_mem_finsetCoverPreimage (continuous_hardCore_coord 1)
    (fun _ ↦ Topology.isOpen_mem_cubeBinaryCover) hU

theorem iUnion_hardCoreRootCover_eq_univ (r : ℕ) :
    (⋃ U ∈ hardCoreRootCover r, U) = Set.univ :=
  Topology.iUnion_finsetCoverPreimage_eq_univ Topology.iUnion_cubeBinaryCover_eq_univ

private lemma real_limsup_le_withBot_limsup_coe {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) :
    ((ENNReal.ofReal (Filter.limsup a atTop) : ℝ≥0∞) : WithBot ℝ≥0∞) ≤
      Filter.limsup (fun n ↦ ((ENNReal.ofReal (a n) : ℝ≥0∞) : WithBot ℝ≥0∞)) atTop := by
  let q := Filter.limsup a atTop
  have hcob : IsCoboundedUnder (· ≤ ·) atTop a :=
    Filter.isCoboundedUnder_le_of_le atTop (x := 0) ha0
  have hbdd : IsBoundedUnder (· ≤ ·) atTop a :=
    ⟨1, Filter.eventually_map.mpr (Eventually.of_forall ha1)⟩
  have hq0 : 0 ≤ q :=
    Filter.le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall ha0)) hbdd
  rcases eq_or_lt_of_le hq0 with hq_eq | hq_pos
  · change ((ENNReal.ofReal q : ℝ≥0∞) : WithBot ℝ≥0∞) ≤ _
    rw [← hq_eq, ENNReal.ofReal_zero]
    exact Filter.le_limsup_of_frequently_le
      (Eventually.frequently (Eventually.of_forall fun _ ↦
        WithBot.coe_le_coe.mpr (zero_le : (0 : ℝ≥0∞) ≤ _)))
      (by isBoundedDefault)
  · have hstep : ∀ t : ℝ, 0 < t → t < q →
        ((ENNReal.ofReal t : ℝ≥0∞) : WithBot ℝ≥0∞) ≤
          Filter.limsup (fun n ↦ ((ENNReal.ofReal (a n) : ℝ≥0∞) : WithBot ℝ≥0∞)) atTop := by
      intro t _ htq
      have hfreq : ∃ᶠ n in atTop, t < a n := Filter.frequently_lt_of_lt_limsup hcob htq
      exact Filter.le_limsup_of_frequently_le (hfreq.mono fun n hn ↦
        WithBot.coe_le_coe.mpr (ENNReal.ofReal_le_ofReal hn.le)) (by isBoundedDefault)
    rcases eq_or_ne
        (Filter.limsup (fun n ↦ ((ENNReal.ofReal (a n) : ℝ≥0∞) : WithBot ℝ≥0∞)) atTop) ⊥ with
        hbot | hne
    · have hhalf := hstep (q / 2) (half_pos hq_pos) (half_lt_self hq_pos)
      rw [hbot] at hhalf
      exact absurd hhalf (not_le_of_gt (WithBot.bot_lt_coe _))
    · obtain ⟨L, hL⟩ := WithBot.ne_bot_iff_exists.mp hne
      rw [← hL, WithBot.coe_le_coe]
      refine ENNReal.ofReal_le_of_le_toReal ?_
      rcases eq_or_ne L ⊤ with rfl | hL_top
      · exfalso
        have hbad : ∃ n, 1 < a n := by
          by_contra! hall
          have htop : Filter.limsup
              (fun n ↦ ((ENNReal.ofReal (a n) : ℝ≥0∞) : WithBot ℝ≥0∞)) atTop ≤
              ((1 : ℝ≥0∞) : WithBot ℝ≥0∞) :=
            Filter.limsup_le_of_le (by isBoundedDefault)
              (Eventually.of_forall fun n ↦ WithBot.coe_le_coe.mpr
                (ENNReal.ofReal_le_one.mpr (hall n)))
          rw [← hL, WithBot.coe_le_coe] at htop
          exact absurd htop (not_le_of_gt ENNReal.one_lt_top)
        obtain ⟨n, hn⟩ := hbad
        exact (not_lt_of_ge (ha1 n)) hn
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        by_cases hpos : 0 < q - ε / 2
        · have hbound := hstep (q - ε / 2) hpos (sub_lt_self q (half_pos hε))
          rw [← hL, WithBot.coe_le_coe] at hbound
          have hreal := (ENNReal.ofReal_le_iff_le_toReal hL_top).mp hbound
          linarith
        · push Not at hpos
          linarith [ENNReal.toReal_nonneg (a := L)]

/-- **Topological lower bound**: for every homomorphic sofic approximation `Σ = (d, σ)`,
`q_Σ ≤ mdim_Σ(X_hc)`. -/
theorem indepRatioLimsup_le_soficMeanDim {r : ℕ} {d : ℕ → ℕ}
    {σ : ∀ n, FreeGroup (Fin r) →* Equiv.Perm (Fin (d n))}
    (hσ : IsHomSoficApprox d σ) :
    ((ENNReal.ofReal (indepRatioLimsup d σ) : ℝ≥0∞) : WithBot ℝ≥0∞) ≤
      Dynamics.soficMeanDim (FreeGroup (Fin r)) (HardCoreSubshift r) d (fun n g ↦ σ n g) := by
  classical
  obtain ⟨ρ, hρ⟩ := TopologicalSpace.exists_isCompatibleMetric (HardCoreSubshift r)
  have hρ_cont : TopologicalSpace.IsContinuousPseudometricFn ρ :=
    TopologicalSpace.IsContinuousPseudometricFn.of_isCompatibleMetric hρ
  rw [← Dynamics.soficOpenCoverMeanDim_eq_soficMeanDim,
    Dynamics.soficOpenCoverMeanDim_eq_soficOpenCoverMeanDimWith (FreeGroup (Fin r)) d
      (fun n g ↦ σ n g) hρ,
    Dynamics.soficOpenCoverMeanDimWith_def]
  refine le_trans ?_ (le_iSup (fun 𝒰 : {𝒰 : Finset (Set (HardCoreSubshift r)) //
        (∀ U ∈ 𝒰, IsOpen U) ∧ (⋃ U ∈ 𝒰, U) = Set.univ} ↦
      ⨅ (F : Finset (FreeGroup (Fin r))) (δ : {r : ℝ // 0 < r}),
        Filter.limsup (fun n ↦ Dynamics.divNatWithBot
          (Dynamics.coverMinOrderWithBot
            (Dynamics.finsetCoverPowRestrict 𝒰.1
              (Dynamics.soficMapSet (FreeGroup (Fin r)) ρ F δ.1 (fun g ↦ σ n g))))
          (d n)) atTop)
    ⟨hardCoreRootCover r, fun _ hU ↦ isOpen_mem_hardCoreRootCover hU,
      iUnion_hardCoreRootCover_eq_univ r⟩)
  refine le_iInf₂ fun F δ ↦ ?_
  have hstep : ∀ n : ℕ,
      ((ENNReal.ofReal ((actionGraphIndepNum (σ n) : ℝ) / (d n : ℝ)) : ℝ≥0∞) : WithBot ℝ≥0∞) ≤
        Dynamics.divNatWithBot (Dynamics.coverMinOrderWithBot
          (Dynamics.finsetCoverPowRestrict (hardCoreRootCover r)
            (Dynamics.soficMapSet (FreeGroup (Fin r)) ρ F δ.1 (fun g ↦ σ n g))))
          (d n) := by
    intro n
    obtain ⟨I_n, hI_n, hI_card⟩ := exists_isActionGraphIndep_card_eq_indepNum (σ n)
    let e_n : ↥(I_n : Set (Fin (d n))) ≃ Fin I_n.card := I_n.equivFin
    let Θ : (Fin I_n.card → Set.Icc (0 : ℝ) 1) →
        ↥(Dynamics.soficMapSet (FreeGroup (Fin r)) ρ F δ.1 (fun g ↦ σ n g)) :=
      fun z ↦ exactCubeMicrostateMap (σ n) (I_n : Set (Fin (d n))) hI_n hρ_cont F δ.2 (z ∘ e_n)
    have hΘ_cont : Continuous Θ := by
      have hemb := isEmbedding_exactCubeMap (σ n) (I_n : Set (Fin (d n))) hI_n hρ_cont F δ.2
      exact hemb.continuous.comp (continuous_pi fun v ↦ continuous_apply (e_n v))
    have hpre_le :
        Dynamics.coverMinOrderWithBot
          (Topology.finsetCoverPreimage Θ (Dynamics.finsetCoverPowRestrict (hardCoreRootCover r)
            (Dynamics.soficMapSet (FreeGroup (Fin r)) ρ F δ.1 (fun g ↦ σ n g)))) ≤
          Dynamics.coverMinOrderWithBot
            (Dynamics.finsetCoverPowRestrict (hardCoreRootCover r)
              (Dynamics.soficMapSet (FreeGroup (Fin r)) ρ F δ.1 (fun g ↦ σ n g))) :=
      Dynamics.coverMinOrderWithBot_finsetCoverPreimage_le hΘ_cont
        (fun _ hV ↦ Dynamics.isOpen_mem_finsetCoverPowRestrict
          (fun _ hU ↦ isOpen_mem_hardCoreRootCover hU) hV)
        (Dynamics.iUnion_finsetCoverPowRestrict_eq_univ (iUnion_hardCoreRootCover_eq_univ r) _)
    have href_le :
        Dynamics.coverMinOrderWithBot
            (Dynamics.finsetCoverPow Topology.cubeBinaryCover I_n.card) ≤
          Dynamics.coverMinOrderWithBot
            (Topology.finsetCoverPreimage Θ
              (Dynamics.finsetCoverPowRestrict (hardCoreRootCover r)
                (Dynamics.soficMapSet (FreeGroup (Fin r)) ρ F δ.1 (fun g ↦ σ n g)))) := by
      refine Dynamics.coverMinOrderWithBot_mono_refinement ?_ ?_ ?_
      · intro W hW
        exact Topology.isOpen_mem_finsetCoverPreimage hΘ_cont
          (fun _ hV ↦ Dynamics.isOpen_mem_finsetCoverPowRestrict
            (fun _ hU ↦ isOpen_mem_hardCoreRootCover hU) hV) hW
      · exact Topology.iUnion_finsetCoverPreimage_eq_univ
          (Dynamics.iUnion_finsetCoverPowRestrict_eq_univ (iUnion_hardCoreRootCover_eq_univ r) _)
      · intro W hW
        obtain ⟨V, hV, rfl⟩ := Topology.mem_finsetCoverPreimage_iff.mp hW
        obtain ⟨f, hf, rfl⟩ := Dynamics.mem_finsetCoverPowRestrict_iff_pi.mp hV
        choose g hg hfg using fun k : Fin (d n) ↦
          Topology.mem_finsetCoverPreimage_iff.mp (hf k)
        let h : Fin I_n.card → Set (Set.Icc (0 : ℝ) 1) := fun m ↦ g (e_n.symm m).1
        refine ⟨⋂ m : Fin I_n.card, (fun z : Fin I_n.card → Set.Icc (0 : ℝ) 1 ↦ z m) ⁻¹' h m,
          Dynamics.mem_finsetCoverPow_iff.mpr ⟨h, fun m ↦ hg _, rfl⟩, fun z hz ↦ ?_⟩
        rw [Set.mem_preimage, Set.mem_ofPred_eq] at hz
        rw [Set.mem_iInter]
        intro m
        have hk := hz (e_n.symm m).1
        rw [← hfg _, Set.mem_preimage] at hk
        have hcoord : ((Θ z).1 (e_n.symm m).1).coord 1 = z m := by
          change (exactCubeMap (σ n) (I_n : Set (Fin (d n))) hI_n (z ∘ e_n)
            (e_n.symm m).1).coord 1 = z m
          rw [exactCubeMap_coord, inv_one, map_one, Equiv.Perm.coe_one, id_eq,
            exactCubeWeight_mem (e_n.symm m).2]
          simp [e_n]
        rwa [hcoord] at hk
    have hcube_eq :
        Dynamics.coverMinOrderWithBot
            (Dynamics.finsetCoverPow Topology.cubeBinaryCover I_n.card) =
          ((actionGraphIndepNum (σ n) : ℕ∞) : WithBot ℕ∞) := by
      have : Nonempty (Fin I_n.card → Set.Icc (0 : ℝ) 1) := ⟨fun _ ↦ ⟨0, le_rfl, zero_le_one⟩⟩
      rw [Dynamics.coverMinOrderWithBot_eq_coe,
        Topology.coverMinOrder_finsetCoverPow_cubeBinaryCover, hI_card]
    have hdiv_le :
        Dynamics.divNatWithBot ((actionGraphIndepNum (σ n) : ℕ∞) : WithBot ℕ∞) (d n) ≤
          Dynamics.divNatWithBot (Dynamics.coverMinOrderWithBot
            (Dynamics.finsetCoverPowRestrict (hardCoreRootCover r)
              (Dynamics.soficMapSet (FreeGroup (Fin r)) ρ F δ.1 (fun g ↦ σ n g))))
            (d n) :=
      Dynamics.divNatWithBot_mono_left (hcube_eq ▸ href_le.trans hpre_le) (d n)
    refine le_trans ?_ hdiv_le
    rw [Dynamics.divNatWithBot_coe, ENat.toENNReal_coe, WithBot.coe_le_coe]
    have hdn_pos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.mpr (hσ.pos n)
    rw [← ENNReal.ofReal_natCast (actionGraphIndepNum (σ n)), ← ENNReal.ofReal_natCast (d n),
      ENNReal.ofReal_div_of_pos hdn_pos]
  have hlim := real_limsup_le_withBot_limsup_coe
    (a := fun n ↦ (actionGraphIndepNum (σ n) : ℝ) / (d n : ℝ))
    (fun _ ↦ by positivity)
    (fun n ↦ by
      rw [div_le_one (Nat.cast_pos.mpr (hσ.pos n))]
      exact_mod_cast (actionGraphIndepNum_le_card (σ n)).trans_eq (Fintype.card_fin (d n)))
  rw [← indepRatioLimsup_def] at hlim
  exact hlim.trans (Filter.limsup_le_limsup (Eventually.of_forall hstep))

/-- **Metric lower bound** (lower metric mean dimension):
`q_Σ ≤ \underline{\mathrm{mdim}}_{Σ, M}(X_hc, ρ_0)`. -/
theorem indepRatioLimsup_le_soficLowerMetricMeanDimWith {r : ℕ} {d : ℕ → ℕ}
    {σ : ∀ n, FreeGroup (Fin r) →* Equiv.Perm (Fin (d n))}
    (hσ : IsHomSoficApprox d σ) :
    ((ENNReal.ofReal (indepRatioLimsup d σ) : ℝ≥0∞) : WithBot ℝ≥0∞) ≤
      Dynamics.soficLowerMetricMeanDimWith (FreeGroup (Fin r)) d (fun n g ↦ σ n g)
        (rootCoordPseudometric r) := by
  have : Countable (FreeGroup (Fin r)) := Function.Injective.countable FreeGroup.toWord_injective
  refine (indepRatioLimsup_le_soficMeanDim hσ).trans ?_
  refine (Dynamics.soficMeanDim_le_soficMetricMeanDim (FreeGroup (Fin r)) (HardCoreSubshift r)
    hσ.pos (fun n g ↦ σ n g)).trans ?_
  rw [Dynamics.soficMetricMeanDim_eq_iInf_isDynamicallyGenerating
    (FreeGroup (Fin r)) (HardCoreSubshift r) hσ.isSoficApproxSeq]
  exact iInf_le (fun ρ' : {ρ' : HardCoreSubshift r → HardCoreSubshift r → ℝ //
      TopologicalSpace.IsContinuousPseudometricFn ρ' ∧
        Dynamics.IsDynamicallyGenerating (FreeGroup (Fin r)) ρ'} ↦
    Dynamics.soficLowerMetricMeanDimWith (FreeGroup (Fin r)) d (fun n g ↦ σ n g) ρ'.1)
    ⟨rootCoordPseudometric r, isContinuousPseudometricFn_rootCoordPseudometric r,
      isDynamicallyGenerating_rootCoordPseudometric r⟩

/-- **Metric lower bound** (upper metric mean dimension):
`q_Σ ≤ \overline{\mathrm{mdim}}_{Σ, M}(X_hc, ρ_0)`. -/
theorem indepRatioLimsup_le_soficUpperMetricMeanDimWith {r : ℕ} {d : ℕ → ℕ}
    {σ : ∀ n, FreeGroup (Fin r) →* Equiv.Perm (Fin (d n))}
    (hσ : IsHomSoficApprox d σ) :
    ((ENNReal.ofReal (indepRatioLimsup d σ) : ℝ≥0∞) : WithBot ℝ≥0∞) ≤
      Dynamics.soficUpperMetricMeanDimWith (FreeGroup (Fin r)) d (fun n g ↦ σ n g)
        (rootCoordPseudometric r) :=
  (indepRatioLimsup_le_soficLowerMetricMeanDimWith hσ).trans
    (Dynamics.soficLowerMetricMeanDimWith_le_upper _ _ _ _)

end LowerBound

/-! ### 4. Threshold lemma, metric upper bound, and model-dimension formula -/

section UpperBoundAndFormula

/-- Finite set `F₀ = {s_1⁻¹, ..., s_r⁻¹}` of generator inverses in `FreeGroup (Fin r)`. -/
def generatorInvFinset (r : ℕ) : Finset (FreeGroup (Fin r)) :=
  Finset.univ.image fun j : Fin r ↦ (FreeGroup.of j)⁻¹

theorem generatorInvFinset_def (r : ℕ) :
    generatorInvFinset r = Finset.univ.image fun j : Fin r ↦ (FreeGroup.of j)⁻¹ := by rfl

@[simp, grind =]
theorem mem_generatorInvFinset_iff {r : ℕ} {g : FreeGroup (Fin r)} :
    g ∈ generatorInvFinset r ↔ ∃ j : Fin r, (FreeGroup.of j)⁻¹ = g := by
  simp [generatorInvFinset_def]

/-- Threshold vertex set $A_\tau(\varphi) = \{v \in V : \varphi(v)_e \ge \tau\}$. -/
noncomputable def thresholdVertices {r d : ℕ} (τ : ℝ) (φ : Fin d → HardCoreSubshift r) :
    Finset (Fin d) :=
  Finset.univ.filter fun v : Fin d ↦ τ ≤ ((φ v).coord 1 : ℝ)

theorem thresholdVertices_def {r d : ℕ} (τ : ℝ) (φ : Fin d → HardCoreSubshift r) :
    thresholdVertices τ φ = Finset.univ.filter fun v : Fin d ↦ τ ≤ ((φ v).coord 1 : ℝ) := by
  rfl

@[simp, grind =]
theorem mem_thresholdVertices_iff {r d : ℕ} {τ : ℝ} {φ : Fin d → HardCoreSubshift r}
    {v : Fin d} :
    v ∈ thresholdVertices τ φ ↔ τ ≤ ((φ v).coord 1 : ℝ) := by
  simp [thresholdVertices_def]

/-- **Threshold sparsity lemma**: for a microstate
$\varphi \in \mathrm{Map}(\rho_0, F_0, \delta, \sigma)$ and $\tau > 0$, one can delete at most
$r \delta^2 \tau^{-2} \lvert V \rvert$ vertices from $A_\tau(\varphi)$ to obtain an independent
set in $\mathcal{G}_\sigma$. -/
theorem exists_subset_isActionGraphIndep_thresholdVertices {r d : ℕ} (hd : 0 < d)
    (σ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)) {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    {φ : Fin d → HardCoreSubshift r}
    (hφ : φ ∈ Dynamics.soficMapSet (FreeGroup (Fin r)) (rootCoordPseudometric r)
      (generatorInvFinset r) δ (fun g ↦ σ g)) :
    ∃ S : Finset (Fin d), S ⊆ thresholdVertices τ φ ∧
      (S.card : ℝ) ≤ (r : ℝ) * δ ^ 2 * τ ^ (-2 : ℤ) * (d : ℝ) ∧
      IsActionGraphIndep σ ((thresholdVertices τ φ \ S : Finset (Fin d)) : Set (Fin d)) := by
  let A := thresholdVertices τ φ
  let T : Fin r → Finset (Fin d) := fun j ↦ A.filter fun v ↦ σ (FreeGroup.of j)⁻¹ v ∈ A
  let S : Finset (Fin d) := Finset.univ.biUnion T
  have hSA : S ⊆ A := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
    exact (Finset.mem_filter.mp hvj).1
  have hTj_card : ∀ j : Fin r, ((T j).card : ℝ) ≤ δ ^ 2 * τ ^ (-2 : ℤ) * (d : ℝ) := by
    intro j
    have hL2 := (Dynamics.mem_soficMapSet_iff.mp hφ) (FreeGroup.of j)⁻¹
      (mem_generatorInvFinset_iff.mpr ⟨j, rfl⟩)
    have hsq : (Dynamics.prodDistL2 (rootCoordPseudometric r)
        (φ ∘ σ (FreeGroup.of j)⁻¹) (fun k ↦ (FreeGroup.of j)⁻¹ • φ k)) ^ 2 ≤ δ ^ 2 :=
      (sq_le_sq₀ (Dynamics.prodDistL2_nonneg _ _ _) hδ.le).mpr hL2
    rw [Dynamics.sq_prodDistL2] at hsq
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hsum_le : ∑ v : Fin d, (rootCoordPseudometric r
        (φ (σ (FreeGroup.of j)⁻¹ v)) ((FreeGroup.of j)⁻¹ • φ v)) ^ 2 ≤ δ ^ 2 * (d : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hsq hd_pos.le
      rwa [one_div, mul_comm (d : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one] at hmul
    have hterm_ge : ∀ v ∈ T j, τ ^ 2 ≤ (rootCoordPseudometric r
        (φ (σ (FreeGroup.of j)⁻¹ v)) ((FreeGroup.of j)⁻¹ • φ v)) ^ 2 := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvA, hσvA⟩
      have hv_ge : τ ≤ ((φ v).coord 1 : ℝ) := mem_thresholdVertices_iff.mp hvA
      have hσv_ge : τ ≤ ((φ (σ (FreeGroup.of j)⁻¹ v)).coord 1 : ℝ) :=
        mem_thresholdVertices_iff.mp hσvA
      have hzero : ((φ v).coord (FreeGroup.of j) : ℝ) = 0 := by
        have hhc := (φ v).hardCore 1 j
        rw [one_mul] at hhc
        have hv_ne : ((φ v).coord 1 : ℝ) ≠ 0 := (lt_of_lt_of_le hτ hv_ge).ne'
        exact (mul_eq_zero.mp hhc).resolve_left hv_ne
      rw [rootCoordPseudometric_apply, HardCoreSubshift.smul_coord, inv_inv, mul_one, hzero,
        sub_zero, abs_of_nonneg (lt_of_lt_of_le hτ hσv_ge).le]
      exact (sq_le_sq₀ hτ.le (lt_of_lt_of_le hτ hσv_ge).le).mpr hσv_ge
    have hsum_Tj : ((T j).card : ℝ) * τ ^ 2 ≤ δ ^ 2 * (d : ℝ) := by
      calc ((T j).card : ℝ) * τ ^ 2
          = ∑ _v ∈ T j, τ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ T j, (rootCoordPseudometric r
              (φ (σ (FreeGroup.of j)⁻¹ v)) ((FreeGroup.of j)⁻¹ • φ v)) ^ 2 :=
            Finset.sum_le_sum hterm_ge
        _ ≤ ∑ v : Fin d, (rootCoordPseudometric r
              (φ (σ (FreeGroup.of j)⁻¹ v)) ((FreeGroup.of j)⁻¹ • φ v)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ ≤ δ ^ 2 * (d : ℝ) := hsum_le
    have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ
    have hdiv := div_le_div_of_nonneg_right hsum_Tj hτ2_pos.le
    rw [mul_div_cancel_right₀ _ hτ2_pos.ne'] at hdiv
    refine hdiv.trans_eq ?_
    rw [zpow_neg, zpow_two]
    ring
  have hS_card : (S.card : ℝ) ≤ (r : ℝ) * δ ^ 2 * τ ^ (-2 : ℤ) * (d : ℝ) := by
    have hle : (S.card : ℝ) ≤ ∑ j : Fin r, ((T j).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc (S.card : ℝ)
        ≤ ∑ j : Fin r, ((T j).card : ℝ) := hle
      _ ≤ ∑ _j : Fin r, δ ^ 2 * τ ^ (-2 : ℤ) * (d : ℝ) := Finset.sum_le_sum fun j _ ↦ hTj_card j
      _ = (r : ℝ) * δ ^ 2 * τ ^ (-2 : ℤ) * (d : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  refine ⟨S, hSA, hS_card, isActionGraphIndep_iff_inv.mpr fun u hu v hv j heq ↦ ?_⟩
  rw [Finset.mem_coe, Finset.mem_sdiff] at hu hv
  have huTj : u ∈ T j := Finset.mem_filter.mpr ⟨hu.1, heq ▸ hv.1⟩
  exact hu.2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, huTj⟩)

/-- **Threshold size estimate**:
$\lvert A_\tau(\varphi) \rvert \le \alpha(\mathcal{G}_\sigma) +
r \delta^2 \tau^{-2} \lvert V \rvert$. -/
theorem thresholdVertices_card_le {r d : ℕ} (hd : 0 < d)
    (σ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)) {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    {φ : Fin d → HardCoreSubshift r}
    (hφ : φ ∈ Dynamics.soficMapSet (FreeGroup (Fin r)) (rootCoordPseudometric r)
      (generatorInvFinset r) δ (fun g ↦ σ g)) :
    ((thresholdVertices τ φ).card : ℝ) ≤
      (actionGraphIndepNum σ : ℝ) + (r : ℝ) * δ ^ 2 * τ ^ (-2 : ℤ) * (d : ℝ) := by
  obtain ⟨S, _, hScard, hInd⟩ :=
    exists_subset_isActionGraphIndep_thresholdVertices hd σ hδ hτ hφ
  have hdiff_le : (thresholdVertices τ φ \ S).card ≤ actionGraphIndepNum σ :=
    hInd.card_le_indepNum
  have hnat_le : (thresholdVertices τ φ).card ≤ (thresholdVertices τ φ \ S).card + S.card := by
    calc (thresholdVertices τ φ).card
        ≤ ((thresholdVertices τ φ \ S) ∪ S).card :=
          Finset.card_le_card fun x hx ↦ by
            by_cases hxS : x ∈ S
            · exact Finset.mem_union_right _ hxS
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
      _ ≤ (thresholdVertices τ φ \ S).card + S.card := Finset.card_union_le _ _
  have hreal_le : ((thresholdVertices τ φ).card : ℝ) ≤
      ((thresholdVertices τ φ \ S).card : ℝ) + (S.card : ℝ) := by exact_mod_cast hnat_le
  have hdiff_real : ((thresholdVertices τ φ \ S).card : ℝ) ≤ (actionGraphIndepNum σ : ℝ) := by
    exact_mod_cast hdiff_le
  linarith

private lemma withBot_limsup_coe_ofReal_le {a : ℕ → ℝ} (ha_bdd : IsBoundedUnder (· ≤ ·) atTop a)
    {b : ℝ} (hlim : Filter.limsup a atTop ≤ b) :
    Filter.limsup (fun n ↦ ((ENNReal.ofReal (a n) : ℝ≥0∞) : WithBot ℝ≥0∞)) atTop ≤
      ((ENNReal.ofReal b : ℝ≥0∞) : WithBot ℝ≥0∞) := by
  rcases eq_or_ne
      (Filter.limsup (fun n ↦ ((ENNReal.ofReal (a n) : ℝ≥0∞) : WithBot ℝ≥0∞)) atTop) ⊥ with
      hbot | hne
  · rw [hbot]; exact bot_le
  · obtain ⟨L, hL⟩ := WithBot.ne_bot_iff_exists.mp hne
    rw [← hL, WithBot.coe_le_coe]
    refine ENNReal.le_of_forall_pos_le_add fun θ hθ _ ↦ ?_
    have hev : ∀ᶠ n in atTop, a n < b + (θ : ℝ) :=
      Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim (lt_add_of_pos_right b hθ)) ha_bdd
    have htop : Filter.limsup
        (fun n ↦ ((ENNReal.ofReal (a n) : ℝ≥0∞) : WithBot ℝ≥0∞)) atTop ≤
        ((ENNReal.ofReal b + (θ : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
      refine Filter.limsup_le_of_le (by isBoundedDefault) (hev.mono fun n hn ↦ ?_)
      rw [WithBot.coe_le_coe]
      calc ENNReal.ofReal (a n) ≤ ENNReal.ofReal (b + (θ : ℝ)) := ENNReal.ofReal_le_ofReal hn.le
        _ ≤ ENNReal.ofReal b + ENNReal.ofReal (θ : ℝ) := ENNReal.ofReal_add_le
        _ = ENNReal.ofReal b + (θ : ℝ≥0∞) := by simp
    rw [← hL, WithBot.coe_le_coe] at htop
    exact htop

private lemma sepCardWith_soficMapSet_card_bound {r d : ℕ} (hd : 0 < d)
    (σ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)) {δ ε : ℝ} (hδ : 0 < δ)
    (hε0 : 0 < ε) :
    let M := Nat.floor (2 / ε) + 1
    let B : ℝ := (actionGraphIndepNum σ : ℝ) + 16 * (r : ℝ) * δ ^ 2 * ε ^ (-2 : ℤ) * (d : ℝ)
    ∀ E : Finset (Fin d → HardCoreSubshift r),
      (E : Set (Fin d → HardCoreSubshift r)) ⊆
        Dynamics.soficMapSet (FreeGroup (Fin r)) (rootCoordPseudometric r)
          (generatorInvFinset r) δ (fun g ↦ σ g) →
      Dynamics.IsSeparatedWith (Dynamics.prodDistInfty (rootCoordPseudometric r)) ε
        (E : Set (Fin d → HardCoreSubshift r)) →
      E.card ≤ 2 ^ d * M ^ Nat.floor B := by
  classical
  intro M B E hES hsep
  let τ : ℝ := ε / 4
  have hτ : 0 < τ := div_pos hε0 (by norm_num)
  let m : ℕ := Nat.floor B
  let bucket : Set.Icc (0 : ℝ) 1 → Fin M := fun y ↦
    ⟨Nat.floor ((y : ℝ) / (ε / 2)), by
      have hdiv : (y : ℝ) / (ε / 2) ≤ 2 / ε := by
        calc (y : ℝ) / (ε / 2) ≤ 1 / (ε / 2) :=
              div_le_div_of_nonneg_right y.2.2 (by positivity)
          _ = 2 / ε := by ring
      exact Nat.lt_succ_of_le (Nat.floor_mono hdiv)⟩
  let recFn : (Fin d → HardCoreSubshift r) → Finset (Fin d) × (Fin d → Fin M) :=
    fun φ ↦ (thresholdVertices τ φ,
      fun v ↦ if v ∈ thresholdVertices τ φ then bucket ((φ v).coord 1) else 0)
  have hrec_inj : Set.InjOn recFn (E : Set (Fin d → HardCoreSubshift r)) := by
    intro φ₁ hφ₁ φ₂ hφ₂ heq
    by_contra hne
    have hAeq : thresholdVertices τ φ₁ = thresholdVertices τ φ₂ := congrArg Prod.fst heq
    have hfeq : ∀ w, (if w ∈ thresholdVertices τ φ₁ then bucket ((φ₁ w).coord 1) else 0) =
        (if w ∈ thresholdVertices τ φ₂ then bucket ((φ₂ w).coord 1) else 0) :=
      fun w ↦ congrFun (congrArg Prod.snd heq) w
    have hdist : Dynamics.prodDistInfty (rootCoordPseudometric r) φ₁ φ₂ < ε := by
      rw [Dynamics.prodDistInfty_lt_iff hd]
      intro v
      rw [rootCoordPseudometric_apply]
      by_cases hv1 : v ∈ thresholdVertices τ φ₁
      · have hv2 : v ∈ thresholdVertices τ φ₂ := hAeq ▸ hv1
        have hbk : bucket ((φ₁ v).coord 1) = bucket ((φ₂ v).coord 1) := by
          simpa [hv1, hv2] using hfeq v
        have hfl : Nat.floor ((((φ₁ v).coord 1 : ℝ)) / (ε / 2)) =
            Nat.floor ((((φ₂ v).coord 1 : ℝ)) / (ε / 2)) :=
          congrArg Fin.val hbk
        set k := Nat.floor ((((φ₁ v).coord 1 : ℝ)) / (ε / 2))
        have h1_lo : (k : ℝ) ≤ ((φ₁ v).coord 1 : ℝ) / (ε / 2) :=
          Nat.floor_le (div_nonneg ((φ₁ v).coord 1).2.1 (by positivity))
        have h1_hi : ((φ₁ v).coord 1 : ℝ) / (ε / 2) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2_lo : (k : ℝ) ≤ ((φ₂ v).coord 1 : ℝ) / (ε / 2) := by
          rw [hfl]
          exact Nat.floor_le (div_nonneg ((φ₂ v).coord 1).2.1 (by positivity))
        have h2_hi : ((φ₂ v).coord 1 : ℝ) / (ε / 2) < (k : ℝ) + 1 := by
          rw [hfl]
          exact Nat.lt_floor_add_one _
        have he2 : 0 < ε / 2 := half_pos hε0
        have h1a : (k : ℝ) * (ε / 2) ≤ ((φ₁ v).coord 1 : ℝ) := (le_div_iff₀ he2).mp h1_lo
        have h1b : ((φ₁ v).coord 1 : ℝ) < ((k : ℝ) + 1) * (ε / 2) := (div_lt_iff₀ he2).mp h1_hi
        have h2a : (k : ℝ) * (ε / 2) ≤ ((φ₂ v).coord 1 : ℝ) := (le_div_iff₀ he2).mp h2_lo
        have h2b : ((φ₂ v).coord 1 : ℝ) < ((k : ℝ) + 1) * (ε / 2) := (div_lt_iff₀ he2).mp h2_hi
        have hdiff : ((k : ℝ) + 1) * (ε / 2) - (k : ℝ) * (ε / 2) = ε / 2 := by ring
        rw [abs_lt]
        constructor <;> linarith
      · have hv2 : v ∉ thresholdVertices τ φ₂ := by rwa [← hAeq]
        have h1 : ((φ₁ v).coord 1 : ℝ) < ε / 4 := by
          by_contra! hle
          exact hv1 (mem_thresholdVertices_iff.mpr hle)
        have h2 : ((φ₂ v).coord 1 : ℝ) < ε / 4 := by
          by_contra! hle
          exact hv2 (mem_thresholdVertices_iff.mpr hle)
        rw [abs_lt]
        constructor <;> linarith [((φ₁ v).coord 1).2.1, ((φ₂ v).coord 1).2.1]
    exact absurd hdist (not_lt_of_gt (Dynamics.isSeparatedWith_iff.mp hsep hφ₁ hφ₂ hne))
  let A_filt : Finset (Finset (Fin d)) := Finset.univ.filter fun A ↦ A.card ≤ m
  let fiber : Finset (Fin d) → Finset (Fin d → Fin M) := fun A ↦
    Finset.univ.filter fun g : Fin d → Fin M ↦ ∀ v, v ∉ A → g v = 0
  let target : Finset (Finset (Fin d) × (Fin d → Fin M)) :=
    A_filt.biUnion fun A ↦ (fiber A).map ⟨fun g ↦ (A, g), fun _ _ h ↦ congrArg Prod.snd h⟩
  have hmem_target : ∀ φ ∈ E, recFn φ ∈ target := by
    intro φ hφ
    refine Finset.mem_biUnion.mpr ⟨thresholdVertices τ φ,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_map.mpr ⟨(recFn φ).2, ?_, rfl⟩⟩
    · refine Nat.le_floor ?_
      have hcard := thresholdVertices_card_le hd σ hδ hτ (hES hφ)
      refine hcard.trans_eq ?_
      dsimp [B, τ]
      rw [div_zpow, zpow_neg, zpow_two]
      ring_nf
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩
      exact ite_eq_right_iff.mpr fun hmem ↦ False.elim (hv hmem)
  have hE_le : E.card ≤ target.card :=
    Finset.card_le_card_of_injOn recFn hmem_target hrec_inj
  refine hE_le.trans ?_
  have hfiber_le : ∀ A ∈ A_filt, (fiber A).card ≤ M ^ m := by
    intro A hA
    have hA_le : A.card ≤ m := (Finset.mem_filter.mp hA).2
    let restrictMap : (Fin d → Fin M) → (↥A → Fin M) := fun g v ↦ g v.1
    have hres_inj : Set.InjOn restrictMap (fiber A : Set (Fin d → Fin M)) := by
      intro g₁ hg₁ g₂ hg₂ heq
      funext v
      by_cases hv : v ∈ A
      · exact congrFun heq ⟨v, hv⟩
      · have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hg₁)).2 v hv
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hg₂)).2 v hv
        exact h1.trans h2.symm
    have hle : (fiber A).card ≤ (Finset.univ : Finset (↥A → Fin M)).card :=
      Finset.card_le_card_of_injOn restrictMap (fun _ _ ↦ Finset.mem_univ _) hres_inj
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hle
    exact hle.trans (Nat.pow_le_pow_right (Nat.succ_pos _) hA_le)
  calc target.card
      ≤ ∑ A ∈ A_filt, ((fiber A).map ⟨fun g ↦ (A, g), fun _ _ h ↦ congrArg Prod.snd h⟩).card :=
          Finset.card_biUnion_le
    _ = ∑ A ∈ A_filt, (fiber A).card := by simp
    _ ≤ ∑ _A ∈ A_filt, M ^ m := Finset.sum_le_sum hfiber_le
    _ = A_filt.card * M ^ m := by simp [Finset.sum_const, smul_eq_mul]
    _ ≤ (Finset.univ : Finset (Finset (Fin d))).card * M ^ m :=
        Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
    _ = 2 ^ d * M ^ m := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

private lemma tendsto_log_one_add_two_div_div_neg_log :
    Tendsto (fun ε : ℝ ↦ Real.log (1 + 2 / ε) / (-Real.log ε)) (𝓝[>] 0) (𝓝 1) := by
  have hlog_atTop : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hlog_eps2 : Tendsto (fun ε : ℝ ↦ Real.log (ε + 2)) (𝓝[>] 0) (𝓝 (Real.log 2)) := by
    have hadd : Tendsto (fun ε : ℝ ↦ ε + 2) (𝓝[>] 0) (𝓝 (0 + 2)) :=
      ((continuous_id.add continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    have hcomp : Tendsto (Real.log ∘ fun ε : ℝ ↦ ε + 2) (𝓝[>] 0) (𝓝 (Real.log 2)) := by
      simpa only [zero_add] using (Real.continuousAt_log (by norm_num)).tendsto.comp hadd
    exact hcomp
  have hdiv : Tendsto (fun ε : ℝ ↦ Real.log (ε + 2) / (-Real.log ε) + 1) (𝓝[>] 0) (𝓝 (0 + 1)) :=
    (hlog_eps2.div_atTop hlog_atTop).add tendsto_const_nhds
  rw [zero_add] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  have hneg : -Real.log ε ≠ 0 := (neg_pos.mpr (Real.log_neg hε0 hε1)).ne'
  have hadd_eq : 1 + 2 / ε = (ε + 2) * ε⁻¹ := by
    field_simp [hε0.ne']
  rw [hadd_eq, Real.log_mul (by positivity) (inv_ne_zero hε0.ne'), Real.log_inv,
    add_div, div_self hneg]

/-- **Metric upper bound** (upper metric mean dimension):
`\overline{\mathrm{mdim}}_{Σ, M}(X_hc, ρ_0) ≤ q_Σ`. -/
theorem soficUpperMetricMeanDimWith_le_indepRatioLimsup {r : ℕ} {d : ℕ → ℕ}
    {σ : ∀ n, FreeGroup (Fin r) →* Equiv.Perm (Fin (d n))}
    (hσ : IsHomSoficApprox d σ) :
    Dynamics.soficUpperMetricMeanDimWith (FreeGroup (Fin r)) d (fun n g ↦ σ n g)
        (rootCoordPseudometric r) ≤
      ((ENNReal.ofReal (indepRatioLimsup d σ) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
  let q := indepRatioLimsup d σ
  have hq0 : 0 ≤ q := indepRatioLimsup_nonneg d σ
  have hscale : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Dynamics.soficScaleEntropy (FreeGroup (Fin r)) d (fun n g ↦ σ n g)
          (rootCoordPseudometric r) ε ≤
        ((ENNReal.ofReal (Real.log 2 + q * Real.log (1 + 2 / ε)) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
    intro ε hε0 hε1
    let M : ℕ := Nat.floor (2 / ε) + 1
    have hM_pos : 0 < M := Nat.succ_pos _
    have hM_le : (M : ℝ) ≤ 1 + 2 / ε := by
      have hfl : (Nat.floor (2 / ε) : ℝ) ≤ 2 / ε := Nat.floor_le (by positivity)
      dsimp [M]; push_cast; linarith
    have h1_two_eps : 1 < 1 + 2 / ε := lt_add_of_pos_right 1 (by positivity)
    have hlogM_nonneg : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_pos)
    have hlog_eps_pos : 0 < Real.log (1 + 2 / ε) := Real.log_pos h1_two_eps
    have hlogM_le : Real.log (M : ℝ) ≤ Real.log (1 + 2 / ε) :=
      Real.log_le_log (by exact_mod_cast hM_pos) hM_le
    have hdelta : ∀ δ : {s : ℝ // 0 < s},
        Dynamics.soficScaleEntropyWith (FreeGroup (Fin r)) d (fun n g ↦ σ n g)
            (rootCoordPseudometric r) (generatorInvFinset r) δ.1 ε ≤
          ((ENNReal.ofReal (Real.log 2 +
              (q + 16 * (r : ℝ) * δ.1 ^ 2 * ε ^ (-2 : ℤ)) * Real.log (1 + 2 / ε)) : ℝ≥0∞) :
            WithBot ℝ≥0∞) := by
      intro δ
      let a : ℕ → ℝ := fun n ↦
        Real.log 2 +
          ((actionGraphIndepNum (σ n) : ℝ) / (d n : ℝ) +
            16 * (r : ℝ) * δ.1 ^ 2 * ε ^ (-2 : ℤ)) * Real.log (1 + 2 / ε)
      have ha0 : ∀ n, 0 ≤ a n := fun n ↦ by
        have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have h2 : 0 ≤ (actionGraphIndepNum (σ n) : ℝ) / (d n : ℝ) +
            16 * (r : ℝ) * δ.1 ^ 2 * ε ^ (-2 : ℤ) := by positivity
        exact add_nonneg h1 (mul_nonneg h2 hlog_eps_pos.le)
      have hpoint : ∀ n, Dynamics.divENNWithBot (Dynamics.ennLogNat (Dynamics.sepCardWith
          (Dynamics.prodDistInfty (rootCoordPseudometric r)) ε
          (Dynamics.soficMapSet (FreeGroup (Fin r)) (rootCoordPseudometric r)
            (generatorInvFinset r) δ.1 (fun g ↦ σ n g)))) (d n) ≤
          ((ENNReal.ofReal (a n) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
        intro n
        let B : ℝ := (actionGraphIndepNum (σ n) : ℝ) +
          16 * (r : ℝ) * δ.1 ^ 2 * ε ^ (-2 : ℤ) * (d n : ℝ)
        let m : ℕ := Nat.floor B
        let N : ℕ := 2 ^ d n * M ^ m
        have hN_pos : 0 < N := mul_pos (pow_pos (by norm_num) _) (pow_pos hM_pos _)
        have hsep_le : Dynamics.sepCardWith (Dynamics.prodDistInfty (rootCoordPseudometric r)) ε
            (Dynamics.soficMapSet (FreeGroup (Fin r)) (rootCoordPseudometric r)
              (generatorInvFinset r) δ.1 (fun g ↦ σ n g)) ≤ (N : ℕ∞) := by
          rw [Dynamics.sepCardWith_def]
          refine iSup₂_le fun E hES ↦ iSup_le fun hsep ↦ ?_
          exact Nat.cast_le.mpr (sepCardWith_soficMapSet_card_bound (hσ.pos n) (σ n) δ.2 hε0
            E hES hsep)
        have hlog_le : Dynamics.ennLogNat (Dynamics.sepCardWith
            (Dynamics.prodDistInfty (rootCoordPseudometric r)) ε
            (Dynamics.soficMapSet (FreeGroup (Fin r)) (rootCoordPseudometric r)
              (generatorInvFinset r) δ.1 (fun g ↦ σ n g))) ≤
            ((ENNReal.ofReal (Real.log (N : ℝ)) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
          refine (Dynamics.monotone_ennLogNat hsep_le).trans_eq ?_
          exact Dynamics.ennLogNat_natCast hN_pos
        have hdiv_le := Dynamics.divENNWithBot_mono_left hlog_le (d n)
        rw [Dynamics.divENNWithBot_coe] at hdiv_le
        refine hdiv_le.trans (WithBot.coe_le_coe.mpr ?_)
        have hdn_pos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.mpr (hσ.pos n)
        rw [← ENNReal.ofReal_natCast (d n), ← ENNReal.ofReal_div_of_pos hdn_pos]
        refine ENNReal.ofReal_le_ofReal ?_
        have hN_real : (N : ℝ) = (2 : ℝ) ^ (d n) * (M : ℝ) ^ m := by
          dsimp [N]; push_cast; rfl
        have hlogN : Real.log (N : ℝ) = (d n : ℝ) * Real.log 2 + (m : ℝ) * Real.log (M : ℝ) := by
          rw [hN_real, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        have hm_le : (m : ℝ) ≤ B := Nat.floor_le (by positivity)
        have hlogN_le : Real.log (N : ℝ) ≤ (d n : ℝ) * Real.log 2 + B * Real.log (1 + 2 / ε) := by
          rw [hlogN]
          have h1 : (m : ℝ) * Real.log (M : ℝ) ≤ B * Real.log (1 + 2 / ε) :=
            mul_le_mul hm_le hlogM_le hlogM_nonneg (by positivity)
          linarith
        rw [div_le_iff₀ hdn_pos]
        refine hlogN_le.trans_eq ?_
        dsimp [a, B]
        field_simp [hdn_pos.ne']
      have hlimsup_le : Dynamics.soficScaleEntropyWith (FreeGroup (Fin r)) d (fun n g ↦ σ n g)
          (rootCoordPseudometric r) (generatorInvFinset r) δ.1 ε ≤
          Filter.limsup (fun n ↦ ((ENNReal.ofReal (a n) : ℝ≥0∞) : WithBot ℝ≥0∞)) atTop := by
        rw [Dynamics.soficScaleEntropyWith_def]
        exact Filter.limsup_le_limsup (Eventually.of_forall hpoint)
      have hratio_le : ∀ n, (actionGraphIndepNum (σ n) : ℝ) / (d n : ℝ) ≤ 1 := fun n ↦ by
        rw [div_le_one (Nat.cast_pos.mpr (hσ.pos n))]
        exact_mod_cast (actionGraphIndepNum_le_card (σ n)).trans_eq (Fintype.card_fin (d n))
      have ha_bdd : IsBoundedUnder (· ≤ ·) atTop a := by
        refine ⟨Real.log 2 + (1 + 16 * (r : ℝ) * δ.1 ^ 2 * ε ^ (-2 : ℤ)) *
            Real.log (1 + 2 / ε), Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
        have hmul : ((actionGraphIndepNum (σ n) : ℝ) / (d n : ℝ) +
              16 * (r : ℝ) * δ.1 ^ 2 * ε ^ (-2 : ℤ)) * Real.log (1 + 2 / ε) ≤
            (1 + 16 * (r : ℝ) * δ.1 ^ 2 * ε ^ (-2 : ℤ)) * Real.log (1 + 2 / ε) :=
          mul_le_mul_of_nonneg_right (add_le_add (hratio_le n) le_rfl) hlog_eps_pos.le
        dsimp [a]
        linarith
      refine hlimsup_le.trans (withBot_limsup_coe_ofReal_le ha_bdd ?_)
      have hcob_a : IsCoboundedUnder (· ≤ ·) atTop a :=
        Filter.isCoboundedUnder_le_of_le atTop (x := 0) ha0
      have hbdd_q : IsBoundedUnder (· ≤ ·) atTop
          (fun n ↦ (actionGraphIndepNum (σ n) : ℝ) / (d n : ℝ)) :=
        ⟨1, Filter.eventually_map.mpr (Eventually.of_forall hratio_le)⟩
      refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      have hη' : 0 < η / (2 * Real.log (1 + 2 / ε)) := by positivity
      have hev_q : ∀ᶠ n in atTop,
          (actionGraphIndepNum (σ n) : ℝ) / (d n : ℝ) < q + η / (2 * Real.log (1 + 2 / ε)) :=
        Filter.eventually_lt_of_limsup_lt
          (by dsimp [q]; rw [indepRatioLimsup_def]; exact lt_add_of_pos_right _ hη') hbdd_q
      have hlim_a : Filter.limsup a atTop ≤
          Real.log 2 + (q + 16 * (r : ℝ) * δ.1 ^ 2 * ε ^ (-2 : ℤ)) * Real.log (1 + 2 / ε) +
            η / 2 := by
        refine Filter.limsup_le_of_le hcob_a (hev_q.mono fun n hn ↦ ?_)
        have hmul : ((actionGraphIndepNum (σ n) : ℝ) / (d n : ℝ)) * Real.log (1 + 2 / ε) ≤
            (q + η / (2 * Real.log (1 + 2 / ε))) * Real.log (1 + 2 / ε) :=
          mul_le_mul_of_nonneg_right hn.le hlog_eps_pos.le
        have hcancel :
            (η / (2 * Real.log (1 + 2 / ε))) * Real.log (1 + 2 / ε) = η / 2 := by
          calc (η / (2 * Real.log (1 + 2 / ε))) * Real.log (1 + 2 / ε)
              = (η / 2) * (Real.log (1 + 2 / ε) / Real.log (1 + 2 / ε)) := by ring
            _ = η / 2 := by rw [div_self hlog_eps_pos.ne', mul_one]
        dsimp [a]
        linarith
      linarith
    rcases eq_or_ne
        (Dynamics.soficScaleEntropy (FreeGroup (Fin r)) d (fun n g ↦ σ n g)
          (rootCoordPseudometric r) ε) ⊥ with hbot | hne
    · rw [hbot]; exact bot_le
    · obtain ⟨S, hS⟩ := WithBot.ne_bot_iff_exists.mp hne
      rw [← hS, WithBot.coe_le_coe]
      refine ENNReal.le_of_forall_pos_le_add fun θ hθ _ ↦ ?_
      let C : ℝ := 16 * ((r : ℝ) + 1) * ε ^ (-2 : ℤ) * Real.log (1 + 2 / ε)
      have hC_pos : 0 < C := by positivity
      let δ₀ : ℝ := Real.sqrt ((θ : ℝ) / C)
      have hδ₀_pos : 0 < δ₀ := Real.sqrt_pos.mpr (div_pos hθ hC_pos)
      have hle_δ : Dynamics.soficScaleEntropy (FreeGroup (Fin r)) d (fun n g ↦ σ n g)
          (rootCoordPseudometric r) ε ≤
          Dynamics.soficScaleEntropyWith (FreeGroup (Fin r)) d (fun n g ↦ σ n g)
            (rootCoordPseudometric r) (generatorInvFinset r) δ₀ ε := by
        rw [Dynamics.soficScaleEntropy_def]
        exact (iInf_le _ (generatorInvFinset r)).trans
          (iInf_le _ (⟨δ₀, hδ₀_pos⟩ : {s : ℝ // 0 < s}))
      have hbound := hle_δ.trans (hdelta ⟨δ₀, hδ₀_pos⟩)
      rw [← hS, WithBot.coe_le_coe] at hbound
      refine hbound.trans ?_
      have hδ₀_sq : δ₀ ^ 2 = (θ : ℝ) / C := Real.sq_sqrt (div_nonneg θ.coe_nonneg hC_pos.le)
      have hrem : 16 * (r : ℝ) * δ₀ ^ 2 * ε ^ (-2 : ℤ) * Real.log (1 + 2 / ε) ≤ (θ : ℝ) := by
        have hr_le : (r : ℝ) ≤ (r : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
        have h1 : 16 * (r : ℝ) * δ₀ ^ 2 * ε ^ (-2 : ℤ) * Real.log (1 + 2 / ε) ≤ C * δ₀ ^ 2 := by
          dsimp [C]
          have hfac : 0 ≤ 16 * δ₀ ^ 2 * ε ^ (-2 : ℤ) * Real.log (1 + 2 / ε) := by positivity
          calc 16 * (r : ℝ) * δ₀ ^ 2 * ε ^ (-2 : ℤ) * Real.log (1 + 2 / ε)
              = (r : ℝ) * (16 * δ₀ ^ 2 * ε ^ (-2 : ℤ) * Real.log (1 + 2 / ε)) := by ring
            _ ≤ ((r : ℝ) + 1) * (16 * δ₀ ^ 2 * ε ^ (-2 : ℤ) * Real.log (1 + 2 / ε)) :=
                mul_le_mul_of_nonneg_right hr_le hfac
            _ = C * δ₀ ^ 2 := by ring
        calc 16 * (r : ℝ) * δ₀ ^ 2 * ε ^ (-2 : ℤ) * Real.log (1 + 2 / ε)
            ≤ C * δ₀ ^ 2 := h1
          _ = C * ((θ : ℝ) / C) := by rw [hδ₀_sq]
          _ = (θ : ℝ) := mul_div_cancel₀ _ hC_pos.ne'
      calc ENNReal.ofReal
            (Real.log 2 + (q + 16 * (r : ℝ) * δ₀ ^ 2 * ε ^ (-2 : ℤ)) * Real.log (1 + 2 / ε))
          ≤ ENNReal.ofReal (Real.log 2 + q * Real.log (1 + 2 / ε) + (θ : ℝ)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ ENNReal.ofReal (Real.log 2 + q * Real.log (1 + 2 / ε)) + ENNReal.ofReal (θ : ℝ) :=
            ENNReal.ofReal_add_le
        _ = ENNReal.ofReal (Real.log 2 + q * Real.log (1 + 2 / ε)) + (θ : ℝ≥0∞) := by simp
  rw [Dynamics.soficUpperMetricMeanDimWith_def]
  rcases eq_or_ne (Filter.limsup (fun ε : ℝ ↦ Dynamics.divENNWithBotENN
      (Dynamics.soficScaleEntropy (FreeGroup (Fin r)) d (fun n g ↦ σ n g)
        (rootCoordPseudometric r) ε) (ENNReal.ofReal |Real.log ε|)) (𝓝[>] 0)) ⊥ with
      hbot | hne
  · rw [hbot]; exact bot_le
  · obtain ⟨L, hL⟩ := WithBot.ne_bot_iff_exists.mp hne
    rw [← hL, WithBot.coe_le_coe]
    refine ENNReal.le_of_forall_pos_le_add fun θ hθ _ ↦ ?_
    have hlim_ratio :
        Tendsto (fun ε : ℝ ↦ (Real.log 2 + q * Real.log (1 + 2 / ε)) / (-Real.log ε))
          (𝓝[>] 0) (𝓝 q) := by
      have hlog_atTop : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
        Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      have h1 : Tendsto (fun ε : ℝ ↦ Real.log 2 / (-Real.log ε)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog_atTop
      have h2 : Tendsto (fun ε : ℝ ↦ q * (Real.log (1 + 2 / ε) / (-Real.log ε)))
          (𝓝[>] 0) (𝓝 (q * 1)) :=
        tendsto_const_nhds.mul tendsto_log_one_add_two_div_div_neg_log
      have hsum := h1.add h2
      rw [zero_add, mul_one] at hsum
      exact hsum.congr fun ε ↦ by ring
    have hev_lt : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (Real.log 2 + q * Real.log (1 + 2 / ε)) / (-Real.log ε) < q + (θ : ℝ) :=
      hlim_ratio.eventually (gt_mem_nhds (lt_add_of_pos_right q hθ))
    have hev_Ioo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
    have hlimsup_le : Filter.limsup (fun ε : ℝ ↦ Dynamics.divENNWithBotENN
        (Dynamics.soficScaleEntropy (FreeGroup (Fin r)) d (fun n g ↦ σ n g)
          (rootCoordPseudometric r) ε) (ENNReal.ofReal |Real.log ε|)) (𝓝[>] 0) ≤
        ((ENNReal.ofReal q + (θ : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
      refine Filter.limsup_le_of_le (by isBoundedDefault)
        ((hev_Ioo.and hev_lt).mono fun ε hε ↦ ?_)
      have hε0 : 0 < ε := hε.1.1
      have hε1 : ε < 1 / 2 := hε.1.2
      have hε_lt1 : ε < 1 := hε1.trans (by norm_num)
      have hneg_pos : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε_lt1)
      have hdiv := Dynamics.divENNWithBotENN_mono_left (hscale ε hε0 hε1)
        (ENNReal.ofReal |Real.log ε|)
      rw [abs_of_neg (Real.log_neg hε0 hε_lt1)] at hdiv ⊢
      rw [Dynamics.divENNWithBotENN_coe, ← ENNReal.ofReal_div_of_pos hneg_pos] at hdiv
      refine hdiv.trans (WithBot.coe_le_coe.mpr ?_)
      calc ENNReal.ofReal ((Real.log 2 + q * Real.log (1 + 2 / ε)) / (-Real.log ε))
          ≤ ENNReal.ofReal (q + (θ : ℝ)) := ENNReal.ofReal_le_ofReal hε.2.le
        _ ≤ ENNReal.ofReal q + ENNReal.ofReal (θ : ℝ) := ENNReal.ofReal_add_le
        _ = ENNReal.ofReal q + (θ : ℝ≥0∞) := by simp
    rw [← hL, WithBot.coe_le_coe] at hlimsup_le
    exact hlimsup_le

/-- **Metric upper bound** (lower metric mean dimension):
`\underline{\mathrm{mdim}}_{Σ, M}(X_hc, ρ_0) ≤ q_Σ`. -/
theorem soficLowerMetricMeanDimWith_le_indepRatioLimsup {r : ℕ} {d : ℕ → ℕ}
    {σ : ∀ n, FreeGroup (Fin r) →* Equiv.Perm (Fin (d n))}
    (hσ : IsHomSoficApprox d σ) :
    Dynamics.soficLowerMetricMeanDimWith (FreeGroup (Fin r)) d (fun n g ↦ σ n g)
        (rootCoordPseudometric r) ≤
      ((ENNReal.ofReal (indepRatioLimsup d σ) : ℝ≥0∞) : WithBot ℝ≥0∞) :=
  (Dynamics.soficLowerMetricMeanDimWith_le_upper _ _ _ _).trans
    (soficUpperMetricMeanDimWith_le_indepRatioLimsup hσ)

/-- **Model-dimension formula**: for every homomorphic sofic approximation
`Σ = (d, σ)` of `F_r`, the topological sofic mean dimension, lower and upper metric mean
dimensions with respect to `ρ₀`, and intrinsic sofic metric mean dimension all equal `q_Σ`. -/
theorem model_dimension_formula {r : ℕ} {d : ℕ → ℕ}
    {σ : ∀ n, FreeGroup (Fin r) →* Equiv.Perm (Fin (d n))}
    (hσ : IsHomSoficApprox d σ) :
    Dynamics.soficMeanDim (FreeGroup (Fin r)) (HardCoreSubshift r) d (fun n g ↦ σ n g) =
      ((ENNReal.ofReal (indepRatioLimsup d σ) : ℝ≥0∞) : WithBot ℝ≥0∞) ∧
    Dynamics.soficLowerMetricMeanDimWith (FreeGroup (Fin r)) d (fun n g ↦ σ n g)
        (rootCoordPseudometric r) =
      ((ENNReal.ofReal (indepRatioLimsup d σ) : ℝ≥0∞) : WithBot ℝ≥0∞) ∧
    Dynamics.soficUpperMetricMeanDimWith (FreeGroup (Fin r)) d (fun n g ↦ σ n g)
        (rootCoordPseudometric r) =
      ((ENNReal.ofReal (indepRatioLimsup d σ) : ℝ≥0∞) : WithBot ℝ≥0∞) ∧
    Dynamics.soficMetricMeanDim (FreeGroup (Fin r)) (HardCoreSubshift r) d (fun n g ↦ σ n g) =
      ((ENNReal.ofReal (indepRatioLimsup d σ) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
  have hlower :
      Dynamics.soficLowerMetricMeanDimWith (FreeGroup (Fin r)) d (fun n g ↦ σ n g)
          (rootCoordPseudometric r) =
        ((ENNReal.ofReal (indepRatioLimsup d σ) : ℝ≥0∞) : WithBot ℝ≥0∞) :=
    le_antisymm (soficLowerMetricMeanDimWith_le_indepRatioLimsup hσ)
      (indepRatioLimsup_le_soficLowerMetricMeanDimWith hσ)
  have hupper :
      Dynamics.soficUpperMetricMeanDimWith (FreeGroup (Fin r)) d (fun n g ↦ σ n g)
          (rootCoordPseudometric r) =
        ((ENNReal.ofReal (indepRatioLimsup d σ) : ℝ≥0∞) : WithBot ℝ≥0∞) :=
    le_antisymm (soficUpperMetricMeanDimWith_le_indepRatioLimsup hσ)
      (indepRatioLimsup_le_soficUpperMetricMeanDimWith hσ)
  have hmetric_le :
      Dynamics.soficMetricMeanDim (FreeGroup (Fin r)) (HardCoreSubshift r) d (fun n g ↦ σ n g) ≤
        ((ENNReal.ofReal (indepRatioLimsup d σ) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
    have : Countable (FreeGroup (Fin r)) :=
      Function.Injective.countable FreeGroup.toWord_injective
    rw [Dynamics.soficMetricMeanDim_eq_iInf_isDynamicallyGenerating
      (FreeGroup (Fin r)) (HardCoreSubshift r) hσ.isSoficApproxSeq]
    refine (iInf_le (fun ρ' : {ρ' : HardCoreSubshift r → HardCoreSubshift r → ℝ //
        TopologicalSpace.IsContinuousPseudometricFn ρ' ∧
          Dynamics.IsDynamicallyGenerating (FreeGroup (Fin r)) ρ'} ↦
      Dynamics.soficLowerMetricMeanDimWith (FreeGroup (Fin r)) d (fun n g ↦ σ n g) ρ'.1)
      ⟨rootCoordPseudometric r, isContinuousPseudometricFn_rootCoordPseudometric r,
        isDynamicallyGenerating_rootCoordPseudometric r⟩).trans hlower.le
  have htop :
      Dynamics.soficMeanDim (FreeGroup (Fin r)) (HardCoreSubshift r) d (fun n g ↦ σ n g) =
        ((ENNReal.ofReal (indepRatioLimsup d σ) : ℝ≥0∞) : WithBot ℝ≥0∞) :=
    le_antisymm
      ((Dynamics.soficMeanDim_le_soficMetricMeanDim (FreeGroup (Fin r)) (HardCoreSubshift r)
        hσ.pos (fun n g ↦ σ n g)).trans hmetric_le)
      (indepRatioLimsup_le_soficMeanDim hσ)
  have hmetric :
      Dynamics.soficMetricMeanDim (FreeGroup (Fin r)) (HardCoreSubshift r) d (fun n g ↦ σ n g) =
        ((ENNReal.ofReal (indepRatioLimsup d σ) : ℝ≥0∞) : WithBot ℝ≥0∞) :=
    le_antisymm hmetric_le
      ((indepRatioLimsup_le_soficMeanDim hσ).trans
        (Dynamics.soficMeanDim_le_soficMetricMeanDim (FreeGroup (Fin r)) (HardCoreSubshift r)
          hσ.pos (fun n g ↦ σ n g)))
  exact ⟨htop, hlower, hupper, hmetric⟩

end UpperBoundAndFormula

end Papers.arxiv_2607_21398
