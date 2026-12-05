module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho, "A new lower bound for the
   kissing number in 19 dimensions", arXiv:2603.10425, https://arxiv.org/abs/2603.10425.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Papers.arxiv_2603_10425.QuotientStructure

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Forbidden-Difference Graph, Clebsch Quotient Graph, and the 1280-Word Code `A`

Constructs the forbidden-difference graph `Γ` on `ambientCodeD` (connecting pairs of codewords at
Hamming distance `3` or `4`) and its restriction `Γ|_K` on `subcodeK`, defines the existence-only
quotient graph `𝒬` on `K / M`, proves `𝒬 = Cay(K / M, Σ) ≃g Cay(F₂⁴, Σ)` (the `16`-vertex Clebsch
graph with parameters `(16, 5, 0, 2)`), verifies that the quotient projection is a loopless-fiber
graph homomorphism `Γ|_K →g 𝒬`, proves that `I = Σ` is a `5`-coclique in `𝒬`, and lifts `I` to
the `320`-word subcode `B ⊆ K` and the `1280`-word code `A ⊆ D` of exact minimum distance `5`.

## Main declarations

- `forbiddenDiffGraph`, `forbiddenDiffGraph_adj_iff_mem_lowWeightSet`,
  `forbiddenDiffGraph_isIndepSet_iff_pairwise`,
  `forbiddenDiffGraph_isIndepSet_iff_hammingMinDist`, `forbiddenDiffGraphK`:
  forbidden-difference graphs `Γ` on `D` and `Γ|_K` on `K`, and equivalence between independent
  sets and minimum-distance-`5` subcodes.
- `quotientGraphQ`, `sigmaKM`, `quotientGraphQ_adj_iff`, `quotientGraphQ_eq_addCayley`,
  `clebschGraphF24`, `quotientGraphQIsoClebsch`, `clebschGraphF24_isSRGWith`,
  `quotientGraphQ_isSRGWith`: quotient graph `𝒬`, Cayley identification, isomorphism with the
  Clebsch graph on `F₂⁴`, and strong regularity `(16, 5, 0, 2)`.
- `quotientProjGraphHom`, `not_adj_of_quotientProj_eq`: graph homomorphism `Γ|_K →g 𝒬` and fiber
  edgelessness.
- `sigmaF24_sumFree`, `isIndepSet_sigmaF24`, `isIndepSet_sigmaKM`, `ncard_sigmaKM`: sum-freeness
  and `5`-coclique property of `I = Σ`.
- `cosetRepB`, `codeB`, `ncard_codeB`, `isIndepSet_codeB`, `five_le_hammingMinDist_codeB`,
  `codeA`, `codeA_subset_ambientCodeD`, `isIndepSet_codeA`, `codeA_pairwise_five_le_hammingDist`,
  `ncard_codeA`, `hammingMinDist_codeA`: lifted `320`-word code `B` and `1280`-word distance-`5`
  code `A ⊆ D`.

## Source correspondence

- `kissing_v3.tex` (`arXiv:2603.10425v3`): Sections 3–4 (Lemma 1 `lem:quotient-lift`,
  Lemma 2 `lem:Iindependent`, Proposition 4 `prop:Acode`).
-/

public section

namespace Papers.arxiv_2603_10425

open Matrix SimpleGraph TauCeti

/-! ### Characteristic-2 arithmetic helpers on binary words and `ZMod 2`-modules -/

private theorem zmod2_ne_iff_add_ne_zero : ∀ a b : ZMod 2, (a ≠ b) ↔ (a + b ≠ 0) := by decide

private theorem zmod2_two_eq_zero : (1 + 1 : ZMod 2) = 0 := by decide

private theorem module_zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul, zmod2_two_eq_zero, zero_smul]

private theorem module_zmod2_neg_eq_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (x : M) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (module_zmod2_add_self x)

private theorem module_zmod2_sub_eq_add {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (x y : M) : x - y = x + y := by
  rw [sub_eq_add_neg, module_zmod2_neg_eq_self]

private theorem hammingDist_eq_hammingNorm_add (u v : Fin 19 → ZMod 2) :
    hammingDist u v = hammingNorm (u + v) := by
  simp only [hammingDist, hammingNorm, Pi.add_apply]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact zmod2_ne_iff_add_ne_zero (u j) (v j)

/-! ### Forbidden-difference graphs `Γ` on `D` and `Γ|_K` on `K` -/

/-- The forbidden-difference graph `Γ` on `ambientCodeD` in which two codewords are adjacent when
their Hamming distance is `3` or `4`. -/
def forbiddenDiffGraph : SimpleGraph ambientCodeD where
  Adj x y := hammingDist (x : Fin 19 → ZMod 2) y = 3 ∨ hammingDist (x : Fin 19 → ZMod 2) y = 4
  symm := ⟨fun _ _ h ↦ by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h ↦ by simp at h⟩

/-- Definitional adjacency formula for `forbiddenDiffGraph`. -/
theorem forbiddenDiffGraph_adj_def (x y : ambientCodeD) :
    forbiddenDiffGraph.Adj x y ↔
      hammingDist (x : Fin 19 → ZMod 2) y = 3 ∨ hammingDist (x : Fin 19 → ZMod 2) y = 4 := by
  rfl

/-- Two codewords in `ambientCodeD` are adjacent in `forbiddenDiffGraph` if and only if their sum
belongs to `lowWeightSet`. -/
@[simp]
theorem forbiddenDiffGraph_adj_iff_mem_lowWeightSet {x y : ambientCodeD} :
    forbiddenDiffGraph.Adj x y ↔ ((x + y : ambientCodeD) : Fin 19 → ZMod 2) ∈ lowWeightSet := by
  rw [forbiddenDiffGraph_adj_def, Submodule.coe_add, hammingDist_eq_hammingNorm_add,
    mem_lowWeightSet_iff]
  exact ⟨fun h ↦ ⟨(x + y).2, h⟩, fun h ↦ h.2⟩

/-- Subtraction variant of adjacency in `forbiddenDiffGraph`. -/
theorem forbiddenDiffGraph_adj_iff_sub_mem_lowWeightSet {x y : ambientCodeD} :
    forbiddenDiffGraph.Adj x y ↔ ((x - y : ambientCodeD) : Fin 19 → ZMod 2) ∈ lowWeightSet := by
  rw [module_zmod2_sub_eq_add, forbiddenDiffGraph_adj_iff_mem_lowWeightSet]

/-- A subset `C` of `ambientCodeD` is an independent set in `forbiddenDiffGraph` if and only if
every pair of distinct codewords in `C` has Hamming distance at least `5`. -/
theorem forbiddenDiffGraph_isIndepSet_iff_pairwise {C : Set ambientCodeD} :
    forbiddenDiffGraph.IsIndepSet C ↔
      (Subtype.val '' C).Pairwise fun u v ↦ 5 ≤ hammingDist u v := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ huv
    have hxy : x ≠ y := fun heq ↦ huv (congrArg Subtype.val heq)
    have hnadj : ¬ forbiddenDiffGraph.Adj x y := h hx hy hxy
    rw [forbiddenDiffGraph_adj_def] at hnadj
    have hsum_ne : (x.1 + y.1 : Fin 19 → ZMod 2) ≠ 0 := fun h0 ↦ by
      rw [← module_zmod2_sub_eq_add, sub_eq_zero] at h0
      exact huv h0
    have h3 : 3 ≤ hammingDist x.1 y.1 := by
      rw [hammingDist_eq_hammingNorm_add]
      exact three_le_hammingNorm_ambientCodeD (ambientCodeD.add_mem x.2 y.2) hsum_ne
    omega
  · intro h x hx y hy hxy hadj
    rw [forbiddenDiffGraph_adj_def] at hadj
    have h5 := h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (Subtype.val_injective.ne hxy)
    omega

/-- For a nontrivial subset `C` of `ambientCodeD`, independence in `forbiddenDiffGraph` is
equivalent to `5 ≤ Set.hammingMinDist (Subtype.val '' C)`. -/
theorem forbiddenDiffGraph_isIndepSet_iff_hammingMinDist {C : Set ambientCodeD}
    (hC : C.Nontrivial) :
    forbiddenDiffGraph.IsIndepSet C ↔ 5 ≤ Set.hammingMinDist (Subtype.val '' C) := by
  have himg : (Subtype.val '' C).Nontrivial := by
    rcases hC with ⟨x, hx, y, hy, hxy⟩
    exact ⟨x.1, ⟨x, hx, rfl⟩, y.1, ⟨y, hy, rfl⟩, Subtype.val_injective.ne hxy⟩
  rw [forbiddenDiffGraph_isIndepSet_iff_pairwise, Set.le_hammingMinDist_iff himg]
  rfl

/-- The induced forbidden-difference graph `Γ|_K` on `subcodeK`. -/
def forbiddenDiffGraphK : SimpleGraph subcodeK where
  Adj x y := ((x + y : subcodeK) : Fin 19 → ZMod 2) ∈ lowWeightSet
  symm := ⟨fun x y h ↦ by rwa [add_comm]⟩
  loopless := ⟨fun x h ↦ by
    rw [module_zmod2_add_self, Submodule.coe_zero, mem_lowWeightSet_iff, hammingNorm_zero] at h
    omega⟩

/-- Adjacency characterization in `forbiddenDiffGraphK`. -/
@[simp]
theorem forbiddenDiffGraphK_adj_iff {x y : subcodeK} :
    forbiddenDiffGraphK.Adj x y ↔ ((x + y : subcodeK) : Fin 19 → ZMod 2) ∈ lowWeightSet := by
  rfl

/-- Hamming-distance characterization of adjacency in `forbiddenDiffGraphK`. -/
theorem forbiddenDiffGraphK_adj_iff_hammingDist {x y : subcodeK} :
    forbiddenDiffGraphK.Adj x y ↔
      hammingDist (x : Fin 19 → ZMod 2) y = 3 ∨ hammingDist (x : Fin 19 → ZMod 2) y = 4 := by
  rw [forbiddenDiffGraphK_adj_iff, Submodule.coe_add, hammingDist_eq_hammingNorm_add,
    mem_lowWeightSet_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨subcodeK_le_ambientCodeD (x + y).2, h⟩⟩

/-- Pairwise distance-`5` characterization of independent sets in `forbiddenDiffGraphK`. -/
theorem forbiddenDiffGraphK_isIndepSet_iff_pairwise {C : Set subcodeK} :
    forbiddenDiffGraphK.IsIndepSet C ↔
      (Subtype.val '' C).Pairwise fun u v ↦ 5 ≤ hammingDist u v := by
  let incl : subcodeK → ambientCodeD := fun x ↦ ⟨x.1, subcodeK_le_ambientCodeD x.2⟩
  have hinj : Function.Injective incl := fun x y h ↦
    Subtype.ext (congrArg (Subtype.val : ambientCodeD → _) h)
  have hadj : ∀ x y : subcodeK, forbiddenDiffGraphK.Adj x y ↔
      forbiddenDiffGraph.Adj (incl x) (incl y) := fun x y ↦ by
    rw [forbiddenDiffGraphK_adj_iff_hammingDist, forbiddenDiffGraph_adj_def]
  have himg_eq : Subtype.val '' (incl '' C) = Subtype.val '' C := by
    ext w
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩,
      by rintro ⟨x, hx, rfl⟩; exact ⟨incl x, ⟨x, hx, rfl⟩, rfl⟩⟩
  rw [← himg_eq, ← forbiddenDiffGraph_isIndepSet_iff_pairwise, SimpleGraph.isIndepSet_iff,
    SimpleGraph.isIndepSet_iff]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact (hadj x y).not.mp (h hx hy fun hxy ↦ hne (congrArg incl hxy))
  · intro h x hx y hy hxy
    exact (hadj x y).not.mpr (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (hinj.ne hxy))

/-- Minimum-distance characterization of nontrivial independent sets in `forbiddenDiffGraphK`. -/
theorem forbiddenDiffGraphK_isIndepSet_iff_hammingMinDist {C : Set subcodeK} (hC : C.Nontrivial) :
    forbiddenDiffGraphK.IsIndepSet C ↔ 5 ≤ Set.hammingMinDist (Subtype.val '' C) := by
  have himg : (Subtype.val '' C).Nontrivial := by
    rcases hC with ⟨x, hx, y, hy, hxy⟩
    exact ⟨x.1, ⟨x, hx, rfl⟩, y.1, ⟨y, hy, rfl⟩, Subtype.val_injective.ne hxy⟩
  rw [forbiddenDiffGraphK_isIndepSet_iff_pairwise, Set.le_hammingMinDist_iff himg]
  rfl

/-! ### Auxiliary quotient graph `𝒬` on `K / M` and isomorphism with the Clebsch graph -/

/-- Auxiliary graph `𝒬` on `subcodeK ⧸ subcodeMInK` in which two `M`-cosets are adjacent when some
pair of representatives is adjacent in `forbiddenDiffGraphK`. -/
def quotientGraphQ : SimpleGraph (subcodeK ⧸ subcodeMInK) where
  Adj q₁ q₂ :=
    ∃ x y : subcodeK, quotientProj x = q₁ ∧ quotientProj y = q₂ ∧ forbiddenDiffGraphK.Adj x y
  symm := ⟨by rintro _ _ ⟨x, y, rfl, rfl, hxy⟩; exact ⟨y, x, rfl, rfl, hxy.symm⟩⟩
  loopless := ⟨by
    rintro q ⟨x, y, rfl, hq, hxy⟩
    rw [forbiddenDiffGraphK_adj_iff] at hxy
    have hsubM : ((x - y : subcodeK) : Fin 19 → ZMod 2) ∈ subcodeM := by
      rw [← quotientProj_eq_zero_iff, map_sub, hq, sub_self]
    rw [module_zmod2_sub_eq_add] at hsubM
    exact Set.disjoint_left.mp lowWeightSet_disjoint_subcodeM hxy hsubM⟩

/-- Definitional unfolding of adjacency in `quotientGraphQ`. -/
theorem quotientGraphQ_adj_def (q₁ q₂ : subcodeK ⧸ subcodeMInK) :
    quotientGraphQ.Adj q₁ q₂ ↔
      ∃ x y : subcodeK,
        quotientProj x = q₁ ∧ quotientProj y = q₂ ∧ forbiddenDiffGraphK.Adj x y := by
  rfl

/-- The five-element connection set in `subcodeK ⧸ subcodeMInK` pulled back from `sigmaF24`. -/
noncomputable def sigmaKM : Set (subcodeK ⧸ subcodeMInK) :=
  quotientEquivF2Four ⁻¹' (sigmaF24 : Set (Fin 4 → ZMod 2))

/-- Definitional unfolding of `sigmaKM`. -/
theorem sigmaKM_def :
    sigmaKM = quotientEquivF2Four ⁻¹' (sigmaF24 : Set (Fin 4 → ZMod 2)) := by rfl

/-- Membership characterization for `sigmaKM`. -/
@[simp]
theorem mem_sigmaKM_iff {q : subcodeK ⧸ subcodeMInK} :
    q ∈ sigmaKM ↔ quotientEquivF2Four q ∈ sigmaF24 := by rfl

/-- Explicit enumeration of the five cosets in `sigmaKM`. -/
theorem sigmaKM_eq_cosets :
    sigmaKM =
      {quotientProj ⟨sVec 0, sVec_mem_subcodeK 0⟩,
       quotientProj ⟨sVec 1, sVec_mem_subcodeK 1⟩,
       quotientProj ⟨sVec 2, sVec_mem_subcodeK 2⟩,
       quotientProj ⟨sVec 3, sVec_mem_subcodeK 3⟩,
       quotientProj ⟨s5Word, s5Word_mem_subcodeK⟩} := by
  ext q
  rw [mem_sigmaKM_iff, mem_sigmaF24_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← quotientEquivF2Four.injective.eq_iff,
    quotientEquivF2Four_sVec, quotientEquivF2Four_s5Word]

/-- `sigmaKM` contains `5` elements. -/
theorem ncard_sigmaKM : sigmaKM.ncard = 5 := by
  have heq : sigmaKM = quotientEquivF2Four.symm '' (sigmaF24 : Set (Fin 4 → ZMod 2)) := by
    ext q
    simp [sigmaKM_def, LinearEquiv.symm_apply_eq]
  rw [heq, Set.ncard_image_of_injective _ quotientEquivF2Four.symm.injective,
    Set.ncard_coe_finset, sigmaF24_card]

/-- Two cosets in `K / M` are adjacent in `quotientGraphQ` if and only if their sum lies in
`sigmaKM`. -/
theorem quotientGraphQ_adj_iff {q₁ q₂ : subcodeK ⧸ subcodeMInK} :
    quotientGraphQ.Adj q₁ q₂ ↔ q₁ + q₂ ∈ sigmaKM := by
  rw [quotientGraphQ_adj_def, mem_sigmaKM_iff, ← coset_meets_lowWeightSet_iff]
  constructor
  · rintro ⟨x, y, rfl, rfl, hxy⟩
    exact ⟨x + y, map_add quotientProj x y, hxy⟩
  · rintro ⟨z, hzq, hzS⟩
    obtain ⟨x, rfl⟩ := quotientProj_surjective q₁
    refine ⟨x, x + z, rfl, ?_, ?_⟩
    · rw [map_add, hzq, ← add_assoc, module_zmod2_add_self, zero_add]
    · rw [forbiddenDiffGraphK_adj_iff, ← add_assoc, module_zmod2_add_self, zero_add]
      exact hzS

/-- `quotientGraphQ` equals the additive Cayley graph on `K / M` with connection set `sigmaKM`. -/
theorem quotientGraphQ_eq_addCayley : quotientGraphQ = SimpleGraph.addCayley sigmaKM := by
  ext q₁ q₂
  rw [quotientGraphQ_adj_iff, SimpleGraph.addCayley_adj, module_zmod2_neg_eq_self,
    module_zmod2_neg_eq_self, add_comm q₂ q₁, or_self]
  exact ⟨fun h ↦ ⟨fun heq ↦ by
      rw [heq, module_zmod2_add_self, mem_sigmaKM_iff, map_zero] at h
      exact zero_notMem_sigmaF24 h, h⟩,
    fun h ↦ h.2⟩

/-- The `16`-vertex Cayley model `Cay(F₂⁴, Σ)` of the Clebsch graph. -/
def clebschGraphF24 : SimpleGraph (Fin 4 → ZMod 2) :=
  SimpleGraph.addCayley (sigmaF24 : Set (Fin 4 → ZMod 2))

/-- Definitional unfolding of `clebschGraphF24`. -/
theorem clebschGraphF24_def :
    clebschGraphF24 = SimpleGraph.addCayley (sigmaF24 : Set (Fin 4 → ZMod 2)) := by rfl

/-- Adjacency in `clebschGraphF24` holds if and only if the vertex sum belongs to `sigmaF24`. -/
theorem clebschGraphF24_adj_iff {u v : Fin 4 → ZMod 2} :
    clebschGraphF24.Adj u v ↔ u + v ∈ sigmaF24 := by
  rw [clebschGraphF24_def, SimpleGraph.addCayley_adj, module_zmod2_neg_eq_self,
    module_zmod2_neg_eq_self, add_comm v u, or_self, Finset.mem_coe]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ by
      rw [heq, module_zmod2_add_self] at h
      exact zero_notMem_sigmaF24 h, h⟩⟩

/-- Decidable adjacency on `clebschGraphF24` via membership in `sigmaF24`. -/
instance instDecidableRelClebschGraphF24 : DecidableRel clebschGraphF24.Adj :=
  fun u v ↦ decidable_of_iff (u + v ∈ sigmaF24) clebschGraphF24_adj_iff.symm

/-- Graph isomorphism `𝒬 ≃g Cay(F₂⁴, Σ)` induced by `quotientEquivF2Four`. -/
noncomputable def quotientGraphQIsoClebsch : quotientGraphQ ≃g clebschGraphF24 where
  toEquiv := quotientEquivF2Four.toEquiv
  map_rel_iff' := by
    intro q₁ q₂
    rw [clebschGraphF24_adj_iff, quotientGraphQ_adj_iff, mem_sigmaKM_iff, map_add]
    rfl

private theorem clebschGraphF24_adj_add_right (u v d : Fin 4 → ZMod 2) :
    clebschGraphF24.Adj (u + d) (v + d) ↔ clebschGraphF24.Adj u v := by
  rw [clebschGraphF24_adj_iff, clebschGraphF24_adj_iff, add_add_add_comm, module_zmod2_add_self,
    add_zero]

private def neighborTranslateEquiv (v : Fin 4 → ZMod 2) :
    clebschGraphF24.neighborSet v ≃ clebschGraphF24.neighborSet 0 where
  toFun x := ⟨x.1 + v, by
    have h := (clebschGraphF24_adj_add_right v x.1 v).mpr x.2
    rwa [module_zmod2_add_self] at h⟩
  invFun y := ⟨y.1 + v, by
    have h := (clebschGraphF24_adj_add_right 0 y.1 v).mpr y.2
    rwa [zero_add] at h⟩
  left_inv x := Subtype.ext (by dsimp only; rw [add_assoc, module_zmod2_add_self, add_zero])
  right_inv y := Subtype.ext (by dsimp only; rw [add_assoc, module_zmod2_add_self, add_zero])

private def commonNeighborsTranslateEquiv (v w : Fin 4 → ZMod 2) :
    clebschGraphF24.commonNeighbors v w ≃ clebschGraphF24.commonNeighbors 0 (w + v) where
  toFun x := ⟨x.1 + v, by
    rcases x.2 with ⟨hvx, hwx⟩
    refine ⟨?_, (clebschGraphF24_adj_add_right w x.1 v).mpr hwx⟩
    have h := (clebschGraphF24_adj_add_right v x.1 v).mpr hvx
    rwa [module_zmod2_add_self] at h⟩
  invFun y := ⟨y.1 + v, by
    rcases y.2 with ⟨h0y, hwy⟩
    refine ⟨?_, ?_⟩
    · have h := (clebschGraphF24_adj_add_right 0 y.1 v).mpr h0y
      rwa [zero_add] at h
    · have h := (clebschGraphF24_adj_add_right (w + v) y.1 v).mpr hwy
      rwa [add_assoc, module_zmod2_add_self, add_zero] at h⟩
  left_inv x := Subtype.ext (by dsimp only; rw [add_assoc, module_zmod2_add_self, add_zero])
  right_inv y := Subtype.ext (by dsimp only; rw [add_assoc, module_zmod2_add_self, add_zero])

/-- `clebschGraphF24` is strongly regular with Clebsch parameters `(16, 5, 0, 2)`. -/
theorem clebschGraphF24_isSRGWith : clebschGraphF24.IsSRGWith 16 5 0 2 where
  card := by simp
  regular v := by
    have hdeg0 : clebschGraphF24.degree 0 = 5 := by decide
    rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr (neighborTranslateEquiv v),
      SimpleGraph.card_neighborSet_eq_degree, hdeg0]
  of_adj v w hvw := by
    have hadj0 : ∀ u : Fin 4 → ZMod 2, clebschGraphF24.Adj 0 u →
        Fintype.card (clebschGraphF24.commonNeighbors 0 u) = 0 := by decide
    rw [Fintype.card_congr (commonNeighborsTranslateEquiv v w)]
    have h := (clebschGraphF24_adj_add_right v w v).mpr hvw
    rw [module_zmod2_add_self] at h
    exact hadj0 (w + v) h
  of_not_adj v w hvw hnadj := by
    have hnadj0 : ∀ u : Fin 4 → ZMod 2, u ≠ 0 → ¬ clebschGraphF24.Adj 0 u →
        Fintype.card (clebschGraphF24.commonNeighbors 0 u) = 2 := by decide
    rw [Fintype.card_congr (commonNeighborsTranslateEquiv v w)]
    refine hnadj0 (w + v) (fun h0 ↦ ?_) (fun h0 ↦ ?_)
    · rw [← module_zmod2_sub_eq_add, sub_eq_zero] at h0
      exact hvw h0.symm
    · have h := (clebschGraphF24_adj_add_right 0 (w + v) v).mpr h0
      rw [zero_add, add_assoc, module_zmod2_add_self, add_zero] at h
      exact hnadj h

/-- `Fintype` structure on `subcodeK ⧸ subcodeMInK` transported from `Fin 4 → ZMod 2`. -/
noncomputable instance instFintypeQuotientKM : Fintype (subcodeK ⧸ subcodeMInK) :=
  Fintype.ofEquiv (Fin 4 → ZMod 2) quotientEquivF2Four.symm.toEquiv

/-- Decidable equality on `subcodeK ⧸ subcodeMInK` induced by `quotientEquivF2Four`. -/
noncomputable instance instDecidableEqQuotientKM : DecidableEq (subcodeK ⧸ subcodeMInK) :=
  quotientEquivF2Four.injective.decidableEq

/-- Decidable adjacency on `quotientGraphQ` induced by `quotientEquivF2Four` and `sigmaF24`. -/
noncomputable instance instDecidableRelQuotientGraphQ : DecidableRel quotientGraphQ.Adj :=
  fun q₁ q₂ ↦
    decidable_of_iff (quotientEquivF2Four (q₁ + q₂) ∈ sigmaF24)
      (quotientGraphQ_adj_iff.trans mem_sigmaKM_iff).symm

/-- `quotientGraphQ` is strongly regular with Clebsch parameters `(16, 5, 0, 2)`. -/
theorem quotientGraphQ_isSRGWith : quotientGraphQ.IsSRGWith 16 5 0 2 :=
  quotientGraphQIsoClebsch.isSRGWith_iff.mpr clebschGraphF24_isSRGWith

/-! ### Graph homomorphism `Γ|_K →g 𝒬` and edgeless `M`-coset fibers -/

/-- The quotient projection `K → K / M` is a graph homomorphism `forbiddenDiffGraphK →g 𝒬`. -/
def quotientProjGraphHom : forbiddenDiffGraphK →g quotientGraphQ where
  toFun := quotientProj
  map_rel' hxy := ⟨_, _, rfl, rfl, hxy⟩

/-- Applying `quotientProjGraphHom` evaluates `quotientProj`. -/
@[simp]
theorem quotientProjGraphHom_apply (x : subcodeK) :
    quotientProjGraphHom x = quotientProj x := by rfl

/-- No edge of `forbiddenDiffGraphK` lies inside a single `subcodeM`-coset. -/
theorem not_adj_of_quotientProj_eq {x y : subcodeK} (h : quotientProj x = quotientProj y) :
    ¬ forbiddenDiffGraphK.Adj x y := fun hadj ↦ by
  have hq := quotientProjGraphHom.map_rel hadj
  rw [quotientProjGraphHom_apply, quotientProjGraphHom_apply, h] at hq
  exact quotientGraphQ.loopless.irrefl _ hq

/-! ### The 5-coclique `I = Σ` in `𝒬` -/

/-- `sigmaF24` is sum-free on distinct pairs in `F₂⁴`. -/
theorem sigmaF24_sumFree :
    ∀ u ∈ sigmaF24, ∀ v ∈ sigmaF24, u ≠ v → u + v ∉ sigmaF24 := by decide

/-- `sigmaF24` is a `5`-element independent set in `clebschGraphF24`. -/
theorem isIndepSet_sigmaF24 : clebschGraphF24.IsIndepSet (sigmaF24 : Set (Fin 4 → ZMod 2)) :=
  fun u hu v hv huv hadj ↦ sigmaF24_sumFree u hu v hv huv (clebschGraphF24_adj_iff.mp hadj)

/-- `sigmaF24` is a `5`-coclique (`IsNIndepSet 5`) in `clebschGraphF24`. -/
theorem isNIndepSet_sigmaF24 : clebschGraphF24.IsNIndepSet 5 sigmaF24 :=
  ⟨isIndepSet_sigmaF24, sigmaF24_card⟩

/-- `sigmaKM` is an independent set (`5`-coclique) in `quotientGraphQ`. -/
theorem isIndepSet_sigmaKM : quotientGraphQ.IsIndepSet sigmaKM :=
  fun _ hq₁ _ hq₂ hne hadj ↦ isIndepSet_sigmaF24 hq₁ hq₂
    (fun h ↦ hne (quotientEquivF2Four.injective h))
    (quotientGraphQIsoClebsch.map_rel_iff.mpr hadj)

/-! ### Lifted 320-word code `B` and 1280-word distance-5 code `A` -/

/-- The five coset representatives `s₁, s₂, s₃, s₄, s₅` defining `codeB`. -/
@[expose] def cosetRepB (i : Fin 5) : Fin 19 → ZMod 2 :=
  if h : i.val < 4 then sVec ⟨i.val, h⟩ else s5Word

/-- Value of `cosetRepB` at `0`. -/
@[simp] theorem cosetRepB_zero : cosetRepB 0 = sVec 0 := rfl

/-- Value of `cosetRepB` at `1`. -/
@[simp] theorem cosetRepB_one : cosetRepB 1 = sVec 1 := rfl

/-- Value of `cosetRepB` at `2`. -/
@[simp] theorem cosetRepB_two : cosetRepB 2 = sVec 2 := rfl

/-- Value of `cosetRepB` at `3`. -/
@[simp] theorem cosetRepB_three : cosetRepB 3 = sVec 3 := rfl

/-- Value of `cosetRepB` at `4`. -/
@[simp] theorem cosetRepB_four : cosetRepB 4 = s5Word := rfl

/-- Every representative `cosetRepB i` lies in `subcodeK`. -/
theorem cosetRepB_mem_subcodeK (i : Fin 5) : cosetRepB i ∈ subcodeK := by
  by_cases hi : i.val < 4 <;> simp [cosetRepB, hi, sVec_mem_subcodeK, s5Word_mem_subcodeK]

private def sigmaVec (i : Fin 5) : Fin 4 → ZMod 2 :=
  if h : i.val < 4 then Pi.single ⟨i.val, h⟩ 1
  else Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1

private theorem sigmaVec_injective : Function.Injective sigmaVec := by decide

private theorem sigmaVec_mem_sigmaF24 (i : Fin 5) : sigmaVec i ∈ sigmaF24 := by
  fin_cases i <;> simp [sigmaVec]

private theorem quotientEquivF2Four_cosetRepB (i : Fin 5) :
    quotientEquivF2Four (quotientProj ⟨cosetRepB i, cosetRepB_mem_subcodeK i⟩) = sigmaVec i := by
  by_cases hi : i.val < 4
  · have hsub : (⟨cosetRepB i, cosetRepB_mem_subcodeK i⟩ : subcodeK) =
        ⟨sVec ⟨i.val, hi⟩, sVec_mem_subcodeK ⟨i.val, hi⟩⟩ := by ext c; simp [cosetRepB, hi]
    rw [hsub, quotientEquivF2Four_sVec]
    simp [sigmaVec, hi]
  · have hsub : (⟨cosetRepB i, cosetRepB_mem_subcodeK i⟩ : subcodeK) =
        ⟨s5Word, s5Word_mem_subcodeK⟩ := by ext c; simp [cosetRepB, hi]
    rw [hsub, quotientEquivF2Four_s5Word]
    simp [sigmaVec, hi]

private theorem quotientProj_cosetRepB_mem_sigmaKM (i : Fin 5) :
    quotientProj ⟨cosetRepB i, cosetRepB_mem_subcodeK i⟩ ∈ sigmaKM := by
  rw [mem_sigmaKM_iff, quotientEquivF2Four_cosetRepB]
  exact sigmaVec_mem_sigmaF24 i

private theorem quotientProj_cosetRepB_injective :
    Function.Injective
      (fun i : Fin 5 ↦ quotientProj ⟨cosetRepB i, cosetRepB_mem_subcodeK i⟩) := by
  intro i j h
  dsimp only at h
  apply sigmaVec_injective
  rw [← quotientEquivF2Four_cosetRepB, ← quotientEquivF2Four_cosetRepB, h]

/-- The `320`-word union `B = (s₁ + M) ∪ (s₂ + M) ∪ (s₃ + M) ∪ (s₄ + M) ∪ (s₅ + M)`. -/
def codeB : Set (Fin 19 → ZMod 2) :=
  ⋃ i : Fin 5, (fun m ↦ cosetRepB i + m) '' (subcodeM : Set (Fin 19 → ZMod 2))

/-- Definitional unfolding of `codeB`. -/
theorem codeB_def :
    codeB = ⋃ i : Fin 5, (fun m ↦ cosetRepB i + m) '' (subcodeM : Set (Fin 19 → ZMod 2)) := by
  rfl

/-- Explicit five-coset union formula for `codeB`. -/
theorem codeB_eq_union :
    codeB =
      ((fun m ↦ sVec 0 + m) '' (subcodeM : Set (Fin 19 → ZMod 2))) ∪
      ((fun m ↦ sVec 1 + m) '' (subcodeM : Set (Fin 19 → ZMod 2))) ∪
      ((fun m ↦ sVec 2 + m) '' (subcodeM : Set (Fin 19 → ZMod 2))) ∪
      ((fun m ↦ sVec 3 + m) '' (subcodeM : Set (Fin 19 → ZMod 2))) ∪
      ((fun m ↦ s5Word + m) '' (subcodeM : Set (Fin 19 → ZMod 2))) := by
  ext x
  simp only [codeB_def, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hx⟩
    fin_cases i
    · left; left; left; left; simpa using hx
    · left; left; left; right; simpa using hx
    · left; left; right; simpa using hx
    · left; right; simpa using hx
    · right; simpa using hx
  · rintro ((((h | h) | h) | h) | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨2, by simpa using h⟩
    · exact ⟨3, by simpa using h⟩
    · exact ⟨4, by simpa using h⟩

/-- `codeB` is contained in `subcodeK`. -/
theorem codeB_subset_subcodeK : codeB ⊆ (subcodeK : Set (Fin 19 → ZMod 2)) := by
  rintro x ⟨_, ⟨i, rfl⟩, m, hm, rfl⟩
  exact subcodeK.add_mem (cosetRepB_mem_subcodeK i) (subcodeM_le_subcodeK hm)

/-- `codeB` is a finite set. -/
theorem codeB_finite : codeB.Finite := Set.toFinite codeB

private theorem cosetRepB_add_eq_imp {i j : Fin 5} {m₁ m₂ : subcodeM}
    (h : cosetRepB i + m₁.1 = cosetRepB j + m₂.1) : i = j ∧ m₁ = m₂ := by
  have hdiff : cosetRepB i - cosetRepB j ∈ subcodeM := by
    have heq : cosetRepB i - cosetRepB j = m₂.1 - m₁.1 := by
      rw [module_zmod2_sub_eq_add, module_zmod2_sub_eq_add]
      have h' := congrArg (fun z ↦ z + cosetRepB j + m₁.1) h
      rwa [add_right_comm (cosetRepB i) m₁.1, add_assoc, module_zmod2_add_self, add_zero,
        add_right_comm (cosetRepB j) m₂.1, module_zmod2_add_self, zero_add] at h'
    rw [heq]
    exact subcodeM.sub_mem m₂.2 m₁.2
  have hq : quotientProj ⟨cosetRepB i, cosetRepB_mem_subcodeK i⟩ =
      quotientProj ⟨cosetRepB j, cosetRepB_mem_subcodeK j⟩ := by
    rw [← sub_eq_zero, ← map_sub, quotientProj_eq_zero_iff]
    exact hdiff
  rcases quotientProj_cosetRepB_injective hq with rfl
  exact ⟨rfl, Subtype.ext (add_left_cancel h)⟩

/-- `codeB` contains exactly `320` codewords. -/
theorem ncard_codeB : codeB.ncard = 320 := by
  rw [← Nat.card_coe_set_eq]
  let f : Fin 5 × subcodeM → codeB := fun p ↦
    ⟨cosetRepB p.1 + p.2.1, Set.mem_iUnion.mpr ⟨p.1, p.2.1, p.2.2, rfl⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h ↦ Prod.ext (cosetRepB_add_eq_imp (congrArg Subtype.val h)).1
        (cosetRepB_add_eq_imp (congrArg Subtype.val h)).2,
      fun ⟨_, hx⟩ ↦ let ⟨i, m, hm, hxm⟩ := Set.mem_iUnion.mp hx
        ⟨(i, ⟨m, hm⟩), Subtype.ext hxm⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, Nat.card_fin, natCard_subcodeM]

/-- `codeB` is an independent set in `forbiddenDiffGraphK`. -/
theorem isIndepSet_codeB :
    forbiddenDiffGraphK.IsIndepSet {x : subcodeK | (x : Fin 19 → ZMod 2) ∈ codeB} := by
  have hproj : ∀ (z : subcodeK), (z : Fin 19 → ZMod 2) ∈ codeB →
      ∃ i : Fin 5, quotientProj z = quotientProj ⟨cosetRepB i, cosetRepB_mem_subcodeK i⟩ := by
    intro z hz
    obtain ⟨i, m, hm, hzm⟩ := Set.mem_iUnion.mp hz
    dsimp only at hzm
    refine ⟨i, ?_⟩
    rw [← sub_eq_zero, ← map_sub, quotientProj_eq_zero_iff]
    change (z : Fin 19 → ZMod 2) - cosetRepB i ∈ subcodeM
    rwa [← hzm, add_sub_cancel_left]
  intro x hx y hy _ hadj
  obtain ⟨i, hqx⟩ := hproj x hx
  obtain ⟨j, hqy⟩ := hproj y hy
  by_cases hq : quotientProj x = quotientProj y
  · exact not_adj_of_quotientProj_eq hq hadj
  · exact isIndepSet_sigmaKM (hqx ▸ quotientProj_cosetRepB_mem_sigmaKM i)
      (hqy ▸ quotientProj_cosetRepB_mem_sigmaKM j) hq (quotientProjGraphHom.map_rel hadj)

/-- `codeB` has minimum Hamming distance at least `5`. -/
theorem five_le_hammingMinDist_codeB : 5 ≤ Set.hammingMinDist codeB := by
  let CB : Set subcodeK := {x : subcodeK | (x : Fin 19 → ZMod 2) ∈ codeB}
  have himg : Subtype.val '' CB = codeB := by
    ext w
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hw ↦ ⟨⟨w, codeB_subset_subcodeK hw⟩, hw, rfl⟩⟩
  have hnt_B : codeB.Nontrivial :=
    Set.one_lt_ncard_iff_nontrivial.mp (by rw [ncard_codeB]; omega)
  have hnt_CB : CB.Nontrivial := by
    rcases hnt_B with ⟨u, hu, v, hv, huv⟩
    exact ⟨⟨u, codeB_subset_subcodeK hu⟩, hu, ⟨v, codeB_subset_subcodeK hv⟩, hv,
      fun h ↦ huv (congrArg Subtype.val h)⟩
  rw [← himg, ← forbiddenDiffGraphK_isIndepSet_iff_hammingMinDist hnt_CB]
  exact isIndepSet_codeB

/-- The `1280`-word code `A = B ∪ (B + r₁) ∪ (B + r₂) ∪ (B + r₁ + r₂)` in `ambientCodeD`. -/
def codeA : Set (Fin 19 → ZMod 2) :=
  ⋃ k : Fin 4, (fun b ↦ cosetRepD k + b) '' codeB

/-- Definitional unfolding of `codeA`. -/
theorem codeA_def : codeA = ⋃ k : Fin 4, (fun b ↦ cosetRepD k + b) '' codeB := by rfl

/-- Explicit four-translate union formula `A = B ∪ (B + r₁) ∪ (B + r₂) ∪ (B + r₁ + r₂)`. -/
theorem codeA_eq_union :
    codeA =
      codeB ∪
      ((fun b ↦ b + rVec 0) '' codeB) ∪
      ((fun b ↦ b + rVec 1) '' codeB) ∪
      ((fun b ↦ b + rVec 0 + rVec 1) '' codeB) := by
  ext x
  simp only [codeA_def, Set.mem_iUnion, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨k, b, hb, rfl⟩
    fin_cases k
    · left; left; left; simpa using hb
    · left; left; right; exact ⟨b, hb, by simp [add_comm]⟩
    · left; right; exact ⟨b, hb, by simp [add_comm]⟩
    · right; exact ⟨b, hb, by simp [add_comm, add_left_comm]⟩
  · rintro ((((hb | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩))
    · exact ⟨0, x, hb, by simp⟩
    · exact ⟨1, b, hb, by simp [add_comm]⟩
    · exact ⟨2, b, hb, by simp [add_comm]⟩
    · exact ⟨3, b, hb, by simp [add_comm, add_left_comm]⟩

/-- `codeA` is contained in `ambientCodeD`. -/
theorem codeA_subset_ambientCodeD : codeA ⊆ (ambientCodeD : Set (Fin 19 → ZMod 2)) := by
  rintro x ⟨_, ⟨k, rfl⟩, b, hb, rfl⟩
  exact ambientCodeD.add_mem (cosetRepD_mem_ambientCodeD k)
    (subcodeK_le_ambientCodeD (codeB_subset_subcodeK hb))

/-- `codeA` is a finite set. -/
theorem codeA_finite : codeA.Finite := Set.toFinite codeA

private theorem cosetRepD_codeB_eq_imp {j k : Fin 4} {b₁ b₂ : codeB}
    (h : cosetRepD j + b₁.1 = cosetRepD k + b₂.1) : j = k ∧ b₁ = b₂ := by
  by_cases hjk : j = k
  · subst hjk
    exact ⟨rfl, Subtype.ext (add_left_cancel h)⟩
  · exfalso
    exact Set.disjoint_left.mp (pairwise_disjoint_cosets_subcodeK hjk)
      ⟨b₁.1, codeB_subset_subcodeK b₁.2, rfl⟩ ⟨b₂.1, codeB_subset_subcodeK b₂.2, h.symm⟩

/-- `codeA` contains exactly `1280` codewords. -/
theorem ncard_codeA : codeA.ncard = 1280 := by
  rw [← Nat.card_coe_set_eq]
  let f : Fin 4 × codeB → codeA := fun p ↦
    ⟨cosetRepD p.1 + p.2.1, Set.mem_iUnion.mpr ⟨p.1, p.2.1, p.2.2, rfl⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h ↦ Prod.ext (cosetRepD_codeB_eq_imp (congrArg Subtype.val h)).1
        (cosetRepD_codeB_eq_imp (congrArg Subtype.val h)).2,
      fun ⟨_, hx⟩ ↦ let ⟨k, b, hb, hxb⟩ := Set.mem_iUnion.mp hx
        ⟨(k, ⟨b, hb⟩), Subtype.ext hxb⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, Nat.card_fin,
    Nat.card_coe_set_eq, ncard_codeB]

/-- `codeA` is an independent set in `forbiddenDiffGraph`. -/
theorem isIndepSet_codeA :
    forbiddenDiffGraph.IsIndepSet {x : ambientCodeD | (x : Fin 19 → ZMod 2) ∈ codeA} := by
  intro x hx y hy hxy hadj
  obtain ⟨j, b₁, hb₁, hxb⟩ := Set.mem_iUnion.mp hx
  obtain ⟨k, b₂, hb₂, hyb⟩ := Set.mem_iUnion.mp hy
  dsimp only at hxb hyb
  rw [forbiddenDiffGraph_adj_iff_mem_lowWeightSet] at hadj
  by_cases hjk : j = k
  · subst hjk
    have hb_ne : (⟨b₁, codeB_subset_subcodeK hb₁⟩ : subcodeK) ≠
        ⟨b₂, codeB_subset_subcodeK hb₂⟩ := fun hbeq ↦ by
      have hb_eq : b₁ = b₂ := congrArg (Subtype.val : subcodeK → _) hbeq
      exact hxy (Subtype.ext (by rw [← hxb, ← hyb, hb_eq]))
    have hsum_eq : b₁ + b₂ = (x + y : ambientCodeD).1 := by
      rw [Submodule.coe_add, ← hxb, ← hyb, add_add_add_comm, module_zmod2_add_self, zero_add]
    have hadjK : forbiddenDiffGraphK.Adj ⟨b₁, codeB_subset_subcodeK hb₁⟩
        ⟨b₂, codeB_subset_subcodeK hb₂⟩ := by
      rw [forbiddenDiffGraphK_adj_iff, Submodule.coe_add, hsum_eq]
      exact hadj
    exact isIndepSet_codeB hb₁ hb₂ hb_ne hadjK
  · have hzK : ((x + y : ambientCodeD) : Fin 19 → ZMod 2) ∈ subcodeK :=
      subcodeK_def ▸ Submodule.subset_span hadj
    have hcos : cosetRepD j + b₁ = cosetRepD k + (b₂ + (x + y : ambientCodeD).1) := by
      rw [hxb, Submodule.coe_add, ← add_assoc (cosetRepD k) b₂, hyb, add_left_comm,
        module_zmod2_add_self, add_zero]
    exact Set.disjoint_left.mp (pairwise_disjoint_cosets_subcodeK hjk)
      ⟨b₁, codeB_subset_subcodeK hb₁, rfl⟩
      ⟨b₂ + (x + y : ambientCodeD).1, subcodeK.add_mem (codeB_subset_subcodeK hb₂) hzK, hcos.symm⟩

/-- Every pair of distinct codewords in `codeA` has Hamming distance at least `5`. -/
theorem codeA_pairwise_five_le_hammingDist :
    codeA.Pairwise fun x y ↦ 5 ≤ hammingDist x y := by
  let CA : Set ambientCodeD := {x : ambientCodeD | (x : Fin 19 → ZMod 2) ∈ codeA}
  have himg : Subtype.val '' CA = codeA := by
    ext w
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
      fun hw ↦ ⟨⟨w, codeA_subset_ambientCodeD hw⟩, hw, rfl⟩⟩
  rw [← himg, ← forbiddenDiffGraph_isIndepSet_iff_pairwise]
  exact isIndepSet_codeA

/-- `codeA` has exact minimum Hamming distance `5`. -/
theorem hammingMinDist_codeA : Set.hammingMinDist codeA = 5 := by
  refine le_antisymm ?_ ?_
  · have hs2_B : sVec 1 ∈ codeB := Set.mem_iUnion.mpr ⟨1, 0, subcodeM.zero_mem, by simp⟩
    have hs3_B : sVec 2 ∈ codeB := Set.mem_iUnion.mpr ⟨2, 0, subcodeM.zero_mem, by simp⟩
    have hu : sVec 1 ∈ codeA := Set.mem_iUnion.mpr ⟨0, sVec 1, hs2_B, by simp⟩
    have hv : sVec 2 + rVec 0 ∈ codeA :=
      Set.mem_iUnion.mpr ⟨1, sVec 2, hs3_B, by simp [add_comm]⟩
    have hdiff : sVec 1 + (sVec 2 + rVec 0) = supportWord19 {1, 7, 12, 13, 14} := by
      ext c; fin_cases c <;> decide
    have hdist : hammingDist (sVec 1) (sVec 2 + rVec 0) = 5 := by
      rw [hammingDist_eq_hammingNorm_add, hdiff]; decide
    have hne : sVec 1 ≠ sVec 2 + rVec 0 := fun heq ↦ by
      rw [heq, hammingDist_self] at hdist; omega
    simpa [hdist] using Set.hammingMinDist_le hu hv hne
  · have hnt : codeA.Nontrivial :=
      Set.one_lt_ncard_iff_nontrivial.mp (by rw [ncard_codeA]; omega)
    exact (Set.le_hammingMinDist_iff hnt).mpr codeA_pairwise_five_le_hammingDist

end Papers.arxiv_2603_10425
