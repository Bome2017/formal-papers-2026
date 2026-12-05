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

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Polymatroid
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Analysis.Convex.Cone.Closure
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.GroupTheory.Index

import PaperLib.GroupTheory.Coset.Equivariant
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Analysis.Convex.Topology
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Entropy Regions and Cones Induced by Finite Groups

Formalization of Sections 1 and 2 (`eq:gc-entropy`, `eq:mixl-precise`, `eq:basic-inclusions`,
`eq:hierarchy-intro`, and `lem:closure`), together with the sixteen variable labels used in
Sections 3.5 and 4.2, of Shahram Khazaei's *Separating Abelian and Homomorphic Entropy Cones*
(`arXiv:2608.09543v1`, `CC BY 4.0`).

All theorems are proved under the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_09543

open MeasureTheory Set
open scoped ENNReal

/-! ## Sixteen Variable Labels and Entropy Vector Spaces -/

/-- The sixteen variable labels used in the six-cross Abelian inequality and the homomorphic
counterexample. -/
inductive Label16 : Type
  | x1 | x2 | x3 | x4 | y1 | y2 | y3 | y4 | q12 | q34 | q13 | q24 | q23 | c | d | a23
  deriving DecidableEq

/-- Canonical indexing of `Label16` into `Fin 16` in the paper's listed order. -/
def Label16.toFin16 : Label16 → Fin 16
  | .x1 => 0 | .x2 => 1 | .x3 => 2 | .x4 => 3 | .y1 => 4 | .y2 => 5 | .y3 => 6 | .y4 => 7
  | .q12 => 8 | .q34 => 9 | .q13 => 10 | .q24 => 11 | .q23 => 12 | .c => 13 | .d => 14
  | .a23 => 15

/-- Inverse indexing from `Fin 16` to `Label16`. -/
def Label16.ofFin16 (i : Fin 16) : Label16 := match i.1 with
  | 0 => .x1 | 1 => .x2 | 2 => .x3 | 3 => .x4 | 4 => .y1 | 5 => .y2 | 6 => .y3 | 7 => .y4
  | 8 => .q12 | 9 => .q34 | 10 => .q13 | 11 => .q24 | 12 => .q23 | 13 => .c | 14 => .d
  | _ => .a23

/-- Equivalence between `Label16` and `Fin 16`. -/
def Label16.equivFin16 : Label16 ≃ Fin 16 :=
  ⟨Label16.toFin16, Label16.ofFin16, fun x ↦ by cases x <;> rfl, by decide⟩
theorem Label16.equivFin16_def : Label16.equivFin16 = ⟨Label16.toFin16, Label16.ofFin16,
    fun x ↦ by cases x <;> rfl, by decide⟩ := by rfl
@[simp] theorem Label16.equivFin16_apply (x : Label16) :
    Label16.equivFin16 x = Label16.toFin16 x := by rfl
@[simp] theorem Label16.equivFin16_symm_apply (i : Fin 16) :
    Label16.equivFin16.symm i = Label16.ofFin16 i := by rfl

instance Label16.instFintype : Fintype Label16 :=
  Fintype.ofEquiv (Fin 16) Label16.equivFin16.symm

@[simp] theorem Label16.card : Fintype.card Label16 = 16 := by
  rw [Fintype.card_congr Label16.equivFin16, Fintype.card_fin]

/-- Nonempty finite subsets of an index type `ι`. -/
abbrev NonemptySubsets (ι : Type*) := {S : Finset ι // S.Nonempty}

/-- Ambient space of entropy vectors indexed by nonempty finite subsets of `ι`. -/
abbrev EntropyVec (ι : Type*) := NonemptySubsets ι → ℝ

/-- Linear equivalence transporting entropy vectors along an equivalence of index sets. -/
def reindexEntropyVec {ι κ : Type*} (e : ι ≃ κ) : EntropyVec ι ≃ₗ[ℝ] EntropyVec κ where
  toFun h B := h ⟨B.1.map e.symm.toEmbedding, B.2.map⟩
  invFun h A := h ⟨A.1.map e.toEmbedding, A.2.map⟩
  left_inv h := by ext A; simp [Finset.map_map]
  right_inv h := by ext B; simp [Finset.map_map]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem reindexEntropyVec_def {ι κ : Type*} (e : ι ≃ κ) (h : EntropyVec ι) :
    reindexEntropyVec e h = fun B ↦ h ⟨B.1.map e.symm.toEmbedding, B.2.map⟩ := by rfl
@[simp] theorem reindexEntropyVec_apply {ι κ : Type*} (e : ι ≃ κ) (h : EntropyVec ι)
    (B : NonemptySubsets κ) :
    reindexEntropyVec e h B = h ⟨B.1.map e.symm.toEmbedding, B.2.map⟩ := by rfl
@[simp] theorem reindexEntropyVec_symm {ι κ : Type*} (e : ι ≃ κ) :
    (reindexEntropyVec e).symm = reindexEntropyVec e.symm := by ext h A; rfl

/-- Coordinate reindexing of entropy vectors is continuous in the product topology. -/
theorem continuous_reindexEntropyVec {ι κ : Type*} (e : ι ≃ κ) :
    Continuous (reindexEntropyVec e) :=
  continuous_pi fun B ↦
    continuous_apply (⟨B.1.map e.symm.toEmbedding, B.2.map⟩ : NonemptySubsets ι)

/-- Inverse coordinate reindexing of entropy vectors is continuous in the product topology. -/
theorem continuous_reindexEntropyVec_symm {ι κ : Type*} (e : ι ≃ κ) :
    Continuous (reindexEntropyVec e).symm := by
  rw [reindexEntropyVec_symm]; exact continuous_reindexEntropyVec e.symm

/-! ## Group-Characterizable Coset Entropy Calculus -/

private lemma uniformFintype_map_quotient {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype (G ⧸ H)] :
    (PMF.uniformFintype G).map (fun g : G ↦ (g : G ⧸ H)) = PMF.uniformFintype (G ⧸ H) := by
  classical
  ext q; rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply]
  have hsum : (∑ g : G, if q = (g : G ⧸ H) then PMF.uniformFintype G g else 0) =
      ((Finset.univ.filter (fun g : G ↦ q = (g : G ⧸ H))).card : ℝ≥0∞) *
        (Fintype.card G : ℝ≥0∞)⁻¹ := by
    simp only [PMF.uniformFintype_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
  let e : H ≃ {g : G // q = (g : G ⧸ H)} :=
    { toFun := fun h ↦
        ⟨q.out * h.1, by rw [← QuotientGroup.out_eq' q, eq_comm, QuotientGroup.eq]; simp⟩
      invFun := fun g ↦
        ⟨q.out⁻¹ * g.1, QuotientGroup.eq.mp ((QuotientGroup.out_eq' q).trans g.2)⟩
      left_inv := fun h ↦ by ext; simp
      right_inv := fun g ↦ by ext; simp }
  have hcard : (Finset.univ.filter (fun g : G ↦ q = (g : G ⧸ H))).card = Nat.card H :=
    (Fintype.card_subtype _).symm.trans
      ((Fintype.card_congr e).symm.trans Nat.card_eq_fintype_card.symm)
  have hidx : H.index * Nat.card H = Nat.card G := Subgroup.index_mul_card (H := H)
  have hidx0 : H.index ≠ 0 := fun h ↦ (Nat.card_pos (α := G)).ne' (by simpa [h] using hidx.symm)
  trans ((Finset.univ.filter (fun g : G ↦ q = (g : G ⧸ H))).card : ℝ≥0∞) *
      (Fintype.card G : ℝ≥0∞)⁻¹
  · convert hsum
  rw [hcard, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Subgroup.index_eq_card, ← hidx, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hidx0)) (Or.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc, mul_comm (Nat.card H : ℝ≥0∞) (H.index : ℝ≥0∞)⁻¹, mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.card_pos (α := ↥H)).ne')
      (ENNReal.natCast_ne_top _), mul_one]

private lemma shannonEntropyRVReal_quotient_comp_injective {G β : Type*} [Group G] [Fintype G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] (K : Subgroup G)
    [Fintype β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (ι : G ⧸ K → β) (hι : Function.Injective ι) :
    InformationTheory.shannonEntropyRVReal (fun g : G ↦ ι (g : G ⧸ K))
        (PMF.uniformFintype G).toMeasure = Real.log ((K.index : ℕ) : ℝ) := by
  let _ : Fintype (G ⧸ K) := Subgroup.fintypeQuotientOfFiniteIndex (H := K)
  rw [InformationTheory.shannonEntropyRVReal_def,
    PMF.toMeasure_map (fun g : G ↦ ι (g : G ⧸ K)) (PMF.uniformFintype G) Measurable.of_discrete,
    InformationTheory.shannonEntropyReal_toMeasure,
    show (PMF.uniformFintype G).map (fun g : G ↦ ι (g : G ⧸ K)) =
      ((PMF.uniformFintype G).map (fun g : G ↦ (g : G ⧸ K))).map ι from
        (PMF.map_comp _ _ _).symm,
    uniformFintype_map_quotient, InformationTheory.pmfShannonEntropyReal_map_of_injective _ hι,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
    ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]

private lemma subsetEntropyRVReal_gc {ι : Type*} (G : Type*) [Group G] [Fintype G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] (S : ι → Subgroup G)
    [∀ i, Fintype (G ⧸ S i)] [∀ i, MeasurableSpace (G ⧸ S i)]
    [∀ i, DiscreteMeasurableSpace (G ⧸ S i)] (A : Finset ι) :
    InformationTheory.subsetEntropyRVReal (fun i (g : G) ↦ (g : G ⧸ S i))
        (PMF.uniformFintype G).toMeasure A = Real.log (((⨅ i ∈ A, S i).index : ℕ) : ℝ) := by
  classical
  let K : Subgroup G := ⨅ i ∈ A, S i
  let emb : G ⧸ K → ∀ i : A, G ⧸ S i.1 :=
    Quotient.lift (fun g i ↦ (g : G ⧸ S i.1)) fun _ _ hab ↦ funext fun i ↦
      QuotientGroup.eq.mpr (Subgroup.mem_iInf.mp
        (Subgroup.mem_iInf.mp ((QuotientGroup.leftRel_apply (s := K)).mp hab) i.1) i.2)
  have hemb : Function.Injective emb := Quotient.ind fun a ↦ Quotient.ind fun b hab ↦
    QuotientGroup.eq.mpr (Subgroup.mem_iInf.mpr fun i ↦ Subgroup.mem_iInf.mpr fun hi ↦
      QuotientGroup.eq.mp (congr_fun hab ⟨i, hi⟩))
  rw [InformationTheory.subsetEntropyRVReal_eq_shannonEntropyRVReal]
  exact shannonEntropyRVReal_quotient_comp_injective K emb hemb

/-- Canonical group-characterizable entropy vector (in nats) associated to a subgroup family
`S : ι → Subgroup G` over the uniform probability measure on a finite group `G`. -/
def gcEntropyVector {ι : Type*} (G : Type*) [Group G] [Fintype G]
    (S : ι → Subgroup G) : EntropyVec ι := fun A ↦
  @InformationTheory.subsetEntropyRVReal G ι ⊤ (fun i ↦ G ⧸ S i)
    (fun i ↦ Subgroup.fintypeQuotientOfFiniteIndex (H := S i)) (fun _ ↦ ⊤)
    (fun i (g : G) ↦ (g : G ⧸ S i)) (@PMF.toMeasure G ⊤ (PMF.uniformFintype G)) A.1
theorem gcEntropyVector_def {ι : Type*} (G : Type*) [Group G] [Fintype G]
    (S : ι → Subgroup G) : gcEntropyVector G S = fun A ↦
      @InformationTheory.subsetEntropyRVReal G ι ⊤ (fun i ↦ G ⧸ S i)
        (fun i ↦ Subgroup.fintypeQuotientOfFiniteIndex (H := S i)) (fun _ ↦ ⊤)
        (fun i (g : G) ↦ (g : G ⧸ S i)) (@PMF.toMeasure G ⊤ (PMF.uniformFintype G)) A.1 := by rfl

/-- Equation `(eq:gc-entropy)` in nats: `h_X(A) = log |G : ⋂_{i ∈ A} S_i|`. -/
@[simp] theorem gcEntropyVector_apply {ι : Type*} (G : Type*) [Group G] [Fintype G]
    (S : ι → Subgroup G) (A : NonemptySubsets ι) :
    gcEntropyVector G S A = Real.log (((⨅ i ∈ A.1, S i).index : ℕ) : ℝ) :=
  @subsetEntropyRVReal_gc ι G _ _ ⊤ inferInstance S
    (fun i ↦ Subgroup.fintypeQuotientOfFiniteIndex (H := S i)) (fun _ ↦ ⊤) inferInstance A.1

/-- Agreement of `gcEntropyVector` with `InformationTheory.subsetEntropyRVReal` for arbitrary
discrete measurable space structures on `G` and its coset spaces. -/
theorem gcEntropyVector_eq_subsetEntropyRVReal {ι : Type*} (G : Type*) [Group G] [Fintype G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] (S : ι → Subgroup G)
    [∀ i, Fintype (G ⧸ S i)] [∀ i, MeasurableSpace (G ⧸ S i)]
    [∀ i, DiscreteMeasurableSpace (G ⧸ S i)] (A : NonemptySubsets ι) :
    gcEntropyVector G S A =
      InformationTheory.subsetEntropyRVReal (fun i (g : G) ↦ (g : G ⧸ S i))
        (PMF.uniformFintype G).toMeasure A.1 :=
  (gcEntropyVector_apply G S A).trans (subsetEntropyRVReal_gc G S A.1).symm

/-- Logarithm-of-cardinality difference form of `(eq:gc-entropy)`:
`h_X(A) = log |G| - log |⋂_{i ∈ A} S_i|`. -/
theorem gcEntropyVector_eq_log_card_sub {ι : Type*} (G : Type*) [Group G] [Fintype G]
    (S : ι → Subgroup G) (A : NonemptySubsets ι) :
    gcEntropyVector G S A =
      Real.log (Nat.card G : ℝ) - Real.log (Nat.card ↥(⨅ i ∈ A.1, S i) : ℝ) := by
  rw [gcEntropyVector_apply]
  let K : Subgroup G := ⨅ i ∈ A.1, S i
  have hmul : (K.index : ℝ) * (Nat.card K : ℝ) = (Nat.card G : ℝ) := by
    exact_mod_cast Subgroup.index_mul_card (H := K)
  rw [← hmul, Real.log_mul (Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero)
    (Nat.cast_ne_zero.mpr (Nat.card_pos (α := ↥K)).ne')]; ring

/-- Base-2 (bit-valued) GC entropy vector `(Real.log 2)⁻¹ • gcEntropyVector G S`. -/
def gcEntropyVectorBase2 {ι : Type*} (G : Type*) [Group G] [Fintype G]
    (S : ι → Subgroup G) : EntropyVec ι := (Real.log 2)⁻¹ • gcEntropyVector G S
theorem gcEntropyVectorBase2_def {ι : Type*} (G : Type*) [Group G] [Fintype G]
    (S : ι → Subgroup G) : gcEntropyVectorBase2 G S = (Real.log 2)⁻¹ • gcEntropyVector G S := by
  rfl
@[simp] theorem gcEntropyVectorBase2_apply {ι : Type*} (G : Type*) [Group G] [Fintype G]
    (S : ι → Subgroup G) (A : NonemptySubsets ι) :
    gcEntropyVectorBase2 G S A = Real.logb 2 (((⨅ i ∈ A.1, S i).index : ℕ) : ℝ) := by
  rw [gcEntropyVectorBase2_def, Pi.smul_apply, smul_eq_mul, gcEntropyVector_apply, Real.logb,
    div_eq_inv_mul]

/-- Base-2 cardinality difference form `(eq:witness-entropy)` for finite GC tuples. -/
theorem gcEntropyVectorBase2_eq_logb_card_sub {ι : Type*} (G : Type*) [Group G] [Fintype G]
    (S : ι → Subgroup G) (A : NonemptySubsets ι) :
    gcEntropyVectorBase2 G S A =
      Real.logb 2 (Nat.card G : ℝ) - Real.logb 2 (Nat.card ↥(⨅ i ∈ A.1, S i) : ℝ) := by
  rw [gcEntropyVectorBase2_def, Pi.smul_apply, smul_eq_mul, gcEntropyVector_eq_log_card_sub,
    Real.logb, Real.logb]; ring

/-- Group-isomorphism invariance of `gcEntropyVector`. -/
theorem gcEntropyVector_mulEquiv {ι : Type*} {G G' : Type*} [Group G] [Fintype G]
    [Group G'] [Fintype G'] (e : G ≃* G') (S : ι → Subgroup G) :
    gcEntropyVector G' (fun i ↦ (S i).map (e : G →* G')) = gcEntropyVector G S := by
  ext A; rw [gcEntropyVector_apply, gcEntropyVector_apply]
  have himg : (⨅ i ∈ A.1, (S i).map (e : G →* G')) = (⨅ i ∈ A.1, S i).map (e : G →* G') := by
    ext g'; simp only [Subgroup.mem_iInf, Subgroup.mem_map]
    refine ⟨fun h ↦ ⟨e.symm g', fun i hi ↦ ?_, e.apply_symm_apply g'⟩,
      fun ⟨x, hx, hxg⟩ i hi ↦ ⟨x, hx i hi, hxg⟩⟩
    obtain ⟨x, hx, hxg⟩ := h i hi; exact (e.symm_apply_eq.mpr hxg.symm) ▸ hx
  rw [himg, Subgroup.index_map_equiv]

/-- Additivity of GC entropy vectors under finite direct products of groups. -/
theorem gcEntropyVector_pi {ι α : Type*} [Fintype α] [DecidableEq α] (G : α → Type*)
    [∀ k, Group (G k)] [∀ k, Fintype (G k)] (S : ∀ k, ι → Subgroup (G k)) :
    gcEntropyVector (∀ k : α, G k) (fun i ↦ Subgroup.pi Set.univ fun k ↦ S k i) =
      ∑ k : α, gcEntropyVector (G k) (S k) := by
  ext A; rw [gcEntropyVector_apply, Finset.sum_apply]
  have hiInf : (⨅ i ∈ A.1, Subgroup.pi Set.univ fun k ↦ S k i) =
      Subgroup.pi Set.univ fun k ↦ ⨅ i ∈ A.1, S k i := by
    ext g; simp only [Subgroup.mem_iInf, Subgroup.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun h k i hi ↦ h i hi k, fun h i hi k ↦ h k i hi⟩
  rw [hiInf, Subgroup.index_pi_univ, Nat.cast_prod,
    Real.log_prod fun k _ ↦ Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero]
  exact Finset.sum_congr rfl fun k _ ↦ (gcEntropyVector_apply (G k) (S k) A).symm

/-- Reindexing an index family commutes with taking its GC entropy vector. -/
theorem gcEntropyVector_reindex {ι κ : Type*} (e : ι ≃ κ) (G : Type*) [Group G] [Fintype G]
    (S : ι → Subgroup G) :
    reindexEntropyVec e (gcEntropyVector G S) = gcEntropyVector G (S ∘ e.symm) := by
  ext B; rw [reindexEntropyVec_apply, gcEntropyVector_apply, gcEntropyVector_apply]
  have hiInf : (⨅ i ∈ B.1.map e.symm.toEmbedding, S i) = ⨅ k ∈ B.1, (S ∘ e.symm) k := by
    ext g; simp only [Subgroup.mem_iInf, Finset.mem_map, Function.Embedding.coeFn_mk,
      Function.comp_apply]
    exact ⟨fun h k hk ↦ h (e.symm k) ⟨k, hk, rfl⟩, fun h i ⟨k, hk, hik⟩ ↦ hik ▸ h k hk⟩
  rw [hiInf]

section ConditionalCalculations

open scoped Pointwise

private lemma relIndex_ne_zero_of_finite {G : Type*} [Group G] [Finite G] (H K : Subgroup G) :
    H.relIndex K ≠ 0 := fun h ↦ Nat.card_pos.ne'
  (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.relIndex_dvd_card (H := H) (K := K)))

private lemma condEntropyRVReal_pair_quotient {G : Type*} [Group G] [Fintype G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] {β : Type*} [Fintype β] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (H V : Subgroup G) [Fintype (G ⧸ V)] [MeasurableSpace (G ⧸ V)]
    [DiscreteMeasurableSpace (G ⧸ V)] (f : G → β)
    (hf1 : ∀ a b : G, a⁻¹ * b ∈ H → f a = f b) (hf2 : ∀ a b : G, f a = f b → a⁻¹ * b ∈ H) :
    InformationTheory.condEntropyRVReal f (fun g : G ↦ (g : G ⧸ V))
        (PMF.uniformFintype G).toMeasure = Real.log ((H.relIndex V : ℕ) : ℝ) := by
  let P := (PMF.uniformFintype G).toMeasure
  have hprod := InformationTheory.shannonEntropyRVReal_prod_eq_right
    (U := f) (V := fun g : G ↦ (g : G ⧸ V)) (P := P)
    AEMeasurable.of_discrete AEMeasurable.of_discrete
  let emb : G ⧸ (H ⊓ V) → β × (G ⧸ V) :=
    Quotient.lift (fun g : G ↦ (f g, (g : G ⧸ V))) fun a b hab ↦ by
      have hab' : a⁻¹ * b ∈ H ⊓ V := QuotientGroup.leftRel_apply.mp hab
      exact Prod.ext (hf1 a b hab'.1) (QuotientGroup.eq.mpr hab'.2)
  have hemb : Function.Injective emb := Quotient.ind fun a ↦ Quotient.ind fun b hab ↦
    QuotientGroup.eq.mpr ⟨hf2 a b (Prod.mk.inj hab).1, QuotientGroup.eq.mp (Prod.mk.inj hab).2⟩
  have hHV : InformationTheory.shannonEntropyRVReal (fun g : G ↦ (f g, (g : G ⧸ V))) P =
      Real.log (((H ⊓ V).index : ℕ) : ℝ) := by
    simpa [emb] using shannonEntropyRVReal_quotient_comp_injective (H ⊓ V) emb hemb
  have hV : InformationTheory.shannonEntropyRVReal (fun g : G ↦ (g : G ⧸ V)) P =
      Real.log ((V.index : ℕ) : ℝ) := by
    simpa using shannonEntropyRVReal_quotient_comp_injective V id Function.injective_id
  have hidx : H.relIndex V * V.index = (H ⊓ V).index := by
    rw [← Subgroup.inf_relIndex_right]; exact Subgroup.relIndex_mul_index inf_le_right
  rw [← hidx, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (relIndex_ne_zero_of_finite H V))
    (Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero)] at hHV
  linarith

/-- Conditional Shannon entropy of coset observations `g ↦ gH` given `g ↦ gK` equals
`log |K : H ∩ K| = log (H.relIndex K)`. -/
theorem gcCondEntropy_eq (G : Type*) [Group G] [Fintype G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] (H K : Subgroup G) [Fintype (G ⧸ H)] [MeasurableSpace (G ⧸ H)]
    [DiscreteMeasurableSpace (G ⧸ H)] [Fintype (G ⧸ K)] [MeasurableSpace (G ⧸ K)]
    [DiscreteMeasurableSpace (G ⧸ K)] :
    InformationTheory.condEntropyRVReal (fun g : G ↦ (g : G ⧸ H)) (fun g : G ↦ (g : G ⧸ K))
        (PMF.uniformFintype G).toMeasure = Real.log ((H.relIndex K : ℕ) : ℝ) :=
  condEntropyRVReal_pair_quotient H K (fun g : G ↦ (g : G ⧸ H))
    (fun _ _ h ↦ QuotientGroup.eq.mpr h) (fun _ _ h ↦ QuotientGroup.eq.mp h)

/-- Conditional mutual information of coset observations `g ↦ gH₁` and `g ↦ gH₂` given
`g ↦ gV` equals `log (H₁.relIndex V) + log (H₂.relIndex V) - log ((H₁ ⊓ H₂).relIndex V)`. -/
theorem gcCondMutualInfo_eq (G : Type*) [Group G] [Fintype G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] (H₁ H₂ V : Subgroup G)
    [Fintype (G ⧸ H₁)] [MeasurableSpace (G ⧸ H₁)] [DiscreteMeasurableSpace (G ⧸ H₁)]
    [Fintype (G ⧸ H₂)] [MeasurableSpace (G ⧸ H₂)] [DiscreteMeasurableSpace (G ⧸ H₂)]
    [Fintype (G ⧸ V)] [MeasurableSpace (G ⧸ V)] [DiscreteMeasurableSpace (G ⧸ V)] :
    InformationTheory.condMutualInfoRVReal
        (fun g : G ↦ (g : G ⧸ H₁)) (fun g : G ↦ (g : G ⧸ H₂))
        (fun g : G ↦ (g : G ⧸ V)) (PMF.uniformFintype G).toMeasure =
      Real.log ((H₁.relIndex V : ℕ) : ℝ) + Real.log ((H₂.relIndex V : ℕ) : ℝ) -
        Real.log (((H₁ ⊓ H₂).relIndex V : ℕ) : ℝ) := by
  rw [InformationTheory.condMutualInfoRVReal_def, gcCondEntropy_eq G H₁ V,
    gcCondEntropy_eq G H₂ V, condEntropyRVReal_pair_quotient (H₁ ⊓ H₂) V
      (fun g : G ↦ ((g : G ⧸ H₁), (g : G ⧸ H₂)))
      (fun _ _ h ↦ Prod.ext (QuotientGroup.eq.mpr h.1) (QuotientGroup.eq.mpr h.2))
      (fun _ _ h ↦ ⟨QuotientGroup.eq.mp (Prod.mk.inj h).1,
        QuotientGroup.eq.mp (Prod.mk.inj h).2⟩)]

private lemma natCard_mul_subgroup {G : Type*} [Group G] (A B : Subgroup G) :
    Nat.card ((A : Set G) * (B : Set G)) * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B := by
  have hmul := Subgroup.card_mul_eq_card_subgroup_mul_card_quotient B (A : Set G)
  let f : A ⧸ B.subgroupOf A → ((A : Set G).image (↑) : Set (G ⧸ B)) :=
    Quotient.lift (fun a : A ↦ ⟨(a.1 : G ⧸ B), a.1, a.2, rfl⟩) fun _ _ hab ↦
      Subtype.ext (QuotientGroup.eq.mpr
        ((QuotientGroup.leftRel_apply (s := B.subgroupOf A)).mp hab))
  have hf : Function.Bijective f :=
    ⟨Quotient.ind fun _ ↦ Quotient.ind fun _ hab ↦ QuotientGroup.eq.mpr
        (Subgroup.mem_subgroupOf.mpr (QuotientGroup.eq.mp (congr_arg Subtype.val hab))),
      fun ⟨_, a, ha, h⟩ ↦ ⟨((⟨a, ha⟩ : A) : A ⧸ B.subgroupOf A), Subtype.ext h⟩⟩
  have himg : Nat.card ((A : Set G).image (↑) : Set (G ⧸ B)) = B.relIndex A := by
    rw [← Nat.card_congr (Equiv.ofBijective f hf), ← Subgroup.index_eq_card]; rfl
  have hrel : B.relIndex A * Nat.card ↥(A ⊓ B) = Nat.card A := by
    rw [inf_comm]; exact Subgroup.relIndex_mul_card (H := B) (K := A)
  rw [himg] at hmul
  calc Nat.card ((A : Set G) * (B : Set G)) * Nat.card ↥(A ⊓ B)
      = Nat.card B * (B.relIndex A * Nat.card ↥(A ⊓ B)) := by rw [hmul, mul_assoc]
    _ = Nat.card A * Nat.card B := by rw [hrel, mul_comm]

/-- When `(H₁ ⊓ V) * (H₂ ⊓ V) = (H₁ ⊓ V) ⊔ (H₂ ⊓ V)` (for instance when `H₁ ⊓ V` or `H₂ ⊓ V`
is normal), the conditional mutual information simplifies to
`log (((H₁ ⊓ V) ⊔ (H₂ ⊓ V)).relIndex V)`. -/
theorem gcCondMutualInfo_eq_relIndex_sup (G : Type*) [Group G] [Fintype G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] (H₁ H₂ V : Subgroup G)
    [Fintype (G ⧸ H₁)] [MeasurableSpace (G ⧸ H₁)] [DiscreteMeasurableSpace (G ⧸ H₁)]
    [Fintype (G ⧸ H₂)] [MeasurableSpace (G ⧸ H₂)] [DiscreteMeasurableSpace (G ⧸ H₂)]
    [Fintype (G ⧸ V)] [MeasurableSpace (G ⧸ V)] [DiscreteMeasurableSpace (G ⧸ V)]
    (hprod : ((H₁ ⊓ V : Subgroup G) : Set G) * ((H₂ ⊓ V : Subgroup G) : Set G) =
      ↑((H₁ ⊓ V) ⊔ (H₂ ⊓ V))) :
    InformationTheory.condMutualInfoRVReal
        (fun g : G ↦ (g : G ⧸ H₁)) (fun g : G ↦ (g : G ⧸ H₂))
        (fun g : G ↦ (g : G ⧸ V)) (PMF.uniformFintype G).toMeasure =
      Real.log ((((H₁ ⊓ V) ⊔ (H₂ ⊓ V)).relIndex V : ℕ) : ℝ) := by
  rw [gcCondMutualInfo_eq]
  set A : Subgroup G := H₁ ⊓ V; set B : Subgroup G := H₂ ⊓ V
  have hcardAB : Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B := by
    have hm := natCard_mul_subgroup A B; rwa [hprod, SetLike.coe_sort_coe] at hm
  have hAB_inf : (H₁ ⊓ H₂).relIndex V * Nat.card ↥(A ⊓ B) = Nat.card V := by
    simpa [show (H₁ ⊓ H₂) ⊓ V = A ⊓ B by simp only [A, B, inf_assoc, inf_left_comm, inf_idem]]
      using Subgroup.relIndex_mul_card (H := H₁ ⊓ H₂) (K := V)
  have hAB_sup : (A ⊔ B).relIndex V * Nat.card ↥(A ⊔ B) = Nat.card V := by
    simpa [inf_of_le_left (show A ⊔ B ≤ V from sup_le inf_le_right inf_le_right)]
      using Subgroup.relIndex_mul_card (H := A ⊔ B) (K := V)
  have hnat : (A ⊔ B).relIndex V * (H₁ ⊓ H₂).relIndex V = H₁.relIndex V * H₂.relIndex V := by
    refine Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.card_pos (α := ↥A)) (Nat.card_pos (α := ↥B))) ?_
    calc (A ⊔ B).relIndex V * (H₁ ⊓ H₂).relIndex V * (Nat.card A * Nat.card B)
        = ((A ⊔ B).relIndex V * Nat.card ↥(A ⊔ B)) *
            ((H₁ ⊓ H₂).relIndex V * Nat.card ↥(A ⊓ B)) := by rw [← hcardAB]; ring
      _ = (H₁.relIndex V * Nat.card A) * (H₂.relIndex V * Nat.card B) := by
          rw [hAB_sup, hAB_inf, Subgroup.relIndex_mul_card, Subgroup.relIndex_mul_card]
      _ = H₁.relIndex V * H₂.relIndex V * (Nat.card A * Nat.card B) := by ring
  have hlog : Real.log (((A ⊔ B).relIndex V : ℕ) : ℝ) +
      Real.log (((H₁ ⊓ H₂).relIndex V : ℕ) : ℝ) =
      Real.log ((H₁.relIndex V : ℕ) : ℝ) + Real.log ((H₂.relIndex V : ℕ) : ℝ) := by
    rw [← Real.log_mul (Nat.cast_ne_zero.mpr (relIndex_ne_zero_of_finite (A ⊔ B) V))
        (Nat.cast_ne_zero.mpr (relIndex_ne_zero_of_finite (H₁ ⊓ H₂) V)),
      ← Real.log_mul (Nat.cast_ne_zero.mpr (relIndex_ne_zero_of_finite H₁ V))
        (Nat.cast_ne_zero.mpr (relIndex_ne_zero_of_finite H₂ V)),
      ← Nat.cast_mul, ← Nat.cast_mul, hnat]
  linarith

end ConditionalCalculations

/-! ## Entropy Sets, Cones, Inclusions, and Closure Principle -/

/-- Set of entropy vectors of linear tuples over finite fields of characteristic `p`. -/
def linearEntropySetChar (ι : Type*) (p : ℕ) : Set (EntropyVec ι) :=
  {h | ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K p) (W : Type)
      (_ : AddCommGroup W) (_ : Module K W) (_ : Fintype W) (U : ι → Submodule K W),
      h = gcEntropyVector (Multiplicative W) (fun i ↦ (U i).toAddSubgroup.toSubgroup)}
theorem linearEntropySetChar_def (ι : Type*) (p : ℕ) : linearEntropySetChar ι p =
    {h | ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K p) (W : Type)
      (_ : AddCommGroup W) (_ : Module K W) (_ : Fintype W) (U : ι → Submodule K W),
      h = gcEntropyVector (Multiplicative W) (fun i ↦ (U i).toAddSubgroup.toSubgroup)} := by rfl
@[simp] theorem mem_linearEntropySetChar_iff {ι : Type*} {p : ℕ} {h : EntropyVec ι} :
    h ∈ linearEntropySetChar ι p ↔ ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K p)
      (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : Fintype W) (U : ι → Submodule K W),
      h = gcEntropyVector (Multiplicative W) (fun i ↦ (U i).toAddSubgroup.toSubgroup) := by
  rw [linearEntropySetChar_def]; exact Iff.rfl

/-- Closed conic hull `\widetilde\Gamma_n^p` of linear entropy vectors in characteristic `p`. -/
def linearEntropyConeChar (ι : Type*) (p : ℕ) : PointedCone ℝ (EntropyVec ι) :=
  (PointedCone.hull ℝ (linearEntropySetChar ι p)).closure
theorem linearEntropyConeChar_def (ι : Type*) (p : ℕ) :
    linearEntropyConeChar ι p = (PointedCone.hull ℝ (linearEntropySetChar ι p)).closure := by rfl
@[simp] theorem mem_linearEntropyConeChar_iff {ι : Type*} {p : ℕ} {h : EntropyVec ι} :
    h ∈ linearEntropyConeChar ι p ↔
      h ∈ closure (PointedCone.hull ℝ (linearEntropySetChar ι p) : Set (EntropyVec ι)) := by
  rw [linearEntropyConeChar_def]; exact PointedCone.mem_closure

/-- Set of entropy vectors of mixed-linear tuples (finite independent products of linear tuples
over possibly different finite fields). -/
def mixedLinearEntropySet (ι : Type*) : Set (EntropyVec ι) :=
  {h | ∃ (m : ℕ) (K : Fin m → Type) (_ : ∀ k, Field (K k)) (_ : ∀ k, Fintype (K k))
      (W : Fin m → Type) (_ : ∀ k, AddCommGroup (W k)) (_ : ∀ k, Module (K k) (W k))
      (_ : ∀ k, Fintype (W k)) (U : ∀ k, ι → Submodule (K k) (W k)),
      h = ∑ k : Fin m,
        gcEntropyVector (Multiplicative (W k)) (fun i ↦ (U k i).toAddSubgroup.toSubgroup)}
theorem mixedLinearEntropySet_def (ι : Type*) : mixedLinearEntropySet ι =
    {h | ∃ (m : ℕ) (K : Fin m → Type) (_ : ∀ k, Field (K k)) (_ : ∀ k, Fintype (K k))
      (W : Fin m → Type) (_ : ∀ k, AddCommGroup (W k)) (_ : ∀ k, Module (K k) (W k))
      (_ : ∀ k, Fintype (W k)) (U : ∀ k, ι → Submodule (K k) (W k)),
      h = ∑ k : Fin m, gcEntropyVector (Multiplicative (W k))
        (fun i ↦ (U k i).toAddSubgroup.toSubgroup)} := by rfl
@[simp] theorem mem_mixedLinearEntropySet_iff {ι : Type*} {h : EntropyVec ι} :
    h ∈ mixedLinearEntropySet ι ↔ ∃ (m : ℕ) (K : Fin m → Type) (_ : ∀ k, Field (K k))
      (_ : ∀ k, Fintype (K k)) (W : Fin m → Type) (_ : ∀ k, AddCommGroup (W k))
      (_ : ∀ k, Module (K k) (W k)) (_ : ∀ k, Fintype (W k)) (U : ∀ k, ι → Submodule (K k) (W k)),
      h = ∑ k : Fin m, gcEntropyVector (Multiplicative (W k))
        (fun i ↦ (U k i).toAddSubgroup.toSubgroup) := by
  rw [mixedLinearEntropySet_def]; exact Iff.rfl

/-- Closed mixed-linear entropy cone `\widetilde\Gamma^{\mathrm{MixL}}_n`. -/
def mixedLinearEntropyCone (ι : Type*) : PointedCone ℝ (EntropyVec ι) :=
  (PointedCone.hull ℝ (mixedLinearEntropySet ι)).closure
theorem mixedLinearEntropyCone_def (ι : Type*) :
    mixedLinearEntropyCone ι = (PointedCone.hull ℝ (mixedLinearEntropySet ι)).closure := by rfl
@[simp] theorem mem_mixedLinearEntropyCone_iff {ι : Type*} {h : EntropyVec ι} :
    h ∈ mixedLinearEntropyCone ι ↔
      h ∈ closure (PointedCone.hull ℝ (mixedLinearEntropySet ι) : Set (EntropyVec ι)) := by
  rw [mixedLinearEntropyCone_def]; exact PointedCone.mem_closure

/-- Set of entropy vectors of Abelian GC tuples. -/
def abelianEntropySet (ι : Type*) : Set (EntropyVec ι) :=
  {h | ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G) (S : ι → Subgroup G),
      h = gcEntropyVector G S}
theorem abelianEntropySet_def (ι : Type*) : abelianEntropySet ι = {h | ∃ (G : Type)
    (_ : CommGroup G) (_ : Fintype G) (S : ι → Subgroup G), h = gcEntropyVector G S} := by rfl
@[simp] theorem mem_abelianEntropySet_iff {ι : Type*} {h : EntropyVec ι} :
    h ∈ abelianEntropySet ι ↔ ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G)
      (S : ι → Subgroup G), h = gcEntropyVector G S := by
  rw [abelianEntropySet_def]; exact Iff.rfl

/-- Closed Abelian GC entropy cone `\widetilde\Gamma^{\mathrm{Abl}}_n`. -/
def abelianEntropyCone (ι : Type*) : PointedCone ℝ (EntropyVec ι) :=
  (PointedCone.hull ℝ (abelianEntropySet ι)).closure
theorem abelianEntropyCone_def (ι : Type*) :
    abelianEntropyCone ι = (PointedCone.hull ℝ (abelianEntropySet ι)).closure := by rfl
@[simp] theorem mem_abelianEntropyCone_iff {ι : Type*} {h : EntropyVec ι} :
    h ∈ abelianEntropyCone ι ↔
      h ∈ closure (PointedCone.hull ℝ (abelianEntropySet ι) : Set (EntropyVec ι)) := by
  rw [abelianEntropyCone_def]; exact PointedCone.mem_closure

/-- Set of entropy vectors of homomorphic GC tuples (all subgroups normal). -/
def homomorphicEntropySet (ι : Type*) : Set (EntropyVec ι) :=
  {h | ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : ι → Subgroup G),
      (∀ i, (S i).Normal) ∧ h = gcEntropyVector G S}
theorem homomorphicEntropySet_def (ι : Type*) : homomorphicEntropySet ι = {h | ∃ (G : Type)
    (_ : Group G) (_ : Fintype G) (S : ι → Subgroup G),
    (∀ i, (S i).Normal) ∧ h = gcEntropyVector G S} := by rfl
@[simp] theorem mem_homomorphicEntropySet_iff {ι : Type*} {h : EntropyVec ι} :
    h ∈ homomorphicEntropySet ι ↔ ∃ (G : Type) (_ : Group G) (_ : Fintype G)
      (S : ι → Subgroup G), (∀ i, (S i).Normal) ∧ h = gcEntropyVector G S := by
  rw [homomorphicEntropySet_def]; exact Iff.rfl

/-- Closed homomorphic GC entropy cone `\widetilde\Gamma^{\mathrm{Hom}}_n`. -/
def homomorphicEntropyCone (ι : Type*) : PointedCone ℝ (EntropyVec ι) :=
  (PointedCone.hull ℝ (homomorphicEntropySet ι)).closure
theorem homomorphicEntropyCone_def (ι : Type*) :
    homomorphicEntropyCone ι = (PointedCone.hull ℝ (homomorphicEntropySet ι)).closure := by rfl
@[simp] theorem mem_homomorphicEntropyCone_iff {ι : Type*} {h : EntropyVec ι} :
    h ∈ homomorphicEntropyCone ι ↔
      h ∈ closure (PointedCone.hull ℝ (homomorphicEntropySet ι) : Set (EntropyVec ι)) := by
  rw [homomorphicEntropyCone_def]; exact PointedCone.mem_closure

/-- Set of all group-characterizable entropy vectors. -/
def gcEntropySet (ι : Type*) : Set (EntropyVec ι) :=
  {h | ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : ι → Subgroup G),
      h = gcEntropyVector G S}
theorem gcEntropySet_def (ι : Type*) : gcEntropySet ι = {h | ∃ (G : Type) (_ : Group G)
    (_ : Fintype G) (S : ι → Subgroup G), h = gcEntropyVector G S} := by rfl
@[simp] theorem mem_gcEntropySet_iff {ι : Type*} {h : EntropyVec ι} :
    h ∈ gcEntropySet ι ↔ ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : ι → Subgroup G),
      h = gcEntropyVector G S := by rw [gcEntropySet_def]; exact Iff.rfl

/-- Almost-entropic cone `\overline{\Gamma^*_n}` realized as the closed conic hull of GC
entropy vectors (equal to the closure of the finite-alphabet entropy region by the Chan–Yeung
theorem). -/
def almostEntropicCone (ι : Type*) : PointedCone ℝ (EntropyVec ι) :=
  (PointedCone.hull ℝ (gcEntropySet ι)).closure
theorem almostEntropicCone_def (ι : Type*) :
    almostEntropicCone ι = (PointedCone.hull ℝ (gcEntropySet ι)).closure := by rfl
@[simp] theorem mem_almostEntropicCone_iff {ι : Type*} {h : EntropyVec ι} :
    h ∈ almostEntropicCone ι ↔
      h ∈ closure (PointedCone.hull ℝ (gcEntropySet ι) : Set (EntropyVec ι)) := by
  rw [almostEntropicCone_def]; exact PointedCone.mem_closure

private def CardRep (n : ℕ) : Type := Fin n

private noncomputable def cardRepEquiv (n : ℕ) : CardRep n ≃ Fin n := Equiv.refl _

private lemma exists_cardRep_gcEntropy {ι : Type*} (G : Type*) [Group G] [Fintype G]
    (S : ι → Subgroup G) : ∃ (H : Type) (_ : Group H) (_ : Fintype H) (S' : ι → Subgroup H),
      (∀ i, (S i).Normal → (S' i).Normal) ∧ gcEntropyVector G S = gcEntropyVector H S' := by
  let _ : Fintype (CardRep (Fintype.card G)) :=
    Fintype.ofEquiv (Fin (Fintype.card G)) (cardRepEquiv _).symm
  let e : CardRep (Fintype.card G) ≃ G := (cardRepEquiv _).trans (Fintype.equivFin G).symm
  let _ : Group (CardRep (Fintype.card G)) := e.group
  let eMul : CardRep (Fintype.card G) ≃* G := ⟨e, fun x y ↦ e.apply_symm_apply (e x * e y)⟩
  refine ⟨_, inferInstance, inferInstance, fun i ↦ (S i).comap eMul.toMonoidHom,
    fun _ _ ↦ inferInstance, ?_⟩
  rw [← gcEntropyVector_mulEquiv eMul]; congr 1; funext i
  exact (Subgroup.map_comap_eq_self_of_surjective eMul.surjective (S i)).symm

/-- Any finite group in an arbitrary universe yields a vector in `gcEntropySet`. -/
theorem mem_gcEntropySet_of_group {ι : Type*} (G : Type*) [Group G] [Fintype G]
    (S : ι → Subgroup G) : gcEntropyVector G S ∈ gcEntropySet ι := by
  obtain ⟨H, _, _, S', _, h⟩ := exists_cardRep_gcEntropy G S
  exact ⟨H, inferInstance, inferInstance, S', h⟩

/-- Any finite commutative group in an arbitrary universe yields a vector in
`abelianEntropySet`. -/
theorem mem_abelianEntropySet_of_commGroup {ι : Type*} (G : Type*) [CommGroup G] [Fintype G]
    (S : ι → Subgroup G) : gcEntropyVector G S ∈ abelianEntropySet ι := by
  let _ : Fintype (CardRep (Fintype.card G)) :=
    Fintype.ofEquiv (Fin (Fintype.card G)) (cardRepEquiv _).symm
  let e : CardRep (Fintype.card G) ≃ G := (cardRepEquiv _).trans (Fintype.equivFin G).symm
  let _ : CommGroup (CardRep (Fintype.card G)) := e.commGroup
  let eMul : CardRep (Fintype.card G) ≃* G := ⟨e, fun x y ↦ e.apply_symm_apply (e x * e y)⟩
  refine ⟨_, inferInstance, inferInstance, fun i ↦ (S i).comap eMul.toMonoidHom, ?_⟩
  rw [← gcEntropyVector_mulEquiv eMul]; congr 1; funext i
  exact (Subgroup.map_comap_eq_self_of_surjective eMul.surjective (S i)).symm

/-- Any finite group in an arbitrary universe with normal subgroups yields a vector in
`homomorphicEntropySet`. -/
theorem mem_homomorphicEntropySet_of_normal {ι : Type*} (G : Type*) [Group G] [Fintype G]
    (S : ι → Subgroup G) (hN : ∀ i, (S i).Normal) :
    gcEntropyVector G S ∈ homomorphicEntropySet ι := by
  obtain ⟨H, _, _, S', hN', h⟩ := exists_cardRep_gcEntropy G S
  exact ⟨H, inferInstance, inferInstance, S', fun i ↦ hN' i (hN i), h⟩

/-- Every linear entropy vector in characteristic `p` is mixed-linear. -/
theorem linearEntropySetChar_subset_mixedLinearEntropySet (ι : Type*) (p : ℕ) :
    linearEntropySetChar ι p ⊆ mixedLinearEntropySet ι := by
  rintro h ⟨K, _, _, _, W, _, _, _, U, rfl⟩
  exact ⟨1, fun _ ↦ K, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ W,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ U, by simp⟩

/-- Every mixed-linear entropy vector is realized by a finite Abelian group. -/
theorem mixedLinearEntropySet_subset_abelianEntropySet (ι : Type*) :
    mixedLinearEntropySet ι ⊆ abelianEntropySet ι := by
  rintro h ⟨m, K, _, _, W, _, _, _, U, rfl⟩
  rw [← gcEntropyVector_pi (fun k ↦ Multiplicative (W k))
    (fun k i ↦ (U k i).toAddSubgroup.toSubgroup)]
  exact ⟨∀ k : Fin m, Multiplicative (W k), inferInstance, inferInstance,
    fun i ↦ Subgroup.pi Set.univ fun k ↦ (U k i).toAddSubgroup.toSubgroup, rfl⟩

/-- Every linear entropy vector in characteristic `p` is Abelian. -/
theorem linearEntropySetChar_subset_abelianEntropySet (ι : Type*) (p : ℕ) :
    linearEntropySetChar ι p ⊆ abelianEntropySet ι :=
  (linearEntropySetChar_subset_mixedLinearEntropySet ι p).trans
    (mixedLinearEntropySet_subset_abelianEntropySet ι)

/-- Every Abelian GC entropy vector is homomorphic. -/
theorem abelianEntropySet_subset_homomorphicEntropySet (ι : Type*) :
    abelianEntropySet ι ⊆ homomorphicEntropySet ι := by
  rintro h ⟨G, _, _, S, rfl⟩
  exact ⟨G, inferInstance, inferInstance, S, fun _ ↦ inferInstance, rfl⟩

/-- Every homomorphic GC entropy vector is GC. -/
theorem homomorphicEntropySet_subset_gcEntropySet (ι : Type*) :
    homomorphicEntropySet ι ⊆ gcEntropySet ι := by
  rintro h ⟨G, _, _, S, _, rfl⟩; exact ⟨G, inferInstance, inferInstance, S, rfl⟩

private lemma iUnion_linearEntropySetChar_eq_prime (ι : Type*) :
    (⋃ p : ℕ, linearEntropySetChar ι p) = ⋃ (p : ℕ) (_ : p.Prime), linearEntropySetChar ι p := by
  ext h; simp only [Set.mem_iUnion, mem_linearEntropySetChar_iff]
  refine ⟨?_, fun ⟨p, _, hm⟩ ↦ ⟨p, hm⟩⟩
  rintro ⟨p, K, _, _, hp, W, _, _, _, U, rfl⟩
  exact ⟨p, CharP.char_is_prime K p, K, inferInstance, inferInstance, hp, W,
    inferInstance, inferInstance, inferInstance, U, rfl⟩

private lemma cone_closure_mono {ι : Type*} {S T : Set (EntropyVec ι)} (hST : S ⊆ T) :
    (PointedCone.hull ℝ S).closure ≤ (PointedCone.hull ℝ T).closure := fun _ hx ↦
  PointedCone.mem_closure.mpr (closure_mono (SetLike.coe_subset_coe.mpr (Submodule.span_mono hST))
    (PointedCone.mem_closure.mp hx))

/-- Equation `(eq:mixl-precise)` (first equality): the mixed-linear cone equals the closed conic
hull of the union of all fixed-characteristic linear entropy sets. -/
theorem mixedLinearEntropyCone_eq_closure_hull_iUnion (ι : Type*) :
    mixedLinearEntropyCone ι =
      (PointedCone.hull ℝ (⋃ p : ℕ, linearEntropySetChar ι p)).closure := by
  refine le_antisymm ?_ (cone_closure_mono
    (Set.iUnion_subset fun p ↦ linearEntropySetChar_subset_mixedLinearEntropySet ι p))
  rw [mixedLinearEntropyCone_def]; intro x hx; rw [PointedCone.mem_closure] at hx ⊢
  refine closure_mono (SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_)) hx
  rintro h ⟨m, K, _, _, W, _, _, _, U, rfl⟩
  refine Submodule.sum_mem _ fun k _ ↦ PointedCone.subset_hull ?_
  exact Set.mem_iUnion.mpr ⟨ringChar (K k), K k, inferInstance, inferInstance, inferInstance,
    W k, inferInstance, inferInstance, inferInstance, U k, rfl⟩

/-- Equation `(eq:mixl-precise)` (first equality, indexed over primes). -/
theorem mixedLinearEntropyCone_eq_closure_hull_iUnion_prime (ι : Type*) :
    mixedLinearEntropyCone ι =
      (PointedCone.hull ℝ (⋃ (p : ℕ) (_ : p.Prime), linearEntropySetChar ι p)).closure := by
  rw [← iUnion_linearEntropySetChar_eq_prime]
  exact mixedLinearEntropyCone_eq_closure_hull_iUnion ι

/-- Each characteristic-`p` linear entropy cone is contained in `mixedLinearEntropyCone`. -/
theorem linearEntropyConeChar_le_mixedLinearEntropyCone (ι : Type*) (p : ℕ) :
    linearEntropyConeChar ι p ≤ mixedLinearEntropyCone ι :=
  cone_closure_mono (linearEntropySetChar_subset_mixedLinearEntropySet ι p)

/-- Equation `(eq:mixl-precise)` (second equality, indexed over primes): the mixed-linear cone
equals the closed convex hull of the union of all prime-characteristic linear cones. -/
theorem coe_mixedLinearEntropyCone_eq_closure_convexHull_iUnion_prime (ι : Type*) :
    (mixedLinearEntropyCone ι : Set (EntropyVec ι)) = closure (convexHull ℝ
      (⋃ (p : ℕ) (_ : p.Prime), (linearEntropyConeChar ι p : Set (EntropyVec ι)))) := by
  let S' : Set (EntropyVec ι) :=
    ⋃ (p : ℕ) (_ : p.Prime), (linearEntropyConeChar ι p : Set (EntropyVec ι))
  refine Subset.antisymm ?_ ?_
  · rw [mixedLinearEntropyCone_eq_closure_hull_iUnion_prime, PointedCone.coe_closure]
    refine closure_mono fun x hx ↦ ?_
    obtain ⟨c, hsupp, hc, rfl⟩ := PointedCone.mem_hull_set.mp hx
    by_cases hne : c.support.Nonempty
    · let n : ℕ := c.support.card
      have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      rw [show c.sum (fun m r ↦ r • m) = ∑ m ∈ c.support, (n : ℝ)⁻¹ • (((n : ℝ) * c m) • m) from
        Finset.sum_congr rfl fun m _ ↦ by
          rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]]
      refine (convex_convexHull ℝ S').sum_mem (fun _ _ ↦ inv_nonneg.mpr hn.le)
        (by simp [n, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']) fun m hm ↦ ?_
      obtain ⟨p, hp, hm'⟩ := Set.mem_iUnion₂.mp (hsupp hm)
      exact subset_convexHull ℝ S' (Set.mem_iUnion₂.mpr ⟨p, hp,
        (linearEntropyConeChar ι p).smul_mem (mul_nonneg hn.le (hc m))
          (PointedCone.mem_closure.mpr (subset_closure (PointedCone.subset_hull hm')))⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [Finsupp.sum, hne, Finset.sum_empty]
      exact subset_convexHull ℝ S'
        (Set.mem_iUnion₂.mpr ⟨2, Nat.prime_two, (linearEntropyConeChar ι 2).zero_mem⟩)
  · rw [← closedConvexHull_eq_closure_convexHull]
    exact closedConvexHull_min (Set.iUnion₂_subset fun p _ ↦
        linearEntropyConeChar_le_mixedLinearEntropyCone ι p)
      (mixedLinearEntropyCone ι).convex
      (by rw [mixedLinearEntropyCone_def, PointedCone.coe_closure]; exact isClosed_closure)

/-- Equation `(eq:mixl-precise)` (second equality): the mixed-linear cone equals the closed
convex hull of the union of all characteristic-`p` linear cones. -/
theorem coe_mixedLinearEntropyCone_eq_closure_convexHull_iUnion (ι : Type*) :
    (mixedLinearEntropyCone ι : Set (EntropyVec ι)) =
      closure (convexHull ℝ (⋃ p : ℕ, (linearEntropyConeChar ι p : Set (EntropyVec ι)))) := by
  refine Subset.antisymm ?_ ?_
  · rw [coe_mixedLinearEntropyCone_eq_closure_convexHull_iUnion_prime]
    exact closure_mono (convexHull_mono (Set.iUnion₂_subset fun p _ ↦
      Set.subset_iUnion (fun q ↦ (linearEntropyConeChar ι q : Set (EntropyVec ι))) p))
  · rw [← closedConvexHull_eq_closure_convexHull]
    exact closedConvexHull_min (Set.iUnion_subset fun p ↦
        linearEntropyConeChar_le_mixedLinearEntropyCone ι p)
      (mixedLinearEntropyCone ι).convex
      (by rw [mixedLinearEntropyCone_def, PointedCone.coe_closure]; exact isClosed_closure)

/-- Equation `(eq:basic-inclusions)` / `(eq:hierarchy-intro)`: `MixL ⊆ Abl`. -/
theorem mixedLinearEntropyCone_le_abelianEntropyCone (ι : Type*) :
    mixedLinearEntropyCone ι ≤ abelianEntropyCone ι :=
  cone_closure_mono (mixedLinearEntropySet_subset_abelianEntropySet ι)

/-- Equation `(eq:basic-inclusions)` / `(eq:hierarchy-intro)`: `Abl ⊆ Hom`. -/
theorem abelianEntropyCone_le_homomorphicEntropyCone (ι : Type*) :
    abelianEntropyCone ι ≤ homomorphicEntropyCone ι :=
  cone_closure_mono (abelianEntropySet_subset_homomorphicEntropySet ι)

/-- Equation `(eq:hierarchy-intro)`: `Hom ⊆ \overline{\Gamma^*}`. -/
theorem homomorphicEntropyCone_le_almostEntropicCone (ι : Type*) :
    homomorphicEntropyCone ι ≤ almostEntropicCone ι :=
  cone_closure_mono (homomorphicEntropySet_subset_gcEntropySet ι)

/-- General closure principle: a continuous linear functional nonnegative on `S` is nonnegative on
the closed conic hull `(PointedCone.hull ℝ S).closure`. -/
theorem nonneg_on_cone_closure_of_nonneg {ι : Type*} {S : Set (EntropyVec ι)}
    (Λ : EntropyVec ι →ₗ[ℝ] ℝ) (hΛ : Continuous Λ) (hS : ∀ h ∈ S, 0 ≤ Λ h) :
    ∀ h ∈ (PointedCone.hull ℝ S).closure, 0 ≤ Λ h := by
  refine fun h hh ↦ closure_minimal ?_ (isClosed_Ici.preimage hΛ) (PointedCone.mem_closure.mp hh)
  intro x hx; obtain ⟨c, hsupp, hc, rfl⟩ := PointedCone.mem_hull_set.mp hx
  change 0 ≤ Λ (c.sum fun m r ↦ r • m); rw [map_finsuppSum]
  exact Finset.sum_nonneg fun y hy ↦ by
    dsimp only; rw [LinearMap.map_smul]; exact mul_nonneg (hc y) (hS y (hsupp hy))

/-- Lemma `lem:closure` (first part): on a finite variable set `ι`, any linear functional
nonnegative on `abelianEntropySet ι` is nonnegative on `abelianEntropyCone ι`. -/
theorem nonneg_on_abelianEntropyCone_of_nonneg_on_abelianEntropySet {ι : Type*} [Finite ι]
    (Λ : EntropyVec ι →ₗ[ℝ] ℝ) (hΛ : ∀ h ∈ abelianEntropySet ι, 0 ≤ Λ h) :
    ∀ h ∈ abelianEntropyCone ι, 0 ≤ Λ h :=
  nonneg_on_cone_closure_of_nonneg Λ (LinearMap.continuous_of_finiteDimensional Λ) hΛ

/-- Lemma `lem:closure` (second part): on a finite variable set `ι`, any linear functional
nonnegative on `abelianEntropySet ι` is nonnegative on `mixedLinearEntropyCone ι`. -/
theorem nonneg_on_mixedLinearEntropyCone_of_nonneg_on_abelianEntropySet {ι : Type*} [Finite ι]
    (Λ : EntropyVec ι →ₗ[ℝ] ℝ) (hΛ : ∀ h ∈ abelianEntropySet ι, 0 ≤ Λ h) :
    ∀ h ∈ mixedLinearEntropyCone ι, 0 ≤ Λ h := fun h hh ↦
  nonneg_on_abelianEntropyCone_of_nonneg_on_abelianEntropySet Λ hΛ h
    (mixedLinearEntropyCone_le_abelianEntropyCone ι hh)

/-- Transport of `abelianEntropySet` under `reindexEntropyVec`. -/
theorem abelianEntropySet_image_reindex {ι κ : Type*} (e : ι ≃ κ) :
    reindexEntropyVec e '' abelianEntropySet ι = abelianEntropySet κ := by
  ext h; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨G, _, _, S, rfl⟩, rfl⟩
    exact ⟨G, inferInstance, inferInstance, S ∘ e.symm, gcEntropyVector_reindex e G S⟩
  · rintro ⟨G, _, _, S, rfl⟩
    refine ⟨gcEntropyVector G (S ∘ e), ⟨G, inferInstance, inferInstance, S ∘ e, rfl⟩, ?_⟩
    rw [gcEntropyVector_reindex]; congr 1; funext k; simp

private lemma pointedCone_hull_map {ι κ : Type*} (f : EntropyVec ι →ₗ[ℝ] EntropyVec κ)
    (S : Set (EntropyVec ι)) : (PointedCone.hull ℝ S).map f = PointedCone.hull ℝ (f '' S) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [PointedCone.map, Submodule.map_le_iff_le_comap, Submodule.span_le]
    exact fun x hx ↦ Submodule.subset_span ⟨x, hx, rfl⟩
  · rintro y ⟨x, hx, rfl⟩; exact PointedCone.mem_map.mpr ⟨x, PointedCone.subset_hull hx, rfl⟩

/-- Transport of `abelianEntropyCone` under `reindexEntropyVec`. -/
theorem abelianEntropyCone_map_reindex {ι κ : Type*} (e : ι ≃ κ) :
    (abelianEntropyCone ι).map (reindexEntropyVec e : EntropyVec ι →ₗ[ℝ] EntropyVec κ) =
      abelianEntropyCone κ := by
  let eₜ : EntropyVec ι ≃ₜ EntropyVec κ :=
    ⟨(reindexEntropyVec e).toEquiv, continuous_reindexEntropyVec e,
      continuous_reindexEntropyVec_symm e⟩
  apply SetLike.coe_injective
  have h1 : (reindexEntropyVec e : EntropyVec ι →ₗ[ℝ] EntropyVec κ) ''
      closure (PointedCone.hull ℝ (abelianEntropySet ι) : Set (EntropyVec ι)) =
      closure ((reindexEntropyVec e : EntropyVec ι →ₗ[ℝ] EntropyVec κ) ''
        (PointedCone.hull ℝ (abelianEntropySet ι) : Set (EntropyVec ι))) :=
    eₜ.image_closure _
  rw [PointedCone.coe_map, abelianEntropyCone_def, PointedCone.coe_closure, h1,
    ← PointedCone.coe_map, pointedCone_hull_map]
  change closure (PointedCone.hull ℝ (reindexEntropyVec e '' abelianEntropySet ι) :
      Set (EntropyVec κ)) = _
  rw [abelianEntropySet_image_reindex, abelianEntropyCone_def, PointedCone.coe_closure]

/-- Membership equivalence for `abelianEntropyCone` under `reindexEntropyVec`. -/
theorem mem_abelianEntropyCone_reindex_iff {ι κ : Type*} (e : ι ≃ κ) (h : EntropyVec ι) :
    reindexEntropyVec e h ∈ abelianEntropyCone κ ↔ h ∈ abelianEntropyCone ι := by
  rw [← abelianEntropyCone_map_reindex e, PointedCone.mem_map]
  exact ⟨fun ⟨x, hx, hxh⟩ ↦ (reindexEntropyVec e).injective hxh ▸ hx, fun hh ↦ ⟨h, hh, rfl⟩⟩

/-- Lemma `lem:closure` under coordinate reindexing `e : ι ≃ κ`. -/
theorem nonneg_on_abelianEntropyCone_reindex {ι κ : Type*} [Finite κ] (e : ι ≃ κ)
    (Λ : EntropyVec κ →ₗ[ℝ] ℝ)
    (hΛ : ∀ h ∈ abelianEntropySet ι, 0 ≤ Λ (reindexEntropyVec e h)) :
    ∀ h ∈ abelianEntropyCone κ, 0 ≤ Λ h :=
  nonneg_on_abelianEntropyCone_of_nonneg_on_abelianEntropySet Λ fun h hh ↦ by
    obtain ⟨h₀, hh₀, rfl⟩ := (abelianEntropySet_image_reindex e).symm.subset hh; exact hΛ h₀ hh₀

end Papers.arxiv_2608_09543
