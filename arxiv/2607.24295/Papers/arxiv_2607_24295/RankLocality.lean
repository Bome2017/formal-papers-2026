module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Garnier, Julien Lavauzelle, Jade
   Nardi, Ilaria Zappatore, "New perspectives for code locality in the rank metric",
   arXiv:2607.24295 (v1), https://arxiv.org/abs/2607.24295. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2607_24295.LocalityDefs
public import Papers.arxiv_2607_24295.PuncturingAndShortening
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Rank Locality, Dual Characterizations, and Algebraic Code Constructions

Theory of rank locality for homomorphism and matrix rank-metric codes, equivalences between
puncturing-dimension, endomorphism-recovery, and dual rank-one operator characterizations, and
closure properties of rank LRCs under subcodes, intersections, direct sums, copairings, and
pairings, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.24295».hasRankLocality_iff_exists_injective_puncture`,
  `Papers.«arxiv-2607.24295».isRankLRC_of_minRankDist_ge_two`.
* `Papers.«arxiv-2607.24295».hasRankLocality_iff_hasMatrixRankLocality`,
  `Papers.«arxiv-2607.24295».isRankLRC_iff_isMatrixRankLRC`,
  `Papers.«arxiv-2607.24295».repMatrixCode`,
  `Papers.«arxiv-2607.24295».isMatrixRankLRC_repMatrixCode`.
* `Papers.«arxiv-2607.24295».homAdjoint_rankOneOp`, `Papers.«arxiv-2607.24295».rowSupp_rankOneOp`,
  `Papers.«arxiv-2607.24295».homBilinForm_rankOneOp_right`,
  `Papers.«arxiv-2607.24295».eq_sum_rankOneOp_of_rowSupp_le`,
  `Papers.«arxiv-2607.24295».isHelperSpace_iff_exists_end`,
  `Papers.«arxiv-2607.24295».isHelperSpace_iff_exists_dual`,
  `Papers.«arxiv-2607.24295».hasMatrixRankLocality_iff_exists_mulVec_sum`,
  `Papers.«arxiv-2607.24295».hasMatrixRankLocality_iff_exists_matrixDualCode`.
* `Papers.«arxiv-2607.24295».IsHelperSpace.of_le`, `Papers.«arxiv-2607.24295».IsRankLRC.of_le`,
  `Papers.«arxiv-2607.24295».IsRankLRC.inf`, `Papers.«arxiv-2607.24295».isRankLRC_codeDirectSum`,
  `Papers.«arxiv-2607.24295».isRankLRC_codeCopairing`,
  `Papers.«arxiv-2607.24295».isHelperSpace_codePairing_sup`,
  `Papers.«arxiv-2607.24295».isRankLRC_codePairing_self`.

## Source correspondence

* `arXiv:2607.24295v1`, `paper.tex` Subsections 4.1--4.2 (`\label{lem:redefinition-localite}`,
  `\label{def:localite-matrices}`, `\label{ex:exemple-tres-simple}`, `\label{lem:prop_varphi}`,
  `\label{lemme_decompo}`, `\label{prop:equiv_localite_dual}`,
  `\label{prop:cartesian_product_codes}`).
-/

public section
namespace Papers.arxiv_2607_24295
open LinearMap (BilinForm)
open Module Matrix TauCeti

section BasicLocality
private theorem injective_coprod_toSpanSingleton {F S U : Type*} [Field F] [AddCommGroup S]
    [Module F S] [AddCommGroup U] [Module F U] {g : S →ₗ[F] U} (hg : Function.Injective g)
    {u : U} (hu : u ∉ LinearMap.range g) :
    Function.Injective (LinearMap.coprod g (LinearMap.toSpanSingleton F U u)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨x, c⟩ hxc
  simp only [LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply] at hxc
  have hc : c = 0 := by
    by_contra hc0; apply hu; refine ⟨(-c⁻¹) • x, ?_⟩
    rw [map_smul, eq_neg_of_add_eq_zero_left hxc, smul_neg, neg_smul, neg_neg, smul_smul,
      inv_mul_cancel₀ hc0, one_smul]
  subst hc; rw [zero_smul, add_zero] at hxc; exact Prod.ext (hg (hxc.trans (map_zero g).symm)) rfl
private theorem range_coprod_toSpanSingleton {F S U : Type*} [Field F] [AddCommGroup S]
    [Module F S] [AddCommGroup U] [Module F U] (g : S →ₗ[F] U) (u : U) :
    LinearMap.range (LinearMap.coprod g (LinearMap.toSpanSingleton F U u)) =
      LinearMap.range g ⊔ Submodule.span F {u} := by
  rw [LinearMap.range_coprod, LinearMap.span_singleton_eq_range]

/-- Characterization of `HasRankLocality C r u` via injective puncturing maps `g : S →ₗ[F] U`. -/
theorem hasRankLocality_iff_exists_injective_puncture.{u} {F : Type*} {U : Type u} {V : Type*}
    [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V] [FiniteDimensional F U]
    {C : RankMetricCode F U V} {r : ℕ} {u : U} : HasRankLocality C r u ↔
      ∃ (S : Type u) (_ : AddCommGroup S) (_ : Module F S) (_ : FiniteDimensional F S),
        Module.finrank F S ≤ r ∧ ∃ g : S →ₗ[F] U, Function.Injective g ∧ u ∉ LinearMap.range g ∧
          Module.finrank F (rankPuncture g C) = Module.finrank F
            (rankPuncture (LinearMap.coprod g (LinearMap.toSpanSingleton F U u)) C) := by
  rw [hasRankLocality_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨S, hr, hS⟩; rcases isHelperSpace_iff.mp hS with ⟨huS, hdim⟩
    have hrng : LinearMap.range S.subtype = S := Submodule.range_subtype S
    have hu_rng : u ∉ LinearMap.range S.subtype := hrng.symm ▸ huS
    refine ⟨S, inferInstance, inferInstance, inferInstance, hr, S.subtype, S.injective_subtype,
      hu_rng, ?_⟩
    rw [finrank_rankPuncture_eq_finrank_subspacePuncture S.injective_subtype,
      finrank_rankPuncture_eq_finrank_subspacePuncture
        (injective_coprod_toSpanSingleton S.injective_subtype hu_rng),
      range_coprod_toSpanSingleton, hrng, hdim]
  · rintro ⟨S, _, _, _, hr, g, hg, hu_rng, hdim⟩
    refine ⟨LinearMap.range g, (LinearMap.finrank_range_of_inj hg).trans_le hr, ?_⟩
    rw [isHelperSpace_iff, ← finrank_rankPuncture_eq_finrank_subspacePuncture hg, hdim,
      finrank_rankPuncture_eq_finrank_subspacePuncture
        (injective_coprod_toSpanSingleton hg hu_rng), range_coprod_toSpanSingleton]
    exact ⟨hu_rng, rfl⟩

/-- Any rank-metric code with `2 ≤ d_R(C)` is `(dim_F U - d_R(C) + 1)`-rank locally recoverable. -/
theorem isRankLRC_of_minRankDist_ge_two {F U V : Type*} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F U] [FiniteDimensional F V]
    {C : RankMetricCode F U V} (hd : 2 ≤ minRankDist C) :
    IsRankLRC C (Module.finrank F U - minRankDist C + 1) := by
  have hC : C ≠ ⊥ := by rintro rfl; rw [minRankDist_bot] at hd; omega
  have hneri := (prop_equiv_neri_subspace hC minRankDist_le_finrank_left).mp le_rfl
  rw [isRankLRC_iff]; intro u hu
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span F {u})
  have hdim_u := finrank_span_singleton (K := F) hu
  have hsum := Submodule.finrank_add_eq_of_isCompl hW
  set k := Module.finrank F U - minRankDist C + 1
  have hkW : k ≤ Module.finrank F W := by have := minRankDist_le_finrank_left (C := C); omega
  let bW := Module.finBasis F W; let emb := Fin.castLEEmb hkW
  let v : Fin k → U := fun i ↦ (bW (emb i) : U)
  have hv_li : LinearIndependent F v :=
    (bW.linearIndependent.comp emb emb.injective).map' W.subtype W.ker_subtype
  set S : Submodule F U := Submodule.span F (Set.range v)
  have hS_le_W : S ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (bW (emb i)).2)
  have huS : u ∉ S := fun hu_in ↦ hu <| (Submodule.mem_bot F).mp <|
    hW.disjoint.le_bot ⟨Submodule.mem_span_singleton_self u, hS_le_W hu_in⟩
  have hdim_S : Module.finrank F S = k := by rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  refine hasRankLocality_iff.mpr ⟨S, hdim_S.le, isHelperSpace_iff.mpr ⟨huS, ?_⟩⟩
  rw [hneri S hdim_S.ge, hneri (S ⊔ Submodule.span F {u})
    (hdim_S.ge.trans (Submodule.finrank_mono le_sup_left))]
end BasicLocality

section HelperSpaceEnd
variable {F U V : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
private theorem exists_linearMap_comp_eq_of_ker_le {M N P : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] [AddCommGroup P] [Module F P] {α : M →ₗ[F] N} {β : M →ₗ[F] P}
    (hker : LinearMap.ker α ≤ LinearMap.ker β) : ∃ Ψ : N →ₗ[F] P, Ψ ∘ₗ α = β := by
  let qβ := (LinearMap.ker α).liftQ β hker; let rβ := qβ ∘ₗ α.quotKerEquivRange.symm.toLinearMap
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range α)
  refine ⟨rβ ∘ₗ Submodule.projectionOnto (LinearMap.range α) K hK, ?_⟩
  ext m; simp only [LinearMap.comp_apply]
  rw [Submodule.projectionOnto_apply_left hK ⟨α m, LinearMap.mem_range_self α m⟩]
  have hsymm : α.quotKerEquivRange.symm ⟨α m, LinearMap.mem_range_self α m⟩ =
      Submodule.Quotient.mk m := α.quotKerEquivRange.injective (by simp)
  change qβ (α.quotKerEquivRange.symm ⟨α m, LinearMap.mem_range_self α m⟩) = β m
  rw [hsymm, Submodule.liftQ_apply]
variable [FiniteDimensional F U] [FiniteDimensional F V]

/-- `S` is a helper space for `u` in `C` iff `u ∉ S` and every `f ∈ C` vanishing on `S` vanishes
at `u`. -/
theorem isHelperSpace_iff_eq_zero_of_domRestrict_eq_zero {C : RankMetricCode F U V} {u : U}
    {S : Submodule F U} : IsHelperSpace C u S ↔ u ∉ S ∧ ∀ f ∈ C, f.domRestrict S = 0 → f u = 0 := by
  let πS : C →ₗ[F] (S →ₗ[F] V) := (punctureHom (V := V) S.subtype).domRestrict C
  let πW : C →ₗ[F] ((S ⊔ Submodule.span F {u} : Submodule F U) →ₗ[F] V) :=
    (punctureHom (V := V) (S ⊔ Submodule.span F {u}).subtype).domRestrict C
  have hrnS := LinearMap.finrank_range_add_finrank_ker πS
  have hrnW := LinearMap.finrank_range_add_finrank_ker πW
  rw [LinearMap.range_domRestrict, ← rankPuncture_def, ← subspacePuncture_def] at hrnS hrnW
  have hker_le : LinearMap.ker πW ≤ LinearMap.ker πS := fun ⟨f, _⟩ hfW ↦ by
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, punctureHom_apply] at hfW ⊢
    ext ⟨x, hx⟩; exact LinearMap.congr_fun hfW ⟨x, Submodule.mem_sup_left hx⟩
  rw [isHelperSpace_iff]; refine and_congr_right fun _ ↦ ⟨fun hdim f hfC hfS ↦ ?_, fun hzero ↦ ?_⟩
  · have hker_eq := Submodule.eq_of_le_of_finrank_eq hker_le (by omega)
    have hmemS : (⟨f, hfC⟩ : C) ∈ LinearMap.ker πS := by
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, punctureHom_apply]; exact hfS
    rw [← hker_eq, LinearMap.mem_ker, LinearMap.domRestrict_apply, punctureHom_apply] at hmemS
    exact LinearMap.congr_fun hmemS
      ⟨u, Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)⟩
  · have hker_eq : LinearMap.ker πW = LinearMap.ker πS := le_antisymm hker_le fun ⟨f, hfC⟩ hfS ↦ by
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, punctureHom_apply] at hfS ⊢
      have hle : S ⊔ Submodule.span F {u} ≤ LinearMap.ker f := sup_le_iff.mpr
        ⟨fun x hx ↦ LinearMap.congr_fun hfS ⟨x, hx⟩,
          (Submodule.span_singleton_le_iff_mem u (LinearMap.ker f)).mpr (hzero f hfC hfS)⟩
      ext ⟨x, hx⟩; exact hle hx
    rw [hker_eq] at hrnW; omega

/-- Fixed-basis endomorphism characterization of `IsHelperSpace`. -/
theorem isHelperSpace_iff_exists_end_of_basis {ι : Type*} [Fintype ι] {C : RankMetricCode F U V}
    {u : U} {S : Submodule F U} (huS : u ∉ S) (bS : Module.Basis ι F S) :
    IsHelperSpace C u S ↔ ∃ ψ : ι → Module.End F V, ∀ f ∈ C, f u = ∑ i : ι, ψ i (f (bS i)) := by
  classical
  rw [isHelperSpace_iff_eq_zero_of_domRestrict_eq_zero]
  refine ⟨fun ⟨_, hzero⟩ ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ⟨huS, fun f hfC hfS ↦ ?_⟩⟩
  · let evS : C →ₗ[F] (ι → V) := LinearMap.pi fun i ↦
      (LinearMap.applyₗ (R := F) (bS i : U)).comp C.subtype
    let evU : C →ₗ[F] V := (LinearMap.applyₗ (R := F) u).comp C.subtype
    have hker : LinearMap.ker evS ≤ LinearMap.ker evU := fun ⟨f, hfC⟩ hfS ↦
      hzero f hfC (bS.ext fun i ↦ by simpa [evS] using congr_fun (LinearMap.mem_ker.mp hfS) i)
    obtain ⟨Ψ, hΨ⟩ := exists_linearMap_comp_eq_of_ker_le hker
    refine ⟨fun i ↦ Ψ ∘ₗ LinearMap.single F (fun _ ↦ V) i, fun f hfC ↦ ?_⟩
    have hfu : f u = Ψ (evS ⟨f, hfC⟩) := (LinearMap.congr_fun hΨ ⟨f, hfC⟩).symm
    have hsum : evS ⟨f, hfC⟩ = ∑ i : ι, LinearMap.single F (fun _ ↦ V) i (f (bS i)) := by
      ext j; simp [evS, Pi.single_apply]
    rw [hfu]; conv_lhs => rw [hsum]
    rw [map_sum]; rfl
  · rw [hψ f hfC]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show f (bS i) = 0 from LinearMap.congr_fun hfS (bS i), map_zero]

/-- Universal-basis endomorphism characterization of `IsHelperSpace`. -/
theorem isHelperSpace_iff_exists_end.{v} {C : RankMetricCode F U V} {u : U} {S : Submodule F U}
    (huS : u ∉ S) : IsHelperSpace C u S ↔ ∀ {ι : Type v} [Fintype ι] (bS : Module.Basis ι F S),
      ∃ ψ : ι → Module.End F V, ∀ f ∈ C, f u = ∑ i : ι, ψ i (f (bS i)) := by
  refine ⟨fun h ι _ bS ↦ (isHelperSpace_iff_exists_end_of_basis huS bS).mp h, fun h ↦ ?_⟩
  let b₀ := (Module.finBasis F S).reindex Equiv.ulift.{v}.symm
  exact (isHelperSpace_iff_exists_end_of_basis huS b₀).mpr (h b₀)

/-- Basis-free family characterization of `IsHelperSpace`. -/
theorem isHelperSpace_iff_exists_fin_end {C : RankMetricCode F U V} {u : U} {S : Submodule F U}
    (huS : u ∉ S) : IsHelperSpace C u S ↔ ∃ (r' : ℕ) (s : Fin r' → S) (ψ : Fin r' → Module.End F V),
      ∀ f ∈ C, f u = ∑ i : Fin r', ψ i (f (s i)) := by
  refine ⟨fun h ↦ ?_, fun ⟨r', s, ψ, hψ⟩ ↦ ?_⟩
  · obtain ⟨ψ, hψ⟩ := (isHelperSpace_iff_exists_end_of_basis huS (Module.finBasis F S)).mp h
    exact ⟨Module.finrank F S, Module.finBasis F S, ψ, hψ⟩
  · refine isHelperSpace_iff_eq_zero_of_domRestrict_eq_zero.mpr ⟨huS, fun f hfC hfS ↦ ?_⟩
    rw [hψ f hfC]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show f (s i) = 0 from LinearMap.congr_fun hfS (s i), map_zero]

/-- Endomorphism characterization of `HasRankLocality C r u`. -/
theorem hasRankLocality_iff_exists_end {C : RankMetricCode F U V} {r : ℕ} {u : U} :
    HasRankLocality C r u ↔ ∃ (s : Fin r → U) (ψ : Fin r → Module.End F V),
      u ∉ Submodule.span F (Set.range s) ∧ ∀ f ∈ C, f u = ∑ i : Fin r, ψ i (f (s i)) := by
  classical
  rw [hasRankLocality_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨S, hr, hS⟩; have huS := (isHelperSpace_iff.mp hS).1; let bS := Module.finBasis F S
    obtain ⟨ψ₀, hψ₀⟩ := (isHelperSpace_iff_exists_end_of_basis huS bS).mp hS
    let s : Fin r → U := fun i ↦ if h : i.1 < Module.finrank F S then (bS ⟨i.1, h⟩ : U) else 0
    let ψ : Fin r → Module.End F V := fun i ↦
      if h : i.1 < Module.finrank F S then ψ₀ ⟨i.1, h⟩ else 0
    have hspan : Submodule.span F (Set.range s) ≤ S := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩; dsimp only [s]
      split_ifs with h <;> [exact (bS ⟨i.1, h⟩).2; exact S.zero_mem])
    refine ⟨s, ψ, fun hu_in ↦ huS (hspan hu_in), fun f hfC ↦ ?_⟩
    rw [hψ₀ f hfC]; symm; let emb := Fin.castLEEmb hr
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)), Finset.sum_map]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [emb, s, ψ]
    · intro i _ hi; rw [Finset.mem_map] at hi; push Not at hi
      have hi_ge : ¬ i.1 < Module.finrank F S := fun hlt ↦
        hi ⟨i.1, hlt⟩ (Finset.mem_univ _) (Fin.ext rfl)
      simp [ψ, hi_ge]
  · rintro ⟨s, ψ, hu_span, hψ⟩
    have hr : Module.finrank F (Submodule.span F (Set.range s)) ≤ r := by
      refine (finrank_span_le_card (Set.range s)).trans ?_
      rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
    exact ⟨Submodule.span F (Set.range s), hr, (isHelperSpace_iff_exists_fin_end hu_span).mpr
      ⟨r, fun i ↦ ⟨s i, Submodule.subset_span ⟨i, rfl⟩⟩, ψ, hψ⟩⟩
end HelperSpaceEnd

section MatrixLocality
variable {F U V : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
private theorem toMatrix_coprod_toSpanSingleton {ν σ : Type*} [Finite ν] [Fintype σ]
    [DecidableEq σ] {S : Type*} [AddCommGroup S] [Module F S] (bS : Module.Basis σ F S)
    (bU : Module.Basis ν F U) (g : S →ₗ[F] U) (u : U) :
    LinearMap.toMatrix (bS.prod (Module.Basis.singleton Unit F)) bU
        (LinearMap.coprod g (LinearMap.toSpanSingleton F U u)) =
      matrixAppendVec (LinearMap.toMatrix bS bU g) (bU.repr u) := by
  ext i k; rcases k with j | p <;> [skip; cases p] <;>
    simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply]
private theorem matrixPuncture_toMatrix_props {μ ν : Type*} [Finite μ] [Fintype ν] [DecidableEq ν]
    (bU : Module.Basis ν F U) (bV : Module.Basis μ F V) (C : RankMetricCode F U V) (u : U) {r' : ℕ}
    {S : Type*} [AddCommGroup S] [Module F S] (bS : Module.Basis (Fin r') F S) {g : S →ₗ[F] U}
    (hg : Function.Injective g) (hu_rng : u ∉ LinearMap.range g) :
    (LinearMap.toMatrix bS bU g).rank = r' ∧
    ((bU.repr u : ν → F) ∉ Submodule.span F (Set.range (LinearMap.toMatrix bS bU g).transpose)) ∧
    Module.finrank F (matrixPuncture (LinearMap.toMatrix bS bU g)
        (C.map (LinearMap.toMatrix bU bV).toLinearMap)) =
      Module.finrank F (subspacePuncture (LinearMap.range g) C) ∧
    Module.finrank F (matrixPuncture (matrixAppendVec (LinearMap.toMatrix bS bU g) (bU.repr u))
        (C.map (LinearMap.toMatrix bU bV).toLinearMap)) =
      Module.finrank F (subspacePuncture (LinearMap.range g ⊔ Submodule.span F {u}) C) := by
  cases nonempty_fintype μ; set B := LinearMap.toMatrix bS bU g
  have hBcol : B.transpose = B.col := by ext; rfl
  have hspan : Submodule.span F (Set.range B.transpose) =
      (LinearMap.range g).map bU.equivFun.toLinearMap := by
    rw [hBcol, ← map_equivFun_colSupp bS bU g, colSupp_def]
  have hh_inj := injective_coprod_toSpanSingleton hg hu_rng
  let bP := bS.prod (Module.Basis.singleton Unit F)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [toMatrix_rank_eq_rankWeight bS bU g, rankWeight_def, LinearMap.finrank_range_of_inj hg,
      Module.finrank_eq_card_basis bS, Fintype.card_fin]
  · rw [hspan, Submodule.mem_map]; rintro ⟨x, hx, hxu⟩
    exact hu_rng (bU.equivFun.injective hxu ▸ hx)
  · rw [← map_toMatrix_rankPuncture bS bU bV g C, (LinearMap.toMatrix bS bV).finrank_map_eq,
      finrank_rankPuncture_eq_finrank_subspacePuncture hg]
  · rw [← toMatrix_coprod_toSpanSingleton bS bU g u, ← map_toMatrix_rankPuncture bP bU bV _ C,
      (LinearMap.toMatrix bP bV).finrank_map_eq,
      finrank_rankPuncture_eq_finrank_subspacePuncture hh_inj, range_coprod_toSpanSingleton]

/-- Under `LinearMap.toMatrix bU bV`, homomorphism rank locality of `u` in `C` is equivalent to
matrix rank locality of `bU.repr u` in the corresponding matrix code. -/
theorem hasRankLocality_iff_hasMatrixRankLocality {μ ν : Type*} [Finite μ] [Fintype ν]
    [DecidableEq ν] (bU : Module.Basis ν F U) (bV : Module.Basis μ F V)
    (C : RankMetricCode F U V) (r : ℕ) (u : U) : HasRankLocality C r u ↔
      HasMatrixRankLocality (C.map (LinearMap.toMatrix bU bV).toLinearMap) r (bU.repr u) := by
  have : FiniteDimensional F U := Module.Finite.of_basis bU
  rw [hasRankLocality_iff, hasMatrixRankLocality_def]; refine ⟨?_, ?_⟩
  · rintro ⟨S, hr, hS⟩; rcases isHelperSpace_iff.mp hS with ⟨huS, hdim⟩
    have hrng := Submodule.range_subtype S
    obtain ⟨hBrk, huB, hd₁, hd₂⟩ := matrixPuncture_toMatrix_props bU bV C u
      (Module.finBasis F S) S.injective_subtype (hrng.symm ▸ huS)
    rw [hrng] at hd₁ hd₂
    exact ⟨Module.finrank F S, hr, _, hBrk, huB, hd₁.trans (hdim.trans hd₂.symm)⟩
  · rintro ⟨r', hr', B, hBrk, huB, hdim⟩
    let bFin := Pi.basisFun F (Fin r'); let g := (LinearMap.toMatrix bFin bU).symm B
    have hgB : LinearMap.toMatrix bFin bU g = B := (LinearMap.toMatrix bFin bU).apply_symm_apply B
    have hgw : Module.finrank F (LinearMap.range g) = r' := by
      rw [← rankWeight_def, ← toMatrix_rank_eq_rankWeight bFin bU g, hgB, hBrk]
    have hg_inj : Function.Injective g := by
      have hrn := LinearMap.finrank_range_add_finrank_ker g; rw [hgw, Module.finrank_fin_fun] at hrn
      have hker0 : Module.finrank F (LinearMap.ker g) = 0 := by omega
      rwa [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot] at hker0
    have hu_rng : u ∉ LinearMap.range g := fun hu_in ↦ by
      have hBcol : B.transpose = B.col := by ext; rfl
      have hmem := Submodule.mem_map_of_mem (f := bU.equivFun.toLinearMap) hu_in
      rw [← colSupp_def, map_equivFun_colSupp bFin bU g, hgB, ← hBcol] at hmem; exact huB hmem
    obtain ⟨_, _, hd₁, hd₂⟩ := matrixPuncture_toMatrix_props bU bV C u bFin hg_inj hu_rng
    rw [hgB] at hd₁ hd₂; exact ⟨LinearMap.range g, hgw.le.trans hr',
      isHelperSpace_iff.mpr ⟨hu_rng, hd₁.symm.trans (hdim.trans hd₂)⟩⟩

/-- Under `LinearMap.toMatrix bU bV`, `IsRankLRC C r` is equivalent to `IsMatrixRankLRC`. -/
theorem isRankLRC_iff_isMatrixRankLRC {μ ν : Type*} [Finite μ] [Fintype ν] [DecidableEq ν]
    (bU : Module.Basis ν F U) (bV : Module.Basis μ F V) (C : RankMetricCode F U V) (r : ℕ) :
    IsRankLRC C r ↔ IsMatrixRankLRC (C.map (LinearMap.toMatrix bU bV).toLinearMap) r := by
  rw [isRankLRC_iff, isMatrixRankLRC_def]; refine ⟨fun h w hw ↦ ?_, fun h u hu ↦ ?_⟩
  · let u := bU.equivFun.symm w; have hrepr : bU.equivFun u = w := bU.equivFun.apply_symm_apply w
    have hu : u ≠ 0 := fun hu0 ↦ hw (by rw [← hrepr, hu0, map_zero])
    exact hrepr ▸ (hasRankLocality_iff_hasMatrixRankLocality bU bV C r u).mp (h u hu)
  · have hrepr0 : (bU.repr u : ν → F) ≠ 0 := fun h0 ↦
      hu (bU.equivFun.injective (h0.trans (map_zero bU.equivFun).symm))
    exact (hasRankLocality_iff_hasMatrixRankLocality bU bV C r u).mpr (h (bU.repr u) hrepr0)
private theorem hasMatrixRankLocality_iff_toLin' {μ ν : Type*} [Finite μ] [Fintype ν]
    [DecidableEq ν] (C : Submodule F (Matrix μ ν F)) (r : ℕ) (u : ν → F) :
    HasMatrixRankLocality C r u ↔ HasRankLocality (C.map Matrix.toLin'.toLinearMap) r u := by
  cases nonempty_fintype μ; classical
  let bU := Pi.basisFun F ν; let bV := Pi.basisFun F μ
  let CH : RankMetricCode F (ν → F) (μ → F) := C.map Matrix.toLin'.toLinearMap
  have hCM : CH.map (LinearMap.toMatrix bU bV).toLinearMap = C := by
    change (C.map Matrix.toLin'.toLinearMap).map LinearMap.toMatrix'.toLinearMap = C; ext M; simp
  have hrepr : (bU.repr u : ν → F) = u := by ext j; simp [bU]
  conv_lhs => rw [← hCM, ← hrepr]
  exact (hasRankLocality_iff_hasMatrixRankLocality bU bV CH r u).symm

/-- Matrix endomorphism characterization of rank locality. -/
theorem hasMatrixRankLocality_iff_exists_mulVec_sum {μ ν : Type*} [Fintype μ] [Fintype ν]
    {C : Submodule F (Matrix μ ν F)} {r : ℕ} {u : ν → F} :
    HasMatrixRankLocality C r u ↔ ∃ (P : Fin r → Matrix μ μ F) (s : Fin r → (ν → F)),
      u ∉ Submodule.span F (Set.range s) ∧ ∀ M ∈ C, M *ᵥ u = ∑ i : Fin r, (P i) *ᵥ (M *ᵥ s i) := by
  classical
  rw [hasMatrixRankLocality_iff_toLin', hasRankLocality_iff_exists_end]; refine ⟨?_, ?_⟩
  · rintro ⟨s, ψ, hu_span, hψ⟩
    refine ⟨fun i ↦ LinearMap.toMatrix' (ψ i), s, hu_span, fun M hM ↦ ?_⟩
    have heq := hψ (Matrix.toLin' M) (Submodule.mem_map_of_mem hM)
    simp only [Matrix.toLin'_apply] at heq; rw [heq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.toLin'_apply (LinearMap.toMatrix' (ψ i)), Matrix.toLin'_toMatrix']
  · rintro ⟨P, s, hu_span, hP⟩; refine ⟨s, fun i ↦ Matrix.toLin' (P i), hu_span, ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    simpa only [LinearEquiv.coe_toLinearMap, Matrix.toLin'_apply] using hP M hM
end MatrixLocality
private def repMatrixLinear (F μ ν : Type*) [Field F] : Matrix μ ν F →ₗ[F] Matrix μ (ν ⊕ ν) F where
  toFun M := matrixAppendCols M M
  map_add' _ _ := by ext i j; rcases j with j | j <;> simp
  map_smul' _ _ := by ext i j; rcases j with j | j <;> simp

/-- Repetition matrix code `{(M | M) | M ∈ F^{μ×ν}} ⊆ F^{μ×(ν⊕ν)}`. -/
def repMatrixCode (F μ ν : Type*) [Field F] : Submodule F (Matrix μ (ν ⊕ ν) F) :=
  LinearMap.range (repMatrixLinear F μ ν)

@[simp]
theorem mem_repMatrixCode_iff {F μ ν : Type*} [Field F] {N : Matrix μ (ν ⊕ ν) F} :
    N ∈ repMatrixCode F μ ν ↔ ∃ M : Matrix μ ν F, matrixAppendCols M M = N := by rfl

/-- The `F`-dimension of `repMatrixCode F μ ν` is `|μ| * |ν|`. -/
theorem finrank_repMatrixCode {F μ ν : Type*} [Field F] [Fintype μ] [Fintype ν] :
    Module.finrank F (repMatrixCode F μ ν) = Fintype.card μ * Fintype.card ν := by
  have hinj : Function.Injective (repMatrixLinear F μ ν) := fun M₁ M₂ h ↦ by
    ext i j; simpa [repMatrixLinear] using congr_fun (congr_fun h i) (Sum.inl j)
  rw [repMatrixCode, LinearMap.finrank_range_of_inj hinj, Module.finrank_matrix,
    Module.finrank_self, mul_one]

/-- Block-column multiplication `(M₁ | M₂) *ᵥ u = M₁ *ᵥ (u ∘ inl) + M₂ *ᵥ (u ∘ inr)`. -/
theorem matrixAppendCols_mulVec {R μ ν₁ ν₂ : Type*} [Semiring R] [Fintype ν₁] [Fintype ν₂]
    (M₁ : Matrix μ ν₁ R) (M₂ : Matrix μ ν₂ R) (u : ν₁ ⊕ ν₂ → R) :
    matrixAppendCols M₁ M₂ *ᵥ u = M₁ *ᵥ (u ∘ Sum.inl) + M₂ *ᵥ (u ∘ Sum.inr) := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- The repetition matrix code `{(M | M) | M ∈ F^{μ×ν}}` is `1`-rank locally recoverable. -/
theorem isMatrixRankLRC_repMatrixCode {F μ ν : Type*} [Field F] [Finite μ] [Fintype ν] :
    IsMatrixRankLRC (repMatrixCode F μ ν) 1 := by
  cases nonempty_fintype μ; classical
  rw [isMatrixRankLRC_def]; intro u hu; rw [hasMatrixRankLocality_iff_exists_mulVec_sum]
  let u₁ : ν → F := u ∘ Sum.inl; let u₂ : ν → F := u ∘ Sum.inr
  by_cases hu₂ : u₂ = 0
  · have hu₁ : u₁ ≠ 0 := fun hu₁ ↦ hu (by
      ext j; rcases j with j | j <;> [exact congr_fun hu₁ j; exact congr_fun hu₂ j])
    refine ⟨fun _ ↦ 1, fun _ ↦ Sum.elim 0 u₁, ?_, fun N hN ↦ ?_⟩
    · rw [Set.range_const, Submodule.mem_span_singleton]; rintro ⟨a, ha⟩
      exact hu₁ (by ext j; simpa [u₁] using (congr_fun ha (Sum.inl j)).symm)
    · rcases mem_repMatrixCode_iff.mp hN with ⟨M, rfl⟩
      rw [Fin.sum_univ_one, Matrix.one_mulVec, matrixAppendCols_mulVec, matrixAppendCols_mulVec]
      change M *ᵥ u₁ + M *ᵥ u₂ = M *ᵥ 0 + M *ᵥ u₁; rw [hu₂, Matrix.mulVec_zero, zero_add, add_zero]
  · refine ⟨fun _ ↦ 1, fun _ ↦ Sum.elim (u₁ + u₂) 0, ?_, fun N hN ↦ ?_⟩
    · rw [Set.range_const, Submodule.mem_span_singleton]; rintro ⟨a, ha⟩
      exact hu₂ (by ext j; simpa [u₂] using (congr_fun ha (Sum.inr j)).symm)
    · rcases mem_repMatrixCode_iff.mp hN with ⟨M, rfl⟩
      rw [Fin.sum_univ_one, Matrix.one_mulVec, matrixAppendCols_mulVec, matrixAppendCols_mulVec]
      change M *ᵥ u₁ + M *ᵥ u₂ = M *ᵥ (u₁ + u₂) + M *ᵥ 0
      rw [Matrix.mulVec_zero, add_zero, Matrix.mulVec_add]
section RankOneAndDualLocality
variable {F U V : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

/-- The adjoint of `φ_ℓ[u]` satisfies `(φ_ℓ[u])†(v) = B_V (bV ℓ) v • u`. -/
theorem homAdjoint_rankOneOp {μ : Type*} {B_U : BilinForm F U} (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (hU : B_U.IsSymm) (bV : Module.Basis μ F V)
    (l : μ) (u : U) (v : V) : homAdjoint B_U B_V (rankOneOp B_U bV l u) v = B_V (bV l) v • u := by
  let g : V →ₗ[F] U := LinearMap.toSpanSingleton F U u ∘ₗ B_V (bV l)
  have hg : g = homAdjoint B_U B_V (rankOneOp B_U bV l u) := eq_homAdjoint_iff.mpr fun x w ↦ by
    simp only [rankOneOp_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, g,
      LinearMap.comp_apply, LinearMap.toSpanSingleton_apply]
    rw [hU.eq x u, mul_comm]
  exact (LinearMap.congr_fun hg v).symm

/-- The row support of `φ_ℓ[u]` equals `span_F {u}`. -/
theorem rowSupp_rankOneOp {μ : Type*} {B_U : BilinForm F U} (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (hU : B_U.IsSymm) (bV : Module.Basis μ F V)
    (l : μ) (u : U) : rowSupp B_U B_V (rankOneOp B_U bV l u) = Submodule.span F {u} := by
  rw [rowSupp_def]; refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩; rw [homAdjoint_rankOneOp B_V hU bV l u v]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  · rw [Submodule.span_singleton_le_iff_mem]
    have hbl := (map_ne_zero_iff B_V.toPerfPair B_V.toPerfPair.injective).mpr (bV.ne_zero l)
    have hv₀ : ∃ v₀ : V, B_V (bV l) v₀ ≠ 0 := by by_contra! h0; exact hbl (LinearMap.ext h0)
    obtain ⟨v₀, hv₀⟩ := hv₀; refine ⟨(B_V (bV l) v₀)⁻¹ • v₀, ?_⟩
    rw [homAdjoint_rankOneOp B_V hU bV l u, map_smul, smul_eq_mul, inv_mul_cancel₀ hv₀, one_smul]

/-- Pairing `f` on the right with `φ_ℓ[u]` under `homBilinForm` yields `B_V (f u) (bV ℓ)`. -/
theorem homBilinForm_rankOneOp_right {μ : Type*} [Finite μ] [DecidableEq μ]
    {B_U : BilinForm F U} {B_V : BilinForm F V} [B_U.IsPerfPair] [B_V.IsPerfPair]
    (hU : B_U.IsSymm) {bV : Module.Basis μ F V} (hbV : IsOrthonormalBasis B_V bV)
    (f : U →ₗ[F] V) (l : μ) (u : U) :
    homBilinForm B_U B_V f (rankOneOp B_U bV l u) = B_V (f u) (bV l) := by
  cases nonempty_fintype μ
  rw [homBilinForm_apply, LinearMap.trace_eq_matrix_trace F bV, Matrix.trace]
  have hdiag : ∀ i : μ, Matrix.diag (LinearMap.toMatrix bV bV
      (f ∘ₗ homAdjoint B_U B_V (rankOneOp B_U bV l u))) i =
      if l = i then B_V (f u) (bV i) else 0 := fun i ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← hbV.apply_right, LinearMap.comp_apply,
      homAdjoint_rankOneOp B_V hU bV l u (bV i), map_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, isOrthonormalBasis_iff.mp hbV l i]; split_ifs <;> simp
  simp_rw [hdiag]; simp

private theorem rankOneOp_smul {μ : Type*} (B_U : BilinForm F U) (bV : Module.Basis μ F V)
    (l : μ) (c : F) (u : U) : rankOneOp B_U bV l (c • u) = c • rankOneOp B_U bV l u := by
  ext x; simp [mul_smul]

private theorem rankOneOp_sum {μ ι : Type*} (B_U : BilinForm F U) (bV : Module.Basis μ F V)
    (l : μ) (s : Finset ι) (g : ι → U) :
    rankOneOp B_U bV l (∑ i ∈ s, g i) = ∑ i ∈ s, rankOneOp B_U bV l (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; ext x; simp [add_smul]

/-- Every `f : U →ₗ[F] V` with `rowSupp B_U B_V f ≤ S` decomposes along any finite basis `bS` of
`S` and finite orthonormal basis `bV` of `V` as `f = ∑ j, φ_j[∑ i, Λ j i • bS i]`. -/
theorem eq_sum_rankOneOp_of_rowSupp_le {μ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype ι]
    {B_U : BilinForm F U} {B_V : BilinForm F V} [B_U.IsPerfPair] [B_V.IsPerfPair]
    (hU : B_U.IsSymm) {bV : Module.Basis μ F V} (hbV : IsOrthonormalBasis B_V bV)
    {S : Submodule F U} (bS : Module.Basis ι F S) {f : U →ₗ[F] V} (hf : rowSupp B_U B_V f ≤ S) :
    ∃ Λ : μ → ι → F, f = ∑ j : μ, rankOneOp B_U bV j (∑ i : ι, Λ j i • (bS i : U)) := by
  let sj : μ → S := fun j ↦ ⟨homAdjoint B_U B_V f (bV j),
    hf (mem_rowSupp_iff.mpr (LinearMap.mem_range_self _ (bV j)))⟩
  refine ⟨fun j i ↦ bS.repr (sj j) i, ?_⟩
  have hsj : ∀ j : μ, (∑ i : ι, bS.repr (sj j) i • (bS i : U)) = homAdjoint B_U B_V f (bV j) :=
    fun j ↦ by simpa only [map_sum, map_smul, Submodule.coe_subtype] using
      congr_arg S.subtype (bS.sum_repr (sj j))
  ext x; simp only [LinearMap.sum_apply, hsj, rankOneOp_apply,
    apply_homAdjoint_left hU hbV.isSymm f _ x, hbV.apply_left]; exact (bV.sum_repr (f x)).symm

/-- Dual rank-one characterization of helper spaces: for symmetric `B_U`, finite orthonormal basis
`bV` of `B_V`, and `u ∉ S`, `IsHelperSpace C u S` holds iff there exist `g : μ → (U →ₗ[F] V)` with
`rowSupp(g ℓ) ≤ S` and `φ_ℓ[u] + g ℓ ∈ C^⊥` for every `ℓ : μ`. -/
theorem isHelperSpace_iff_exists_dual {μ : Type*} [Finite μ] [DecidableEq μ]
    {B_U : BilinForm F U} {B_V : BilinForm F V} [B_U.IsPerfPair] [B_V.IsPerfPair]
    (hU : B_U.IsSymm) (bV : Module.Basis μ F V) (hbV : IsOrthonormalBasis B_V bV)
    {C : RankMetricCode F U V} {u : U} {S : Submodule F U} (huS : u ∉ S) :
    IsHelperSpace C u S ↔ ∃ g : μ → (U →ₗ[F] V), (∀ l : μ, rowSupp B_U B_V (g l) ≤ S) ∧
      ∀ l : μ, rankOneOp B_U bV l u + g l ∈ dualRankCode B_U B_V C := by
  cases nonempty_fintype μ
  have : IsReflexive F U := Module.IsReflexive.of_isPerfPair B_U
  have : FiniteDimensional F V := Module.Finite.of_basis bV
  have hsymm_hom := isSymm_homBilinForm hU hbV.isSymm; let bS := Module.finBasis F S
  rw [isHelperSpace_iff_exists_end_of_basis huS bS]
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ?_, fun ⟨g, hgS, hg_dual⟩ ↦ ?_⟩
  · let g : μ → (U →ₗ[F] V) := fun l ↦
      - ∑ i : Fin (Module.finrank F S), homAdjoint B_V B_V (ψ i) ∘ₗ rankOneOp B_U bV l (bS i : U)
    refine ⟨g, fun l ↦ ?_, fun l ↦ ?_⟩
    · rw [rowSupp_def, map_neg, LinearMap.range_neg, map_sum]; rintro _ ⟨v, rfl⟩
      rw [LinearMap.sum_apply]; refine Submodule.sum_mem S fun i _ ↦ ?_
      have hle : rowSupp B_U B_V (homAdjoint B_V B_V (ψ i) ∘ₗ rankOneOp B_U bV l (bS i : U)) ≤ S :=
        (rowSupp_comp_le B_U B_V B_V (homAdjoint B_V B_V (ψ i)) _).trans
          (by rw [rowSupp_rankOneOp B_V hU bV l (bS i : U), Submodule.span_singleton_le_iff_mem]
              exact (bS i).2)
      exact hle (mem_rowSupp_iff.mpr (LinearMap.mem_range_self _ v))
    · rw [dualRankCode_def, mem_orthCompl_iff]; intro f hfC
      rw [hsymm_hom.eq, map_add, homBilinForm_rankOneOp_right hU hbV f l u]
      have hg_eval : homBilinForm B_U B_V f (g l) = - B_V (f u) (bV l) := by
        dsimp only [g]; rw [map_neg, map_sum, hψ f hfC, map_sum, LinearMap.sum_apply]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [homBilinForm_apply,
          homAdjoint_comp B_U B_V B_V (homAdjoint B_V B_V (ψ i)) (rankOneOp B_U bV l (bS i : U)),
          homAdjoint_homAdjoint hbV.isSymm hbV.isSymm (ψ i), ← LinearMap.comp_assoc,
          LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, ← homBilinForm_apply,
          homBilinForm_rankOneOp_right hU hbV (ψ i ∘ₗ f) l (bS i : U), LinearMap.comp_apply]
      rw [hg_eval, add_neg_cancel]
  · choose Λ hΛ using fun l ↦ eq_sum_rankOneOp_of_rowSupp_le hU hbV bS (hgS l)
    let ψ : Fin (Module.finrank F S) → Module.End F V := fun i ↦
      ∑ l : μ, LinearMap.toSpanSingleton F V (bV l) ∘ₗ ∑ j : μ, (- Λ l j i) • B_V.flip (bV j)
    refine ⟨ψ, fun f hfC ↦ ?_⟩
    have horth : ∀ l : μ, B_V (f u) (bV l) =
        ∑ i, ∑ j : μ, (- Λ l j i) * B_V (f (bS i)) (bV j) := fun l ↦ by
      have hd := hg_dual l; rw [dualRankCode_def, mem_orthCompl_iff] at hd; specialize hd f hfC
      rw [hsymm_hom.eq, map_add, homBilinForm_rankOneOp_right hU hbV f l u, hΛ l] at hd
      have hg_val : homBilinForm B_U B_V f
          (∑ j : μ, rankOneOp B_U bV j (∑ i, Λ l j i • (bS i : U))) =
          ∑ i, ∑ j : μ, Λ l j i * B_V (f (bS i)) (bV j) := by
        simp_rw [rankOneOp_sum, rankOneOp_smul]; rw [map_sum]
        simp_rw [map_sum, map_smul, smul_eq_mul, homBilinForm_rankOneOp_right hU hbV]
        exact Finset.sum_comm
      rw [hg_val] at hd; rw [eq_neg_of_add_eq_zero_left hd, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    conv_lhs => rw [← bV.sum_repr (f u)]
    simp_rw [← hbV.apply_right (f u), horth]
    have hdist : ∀ l : μ, (∑ i, ∑ j : μ, (- Λ l j i) * B_V (f (bS i)) (bV j)) • bV l =
        ∑ i, (∑ j : μ, (- Λ l j i) * B_V (f (bS i)) (bV j)) • bV l := fun _ ↦ Finset.sum_smul
    simp_rw [hdist]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      LinearMap.BilinForm.flip_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Matrix `E_ℓ(u) ∈ F^{μ×ν}` whose `ℓ`-th row is `u` and all other rows are `0`. -/
def matrixRowSingle {μ ν : Type*} [DecidableEq μ] [Zero F] (l : μ) (u : ν → F) : Matrix μ ν F :=
  Matrix.of fun i j ↦ if i = l then u j else 0

@[simp]
theorem matrixRowSingle_apply {μ ν : Type*} [DecidableEq μ] (l : μ) (u : ν → F) (i : μ) (j : ν) :
    matrixRowSingle l u i j = if i = l then u j else 0 := by rfl

/-- Matrix dual characterization of rank locality: `u ∈ F^ν` has matrix rank locality `r` in
`C ⊆ F^{μ×ν}` iff there exist `G : μ → Matrix μ ν F` whose joint row space has dimension `≤ r`,
excludes `u`, and satisfies `E_ℓ(u) + G ℓ ∈ matrixDualCode C` for all `ℓ : μ`. -/
theorem hasMatrixRankLocality_iff_exists_matrixDualCode {μ ν : Type*} [Fintype μ] [Fintype ν]
    [DecidableEq μ] {C : Submodule F (Matrix μ ν F)} {r : ℕ} {u : ν → F} :
    HasMatrixRankLocality C r u ↔ ∃ G : μ → Matrix μ ν F,
      Module.finrank F (⨆ l : μ, Submodule.span F (Set.range (G l).row) : Submodule F (ν → F)) ≤ r ∧
      u ∉ (⨆ l : μ, Submodule.span F (Set.range (G l).row) : Submodule F (ν → F)) ∧
      ∀ l : μ, matrixRowSingle l u + G l ∈ matrixDualCode C := by
  classical
  let bU := Pi.basisFun F ν; let bV := Pi.basisFun F μ
  let BU := bU.orthonormalBilinForm; let BV := bV.orthonormalBilinForm
  have := isPerfPair_orthonormalBilinForm bU
  have := isPerfPair_orthonormalBilinForm bV
  have hbU := isOrthonormalBasis_orthonormalBilinForm bU
  have hbV := isOrthonormalBasis_orthonormalBilinForm bV
  have hU_symm : BU.IsSymm := ⟨fun u w ↦ bU.isSymm_orthonormalBilinForm.eq u w⟩
  let CH : RankMetricCode F (ν → F) (μ → F) := C.map Matrix.toLin'.toLinearMap
  have hCM : CH.map (LinearMap.toMatrix bU bV).toLinearMap = C := by
    change (C.map Matrix.toLin'.toLinearMap).map LinearMap.toMatrix'.toLinearMap = C; ext M; simp
  have hequivU : bU.equivFun.toLinearMap = LinearMap.id := by ext v j; simp [bU]
  have htoMat_rankOne : ∀ l : μ, LinearMap.toMatrix bU bV (rankOneOp BU bV l u) =
      matrixRowSingle l u := fun l ↦ by
    ext i j; simp [rankOneOp_apply, BU, bU, bV, Module.Basis.orthonormalBilinForm_apply,
      Module.Basis.coord_apply, Pi.single_apply, eq_comm]
  have hrowSupp : ∀ M : Matrix μ ν F,
      rowSupp BU BV (Matrix.toLin' M) = Submodule.span F (Set.range M.row) := fun M ↦ by
    have hm := map_equivFun_rowSupp hbU hbV (Matrix.toLin' M)
    rwa [hequivU, Submodule.map_id, show LinearMap.toMatrix bU bV = LinearMap.toMatrix' from rfl,
      LinearMap.toMatrix'_toLin'] at hm
  have hdual_eq : (dualRankCode BU BV CH).map (LinearMap.toMatrix bU bV).toLinearMap =
      matrixDualCode C := by rw [map_toMatrix_dualRankCode hbU hbV CH, hCM]
  rw [hasMatrixRankLocality_iff_toLin', hasRankLocality_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨S, hr, hS⟩; have huS := (isHelperSpace_iff.mp hS).1
    obtain ⟨g, hgS, hg_dual⟩ := (isHelperSpace_iff_exists_dual hU_symm bV hbV huS).mp hS
    let G : μ → Matrix μ ν F := fun l ↦ LinearMap.toMatrix' (g l)
    have hGS : (⨆ l : μ, Submodule.span F (Set.range (G l).row) : Submodule F (ν → F)) ≤ S :=
      iSup_le fun l ↦ by rw [← hrowSupp (G l), Matrix.toLin'_toMatrix']; exact hgS l
    refine ⟨G, (Submodule.finrank_mono hGS).trans hr, fun hu_in ↦ huS (hGS hu_in), fun l ↦ ?_⟩
    rw [← hdual_eq, Submodule.mem_map]; exact ⟨rankOneOp BU bV l u + g l, hg_dual l, by
      rw [map_add, LinearEquiv.coe_toLinearMap, htoMat_rankOne]; rfl⟩
  · rintro ⟨G, hr, huG, hG_dual⟩
    set S : Submodule F (ν → F) := ⨆ l : μ, Submodule.span F (Set.range (G l).row)
    refine ⟨S, hr, (isHelperSpace_iff_exists_dual hU_symm bV hbV huG).mpr
      ⟨fun l ↦ Matrix.toLin' (G l), fun l ↦ ?_, fun l ↦ ?_⟩⟩
    · rw [hrowSupp]; exact le_iSup (fun k ↦ Submodule.span F (Set.range (G k).row)) l
    · have hmem : matrixRowSingle l u + G l ∈
          (dualRankCode BU BV CH).map (LinearMap.toMatrix bU bV).toLinearMap :=
        hdual_eq.symm ▸ hG_dual l
      rw [Submodule.mem_map] at hmem; rcases hmem with ⟨h, hh_dual, hh_mat⟩
      have heq : h = rankOneOp BU bV l u + Matrix.toLin' (G l) :=
        (LinearMap.toMatrix bU bV).injective (by
          rw [LinearEquiv.coe_toLinearMap] at hh_mat
          rw [hh_mat, map_add, htoMat_rankOne,
            show LinearMap.toMatrix bU bV (Matrix.toLin' (G l)) = G l from
              LinearMap.toMatrix'_toLin' (G l)])
      exact heq ▸ hh_dual
end RankOneAndDualLocality

section Constructions
variable {F U V U₁ V₁ U₂ V₂ : Type*} [Field F] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V] [AddCommGroup U₁] [Module F U₁] [AddCommGroup V₁] [Module F V₁]
  [AddCommGroup U₂] [Module F U₂] [AddCommGroup V₂] [Module F V₂]

/-- Subcode monotonicity of helper spaces. -/
theorem IsHelperSpace.of_le [FiniteDimensional F U] [FiniteDimensional F V]
    {C C' : RankMetricCode F U V} (h : C' ≤ C) {u : U} {S : Submodule F U}
    (hS : IsHelperSpace C u S) : IsHelperSpace C' u S := by
  rw [isHelperSpace_iff_eq_zero_of_domRestrict_eq_zero] at hS ⊢
  exact ⟨hS.1, fun f hfC' hf0 ↦ hS.2 f (h hfC') hf0⟩

/-- Subcode monotonicity of `HasRankLocality`. -/
theorem HasRankLocality.of_le [FiniteDimensional F U] [FiniteDimensional F V]
    {C C' : RankMetricCode F U V} (h : C' ≤ C) {r : ℕ} {u : U} (hu : HasRankLocality C r u) :
    HasRankLocality C' r u :=
  let ⟨S, hr, hS⟩ := hasRankLocality_iff.mp hu; hasRankLocality_iff.mpr ⟨S, hr, hS.of_le h⟩

/-- Subcode monotonicity of `IsRankLRC`. -/
theorem IsRankLRC.of_le [FiniteDimensional F U] [FiniteDimensional F V]
    {C C' : RankMetricCode F U V} (h : C' ≤ C) {r : ℕ} (hC : IsRankLRC C r) : IsRankLRC C' r :=
  isRankLRC_iff.mpr fun u hu ↦ (isRankLRC_iff.mp hC u hu).of_le h

/-- Intersection closure of `IsRankLRC`. -/
theorem IsRankLRC.inf [FiniteDimensional F U] [FiniteDimensional F V]
    {C C' : RankMetricCode F U V} {r : ℕ} (hC : IsRankLRC C r) : IsRankLRC (C ⊓ C') r :=
  hC.of_le inf_le_left

/-- The matrix of `homDirectSum f₁ f₂` in product bases is `fromBlocks M₁ 0 0 M₂`. -/
theorem toMatrix_homDirectSum {μ₁ ν₁ μ₂ ν₂ : Type*} [Finite μ₁] [Finite μ₂] [Fintype ν₁]
    [Fintype ν₂] [DecidableEq ν₁] [DecidableEq ν₂] (bU₁ : Module.Basis ν₁ F U₁)
    (bV₁ : Module.Basis μ₁ F V₁) (bU₂ : Module.Basis ν₂ F U₂) (bV₂ : Module.Basis μ₂ F V₂)
    (f₁ : U₁ →ₗ[F] V₁) (f₂ : U₂ →ₗ[F] V₂) :
    LinearMap.toMatrix (bU₁.prod bU₂) (bV₁.prod bV₂) (homDirectSum f₁ f₂) =
      Matrix.fromBlocks (LinearMap.toMatrix bU₁ bV₁ f₁) 0 0 (LinearMap.toMatrix bU₂ bV₂ f₂) := by
  ext i j; rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂ <;>
    simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply]

/-- The matrix of `homPairing f₁ f₂` stacks the matrices of `f₁` and `f₂` vertically. -/
theorem toMatrix_homPairing {ν μ₁ μ₂ : Type*} [Finite μ₁] [Finite μ₂] [Fintype ν] [DecidableEq ν]
    (bU : Module.Basis ν F U) (bV₁ : Module.Basis μ₁ F V₁) (bV₂ : Module.Basis μ₂ F V₂)
    (f₁ : U →ₗ[F] V₁) (f₂ : U →ₗ[F] V₂) : LinearMap.toMatrix bU (bV₁.prod bV₂) (homPairing f₁ f₂) =
      (matrixAppendCols (LinearMap.toMatrix bU bV₁ f₁)ᵀ (LinearMap.toMatrix bU bV₂ f₂)ᵀ)ᵀ := by
  ext i j; rcases i with i₁ | i₂ <;> simp [LinearMap.toMatrix_apply]

/-- The matrix of `homCopairing f₁ f₂` concatenates the matrices of `f₁` and `f₂` horizontally. -/
theorem toMatrix_homCopairing {ν₁ ν₂ μ : Type*} [Finite μ] [Fintype ν₁] [Fintype ν₂]
    [DecidableEq ν₁] [DecidableEq ν₂] (bU₁ : Module.Basis ν₁ F U₁) (bU₂ : Module.Basis ν₂ F U₂)
    (bV : Module.Basis μ F V) (f₁ : U₁ →ₗ[F] V) (f₂ : U₂ →ₗ[F] V) :
    LinearMap.toMatrix (bU₁.prod bU₂) bV (homCopairing f₁ f₂) =
      matrixAppendCols (LinearMap.toMatrix bU₁ bV f₁) (LinearMap.toMatrix bU₂ bV f₂) := by
  ext i j; rcases j with j₁ | j₂ <;> simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply]

private theorem exists_end_recovery_le [FiniteDimensional F U] [FiniteDimensional F V]
    {C : RankMetricCode F U V} {r₀ r : ℕ} (hr : r₀ ≤ r) (hC : IsRankLRC C r₀) (u : U) :
    ∃ (s : Fin r → U) (ψ : Fin r → Module.End F V),
      (u ≠ 0 → u ∉ Submodule.span F (Set.range s)) ∧ ∀ f ∈ C, f u = ∑ i : Fin r, ψ i (f (s i)) := by
  by_cases hu : u = 0
  · subst hu; exact ⟨0, 0, fun h ↦ (h rfl).elim, fun f _ ↦ by simp⟩
  · rcases hasRankLocality_iff.mp (isRankLRC_iff.mp hC u hu) with ⟨S, hS, hhelp⟩
    obtain ⟨s, ψ, hu_span, hψ⟩ :=
      hasRankLocality_iff_exists_end.mp (hasRankLocality_iff.mpr ⟨S, hS.trans hr, hhelp⟩)
    exact ⟨s, ψ, fun _ ↦ hu_span, hψ⟩
private theorem exists_subspace_recovery [FiniteDimensional F U] [FiniteDimensional F V]
    {C : RankMetricCode F U V} {r : ℕ} (hC : IsRankLRC C r) (u : U) :
    ∃ S : Submodule F U, Module.finrank F S ≤ r ∧ (u ≠ 0 → u ∉ S) ∧
      ∀ f ∈ C, f.domRestrict S = 0 → f u = 0 := by
  by_cases hu : u = 0
  · subst hu; exact ⟨⊥, by simp, fun h ↦ (h rfl).elim, fun f _ _ ↦ map_zero f⟩
  · rcases hasRankLocality_iff.mp (isRankLRC_iff.mp hC u hu) with ⟨S, hr, hS⟩
    rcases isHelperSpace_iff_eq_zero_of_domRestrict_eq_zero.mp hS with ⟨hwS, hzero⟩
    exact ⟨S, hr, fun _ ↦ hwS, hzero⟩

/-- If `C₁` is an `r₁`-rank LRC and `C₂` is an `r₂`-rank LRC, then `codeDirectSum C₁ C₂` is a
`max r₁ r₂`-rank LRC. -/
theorem isRankLRC_codeDirectSum [FiniteDimensional F U₁] [FiniteDimensional F V₁]
    [FiniteDimensional F U₂] [FiniteDimensional F V₂] {C₁ : RankMetricCode F U₁ V₁}
    {C₂ : RankMetricCode F U₂ V₂} {r₁ r₂ : ℕ} (h₁ : IsRankLRC C₁ r₁) (h₂ : IsRankLRC C₂ r₂) :
    IsRankLRC (codeDirectSum C₁ C₂) (max r₁ r₂) := by
  rw [isRankLRC_iff]; rintro ⟨u₁, u₂⟩ hu
  obtain ⟨s₁, ψ₁, hu₁_span, hψ₁⟩ := exists_end_recovery_le (le_max_left r₁ r₂) h₁ u₁
  obtain ⟨s₂, ψ₂, hu₂_span, hψ₂⟩ := exists_end_recovery_le (le_max_right r₁ r₂) h₂ u₂
  rw [hasRankLocality_iff_exists_end]
  refine ⟨fun i ↦ (s₁ i, s₂ i), fun i ↦ LinearMap.prodMap (ψ₁ i) (ψ₂ i), ?_, ?_⟩
  · intro hmem; have h12 : u₁ ≠ 0 ∨ u₂ ≠ 0 := by by_contra! h0; exact hu (Prod.ext h0.1 h0.2)
    rcases h12 with hu₁ | hu₂
    · apply hu₁_span hu₁; have hmap := Submodule.mem_map_of_mem (f := LinearMap.fst F U₁ U₂) hmem
      rwa [Submodule.map_span, ← Set.range_comp] at hmap
    · apply hu₂_span hu₂; have hmap := Submodule.mem_map_of_mem (f := LinearMap.snd F U₁ U₂) hmem
      rwa [Submodule.map_span, ← Set.range_comp] at hmap
  · intro f hf; rcases mem_codeDirectSum_iff.mp hf with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    apply Prod.ext <;> simp [homDirectSum_apply, LinearMap.prodMap_apply, Prod.fst_sum,
      Prod.snd_sum, hψ₁ f₁ hf₁, hψ₂ f₂ hf₂]

/-- If `C₁` is an `r₁`-rank LRC and `C₂` is an `r₂`-rank LRC sharing codomain `V`, then
`codeCopairing C₁ C₂` is an `(r₁ + r₂)`-rank LRC. -/
theorem isRankLRC_codeCopairing [FiniteDimensional F U₁] [FiniteDimensional F U₂]
    [FiniteDimensional F V] {C₁ : RankMetricCode F U₁ V} {C₂ : RankMetricCode F U₂ V} {r₁ r₂ : ℕ}
    (h₁ : IsRankLRC C₁ r₁) (h₂ : IsRankLRC C₂ r₂) : IsRankLRC (codeCopairing C₁ C₂) (r₁ + r₂) := by
  classical
  rw [isRankLRC_iff]; rintro ⟨u₁, u₂⟩ hu
  obtain ⟨S₁, hr₁, hu₁S₁, hzero₁⟩ := exists_subspace_recovery h₁ u₁
  obtain ⟨S₂, hr₂, hu₂S₂, hzero₂⟩ := exists_subspace_recovery h₂ u₂
  refine hasRankLocality_iff.mpr ⟨S₁.prod S₂, ?_,
    isHelperSpace_iff_eq_zero_of_domRestrict_eq_zero.mpr ⟨?_, ?_⟩⟩
  · rw [(Submodule.prodEquiv S₁ S₂).finrank_eq, Module.finrank_prod]; exact Nat.add_le_add hr₁ hr₂
  · rintro ⟨hu₁_in, hu₂_in⟩; exact hu (Prod.ext (by_contra fun hne ↦ hu₁S₁ hne hu₁_in)
      (by_contra fun hne ↦ hu₂S₂ hne hu₂_in))
  · intro f hf hf0; rcases mem_codeCopairing_iff.mp hf with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    have hf₁0 : f₁.domRestrict S₁ = 0 := by
      ext ⟨x₁, hx₁⟩; simpa [homCopairing_apply] using
        LinearMap.congr_fun hf0 ⟨(x₁, 0), ⟨hx₁, S₂.zero_mem⟩⟩
    have hf₂0 : f₂.domRestrict S₂ = 0 := by
      ext ⟨x₂, hx₂⟩; simpa [homCopairing_apply] using
        LinearMap.congr_fun hf0 ⟨(0, x₂), ⟨S₁.zero_mem, hx₂⟩⟩
    rw [homCopairing_apply, hzero₁ f₁ hf₁ hf₁0, hzero₂ f₂ hf₂ hf₂0, add_zero]

/-- If `S₁` is a helper space for `u` in `C₁`, `S₂` is a helper space for `u` in `C₂`, and
`u ∉ S₁ ⊔ S₂`, then `S₁ ⊔ S₂` is a helper space for `u` in `codePairing C₁ C₂`. -/
theorem isHelperSpace_codePairing_sup [FiniteDimensional F U] [FiniteDimensional F V₁]
    [FiniteDimensional F V₂] {C₁ : RankMetricCode F U V₁} {C₂ : RankMetricCode F U V₂} {u : U}
    {S₁ S₂ : Submodule F U} (h₁ : IsHelperSpace C₁ u S₁) (h₂ : IsHelperSpace C₂ u S₂)
    (hu : u ∉ S₁ ⊔ S₂) : IsHelperSpace (codePairing C₁ C₂) u (S₁ ⊔ S₂) := by
  rw [isHelperSpace_iff_eq_zero_of_domRestrict_eq_zero] at h₁ h₂ ⊢
  refine ⟨hu, fun f hf hf0 ↦ ?_⟩; rcases mem_codePairing_iff.mp hf with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
  have hf₁0 : f₁.domRestrict S₁ = 0 := by
    ext ⟨x, hx⟩; simpa [homPairing_apply] using
      congr_arg Prod.fst (LinearMap.congr_fun hf0 ⟨x, Submodule.mem_sup_left hx⟩)
  have hf₂0 : f₂.domRestrict S₂ = 0 := by
    ext ⟨x, hx⟩; simpa [homPairing_apply] using
      congr_arg Prod.snd (LinearMap.congr_fun hf0 ⟨x, Submodule.mem_sup_right hx⟩)
  rw [homPairing_apply, h₁.2 f₁ hf₁ hf₁0, h₂.2 f₂ hf₂ hf₂0]; rfl

/-- If `C` is an `r`-rank LRC, then its self-pairing `codePairing C C` is also an `r`-rank LRC. -/
theorem isRankLRC_codePairing_self [FiniteDimensional F U] [FiniteDimensional F V]
    {C : RankMetricCode F U V} {r : ℕ} (hC : IsRankLRC C r) : IsRankLRC (codePairing C C) r := by
  rw [isRankLRC_iff]; intro u hu
  rcases hasRankLocality_iff.mp (isRankLRC_iff.mp hC u hu) with ⟨S, hr, hS⟩
  have huS : u ∉ S ⊔ S := by rw [sup_idem]; exact (isHelperSpace_iff.mp hS).1
  have hpair := isHelperSpace_codePairing_sup (V₁ := V) (V₂ := V) hS hS huS
  rw [sup_idem] at hpair; exact hasRankLocality_iff.mpr ⟨S, hr, hpair⟩
end Constructions
end Papers.arxiv_2607_24295
