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

public import Papers.arxiv_2607_24295.Preliminaries
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Rank Puncturing and Shortening of Rank-Metric Codes

Coordinate-free puncturing and shortening of homomorphism rank-metric codes, compatibility with
matrix and extension-field vector representations, support and minimum-distance bounds, Neri's
puncturing characterization of minimum rank distance, and trace-duality between puncturing and
shortening, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.24295».areLeftRightEquivalent_rankPuncture_subspacePuncture`,
  `Papers.«arxiv-2607.24295».finrank_rankPuncture_eq_finrank_subspacePuncture`,
  `Papers.«arxiv-2607.24295».minRankDist_rankPuncture_eq_minRankDist_subspacePuncture`:
  equivalence between puncturing along an injective map `g` and canonical subspace puncturing on
  `im(g)`.
* `Papers.«arxiv-2607.24295».map_toMatrix_rankPuncture`,
  `Papers.«arxiv-2607.24295».map_toMatrix_rankShorten`:
  compatibility of `LinearMap.toMatrix` with `rankPuncture`/`matrixPuncture` and
  `rankShorten`/`matrixShorten`.
* `Papers.«arxiv-2607.24295».codeColSupp_rankPuncture_le`,
  `Papers.«arxiv-2607.24295».codeRowSupp_rankPuncture_le`,
  `Papers.«arxiv-2607.24295».minRankDist_rankPuncture_le`,
  `Papers.«arxiv-2607.24295».minRankDist_rankPuncture_bounds`,
  `Papers.«arxiv-2607.24295».finrank_rankPuncture_add_finrank_rankShorten`,
  `Papers.«arxiv-2607.24295».minRankDist_le_minRankDist_rankShorten`:
  support inclusions, minimum distance bounds, and dimension complementary formula for puncturing
  and shortening.
* `Papers.«arxiv-2607.24295».prop_equiv_neri`,
  `Papers.«arxiv-2607.24295».prop_equiv_neri_subspace`:
  characterization of `d ≤ minRankDist C` via dimension preservation under puncturing.
* `Papers.«arxiv-2607.24295».prop_dual_short_punt`:
  duality identity `π_g(C)^⊥ = Short(C^⊥, g̃, S̃')` relating duals of punctured codes and
  shortened dual codes.
* `Papers.«arxiv-2607.24295».vecToMatrix_vecMatrixMul`,
  `Papers.«arxiv-2607.24295».vecCodeToMatrixCode_vecMatrixPuncture`,
  `Papers.«arxiv-2607.24295».vecCodeToMatrixCode_vecMatrixShorten`:
  commutation of matrix expansion `Γ` with vector puncturing and shortening.

## Source correspondence

* `arXiv:2607.24295v1`, `paper.tex` Section 3 (`\label{rmk:equivalent_puncturings}`,
  `\label{rmk: punctShort_comparaisons}`, `\label{lem:prop_punct}`, `\label{prop:equiv_neri}`,
  `\label{prop:dual_short_punt}`, `\label{lem: dim passage gamma poiconne}`).
-/

public section

namespace Papers.arxiv_2607_24295

open LinearMap (BilinForm)
open Module Matrix TauCeti

/-! ### Basic properties and Remark 3.3: Equivalence with canonical subspace puncturing -/

section EquivalenceAndMatrices

variable {F S T U V : Type*} [Field F]
  [AddCommGroup S] [Module F S]
  [AddCommGroup T] [Module F T]
  [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V]

@[simp] theorem rankPuncture_bot (g : S →ₗ[F] U) :
    rankPuncture g (⊥ : RankMetricCode F U V) = ⊥ := by
  rw [rankPuncture_def, Submodule.map_bot]

@[simp] theorem subspacePuncture_bot (W : Submodule F U) :
    subspacePuncture W (⊥ : RankMetricCode F U V) = ⊥ := by
  rw [subspacePuncture_def, rankPuncture_bot]

theorem punctureHom_comp (g : S →ₗ[F] U) (h : T →ₗ[F] S) :
    punctureHom (V := V) (g ∘ₗ h) = punctureHom h ∘ₗ punctureHom g := by
  ext f t; simp

theorem rankPuncture_comp (g : S →ₗ[F] U) (h : T →ₗ[F] S) (C : RankMetricCode F U V) :
    rankPuncture (g ∘ₗ h) C = rankPuncture h (rankPuncture g C) := by
  rw [rankPuncture_def, rankPuncture_def, rankPuncture_def, punctureHom_comp, Submodule.map_comp]

theorem finrank_rankPuncture_le (g : S →ₗ[F] U) (C : RankMetricCode F U V)
    [FiniteDimensional F C] :
    Module.finrank F (rankPuncture g C) ≤ Module.finrank F C := by
  rw [rankPuncture_def]; exact Submodule.finrank_map_le (punctureHom g) C

theorem finrank_subspacePuncture_le (W : Submodule F U) (C : RankMetricCode F U V)
    [FiniteDimensional F C] :
    Module.finrank F (subspacePuncture W C) ≤ Module.finrank F C := by
  rw [subspacePuncture_def]; exact finrank_rankPuncture_le W.subtype C

theorem finrank_subspacePuncture_mono {W₁ W₂ : Submodule F U} (h : W₁ ≤ W₂)
    (C : RankMetricCode F U V) [FiniteDimensional F C] :
    Module.finrank F (subspacePuncture W₁ C) ≤ Module.finrank F (subspacePuncture W₂ C) := by
  have hsub : W₁.subtype = W₂.subtype ∘ₗ Submodule.inclusion h := by ext x; rfl
  have : FiniteDimensional F (rankPuncture W₂.subtype C) := by
    rw [rankPuncture_def]; infer_instance
  rw [subspacePuncture_def, subspacePuncture_def, hsub, rankPuncture_comp]
  exact finrank_rankPuncture_le (Submodule.inclusion h) (rankPuncture W₂.subtype C)

/-- Puncturing `C` along `(⊤ : Submodule F U)` is left-right equivalent to `C`. -/
theorem areLeftRightEquivalent_subspacePuncture_top (C : RankMetricCode F U V) :
    AreLeftRightEquivalent C (subspacePuncture (⊤ : Submodule F U) C) := by
  rw [areLeftRightEquivalent_def]
  refine ⟨Submodule.topEquiv, LinearEquiv.refl F V, ?_⟩
  rw [subspacePuncture_def, rankPuncture_def]; congr 1; ext f x; simp

@[simp] theorem finrank_subspacePuncture_top (C : RankMetricCode F U V) :
    Module.finrank F (subspacePuncture (⊤ : Submodule F U) C) = Module.finrank F C := by
  let e : (U →ₗ[F] V) ≃ₗ[F] ((⊤ : Submodule F U) →ₗ[F] V) :=
    LinearEquiv.arrowCongr Submodule.topEquiv.symm (LinearEquiv.refl F V)
  have hmap : subspacePuncture (⊤ : Submodule F U) C = C.map e.toLinearMap := by
    rw [subspacePuncture_def, rankPuncture_def]; congr 1; ext f x; simp [e]
  rw [hmap, e.finrank_map_eq]

/-- For an injective linear map `g : S →ₗ[F] U`, `rankPuncture g C` is left-right equivalent to
the canonical subspace puncturing `subspacePuncture (LinearMap.range g) C`. -/
theorem areLeftRightEquivalent_rankPuncture_subspacePuncture {g : S →ₗ[F] U}
    (hg : Function.Injective g) (C : RankMetricCode F U V) :
    AreLeftRightEquivalent (rankPuncture g C) (subspacePuncture (LinearMap.range g) C) := by
  rw [areLeftRightEquivalent_def]
  let ψ : S ≃ₗ[F] LinearMap.range g := LinearEquiv.ofInjective g hg
  refine ⟨ψ.symm, LinearEquiv.refl F V, ?_⟩
  rw [rankPuncture_def, subspacePuncture_def, rankPuncture_def, ← Submodule.map_comp]
  congr 1; ext f x; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.arrowCongr_apply, LinearEquiv.refl_apply, punctureHom_apply, Submodule.coe_subtype]
  exact congr_arg f (congr_arg Subtype.val (ψ.apply_symm_apply x))

/-- For an injective map `g : S →ₗ[F] U`, `rankPuncture g C` and
`subspacePuncture (LinearMap.range g) C` are equivalent rank-metric codes. -/
theorem areEquivalentRankCodes_rankPuncture_subspacePuncture {g : S →ₗ[F] U}
    (hg : Function.Injective g) (C : RankMetricCode F U V) :
    AreEquivalentRankCodes (rankPuncture g C) (subspacePuncture (LinearMap.range g) C) :=
  (areLeftRightEquivalent_rankPuncture_subspacePuncture hg C).areEquivalentRankCodes

/-- Puncturing along an injective map `g` has the same `F`-dimension as canonical subspace
puncturing along `im(g)`. -/
theorem finrank_rankPuncture_eq_finrank_subspacePuncture {g : S →ₗ[F] U}
    (hg : Function.Injective g) (C : RankMetricCode F U V) :
    Module.finrank F (rankPuncture g C) =
      Module.finrank F (subspacePuncture (LinearMap.range g) C) := by
  let ψ : S ≃ₗ[F] LinearMap.range g := LinearEquiv.ofInjective g hg
  let e : (S →ₗ[F] V) ≃ₗ[F] (LinearMap.range g →ₗ[F] V) :=
    LinearEquiv.arrowCongr ψ (LinearEquiv.refl F V)
  have hmap : (rankPuncture g C).map e.toLinearMap = subspacePuncture (LinearMap.range g) C := by
    rw [rankPuncture_def, subspacePuncture_def, rankPuncture_def, ← Submodule.map_comp]
    congr 1; ext f x; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.arrowCongr_apply, LinearEquiv.refl_apply, punctureHom_apply,
      Submodule.coe_subtype, e]
    exact congr_arg f (congr_arg Subtype.val (ψ.apply_symm_apply x))
  rw [← hmap, e.finrank_map_eq]

/-- Puncturing along an injective map `g` has the same minimum rank distance as canonical subspace
puncturing along `im(g)`. -/
theorem minRankDist_rankPuncture_eq_minRankDist_subspacePuncture [FiniteDimensional F S]
    {g : S →ₗ[F] U} (hg : Function.Injective g) (C : RankMetricCode F U V) :
    minRankDist (rankPuncture g C) = minRankDist (subspacePuncture (LinearMap.range g) C) :=
  (areEquivalentRankCodes_rankPuncture_subspacePuncture hg C).minRankDist_eq

/-! ### Remark 3.5: Compatibility with matrix puncturing and shortening -/

/-- Matrix representation of `punctureHom g f` is right-multiplication by the matrix of `g`. -/
theorem toMatrix_punctureHom {μ ν σ : Type*} [Finite μ] [Fintype ν] [Fintype σ]
    [DecidableEq ν] [DecidableEq σ]
    (bS : Module.Basis σ F S) (bU : Module.Basis ν F U) (bV : Module.Basis μ F V)
    (g : S →ₗ[F] U) (f : U →ₗ[F] V) :
    LinearMap.toMatrix bS bV (punctureHom g f) =
      matrixRightMul (LinearMap.toMatrix bS bU g) (LinearMap.toMatrix bU bV f) := by
  rw [punctureHom_apply, matrixRightMul_apply, LinearMap.toMatrix_comp bS bU bV f g]

/-- Under `LinearMap.toMatrix`, `rankPuncture g C` corresponds to `matrixPuncture B` where `B` is
the matrix of `g`. -/
theorem map_toMatrix_rankPuncture {μ ν σ : Type*} [Finite μ] [Fintype ν] [Fintype σ]
    [DecidableEq ν] [DecidableEq σ]
    (bS : Module.Basis σ F S) (bU : Module.Basis ν F U) (bV : Module.Basis μ F V)
    (g : S →ₗ[F] U) (C : RankMetricCode F U V) :
    (rankPuncture g C).map (LinearMap.toMatrix bS bV).toLinearMap =
      matrixPuncture (LinearMap.toMatrix bS bU g)
        (C.map (LinearMap.toMatrix bU bV).toLinearMap) := by
  rw [rankPuncture_def, matrixPuncture_def, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1; ext f i j
  exact congr_fun (congr_fun (toMatrix_punctureHom bS bU bV g f) i) j

/-- Under `LinearMap.toMatrix`, `rankShorten C g S'` corresponds to `matrixShorten` with `B` the
matrix of `g` and `B'` the matrix of `S'.subtype` in a basis `bS'` of `S'`. -/
theorem map_toMatrix_rankShorten {μ ν σ τ : Type*} [Finite μ] [Fintype ν] [Fintype σ] [Fintype τ]
    [DecidableEq ν] [DecidableEq σ] [DecidableEq τ]
    (bS : Module.Basis σ F S) (bU : Module.Basis ν F U) (bV : Module.Basis μ F V)
    {S' : Submodule F U} (bS' : Module.Basis τ F S') (g : S →ₗ[F] U) (C : RankMetricCode F U V) :
    (rankShorten C g S').map (LinearMap.toMatrix bS bV).toLinearMap =
      matrixShorten (C.map (LinearMap.toMatrix bU bV).toLinearMap)
        (LinearMap.toMatrix bS bU g) (LinearMap.toMatrix bS' bU S'.subtype) := by
  cases nonempty_fintype μ
  ext N; obtain ⟨φ, rfl⟩ := (LinearMap.toMatrix bS bV).surjective N
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right, mem_rankShorten_iff, mem_matrixShorten_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hfC, hfS', rfl⟩
    refine ⟨LinearMap.toMatrix bU bV f, ⟨f, hfC, rfl⟩, ?_,
      (LinearMap.toMatrix_comp bS bU bV f g).symm⟩
    rw [← LinearMap.toMatrix_comp bS' bU bV f S'.subtype]
    change LinearMap.toMatrix bS' bV (f.domRestrict S') = 0; rw [hfS', map_zero]
  · rintro ⟨_, ⟨f, hfC, rfl⟩, hMB', hMB⟩
    refine ⟨f, hfC, (LinearMap.toMatrix bS' bV).injective ?_,
      (LinearMap.toMatrix bS bV).injective ((LinearMap.toMatrix_comp bS bU bV f g).trans hMB)⟩
    rw [map_zero]; exact (LinearMap.toMatrix_comp bS' bU bV f S'.subtype).trans hMB'

end EquivalenceAndMatrices

/-! ### Lemma 3.6: Support, minimum distance, and dimension properties -/

section PropertiesOfPuncturingAndShortening

variable {F S T U V : Type*} [Field F]
  [AddCommGroup S] [Module F S]
  [AddCommGroup T] [Module F T]
  [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V]

/-- Column support of a punctured code satisfies `colsupp(π_g(C)) ≤ colsupp(C)`. -/
theorem codeColSupp_rankPuncture_le (g : S →ₗ[F] U) (C : RankMetricCode F U V) :
    codeColSupp (rankPuncture g C) ≤ codeColSupp C := by
  rw [codeColSupp_def, codeColSupp_def, iSup_le_iff]; intro φ
  rw [iSup_le_iff, mem_rankPuncture_iff]; rintro ⟨f, hfC, rfl⟩
  exact (colSupp_comp_le f g).trans (le_biSup colSupp hfC)

/-- Row support of a punctured code satisfies `rowsupp(π_g(C)) ≤ rowsupp(g)`. -/
theorem codeRowSupp_rankPuncture_le (B_S : BilinForm F S) (B_U : BilinForm F U)
    (B_V : BilinForm F V) [B_S.IsPerfPair] [B_U.IsPerfPair] [B_V.IsPerfPair]
    (g : S →ₗ[F] U) (C : RankMetricCode F U V) :
    codeRowSupp B_S B_V (rankPuncture g C) ≤ rowSupp B_S B_U g := by
  rw [codeRowSupp_def, iSup_le_iff]; intro φ
  rw [iSup_le_iff, mem_rankPuncture_iff]; rintro ⟨f, _, rfl⟩
  exact rowSupp_comp_le B_S B_U B_V f g

/-- When `dim_F(U) < dim_F(S) + d_R(C)` and `g : S →ₗ[F] U` is injective, `punctureHom g` has
trivial kernel on `C`. -/
theorem ker_punctureHom_inf_eq_bot [FiniteDimensional F U] {g : S →ₗ[F] U}
    (hg : Function.Injective g) {C : RankMetricCode F U V}
    (hdim : Module.finrank F U < Module.finrank F S + minRankDist C) :
    LinearMap.ker (punctureHom (V := V) g) ⊓ C = ⊥ := by
  have : FiniteDimensional F S := FiniteDimensional.of_injective g hg
  rw [Submodule.eq_bot_iff]; intro f hf; by_contra hf0
  rw [Submodule.mem_inf, LinearMap.mem_ker, punctureHom_apply] at hf
  rcases hf with ⟨hfg, hfC⟩
  have hrg : LinearMap.range g ≤ LinearMap.ker f := by
    rintro _ ⟨s, rfl⟩; exact LinearMap.congr_fun hfg s
  have hker : Module.finrank F S ≤ Module.finrank F (LinearMap.ker f) := by
    rw [← LinearMap.finrank_range_of_inj hg]; exact Submodule.finrank_mono hrg
  have hrn : rankWeight f + Module.finrank F (LinearMap.ker f) = Module.finrank F U := by
    rw [rankWeight_def]; exact LinearMap.finrank_range_add_finrank_ker f
  have hd : minRankDist C ≤ rankWeight f := minRankDist_le_rankWeight hfC hf0
  omega

/-- If `g : S →ₗ[F] U` is injective and `dim_F(U) < dim_F(S) + d_R(C)`, then
`d_R(π_g(C)) ≤ d_R(C)`. -/
theorem minRankDist_rankPuncture_le [FiniteDimensional F U] {g : S →ₗ[F] U}
    (hg : Function.Injective g) {C : RankMetricCode F U V}
    (hdim : Module.finrank F U < Module.finrank F S + minRankDist C) :
    minRankDist (rankPuncture g C) ≤ minRankDist C := by
  have : FiniteDimensional F S := FiniteDimensional.of_injective g hg
  have hle : Module.finrank F S ≤ Module.finrank F U := LinearMap.finrank_le_finrank_of_injective hg
  have hC : C ≠ ⊥ := by rintro rfl; simp only [minRankDist_bot, add_zero] at hdim; omega
  obtain ⟨f, hfC, hf0, hfw⟩ := exists_mem_minRankDist hC
  have hfg0 : f ∘ₗ g ≠ 0 := by
    intro h0
    have hmem : f ∈ LinearMap.ker (punctureHom (V := V) g) ⊓ C :=
      Submodule.mem_inf.mpr ⟨by rw [LinearMap.mem_ker, punctureHom_apply]; exact h0, hfC⟩
    rw [ker_punctureHom_inf_eq_bot hg hdim, Submodule.mem_bot] at hmem
    exact hf0 hmem
  have hmem : f ∘ₗ g ∈ rankPuncture g C := mem_rankPuncture_iff.mpr ⟨f, hfC, rfl⟩
  exact (minRankDist_le_rankWeight hmem hfg0).trans ((rankWeight_comp_le_left f g).trans hfw.le)

/-- Lower and upper bounds on the minimum distance of a nonzero punctured code `π_g(C) ≠ ⊥`:
`d_R(C) - (dim_F U - dim_F S) ≤ d_R(π_g(C)) ≤ dim_F S`. -/
theorem minRankDist_rankPuncture_bounds [FiniteDimensional F U] {g : S →ₗ[F] U}
    (hg : Function.Injective g) {C : RankMetricCode F U V} (hne : rankPuncture g C ≠ ⊥) :
    minRankDist C - (Module.finrank F U - Module.finrank F S) ≤ minRankDist (rankPuncture g C) ∧
      minRankDist (rankPuncture g C) ≤ Module.finrank F S := by
  have : FiniteDimensional F S := FiniteDimensional.of_injective g hg
  obtain ⟨φ, hφC, hφ0, hφw⟩ := exists_mem_minRankDist hne
  rcases mem_rankPuncture_iff.mp hφC with ⟨f, hfC, rfl⟩
  have hf0 : f ≠ 0 := by rintro rfl; exact hφ0 (LinearMap.zero_comp g)
  have hle_SU : finrank F S ≤ finrank F U := LinearMap.finrank_le_finrank_of_injective hg
  refine ⟨?_, hφw ▸ (rankWeight_comp_le_right f g).trans
    (by rw [rankWeight_def, LinearMap.finrank_range_of_inj hg])⟩
  have hrnS : rankWeight (f ∘ₗ g) + Module.finrank F (LinearMap.ker (f ∘ₗ g)) =
      Module.finrank F S := by
    rw [rankWeight_def]; exact LinearMap.finrank_range_add_finrank_ker (f ∘ₗ g)
  have hrnU : rankWeight f + Module.finrank F (LinearMap.ker f) = Module.finrank F U := by
    rw [rankWeight_def]; exact LinearMap.finrank_range_add_finrank_ker f
  have hmap : (LinearMap.ker (f ∘ₗ g)).map g ≤ LinearMap.ker f := by rintro _ ⟨s, hs, rfl⟩; exact hs
  have hker : Module.finrank F (LinearMap.ker (f ∘ₗ g)) ≤ Module.finrank F (LinearMap.ker f) := by
    rw [((LinearMap.ker (f ∘ₗ g)).equivMapOfInjective g hg).finrank_eq]
    exact Submodule.finrank_mono hmap
  have hd : minRankDist C ≤ rankWeight f := minRankDist_le_rankWeight hfC hf0; omega

/-- Complementary dimension identity between puncturing and shortening:
`dim_F(π_g(C)) + dim_F(Short(C, h, im(g))) = dim_F(C)`. -/
theorem finrank_rankPuncture_add_finrank_rankShorten {g : S →ₗ[F] U} {S' : Submodule F U}
    (hcompl : IsCompl (LinearMap.range g) S') {h : T →ₗ[F] U} (hrange : LinearMap.range h = S')
    (C : RankMetricCode F U V) [FiniteDimensional F C] :
    Module.finrank F (rankPuncture g C) +
      Module.finrank F (rankShorten C h (LinearMap.range g)) = Module.finrank F C := by
  let πg : C →ₗ[F] (S →ₗ[F] V) := (punctureHom (V := V) g).domRestrict C
  have hrng : LinearMap.range πg = rankPuncture g C := by ext φ; simp [πg, mem_rankPuncture_iff]
  have hrn := LinearMap.finrank_range_add_finrank_ker πg; rw [hrng] at hrn
  set K : Submodule F (U →ₗ[F] V) :=
    LinearMap.ker (punctureHom (V := V) (LinearMap.range g).subtype) ⊓ C
  have hKeq : (LinearMap.ker πg).map C.subtype = K := by
    ext f; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      punctureHom_apply, Submodule.coe_subtype, K, Submodule.mem_inf, πg]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨f, hfC⟩, hfg, rfl⟩
      exact ⟨by ext ⟨_, ⟨s, rfl⟩⟩; exact LinearMap.congr_fun hfg s, hfC⟩
    · rintro ⟨hfg, hfC⟩
      exact ⟨⟨f, hfC⟩, by ext s; exact LinearMap.congr_fun hfg ⟨g s, s, rfl⟩, rfl⟩
  have hKdim : Module.finrank F (LinearMap.ker πg) = Module.finrank F K := by
    rw [← hKeq, Submodule.finrank_map_subtype_eq]
  let πh : K →ₗ[F] (T →ₗ[F] V) := (punctureHom (V := V) h).domRestrict K
  have hrng_h : LinearMap.range πh = rankShorten C h (LinearMap.range g) := by
    rw [rankShorten_def, rankPuncture_def]; ext φ; simp [πh, K]
  have hπh_inj : Function.Injective πh := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨f, hfK⟩ hfh
    rw [Submodule.mem_inf, LinearMap.mem_ker, punctureHom_apply] at hfK
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, punctureHom_apply] at hfh
    have hsup : LinearMap.range g ⊔ S' ≤ LinearMap.ker f := by
      rw [sup_le_iff, ← hrange]
      exact ⟨fun x hx ↦ LinearMap.congr_fun hfK.1 ⟨x, hx⟩,
        by rintro _ ⟨t, rfl⟩; exact LinearMap.congr_fun hfh t⟩
    rw [hcompl.sup_eq_top, top_le_iff, LinearMap.ker_eq_top] at hsup; exact Subtype.ext hsup
  rw [← hrng_h, LinearMap.finrank_range_of_inj hπh_inj, ← hKdim, hrn]

/-- Canonical subspace specialization of `finrank_rankPuncture_add_finrank_rankShorten` for
complementary subspaces `W, S' ≤ U`. -/
theorem finrank_subspacePuncture_add_finrank_subspaceShorten {W S' : Submodule F U}
    (hcompl : IsCompl W S') (C : RankMetricCode F U V) [FiniteDimensional F C] :
    Module.finrank F (subspacePuncture W C) + Module.finrank F (subspaceShorten C S' W) =
      Module.finrank F C := by
  have hW : LinearMap.range W.subtype = W := Submodule.range_subtype W
  have hS' : LinearMap.range S'.subtype = S' := Submodule.range_subtype S'
  rw [subspacePuncture_def, subspaceShorten_def,
    show rankShorten C S'.subtype W = rankShorten C S'.subtype (LinearMap.range W.subtype) by
      rw [hW]]
  exact finrank_rankPuncture_add_finrank_rankShorten (hW.symm ▸ hcompl) hS' C

/-- Minimum rank distance does not decrease under shortening when `Short(C, g, S') ≠ ⊥`. -/
theorem minRankDist_le_minRankDist_rankShorten {g : S →ₗ[F] U} {S' : Submodule F U}
    (hcompl : IsCompl (LinearMap.range g) S') {C : RankMetricCode F U V}
    (hne : rankShorten C g S' ≠ ⊥) :
    minRankDist C ≤ minRankDist (rankShorten C g S') := by
  rw [le_minRankDist_iff hne]; intro φ hφC hφ0
  rcases mem_rankShorten_iff.mp hφC with ⟨f, hfC, hfS', rfl⟩
  have hf0 : f ≠ 0 := by rintro rfl; exact hφ0 (LinearMap.zero_comp g)
  have hrng : LinearMap.range (f ∘ₗ g) = LinearMap.range f := by
    rw [LinearMap.range_comp, ← Submodule.map_top f, ← hcompl.sup_eq_top, Submodule.map_sup]
    have hS'0 : S'.map f = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro _ ⟨x, hx, rfl⟩; exact LinearMap.congr_fun hfS' ⟨x, hx⟩
    rw [hS'0, sup_bot_eq]
  have hw : rankWeight (f ∘ₗ g) = rankWeight f := by rw [rankWeight_def, rankWeight_def, hrng]
  exact hw ▸ minRankDist_le_rankWeight hfC hf0

/-- Canonical subspace specialization of `minRankDist_le_minRankDist_rankShorten`. -/
theorem minRankDist_le_minRankDist_subspaceShorten {W S' : Submodule F U}
    (hcompl : IsCompl W S') {C : RankMetricCode F U V} (hne : subspaceShorten C W S' ≠ ⊥) :
    minRankDist C ≤ minRankDist (subspaceShorten C W S') := by
  rw [subspaceShorten_def] at hne ⊢
  exact minRankDist_le_minRankDist_rankShorten ((Submodule.range_subtype W).symm ▸ hcompl) hne

end PropertiesOfPuncturingAndShortening

/-! ### Proposition 3.7: Neri's characterization of minimum rank distance via puncturing -/

section NeriEquivalence

/-- If `d ≤ minRankDist C` and `g : S →ₗ[F] U` is injective with `dim_F U - d + 1 ≤ dim_F S`, then
`dim_F(π_g(C)) = dim_F(C)`. -/
theorem finrank_rankPuncture_eq_of_le_minRankDist {F S U V : Type*} [Field F]
    [AddCommGroup S] [Module F S] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F U] {C : RankMetricCode F U V} {d : ℕ} (hd : d ≤ minRankDist C)
    {g : S →ₗ[F] U} (hg : Function.Injective g)
    (hs : Module.finrank F U - d + 1 ≤ Module.finrank F S) :
    Module.finrank F (rankPuncture g C) = Module.finrank F C := by
  by_cases hC : C = ⊥
  · subst hC; rw [rankPuncture_bot, finrank_bot, finrank_bot]
  have : FiniteDimensional F S := FiniteDimensional.of_injective g hg
  have hd_le : minRankDist C ≤ Module.finrank F U := minRankDist_le_finrank_left
  have hlt : Module.finrank F U < Module.finrank F S + minRankDist C := by omega
  have hker := ker_punctureHom_inf_eq_bot (V := V) hg hlt
  let πg : C →ₗ[F] (S →ₗ[F] V) := (punctureHom (V := V) g).domRestrict C
  have hπg_inj : Function.Injective πg := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨f, hfC⟩ hfg
    have hmem : f ∈ LinearMap.ker (punctureHom (V := V) g) ⊓ C := Submodule.mem_inf.mpr ⟨hfg, hfC⟩
    rw [hker, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hrng : LinearMap.range πg = rankPuncture g C := by
    ext φ; simp [πg, mem_rankPuncture_iff]
  rw [← hrng, LinearMap.finrank_range_of_inj hπg_inj]

/-- Canonical subspace specialization of `finrank_rankPuncture_eq_of_le_minRankDist`. -/
theorem finrank_subspacePuncture_eq_of_le_minRankDist {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V] [FiniteDimensional F U]
    {C : RankMetricCode F U V} {d : ℕ} (hd : d ≤ minRankDist C) {W : Submodule F U}
    (hW : Module.finrank F U - d + 1 ≤ Module.finrank F W) :
    Module.finrank F (subspacePuncture W C) = Module.finrank F C := by
  rw [subspacePuncture_def]
  exact finrank_rankPuncture_eq_of_le_minRankDist hd W.injective_subtype hW

/-- Subspace form of Neri's equivalence: for `C ≠ ⊥` and `d ≤ dim_F U`, `d ≤ d_R(C)` if and only if
every subspace `W ≤ U` of dimension at least `dim_F U - d + 1` satisfies
`dim_F(π_W(C)) = dim_F(C)`. -/
theorem prop_equiv_neri_subspace {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F U] [FiniteDimensional F V]
    {C : RankMetricCode F U V} (hC : C ≠ ⊥) {d : ℕ} (hd : d ≤ Module.finrank F U) :
    d ≤ minRankDist C ↔
      ∀ W : Submodule F U, Module.finrank F U - d + 1 ≤ Module.finrank F W →
        Module.finrank F (subspacePuncture W C) = Module.finrank F C := by
  refine ⟨fun h W hW ↦ finrank_subspacePuncture_eq_of_le_minRankDist h hW, fun h ↦ ?_⟩
  by_contra! hlt
  obtain ⟨f, hfC, hf0, hfw⟩ := exists_mem_minRankDist hC
  have hfw_lt : rankWeight f < d := hfw.trans_lt hlt
  have hrn : rankWeight f + Module.finrank F (LinearMap.ker f) = Module.finrank F U := by
    rw [rankWeight_def]; exact LinearMap.finrank_range_add_finrank_ker f
  have hker_ge : Module.finrank F U - d + 1 ≤ Module.finrank F (LinearMap.ker f) := by omega
  have hdim_eq := h (LinearMap.ker f) hker_ge
  let πker : C →ₗ[F] ((LinearMap.ker f) →ₗ[F] V) :=
    (punctureHom (V := V) (LinearMap.ker f).subtype).domRestrict C
  have hrng : LinearMap.range πker = subspacePuncture (LinearMap.ker f) C := by
    ext φ; simp [πker, subspacePuncture_def, mem_rankPuncture_iff]
  have hrn_π := LinearMap.finrank_range_add_finrank_ker πker
  rw [hrng, hdim_eq] at hrn_π
  have hker_zero : Module.finrank F (LinearMap.ker πker) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at hker_zero
  have hf_ker : (⟨f, hfC⟩ : C) ∈ LinearMap.ker πker := by
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, punctureHom_apply]
    ext ⟨x, hx⟩; exact hx
  rw [hker_zero, Submodule.mem_bot] at hf_ker
  exact hf0 (congr_arg Subtype.val hf_ker)

/-- Homomorphism form of Neri's equivalence: for `C ≠ ⊥` and `d ≤ dim_F U`, `d ≤ d_R(C)` if and
only if for every space `S` with `dim_F U - d + 1 ≤ dim_F S` and every injective map
`g : S →ₗ[F] U`, `dim_F(π_g(C)) = dim_F(C)`. -/
theorem prop_equiv_neri.{u} {F : Type*} {U : Type u} {V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F U] [FiniteDimensional F V]
    {C : RankMetricCode F U V} (hC : C ≠ ⊥) {d : ℕ} (hd : d ≤ Module.finrank F U) :
    d ≤ minRankDist C ↔
      ∀ (S : Type u) [AddCommGroup S] [Module F S],
        Module.finrank F U - d + 1 ≤ Module.finrank F S →
        ∀ g : S →ₗ[F] U, Function.Injective g →
          Module.finrank F (rankPuncture g C) = Module.finrank F C := by
  rw [prop_equiv_neri_subspace hC hd]
  refine ⟨fun h S _ _ hS g hg ↦ ?_,
    fun h W hW ↦ by rw [subspacePuncture_def]; exact h W hW W.subtype W.injective_subtype⟩
  rw [finrank_rankPuncture_eq_finrank_subspacePuncture hg]
  exact h (LinearMap.range g) ((LinearMap.finrank_range_of_inj hg).symm ▸ hS)

end NeriEquivalence

/-! ### Proposition 3.8: Duality between puncturing and shortening -/

section DualShortenPuncture

variable {F S U V : Type*} [Field F] [AddCommGroup S] [Module F S]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

/-- Duality between rank puncturing and shortening: if `g : S →ₗ[F] U` is injective,
`g̃ : S →ₗ[F] U` and `S̃' ≤ U` satisfy `dim_F S̃' = dim_F U - dim_F S`, `g† ∘ g̃ = id_S`, and
`g†|_{S̃'} = 0`, then `π_g(C)^⊥ = Short(C^⊥, g̃, S̃')`. -/
theorem prop_dual_short_punt {B_S : BilinForm F S} {B_U : BilinForm F U} {B_V : BilinForm F V}
    [B_S.IsPerfPair] [B_U.IsPerfPair] [B_V.IsPerfPair]
    (hS : B_S.IsSymm) (hU : B_U.IsSymm) (hV : B_V.IsSymm)
    {g : S →ₗ[F] U} (hg : Function.Injective g) (gTilde : S →ₗ[F] U) {STilde' : Submodule F U}
    (hdim : Module.finrank F STilde' = Module.finrank F U - Module.finrank F S)
    (hid : homAdjoint B_S B_U g ∘ₗ gTilde = LinearMap.id)
    (hker : (homAdjoint B_S B_U g).domRestrict STilde' = 0) (C : RankMetricCode F U V) :
    dualRankCode B_S B_V (rankPuncture g C) =
      rankShorten (dualRankCode B_U B_V C) gTilde STilde' := by
  have : IsReflexive F S := Module.IsReflexive.of_isPerfPair B_S
  have : IsReflexive F U := Module.IsReflexive.of_isPerfPair B_U
  set gAdj := homAdjoint B_S B_U g
  have hgAdj_surj : Function.Surjective gAdj :=
    (injective_iff_surjective_homAdjoint B_S B_U g).mp hg
  have hker_dim : Module.finrank F (LinearMap.ker gAdj) =
      Module.finrank F U - Module.finrank F S := by
    have hrn := LinearMap.finrank_range_add_finrank_ker gAdj
    rw [LinearMap.range_eq_top.mpr hgAdj_surj, finrank_top] at hrn; omega
  have hST_le : STilde' ≤ LinearMap.ker gAdj := fun x hx ↦ LinearMap.congr_fun hker ⟨x, hx⟩
  have hST_eq : STilde' = orthCompl B_U (LinearMap.range g) := by
    rw [← ker_homAdjoint (B_U := B_S) hU g]
    exact Submodule.eq_of_le_of_finrank_eq hST_le (hdim.trans hker_dim.symm)
  have hid' : homAdjoint B_S B_U gTilde ∘ₗ g = LinearMap.id := by
    have h := congr_arg (homAdjoint B_S B_S) hid; dsimp only [gAdj] at h
    rwa [homAdjoint_id, homAdjoint_comp B_S B_U B_S (homAdjoint B_S B_U g) gTilde,
      homAdjoint_homAdjoint hS hU g] at h
  ext ψ; simp only [mem_dualRankCode_iff, mem_rankShorten_iff]
  refine ⟨fun hψ ↦ ⟨ψ ∘ₗ gAdj, fun f hfC ↦ ?_,
    LinearMap.ext fun x ↦ (congr_arg ψ (LinearMap.congr_fun hker x)).trans (map_zero ψ),
    by rw [LinearMap.comp_assoc, hid, LinearMap.comp_id]⟩, ?_⟩
  · rw [LinearMap.comp_assoc, ← homAdjoint_comp B_S B_U B_V f g]
    exact hψ (f ∘ₗ g) (mem_rankPuncture_iff.mpr ⟨f, hfC, rfl⟩)
  · rintro ⟨h, hhC, hhST, rfl⟩ φ hφ
    rcases mem_rankPuncture_iff.mp hφ with ⟨f, hfC, rfl⟩
    have horth_le : orthCompl B_U (LinearMap.range g) ≤ LinearMap.ker h := by
      rw [← hST_eq]; exact fun x hx ↦ LinearMap.congr_fun hhST ⟨x, hx⟩
    have hrng_h : LinearMap.range (homAdjoint B_U B_V h) ≤ LinearMap.range g := by
      rw [range_homAdjoint hU h, ← orthCompl_orthCompl hU (LinearMap.range g)]
      exact orthCompl_antitone B_U horth_le
    have hg_comp : g ∘ₗ homAdjoint B_S B_V (h ∘ₗ gTilde) = homAdjoint B_U B_V h := by
      ext v; obtain ⟨s, hs⟩ := hrng_h (LinearMap.mem_range_self _ v)
      rw [LinearMap.comp_apply, homAdjoint_comp B_S B_U B_V h gTilde, LinearMap.comp_apply, ← hs]
      exact congr_arg g (LinearMap.congr_fun hid' s)
    rw [← homBilinForm_apply B_S B_V, (isSymm_homBilinForm hS hV).eq, homBilinForm_apply,
      LinearMap.comp_assoc, hg_comp, ← homBilinForm_apply B_U B_V, (isSymm_homBilinForm hU hV).eq,
      homBilinForm_apply]
    exact hhC f hfC

end DualShortenPuncture

/-! ### Lemma 3.10: Passage from extension-field vector codes to matrix codes -/

section VectorToMatrixPassage

variable {F K S_ring μ ν σ τ : Type*} [Field F] [Field K] [Algebra F K]
  [Semiring S_ring] [Module S_ring K] [SMulCommClass F S_ring K] [Fintype ν]

private theorem vecMatrixMul_coe_eq (B : Matrix ν σ F) (c : ν → K) :
    vecMatrixMul S_ring B c = vecMatrixMul F B c := by ext j; simp [vecMatrixMul_apply]

/-- Matrix expansion `vecToMatrix Γ` intertwines `vecMatrixMul` with right matrix multiplication. -/
theorem vecToMatrix_vecMatrixMul (Γ : Module.Basis μ F K) (B : Matrix ν σ F) (c : ν → K) :
    vecToMatrix Γ (vecMatrixMul S_ring B c) = vecToMatrix Γ c * B := by
  rw [vecMatrixMul_coe_eq (S_ring := S_ring)]; ext i j
  rw [vecToMatrix_apply, vecMatrixMul_apply, Matrix.mul_apply]
  let φ : K →+ F :=
    { toFun := fun x ↦ Γ.repr x i, map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  change φ (∑ k, B k j • c k) = ∑ k, vecToMatrix Γ c i k * B k j
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    dsimp [φ]; rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm, vecToMatrix_apply]

/-- Restricting scalars from `K` to `F` commutes with `vecMatrixPuncture`. -/
theorem restrictScalars_vecMatrixPuncture (B : Matrix ν σ F) (C : LinearCode K ν) :
    (vecMatrixPuncture B C).restrictScalars F = vecMatrixPuncture B (C.restrictScalars F) := by
  ext y; simp only [Submodule.restrictScalars_mem, mem_vecMatrixPuncture_iff, vecMatrixMul_coe_eq]

/-- Restricting scalars from `K` to `F` commutes with `vecMatrixShorten`. -/
theorem restrictScalars_vecMatrixShorten (C : LinearCode K ν) (B : Matrix ν σ F)
    (B' : Matrix ν τ F) :
    (vecMatrixShorten C B B').restrictScalars F =
      vecMatrixShorten (C.restrictScalars F) B B' := by
  ext y; simp only [Submodule.restrictScalars_mem, mem_vecMatrixShorten_iff, vecMatrixMul_coe_eq]

/-- Matrix expansion `Γ` commutes with puncturing along any base-field matrix `B`:
`Γ(π_B(C)) = π_B(Γ(C))`. -/
theorem vecCodeToMatrixCode_vecMatrixPuncture (Γ : Module.Basis μ F K) (B : Matrix ν σ F)
    (C : Submodule F (ν → K)) :
    vecCodeToMatrixCode Γ (vecMatrixPuncture B C) =
      matrixPuncture B (vecCodeToMatrixCode Γ C) := by
  ext N; simp only [mem_vecCodeToMatrixCode_iff, mem_vecMatrixPuncture_iff, mem_matrixPuncture_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨c, hcC, rfl⟩, rfl⟩
    exact ⟨vecToMatrix Γ c, ⟨c, hcC, rfl⟩, (vecToMatrix_vecMatrixMul (S_ring := F) Γ B c).symm⟩
  · rintro ⟨_, ⟨c, hcC, rfl⟩, rfl⟩
    exact ⟨vecMatrixMul F B c, ⟨c, hcC, rfl⟩, vecToMatrix_vecMatrixMul (S_ring := F) Γ B c⟩

/-- Matrix expansion `Γ` commutes with shortening along base-field matrices `B` and `B'`:
`Γ(Short(C, B, B')) = Short(Γ(C), B, B')`. -/
theorem vecCodeToMatrixCode_vecMatrixShorten (Γ : Module.Basis μ F K)
    (C : Submodule F (ν → K)) (B : Matrix ν σ F) (B' : Matrix ν τ F) :
    vecCodeToMatrixCode Γ (vecMatrixShorten C B B') =
      matrixShorten (vecCodeToMatrixCode Γ C) B B' := by
  ext N; simp only [mem_vecCodeToMatrixCode_iff, mem_vecMatrixShorten_iff, mem_matrixShorten_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨c, hcC, hB', rfl⟩, rfl⟩
    refine ⟨vecToMatrix Γ c, ⟨c, hcC, rfl⟩, ?_, (vecToMatrix_vecMatrixMul (S_ring := F) Γ B c).symm⟩
    rw [← vecToMatrix_vecMatrixMul (S_ring := F) Γ B' c, hB', map_zero]
  · rintro ⟨_, ⟨c, hcC, rfl⟩, hB', rfl⟩
    refine ⟨vecMatrixMul F B c, ⟨c, hcC, ?_, rfl⟩, vecToMatrix_vecMatrixMul (S_ring := F) Γ B c⟩
    apply vecToMatrix_injective Γ
    rw [map_zero, vecToMatrix_vecMatrixMul (S_ring := F) Γ B' c, hB']

end VectorToMatrixPassage

end Papers.arxiv_2607_24295
