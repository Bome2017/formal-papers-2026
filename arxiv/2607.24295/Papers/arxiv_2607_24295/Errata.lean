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
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2607_24295.Preliminaries
public import Papers.arxiv_2607_24295.TamoBargConstruction
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Source Statement Refinements

Finite-field counterexamples (`ZMod 2`, `ZMod 3`, `GaloisField 2 2`, `GaloisField 2 4`) with
positive dimensions, standard `(Pi.basisFun _ _).orthonormalBilinForm`, and nonzero
`IsNondegenerateRankCode` codes for six statement refinements in `arXiv:2607.24295v1` (`paper.tex`):
* `counterexample_cor_mrd_locality_top`, `counterexample_cor_vec_mrd_locality_top`
  (`paper.tex:1168-1170`, `1275-1278`, Corollary 4.23 & Corollary 4.33): full-space MRD code `C
  = ⊤`.
* `counterexample_ex_famille_not_rank_isometry`, `counterexample_ex_famille_localite_one`
  (`paper.tex:1003-1013`, Example 4.16): cyclic permutation `A ∈ GL_3(𝔽_2)`.
* `counterexample_lemme_pour_singleton` (`paper.tex:1314-1335`, Lemma 5.1):
  shortening of a nondegenerate `1`-rank LRC onto a complementary line (`paper.tex:1333`).
* `counterexample_thm_singleton_lrc`, `counterexample_cor_singleton_lrc_fqm` (`paper.tex:1338-1416`,
  Theorem 5.2, `1443-1451`, Corollary 5.5): Singleton bounds.
* `counterexample_ex_desarguesian_monomial_partially_scattered` (`paper.tex:1596`,
  Example 6.10): `τ^3` over `GaloisField 2 4 / ZMod 2` (`gcd(3, 4) = 1 ∣ 2`, `3 ∤ 2`).
-/
public section
namespace Papers.arxiv_2607_24295
open LinearMap (BilinForm)
open Module Matrix TauCeti

attribute [local instance] isPerfPair_orthonormalBilinForm
private lemma eq_top_of_orthonormalPi_orth_zero {F ι : Type*} [Field F] [Finite ι]
    (W : Submodule F (ι → F))
    (h : ∀ u : ι → F,
      (∀ w ∈ W, (Pi.basisFun F ι).orthonormalBilinForm u w = 0) → u = 0) :
    W = ⊤ := by
  cases nonempty_fintype ι
  let φ : (ι → F) →ₗ[F] (W →ₗ[F] F) :=
    { toFun u := ((Pi.basisFun F ι).orthonormalBilinForm u).domRestrict W
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr
    fun u hu ↦ h u fun w hw ↦ by simpa [φ] using LinearMap.congr_fun hu ⟨w, hw⟩)
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le W)
    (by simpa [Module.finrank_linearMap, Module.finrank_self] using
      LinearMap.finrank_le_finrank_of_injective hinj))
private lemma isNondegenerateRankCode_pi {F ι κ : Type*} [Field F] [Finite ι] [Fintype κ]
    (C : RankMetricCode F (ι → F) (κ → F)) (hrow : ∀ u : ι → F, (∀ f ∈ C, f u = 0) → u = 0)
    (hcol : ∀ v : κ → F, (∀ f ∈ C, ∀ u : ι → F, ∑ i : κ, v i * f u i = 0) → v = 0) :
    IsNondegenerateRankCode (Pi.basisFun F ι).orthonormalBilinForm
      (Pi.basisFun F κ).orthonormalBilinForm C := by
  classical
  cases nonempty_fintype ι
  let B₁ := (Pi.basisFun F ι).orthonormalBilinForm
  let B₂ := (Pi.basisFun F κ).orthonormalBilinForm
  rw [isNondegenerateRankCode_iff]
  refine ⟨eq_top_of_orthonormalPi_orth_zero _ fun u hu ↦ hrow u fun f hf ↦ ?_,
    eq_top_of_orthonormalPi_orth_zero _ fun v hv ↦ hcol v fun f hf u ↦ ?_⟩
  · ext i; have hmem : homAdjoint B₁ B₂ f (Pi.single i 1) ∈ codeRowSupp B₁ B₂ C :=
      codeRowSupp_def B₁ B₂ C ▸ Submodule.mem_iSup_of_mem f
        (Submodule.mem_iSup_of_mem hf (mem_rowSupp_iff.mpr ⟨_, rfl⟩))
    have h0 := hu _ hmem; dsimp only [B₁, B₂] at h0
    rw [apply_homAdjoint_right, Module.Basis.orthonormalBilinForm_apply] at h0
    simpa [Module.Basis.coord_apply, Pi.single_apply, Pi.zero_apply] using h0
  · have hmem : f u ∈ codeColSupp C := codeColSupp_def C ▸ Submodule.mem_iSup_of_mem f
      (Submodule.mem_iSup_of_mem hf (mem_colSupp_iff.mpr ⟨u, rfl⟩))
    have h0 := hv (f u) hmem
    rw [Module.Basis.orthonormalBilinForm_apply] at h0
    simpa [Module.Basis.coord_apply] using h0
private lemma isNondegenerate_vecCodeToMatrixCode {F K : Type*} [Field F] [Field K] [Algebra F K]
    {m n : ℕ} (Γ : Module.Basis (Fin m) F K) (C : LinearCode K (Fin n))
    (hrow : ∀ u : Fin n → F, (∀ c ∈ C, ∑ j : Fin n, u j • c j = 0) → u = 0)
    (hcol : ∃ j₀ : Fin n, ∃ c ∈ C, c j₀ ≠ 0) :
    IsNondegenerateRankCode (Pi.basisFun F (Fin n)).orthonormalBilinForm
      (Pi.basisFun F (Fin m)).orthonormalBilinForm
      ((vecCodeToMatrixCode Γ (C.restrictScalars F)).map Matrix.toLin'.toLinearMap) := by
  refine isNondegenerateRankCode_pi _ (fun u hu ↦ hrow u fun c hc ↦ ?_) (fun v hv ↦ ?_)
  · have h0 := hu (Matrix.toLin' (vecToMatrix Γ c))
      (Submodule.mem_map.mpr ⟨vecToMatrix Γ c, mem_vecCodeToMatrixCode_iff.mpr ⟨c, hc, rfl⟩, rfl⟩)
    apply Γ.repr.injective; ext i
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm] using congr_fun h0 i
  · rcases hcol with ⟨j₀, c₀, hc₀, hcj₀⟩; ext i
    let c : Fin n → K := (Γ i * (c₀ j₀)⁻¹) • c₀
    have h0 := hv (Matrix.toLin' (vecToMatrix Γ c)) (Submodule.mem_map.mpr ⟨vecToMatrix Γ c,
      mem_vecCodeToMatrixCode_iff.mpr ⟨c, C.smul_mem _ hc₀, rfl⟩, rfl⟩) (Pi.single j₀ 1)
    have hcj : c j₀ = Γ i := by simp [c, mul_assoc, inv_mul_cancel₀ hcj₀]
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply, hcj,
      Finsupp.single_apply] using h0
private lemma finrank_eq_iff_of_surjective_factor {K M N₁ N₂ : Type*} [Field K]
    [AddCommGroup N₁] [Module K N₁] [FiniteDimensional K N₁] [AddCommGroup N₂] [Module K N₂]
    [FiniteDimensional K N₂] {P₁ : Submodule K N₁} {P₂ : Submodule K N₂} {C : Set M}
    (ev₁ : M → N₁) (ev₂ : M → N₂) (proj : N₂ →ₗ[K] N₁) (h₁ : ∀ y, y ∈ P₁ ↔ ∃ x ∈ C, ev₁ x = y)
    (h₂ : ∀ z, z ∈ P₂ ↔ ∃ x ∈ C, ev₂ x = z) (hcomp : ∀ x, proj (ev₂ x) = ev₁ x) :
    Module.finrank K P₁ = Module.finrank K P₂ ↔ ∀ x ∈ C, ev₁ x = 0 → ev₂ x = 0 := by
  let res : P₂ →ₗ[K] P₁ :=
    { toFun z := ⟨proj z.1, let ⟨x, hx, hzx⟩ := (h₂ z.1).mp z.2
        (h₁ _).mpr ⟨x, hx, by rw [← hzx, hcomp]⟩⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  have hsurj : Function.Surjective res := fun ⟨y, hy⟩ ↦ let ⟨x, hx, hyx⟩ := (h₁ y).mp hy
    ⟨⟨ev₂ x, (h₂ _).mpr ⟨x, hx, rfl⟩⟩, Subtype.ext ((hcomp x).trans hyx)⟩
  refine ⟨fun hdim x hx hx0 ↦ congr_arg Subtype.val
    (((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).mpr hsurj)
      (Subtype.ext (by simp [res, hcomp, hx0]) : res ⟨ev₂ x, (h₂ _).mpr ⟨x, hx, rfl⟩⟩ = res 0)),
    fun hker ↦ (LinearEquiv.ofBijective res ⟨LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr
      fun ⟨z, hz⟩ hz0 ↦ ?_), hsurj⟩).finrank_eq.symm⟩
  rcases (h₂ z).mp hz with ⟨x, hx, rfl⟩
  exact Subtype.ext (hker x hx (by simpa [res, hcomp] using congr_arg Subtype.val hz0))
private lemma finrank_subspacePuncture_sup_span_eq_iff {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (C : RankMetricCode F U V) (S : Submodule F U) (u : U) :
    Module.finrank F (subspacePuncture S C) =
      Module.finrank F (subspacePuncture (S ⊔ Submodule.span F {u}) C) ↔
      ∀ f ∈ C, (∀ s ∈ S, f s = 0) → f u = 0 := by
  rw [finrank_eq_iff_of_surjective_factor (C := (C : Set (U →ₗ[F] V))) (fun f ↦ f.domRestrict S)
    (fun f ↦ f.domRestrict (S ⊔ Submodule.span F {u}))
    { toFun ψ := ψ ∘ₗ Submodule.inclusion le_sup_left, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    (fun _ ↦ mem_subspacePuncture_iff) (fun _ ↦ mem_subspacePuncture_iff) (fun _ ↦ by ext; rfl)]
  refine ⟨fun h f hf hfS ↦ LinearMap.congr_fun (h f hf (by ext ⟨s, hs⟩; exact hfS s hs))
    ⟨u, Submodule.mem_sup_right (Submodule.subset_span rfl)⟩, fun h f hf hf0 ↦ ?_⟩
  have hfS : ∀ s ∈ S, f s = 0 := fun s hs ↦ LinearMap.congr_fun hf0 ⟨s, hs⟩
  ext ⟨w, hw⟩; rcases Submodule.mem_sup.mp hw with ⟨s, hs, z, hz, rfl⟩
  rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩; simp [hfS s hs, h f hf hfS]
private lemma finrank_matrixPuncture_appendVec_eq_imp {F μ ν : Type*} [Field F] [Finite μ]
    [Fintype ν] (C : Submodule F (Matrix μ ν F)) {r' : ℕ} (B : Matrix ν (Fin r') F) (u : ν → F)
    (hdim : Module.finrank F (matrixPuncture B C) =
      Module.finrank F (matrixPuncture (matrixAppendVec B u) C)) :
    ∀ M ∈ C, M * B = 0 → (fun i ↦ ∑ k : ν, M i k * u k) = 0 := by
  let _ : Fintype μ := Fintype.ofFinite μ
  have h := (finrank_eq_iff_of_surjective_factor (C := (C : Set (Matrix μ ν F))) (· * B)
    (· * matrixAppendVec B u)
    { toFun P := Matrix.of fun i j ↦ P i (Sum.inl j), map_add' _ _ := rfl, map_smul' _ _ := rfl }
    (fun _ ↦ mem_matrixPuncture_iff) (fun _ ↦ mem_matrixPuncture_iff)
    (fun x ↦ Matrix.ext fun i j ↦ by
      change (x * matrixAppendVec B u) i (Sum.inl j) = (x * B) i j
      rw [Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp)).mp
    hdim
  exact fun M hM hMB ↦ funext fun i ↦ by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun (h M hM hMB) i) (Sum.inr ())
private lemma finrank_vecMatrixPuncture_appendVec_eq_iff {F K ι : Type*} [Field F] [Field K]
    [Algebra F K] [Fintype ι] (C : LinearCode K ι) {r' : ℕ} (B : Matrix ι (Fin r') F) (u : ι → F) :
    Module.finrank K (vecMatrixPuncture B C) =
      Module.finrank K (vecMatrixPuncture (matrixAppendVec B u) C) ↔
      ∀ c ∈ C, vecMatrixMul K B c = 0 → ∑ i : ι, u i • c i = 0 := by
  rw [finrank_eq_iff_of_surjective_factor (C := (C : Set (ι → K))) (vecMatrixMul K B)
    (vecMatrixMul K (matrixAppendVec B u))
    { toFun x j := x (Sum.inl j), map_add' _ _ := rfl, map_smul' _ _ := rfl }
    (fun _ ↦ mem_vecMatrixPuncture_iff) (fun _ ↦ mem_vecMatrixPuncture_iff)
    (fun _ ↦ by ext j; simp [LinearMap.coe_mk, AddHom.coe_mk])]
  refine ⟨fun h c hc hcB ↦ by simpa using congr_fun (h c hc hcB) (Sum.inr ()),
    fun h c hc hcB ↦ funext fun col ↦ ?_⟩
  cases col with | inl j => simpa using congr_fun hcB j | inr _ => simpa using h c hc hcB
private lemma minRankDist_eq_one_of_rank_one {F U V : Type*} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {C : RankMetricCode F U V}
    (f : U →ₗ[F] V) (hfC : f ∈ C) {v₀ : V} (hv₀ : v₀ ≠ 0)
    (hrange : LinearMap.range f = Submodule.span F {v₀}) : minRankDist C = 1 := by
  rw [minRankDist_def]
  have hf0 : f ≠ 0 := fun h0 ↦
    hv₀ (Submodule.span_singleton_eq_bot.mp ((h0 ▸ hrange).symm.trans LinearMap.range_zero))
  have hw1 : rankWeight f = 1 := by rw [rankWeight_def, hrange, finrank_span_singleton hv₀]
  refine le_antisymm (Nat.sInf_le ⟨f, hfC, hf0, hw1⟩) (le_csInf ⟨1, f, hfC, hf0, hw1⟩ ?_)
  rintro w ⟨g, _, hg0, rfl⟩; rw [rankWeight_def, Nat.one_le_iff_ne_zero]
  exact fun hfin ↦ hg0 (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hfin))
private lemma vecMinRankDist_eq_one_of_mem {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {C : LinearCode K ι} {c₀ : ι → K} (hc₀ : c₀ ∈ C)
    (i₀ : ι) (hi₀ : c₀ i₀ = 1) (hrest : ∀ j, c₀ j = 0 ∨ c₀ j = 1) : vecMinRankDist F C = 1 := by
  rw [vecMinRankDist_def]
  have hc0_ne : c₀ ≠ 0 := fun h ↦ one_ne_zero (hi₀.symm.trans (congr_fun h i₀))
  have hw1 : vecRankWeight F c₀ = 1 := by
    rw [vecRankWeight_def, show Submodule.span F (Set.range c₀) = Submodule.span F {(1 : K)} from
      le_antisymm (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ (hrest j).elim
        (fun h0 ↦ h0.symm ▸ Submodule.zero_mem _) (fun h1 ↦ h1.symm ▸ Submodule.subset_span rfl))
        (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨i₀, hi₀⟩)),
      finrank_span_singleton one_ne_zero]
  refine le_antisymm (Nat.sInf_le ⟨c₀, hc₀, hc0_ne, hw1⟩) (le_csInf ⟨1, c₀, hc₀, hc0_ne, hw1⟩ ?_)
  rintro w ⟨c, _, hc, rfl⟩; rw [vecRankWeight_def, Nat.one_le_iff_ne_zero]; intro h0
  have hbot := Submodule.finrank_eq_zero.mp h0
  exact hc (funext fun j ↦ (Submodule.mem_bot (R := F)).mp (hbot ▸ Submodule.subset_span ⟨j, rfl⟩))
/-- On `U = V = Fin 2 → ZMod 2` with `orthonormalBilinForm`, `C = ⊤` is nondegenerate and MRD of
dimension `4` and distance `1`, yet admits no helper space for `![1, 0]` and is not `(4 / 2)`-rank
LRC (`arXiv:2607.24295v1`, `paper.tex:1168-1170`, `1275-1278`, `\label{coro:localite_MRD}`). -/
theorem counterexample_cor_mrd_locality_top :
    let B := (Pi.basisFun (ZMod 2) (Fin 2)).orthonormalBilinForm
    let C : RankMetricCode (ZMod 2) (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) := ⊤
    IsOrthonormalBasis B (Pi.basisFun (ZMod 2) (Fin 2)) ∧ IsNondegenerateRankCode B B C ∧
      IsMRDCode C ∧ Module.finrank (ZMod 2) C = 4 ∧ minRankDist C = 1 ∧
      ¬ IsRankLRC C (Module.finrank (ZMod 2) C / Module.finrank (ZMod 2) (Fin 2 → ZMod 2)) ∧
      ∀ S : Submodule (ZMod 2) (Fin 2 → ZMod 2), ¬ IsHelperSpace C ![1, 0] S := by
  let C : RankMetricCode (ZMod 2) (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) := ⊤
  let pr (i : Fin 2) : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i
  let mkf (g : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
    LinearMap.toSpanSingleton (ZMod 2) (Fin 2 → ZMod 2) ![1, 0] ∘ₗ g
  have hfinC : Module.finrank (ZMod 2) C = 4 := by
    rw [finrank_top, Module.finrank_linearMap, Module.finrank_fin_fun]
  have hd : minRankDist C = 1 := minRankDist_eq_one_of_rank_one (C := C) (v₀ := ![1, 0])
    (mkf (pr 0)) Submodule.mem_top (fun h ↦ by simpa using congr_fun h 0) (by
      ext x; simp only [mkf, pr, LinearMap.mem_range, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.toSpanSingleton_apply, Submodule.mem_span_singleton]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨u 0, hu⟩, fun ⟨c, hc⟩ ↦ ⟨![c, 0], hc⟩⟩)
  have hno_helper : ∀ S : Submodule (ZMod 2) (Fin 2 → ZMod 2), ¬ IsHelperSpace C ![1, 0] S := by
    intro S hS; rw [isHelperSpace_iff, finrank_subspacePuncture_sup_span_eq_iff] at hS
    rcases hS with ⟨huS, hker⟩
    have hcase : ∀ v : Fin 2 → ZMod 2, v = 0 ∨ v = ![1, 0] ∨ v = ![0, 1] ∨ v = ![1, 1] := by decide
    by_cases h11 : (![1, 1] : Fin 2 → ZMod 2) ∈ S
    · have h01 : (![0, 1] : Fin 2 → ZMod 2) ∉ S := fun h01 ↦ huS
        ((by decide : (![0, 1] : Fin 2 → ZMod 2) + ![1, 1] = ![1, 0]) ▸ S.add_mem h01 h11)
      have := congr_fun (hker (mkf (pr 0 + pr 1)) Submodule.mem_top fun s hs ↦ by
        rcases hcase s with rfl | rfl | rfl | rfl <;>
          [exact map_zero _; exact False.elim (huS hs); exact False.elim (h01 hs);
           (ext k; fin_cases k <;> decide)]) 0
      revert this; decide
    · have := congr_fun (hker (mkf (pr 0)) Submodule.mem_top fun s hs ↦ by
        rcases hcase s with rfl | rfl | rfl | rfl <;>
          [exact map_zero _; exact False.elim (huS hs); (ext k; fin_cases k <;> decide);
           exact False.elim (h11 hs)]) 0
      revert this; decide
  exact ⟨isOrthonormalBasis_orthonormalBilinForm _,
    isNondegenerateRankCode_pi C (fun u hu ↦ hu LinearMap.id trivial)
    (fun v hv ↦ by ext i; simpa [Pi.single_apply] using hv LinearMap.id trivial (Pi.single i 1)),
    isMRDCode_iff.mpr ⟨fun h ↦ by
      simpa using congr_fun (LinearMap.congr_fun ((Submodule.eq_bot_iff _).mp h .id trivial)
        ![1, 0]) 0, by rw [hfinC, hd, Module.finrank_fin_fun]; norm_num⟩,
    hfinC, hd, fun hlrc ↦ by
      rcases hasRankLocality_iff.mp ((isRankLRC_iff.mp hlrc) ![1, 0]
        (fun h ↦ by simpa using congr_fun h 0)) with ⟨S, _, hS⟩
      exact hno_helper S hS, hno_helper⟩
/-- Over `GaloisField 2 2` of length `2`, `C = ⊤` is nondegenerate in every `(ZMod 2)`-basis
expansion and vector-MRD, yet not `2`-rank LRC (`arXiv:2607.24295v1`, `paper.tex:1275-1278`,
`\label{coro:localite_MRD}`). -/
theorem counterexample_cor_vec_mrd_locality_top :
    let B₂ := (Pi.basisFun (ZMod 2) (Fin 2)).orthonormalBilinForm
    let C : LinearCode (GaloisField 2 2) (Fin 2) := ⊤
    Module.finrank (ZMod 2) (GaloisField 2 2) = 2 ∧
      (∀ Γ : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2), IsNondegenerateRankCode B₂ B₂
        ((vecCodeToMatrixCode Γ (C.restrictScalars (ZMod 2))).map Matrix.toLin'.toLinearMap)) ∧
      IsVecMRDCode (ZMod 2) C ∧ Module.finrank (GaloisField 2 2) C = 2 ∧
      vecMinRankDist (ZMod 2) C = 1 ∧
      ¬ IsVecRankLRC (ZMod 2) C (Module.finrank (GaloisField 2 2) C) := by
  let C : LinearCode (GaloisField 2 2) (Fin 2) := ⊤
  have hfinC : Module.finrank (GaloisField 2 2) C = 2 := by rw [finrank_top, Module.finrank_fin_fun]
  have hd : vecMinRankDist (ZMod 2) C = 1 :=
    vecMinRankDist_eq_one_of_mem (c₀ := ![1, 0]) trivial 0 rfl (fun j ↦ by fin_cases j <;> simp)
  have hmrd : IsVecMRDCode (ZMod 2) C := by
    rw [isVecMRDCode_iff]; exact ⟨fun h ↦ one_ne_zero
      (congr_fun ((Submodule.eq_bot_iff _).mp h ![1, 0] trivial) 0),
      by rw [hfinC, hd, Fintype.card_fin]⟩
  refine ⟨GaloisField.finrank 2 (by decide), fun Γ ↦ isNondegenerate_vecCodeToMatrixCode Γ C
    (fun u hu ↦ funext fun j ↦ by
      simpa [Pi.single_apply, Algebra.smul_def] using hu (Pi.single j 1) trivial)
    ⟨0, ![1, 0], trivial, one_ne_zero⟩, hmrd, hfinC, hd, ?_⟩
  rw [isVecRankLRC_iff]; intro hlrc; let u : Fin 2 → ZMod 2 := ![1, 0]
  have hloc := hlrc u (fun h ↦ by simpa [u] using congr_fun h 0)
  rw [hasVecRankLocality_def] at hloc; rcases hloc with ⟨r', hr', B, hBrk, huB, hdim⟩
  rw [finrank_vecMatrixPuncture_appendVec_eq_iff] at hdim; rw [hfinC] at hr'
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  interval_cases r'
  · have h0 := hdim ![1, 0] trivial (by ext j; exact Fin.elim0 j); simp [u, Fin.sum_univ_two] at h0
  · have hb1 : B 1 0 = 1 := (hz2 (B 1 0)).resolve_left fun hb10 ↦ huB <|
      (hz2 (B 0 0)).elim (fun hb00 ↦ False.elim (by
        rw [show B = 0 by ext i j; fin_cases j; fin_cases i <;> assumption,
          Matrix.rank_zero] at hBrk; norm_num at hBrk))
      (fun hb01 ↦ (show u = B.transpose 0 by
        ext i; fin_cases i <;> [exact hb01.symm; exact hb10.symm]) ▸ Submodule.subset_span ⟨0, rfl⟩)
    let c : Fin 2 → GaloisField 2 2 := ![1, -(algebraMap (ZMod 2) (GaloisField 2 2) (B 0 0))]
    have hcu := hdim c trivial (by
      ext j; fin_cases j; simp [vecMatrixMul_apply, Fin.sum_univ_two, c, hb1, Algebra.smul_def])
    simp [u, c, Fin.sum_univ_two] at hcu
  · exact huB (Submodule.eq_top_of_finrank_eq ((by
      rw [show Set.range B.transpose = Set.range B.col from rfl,
        ← Matrix.rank_eq_finrank_span_cols, hBrk, Module.finrank_fin_fun] :
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B.transpose)) = _)) ▸
      Submodule.mem_top)
/-- Cyclic `3 × 3` permutation matrix over `ZMod 2` sending `![v₀, v₁, v₂]` to `![v₁, v₂, v₀]`. -/
def exFamilleMatrixA : Matrix (Fin 3) (Fin 3) (ZMod 2) := .of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
private def exFamilleParam :
    Matrix (Fin 3) (Fin 2) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin 3) (Fin 2 ⊕ Fin 2) (ZMod 2) where
  toFun M := matrixAppendCols M (exFamilleMatrixA * M)
  map_add' _ _ := by ext _ col; cases col <;> simp [Matrix.mul_add]
  map_smul' _ _ := by ext _ col; cases col <;> simp [Matrix.mul_smul]
@[simp] private lemma exFamilleParam_inl (M : Matrix (Fin 3) (Fin 2) (ZMod 2)) (i) (j) :
    exFamilleParam M i (Sum.inl j) = M i j := by simp [exFamilleParam]
@[simp] private lemma exFamilleParam_inr (M : Matrix (Fin 3) (Fin 2) (ZMod 2)) (i) (j) :
    exFamilleParam M i (Sum.inr j) = (exFamilleMatrixA * M) i j := by simp [exFamilleParam]
/-- The `6`-dimensional matrix code `{(M | A * M) | M ∈ (ZMod 2)^{3×2}}` for `exFamilleMatrixA`. -/
def exFamilleCode : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 2 ⊕ Fin 2) (ZMod 2)) :=
  LinearMap.range exFamilleParam
private lemma isUnit_exFamilleMatrixA : IsUnit exFamilleMatrixA := by
  refine ⟨⟨exFamilleMatrixA, Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ?_, ?_⟩, rfl⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> decide)
private def exFamilleEval (M : Matrix (Fin 3) (Fin 2) (ZMod 2)) (w : Fin 2 ⊕ Fin 2 → ZMod 2) :
    Fin 3 → ZMod 2 := fun i ↦ ∑ j : Fin 2, M i j * w (Sum.inl j) +
  ∑ j : Fin 2, (exFamilleMatrixA * M) i j * w (Sum.inr j)
private lemma sum_exFamilleParam_eq (M : Matrix (Fin 3) (Fin 2) (ZMod 2))
    (w : Fin 2 ⊕ Fin 2 → ZMod 2) (i : Fin 3) :
    ∑ c : Fin 2 ⊕ Fin 2, exFamilleParam M i c * w c = exFamilleEval M w i := by
  simp [exFamilleEval, Fintype.sum_sum_type]
private lemma exists_exFamille_witness :
    ∀ s : Fin 2 ⊕ Fin 2 → ZMod 2, s ≠ 0 → s ≠ Sum.elim ![1, 0] ![0, 1] →
      ∃ M ∈ ([Matrix.of ![![1, 0], ![1, 0], ![1, 0]], Matrix.of ![![0, 1], ![0, 1], ![0, 1]],
              Matrix.of ![![1, 1], ![0, 0], ![0, 0]], Matrix.of ![![1, 0], ![0, 0], ![0, 1]]] :
        List (Matrix (Fin 3) (Fin 2) (ZMod 2))),
        exFamilleEval M s = 0 ∧ exFamilleEval M (Sum.elim ![1, 0] ![0, 1]) ≠ 0 := by decide
/-- Left-multiplying only the right block `(C₁ | C₂) ↦ (C₁ | A⁻¹ * C₂)` changes matrix rank
(`arXiv:2607.24295v1`, `paper.tex:1003-1013`, `\label{ex:famille-localite-1}`). -/
theorem counterexample_ex_famille_not_rank_isometry :
    exFamilleMatrixA = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] ∧ IsUnit exFamilleMatrixA ∧
      exFamilleMatrixA * exFamilleMatrixAᵀ = 1 ∧ exFamilleMatrixAᵀ * exFamilleMatrixA = 1 ∧
      ∃ C₁ C₂ : Matrix (Fin 3) (Fin 2) (ZMod 2), (matrixAppendCols C₁ C₂).rank = 1 ∧
        (matrixAppendCols C₁ (exFamilleMatrixAᵀ * C₂)).rank = 2 := by
  let C₁ : Matrix (Fin 3) (Fin 2) (ZMod 2) := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
  let e₀ : Fin 3 → ZMod 2 := ![1, 0, 0]; let e₁ : Fin 3 → ZMod 2 := ![0, 1, 0]
  refine ⟨rfl, isUnit_exFamilleMatrixA, by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide, C₁, C₁, ?_, ?_⟩
  · rw [Matrix.rank_eq_finrank_span_cols, show Submodule.span (ZMod 2)
        (Set.range (matrixAppendCols C₁ C₁).col) = Submodule.span (ZMod 2) {e₀} from
      le_antisymm (Submodule.span_le.mpr fun _ ⟨c, hc⟩ ↦ hc ▸ Submodule.mem_span_singleton.mpr
        ⟨if c = .inl 0 ∨ c = .inr 0 then 1 else 0, by
          rcases c with j | j <;> fin_cases j <;> (ext i; fin_cases i <;> simp [C₁, e₀])⟩)
      (Submodule.span_mono (Set.singleton_subset_iff.mpr
        ⟨Sum.inl 0, by ext i; fin_cases i <;> simp [C₁, e₀]⟩)),
      finrank_span_singleton (fun h ↦ by simpa [e₀] using congr_fun h 0)]
  · have hinr (j : Fin 2) : (matrixAppendCols C₁ (exFamilleMatrixAᵀ * C₁)).col (Sum.inr j) =
        if j = 0 then e₁ else 0 := by
      fin_cases j <;> (ext i; simp only [col_apply, matrixAppendCols_inr]; fin_cases i <;> decide)
    rw [Matrix.rank_eq_finrank_span_cols, show Submodule.span (ZMod 2)
        (Set.range (matrixAppendCols C₁ (exFamilleMatrixAᵀ * C₁)).col) =
        Submodule.span (ZMod 2) (Set.range ![e₀, e₁]) from
      le_antisymm (Submodule.span_le.mpr fun _ ⟨c, hc⟩ ↦ hc ▸ by
        rcases c with j | j <;> fin_cases j
        · exact Submodule.subset_span ⟨0, by ext i; fin_cases i <;> simp [C₁, e₀]⟩
        · exact Set.mem_of_eq_of_mem (y := 0) (by ext i; fin_cases i <;> simp [C₁]) (zero_mem _)
        · exact Submodule.subset_span ⟨1, (hinr 0).symm⟩
        · exact Set.mem_of_eq_of_mem (y := 0) (hinr 1) (zero_mem _))
      (Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ by
        fin_cases k
        · exact Submodule.subset_span ⟨Sum.inl 0, by ext i; fin_cases i <;> simp [C₁, e₀]⟩
        · exact Submodule.subset_span ⟨Sum.inr 0, hinr 0⟩),
      finrank_span_eq_card (Fintype.linearIndependent_iff.mpr fun g hg k ↦ by
        fin_cases k <;> [simpa [Fin.sum_univ_two, e₀, e₁] using congr_fun hg 0;
          simpa [Fin.sum_univ_two, e₀, e₁] using congr_fun hg 1]), Fintype.card_fin]
/-- Over `ZMod 2` (`m = 3`, `n = 2`), `exFamilleCode` is nondegenerate of dimension `6`, yet
`u = Sum.elim ![1, 0] ![0, 1]` fails `1`-locality (`arXiv:2607.24295v1`, `paper.tex:1003-1013`,
`\label{ex:famille-localite-1}`). -/
theorem counterexample_ex_famille_localite_one :
    let B_dom := (Pi.basisFun (ZMod 2) (Fin 2 ⊕ Fin 2)).orthonormalBilinForm
    let B_cod := (Pi.basisFun (ZMod 2) (Fin 3)).orthonormalBilinForm
    (∀ X, X ∈ exFamilleCode ↔ ∃ M, matrixAppendCols M (exFamilleMatrixA * M) = X) ∧
      IsUnit exFamilleMatrixA ∧
      IsNondegenerateRankCode B_dom B_cod (exFamilleCode.map Matrix.toLin'.toLinearMap) ∧
      Module.finrank (ZMod 2) exFamilleCode = 6 ∧
      ¬ HasMatrixRankLocality exFamilleCode 1 (Sum.elim ![1, 0] ![0, 1]) ∧
      ¬ IsMatrixRankLRC exFamilleCode 1 := by
  have hnondeg := isNondegenerateRankCode_pi (exFamilleCode.map Matrix.toLin'.toLinearMap)
    (fun w hw ↦ by
      ext c; rcases c with j | j
      · have h0 := congr_fun (hw _ (Submodule.mem_map.mpr
          ⟨exFamilleParam (Matrix.single 0 j 1), ⟨_, rfl⟩, rfl⟩)) 0
        fin_cases j <;> simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_two, Fin.sum_univ_three, exFamilleMatrixA, Matrix.mul_apply] using h0
      · have h1 := congr_fun (hw _ (Submodule.mem_map.mpr
          ⟨exFamilleParam (Matrix.single 2 j 1), ⟨_, rfl⟩, rfl⟩)) 1
        fin_cases j <;> simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_two, Fin.sum_univ_three, exFamilleMatrixA, Matrix.mul_apply] using h1)
    (fun v hv ↦ by
      ext i; have h0 := hv _ (Submodule.mem_map.mpr
        ⟨exFamilleParam (Matrix.single i 0 1), ⟨_, rfl⟩, rfl⟩) (Pi.single (Sum.inl 0) 1)
      fin_cases i <;> simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_three, exFamilleMatrixA, Matrix.mul_apply] using h0)
  have hinj : Function.Injective exFamilleParam := fun M₁ M₂ h ↦ by
    ext i j; simpa using congr_fun (congr_fun h i) (Sum.inl j)
  let u : Fin 2 ⊕ Fin 2 → ZMod 2 := Sum.elim ![1, 0] ![0, 1]
  have hnot_u : ¬ HasMatrixRankLocality exFamilleCode 1 u := by
    rw [hasMatrixRankLocality_def]; rintro ⟨r', hr', B, hBrk, huB, hdim⟩
    have hker := finrank_matrixPuncture_appendVec_eq_imp exFamilleCode B u hdim
    interval_cases r'
    · have hMu := congr_fun (hker (exFamilleParam (Matrix.single 0 0 1)) ⟨_, rfl⟩
        (by ext i j; exact Fin.elim0 j)) 0
      rw [sum_exFamilleParam_eq] at hMu; revert hMu; decide
    · let s : Fin 2 ⊕ Fin 2 → ZMod 2 := B.transpose 0
      have hs0 : s ≠ 0 := fun h0 ↦ by
        rw [show B = 0 by ext c j; fin_cases j; exact congr_fun h0 c, Matrix.rank_zero] at hBrk
        norm_num at hBrk
      obtain ⟨M, _, hMs, hMu⟩ := exists_exFamille_witness s hs0
        (fun h : s = u ↦ huB (h ▸ Submodule.subset_span ⟨0, rfl⟩))
      have hMu0 := hker (exFamilleParam M) ⟨M, rfl⟩ (by
        ext i j; fin_cases j; rw [Matrix.mul_apply]
        exact (sum_exFamilleParam_eq M s i).trans (congr_fun hMs i))
      exact hMu (funext fun i ↦ (sum_exFamilleParam_eq M u i).symm.trans (congr_fun hMu0 i))
  exact ⟨fun _ ↦ Iff.rfl, isUnit_exFamilleMatrixA, hnondeg, by
    rw [exFamilleCode, LinearMap.finrank_range_of_inj hinj, Module.finrank_matrix,
      Fintype.card_fin, Fintype.card_fin, Module.finrank_self],
    hnot_u, fun hlrc ↦ hnot_u ((isMatrixRankLRC_def exFamilleCode 1 ▸ hlrc) u
      (fun h ↦ by simpa [u] using congr_fun h (Sum.inl 0)))⟩
private def lemShortenEval (p : ZMod 3 × ZMod 3) (u : Fin 3 → ZMod 3) : Fin 2 → ZMod 3 :=
  ![p.1 * (u 0 + u 1 + u 2), p.2 * u 0 + p.1 * u 2]
private def lemShortenParam :
    (ZMod 3 × ZMod 3) →ₗ[ZMod 3] ((Fin 3 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3)) where
  toFun p := { toFun := lemShortenEval p
               map_add' _ _ := by ext i; fin_cases i <;> simp [lemShortenEval] <;> ring
               map_smul' _ _ := by ext i; fin_cases i <;> simp [lemShortenEval] <;> ring }
  map_add' _ _ := by ext _ i; fin_cases i <;> simp [lemShortenEval] <;> ring
  map_smul' _ _ := by ext _ i; fin_cases i <;> simp [lemShortenEval] <;> ring
private def lemShortenHelper (u : Fin 3 → ZMod 3) : Fin 3 → ZMod 3 :=
  if u 0 = 0 then if u 1 = u 2 then ![0, 0, 1] else ![0, 1, 1]
  else if u 0 + u 1 + u 2 = 0 then if u 2 = 0 then ![1, 0, 0] else ![u 0, -u 0, u 2]
  else if u 0 + u 1 + u 2 + 1 = 0 then ![u 0, u 1 + 2, u 2] else ![u 0, u 1 + 1, u 2]
private lemma lemShortenHelper_props :
    (∀ u : Fin 3 → ZMod 3, u ≠ 0 → ∀ c : ZMod 3, c • lemShortenHelper u ≠ u) ∧
    (∀ u : Fin 3 → ZMod 3, u ≠ 0 → ∀ p : ZMod 3 × ZMod 3,
      lemShortenEval p (lemShortenHelper u) = 0 → lemShortenEval p u = 0) := by decide
/-- Two-dimensional code in `Hom(𝔽_3^3, 𝔽_3^2)` represented by matrices `[[a, a, a], [b, 0, a]]`. -/
def lemShortenCode : RankMetricCode (ZMod 3) (Fin 3 → ZMod 3) (Fin 2 → ZMod 3) :=
  LinearMap.range lemShortenParam
/-- One-dimensional subspace `span {![1, 0, 0]}` of `Fin 3 → ZMod 3`. -/
def lemShortenSubspaceS : Submodule (ZMod 3) (Fin 3 → ZMod 3) := .span (ZMod 3) {![1, 0, 0]}
/-- Complementary `2`-dimensional subspace `span {![0, 1, 0], ![0, 0, 1]}` of `Fin 3 → ZMod 3`. -/
def lemShortenSubspaceS' : Submodule (ZMod 3) (Fin 3 → ZMod 3) :=
  .span (ZMod 3) {![0, 1, 0], ![0, 0, 1]}
/-- Over `ZMod 3`, `lemShortenCode` is nondegenerate of dimension `2` and `1`-rank LRC, yet
`subspaceShorten lemShortenCode S S'` has dimension `1` and is not `1`-rank LRC
(`arXiv:2607.24295v1`, `paper.tex:1314-1335`, `\label{lemme_pour_singleton}`). -/
theorem counterexample_lemme_pour_singleton :
    let B_U := (Pi.basisFun (ZMod 3) (Fin 3)).orthonormalBilinForm
    let B_V := (Pi.basisFun (ZMod 3) (Fin 2)).orthonormalBilinForm
    IsOrthonormalBasis B_U (Pi.basisFun (ZMod 3) (Fin 3)) ∧
      IsOrthonormalBasis B_V (Pi.basisFun (ZMod 3) (Fin 2)) ∧
      IsNondegenerateRankCode B_U B_V lemShortenCode ∧
      Module.finrank (ZMod 3) lemShortenCode = 2 ∧ IsRankLRC lemShortenCode 1 ∧
      IsCompl lemShortenSubspaceS lemShortenSubspaceS' ∧
      Module.finrank (ZMod 3)
        (subspaceShorten lemShortenCode lemShortenSubspaceS lemShortenSubspaceS') = 1 ∧
      ¬ IsRankLRC (subspaceShorten lemShortenCode lemShortenSubspaceS lemShortenSubspaceS') 1 := by
  rcases lemShortenHelper_props with ⟨hnsmul, hker_dec⟩
  have hnondeg := isNondegenerateRankCode_pi lemShortenCode
    (fun u hu ↦ by
      have h01 := hu _ ⟨(0, 1), rfl⟩; have h10 := hu _ ⟨(1, 0), rfl⟩
      have h0 : u 0 = 0 := by simpa [lemShortenParam, lemShortenEval] using congr_fun h01 1
      have h2 : u 2 = 0 := by simpa [lemShortenParam, lemShortenEval] using congr_fun h10 1
      have h1 : u 1 = 0 := by simpa [lemShortenParam, lemShortenEval, h0, h2] using congr_fun h10 0
      ext j; fin_cases j <;> assumption)
    (fun v hv ↦ by
      ext i; fin_cases i <;>
        [simpa [lemShortenParam, lemShortenEval, Fin.sum_univ_two] using
           hv _ ⟨(1, 0), rfl⟩ ![0, 1, 0];
         simpa [lemShortenParam, lemShortenEval, Fin.sum_univ_two] using
           hv _ ⟨(0, 1), rfl⟩ ![1, 0, 0]])
  have hinj : Function.Injective lemShortenParam := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ Prod.ext
    (by simpa [lemShortenParam, lemShortenEval] using
      congr_fun (LinearMap.congr_fun h ![0, 1, 0]) 0)
    (by simpa [lemShortenParam, lemShortenEval] using
      congr_fun (LinearMap.congr_fun h ![1, 0, 0]) 1)
  have hlrc : IsRankLRC lemShortenCode 1 := by
    rw [isRankLRC_iff]; intro u hu; rw [hasRankLocality_iff]
    refine ⟨.span (ZMod 3) {lemShortenHelper u},
      finrank_span_le_card ({lemShortenHelper u} : Set _), ?_⟩
    rw [isHelperSpace_iff, finrank_subspacePuncture_sup_span_eq_iff]
    refine ⟨fun hus ↦ let ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hus; hnsmul u hu c hc, ?_⟩
    rintro _ ⟨p, rfl⟩ hfS; exact hker_dec u hu p (hfS _ (Submodule.subset_span rfl))
  have hS'_zero : ∀ x ∈ lemShortenSubspaceS', x 0 = 0 := fun x hx ↦
    Submodule.span_induction (by rintro y (rfl | rfl) <;> rfl) rfl
      (fun _ _ _ _ hy hz ↦ by simp [hy, hz]) (fun _ _ _ hy ↦ by simp [hy]) hx
  have hcompl : IsCompl lemShortenSubspaceS lemShortenSubspaceS' :=
    ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxS, hxS'⟩ ↦ by
      rcases Submodule.mem_span_singleton.mp hxS with ⟨c, rfl⟩
      simp [show c = 0 by simpa using hS'_zero _ hxS']),
     codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦
      (show x = x 0 • ![1, 0, 0] + (x 1 • ![0, 1, 0] + x 2 • ![0, 0, 1]) by
        ext i; fin_cases i <;> simp) ▸
      Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _
            (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))))⟩
  let uS : lemShortenSubspaceS := ⟨![1, 0, 0], Submodule.subset_span rfl⟩
  let φ₀ : lemShortenSubspaceS →ₗ[ZMod 3] (Fin 2 → ZMod 3) :=
    (lemShortenParam (0, 1)).domRestrict lemShortenSubspaceS
  have hφ₀_mem : φ₀ ∈ subspaceShorten lemShortenCode lemShortenSubspaceS lemShortenSubspaceS' :=
    mem_subspaceShorten_iff.mpr ⟨lemShortenParam (0, 1), ⟨(0, 1), rfl⟩,
      by ext ⟨x, hx⟩ i; have hx0 := hS'_zero x hx; fin_cases i <;>
        simp [lemShortenParam, lemShortenEval, hx0], rfl⟩
  have hshort_span : subspaceShorten lemShortenCode lemShortenSubspaceS lemShortenSubspaceS' =
      Submodule.span (ZMod 3) {φ₀} := by
    refine le_antisymm (fun ψ hψ ↦ ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hφ₀_mem))
    rcases mem_subspaceShorten_iff.mp hψ with ⟨_, ⟨⟨a, b⟩, rfl⟩, hfS', rfl⟩
    have ha : a = 0 := by
      simpa [lemShortenParam, lemShortenEval] using congr_fun
        (LinearMap.congr_fun hfS' ⟨![0, 1, 0], Submodule.subset_span (Set.mem_insert _ _)⟩) 0
    refine Submodule.mem_span_singleton.mpr ⟨b, ?_⟩
    ext ⟨x, hx⟩ i; rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    fin_cases i <;> simp [φ₀, lemShortenParam, lemShortenEval, ha, mul_comm b]
  refine ⟨isOrthonormalBasis_orthonormalBilinForm _, isOrthonormalBasis_orthonormalBilinForm _,
    hnondeg, by
    rw [lemShortenCode, LinearMap.finrank_range_of_inj hinj, finrank_prod, finrank_self], hlrc,
    hcompl, by rw [hshort_span, finrank_span_singleton (fun h0 ↦ by
      simpa [φ₀, uS, lemShortenParam, lemShortenEval] using
        congr_fun (LinearMap.congr_fun h0 uS) 1)], ?_⟩
  rw [isRankLRC_iff]; intro hshort
  rcases hasRankLocality_iff.mp
    (hshort uS (fun h ↦ by simpa [uS] using congr_fun (congr_arg Subtype.val h) 0)) with ⟨W, _, hW⟩
  have hφu := congr_fun ((finrank_subspacePuncture_sup_span_eq_iff _ _ _).mp
    (isHelperSpace_iff.mp hW).2 φ₀ hφ₀_mem fun ⟨w, hwS⟩ hwW ↦ by
      rcases Submodule.mem_span_singleton.mp hwS with ⟨c, rfl⟩
      by_cases hc : c = 0
      · rw [show (⟨c • ![1, 0, 0], hwS⟩ : lemShortenSubspaceS) = 0 by ext i; simp [hc], map_zero]
      · exact False.elim ((isHelperSpace_iff.mp hW).1 (by
          convert Submodule.smul_mem W c⁻¹ hwW; ext i; simp [uS, inv_mul_cancel₀ hc]))) 1
  simp [φ₀, uS, lemShortenParam, lemShortenEval] at hφu
private def thmSingletonParam :
    (ZMod 3 × (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3)) →ₗ[ZMod 3]
      ((Fin 4 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3)) where
  toFun p := { toFun u := ![p.1 * (u 0 + u 1 + u 2 + u 3),
                 p.2.1 0 * u 0 + p.2.1 1 * u 1 + p.2.1 2 * u 2 + p.1 * u 3,
                 p.2.2 0 * u 0 + p.2.2 1 * u 1 + p.2.2 2 * u 2 + p.1 * u 3]
               map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
               map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := by ext _ i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext _ i; fin_cases i <;> simp <;> ring
private def thmSingletonHelper (u : Fin 4 → ZMod 3) : Fin 4 → ZMod 3 :=
  if u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 then ![1, 0, 0, 0]
  else if u 0 + u 1 + u 2 + u 3 + 1 = 0 then ![u 0, u 1, u 2, u 3 + 2]
  else ![u 0, u 1, u 2, u 3 + 1]
private lemma thmSingletonHelper_props :
    (∀ u : Fin 4 → ZMod 3, u ≠ 0 → ∀ α : ZMod 3, α • thmSingletonHelper u ≠ u) ∧
    (∀ u : Fin 4 → ZMod 3, thmSingletonHelper u 0 + thmSingletonHelper u 1 +
      thmSingletonHelper u 2 + thmSingletonHelper u 3 ≠ 0) ∧
    (∀ u : Fin 4 → ZMod 3, ¬(u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0) →
      thmSingletonHelper u 0 = u 0 ∧ thmSingletonHelper u 1 = u 1 ∧
        thmSingletonHelper u 2 = u 2) := by decide
/-- Seven-dimensional code in `Hom(𝔽_3^4, 𝔽_3^3)` with `[[a,a,a,a],[b₀,b₁,b₂,a],[c₀,c₁,c₂,a]]`. -/
def thmSingletonCode : RankMetricCode (ZMod 3) (Fin 4 → ZMod 3) (Fin 3 → ZMod 3) :=
  LinearMap.range thmSingletonParam
/-- Over `ZMod 3`, `thmSingletonCode` is nondegenerate `[4×3, 7, 1]` and `1`-rank LRC, strictly
exceeding `rankSingletonLRCBound 4 3 7 1 = 0` (`arXiv:2607.24295v1`, `paper.tex:1338-1416`,
`\label{thm:singleton-lrc}`). -/
theorem counterexample_thm_singleton_lrc :
    let B_U := (Pi.basisFun (ZMod 3) (Fin 4)).orthonormalBilinForm
    let B_V := (Pi.basisFun (ZMod 3) (Fin 3)).orthonormalBilinForm
    IsOrthonormalBasis B_U (Pi.basisFun (ZMod 3) (Fin 4)) ∧
      IsOrthonormalBasis B_V (Pi.basisFun (ZMod 3) (Fin 3)) ∧
      IsNondegenerateRankCode B_U B_V thmSingletonCode ∧
      Module.finrank (ZMod 3) thmSingletonCode = 7 ∧ minRankDist thmSingletonCode = 1 ∧
      IsRankLRC thmSingletonCode 1 ∧
      rankSingletonLRCBound (Module.finrank (ZMod 3) (Fin 4 → ZMod 3))
        (Module.finrank (ZMod 3) (Fin 3 → ZMod 3)) (Module.finrank (ZMod 3) thmSingletonCode) 1 =
        0 ∧ ¬ ((minRankDist thmSingletonCode : ℤ) ≤
          rankSingletonLRCBound (Module.finrank (ZMod 3) (Fin 4 → ZMod 3))
            (Module.finrank (ZMod 3) (Fin 3 → ZMod 3))
            (Module.finrank (ZMod 3) thmSingletonCode) 1) := by
  have hnondeg := isNondegenerateRankCode_pi thmSingletonCode
    (fun u hu ↦ by
      have hk (k : Fin 3) : u k.castSucc = 0 := by
        have h := congr_fun (hu _ ⟨(0, Pi.single k 1, 0), rfl⟩) 1
        fin_cases k <;> simpa [thmSingletonParam] using h
      have h0 : u 0 = 0 := hk 0; have h1 : u 1 = 0 := hk 1; have h2 : u 2 = 0 := hk 2
      have h3 : u 3 = 0 := by
        simpa [thmSingletonParam, h0, h1, h2] using congr_fun (hu _ ⟨(1, 0, 0), rfl⟩) 0
      ext j; fin_cases j <;> assumption)
    (fun v hv ↦ by
      ext i; fin_cases i <;>
        [simpa [thmSingletonParam, Fin.sum_univ_three] using hv _ ⟨(1, 0, 0), rfl⟩ ![1, 0, 0, 0];
         simpa [thmSingletonParam, Fin.sum_univ_three] using
           hv _ ⟨(0, ![1, 0, 0], 0), rfl⟩ ![1, 0, 0, 0];
         simpa [thmSingletonParam, Fin.sum_univ_three] using
           hv _ ⟨(0, 0, ![1, 0, 0]), rfl⟩ ![1, 0, 0, 0]])
  have hinj : Function.Injective thmSingletonParam := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    have he0 := LinearMap.congr_fun h ![1, 0, 0, 0]; have he1 := LinearMap.congr_fun h ![0, 1, 0, 0]
    have he2 := LinearMap.congr_fun h ![0, 0, 1, 0]
    refine Prod.ext (by simpa [thmSingletonParam] using congr_fun he0 0) (Prod.ext ?_ ?_) <;>
      (ext j; fin_cases j <;> simp [thmSingletonParam] at he0 he1 he2 <;> tauto)
  have hfin : Module.finrank (ZMod 3) thmSingletonCode = 7 := by
    rw [thmSingletonCode, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
  have hd : minRankDist thmSingletonCode = 1 := minRankDist_eq_one_of_rank_one
    (C := thmSingletonCode) (v₀ := ![0, 1, 0]) (thmSingletonParam (0, ![1, 0, 0], 0)) ⟨_, rfl⟩
    (fun h ↦ by simpa using congr_fun h 1) (by
      ext v; simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
      exact ⟨by rintro ⟨u, rfl⟩; exact ⟨u 0, by ext k; fin_cases k <;> simp [thmSingletonParam]⟩,
        by rintro ⟨c, rfl⟩; exact ⟨![c, 0, 0, 0],
          by ext k; fin_cases k <;> simp [thmSingletonParam]⟩⟩)
  have hlrc : IsRankLRC thmSingletonCode 1 := by
    rcases thmSingletonHelper_props with ⟨hnsmul, hsum, hcoords⟩
    rw [isRankLRC_iff]; intro u hu; rw [hasRankLocality_iff]; let s := thmSingletonHelper u
    refine ⟨.span (ZMod 3) {s}, finrank_span_le_card ({s} : Set _), ?_⟩
    rw [isHelperSpace_iff, finrank_subspacePuncture_sup_span_eq_iff]
    refine ⟨fun hus ↦ let ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hus; hnsmul u hu α hα, ?_⟩
    rintro _ ⟨⟨a, b, c⟩, rfl⟩ hfS; have hs := hfS s (Submodule.subset_span rfl)
    have ha : a = 0 := (mul_eq_zero.mp
      (by simpa [thmSingletonParam] using congr_fun hs 0)).resolve_right (hsum u)
    by_cases h012 : u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0
    · rcases h012 with ⟨hu0, hu1, hu2⟩
      ext i; fin_cases i <;> simp [thmSingletonParam, ha, hu0, hu1, hu2]
    · rcases hcoords u h012 with ⟨hs0, hs1, hs2⟩; ext i; fin_cases i <;>
        [simp [thmSingletonParam, ha];
         simpa [thmSingletonParam, s, ha, hs0, hs1, hs2] using congr_fun hs 1;
         simpa [thmSingletonParam, s, ha, hs0, hs1, hs2] using congr_fun hs 2]
  have hbound : rankSingletonLRCBound (Module.finrank (ZMod 3) (Fin 4 → ZMod 3))
      (Module.finrank (ZMod 3) (Fin 3 → ZMod 3)) (Module.finrank (ZMod 3) thmSingletonCode) 1 = 0 :=
    by rw [finrank_fin_fun, finrank_fin_fun, hfin, rankSingletonLRCBound_def]; norm_num
  exact ⟨isOrthonormalBasis_orthonormalBilinForm _, isOrthonormalBasis_orthonormalBilinForm _,
    hnondeg, hfin, hd, hlrc, hbound, by rw [hd, hbound]; norm_num⟩
private noncomputable def corSingletonVecParam (ω : GaloisField 2 2) :
    (Fin 5 → GaloisField 2 2) →ₗ[GaloisField 2 2] (Fin 6 → GaloisField 2 2) where
  toFun v := ![v 0, ω * v 0, v 1, v 2, v 3, v 4]
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_left_comm]
@[simp] private lemma corSingletonVecParam_apply (ω : GaloisField 2 2) (v) :
    corSingletonVecParam ω v = ![v 0, ω * v 0, v 1, v 2, v 3, v 4] := by rfl
/-- Five-dimensional `GaloisField 2 2`-linear code `{![v 0, ω * v 0, v 1, v 2, v 3, v 4]}`. -/
noncomputable def corSingletonVecCode (ω : GaloisField 2 2) :
    LinearCode (GaloisField 2 2) (Fin 6) := LinearMap.range (corSingletonVecParam ω)
private lemma exists_galoisField_two_two_gen :
    ∃ ω : GaloisField 2 2, ω ∉ Set.range (algebraMap (ZMod 2) (GaloisField 2 2)) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _; by_contra hall; push Not at hall
  have hle := Fintype.card_le_of_surjective (algebraMap (ZMod 2) (GaloisField 2 2)) hall
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide), ZMod.card] at hle
  norm_num at hle
private lemma eq_zero_of_zmod_two_comb {ω : GaloisField 2 2}
    (hω : ω ∉ Set.range (algebraMap (ZMod 2) (GaloisField 2 2))) {x y : ZMod 2}
    (h : algebraMap (ZMod 2) (GaloisField 2 2) x +
      algebraMap (ZMod 2) (GaloisField 2 2) y * ω = 0) : x = 0 ∧ y = 0 := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) y with rfl | rfl
  · exact ⟨(algebraMap (ZMod 2) (GaloisField 2 2)).injective (by simpa using h), rfl⟩
  · simp only [map_one, one_mul] at h
    exact absurd ⟨-x, (map_neg _ x).trans (eq_neg_of_add_eq_zero_right h).symm⟩ hω
private def corVecPair0 (u : Fin 6 → ZMod 2) : ZMod 2 × ZMod 2 :=
  if u 0 = 1 ∧ u 1 = 0 then (0, 1) else (1, 0)
private def corVecPair1 (u : Fin 6 → ZMod 2) : ZMod 2 × ZMod 2 :=
  if (u 0 = 1 ∧ u 1 = 0) ∨ (u 0 = 0 ∧ u 1 = 1) then (1, 1) else (0, 1)
private def corVecB0 (u : Fin 6 → ZMod 2) : Fin 6 → ZMod 2 :=
  ![(corVecPair0 u).1, (corVecPair0 u).2, u 2, u 3, u 4, u 5]
private def corVecB1 (u : Fin 6 → ZMod 2) : Fin 6 → ZMod 2 :=
  ![(corVecPair1 u).1, (corVecPair1 u).2, u 2, u 3, u 4, u 5]
private lemma corVec_helpers_props :
    (∀ u : Fin 6 → ZMod 2, corVecPair0 u ≠ corVecPair1 u) ∧
    (∀ (u : Fin 6 → ZMod 2) (a₀ a₁ : ZMod 2),
      a₀ • corVecB0 u + a₁ • corVecB1 u = 0 → a₀ = 0 ∧ a₁ = 0) ∧
    (∀ u : Fin 6 → ZMod 2, ¬(u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 0) →
      ∀ a₀ a₁ : ZMod 2, a₀ • corVecB0 u + a₁ • corVecB1 u ≠ u) := by decide
/-- Over `GaloisField 2 2` over `ZMod 2`, there exist `ω` and a `(ZMod 2)`-basis `Γ` such that
`corSingletonVecCode ω` is nondegenerate `[6, 5, 1]`, `2`-rank LRC, exceeding `6 - 5 + 2 - ⌈5 / 2⌉`
(`arXiv:2607.24295v1`, `paper.tex:1443-1451`, `\label{coro:Singleton-lrc-fqm}`). -/
theorem counterexample_cor_singleton_lrc_fqm :
    let B₆ := (Pi.basisFun (ZMod 2) (Fin 6)).orthonormalBilinForm
    let B₂ := (Pi.basisFun (ZMod 2) (Fin 2)).orthonormalBilinForm
    ∃ (ω : GaloisField 2 2) (Γ : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2)),
      let C := corSingletonVecCode ω
      ω ∉ Set.range (algebraMap (ZMod 2) (GaloisField 2 2)) ∧
        IsNondegenerateRankCode B₆ B₂
          ((vecCodeToMatrixCode Γ (C.restrictScalars (ZMod 2))).map Matrix.toLin'.toLinearMap) ∧
        Module.finrank (GaloisField 2 2) C = 5 ∧ vecMinRankDist (ZMod 2) C = 1 ∧
        IsVecRankLRC (ZMod 2) C 2 ∧ ¬ ((vecMinRankDist (ZMod 2) C : ℤ) ≤
          (Fintype.card (Fin 6) : ℤ) - (Module.finrank (GaloisField 2 2) C : ℤ) + 2 -
            ⌈(Module.finrank (GaloisField 2 2) C : ℚ) / (2 : ℚ)⌉) := by
  obtain ⟨ω, hω⟩ := exists_galoisField_two_two_gen
  have hli : LinearIndependent (ZMod 2) ![(1 : GaloisField 2 2), ω] :=
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      rcases eq_zero_of_zmod_two_comb hω
        (by simpa [Fin.sum_univ_two, Algebra.smul_def] using hg) with ⟨h0, h1⟩
      fin_cases i <;> assumption
  let Γ : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2) := basisOfLinearIndependentOfCardEqFinrank
    hli (by rw [Fintype.card_fin, GaloisField.finrank 2 (by decide)])
  let C : LinearCode (GaloisField 2 2) (Fin 6) := corSingletonVecCode ω
  have hinj : Function.Injective (corSingletonVecParam ω) := fun v₁ v₂ h ↦ by
    ext j; fin_cases j <;> [exact congr_fun h 0; exact congr_fun h 2; exact congr_fun h 3;
      exact congr_fun h 4; exact congr_fun h 5]
  have hfinC : Module.finrank (GaloisField 2 2) C = 5 :=
    (LinearMap.finrank_range_of_inj hinj).trans (Module.finrank_fin_fun _)
  have hd : vecMinRankDist (ZMod 2) C = 1 :=
    vecMinRankDist_eq_one_of_mem (c₀ := corSingletonVecParam ω ![0, 1, 0, 0, 0])
      ⟨![0, 1, 0, 0, 0], rfl⟩ 2 rfl (fun j ↦ by fin_cases j <;> simp)
  have hnondeg := isNondegenerate_vecCodeToMatrixCode Γ C (fun u hu ↦ by
    have h01 := hu (corSingletonVecParam ω ![1, 0, 0, 0, 0]) ⟨_, rfl⟩
    rcases eq_zero_of_zmod_two_comb hω
      (by simpa [Fin.sum_univ_six, Algebra.smul_def] using h01) with ⟨h0, h1⟩
    have hk (k : Fin 4) : u k.succ.succ = 0 := by
      have h := hu (corSingletonVecParam ω (Pi.single k.succ 1)) ⟨_, rfl⟩
      fin_cases k <;> simpa [Fin.sum_univ_six, Algebra.smul_def] using h
    ext j; fin_cases j <;> [exact h0; exact h1; exact hk 0; exact hk 1; exact hk 2; exact hk 3])
    ⟨2, corSingletonVecParam ω ![0, 1, 0, 0, 0], ⟨_, rfl⟩, one_ne_zero⟩
  refine ⟨ω, Γ, hω, hnondeg, hfinC, hd, ?_, by rw [hd, hfinC, Fintype.card_fin]; norm_num⟩
  rcases corVec_helpers_props with ⟨hp_ne, hli_pair, hnmem_pair⟩
  rw [isVecRankLRC_iff]; intro u hu; rw [hasVecRankLocality_def]
  by_cases htail : u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 0
  · rcases htail with ⟨hu2, hu3, hu4, hu5⟩
    let b : Fin 6 → ZMod 2 := if u 1 = 0 then ![0, 1, 0, 0, 0, 0] else ![1, 0, 0, 0, 0, 0]
    let B : Matrix (Fin 6) (Fin 1) (ZMod 2) := Matrix.of fun i _ ↦ b i
    have hrng (f : Fin 1 → Fin 6 → ZMod 2) : Set.range f = {f 0} := by
      ext x; exact ⟨by rintro ⟨j, rfl⟩; fin_cases j; rfl, by rintro rfl; exact ⟨0, rfl⟩⟩
    refine ⟨1, by decide, B, ?_, ?_, ?_⟩
    · rw [Matrix.rank_eq_finrank_span_cols, hrng B.col, show B.col 0 = b from rfl]
      exact finrank_span_singleton ((by decide : ∀ y : ZMod 2, (if y = 0 then
        (![0, 1, 0, 0, 0, 0] : Fin 6 → ZMod 2) else ![1, 0, 0, 0, 0, 0]) ≠ 0) (u 1))
    · rw [hrng B.transpose, show B.transpose 0 = b from rfl, Submodule.mem_span_singleton]
      exact fun ⟨a, ha⟩ ↦ (by decide : ∀ w : Fin 6 → ZMod 2, w ≠ 0 → w 2 = 0 → w 3 = 0 →
        w 4 = 0 → w 5 = 0 → ∀ a : ZMod 2,
        a • (if w 1 = 0 then ![0, 1, 0, 0, 0, 0] else ![1, 0, 0, 0, 0, 0]) ≠ w)
        u hu hu2 hu3 hu4 hu5 a ha
    · rw [finrank_vecMatrixPuncture_appendVec_eq_iff]; rintro _ ⟨v, rfl⟩ hcB
      have hv0 : v 0 = 0 := by
        have h0 := congr_fun hcB 0; by_cases hu1 : u 1 = 0
        · exact (mul_eq_zero.mp (by simpa [vecMatrixMul_apply, B, b, hu1, Fin.sum_univ_six]
            using h0)).resolve_left fun h ↦ hω ⟨0, (map_zero _).trans h.symm⟩
        · simpa [vecMatrixMul_apply, B, b, hu1, Fin.sum_univ_six] using h0
      simp [hv0, hu2, hu3, hu4, hu5, Fin.sum_univ_six]
  · let B : Matrix (Fin 6) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ ![corVecB0 u, corVecB1 u] j i
    refine ⟨2, le_rfl, B, ?_, ?_, ?_⟩
    · rw [Matrix.rank_eq_finrank_span_cols, show Set.range B.col = Set.range
        ![corVecB0 u, corVecB1 u] by ext x; simp only [Set.mem_range, Fin.exists_fin_two]; rfl,
        finrank_span_eq_card (Fintype.linearIndependent_iff.mpr fun g hg k ↦ by
          have := hli_pair u (g 0) (g 1) (by simpa [Fin.sum_univ_two] using hg)
          fin_cases k <;> [exact this.1; exact this.2]), Fintype.card_fin]
    · rw [show Set.range B.transpose = {corVecB0 u, corVecB1 u} by
        ext x; exact ⟨by rintro ⟨j, rfl⟩; fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl],
          by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩, Submodule.mem_span_pair]
      exact fun ⟨a₀, a₁, hab⟩ ↦ hnmem_pair u htail a₀ a₁ hab
    · rw [finrank_vecMatrixPuncture_appendVec_eq_iff]; rintro _ ⟨v, rfl⟩ hcB
      have hcol0 := congr_fun hcB 0; have hcol1 := congr_fun hcB 1
      simp only [vecMatrixMul_apply, B, corVecB0, corVecB1, corSingletonVecParam_apply,
        Fin.sum_univ_six, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Algebra.smul_def] at hcol0 hcol1
      have hdiff : (algebraMap (ZMod 2) (GaloisField 2 2) ((corVecPair0 u).1 - (corVecPair1 u).1) +
          algebraMap (ZMod 2) (GaloisField 2 2) ((corVecPair0 u).2 - (corVecPair1 u).2) * ω) *
          v 0 = 0 := by
        have hsub := sub_eq_zero.mpr (hcol0.trans hcol1.symm)
        rw [map_sub, map_sub]; linear_combination hsub
      have hv0 : v 0 = 0 := (mul_eq_zero.mp hdiff).resolve_left fun h0 ↦ by
        rcases eq_zero_of_zmod_two_comb hω h0 with ⟨hd1, hd2⟩
        exact hp_ne u (Prod.ext (sub_eq_zero.mp hd1) (sub_eq_zero.mp hd2))
      simp only [corSingletonVecParam_apply, Fin.sum_univ_six, Algebra.smul_def]
      simpa [hv0, add_assoc] using hcol0

/-- Over `GaloisField 2 4 / ZMod 2` (`m = 4`, `r = 1`), `τ^3` is L-`2^2`-partially scattered of
index `0` even though `3 < 4` and `¬ (3 ∣ 2)`
(`arXiv:2607.24295v1`, `paper.tex:1596`, `\label{ex:desarguian}`). -/
theorem counterexample_ex_desarguesian_monomial_partially_scattered :
    IsPartiallyScatteredZero (fixedSubfield (ZMod 2) (GaloisField 2 4) 2)
      ((OreExtension.X : OrePoly (ZMod 2) (GaloisField 2 4)) ^ 3) ∧
      3 < finrank (ZMod 2) (GaloisField 2 4) ∧ ¬ (3 ∣ 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := Module.finite_of_finite (ZMod 2) (M := GaloisField 2 4)
  have hdim : finrank (ZMod 2) (GaloisField 2 4) = 4 := GaloisField.finrank 2 (by decide)
  refine ⟨(isPartiallyScatteredZero_X_pow_iff (F := ZMod 2) (K := GaloisField 2 4) (r := 1)
    (t := 3)).mpr (by rw [hdim]; decide), by rw [hdim]; decide, by decide⟩

end Papers.arxiv_2607_24295
