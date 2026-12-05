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

public import Papers.arxiv_2607_24295.LocalityDefs
public import Papers.arxiv_2607_24295.PuncturingAndShortening

/-!
# Information Spaces and Locality of Maximum Rank Distance Codes
Information spaces, Singleton bounds, trace and Euclidean duality, local recoverability, uniform
local subspace coverings, and locality lower bounds for Maximum Rank Distance (MRD) codes in the
homomorphism and extension-field vector frameworks (`arXiv:2607.24295v1`, Subsections 4.5--4.6:
`\label{thm:morphisme_Singleton}`, `\label{infospace_dist}`, `\label{equiv mot dual}`,
`\label{lem:info_space_dim_k}`, `\label{coro:info_space_MRD}`, `\label{coro:localite_MRD}`).
-/

public section

namespace Papers.arxiv_2607_24295
open LinearMap (BilinForm)
open Submodule (span euclideanDual subset_span eq_top_of_finrank_eq)
open Module Matrix TauCeti
section SubspaceHelpers
private lemma exists_linearMap_extend {K₀ M N : Type*} [Field K₀] [AddCommGroup M] [Module K₀ M]
    [AddCommGroup N] [Module K₀ N] (W : Submodule K₀ M) (f : W →ₗ[K₀] N) : ∃ g : M →ₗ[K₀] N,
    g.domRestrict W = f := by
  obtain ⟨W', hc⟩ := Submodule.exists_isCompl W
  refine ⟨LinearMap.coprod f 0 ∘ₗ (Submodule.prodEquivOfIsCompl W W' hc).symm.toLinearMap, ?_⟩
  ext w; change (LinearMap.coprod f 0) ((Submodule.prodEquivOfIsCompl W W' hc).symm w.1) = f w
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left W W' hc w]; simp
variable {F U : Type*} [Field F] [AddCommGroup U] [Module F U] [FiniteDimensional F U]
private lemma finrank_sup_span_singleton_of_notMem {S : Submodule F U} {u : U} (hu : u ∉ S) :
    finrank F (S ⊔ span F {u} : Submodule F U) = finrank F S + 1 := by
  have hu0 : u ≠ 0 := fun h0 ↦ hu (h0 ▸ S.zero_mem)
  have hdisj : Disjoint S (span F {u}) := Submodule.disjoint_def.mpr fun x hxS hxu ↦ by
    rcases Submodule.mem_span_singleton.mp hxu with ⟨c, rfl⟩; by_cases hc : c = 0; · simp [hc]
    · exact False.elim (hu (by simpa [hc] using S.smul_mem c⁻¹ hxS))
  have h := Submodule.finrank_sup_add_finrank_inf_eq S (span F {u})
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hu0] at h; exact h
private lemma exists_superset_subspace_finrank_eq {W : Submodule F U} {s : ℕ} (hWs : finrank F W ≤
    s) (hsU : s ≤ finrank F U) : ∃ S : Submodule F U, W ≤ S ∧ finrank F S = s := by
  suffices ∀ d : ℕ, ∀ W : Submodule F U, s - finrank F W = d → finrank F W ≤ s →
      ∃ S : Submodule F U, W ≤ S ∧ finrank F S = s from this _ W rfl hWs
  intro d; induction d with
  | zero => intro W _ _; exact ⟨W, le_rfl, by omega⟩
  | succ d ih =>
    intro W _ _; have hlt : finrank F W < finrank F U := by omega
    have ⟨x, hx⟩ : ∃ x : U, x ∉ W := by
      by_contra! hall; have htop : W = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
      rw [htop, finrank_top] at hlt; exact hlt.false
    have := finrank_sup_span_singleton_of_notMem hx
    obtain ⟨S, hW'S, hS⟩ := ih (W ⊔ span F {x}) (by omega) (by omega)
    exact ⟨S, le_sup_left.trans hW'S, hS⟩
private lemma exists_hyperplane_notMem_of_mem {W : Submodule F U} {u : U} (huW : u ∈ W) (hu0 : u ≠
    0) : ∃ S : Submodule F U, S ≤ W ∧ u ∉ S ∧ finrank F S + 1 = finrank F W := by
  let uW : W := ⟨u, huW⟩
  have huW0 : uW ≠ 0 := fun h ↦ hu0 (congr_arg Subtype.val h)
  obtain ⟨SW, hc⟩ := Submodule.exists_isCompl (span F {uW})
  refine ⟨SW.map W.subtype, Submodule.map_subtype_le W SW, fun ⟨⟨x, hxW⟩, hxSW, hxu⟩ ↦ ?_, ?_⟩
  · have hmem : uW ∈ span F {uW} ⊓ SW := ⟨subset_span rfl, (Subtype.ext (hxu : x = u) : (⟨x, hxW⟩ :
      W) = uW) ▸ hxSW⟩
    rw [hc.disjoint.eq_bot, Submodule.mem_bot] at hmem; exact huW0 hmem
  · have hsum := Submodule.finrank_add_eq_of_isCompl hc
    rw [finrank_span_singleton huW0] at hsum; rw [Submodule.finrank_map_subtype_eq]; omega
end SubspaceHelpers
/-! ### Subsection 4.5: Information spaces and homomorphism MRD codes -/
section HomMRD
variable {F U V : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
/-- For an MRD code `C ⊆ Hom(U, V)`, `max (dim_F V) (dim_F U)` divides `dim_F C`. -/
theorem IsMRDCode.max_dvd_finrank {C : RankMetricCode F U V} (h : IsMRDCode C) : max (finrank F V)
    (finrank F U) ∣ finrank F C :=
  ⟨min (finrank F V) (finrank F U) - minRankDist C + 1, (isMRDCode_iff.mp h).2⟩
private lemma subspacePuncture_eq_top_of_le {C : RankMetricCode F U V} {W T : Submodule F U} (hWT :
    W ≤ T) (hT : subspacePuncture T C = ⊤) : subspacePuncture W C = ⊤ := by
  rw [eq_top_iff]; intro ψ _; obtain ⟨g, rfl⟩ := exists_linearMap_extend W ψ
  rcases mem_subspacePuncture_iff.mp (hT ▸ Submodule.mem_top : g.domRestrict T ∈ _) with ⟨f, hfC,
    hfT⟩
  exact mem_subspacePuncture_iff.mpr ⟨f, hfC, by ext w; exact LinearMap.congr_fun hfT ⟨w, hWT w.2⟩⟩
variable [FiniteDimensional F U] [FiniteDimensional F V]
/-- Every subspace `S ≤ U` preserving `dim_F C` under puncturing contains an information space. -/
theorem exists_isInformationSpace_le {C : RankMetricCode F U V} {S : Submodule F U} (hS : finrank F
    (subspacePuncture S C) = finrank F C) : ∃ S₀ ≤ S, IsInformationSpace C S₀ := by
  suffices ∀ n : ℕ, ∀ S : Submodule F U, finrank F S = n →
      finrank F (subspacePuncture S C) = finrank F C →
      ∃ S₀ ≤ S, IsInformationSpace C S₀ from this _ S rfl hS
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hSn hSdim; by_cases hinfo : IsInformationSpace C S; · exact ⟨S, le_rfl, hinfo⟩
    rw [isInformationSpace_iff, not_and, not_forall] at hinfo
    obtain ⟨S', hS'⟩ := hinfo hSdim; rw [not_imp, not_lt] at hS'
    obtain ⟨S₀, hS₀, hS₀i⟩ := ih _ (hSn ▸ Submodule.finrank_lt_finrank_of_lt hS'.1) S' rfl
      (le_antisymm (finrank_subspacePuncture_le S' C) hS'.2)
    exact ⟨S₀, hS₀.trans hS'.1.le, hS₀i⟩
/-- Every rank-metric code `C ⊆ Hom(U, V)` admits at least one information space `S ≤ U`. -/
theorem exists_isInformationSpace (C : RankMetricCode F U V) : ∃ S : Submodule F U,
    IsInformationSpace C S :=
  let ⟨S₀, _, hS₀⟩ := exists_isInformationSpace_le (finrank_subspacePuncture_top C); ⟨S₀, hS₀⟩
private lemma finrank_le_mul_of_finrank_subspacePuncture_eq {C : RankMetricCode F U V} {S :
    Submodule F U} (hS : finrank F (subspacePuncture S C) = finrank F C) : finrank F C ≤ finrank F V
    * finrank F S := by
  rw [← hS, mul_comm, ← finrank_hom]; exact Submodule.finrank_le (subspacePuncture S C)
/-- Any information space `S ≤ U` for `C ⊆ Hom(U, V)` satisfies `dim_F C ≤ dim_F V * dim_F S`. -/
theorem finrank_le_mul_finrank_of_isInformationSpace {C : RankMetricCode F U V} {S : Submodule F U}
    (hS : IsInformationSpace C S) : finrank F C ≤ finrank F V * finrank F S :=
  finrank_le_mul_of_finrank_subspacePuncture_eq (isInformationSpace_iff.mp hS).1
/-- Any subspace `S ≤ U` with `dim_F π_S(C) = dim_F C` is a helper space for every `u ∉ S`. -/
theorem isHelperSpace_of_finrank_subspacePuncture_eq {C : RankMetricCode F U V} {S : Submodule F U}
    {u : U} (hS : finrank F (subspacePuncture S C) = finrank F C) (hu : u ∉ S) : IsHelperSpace C u S
    := by
  have := finrank_subspacePuncture_mono (le_sup_left : S ≤ S ⊔ span F {u}) C
  have := finrank_subspacePuncture_le (S ⊔ span F {u}) C; exact isHelperSpace_iff.mpr ⟨hu, by omega⟩
/-- Any subspace `S ≤ U` containing an information space `S₀ ≤ S` is a helper space for `u ∉ S`. -/
theorem isHelperSpace_of_isInformationSpace_le {C : RankMetricCode F U V} {S₀ S : Submodule F U} {u
    : U} (hS₀S : S₀ ≤ S) (hS₀ : IsInformationSpace C S₀) (hu : u ∉ S) : IsHelperSpace C u S := by
  have := finrank_subspacePuncture_mono hS₀S C; have := finrank_subspacePuncture_le S C
  have := (isInformationSpace_iff.mp hS₀).1
  exact isHelperSpace_of_finrank_subspacePuncture_eq (by omega) hu
/-- An information space `S ≤ U` for `C` is a helper space for every `u ∉ S`. -/
theorem IsInformationSpace.isHelperSpace {C : RankMetricCode F U V} {S : Submodule F U} {u : U} (hS
    : IsInformationSpace C S) (hu : u ∉ S) : IsHelperSpace C u S :=
  isHelperSpace_of_isInformationSpace_le le_rfl hS hu
private lemma finrank_le_singleton_of_ne_bot {C : RankMetricCode F U V} (hC : C ≠ ⊥) : finrank F C ≤
    finrank F V * (finrank F U - minRankDist C + 1) := by
  have := one_le_minRankDist hC; have := minRankDist_le_finrank_left (C := C)
  obtain ⟨S, -, hS⟩ := exists_superset_subspace_finrank_eq (W := (⊥ : Submodule F U)) (s := finrank
    F U - minRankDist C + 1) (by simp) (by omega)
  exact hS ▸ finrank_le_mul_of_finrank_subspacePuncture_eq
    (finrank_subspacePuncture_eq_of_le_minRankDist (C := C) le_rfl (W := S) (by omega))
/-- Singleton bound for nonzero homomorphism rank-metric codes `C ⊆ Hom(U, V)`. -/
theorem thm_morphisme_Singleton {C : RankMetricCode F U V} (hC : C ≠ ⊥) : finrank F C ≤ max (finrank
    F V) (finrank F U) * (min (finrank F V) (finrank F U) - minRankDist C + 1) := by
  rcases le_total (finrank F U) (finrank F V) with hmn | hmn
  · rw [max_eq_left hmn, min_eq_right hmn]; exact finrank_le_singleton_of_ne_bot hC
  · have := isPerfPair_orthonormalBilinForm (finBasis F U)
    have := isPerfPair_orthonormalBilinForm (finBasis F V)
    let φ := homAdjoint (finBasis F U).orthonormalBilinForm (finBasis F V).orthonormalBilinForm
    have hφ : IsRankLinearIsometry φ := isRankLinearIsometry_iff.mpr (rankWeight_homAdjoint _ _)
    have hEq : AreEquivalentRankCodes C (C.map φ) := (areEquivalentRankCodes_def C (C.map φ)).mpr
      ⟨φ, hφ, rfl⟩
    obtain ⟨f₀, hf₀C, hf₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    have hC' : C.map φ ≠ ⊥ := fun hbot ↦ hf₀ (hφ.injective ((Submodule.mem_bot _).mp (hbot ▸
      Submodule.mem_map_of_mem hf₀C) |>.trans (map_zero φ).symm))
    rw [max_eq_right hmn, min_eq_left hmn, hEq.finrank_eq, hEq.minRankDist_eq]
    exact finrank_le_singleton_of_ne_bot hC'
private lemma finrank_pos_of_code_ne_bot {C : RankMetricCode F U V} (hC : C ≠ ⊥) : 0 < finrank F U ∧
    0 < finrank F V := by
  have hpos := Nat.pos_of_ne_zero fun h0 ↦ hC (Submodule.finrank_eq_zero.mp h0)
  have hle : finrank F C ≤ finrank F U * finrank F V := finrank_hom (F := F) (U := U) (V := V) ▸
    Submodule.finrank_le C
  exact ⟨Nat.pos_of_ne_zero fun hU ↦ by rw [hU, zero_mul, Nat.le_zero] at hle; exact hpos.ne' hle,
    Nat.pos_of_ne_zero fun hV ↦ by rw [hV, mul_zero, Nat.le_zero] at hle; exact hpos.ne' hle⟩
/-- An MRD code `C ⊆ Hom(U, V)` is proper (`C ≠ ⊤`) if and only if `2 ≤ minRankDist C`. -/
theorem IsMRDCode.ne_top_iff_two_le_minRankDist {C : RankMetricCode F U V} (hMRD : IsMRDCode C) : C
    ≠ ⊤ ↔ 2 ≤ minRankDist C := by
  rcases isMRDCode_iff.mp hMRD with ⟨hC, hk⟩; obtain ⟨_, hV⟩ := finrank_pos_of_code_ne_bot hC
  have := one_le_minRankDist hC
  have := le_min (minRankDist_le_finrank_right (C := C)) minRankDist_le_finrank_left
  have htop : C = ⊤ ↔ finrank F C = finrank F U * finrank F V :=
    ⟨fun h ↦ by rw [h, finrank_top, finrank_hom],
      fun h ↦ eq_top_of_finrank_eq (h.trans finrank_hom.symm)⟩
  have hmul : max (finrank F V) (finrank F U) *
      min (finrank F V) (finrank F U) = finrank F U * finrank F V := by
    rcases le_total (finrank F U) (finrank F V) with h | h
    · rw [max_eq_left h, min_eq_right h, mul_comm]
    · rw [max_eq_right h, min_eq_left h]
  have hmax := lt_of_lt_of_le hV (le_max_left _ (finrank F U)); rw [ne_eq, htop, ← hmul, hk]
  refine ⟨fun hne ↦ ?_, fun hd2 heq ↦ by have := Nat.eq_of_mul_eq_mul_left hmax heq; omega⟩
  by_contra! hlt; exact hne (by rw [show minRankDist C = 1 by omega]; congr 1; omega)
/-- Subspaces of dimension `n - min(m, n) + k / max(m, n)` contain information spaces (`4.22`). -/
theorem prop_infospace_dist {C : RankMetricCode F U V} (hMRD : IsMRDCode C) {S : Submodule F U} (hS
    : finrank F S = finrank F U - min (finrank F V) (finrank F U) + finrank F C / max (finrank F V)
    (finrank F U)) : finrank F (subspacePuncture S C) = finrank F C ∧ ∃ S₀ ≤ S, IsInformationSpace C
    S₀ := by
  rcases isMRDCode_iff.mp hMRD with ⟨hC, hk⟩; obtain ⟨_, hV⟩ := finrank_pos_of_code_ne_bot hC
  have := minRankDist_le_finrank_left (C := C); have := minRankDist_le_finrank_right (C := C)
  have hdim : finrank F (subspacePuncture S C) = finrank F C := by
    refine finrank_subspacePuncture_eq_of_le_minRankDist le_rfl ?_
    rw [hS, hk, Nat.mul_div_right _ (lt_of_lt_of_le hV (le_max_left _ _))]
    rcases le_total (finrank F U) (finrank F V) with h | h
    · rw [min_eq_right h]; omega
    · rw [min_eq_left h]; omega
  exact ⟨hdim, exists_isInformationSpace_le hdim⟩
private lemma mrd_div_eq_of_le {C : RankMetricCode F U V} (hMRD : IsMRDCode C) (hmn : finrank F U ≤
    finrank F V) : 0 < finrank F U ∧ 0 < finrank F V ∧ minRankDist C ≤ finrank F U ∧ finrank F C /
    finrank F V = finrank F U - minRankDist C + 1 ∧ finrank F V * (finrank F C / finrank F V) =
    finrank F C := by
  rcases isMRDCode_iff.mp hMRD with ⟨hC, hk⟩; obtain ⟨hU, hV⟩ := finrank_pos_of_code_ne_bot hC
  rw [max_eq_left hmn, min_eq_right hmn] at hk
  have hdiv : finrank F C / finrank F V = finrank F U - minRankDist C + 1 := by
    rw [hk, Nat.mul_div_right _ hV]
  exact ⟨hU, hV, minRankDist_le_finrank_left, hdiv, by rw [hdiv, ← hk]⟩
/-- Puncturing an MRD code (`dim_F U ≤ dim_F V`) onto a `(dim_F C / dim_F V)`-space equals `⊤`. -/
theorem subspacePuncture_eq_top_of_isMRDCode {C : RankMetricCode F U V} (hMRD : IsMRDCode C) (hmn :
    finrank F U ≤ finrank F V) {S : Submodule F U} (hS : finrank F S = finrank F C / finrank F V) :
    subspacePuncture S C = ⊤ := by
  obtain ⟨-, -, _, hdiv, hmul⟩ := mrd_div_eq_of_le hMRD hmn; apply eq_top_of_finrank_eq
  rw [finrank_subspacePuncture_eq_of_le_minRankDist le_rfl (by omega), finrank_hom, hS, mul_comm,
    hmul]
/-- Every `(dim_F C / dim_F V)`-subspace `S ≤ U` is an information space for an MRD code. -/
theorem isInformationSpace_of_isMRDCode {C : RankMetricCode F U V} (hMRD : IsMRDCode C) (hmn :
    finrank F U ≤ finrank F V) {S : Submodule F U} (hS : finrank F S = finrank F C / finrank F V) :
    IsInformationSpace C S := by
  obtain ⟨-, hV, _, hdiv, hmul⟩ := mrd_div_eq_of_le hMRD hmn; refine isInformationSpace_iff.mpr
    ⟨finrank_subspacePuncture_eq_of_le_minRankDist le_rfl (by omega), fun S' hS' ↦ ?_⟩
  have hle : finrank F (subspacePuncture S' C) ≤ finrank F V * finrank F S' :=
    by rw [mul_comm, ← finrank_hom]; exact Submodule.finrank_le (subspacePuncture S' C)
  exact hle.trans_lt (hmul ▸ Nat.mul_lt_mul_of_pos_left (hS ▸ Submodule.finrank_lt_finrank_of_lt
    hS') hV)
/-- Every `(dim_F C / dim_F V)`-subspace `S ≤ U` excluding `u` is a helper space for an MRD code. -/
theorem isHelperSpace_of_isMRDCode {C : RankMetricCode F U V} (hMRD : IsMRDCode C) (hmn : finrank F
    U ≤ finrank F V) {u : U} {S : Submodule F U} (hS : finrank F S = finrank F C / finrank F V) (hu
    : u ∉ S) : IsHelperSpace C u S := (isInformationSpace_of_isMRDCode hMRD hmn hS).isHelperSpace hu
/-- Every proper MRD code `C ≠ ⊤` (`dim_F U ≤ dim_F V`) is `(dim_F C / dim_F V)`-rank LRC. -/
theorem cor_mrd_locality {C : RankMetricCode F U V} (hMRD : IsMRDCode C) (hmn : finrank F U ≤
    finrank F V) (hCtop : C ≠ ⊤) : IsRankLRC C (finrank F C / finrank F V) ∧
    HasUniformLocalSubspaces C (finrank F C / finrank F V) := by
  have hd2 := hMRD.ne_top_iff_two_le_minRankDist.mp hCtop
  obtain ⟨-, -, hdn, hdiv, -⟩ := mrd_div_eq_of_le hMRD hmn; set r₀ := finrank F C / finrank F V
  have hW : ∀ u : U, u ≠ 0 → ∃ W : Submodule F U, u ∈ W ∧ finrank F W = r₀ + 1 :=
    fun u hu0 ↦ by
      have := finrank_span_singleton (K := F) hu0
      obtain ⟨W, huW, hWdim⟩ := exists_superset_subspace_finrank_eq (W := span F {u}) (s := r₀ + 1)
        (by omega) (by omega)
      exact ⟨W, huW (subset_span rfl), hWdim⟩
  refine ⟨isRankLRC_iff.mpr fun u hu0 ↦ ?_, (hasUniformLocalSubspaces_def C r₀).symm ▸ fun u hu0 ↦
    ?_⟩
  · obtain ⟨W, huW, hWdim⟩ := hW u hu0
    obtain ⟨S, -, huS, hSdim⟩ := exists_hyperplane_notMem_of_mem huW hu0
    have hSr₀ : finrank F S = r₀ := by omega
    exact hasRankLocality_iff.mpr ⟨S, hSr₀.le, isHelperSpace_of_isMRDCode hMRD hmn hSr₀ huS⟩
  · obtain ⟨W, huW, hWdim⟩ := hW u hu0; refine ⟨W, huW, hWdim.le, fun S hSW hSdim ↦ ?_⟩
    have := (isInformationSpace_iff.mp
      (isInformationSpace_of_isMRDCode hMRD hmn (S := S) (by omega))).1
    have := finrank_subspacePuncture_mono hSW C; have := finrank_subspacePuncture_le W C; omega
/-- No MRD code `C ⊆ Hom(U, V)` (`dim_F U ≤ dim_F V`) is `r`-rank LRC if `r < dim_F C / dim_F V`. -/
theorem prop_mrd_not_isRankLRC_lt {C : RankMetricCode F U V} (hMRD : IsMRDCode C) (hmn : finrank F U
    ≤ finrank F V) {r : ℕ} (hr : r < finrank F C / finrank F V) : ¬ IsRankLRC C r := by
  intro hlrc; obtain ⟨hU, hV, hdn, hdiv, -⟩ := mrd_div_eq_of_le hMRD hmn
  have := one_le_minRankDist (isMRDCode_iff.mp hMRD).1; let bU := finBasis F U
  rcases hasRankLocality_iff.mp ((isRankLRC_iff.mp hlrc) (bU ⟨0, hU⟩) (bU.ne_zero ⟨0, hU⟩)) with ⟨S,
    hSr, hShelp⟩
  rcases isHelperSpace_iff.mp hShelp with ⟨huS, hSdim⟩
  have hS₁ := finrank_sup_span_singleton_of_notMem huS
  obtain ⟨T, hS₁T, hTdim⟩ := exists_superset_subspace_finrank_eq (W := S ⊔ span F {bU ⟨0, hU⟩}) (s
    := finrank F C / finrank F V) (by omega) (by omega)
  have hTtop := subspacePuncture_eq_top_of_isMRDCode hMRD hmn hTdim
  rw [subspacePuncture_eq_top_of_le (le_sup_left.trans hS₁T) hTtop, subspacePuncture_eq_top_of_le
    hS₁T hTtop, finrank_top, finrank_top, finrank_hom, finrank_hom, hS₁, Nat.succ_mul] at hSdim;
    omega
end HomMRD
section HomMRDDuality
variable {F U V : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
private lemma finrank_dualRankCode_of_isMRDCode (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] {C : RankMetricCode F U V} (hMRD : IsMRDCode C) (hmn : finrank
    F U ≤ finrank F V) (hCtop : C ≠ ⊤) : finrank F (dualRankCode B_U B_V C) = finrank F V *
    (minRankDist C - 1) ∧ dualRankCode B_U B_V C ≠ ⊥ := by
  have : IsReflexive F U := Module.IsReflexive.of_isPerfPair B_U
  have : IsReflexive F V := Module.IsReflexive.of_isPerfPair B_V
  obtain ⟨-, hm_pos, hdn, hdiv, hmul⟩ := mrd_div_eq_of_le hMRD hmn
  have hd2 := hMRD.ne_top_iff_two_le_minRankDist.mp hCtop
  have hdim : finrank F (dualRankCode B_U B_V C) =
      finrank F V * (minRankDist C - 1) := by
    rw [finrank_dualRankCode, mul_comm (finrank F U), ← hmul, hdiv, ← Nat.mul_sub]; congr 1; omega
  refine ⟨hdim, fun hbot ↦ ?_⟩; rw [hbot, finrank_bot] at hdim
  have := Nat.mul_pos hm_pos (show 0 < minRankDist C - 1 by omega); omega
/-- Minimum rank distance of the trace dual of a proper MRD code `C ≠ ⊤` (`dim_F U ≤ dim_F V`). -/
theorem minRankDist_dualRankCode_of_isMRDCode {B_U : BilinForm F U} {B_V : BilinForm F V}
    [B_U.IsPerfPair] [B_V.IsPerfPair] (hU : B_U.IsSymm) (hV : B_V.IsSymm) {C : RankMetricCode F U V}
    (hMRD : IsMRDCode C) (hmn : finrank F U ≤ finrank F V) (hCtop : C ≠ ⊤) : minRankDist
    (dualRankCode B_U B_V C) = finrank F C / finrank F V + 1 := by
  have : IsReflexive F U := Module.IsReflexive.of_isPerfPair B_U
  have : IsReflexive F V := Module.IsReflexive.of_isPerfPair B_V
  obtain ⟨-, hm_pos, hdn, hdiv, -⟩ := mrd_div_eq_of_le hMRD hmn
  have hd2 := hMRD.ne_top_iff_two_le_minRankDist.mp hCtop
  obtain ⟨hdim_perp, hCperp_ne⟩ := finrank_dualRankCode_of_isMRDCode B_U B_V hMRD hmn hCtop
  set r₀ := finrank F C / finrank F V; set Cperp := dualRankCode B_U B_V C
  have hlow : r₀ + 1 ≤ minRankDist Cperp := by
    rw [le_minRankDist_iff hCperp_ne]; intro h hhC hh0; by_contra! hlt
    obtain ⟨S, hWS, hSdim⟩ := exists_superset_subspace_finrank_eq (W := rowSupp B_U B_V h) (s := r₀)
      (by rw [finrank_rowSupp]; omega) (by omega)
    have hStop := subspacePuncture_eq_top_of_isMRDCode hMRD hmn hSdim
    have hhAdj0 := (homAdjoint_eq_zero_iff (B_U := B_U) (B_V := B_V)).not.mpr hh0
    have ⟨v₀, hv₀⟩ : ∃ v₀ : V, homAdjoint B_U B_V h v₀ ≠ 0 := by
      by_contra! hall; exact hhAdj0 (LinearMap.ext hall)
    let s₀ : S := ⟨homAdjoint B_U B_V h v₀, hWS (mem_rowSupp_iff.mpr ⟨v₀, rfl⟩)⟩
    obtain ⟨lam, hlam⟩ := Module.Projective.exists_dual_eq_one F (show s₀ ≠ 0 from fun h0 ↦ hv₀
      (congr_arg Subtype.val h0))
    rcases mem_subspacePuncture_iff.mp (hStop ▸ Submodule.mem_top : lam.smulRight v₀ ∈ _) with ⟨f,
      hfC, hfS⟩
    let α : V →ₗ[F] S :=
      (homAdjoint B_U B_V h).codRestrict S fun v ↦ hWS (mem_rowSupp_iff.mpr ⟨v, rfl⟩)
    have hcomp : f ∘ₗ homAdjoint B_U B_V h = (lam ∘ₗ α).smulRight v₀ := by
      ext v; simpa [α] using LinearMap.congr_fun hfS (α v)
    have htr0 := (homBilinForm_apply B_U B_V h f).trans (mem_dualRankCode_iff.mp hhC f hfC)
    rw [(isSymm_homBilinForm hU hV).eq, homBilinForm_apply, hcomp,
      LinearMap.trace_smulRight] at htr0
    exact one_ne_zero (hlam.symm.trans htr0)
  have hsing := thm_morphisme_Singleton hCperp_ne
  rw [max_eq_left hmn, min_eq_right hmn, hdim_perp] at hsing
  have := minRankDist_le_finrank_left (C := Cperp); have := Nat.le_of_mul_le_mul_left hsing hm_pos
  omega
/-- The trace dual of a proper MRD code `C ≠ ⊤` in `Hom(U, V)` (`dim_F U ≤ dim_F V`) is MRD. -/
theorem isMRDCode_dualRankCode {B_U : BilinForm F U} {B_V : BilinForm F V} [B_U.IsPerfPair]
    [B_V.IsPerfPair] (hU : B_U.IsSymm) (hV : B_V.IsSymm) {C : RankMetricCode F U V} (hMRD :
    IsMRDCode C) (hmn : finrank F U ≤ finrank F V) (hCtop : C ≠ ⊤) : IsMRDCode (dualRankCode B_U B_V
    C) := by
  have : IsReflexive F U := Module.IsReflexive.of_isPerfPair B_U
  have : IsReflexive F V := Module.IsReflexive.of_isPerfPair B_V
  obtain ⟨-, -, hdn, hdiv, -⟩ := mrd_div_eq_of_le hMRD hmn
  have hd2 := hMRD.ne_top_iff_two_le_minRankDist.mp hCtop
  obtain ⟨hdim_eq, hCperp_ne⟩ := finrank_dualRankCode_of_isMRDCode B_U B_V hMRD hmn hCtop
  refine isMRDCode_iff.mpr ⟨hCperp_ne, ?_⟩
  rw [hdim_eq, max_eq_left hmn, min_eq_right hmn, minRankDist_dualRankCode_of_isMRDCode hU hV hMRD
    hmn hCtop, hdiv]; congr 1; omega
end HomMRDDuality
/-! ### Subsection 4.6: Locality, information spaces, and MRD for vector codes -/
section VectorCodesAndMRD
variable {F K ι μ : Type*} [Field F] [Field K] [Algebra F K]
private lemma vecMinRankDist_le_vecRankWeight {C : LinearCode K ι} {c : ι → K} (hc : c ∈ C) (hc0 : c
    ≠ 0) : vecMinRankDist F C ≤ vecRankWeight F c := by
  rw [vecMinRankDist_def]; exact Nat.sInf_le ⟨c, hc, hc0, rfl⟩
private lemma exists_mem_vecMinRankDist {C : LinearCode K ι} (hC : C ≠ ⊥) : ∃ c ∈ C, c ≠ 0 ∧
    vecRankWeight F c = vecMinRankDist F C := by
  obtain ⟨c₀, hc₀, hc₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hmem := Nat.sInf_mem (⟨vecRankWeight F c₀, c₀, hc₀, hc₀0, rfl⟩ : {w : ℕ | ∃ c ∈ C, c ≠ 0 ∧
    vecRankWeight F c = w}.Nonempty)
  rwa [← vecMinRankDist_def, Set.mem_ofPred] at hmem
private lemma vecRankWeight_pos_iff [Finite ι] {c : ι → K} : 0 < vecRankWeight F c ↔ c ≠ 0 := by
  have : FiniteDimensional F (span F (Set.range c)) := FiniteDimensional.span_of_finite F
    (Set.finite_range c)
  rw [vecRankWeight_def, Nat.pos_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero,
    Submodule.span_eq_bot]
  exact ⟨fun h hc0 ↦ h fun _ ⟨j, hx⟩ ↦ by subst hx; simp [hc0],
    fun hc h ↦ hc (funext fun j ↦ h (c j) ⟨j, rfl⟩)⟩
private lemma one_le_vecMinRankDist [Finite ι] {C : LinearCode K ι} (hC : C ≠ ⊥) : 1 ≤
    vecMinRankDist F C :=
  let ⟨_, _, hc0, hcw⟩ := exists_mem_vecMinRankDist (F := F) hC
  hcw ▸ (vecRankWeight_pos_iff (F := F)).mpr hc0
private lemma finrank_vecRowSupp_le_vecRankWeight [Finite ι] (x : ι → K) : finrank F (vecRowSupp F
    x) ≤ vecRankWeight F x := by
  let Wx : Submodule F K := span F (Set.range x)
  have : FiniteDimensional F Wx := FiniteDimensional.span_of_finite F (Set.finite_range x)
  let α : (Wx →ₗ[F] F) →ₗ[F] (ι → F) :=
    { toFun := fun ψ j ↦ ψ ⟨x j, subset_span ⟨j, rfl⟩⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hle : vecRowSupp F x ≤ LinearMap.range α := fun v hv ↦ by
    rcases mem_vecRowSupp_iff.mp hv with ⟨φ, rfl⟩; exact ⟨φ.domRestrict Wx, rfl⟩
  exact (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le α).trans
    (by rw [finrank_hom, finrank_self, mul_one, vecRankWeight_def]))
private noncomputable def coordSubmatrix {s : ℕ} (I : Fin s → ι) : Matrix ι (Fin s) F := by
  classical exact Matrix.of fun j i ↦ if j = I i then 1 else 0
private lemma rank_coordSubmatrix [Finite ι] {s : ℕ} {I : Fin s → ι} (hI : Function.Injective I) :
    (coordSubmatrix (F := F) I).rank = s := by
  cases nonempty_fintype ι; classical
  have hli : LinearIndependent F (coordSubmatrix (F := F) I).col := by
    rw [Fintype.linearIndependent_iff]; intro a ha i₀; have hi₀ := congr_fun ha (I i₀)
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, coordSubmatrix, Matrix.of_apply,
      smul_eq_mul, Pi.zero_apply] at hi₀
    rw [Finset.sum_eq_single i₀] at hi₀; · simpa using hi₀
    · intro i _ hi; simp [show I i₀ ≠ I i from fun h ↦ hi (hI h).symm]
    · exact fun h ↦ absurd (Finset.mem_univ i₀) h
  rw [rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]
private lemma exists_matrix_span_transpose_eq [Finite ι] {S : Submodule F (ι → F)} {k : ℕ} (hS :
    finrank F S = k) : ∃ B : Matrix ι (Fin k) F, span F (Set.range B.transpose) = S := by
  cases nonempty_fintype ι; let bS : Basis (Fin k) F S := (finBasis F S).reindex (finCongr hS)
  refine ⟨Matrix.of fun j i ↦ (bS i : ι → F) j, ?_⟩
  have hrng : Set.range (Matrix.of fun j i ↦ (bS i : ι → F) j).transpose =
      S.subtype '' Set.range bS := by
    ext v; simp only [Set.mem_range, Set.mem_image, Submodule.coe_subtype]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨bS i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩
  rw [hrng, ← Submodule.map_span, bS.span_eq, Submodule.map_top, Submodule.range_subtype]
private lemma exists_linear_comb_of_vecRowSupp_le [Finite ι] {r : ℕ} {B : Matrix ι (Fin r) F} {S :
    Submodule F (ι → F)} (hBS : span F (Set.range B.transpose) = S) {x : ι → K} (hxS : vecRowSupp F
    x ≤ S) : ∃ lam : Fin r → K, ∀ j : ι, x j = ∑ i : Fin r, B j i • lam i := by
  let Wx : Submodule F K := span F (Set.range x)
  have : FiniteDimensional F Wx := FiniteDimensional.span_of_finite F (Set.finite_range x)
  let bW := finBasis F Wx
  have hspan_mem : ∀ w ∈ S, ∃ α : Fin r → F, ∀ j : ι, w j = ∑ i : Fin r, α i * B j i := by
    intro w hw; rw [← hBS] at hw
    rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hw with ⟨c, rfl⟩
    exact ⟨c, fun j ↦ by simp [Finsupp.sum_fintype, Finset.sum_apply, smul_eq_mul]⟩
  choose φ hφ using fun a : Fin (finrank F Wx) ↦ exists_linearMap_extend Wx ((Finsupp.lapply a).comp
    bW.repr.toLinearMap)
  choose α hα using fun a ↦ hspan_mem _ (hxS (mem_vecRowSupp_iff.mpr ⟨φ a, rfl⟩))
  refine ⟨fun i ↦ ∑ a, α a i • (bW a : K), fun j ↦ ?_⟩
  have hxj : x j ∈ Wx := subset_span ⟨j, rfl⟩
  have hrepr := congr_arg Wx.subtype (bW.sum_repr ⟨x j, hxj⟩)
  simp only [map_sum, map_smul, Submodule.coe_subtype] at hrepr
  have hcoord : ∀ a, bW.repr ⟨x j, hxj⟩ a = ∑ i : Fin r, α a i * B j i := fun a ↦
    (LinearMap.congr_fun (hφ a) ⟨x j, hxj⟩).symm.trans (hα a j)
  rw [← hrepr, show ∑ a, bW.repr ⟨x j, hxj⟩ a • (bW a : K) =
      ∑ a, (∑ i, α a i * B j i) • (bW a : K) from Finset.sum_congr rfl fun a _ ↦ by rw [hcoord a]]
  simp_rw [Finset.sum_smul, Finset.smul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, mul_smul]
variable [Fintype ι]
private def vecCoordEval (c : ι → K) : (ι → F) →ₗ[F] K where
  toFun w := ∑ j : ι, w j • c j
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a w := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_smul a (w j) (c j)
private lemma range_vecCoordEval (c : ι → K) : LinearMap.range (vecCoordEval (F := F) c) =
    span F (Set.range c) := by
  classical refine le_antisymm ?_ (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦
    ⟨Pi.single j 1, by simp [vecCoordEval, Pi.single_apply]⟩))
  rintro _ ⟨w, rfl⟩
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)
private lemma ker_vecMatrixMul_iff_span {σ : Type*} (B : Matrix ι σ F) (c : ι → K) : vecMatrixMul K
    B c = 0 ↔ span F (Set.range B.transpose) ≤ LinearMap.ker (vecCoordEval (F := F) c) :=
  ⟨fun h ↦ Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ by
      simpa [vecMatrixMul_apply, vecCoordEval] using congr_fun h i),
    fun h ↦ funext fun i ↦ by
      simpa [vecMatrixMul_apply, vecCoordEval] using h (subset_span ⟨i, rfl⟩)⟩
private lemma vecRankWeight_le_card (c : ι → K) : vecRankWeight F c ≤ Fintype.card ι := by
  rw [vecRankWeight_def, ← range_vecCoordEval c]
  exact (LinearMap.finrank_range_le (vecCoordEval (F := F) c)).trans (by rw [finrank_pi])
private lemma vecMinRankDist_le_card (C : LinearCode K ι) : vecMinRankDist F C ≤ Fintype.card ι :=
  if hC : C = ⊥ then by
    subst hC; rw [vecMinRankDist_def, show {w | _} = (∅ : Set ℕ) by ext; simp, Nat.sInf_empty]
    exact Nat.zero_le _
  else let ⟨c, _, _, hcw⟩ := exists_mem_vecMinRankDist (F := F) hC; hcw ▸ vecRankWeight_le_card c
private lemma vecMatrixMul_coordSubmatrix {s : ℕ} (I : Fin s → ι) (c : ι → K) : vecMatrixMul K
    (coordSubmatrix (F := F) I) c = c ∘ I := by
  classical ext i; simp [vecMatrixMul_apply, coordSubmatrix]
private lemma dotProduct_vecMatrixMul_right {σ : Type*} [Fintype σ] (B : Matrix ι σ F) (lam : σ → K)
    (c : ι → K) : (fun j ↦ ∑ i, B j i • lam i) ⬝ᵥ c = lam ⬝ᵥ vecMatrixMul K B c := by
  simp only [dotProduct, vecMatrixMul_apply, Finset.sum_mul, Finset.mul_sum, Algebra.smul_def]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma finrank_vecMatrixPuncture_add_finrank_ker {σ : Type*} (M : Matrix ι σ F) (C :
    LinearCode K ι) : finrank K (vecMatrixPuncture M C) + finrank K (LinearMap.ker ((vecMatrixMul K
    M).domRestrict C)) = finrank K C := by
  have h := LinearMap.finrank_range_add_finrank_ker ((vecMatrixMul K M).domRestrict C)
  rwa [show LinearMap.range ((vecMatrixMul K M).domRestrict C) = vecMatrixPuncture M C by ext; simp]
    at h
/-- Matrix expansion `vecCodeToMatrixCode Γ` preserves `r`-rank local recoverability. -/
theorem isMatrixRankLRC_vecCodeToMatrixCode [Finite μ] (Γ : Basis μ F K) {C : LinearCode K ι} {r :
    ℕ} (hC : IsVecRankLRC F C r) : IsMatrixRankLRC (vecCodeToMatrixCode Γ (C.restrictScalars F)) r
    := by
  refine (isMatrixRankLRC_def _ r).mpr fun u hu0 ↦ ?_
  rcases (hasVecRankLocality_def F C r u).mp ((isVecRankLRC_iff F).mp hC u hu0) with ⟨r', hr', B,
    hBrk, huB, hdim⟩
  have hcalc : ∀ {σ : Type} (M : Matrix ι σ F), finrank F (matrixPuncture M (vecCodeToMatrixCode Γ
    (C.restrictScalars F))) =
        finrank F K * finrank K (vecMatrixPuncture M C) := fun M ↦ by
    rw [← vecCodeToMatrixCode_vecMatrixPuncture, ← restrictScalars_vecMatrixPuncture,
      prop_vec_to_mat]
  exact (hasMatrixRankLocality_def _ r u).mpr
    ⟨r', hr', B, hBrk, huB, by rw [hcalc B, hcalc (matrixAppendVec B u), hdim]⟩
/-- Puncturing `C : LinearCode K ι` along matrices with equal column space gives equal `K`-rank. -/
theorem finrank_vecMatrixPuncture_eq_of_span_eq {σ₁ σ₂ : Type*} (C : LinearCode K ι) {B₁ : Matrix ι
    σ₁ F} {B₂ : Matrix ι σ₂ F} (hspan : span F (Set.range B₁.transpose) = span F (Set.range
    B₂.transpose)) : finrank K (vecMatrixPuncture B₁ C) = finrank K (vecMatrixPuncture B₂ C) := by
  have hker : LinearMap.ker ((vecMatrixMul K B₁).domRestrict C) =
      LinearMap.ker ((vecMatrixMul K B₂).domRestrict C) := by
    ext ⟨c, _⟩; simp [LinearMap.mem_ker, ker_vecMatrixMul_iff_span, hspan]
  have h1 := finrank_vecMatrixPuncture_add_finrank_ker B₁ C
  have h2 := finrank_vecMatrixPuncture_add_finrank_ker B₂ C; rw [← hker] at h2; omega
private lemma finrank_vecMatrixPuncture_appendVec_le_and_eq_iff (C : LinearCode K ι) {r : ℕ} (B :
    Matrix ι (Fin r) F) (u : ι → F) : finrank K (vecMatrixPuncture B C) ≤ finrank K
    (vecMatrixPuncture (matrixAppendVec B u) C) ∧ (finrank K (vecMatrixPuncture B C) = finrank K
    (vecMatrixPuncture (matrixAppendVec B u) C) ↔ ∀ c ∈ C, vecMatrixMul K B c = 0 → ∑ j : ι, u j • c
    j = 0) := by
  have h1 := finrank_vecMatrixPuncture_add_finrank_ker B C
  have h2 := finrank_vecMatrixPuncture_add_finrank_ker (matrixAppendVec B u) C
  set K₁ := LinearMap.ker ((vecMatrixMul K B).domRestrict C)
  set K₂ := LinearMap.ker ((vecMatrixMul K (matrixAppendVec B u)).domRestrict C)
  have hle : K₂ ≤ K₁ := fun ⟨c, _⟩ h ↦ funext fun i ↦ by simpa using congr_fun h (Sum.inl i)
  have hdim_le := Submodule.finrank_mono hle
  refine ⟨by omega, ⟨fun heq c hc hcB ↦ ?_, fun hall ↦ ?_⟩⟩
  · have hKeq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hmem : (⟨c, hc⟩ : C) ∈ K₂ := hKeq.symm ▸ hcB; simpa using congr_fun hmem (Sum.inr ())
  · have hKeq : K₂ = K₁ := le_antisymm hle fun ⟨c, hc⟩ hcB ↦ funext fun col ↦ by
      cases col with
      | inl i => simpa using congr_fun hcB i
      | inr _ => simpa using hall c hc hcB
    rw [hKeq] at h2; omega
/-- Dual and linear-dependency characterizations of vector rank locality (Prop. 4.28). -/
theorem prop_equiv_mot_dual (C : LinearCode K ι) (u : ι → F) {r : ℕ} {S : Submodule F (ι → F)} {B :
    Matrix ι (Fin r) F} (hBS : span F (Set.range B.transpose) = S) : ((finrank K (vecMatrixPuncture
    B C) = finrank K (vecMatrixPuncture (matrixAppendVec B u) C)) ↔ (∃ lam : Fin r → K, ∀ c ∈ C, (∑
    j : ι, u j • c j) = ∑ i : Fin r, lam i * (∑ j : ι, B j i • c j))) ∧ ((∃ lam : Fin r → K, ∀ c ∈
    C, (∑ j : ι, u j • c j) = ∑ i : Fin r, lam i * (∑ j : ι, B j i • c j)) ↔ (∃ x : ι → K,
    vecRowSupp F x ≤ S ∧ (fun j ↦ algebraMap F K (u j) + x j) ∈ euclideanDual C)) := by
  refine ⟨?_, ⟨fun ⟨lam, hlam⟩ ↦ ⟨fun j ↦ -∑ i : Fin r, B j i • lam i, fun v hv ↦ ?_, ?_⟩,
    fun ⟨x, hxS, hdual⟩ ↦ ?_⟩⟩
  · rw [(finrank_vecMatrixPuncture_appendVec_le_and_eq_iff C B u).2]
    refine ⟨fun hker ↦ ?_, fun ⟨lam, hlam⟩ c hc hcB ↦ ?_⟩
    · let πB : C →ₗ[K] (Fin r → K) := (vecMatrixMul K B).domRestrict C
      let evU : C →ₗ[K] K := (∑ j : ι, algebraMap F K (u j) • LinearMap.proj j).domRestrict C
      let ψ₀ : LinearMap.range πB →ₗ[K] K :=
        (LinearMap.ker πB).liftQ evU (fun ⟨c, hc⟩ h0 ↦ by
          simpa [evU, Algebra.smul_def] using hker c hc h0) ∘ₗ πB.quotKerEquivRange.symm.toLinearMap
      obtain ⟨Ψ, hΨ⟩ := exists_linearMap_extend (LinearMap.range πB) ψ₀
      refine ⟨fun i ↦ Ψ (Pi.single i 1), fun c hc ↦ ?_⟩
      have h3 : πB.quotKerEquivRange.symm (πB.rangeRestrict ⟨c, hc⟩) = Submodule.Quotient.mk ⟨c, hc⟩
        := πB.quotKerEquivRange.symm_apply_eq.mpr rfl
      have hΨ_c : Ψ (πB ⟨c, hc⟩) = ∑ j : ι, u j • c j := by
        simpa [ψ₀, h3, evU, Algebra.smul_def] using
          LinearMap.congr_fun hΨ (πB.rangeRestrict ⟨c, hc⟩)
      rw [← hΨ_c, show πB ⟨c, hc⟩ = ∑ i : Fin r, (πB ⟨c, hc⟩ i) • Pi.single i 1 by
        ext k; simp [Pi.single_apply], map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]; simp [πB]
    · rw [hlam c hc]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [show ∑ j : ι, B j i • c j = 0 by simpa [vecMatrixMul_apply] using congr_fun hcB i,
          mul_zero]
  · rcases mem_vecRowSupp_iff.mp hv with ⟨φ, rfl⟩
    rw [show (fun j ↦ φ (-∑ i : Fin r, B j i • lam i)) =
        ∑ i : Fin r, (-φ (lam i)) • B.transpose i by
      ext j; simp [map_neg, map_sum, Finset.sum_apply, mul_comm], ← hBS]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
  · rw [Submodule.mem_euclideanDual']; intro c hc
    have hdot := dotProduct_vecMatrixMul_right B lam c
    simp only [dotProduct, vecMatrixMul_apply] at hdot
    simp only [dotProduct, add_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, ←
      Algebra.smul_def, hdot, hlam c hc, add_neg_cancel]
  · obtain ⟨μ_l, hμ⟩ := exists_linear_comb_of_vecRowSupp_le hBS hxS
    refine ⟨fun i ↦ -μ_l i, fun c hc ↦ ?_⟩
    have h0 := Submodule.mem_euclideanDual'.mp hdual c hc
    have hdot := dotProduct_vecMatrixMul_right B μ_l c
    simp only [dotProduct, vecMatrixMul_apply] at hdot
    simp only [dotProduct, hμ, add_mul, Finset.sum_add_distrib, ← Algebra.smul_def, hdot] at h0
    simpa [neg_mul, Finset.sum_neg_distrib] using eq_neg_of_add_eq_zero_left h0
/-- Existence of a rank-`dim_K C` matrix `B` over `F` preserving `dim_K C` under puncturing. -/
theorem lem_info_space_dim_k (C : LinearCode K ι) : ∃ B : Matrix ι (Fin (finrank K C)) F, B.rank =
    finrank K C ∧ finrank K (vecMatrixPuncture B C) = finrank K C := by
  classical
  set k := finrank K C; let bC : Basis (Fin k) K C := finBasis K C
  let G : Matrix (Fin k) ι K := Matrix.of fun a j ↦ (bC a : ι → K) j
  have hGT_li : LinearIndependent K Gᵀ.col := bC.linearIndependent.map' C.subtype C.ker_subtype
  have hGrk : G.rank = k := by
    rw [← rank_transpose, rank_eq_finrank_span_cols, finrank_span_eq_card hGT_li, Fintype.card_fin]
  have hspan_top : span K (Set.range G.col) = ⊤ := eq_top_of_finrank_eq ((rank_eq_finrank_span_cols
    G).symm.trans (hGrk.trans (finrank_fin_fun K).symm))
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ := exists_linearIndependent K (Set.range G.col)
  rw [hspan_top] at hspan_s
  have : Finite s := (Set.finite_range G.col).subset hs_sub; cases nonempty_fintype s
  let bs : Basis s K (Fin k → K) :=
    Basis.mk hli_s ((Subtype.range_coe (s := s)).symm ▸ hspan_s.ge)
  have hcard := (finrank_eq_card_basis bs).symm.trans (finrank_fin_fun K)
  let es : Fin k ≃ s := (Fintype.equivOfCardEq (by simp [hcard])).symm
  choose idx hidx using fun x : s ↦ hs_sub x.2
  let I : Fin k → ι := fun i ↦ idx (es i)
  have hI_inj : Function.Injective I := fun i₁ i₂ h12 ↦ es.injective (Subtype.ext (by
    change idx (es i₁) = idx (es i₂) at h12; rw [← hidx (es i₁), ← hidx (es i₂), h12]))
  refine ⟨coordSubmatrix I, rank_coordSubmatrix hI_inj, ?_⟩
  have hker : LinearMap.ker ((vecMatrixMul K (coordSubmatrix (F := F) I)).domRestrict C) = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro ⟨c, hc⟩ hc0; have hcI : ∀ i : Fin k, c (I i) = 0 := fun i ↦
      congr_fun ((vecMatrixMul_coordSubmatrix I c).symm.trans hc0) i
    let L : (Fin k → K) →ₗ[K] K :=
      ∑ a : Fin k, bC.repr ⟨c, hc⟩ a • (LinearMap.proj a : (Fin k → K) →ₗ[K] K)
    have hL_s : s ⊆ LinearMap.ker L := fun y hy ↦ by
      let i := es.symm ⟨y, hy⟩
      change L y = 0; rw [← show G.col (I i) = y by simpa [I, i] using hidx (es i)]
      have hrepr := congr_fun (congr_arg C.subtype (bC.sum_repr ⟨c, hc⟩)) (I i)
      simp only [map_sum, map_smul, Submodule.coe_subtype, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hrepr
      simpa [L, G, Matrix.col_apply, hcI i] using hrepr
    have hL_top : (⊤ : Submodule K (Fin k → K)) ≤ LinearMap.ker L := hspan_s ▸ Submodule.span_le.mpr
      hL_s
    exact bC.repr.injective ((Finsupp.ext fun a ↦ by
      simpa [L, Pi.single_apply] using hL_top (Submodule.mem_top : Pi.single a (1 : K) ∈ ⊤)).trans
      (map_zero _).symm)
  have hrn := finrank_vecMatrixPuncture_add_finrank_ker (coordSubmatrix (F := F) I) C
  rw [hker, finrank_bot, add_zero] at hrn; exact hrn
/-- If `B ∈ F^{ι × Fin r}` preserves `dim_K C` under puncturing, then `dim_K C ≤ r`. -/
theorem le_of_finrank_vecMatrixPuncture_eq {C : LinearCode K ι} {r : ℕ} {B : Matrix ι (Fin r) F}
    (hdim : finrank K (vecMatrixPuncture B C) = finrank K C) : finrank K C ≤ r := hdim ▸
    (Submodule.finrank_le (vecMatrixPuncture B C)).trans (by simp)
/-- Every `K`-linear code `C : LinearCode K ι` admits at least one information space over `F`. -/
theorem exists_isVecInformationSpace (C : LinearCode K ι) : ∃ S : Submodule F (ι → F),
    IsVecInformationSpace F C S := by
  obtain ⟨B₀, hB₀rk, hB₀dim⟩ := lem_info_space_dim_k (F := F) C
  refine ⟨span F (Set.range B₀.transpose), (isVecInformationSpace_def F C _).mpr ⟨?_, ?_⟩⟩
  · rw [show Set.range B₀.transpose = Set.range B₀.col from rfl, ← rank_eq_finrank_span_cols, hB₀rk]
  · intro B hB; apply eq_top_of_finrank_eq
    rw [finrank_vecMatrixPuncture_eq_of_span_eq C hB, hB₀dim, finrank_fin_fun]
/-- If `B` has rank at least `|ι| - d_R(C) + 1`, then `dim_K π_B(C) = dim_K C`. -/
theorem finrank_vecMatrixPuncture_eq_of_rank_ge {σ : Type*} [Fintype σ] (C : LinearCode K ι) {B :
    Matrix ι σ F} (hB : Fintype.card ι - vecMinRankDist F C + 1 ≤ B.rank) : finrank K
    (vecMatrixPuncture B C) = finrank K C := by
  by_cases hC : C = ⊥
  · subst hC; rw [vecMatrixPuncture_def, Submodule.map_bot, finrank_bot, finrank_bot]
  have hker : LinearMap.ker ((vecMatrixMul K B).domRestrict C) = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro ⟨c, hc⟩ hc0; by_contra hc_ne
    have hker_dim : B.rank ≤ finrank F (LinearMap.ker (vecCoordEval (F := F) c)) := by
      rw [rank_eq_finrank_span_cols]
      exact Submodule.finrank_mono ((ker_vecMatrixMul_iff_span B c).mp hc0)
    have hrn := LinearMap.finrank_range_add_finrank_ker (vecCoordEval (F := F) c)
    rw [range_vecCoordEval, ← vecRankWeight_def, finrank_pi] at hrn
    have := vecMinRankDist_le_vecRankWeight (F := F) hc (fun h ↦ hc_ne (Subtype.ext h))
    have := vecMinRankDist_le_card (F := F) C; omega
  have hrn := finrank_vecMatrixPuncture_add_finrank_ker B C
  rw [hker, finrank_bot, add_zero] at hrn; exact hrn
/-- Every `(dim_K C)`-subspace `S ≤ (ι → F)` is an information space for a vector MRD code. -/
theorem cor_vec_info_space_mrd {C : LinearCode K ι} (hMRD : IsVecMRDCode F C) {S : Submodule F (ι →
    F)} (hS : finrank F S = finrank K C) : IsVecInformationSpace F C S := by
  rcases (isVecMRDCode_iff F).mp hMRD with ⟨_, hk⟩
  refine (isVecInformationSpace_def F C S).mpr ⟨hS, fun B hBS ↦ eq_top_of_finrank_eq ?_⟩
  have hBrk : B.rank = finrank K C := by
    rw [rank_eq_finrank_span_cols, show Set.range B.col = Set.range B.transpose from rfl, hBS, hS]
  rw [finrank_vecMatrixPuncture_eq_of_rank_ge (F := F) C (B := B) (by omega), finrank_fin_fun]
/-- Helper-space property of every `(dim_K C)`-subspace `S ≤ (ι → F)` excluding `u` for MRD `C`. -/
theorem cor_vec_mrd_helper {C : LinearCode K ι} (hMRD : IsVecMRDCode F C) {u : ι → F} {S : Submodule
    F (ι → F)} (hS : finrank F S = finrank K C) (hu : u ∉ S) {B : Matrix ι (Fin (finrank K C)) F}
    (hBS : span F (Set.range B.transpose) = S) : u ∉ span F (Set.range B.transpose) ∧ B.rank =
    finrank K C ∧ finrank K (vecMatrixPuncture B C) = finrank K (vecMatrixPuncture (matrixAppendVec
    B u) C) := by
  have hBtop := (isVecInformationSpace_def F C S).mp (cor_vec_info_space_mrd hMRD hS) |>.2 B hBS
  have hBdim : finrank K (vecMatrixPuncture B C) = finrank K C := by
    rw [hBtop, finrank_top, finrank_fin_fun]
  have hBrk : B.rank = finrank K C := by
    rw [rank_eq_finrank_span_cols, show Set.range B.col = Set.range B.transpose from rfl, hBS, hS]
  have hge := (finrank_vecMatrixPuncture_appendVec_le_and_eq_iff C B u).1
  have hle : finrank K (vecMatrixPuncture (matrixAppendVec B u) C) ≤ finrank K C := by
    rw [vecMatrixPuncture_def]; exact Submodule.finrank_map_le _ C
  exact ⟨hBS.symm ▸ hu, hBrk, by omega⟩
private lemma finrank_lt_card_of_ne_top {C : LinearCode K ι} (hCtop : C ≠ ⊤) : finrank K C <
    Fintype.card ι :=
  lt_of_le_of_ne ((Submodule.finrank_le C).trans (by simp))
    fun heq ↦ hCtop (eq_top_of_finrank_eq (heq.trans (by simp)))
/-- Every proper vector MRD code (`dim_K C < |ι|`) is `(dim_K C)`-rank LRC over `F`. -/
theorem cor_vec_localite_mrd {C : LinearCode K ι} (hMRD : IsVecMRDCode F C) (hlt : finrank K C <
    Fintype.card ι) : IsVecRankLRC F C (finrank K C) ∧ HasVecUniformLocalSubspaces F C (finrank K C)
    := by
  rcases (isVecMRDCode_iff F).mp hMRD with ⟨_, hk⟩; set k := finrank K C
  have hW : ∀ u : ι → F, u ≠ 0 →
      ∃ W : Submodule F (ι → F), u ∈ W ∧ finrank F W = k + 1 := fun u hu0 ↦ by
    have := finrank_span_singleton (K := F) hu0
    obtain ⟨W, huW, hWdim⟩ := exists_superset_subspace_finrank_eq (W := span F {u}) (s := k + 1)
      (by omega) (by rw [finrank_pi]; omega)
    exact ⟨W, huW (subset_span rfl), hWdim⟩
  refine ⟨(isVecRankLRC_iff F).mpr fun u hu0 ↦ ?_, (hasVecUniformLocalSubspaces_def F C k).symm ▸
    fun u hu0 ↦ ?_⟩
  · obtain ⟨W, huW, hWdim⟩ := hW u hu0
    obtain ⟨S, -, huS, hSdim⟩ := exists_hyperplane_notMem_of_mem huW hu0
    have hSk : finrank F S = k := by omega
    obtain ⟨B, hBS⟩ := exists_matrix_span_transpose_eq hSk
    obtain ⟨huB, hBrk, hdim_eq⟩ := cor_vec_mrd_helper hMRD hSk huS hBS
    exact (hasVecRankLocality_def F C k u).mpr ⟨k, le_rfl, B, hBrk, huB, hdim_eq⟩
  · obtain ⟨W, huW, hWdim⟩ := hW u hu0
    refine ⟨W, huW, hWdim.le, fun s w BS BW _ hBWW hBSrk hBWrk hs1 ↦ ?_⟩
    have hwW : w = finrank F W := by
      rw [← hBWrk, rank_eq_finrank_span_cols, show Set.range BW.col = Set.range BW.transpose from
        rfl, hBWW]
    exact (finrank_vecMatrixPuncture_eq_of_rank_ge (F := F) C (B := BS) (by omega)).trans
      (finrank_vecMatrixPuncture_eq_of_rank_ge (F := F) C (B := BW) (by omega)).symm
/-- Singleton bound for nonzero `K`-linear vector rank-metric codes over `F`. -/
theorem thm_vec_singleton_bound {C : LinearCode K ι} (hC : C ≠ ⊥) : finrank K C ≤ Fintype.card ι -
    vecMinRankDist F C + 1 := by
  have := one_le_vecMinRankDist (F := F) hC; have := vecMinRankDist_le_card (F := F) C
  set s := Fintype.card ι - vecMinRankDist F C + 1; have hs : s ≤ Fintype.card ι := by omega
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let I : Fin s → ι := fun i ↦ eι (Fin.castLE hs i)
  have := rank_coordSubmatrix (F := F) (I := I) (eι.injective.comp (Fin.castLE_injective hs))
  exact le_of_finrank_vecMatrixPuncture_eq (finrank_vecMatrixPuncture_eq_of_rank_ge (F := F) C (B :=
    coordSubmatrix I) (by omega))
/-- Minimum rank distance of the Euclidean dual of a proper vector MRD code `C ≠ ⊤` over `F`. -/
theorem vecMinRankDist_euclideanDual_of_isVecMRDCode {C : LinearCode K ι} (hMRD : IsVecMRDCode F C)
    (hCtop : C ≠ ⊤) : vecMinRankDist F (euclideanDual C) = finrank K C + 1 := by
  rcases (isVecMRDCode_iff F).mp hMRD with ⟨hC, hk⟩; set k := finrank K C
  have := one_le_vecMinRankDist (F := F) hC; have := vecMinRankDist_le_card (F := F) C
  have hk_lt := finrank_lt_card_of_ne_top hCtop
  have hsum := Submodule.finrank_add_finrank_euclideanDual C; set Cperp := euclideanDual C
  have hCperp_ne : Cperp ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hsum; omega
  have hlow : k + 1 ≤ vecMinRankDist F Cperp := by
    by_contra! hlt; obtain ⟨x, hxC, hx0, hxw⟩ := exists_mem_vecMinRankDist (F := F) hCperp_ne
    have hrow_le := (finrank_vecRowSupp_le_vecRankWeight (F := F) x).trans (by omega : _ ≤ k)
    obtain ⟨S, hxS, hSk⟩ := exists_superset_subspace_finrank_eq (W := vecRowSupp F x) (s := k)
      hrow_le (by rw [finrank_pi]; omega)
    obtain ⟨B, hBS⟩ := exists_matrix_span_transpose_eq hSk
    obtain ⟨lam, hlam⟩ := exists_linear_comb_of_vecRowSupp_le hBS hxS
    have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, lam i₀ ≠ 0 := by
      by_contra! hall; exact hx0 (funext fun j ↦ by simp [hlam j, hall])
    have hBtop : vecMatrixPuncture B C = ⊤ := (isVecInformationSpace_def F C S).mp
      (cor_vec_info_space_mrd hMRD hSk) |>.2 B hBS
    classical
    rcases mem_vecMatrixPuncture_iff.mp
      (hBtop ▸ Submodule.mem_top : Pi.single i₀ (lam i₀)⁻¹ ∈ _) with ⟨c, hcC, hcB⟩
    have hdot0 : x ⬝ᵥ c = 0 := Submodule.mem_euclideanDual'.mp hxC c hcC
    have hdot1 : x ⬝ᵥ c = 1 := by
      rw [funext hlam, dotProduct_vecMatrixMul_right, hcB, dotProduct_single, mul_inv_cancel₀ hi₀]
    exact one_ne_zero (hdot1.symm.trans hdot0)
  have := thm_vec_singleton_bound (F := F) hCperp_ne; have := vecMinRankDist_le_card (F := F) Cperp
  omega
/-- The Euclidean dual of any proper vector MRD code `C ≠ ⊤` over `F` is a vector MRD code. -/
theorem isVecMRDCode_euclideanDual {C : LinearCode K ι} (hMRD : IsVecMRDCode F C) (hCtop : C ≠ ⊤) :
    IsVecMRDCode F (euclideanDual C) := by
  have hd_dual := vecMinRankDist_euclideanDual_of_isVecMRDCode hMRD hCtop
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  have := finrank_lt_card_of_ne_top hCtop
  exact (isVecMRDCode_iff F).mpr
    ⟨fun hbot ↦ by rw [hbot, finrank_bot] at hsum; omega, by rw [hd_dual]; omega⟩
/-- No `K`-linear vector MRD code `C` over `F` is `r`-rank LRC for `r < dim_K C`. -/
theorem prop_vec_mrd_not_isVecRankLRC_lt {C : LinearCode K ι} (hMRD : IsVecMRDCode F C) {r : ℕ} (hr
    : r < finrank K C) : ¬ IsVecRankLRC F C r := by
  intro hlrc; have hcard_pos : 0 < Fintype.card ι :=
    lt_of_lt_of_le (Nat.zero_le r |>.trans_lt hr) ((Submodule.finrank_le C).trans (by simp))
  have ⟨j₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp hcard_pos; classical
  let u : ι → F := Pi.single j₀ (1 : F)
  have hu0 : u ≠ 0 := fun h ↦ (one_ne_zero (α := F)) (by simpa [u] using congr_fun h j₀)
  rcases (hasVecRankLocality_def F C r u).mp ((isVecRankLRC_iff F).mp hlrc u hu0) with ⟨r', hr', B,
    _, huB, hdim⟩
  set S := span F (Set.range B.transpose)
  obtain ⟨h12, h23⟩ := prop_equiv_mot_dual C u (S := S) (B := B) rfl
  obtain ⟨x, hxS, hdual⟩ := h23.mp (h12.mp hdim)
  set z : ι → K := fun j ↦ algebraMap F K (u j) + x j; have hz0 : z ≠ 0 := fun hz ↦ by
    obtain ⟨lam1, hlam1⟩ := Module.Projective.exists_dual_eq_one F (show (⟨1, subset_span rfl⟩ :
      span F {(1 : K)}) ≠ 0 from fun h ↦ one_ne_zero (congr_arg Subtype.val h))
    obtain ⟨φ, hφ⟩ := exists_linearMap_extend (span F {(1 : K)}) lam1
    have hφ1 : φ 1 = 1 := (LinearMap.congr_fun hφ ⟨1, subset_span rfl⟩).trans hlam1
    have hφx : (fun j ↦ (-φ) (x j)) = u := funext fun j ↦ by
      have hxj : x j = -(u j • (1 : K)) := by
        rw [Algebra.smul_def, mul_one]; exact eq_neg_of_add_eq_zero_right (congr_fun hz j)
      simp [hxj, hφ1]
    exact huB (hφx ▸ hxS (mem_vecRowSupp_iff.mpr ⟨-φ, rfl⟩))
  by_cases hCtop : C = ⊤
  · rw [hCtop, Submodule.euclideanDual_top_eq_bot, Submodule.mem_bot] at hdual; exact hz0 hdual
  · obtain ⟨μ_l, hμ⟩ := exists_linear_comb_of_vecRowSupp_le rfl hxS
    let cGen : Option (Fin r') → K := fun o ↦ Option.elim o 1 μ_l
    have hle_gen : span F (Set.range z) ≤ LinearMap.range (vecCoordEval (F := F) cGen) :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ ⟨fun o ↦ Option.elim o (u j) (B j),
        by simp [vecCoordEval, cGen, z, hμ j, Algebra.smul_def]⟩)
    have hzw : vecRankWeight F z ≤ r' + 1 := by
      rw [vecRankWeight_def]
      exact (Submodule.finrank_mono hle_gen).trans ((LinearMap.finrank_range_le _).trans (by simp))
    have := vecMinRankDist_euclideanDual_of_isVecMRDCode hMRD hCtop
    have := vecMinRankDist_le_vecRankWeight (F := F) hdual hz0; omega
end VectorCodesAndMRD
end Papers.arxiv_2607_24295
