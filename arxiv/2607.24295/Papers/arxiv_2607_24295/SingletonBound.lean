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

public import Papers.arxiv_2607_24295.InformationSpacesAndMRD
public import Papers.arxiv_2607_24295.RankLocality
import Mathlib.Tactic.Linarith

/-!
# Singleton-Like Upper Bounds and Optimal Rank Locally Recoverable Codes

Formalization of Section 5 of `arXiv:2607.24295v1` (`\label{sec:singleton-like-bound}`, lines
1307--1456 of `paper.tex`, with statement refinements in `Errata.lean`):
* `dualRankCode_subspaceShorten`, `rankOneOp_comp_eq_of_homAdjoint`, `lemme_pour_singleton`;
* `HasUniformLocalSubspaces.isRankLRC`, `one_le_of_isRankLRC`, `thm_singleton_lrc`,
  `thm_singleton_lrc_of_independent_blocks`;
* `rankSingletonLRCBound_of_locality_eq`, `isOptimalRankLRC_iff_isMRDCode_of_locality_eq`;
* `homCodeCA`, `isOptimalRankLRC_homCodeCA`, `example_optimal_matrix_code_CA`;
* `HasVecUniformLocalSubspaces.isVecRankLRC`, `cor_singleton_lrc_fqm`,
  `hasVecUniformLocalSubspaces_one_of_isVecRankLRC`, `cor_singleton_lrc_fqm_one`,
  `isVecMRDCode_iff_optimal_of_locality_eq`.
-/

public section
namespace Papers.arxiv_2607_24295
open LinearMap (BilinForm)
open Module Matrix TauCeti

section ShortenedLocality
variable {F U V : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

/-- Dual of a canonically shortened code (`arXiv:2607.24295v1`, `paper.tex` lines 1318--1322):
`Short(C, S, S')^⊥ = π_ψ(C^⊥)` when `IsCompl S S'`, `ψ† ∘ ι_S = id_S`, and `ψ†|_{S'} = 0`. -/
theorem dualRankCode_subspaceShorten {S S' : Submodule F U} (hcompl : IsCompl S S')
    {B_S : BilinForm F S} {B_U : BilinForm F U} {B_V : BilinForm F V} [B_S.IsPerfPair]
    [B_U.IsPerfPair] [B_V.IsPerfPair] (hS : B_S.IsSymm) (hU : B_U.IsSymm) (hV : B_V.IsSymm)
    {ψ : S →ₗ[F] U} (hψ : Function.Injective ψ)
    (hid : homAdjoint B_S B_U ψ ∘ₗ S.subtype = LinearMap.id)
    (hker : (homAdjoint B_S B_U ψ).domRestrict S' = 0) (C : RankMetricCode F U V) :
    dualRankCode B_S B_V (subspaceShorten C S S') = rankPuncture ψ (dualRankCode B_U B_V C) := by
  have : IsReflexive F U := Module.IsReflexive.of_isPerfPair B_U
  have := Submodule.finrank_add_eq_of_isCompl hcompl
  have hd := prop_dual_short_punt (B_V := B_V) hS hU hV hψ S.subtype (by omega) hid hker
    (dualRankCode B_U B_V C)
  rw [dualRankCode_dualRankCode hU hV C, ← subspaceShorten_def] at hd
  exact (congr_arg (dualRankCode B_S B_V) hd).symm.trans (by rw [dualRankCode_dualRankCode hS hV])

/-- Rank-one operator right-composition identity (`arXiv:2607.24295v1`, `paper.tex` line 1327):
`φ_ℓ[w] ∘ ψ = φ_ℓ[ψ†(w)]`. -/
theorem rankOneOp_comp_eq_of_homAdjoint {S : Type*} [AddCommGroup S] [Module F S] {μ : Type*}
    {B_S : BilinForm F S} {B_U : BilinForm F U} [B_S.IsPerfPair] [B_U.IsPerfPair]
    (hS : B_S.IsSymm) (hU : B_U.IsSymm) (bV : Basis μ F V) (ψ : S →ₗ[F] U) (l : μ) (w : U) :
    rankOneOp B_U bV l w ∘ₗ ψ = rankOneOp B_S bV l (homAdjoint B_S B_U ψ w) := by
  ext x; simp [rankOneOp_apply, hU.eq w (ψ x), ← apply_homAdjoint_right B_S B_U ψ x w, hS.eq x]

/-- Lemma 5.1 with sharp helper-disjointness condition (`arXiv:2607.24295v1`, `paper.tex` lines
1314--1335, `\label{lemme_pour_singleton}`; see `counterexample_lemme_pour_singleton` in
`Errata.lean`): if `IsCompl S S'` and every nonzero `u ∈ S` admits a helper space `W ≤ U` in `C`
of dimension at most `r` with `u ∉ W ⊔ S'`, then `Short(C, S, S')` is `r`-rank locally
recoverable. -/
theorem lemme_pour_singleton [FiniteDimensional F U] [FiniteDimensional F V]
    {C : RankMetricCode F U V} {S S' : Submodule F U} (hcompl : IsCompl S S') {r : ℕ}
    (hloc : ∀ u ∈ S, u ≠ 0 → ∃ W : Submodule F U,
      finrank F W ≤ r ∧ u ∉ W ⊔ S' ∧ IsHelperSpace C u W) :
    IsRankLRC (subspaceShorten C S S') r := by
  let e := (Submodule.prodEquivOfIsCompl S S' hcompl).symm
  let π : U →ₗ[F] S := LinearMap.fst F S S' ∘ₗ e.toLinearMap
  have hdec (x : U) : (π x : U) + ((e x).2 : U) = x :=
    (Submodule.prodEquivOfIsCompl S S' hcompl).apply_symm_apply x
  rw [isRankLRC_iff]; intro u hu0
  obtain ⟨W, hWr, huWS', hW⟩ := hloc (u : U) u.2 fun h ↦ hu0 (Subtype.ext h)
  refine hasRankLocality_iff.mpr ⟨W.map π, (Submodule.finrank_map_le π W).trans hWr,
    isHelperSpace_iff_eq_zero_of_domRestrict_eq_zero.mpr ⟨fun ⟨w, hw, hπ⟩ ↦ huWS' ?_, ?_⟩⟩
  · rw [← hπ, eq_sub_of_add_eq (hdec w)]
    exact sub_mem (Submodule.mem_sup_left hw) (Submodule.mem_sup_right (e w).2.2)
  · rintro _ hφ hφT; rcases mem_subspaceShorten_iff.mp hφ with ⟨f, hfC, hfS', rfl⟩
    refine (isHelperSpace_iff_eq_zero_of_domRestrict_eq_zero.mp hW).2 f hfC (LinearMap.ext fun
      ⟨w, hw⟩ ↦ ?_)
    change f w = 0; rw [← hdec w, map_add, show f (π w : U) = 0 from LinearMap.congr_fun hφT
      ⟨π w, Submodule.mem_map_of_mem hw⟩, show f ((e w).2 : U) = 0 from
      LinearMap.congr_fun hfS' (e w).2, add_zero]
end ShortenedLocality

section SingletonBoundHom
variable {F U V : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
private lemma finrank_pos_of_code_ne_bot' [FiniteDimensional F U] [FiniteDimensional F V]
    {C : RankMetricCode F U V} (hC : C ≠ ⊥) :
    1 ≤ finrank F U ∧ 1 ≤ finrank F V ∧ 1 ≤ finrank F C :=
  let hCp : 0 < finrank F C := Nat.pos_of_ne_zero fun h ↦ hC (Submodule.finrank_eq_zero.mp h)
  have hle : finrank F C ≤ finrank F U * finrank F V :=
    finrank_hom (F := F) (U := U) (V := V) ▸ Submodule.finrank_le C
  ⟨Nat.pos_of_ne_zero fun h ↦ hCp.ne' (by simpa [h] using hle),
   Nat.pos_of_ne_zero fun h ↦ hCp.ne' (by simpa [h] using hle), hCp⟩
private lemma finrank_subspacePuncture_eq_iff_ker_le [FiniteDimensional F U]
    [FiniteDimensional F V] {C : RankMetricCode F U V} {X Y : Submodule F U} (hXY : X ≤ Y) :
    finrank F (subspacePuncture X C) = finrank F (subspacePuncture Y C) ↔
      ∀ f ∈ C, f.domRestrict X = 0 → f.domRestrict Y = 0 := by
  let π (Z : Submodule F U) : C →ₗ[F] (Z →ₗ[F] V) := (punctureHom Z.subtype).domRestrict C
  have hrX := LinearMap.finrank_range_add_finrank_ker (π X)
  have hrY := LinearMap.finrank_range_add_finrank_ker (π Y)
  rw [LinearMap.range_domRestrict, ← rankPuncture_def, ← subspacePuncture_def] at hrX hrY
  have hker (Z : Submodule F U) (f : C) : f ∈ LinearMap.ker (π Z) ↔ f.1.domRestrict Z = 0 := by
    simp [π]; rfl
  have hk : LinearMap.ker (π Y) ≤ LinearMap.ker (π X) := fun f hf ↦ (hker X f).mpr
    (LinearMap.ext fun ⟨x, hx⟩ ↦ LinearMap.congr_fun ((hker Y f).mp hf) ⟨x, hXY hx⟩)
  refine ⟨fun _ f hfC hfX ↦ (hker Y ⟨f, hfC⟩).mp (Submodule.eq_of_le_of_finrank_eq hk (by omega) ▸
    (hker X ⟨f, hfC⟩).mpr hfX), fun hz ↦ ?_⟩
  rw [show LinearMap.ker (π Y) = LinearMap.ker (π X) from
    le_antisymm hk fun f hf ↦ (hker Y f).mpr (hz f.1 f.2 ((hker X f).mp hf))] at hrY; omega
private lemma finrank_subspacePuncture_le_add_mul_sub [FiniteDimensional F U]
    [FiniteDimensional F V] (C : RankMetricCode F U V) {P Q : Submodule F U} (hPQ : P ≤ Q) :
    finrank F (subspacePuncture Q C) ≤
      finrank F (subspacePuncture P C) + finrank F V * (finrank F Q - finrank F P) := by
  set PQ : Submodule F Q := P.comap Q.subtype
  have hmap : PQ.map Q.subtype = P :=
    Submodule.map_comap_eq_self ((Submodule.range_subtype Q).symm ▸ hPQ)
  have := show finrank F PQ = finrank F P by rw [← hmap, Submodule.finrank_map_subtype_eq]
  obtain ⟨KQ, hc⟩ := Submodule.exists_isCompl PQ; have := Submodule.finrank_add_eq_of_isCompl hc
  have := finrank_subspacePuncture_add_finrank_subspaceShorten hc (subspacePuncture Q C)
  have hDP : finrank F (subspacePuncture PQ (subspacePuncture Q C)) =
      finrank F (subspacePuncture P C) := by
    rw [subspacePuncture_def, subspacePuncture_def, ← rankPuncture_comp,
      finrank_rankPuncture_eq_finrank_subspacePuncture (fun _ _ h ↦ Subtype.ext (Subtype.ext h)),
      LinearMap.range_comp, Submodule.range_subtype, hmap]
  have := (Submodule.finrank_le (subspaceShorten (subspacePuncture Q C) KQ PQ)).trans (by
    rw [finrank_hom, mul_comm, show finrank F KQ = finrank F Q - finrank F P by omega]); omega
private lemma finrank_sup_span_eq {M : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] {S : Submodule F M} {x : M} (hx : x ∉ S) :
    finrank F ↥(S ⊔ Submodule.span F {x}) = finrank F S + 1 := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ S.zero_mem)
  have hdisj : Disjoint S (Submodule.span F {x}) := Submodule.disjoint_def.mpr fun y hy hyx ↦ by
    rcases Submodule.mem_span_singleton.mp hyx with ⟨c, rfl⟩
    by_cases hc : c = 0; · simp [hc]
    · exact False.elim (hx (by simpa [hc] using S.smul_mem c⁻¹ hy))
  have h := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span F {x})
  rwa [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hx0] at h
private lemma exists_superset_finrank_eq_of_le {M : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] {W : Submodule F M} {s : ℕ} (hWs : finrank F W ≤ s)
    (hsM : s ≤ finrank F M) : ∃ S : Submodule F M, W ≤ S ∧ finrank F S = s := by
  suffices ∀ d, ∀ W : Submodule F M, s - finrank F W = d → finrank F W ≤ s →
      ∃ S : Submodule F M, W ≤ S ∧ finrank F S = s from this _ W rfl hWs
  intro d; induction d with
  | zero => intro W _ _; exact ⟨W, le_rfl, by omega⟩
  | succ d ih =>
    intro W _ _; have hlt : finrank F W < finrank F M := by omega
    have ⟨x, hx⟩ : ∃ x : M, x ∉ W := by
      by_contra! h; exact hlt.ne (by rw [show W = ⊤ from eq_top_iff.mpr fun z _ ↦ h z, finrank_top])
    have := finrank_sup_span_eq hx
    obtain ⟨S, hWS, hS⟩ := ih (W ⊔ Submodule.span F {x}) (by omega) (by omega)
    exact ⟨S, le_sup_left.trans hWS, hS⟩
private lemma complement_hyperplane_eq_span_sup {M : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] {W : Submodule F M} {u : M} (huW : u ∈ W) (hu0 : u ≠ 0) :
    ∃ S : Submodule F M, S ≤ W ∧ u ∉ S ∧ finrank F S + 1 = finrank F W ∧
      S ⊔ Submodule.span F {u} = W := by
  let uW : W := ⟨u, huW⟩; have huW0 : uW ≠ 0 := fun h ↦ hu0 (congr_arg Subtype.val h)
  obtain ⟨SW, hc⟩ := Submodule.exists_isCompl (Submodule.span F {uW}); set S := SW.map W.subtype
  have huS : u ∉ S := fun ⟨⟨x, hxW⟩, hxSW, hxu⟩ ↦ huW0 <| by
    have hm : uW ∈ Submodule.span F {uW} ⊓ SW :=
      ⟨Submodule.subset_span rfl, (Subtype.ext hxu : (⟨x, hxW⟩ : W) = uW) ▸ hxSW⟩
    rwa [hc.disjoint.eq_bot, Submodule.mem_bot] at hm
  have := Submodule.finrank_add_eq_of_isCompl hc; rw [finrank_span_singleton huW0] at this
  have hSdim : finrank F S + 1 = finrank F W := by rw [Submodule.finrank_map_subtype_eq]; omega
  have := finrank_sup_span_eq huS
  exact ⟨S, Submodule.map_subtype_le W SW, huS, hSdim, Submodule.eq_of_le_of_finrank_eq (sup_le
    (Submodule.map_subtype_le W SW) ((Submodule.span_singleton_le_iff_mem u W).mpr huW)) (by omega)⟩
/-- Uniform local subspace coverings imply `r`-rank local recoverability (`arXiv:2607.24295v1`,
`paper.tex` lines 1338--1346). -/
theorem HasUniformLocalSubspaces.isRankLRC [FiniteDimensional F U]
    {C : RankMetricCode F U V} {r : ℕ} (h : HasUniformLocalSubspaces C r) : IsRankLRC C r := by
  rw [isRankLRC_iff]; intro u hu0
  obtain ⟨W, huW, _, hWhyp⟩ := (hasUniformLocalSubspaces_def C r ▸ h) u hu0
  obtain ⟨S, hSW, huS, hSdim, hsup⟩ := complement_hyperplane_eq_span_sup huW hu0
  exact hasRankLocality_iff.mpr ⟨S, by omega, isHelperSpace_iff.mpr
    ⟨huS, by rw [hsup, hWhyp S hSW hSdim]⟩⟩
/-- Any nonzero `r`-rank locally recoverable code `C ≠ ⊥` has positive locality `1 ≤ r`. -/
theorem one_le_of_isRankLRC [FiniteDimensional F U] [FiniteDimensional F V]
    {C : RankMetricCode F U V} (hC : C ≠ ⊥) {r : ℕ} (hlrc : IsRankLRC C r) : 1 ≤ r := by
  by_contra! hr0; obtain rfl : r = 0 := by omega
  obtain ⟨f, hfC, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have ⟨u, hu⟩ : ∃ u : U, f u ≠ 0 := by by_contra! hall; exact hf0 (LinearMap.ext hall)
  rcases hasRankLocality_iff.mp (isRankLRC_iff.mp hlrc u fun h0 ↦ hu (h0 ▸ map_zero f)) with
    ⟨S, _, hS⟩
  obtain rfl : S = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact hu ((isHelperSpace_iff_eq_zero_of_domRestrict_eq_zero.mp hS).2 f hfC (LinearMap.ext fun
    ⟨x, hx⟩ ↦ by have hx0 : x = 0 := (Submodule.mem_bot F).mp hx; change f x = 0; rw [hx0]; simp))
private lemma natCeil_div_props {k rm : ℕ} (hk : 1 ≤ k) (hrm : 1 ≤ rm) :
    ((⌈(k : ℚ) / (rm : ℚ)⌉₊ : ℤ) = ⌈(k : ℚ) / (rm : ℚ)⌉) ∧
      (⌈(k : ℚ) / (rm : ℚ)⌉₊ - 1) * rm < k := by
  set q : ℚ := (k : ℚ) / (rm : ℚ); have hrmp : (0 : ℚ) < (rm : ℚ) := by exact_mod_cast hrm
  have hqp : 0 < q := div_pos (by exact_mod_cast hk) hrmp
  refine ⟨le_antisymm (by
    have hnn : 0 ≤ ⌈q⌉ := Int.ceil_nonneg hqp.le
    have hle : ⌈q⌉₊ ≤ ⌈q⌉.toNat := Nat.ceil_le.mpr
      ((Int.le_ceil q).trans (by exact_mod_cast (Int.toNat_of_nonneg hnn).symm.le))
    have hleZ : (⌈q⌉₊ : ℤ) ≤ (⌈q⌉.toNat : ℤ) := by exact_mod_cast hle
    rwa [Int.toNat_of_nonneg hnn] at hleZ) (Int.ceil_le.mpr (by exact_mod_cast Nat.le_ceil q)), ?_⟩
  by_contra! hge
  have h1 : 1 ≤ ⌈q⌉₊ := Nat.ceil_pos.mpr hqp
  have hle_q : q ≤ ((⌈q⌉₊ - 1 : ℕ) : ℚ) := (div_le_iff₀ hrmp).mpr (by exact_mod_cast hge)
  have h2 := Nat.ceil_le.mpr hle_q; omega
private lemma minRankDist_le_rankSingletonLRCBound_of_subspace [FiniteDimensional F U]
    [FiniteDimensional F V] {C : RankMetricCode F U V} (hC : C ≠ ⊥) {r : ℕ} (hr : 1 ≤ r)
    (A : Submodule F U) (hA1 : finrank F (subspacePuncture A C) < finrank F C)
    (hA2 : finrank F V * (⌈(finrank F C : ℚ) / ((r * finrank F V : ℕ) : ℚ)⌉₊ - 1) +
      finrank F (subspacePuncture A C) ≤ finrank F V * finrank F A) :
    (minRankDist C : ℤ) ≤ rankSingletonLRCBound (finrank F U) (finrank F V) (finrank F C) r := by
  obtain ⟨_, hm, hk⟩ := finrank_pos_of_code_ne_bot' hC
  set n := finrank F U; set m := finrank F V; set k := finrank F C
  obtain ⟨hc_cast, _⟩ := natCeil_div_props hk (Nat.mul_pos hr hm)
  set j_max := ⌈(k : ℚ) / ((r * m : ℕ) : ℚ)⌉₊ - 1; obtain ⟨U', hc⟩ := Submodule.exists_isCompl A
  set C' := subspaceShorten C U' A; set n' := finrank F U'; set k' := finrank F C'
  have hk_sum := finrank_subspacePuncture_add_finrank_subspaceShorten hc C
  have hC'_ne : C' ≠ ⊥ := fun hbot ↦ hA1.ne (by
    have h0 : finrank F C' = 0 := by rw [hbot, finrank_bot]
    change finrank F (subspacePuncture A C) + finrank F C' = k at hk_sum; omega)
  have hsing := thm_morphisme_Singleton hC'_ne; have hd1 := one_le_minRankDist hC'_ne
  have := minRankDist_le_finrank_right (C := C'); have := minRankDist_le_finrank_left (C := C')
  have hsing_int : (m : ℤ) * ((minRankDist C' : ℤ) - 1) ≤ (m : ℤ) * (n' : ℤ) - (k' : ℤ) := by
    rcases le_total n' m with h | h <;> [rw [max_eq_left h, min_eq_right h] at hsing;
      rw [max_eq_right h, min_eq_left h] at hsing]
    · linarith [show (k' : ℤ) ≤ (m : ℤ) * ((n' : ℤ) - (minRankDist C' : ℤ) + 1) by
        exact_mod_cast (by omega : k' ≤ m * (n' - minRankDist C' + 1))]
    · nlinarith [show (k' : ℤ) ≤ (n' : ℤ) * ((m : ℤ) - (minRankDist C' : ℤ) + 1) by
        exact_mod_cast (by omega : k' ≤ n' * (m - minRankDist C' + 1)),
        show (m : ℤ) ≤ n' by exact_mod_cast h, show (1 : ℤ) ≤ minRankDist C' by exact_mod_cast hd1]
  have hd_int : (m : ℤ) * ((minRankDist C : ℤ) - 1) ≤
      (m : ℤ) * (n : ℤ) - (k : ℤ) - (m : ℤ) * (j_max : ℤ) := by
    nlinarith [show (m : ℤ) * j_max + finrank F (subspacePuncture A C) ≤ m * finrank F A by
        exact_mod_cast hA2,
      show (finrank F A : ℤ) + n' = n by exact_mod_cast Submodule.finrank_add_eq_of_isCompl hc,
      show (finrank F (subspacePuncture A C) : ℤ) + k' = k by exact_mod_cast hk_sum,
      show (minRankDist C : ℤ) ≤ minRankDist C' by
        exact_mod_cast minRankDist_le_minRankDist_subspaceShorten hc.symm hC'_ne,
      show (0 : ℤ) ≤ m by positivity]
  have hj_z : (j_max : ℤ) = ⌈(k : ℚ) / ((r * m : ℕ) : ℚ)⌉ - 1 := by
    have := Nat.ceil_pos.mpr (div_pos (by exact_mod_cast hk : (0 : ℚ) < k)
      (by exact_mod_cast Nat.mul_pos hr hm : (0 : ℚ) < ((r * m : ℕ) : ℚ)))
    rw [show (j_max : ℤ) = (⌈(k : ℚ) / ((r * m : ℕ) : ℚ)⌉₊ : ℤ) - 1 by omega, hc_cast]
  rw [rankSingletonLRCBound_def]; by_contra! hgt
  have hm_nonneg : (0 : ℤ) ≤ m := by positivity
  have hmul_le := mul_le_mul_of_nonneg_left (show (n : ℤ) - ⌈(k : ℚ) / (m : ℚ)⌉ + 1 - (j_max : ℤ) ≤
    (minRankDist C : ℤ) - 1 by linarith) hm_nonneg
  have hkz : (k : ℤ) ≤ (⌈(k : ℚ) / (m : ℚ)⌉ - 1) * (m : ℤ) := by nlinarith
  have hk_q : ((k : ℚ)) ≤ ((⌈(k : ℚ) / (m : ℚ)⌉ - 1 : ℤ) : ℚ) * (m : ℚ) := by exact_mod_cast hkz
  have hdiv_le : (k : ℚ) / (m : ℚ) ≤ ((⌈(k : ℚ) / (m : ℚ)⌉ - 1 : ℤ) : ℚ) :=
    (div_le_iff₀ (by exact_mod_cast hm : (0 : ℚ) < m)).mpr hk_q
  linarith [Int.ceil_lt_add_one ((k : ℚ) / (m : ℚ)),
    show ((⌈(k : ℚ) / (m : ℚ)⌉ - 1 : ℤ) : ℚ) = (⌈(k : ℚ) / (m : ℚ)⌉ : ℚ) - 1 by push_cast; ring]
/-- Theorem 5.2 under uniform local subspace coverings (`arXiv:2607.24295v1`, `paper.tex` lines
1338--1416, `\label{thm:singleton-lrc}`, `\label{eq:singleton-lrc}`; see
`counterexample_thm_singleton_lrc` in `Errata.lean`): for any nonzero code `C ⊆ Hom(U, V)`
satisfying `HasUniformLocalSubspaces C r`,
`d_R(C) ≤ dim U - ⌈dim C / dim V⌉ + 2 - ⌈dim C / (r * dim V)⌉`. -/
theorem thm_singleton_lrc [FiniteDimensional F U] [FiniteDimensional F V]
    {C : RankMetricCode F U V} (hC : C ≠ ⊥) {r : ℕ} (hunif : HasUniformLocalSubspaces C r) :
    (minRankDist C : ℤ) ≤ rankSingletonLRCBound (finrank F U) (finrank F V) (finrank F C) r := by
  have hr : 1 ≤ r := one_le_of_isRankLRC hC hunif.isRankLRC
  obtain ⟨_, hm, hk⟩ := finrank_pos_of_code_ne_bot' hC
  set m := finrank F V; set k := finrank F C; set j_max := ⌈(k : ℚ) / ((r * m : ℕ) : ℚ)⌉₊ - 1
  obtain ⟨_, hj_lt⟩ := natCeil_div_props hk (Nat.mul_pos hr hm)
  have hchain : ∀ j ≤ j_max, ∃ A : Submodule F U, finrank F (subspacePuncture A C) ≤ j * (r * m) ∧
      m * j + finrank F (subspacePuncture A C) ≤ m * finrank F A := by
    intro j; induction j with
    | zero =>
      intro _; have hbot : finrank F (subspacePuncture (⊥ : Submodule F U) C) = 0 :=
        Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans (by simp [finrank_hom]))
      exact ⟨⊥, by simp [hbot], by simp [hbot]⟩
    | succ j ih =>
      intro hj1; obtain ⟨A, hA1, hA2⟩ := ih (Nat.le_of_succ_le hj1)
      have hj_strict : j * (r * m) < k :=
        (Nat.mul_le_mul_right (r * m) (Nat.lt_of_succ_le hj1).le).trans_lt hj_lt
      have ⟨u, huA⟩ : ∃ u : U, u ∉ A := by
        by_contra! h
        have htop : A = ⊤ := eq_top_iff.mpr fun z _ ↦ h z
        rw [htop, finrank_subspacePuncture_top] at hA1; omega
      obtain ⟨W, huW, hWdim, hWhyp⟩ :=
        (hasUniformLocalSubspaces_def C r ▸ hunif) u (fun h0 ↦ huA (h0 ▸ A.zero_mem))
      have := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne inf_le_right fun (heq : A ⊓ W = W) ↦ huA (heq ▸ huW).1)
      set IW : Submodule F W := (A ⊓ W).comap W.subtype
      have hIW_map : IW.map W.subtype = A ⊓ W :=
        Submodule.map_comap_eq_self ((Submodule.range_subtype W).symm ▸ inf_le_right)
      have := show finrank F IW = finrank F ↥(A ⊓ W) by
        rw [← hIW_map, Submodule.finrank_map_subtype_eq]
      obtain ⟨HW, hIWH, hHW_dim⟩ := exists_superset_finrank_eq_of_le (F := F) (W := IW)
        (s := finrank F W - 1) (by omega) (by omega)
      set H : Submodule F U := HW.map W.subtype; have hHW : H ≤ W := Submodule.map_subtype_le W HW
      have hH_dim : finrank F H + 1 = finrank F W := by
        rw [Submodule.finrank_map_subtype_eq, hHW_dim]; omega
      have hAH_eq : A ⊓ H = A ⊓ W :=
        le_antisymm (inf_le_inf_left A hHW) (le_inf inf_le_left (hIW_map ▸ Submodule.map_mono hIWH))
      set d := finrank F W - finrank F ↥(A ⊓ W)
      have := Submodule.finrank_sup_add_finrank_inf_eq A W
      have := Submodule.finrank_sup_add_finrank_inf_eq A H; rw [hAH_eq] at this
      have hpunc_step : finrank F (subspacePuncture (A ⊔ W) C) ≤
          finrank F (subspacePuncture A C) + m * (d - 1) := by
        have hsup_eq : finrank F (subspacePuncture (A ⊔ H) C) =
            finrank F (subspacePuncture (A ⊔ W) C) := by
          rw [finrank_subspacePuncture_eq_iff_ker_le (sup_le_sup_left hHW A)]; intro f hfC hfAH
          have hfW := (finrank_subspacePuncture_eq_iff_ker_le hHW).mp (hWhyp H hHW hH_dim) f hfC
            (LinearMap.ext fun ⟨x, hx⟩ ↦ LinearMap.congr_fun hfAH ⟨x, Submodule.mem_sup_right hx⟩)
          exact LinearMap.ext fun ⟨x, hx⟩ ↦ (sup_le (fun a ha ↦ LinearMap.congr_fun hfAH
            ⟨a, Submodule.mem_sup_left ha⟩) (fun w hw ↦ LinearMap.congr_fun hfW ⟨w, hw⟩) :
            A ⊔ W ≤ LinearMap.ker f) hx
        rw [← hsup_eq]; refine (finrank_subspacePuncture_le_add_mul_sub C le_sup_left).trans ?_
        rw [show finrank F ↥(A ⊔ H) - finrank F A = d - 1 by omega]
      have := show m * (d - 1) ≤ r * m by rw [mul_comm r m]; exact Nat.mul_le_mul_left m (by omega)
      refine ⟨A ⊔ W, by nlinarith, ?_⟩
      have : finrank F ↥(A ⊔ W) = finrank F A + d := by omega
      nlinarith [Nat.sub_add_cancel (show 1 ≤ d by omega)]
  obtain ⟨A, hA1, hA2⟩ := hchain j_max le_rfl
  exact minRankDist_le_rankSingletonLRCBound_of_subspace hC hr A (hA1.trans_lt hj_lt) hA2
private lemma finrank_iSup_fold [FiniteDimensional F U] {t : ℕ} (B : Fin t → Submodule F U) :
    (finrank F ↥(⨆ i : Fin t, B i) ≤ ∑ i : Fin t, finrank F (B i)) ∧
      (iSupIndep B → finrank F ↥(⨆ i : Fin t, B i) = ∑ i : Fin t, finrank F (B i)) := by
  rw [show (⨆ i : Fin t, B i : Submodule F U) = Finset.univ.sup B by simp [Finset.sup_eq_iSup]]
  suffices h : ∀ s : Finset (Fin t), (finrank F ↥(s.sup B) ≤ ∑ i ∈ s, finrank F (B i)) ∧
      (iSupIndep B → finrank F ↥(s.sup B) = ∑ i ∈ s, finrank F (B i)) from
    ⟨(h _).1, fun hi ↦ (h _).2 hi⟩
  intro s; induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih =>
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (B a) (s.sup B)
    rw [Finset.sup_insert, Finset.sum_insert ha]; refine ⟨by have := ih.1; omega, fun hind ↦ ?_⟩
    have hdisj : Disjoint (B a) (s.sup B) := (hind a).mono_right (Finset.sup_le fun i hi ↦
      le_iSup_of_le i (le_iSup_of_le (show i ≠ a from fun hia ↦ ha (hia ▸ hi)) le_rfl))
    rwa [hdisj.eq_bot, finrank_bot, add_zero, ih.2 hind] at hs
/-- Theorem 5.2 under independent local repair blocks (`arXiv:2607.24295v1`, `paper.tex` lines
1338--1416, `\label{thm:singleton-lrc}`): if `C ≠ ⊥`, `1 ≤ r`, and `C` admits
`⌈dim C / (r * dim V)⌉₊ - 1` independent local repair blocks of helper dimension at most `r`, then
`d_R(C) ≤ dim U - ⌈dim C / dim V⌉ + 2 - ⌈dim C / (r * dim V)⌉`. -/
theorem thm_singleton_lrc_of_independent_blocks [FiniteDimensional F U] [FiniteDimensional F V]
    {C : RankMetricCode F U V} (hC : C ≠ ⊥) {r : ℕ} (hr : 1 ≤ r)
    (hblocks : HasIndependentRepairBlocks C r
      (⌈(finrank F C : ℚ) / ((r * finrank F V : ℕ) : ℚ)⌉₊ - 1)) :
    (minRankDist C : ℤ) ≤ rankSingletonLRCBound (finrank F U) (finrank F V) (finrank F C) r := by
  obtain ⟨_, hm, hk⟩ := finrank_pos_of_code_ne_bot' hC
  obtain ⟨_, hj_lt⟩ := natCeil_div_props hk (Nat.mul_pos hr hm)
  set m := finrank F V; set k := finrank F C; set j_max := ⌈(k : ℚ) / ((r * m : ℕ) : ℚ)⌉₊ - 1
  rcases hasIndependentRepairBlocks_def C r j_max ▸ hblocks with ⟨W, u, hWu, hindep⟩
  set B : Fin j_max → Submodule F U := fun i ↦ W i ⊔ Submodule.span F {u i}
  set A : Submodule F U := ⨆ i : Fin j_max, B i
  have hpunc_eq : finrank F (subspacePuncture (⨆ i : Fin j_max, W i) C) =
      finrank F (subspacePuncture A C) := by
    rw [finrank_subspacePuncture_eq_iff_ker_le (iSup_mono fun i ↦ le_sup_left)]; intro f hfC hfH
    have hle : A ≤ LinearMap.ker f := iSup_le fun i z hz ↦ LinearMap.congr_fun
      ((finrank_subspacePuncture_eq_iff_ker_le (X := W i) (Y := B i) le_sup_left).mp
        (isHelperSpace_iff.mp (hWu i).2.2).2 f hfC (LinearMap.ext fun ⟨y, hy⟩ ↦
          LinearMap.congr_fun hfH ⟨y, Submodule.mem_iSup_of_mem i hy⟩)) ⟨z, hz⟩
    exact LinearMap.ext fun ⟨x, hx⟩ ↦ hle hx
  have hdim_Bi (i : Fin j_max) : finrank F (B i) = finrank F (W i) + 1 :=
    finrank_sup_span_eq (isHelperSpace_iff.mp (hWu i).2.2).1
  have hdim_A : finrank F A = (∑ i : Fin j_max, finrank F (W i)) + j_max := by
    rw [show A = ⨆ i : Fin j_max, B i from rfl, (finrank_iSup_fold B).2 hindep]
    simp [hdim_Bi, Finset.sum_add_distrib]
  have hpunc_le : finrank F (subspacePuncture A C) ≤ m * ∑ i : Fin j_max, finrank F (W i) := by
    rw [← hpunc_eq]; refine (Submodule.finrank_le _).trans ?_
    rw [finrank_hom, mul_comm]; exact Nat.mul_le_mul_left m (finrank_iSup_fold W).1
  have hA1 : finrank F (subspacePuncture A C) ≤ j_max * (r * m) := hpunc_le.trans (by
    rw [show j_max * (r * m) = m * (j_max * r) by ring]
    exact Nat.mul_le_mul_left m ((Finset.sum_le_sum fun i _ ↦ (hWu i).2.1).trans (by simp)))
  refine minRankDist_le_rankSingletonLRCBound_of_subspace hC hr A (hA1.trans_lt hj_lt) ?_
  rw [hdim_A, Nat.mul_add, add_comm]; exact Nat.add_le_add_right hpunc_le (m * j_max)
end SingletonBoundHom

section OptimalAndMRD
/-- When `m ∣ k` and `1 ≤ k / m`, the Singleton-like LRC bound at `r = k / m` simplifies to the
classical Singleton bound `n - k / m + 1` (`arXiv:2607.24295v1`, `paper.tex` lines 1419--1421). -/
theorem rankSingletonLRCBound_of_locality_eq {n m k : ℕ} (hr : 1 ≤ k / m) (hdvd : m ∣ k) :
    rankSingletonLRCBound n m k (k / m) = (n : ℤ) - (k / m : ℤ) + 1 := by
  set r := k / m; have hm_ne : m ≠ 0 := fun h0 ↦ by simp [r, h0] at hr
  have hkm : k = m * r := (Nat.mul_div_cancel' hdvd).symm
  have hq1 : (k : ℚ) / (m : ℚ) = ((r : ℤ) : ℚ) := by
    rw [hkm, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm_ne), Int.cast_natCast]
  have hq2 : (k : ℚ) / ((r * m : ℕ) : ℚ) = ((1 : ℤ) : ℚ) := by
    have hrm_q : ((r * m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero (by omega) hm_ne)
    rw [show k = r * m by rw [hkm, mul_comm], div_self hrm_q, Int.cast_one]
  rw [rankSingletonLRCBound_def, hq1, hq2, Int.ceil_intCast, Int.ceil_intCast]; omega
/-- Remark 5.3 (`arXiv:2607.24295v1`, `paper.tex` lines 1419--1423): when `dim U ≤ dim V`,
`dim V ∣ dim C`, `1 ≤ dim C / dim V`, and `C ≠ ⊤` (see `counterexample_cor_mrd_locality_top` in
`Errata.lean`), `C` is an optimal rank LRC with locality `dim C / dim V` if and only if `C` is an
MRD code. -/
theorem isOptimalRankLRC_iff_isMRDCode_of_locality_eq {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F U] [FiniteDimensional F V] {C : RankMetricCode F U V}
    (hmn : finrank F U ≤ finrank F V) (hr : 1 ≤ finrank F C / finrank F V)
    (hdvd : finrank F V ∣ finrank F C) (hCtop : C ≠ ⊤) :
    IsOptimalRankLRC C (finrank F C / finrank F V) ↔ IsMRDCode C := by
  set n := finrank F U; set m := finrank F V; set k := finrank F C
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hr
  have hkm : k = m * (k / m) := (Nat.mul_div_cancel' hdvd).symm
  have := minRankDist_le_finrank_left (C := C)
  rw [isOptimalRankLRC_def, isMRDCode_iff, max_eq_left hmn, min_eq_right hmn,
    rankSingletonLRCBound_of_locality_eq (n := n) hr hdvd]
  refine ⟨fun ⟨hC, _, _, hd_eq⟩ ↦ ⟨hC, ?_⟩, fun ⟨hC, hk_eq⟩ ↦ ?_⟩
  · have := one_le_minRankDist hC; rw [show n - minRankDist C + 1 = k / m by omega, ← hkm]
  · have hlrc := (cor_mrd_locality (isMRDCode_iff.mpr ⟨hC, by
      rwa [max_eq_left hmn, min_eq_right hmn]⟩) hmn hCtop).1
    have := Nat.eq_of_mul_eq_mul_left hm_pos (hkm.symm.trans hk_eq); exact ⟨hC, hr, hlrc, by omega⟩
end OptimalAndMRD

section ExampleOptimalCodeCA
variable {F U V : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
/-- Encoding linear map `M ↦ homCopairing M (A ∘ₗ M)` for `homCodeCA A`. -/
def homCodeCALinear (A : V →ₗ[F] V) : (U →ₗ[F] V) →ₗ[F] ((U × U) →ₗ[F] V) where
  toFun M := homCopairing M (A ∘ₗ M)
  map_add' _ _ := LinearMap.ext fun ⟨_, _⟩ ↦ by simp; abel
  map_smul' _ _ := LinearMap.ext fun ⟨_, _⟩ ↦ by simp [smul_add]
@[simp] theorem homCodeCALinear_apply (A : V →ₗ[F] V) (M : U →ₗ[F] V) :
    homCodeCALinear (U := U) A M = homCopairing M (A ∘ₗ M) := by rfl
/-- Injectivity of `M ↦ homCopairing M (A ∘ₗ M)`. -/
theorem homCodeCALinear_injective (A : V →ₗ[F] V) :
    Function.Injective (homCodeCALinear (U := U) A) := fun _ _ h ↦
  LinearMap.ext fun u ↦ by simpa using LinearMap.congr_fun h (u, 0)
/-- Homomorphism rank-metric code `C_A = {homCopairing M (A ∘ M) | M ∈ Hom(U, V)} ⊆ Hom(U × U, V)`
corresponding in product bases to `{(M | A M)}` (`arXiv:2607.24295v1`, `paper.tex` lines
1427--1439). -/
def homCodeCA (A : V →ₗ[F] V) : RankMetricCode F (U × U) V :=
  LinearMap.range (homCodeCALinear (U := U) A)
theorem homCodeCA_def (A : V →ₗ[F] V) :
    homCodeCA (U := U) A = LinearMap.range (homCodeCALinear (U := U) A) := by rfl
@[simp] theorem mem_homCodeCA_iff {A : V →ₗ[F] V} {f : (U × U) →ₗ[F] V} :
    f ∈ homCodeCA (U := U) A ↔ ∃ M : U →ₗ[F] V, homCopairing M (A ∘ₗ M) = f := by rfl
/-- The `F`-dimension of `homCodeCA A` equals `dim_F U * dim_F V`. -/
theorem finrank_homCodeCA [FiniteDimensional F U] [FiniteDimensional F V] (A : V →ₗ[F] V) :
    finrank F (homCodeCA (U := U) A) = finrank F U * finrank F V := by
  rw [homCodeCA_def, LinearMap.finrank_range_of_inj (homCodeCALinear_injective A), finrank_hom]
/-- Matrix representation of `homCodeCA A` in product domain basis `bU.prod bU` and codomain basis
`bV` equals `{(M | A_mat * M) | M ∈ F^{μ×ν}}`. -/
theorem map_toMatrix_homCodeCA {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq μ]
    [DecidableEq ν] (bU : Basis ν F U) (bV : Basis μ F V) (A : V →ₗ[F] V)
    (N : Matrix μ (ν ⊕ ν) F) :
    N ∈ (homCodeCA (U := U) A).map (LinearMap.toMatrix (bU.prod bU) bV).toLinearMap ↔
      ∃ M : Matrix μ ν F, matrixAppendCols M (LinearMap.toMatrix bV bV A * M) = N := by
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_homCodeCA_iff]
  refine ⟨fun ⟨_, ⟨M, rfl⟩, hN⟩ ↦ ⟨LinearMap.toMatrix bU bV M, hN ▸ by
      rw [toMatrix_homCopairing bU bU bV M (A ∘ₗ M), LinearMap.toMatrix_comp bU bV bV A M]⟩,
    fun ⟨M, hN⟩ ↦ ⟨homCopairing ((LinearMap.toMatrix bU bV).symm M)
      (A ∘ₗ (LinearMap.toMatrix bU bV).symm M), ⟨_, rfl⟩, hN ▸ by
      rw [toMatrix_homCopairing bU bU bV, LinearMap.toMatrix_comp bU bV bV A,
        (LinearMap.toMatrix bU bV).apply_symm_apply M]⟩⟩
private lemma sq_sub_mul_sq_ne_zero {lam : F} (hnsq : ¬ IsSquare lam) {a b : F}
    (hab : a ≠ 0 ∨ b ≠ 0) : a ^ 2 - lam * b ^ 2 ≠ 0 := fun h0 ↦ by
  by_cases hb : b = 0; · rcases hab with ha | hb' <;> simp_all
  · exact hnsq ⟨a * b⁻¹, (by
      have h1 : a ^ 2 = lam * b ^ 2 := sub_eq_zero.mp h0
      calc lam = (lam * b ^ 2) * (b⁻¹ * b⁻¹) := by field_simp [hb]
        _ = (a * b⁻¹) * (a * b⁻¹) := by rw [← h1]; ring)⟩
private lemma injective_smul_id_add_smul_of_not_isSquare {lam : F} (hnsq : ¬ IsSquare lam)
    {A : V →ₗ[F] V} (hA_sq : A ∘ₗ A = lam • LinearMap.id) {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    Function.Injective (a • (LinearMap.id : V →ₗ[F] V) + b • A) := by
  intro v₁ v₂ h; set w := v₁ - v₂
  have hv : (a • (LinearMap.id : V →ₗ[F] V) + b • A) w = 0 := by rw [map_sub, h, sub_self]
  have hAAw : A (A w) = lam • w := by simpa using LinearMap.congr_fun hA_sq w
  have hexp : (a ^ 2 - lam * b ^ 2) • w = 0 := by
    rw [show (a ^ 2 - lam * b ^ 2) • w = (a • (LinearMap.id : V →ₗ[F] V) - b • A)
      ((a • (LinearMap.id : V →ₗ[F] V) + b • A) w) by
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_add, map_smul, hAAw, smul_smul]; module, hv, map_zero]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hexp).resolve_left (sq_sub_mul_sq_ne_zero hnsq hab))
/-- If `¬ IsSquare lam` and `A ∘ₗ A = lam • id`, then `A` is bijective (`A ∈ GL(V)`). -/
theorem bijective_of_comp_self_eq_smul_id {lam : F} (hnsq : ¬ IsSquare lam) {A : V →ₗ[F] V}
    (hA_sq : A ∘ₗ A = lam • LinearMap.id) : Function.Bijective A := by
  have hlam0 : lam ≠ 0 := fun h0 ↦ hnsq (h0 ▸ ⟨0, (mul_zero 0).symm⟩)
  have hAA (x : V) : A (A x) = lam • x := by simpa using LinearMap.congr_fun hA_sq x
  refine ⟨fun v₁ v₂ h ↦ smul_right_injective V hlam0 ((hAA v₁).symm.trans ((congr_arg A h).trans
    (hAA v₂))), fun v ↦ ⟨lam⁻¹ • A v, by rw [map_smul, hAA, smul_smul, inv_mul_cancel₀ hlam0,
      one_smul]⟩⟩
/-- Uniform `2`-dimensional local subspace recovery for `homCodeCA A` when `A^2 = λ I` with
`¬ IsSquare λ` (`arXiv:2607.24295v1`, `paper.tex` lines 1427--1439). -/
theorem hasUniformLocalSubspaces_homCodeCA [FiniteDimensional F U] [FiniteDimensional F V]
    {lam : F} (hnsq : ¬ IsSquare lam) {A : V →ₗ[F] V} (hA_sq : A ∘ₗ A = lam • LinearMap.id) :
    HasUniformLocalSubspaces (homCodeCA (U := U) A) 1 := by
  rw [hasUniformLocalSubspaces_def]; intro u hu0
  let u' : U × U := (lam • u.2, u.1); let pair : Fin 2 → U × U := ![u, u']
  have hli : LinearIndependent F pair := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    rw [Fin.sum_univ_two] at hg; dsimp [pair, u'] at hg; by_contra! hne; obtain ⟨i₀, hi₀⟩ := hne
    have hc := sq_sub_mul_sq_ne_zero hnsq (by fin_cases i₀ <;> [exact Or.inl hi₀; exact Or.inr hi₀])
    have h1 : g 0 • u.1 + (g 1 * lam) • u.2 = 0 := by simpa [smul_smul] using congr_arg Prod.fst hg
    have h2 : g 1 • u.1 + g 0 • u.2 = 0 := by simpa [add_comm] using congr_arg Prod.snd hg
    have hs1 : (g 0 ^ 2 - lam * g 1 ^ 2) • u.1 = 0 := by
      rw [show (g 0 ^ 2 - lam * g 1 ^ 2) • u.1 = g 0 • (g 0 • u.1 + (g 1 * lam) • u.2) -
        (g 1 * lam) • (g 1 • u.1 + g 0 • u.2) by module, h1, h2, smul_zero, smul_zero, sub_self]
    have hs2 : (g 0 ^ 2 - lam * g 1 ^ 2) • u.2 = 0 := by
      rw [show (g 0 ^ 2 - lam * g 1 ^ 2) • u.2 = g 0 • (g 1 • u.1 + g 0 • u.2) -
        g 1 • (g 0 • u.1 + (g 1 * lam) • u.2) by module, h1, h2, smul_zero, smul_zero, sub_self]
    exact hu0 (Prod.ext ((smul_eq_zero.mp hs1).resolve_left hc)
      ((smul_eq_zero.mp hs2).resolve_left hc))
  set W : Submodule F (U × U) := Submodule.span F (Set.range pair)
  have hWdim : finrank F W = 2 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨W, Submodule.subset_span ⟨0, rfl⟩, hWdim.le, fun S hSW hSdim ↦ ?_⟩
  rw [finrank_subspacePuncture_eq_iff_ker_le hSW]
  have hS_ne : S ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot, hWdim] at hSdim; omega
  obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne
  rcases Finsupp.mem_span_range_iff_exists_finsupp.mp (hSW hxS) with ⟨c, hcx⟩
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two] at hcx; dsimp [pair] at hcx
  have hab : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra h0; simp only [not_or, not_not] at h0
    exact hx0 (hcx.symm.trans (by rw [h0.1, h0.2, zero_smul, zero_smul, add_zero]))
  intro f hfC hfS; rcases mem_homCodeCA_iff.mp hfC with ⟨M, rfl⟩
  have hfu' : homCopairing M (A ∘ₗ M) u' = A (homCopairing M (A ∘ₗ M) u) := by
    have hAA : A (A (M u.2)) = lam • M u.2 := by simpa using LinearMap.congr_fun hA_sq (M u.2)
    simp only [u', homCopairing_apply, LinearMap.comp_apply, map_smul, map_add, hAA, add_comm]
  have hfu0 : homCopairing M (A ∘ₗ M) u = 0 :=
    injective_smul_id_add_smul_of_not_isSquare (V := V) hnsq hA_sq hab <| by
      have hfx : homCopairing M (A ∘ₗ M) x =
          (c 0 • (LinearMap.id : V →ₗ[F] V) + c 1 • A) (homCopairing M (A ∘ₗ M) u) := by
        rw [← hcx, map_add, map_smul, map_smul]; simp [hfu']
      exact (hfx.symm.trans (LinearMap.congr_fun hfS ⟨x, hxS⟩)).trans (map_zero _).symm
  have hW_ker : W ≤ LinearMap.ker (homCopairing M (A ∘ₗ M)) := Submodule.span_le.mpr <| by
    rintro _ ⟨i, rfl⟩; fin_cases i
    · exact hfu0
    · change homCopairing M (A ∘ₗ M) u' = 0; rw [hfu', hfu0, map_zero]
  exact LinearMap.ext fun ⟨w, hwW⟩ ↦ hW_ker hwW
/-- When `A^2 = λ I` with `¬ IsSquare λ`, `homCodeCA A` is `1`-rank locally recoverable. -/
theorem isRankLRC_homCodeCA [FiniteDimensional F U] [FiniteDimensional F V] {lam : F}
    (hnsq : ¬ IsSquare lam) {A : V →ₗ[F] V} (hA_sq : A ∘ₗ A = lam • LinearMap.id) :
    IsRankLRC (homCodeCA (U := U) A) 1 := (hasUniformLocalSubspaces_homCodeCA hnsq hA_sq).isRankLRC
/-- Every nonzero codeword of `homCodeCA A` (`A^2 = λ I`, `¬ IsSquare λ`) has rank weight at least
`2` (`arXiv:2607.24295v1`, `paper.tex` lines 1438--1439). -/
theorem two_le_rankWeight_of_mem_homCodeCA [FiniteDimensional F V] {lam : F}
    (hnsq : ¬ IsSquare lam) {A : V →ₗ[F] V} (hA_sq : A ∘ₗ A = lam • LinearMap.id)
    {f : (U × U) →ₗ[F] V} (hf : f ∈ homCodeCA (U := U) A) (hf0 : f ≠ 0) : 2 ≤ rankWeight f := by
  rcases mem_homCodeCA_iff.mp hf with ⟨M, rfl⟩
  have ⟨u₀, hu₀⟩ : ∃ u₀ : U, M u₀ ≠ 0 := by
    by_contra! hall; exact hf0 (LinearMap.ext fun ⟨u₁, u₂⟩ ↦ by simp [homCopairing_apply, hall])
  let cols : Fin 2 → V := ![M u₀, A (M u₀)]
  have hli : LinearIndependent F cols := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    rw [Fin.sum_univ_two] at hg; dsimp [cols] at hg; by_contra! hne; obtain ⟨i₀, hi₀⟩ := hne
    have hinj := injective_smul_id_add_smul_of_not_isSquare hnsq hA_sq
      (by fin_cases i₀ <;> [exact Or.inl hi₀; exact Or.inr hi₀])
    exact hu₀ (hinj (by simpa using hg))
  have hspan_le : Submodule.span F (Set.range cols) ≤ LinearMap.range (homCopairing M (A ∘ₗ M)) :=
    Submodule.span_le.mpr <| by rintro _ ⟨i, rfl⟩; fin_cases i <;>
      [exact ⟨(u₀, 0), by simp [cols]⟩; exact ⟨(0, u₀), by simp [cols]⟩]
  rw [rankWeight_def, ← show finrank F (Submodule.span F (Set.range cols)) = 2 by
    rw [finrank_span_eq_card hli, Fintype.card_fin]]
  exact Submodule.finrank_mono hspan_le
private lemma rankSingletonLRCBound_homCodeCA {n m : ℕ} (hm : 1 ≤ m) :
    rankSingletonLRCBound (n + n) m (n * m) 1 = 2 := by
  have hq : ((n * m : ℕ) : ℚ) / (m : ℚ) = ((n : ℤ) : ℚ) := by
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega)), Int.cast_natCast]
  rw [rankSingletonLRCBound_def, show ((1 * m : ℕ) : ℚ) = (m : ℚ) by rw [one_mul], hq,
    Int.ceil_intCast]; omega
/-- Exact minimum rank distance `d_R(homCodeCA A) = 2` when `1 ≤ dim U`, `1 ≤ dim V`, `A^2 = λ I`,
and `¬ IsSquare λ` (`arXiv:2607.24295v1`, `paper.tex` lines 1432--1439). -/
theorem minRankDist_homCodeCA [FiniteDimensional F U] [FiniteDimensional F V]
    (hU : 1 ≤ finrank F U) (hV : 1 ≤ finrank F V) {lam : F} (hnsq : ¬ IsSquare lam)
    {A : V →ₗ[F] V} (hA_sq : A ∘ₗ A = lam • LinearMap.id) :
    minRankDist (homCodeCA (U := U) A) = 2 := by
  have hfinC := finrank_homCodeCA (U := U) A
  have hC_ne : homCodeCA (U := U) A ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hfinC; have := Nat.mul_pos hU hV; omega
  have hge := (le_minRankDist_iff hC_ne).mpr fun _ hf hf0 ↦
    two_le_rankWeight_of_mem_homCodeCA hnsq hA_sq hf hf0
  have hle_z := thm_singleton_lrc hC_ne (hasUniformLocalSubspaces_homCodeCA hnsq hA_sq)
  rw [finrank_prod, hfinC, rankSingletonLRCBound_homCodeCA hV] at hle_z; omega
/-- Example 5.4 (`arXiv:2607.24295v1`, `paper.tex` lines 1427--1439): for `1 ≤ dim U`, `1 ≤ dim V`,
`¬ IsSquare λ`, and `A^2 = λ I`, `homCodeCA A` is an optimal `1`-rank locally recoverable code. -/
theorem isOptimalRankLRC_homCodeCA [FiniteDimensional F U] [FiniteDimensional F V]
    (hU : 1 ≤ finrank F U) (hV : 1 ≤ finrank F V) {lam : F} (hnsq : ¬ IsSquare lam)
    {A : V →ₗ[F] V} (hA_sq : A ∘ₗ A = lam • LinearMap.id) :
    IsOptimalRankLRC (homCodeCA (U := U) A) 1 := by
  have hfinC := finrank_homCodeCA (U := U) A
  have hC_ne : homCodeCA (U := U) A ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hfinC; have := Nat.mul_pos hU hV; omega
  refine (isOptimalRankLRC_def _ _).mpr ⟨hC_ne, le_rfl, isRankLRC_homCodeCA hnsq hA_sq, ?_⟩
  rw [minRankDist_homCodeCA hU hV hnsq hA_sq, finrank_prod, hfinC,
    rankSingletonLRCBound_homCodeCA hV]; rfl
/-- Matrix counterpart of Example 5.4 (`arXiv:2607.24295v1`, `paper.tex` lines 1427--1439): for
nonempty finite `μ, ν` and `A : Matrix μ μ F` with `A * A = λ • 1` and `¬ IsSquare λ`, the
matrix code `{(M | A * M)}` has dimension `|μ| * |ν|`, matrix locality `1`, and distance `2`. -/
theorem example_optimal_matrix_code_CA {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq μ]
    [DecidableEq ν] [Nonempty μ] [Nonempty ν] {lam : F} (hnsq : ¬ IsSquare lam)
    {A : Matrix μ μ F} (hA_sq : A * A = lam • 1) :
    let bU := Pi.basisFun F ν; let bV := Pi.basisFun F μ
    let CM := (homCodeCA (U := ν → F) (Matrix.toLin' A)).map
      (LinearMap.toMatrix (bU.prod bU) bV).toLinearMap
    (∀ N, N ∈ CM ↔ ∃ M : Matrix μ ν F, matrixAppendCols M (A * M) = N) ∧
      finrank F CM = Fintype.card μ * Fintype.card ν ∧
      IsMatrixRankLRC CM 1 ∧ sInf {w : ℕ | ∃ N ∈ CM, N ≠ 0 ∧ N.rank = w} = 2 := by
  let bU := Pi.basisFun F ν; let bV := Pi.basisFun F μ; let ALin := Matrix.toLin' A
  have hALin_sq : ALin ∘ₗ ALin = lam • LinearMap.id := LinearMap.ext fun x ↦ by
    change Matrix.toLin' A (Matrix.toLin' A x) = lam • x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hA_sq, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  set CH := homCodeCA (U := ν → F) ALin; set eMat := LinearMap.toMatrix (bU.prod bU) bV
  have hU_pos : 1 ≤ finrank F (ν → F) := by rw [finrank_pi]; exact Fintype.card_pos
  have hV_pos : 1 ≤ finrank F (μ → F) := by rw [finrank_pi]; exact Fintype.card_pos
  refine ⟨fun N ↦ ?_, ?_, (isRankLRC_iff_isMatrixRankLRC (bU.prod bU) bV CH 1).mp
      (isRankLRC_homCodeCA hnsq hALin_sq), ?_⟩
  · rw [map_toMatrix_homCodeCA bU bV ALin N, show LinearMap.toMatrix bV bV ALin = A from
      LinearMap.toMatrix'_toLin' A]
  · rw [eMat.finrank_map_eq, finrank_homCodeCA, finrank_pi, finrank_pi, mul_comm]
  · rw [← minRankDist_homCodeCA hU_pos hV_pos hnsq hALin_sq, minRankDist_def]; congr 1; ext w
    simp only [Set.mem_ofPred, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨_, ⟨f, hfC, rfl⟩, hNf0, hNw⟩ ↦ ⟨f, hfC, (map_ne_zero_iff eMat eMat.injective).mp
        hNf0, (toMatrix_rank_eq_rankWeight (bU.prod bU) bV f).symm.trans hNw⟩,
      fun ⟨f, hfC, hf0, hfw⟩ ↦ ⟨eMat f, ⟨f, hfC, rfl⟩, (map_ne_zero_iff eMat eMat.injective).mpr
        hf0, (toMatrix_rank_eq_rankWeight (bU.prod bU) bV f).trans hfw⟩⟩
end ExampleOptimalCodeCA

section VectorSingletonLRC
private lemma toMatrix_subtype_props {F ι : Type*} [Field F] [Finite ι]
    (S : Submodule F (ι → F)) :
    let bS := finBasis F S; let bU := Pi.basisFun F ι
    let BS := LinearMap.toMatrix bS bU S.subtype
    Submodule.span F (Set.range BS.transpose) = S ∧ BS.rank = finrank F S := by
  cases nonempty_fintype ι; classical
  let bS := finBasis F S; let bU := Pi.basisFun F ι; set BS := LinearMap.toMatrix bS bU S.subtype
  have hspan := map_equivFun_colSupp bS bU S.subtype
  rw [show bU.equivFun.toLinearMap = LinearMap.id by ext v j; simp [bU],
    Submodule.map_id, colSupp_def, Submodule.range_subtype] at hspan
  exact ⟨by rw [show Set.range BS.transpose = Set.range BS.col from rfl, ← hspan], by
    rw [toMatrix_rank_eq_rankWeight bS bU S.subtype, rankWeight_def, Submodule.range_subtype]⟩
variable {F K ι : Type*} [Field F] [Field K] [Algebra F K] [Fintype ι]
private lemma vecMatrixMul_eq_zero_iff {σ : Type*} (M : Matrix ι σ F) (c : ι → K) :
    vecMatrixMul K M c = 0 ↔
      ∀ v ∈ Submodule.span F (Set.range M.transpose), ∑ j : ι, v j • c j = 0 := by
  refine ⟨fun h v hv ↦ ?_, fun h ↦ funext fun i ↦ by
    rw [vecMatrixMul_apply]; exact h (M.transpose i) (Submodule.subset_span ⟨i, rfl⟩)⟩
  let L : (ι → F) →ₗ[F] K :=
    { toFun := fun v ↦ ∑ j : ι, v j • c j, map_add' := fun _ _ ↦ by simp [add_smul,
        Finset.sum_add_distrib], map_smul' := fun a v ↦ by simp [Finset.smul_sum, mul_smul] }
  exact (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ by
    simpa [L, vecMatrixMul_apply] using congr_fun h i) : _ ≤ LinearMap.ker L) hv
/-- Uniform vector local subspace coverings imply `r`-rank local recoverability over `F`. -/
theorem HasVecUniformLocalSubspaces.isVecRankLRC {C : LinearCode K ι} {r : ℕ}
    (h : HasVecUniformLocalSubspaces F C r) : IsVecRankLRC F C r := by
  classical
  rw [isVecRankLRC_iff]; intro u hu0
  obtain ⟨W, huW, _, hWhyp⟩ := (hasVecUniformLocalSubspaces_def F C r ▸ h) u hu0
  obtain ⟨S, hSW, huS, hSdim, hsup⟩ := complement_hyperplane_eq_span_sup huW hu0
  obtain ⟨hBS_span, hBS_rk⟩ := toMatrix_subtype_props S
  obtain ⟨hBW_span, hBW_rk⟩ := toMatrix_subtype_props W
  set BS := LinearMap.toMatrix (finBasis F S) (Pi.basisFun F ι) S.subtype
  set BW := LinearMap.toMatrix (finBasis F W) (Pi.basisFun F ι) W.subtype
  have happend : Submodule.span F (Set.range (matrixAppendVec BS u).transpose) = W := by
    have hrng : Set.range (matrixAppendVec BS u).transpose = Set.range BS.transpose ∪ {u} := by
      ext v; simp only [Set.mem_union, Set.mem_singleton_iff]
      refine ⟨fun ⟨col, hc⟩ ↦ hc ▸ ?_, fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨Sum.inl i, hi ▸ by ext; simp⟩)
        (fun hu ↦ ⟨Sum.inr (), hu ▸ by ext; simp⟩)⟩
      rcases col with i | ⟨⟩ <;> [exact Or.inl ⟨i, by ext; simp⟩; exact Or.inr (by ext; simp)]
    rw [hrng, Submodule.span_union, hBS_span, hsup]
  refine (hasVecRankLocality_def F C r u).mpr
    ⟨finrank F S, by omega, BS, hBS_rk, hBS_span.symm ▸ huS, ?_⟩
  rw [hWhyp (finrank F S) (finrank F W) BS BW (hBS_span.trans_le hSW) hBW_span hBS_rk hBW_rk hSdim,
    finrank_vecMatrixPuncture_eq_of_span_eq C (hBW_span.trans happend.symm)]
/-- Corollary 5.5 (`arXiv:2607.24295v1`, `paper.tex` lines 1443--1451,
`\label{coro:Singleton-lrc-fqm}`; see `counterexample_cor_singleton_lrc_fqm` in `Errata.lean`):
for a finite extension `K / F` and nonzero `C : LinearCode K ι` satisfying
`HasVecUniformLocalSubspaces F C r`, `d_R(C) ≤ |ι| - dim_K C + 2 - ⌈dim_K C / r⌉`. -/
theorem cor_singleton_lrc_fqm [FiniteDimensional F K] {C : LinearCode K ι} (hC : C ≠ ⊥) {r : ℕ}
    (hunif : HasVecUniformLocalSubspaces F C r) :
    (vecMinRankDist F C : ℤ) ≤
      (Fintype.card ι : ℤ) - finrank K C + 2 - ⌈(finrank K C : ℚ) / (r : ℚ)⌉ := by
  classical
  set m := finrank F K; have hm_pos : 1 ≤ m := finrank_pos; let Γ := finBasis F K
  let bU := Pi.basisFun F ι; let bV := Pi.basisFun F (Fin m)
  set MC := vecCodeToMatrixCode Γ (C.restrictScalars F)
  set HC : RankMetricCode F (ι → F) (Fin m → F) := MC.map Matrix.toLin'.toLinearMap
  have hHC_toMat : HC.map (LinearMap.toMatrix bU bV).toLinearMap = MC := by
    change (MC.map Matrix.toLin'.toLinearMap).map LinearMap.toMatrix'.toLinearMap = MC; ext M; simp
  have hfinHC : finrank F HC = m * finrank K C := by
    rw [Matrix.toLin'.finrank_map_eq, prop_vec_to_mat Γ C]
  have hHC_ne : HC ≠ ⊥ := by
    obtain ⟨c₀, hc₀, hc₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC; intro hbot
    have hmem : Matrix.toLin' (vecToMatrix Γ c₀) ∈ HC :=
      Submodule.mem_map.mpr ⟨vecToMatrix Γ c₀, mem_vecCodeToMatrixCode_iff.mpr ⟨c₀, hc₀, rfl⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact (map_ne_zero_iff (vecToMatrix Γ) (vecToMatrix_injective Γ)).mpr hc₀0
      (Matrix.toLin'.injective (hmem.trans (map_zero _).symm))
  have hpunc_dim (S : Submodule F (ι → F)) : finrank F (subspacePuncture S HC) =
      m * finrank K (vecMatrixPuncture (LinearMap.toMatrix (finBasis F S) bU S.subtype) C) := by
    have hmap := map_toMatrix_rankPuncture (finBasis F S) bU bV S.subtype HC
    rw [← subspacePuncture_def, hHC_toMat] at hmap
    rw [← (LinearMap.toMatrix (finBasis F S) bV).finrank_map_eq, hmap,
      ← vecCodeToMatrixCode_vecMatrixPuncture, ← restrictScalars_vecMatrixPuncture, prop_vec_to_mat]
  have hunif_HC : HasUniformLocalSubspaces HC r := by
    rw [hasUniformLocalSubspaces_def]; intro u hu0
    obtain ⟨W, huW, hWdim, hWhyp⟩ := (hasVecUniformLocalSubspaces_def F C r ▸ hunif) u hu0
    refine ⟨W, huW, hWdim, fun S hSW hSdim ↦ ?_⟩
    obtain ⟨hBS_span, hBS_rk⟩ := toMatrix_subtype_props S
    obtain ⟨hBW_span, hBW_rk⟩ := toMatrix_subtype_props W
    rw [hpunc_dim S, hpunc_dim W,
      hWhyp (finrank F S) (finrank F W) _ _ (hBS_span.trans_le hSW) hBW_span hBS_rk hBW_rk hSdim]
  have hd_eq : minRankDist HC = vecMinRankDist F C := by
    rw [← minMatrixRank_vecCodeToMatrixCode Γ C, minRankDist_def]; congr 1; ext w
    simp only [Set.mem_ofPred]
    have hrk (M : Matrix (Fin m) ι F) : rankWeight (Matrix.toLin' M) = M.rank := by
      rw [← toMatrix_rank_eq_rankWeight bU bV (Matrix.toLin' M)]
      change (LinearMap.toMatrix' (Matrix.toLin' M)).rank = M.rank; rw [LinearMap.toMatrix'_toLin']
    refine ⟨fun ⟨_, hm, h0, hw⟩ ↦ ?_, fun ⟨M, hm, h0, hw⟩ ↦ ⟨Matrix.toLin' M,
      Submodule.mem_map.mpr ⟨M, hm, rfl⟩,
      (map_ne_zero_iff Matrix.toLin' Matrix.toLin'.injective).mpr h0, (hrk M).trans hw⟩⟩
    rcases Submodule.mem_map.mp hm with ⟨M, hMC, rfl⟩
    exact ⟨M, hMC, fun h0' ↦ h0 (by simp [h0']), (hrk M).symm.trans hw⟩
  have hbound := thm_singleton_lrc hHC_ne hunif_HC
  rw [hd_eq, finrank_pi, finrank_fin_fun, hfinHC, rankSingletonLRCBound_def] at hbound
  set k := finrank K C; have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show ((m * k : ℕ) : ℚ) / (m : ℚ) = ((k : ℤ) : ℚ) by
      rw [Nat.cast_mul, mul_div_cancel_left₀ _ hm_ne, Int.cast_natCast],
    show ((m * k : ℕ) : ℚ) / ((r * m : ℕ) : ℚ) = (k : ℚ) / (r : ℚ) by
      rw [Nat.cast_mul, Nat.cast_mul, mul_comm (r : ℚ) (m : ℚ), mul_div_mul_left _ _ hm_ne],
    Int.ceil_intCast] at hbound; exact hbound
attribute [local instance] isPerfPair_orthonormalBilinForm
/-- Bridge from homomorphism row-nondegeneracy (`codeRowSupp = ⊤`) of the matrix expansion of `C`
to `F`-coordinate nondegeneracy `∀ u ≠ 0, ∃ c ∈ C, ∑ j, u j • c j ≠ 0`. -/
theorem vec_row_nondegenerate_of_codeRowSupp_eq_top {μ : Type*} [Finite μ] [DecidableEq ι]
    (Γ : Basis μ F K) {C : LinearCode K ι}
    (hrow : codeRowSupp (Pi.basisFun F ι).orthonormalBilinForm
      (Pi.basisFun F μ).orthonormalBilinForm
      ((vecCodeToMatrixCode Γ (C.restrictScalars F)).map Matrix.toLin'.toLinearMap) = ⊤) :
    ∀ u : ι → F, u ≠ 0 → ∃ c ∈ C, ∑ j : ι, u j • c j ≠ 0 := by
  cases nonempty_fintype μ
  let B₁ := (Pi.basisFun F ι).orthonormalBilinForm
  let B₂ := (Pi.basisFun F μ).orthonormalBilinForm
  intro u hu0; by_contra! hall; apply hu0
  have horth : u ∈ orthCompl B₁ (codeRowSupp B₁ B₂
      ((vecCodeToMatrixCode Γ (C.restrictScalars F)).map Matrix.toLin'.toLinearMap)) := by
    rw [mem_orthCompl_iff, codeRowSupp_def]; intro w hw
    have hle : ⨆ f ∈ ((vecCodeToMatrixCode Γ (C.restrictScalars F)).map Matrix.toLin'.toLinearMap),
        rowSupp B₁ B₂ f ≤ LinearMap.ker (B₁ u) := iSup₂_le fun f hf ↦ by
      rcases Submodule.mem_map.mp hf with ⟨_, hMC, rfl⟩
      rcases mem_vecCodeToMatrixCode_iff.mp hMC with ⟨c, hcC, rfl⟩
      rintro y hy; rcases mem_rowSupp_iff.mp hy with ⟨v, rfl⟩
      rw [LinearMap.mem_ker, apply_homAdjoint_right, Module.Basis.orthonormalBilinForm_apply]
      have hcoord : (vecToMatrix Γ c *ᵥ u) = 0 := funext fun i ↦ by
        have h0 : Γ.repr (∑ j : ι, u j • c j) i = 0 := by
          rw [hall c hcC, map_zero, Finsupp.zero_apply]
        simpa [Matrix.mulVec, dotProduct, mul_comm] using h0
      simp [Matrix.toLin'_apply, Module.Basis.coord_apply, hcoord]
    exact LinearMap.mem_ker.mp (hle hw)
  rwa [hrow, orthCompl_top, Submodule.mem_bot] at horth
/-- Every rank row-nondegenerate `K`-linear `1`-rank LRC automatically satisfies
`HasVecUniformLocalSubspaces F C 1` (`arXiv:2607.24295v1`, `paper.tex` lines 1443--1451). -/
theorem hasVecUniformLocalSubspaces_one_of_isVecRankLRC {C : LinearCode K ι}
    (hrow : ∀ u : ι → F, u ≠ 0 → ∃ c ∈ C, ∑ j : ι, u j • c j ≠ 0)
    (hlrc : IsVecRankLRC F C 1) : HasVecUniformLocalSubspaces F C 1 := by
  rw [hasVecUniformLocalSubspaces_def]; intro u hu0
  rcases (hasVecRankLocality_def F C 1 u).mp ((isVecRankLRC_iff F).mp hlrc u hu0) with
    ⟨r', hr', B, hBrk, huB, hdim⟩
  obtain ⟨lam, hlam⟩ := (prop_equiv_mot_dual C u rfl).1.mp hdim
  have hr'1 : r' = 1 := (Nat.le_one_iff_eq_zero_or_eq_one.mp hr').resolve_left fun h0 ↦ by
    subst h0; obtain ⟨c, hcC, hcu⟩ := hrow u hu0; exact hcu (by simpa using hlam c hcC)
  subst hr'1; let b : ι → F := B.transpose 0; let μ₀ : K := lam 0
  have hrel c (hcC : c ∈ C) : (∑ j : ι, u j • c j) = μ₀ * (∑ j : ι, b j • c j) := by
    simpa [b, μ₀, Fin.sum_univ_one] using hlam c hcC
  have hub_span : u ∉ Submodule.span F {b} := fun hub ↦ huB <| by
    rwa [show Set.range B.transpose = {b} from
      Set.ext fun v ↦ ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm, fun h ↦ ⟨0, h.symm⟩⟩]
  have hb0 : b ≠ 0 := fun hb0 ↦ by
    obtain ⟨c, hcC, hcu⟩ := hrow u hu0; apply hcu; rw [hrel c hcC]; simp [hb0]
  let pair : Fin 2 → (ι → F) := ![u, b]
  have hli : LinearIndependent F pair := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    rw [Fin.sum_univ_two] at hg; dsimp [pair] at hg
    have hg0 : g 0 = 0 := by
      by_contra hg0; apply hub_span; rw [Submodule.mem_span_singleton]; refine ⟨-(g 0)⁻¹ * g 1, ?_⟩
      rw [neg_mul, neg_smul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left hg, smul_smul,
        inv_mul_cancel₀ hg0, one_smul]
    have hg1 : g 1 = 0 := by
      rw [hg0, zero_smul, zero_add, smul_eq_zero] at hg; exact hg.resolve_right hb0
    fin_cases i <;> assumption
  set W : Submodule F (ι → F) := Submodule.span F (Set.range pair)
  have hWdim : finrank F W = 2 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨W, Submodule.subset_span ⟨0, rfl⟩, hWdim.le, fun s w BS BW hBSW hBWW hBSrk _ hs1 ↦ ?_⟩
  obtain rfl : s = 1 := by omega
  let x : ι → F := BS.transpose 0
  have hx0 : x ≠ 0 := fun h0 ↦ by
    have hBS0 : BS = 0 := by ext j i; fin_cases i; exact congr_fun h0 j
    rw [hBS0, Matrix.rank_zero] at hBSrk; omega
  rcases Finsupp.mem_span_range_iff_exists_finsupp.mp
    (hBSW (Submodule.subset_span ⟨0, rfl⟩)) with ⟨d, hdx⟩
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two] at hdx; dsimp [pair] at hdx
  set γ : K := algebraMap F K (d 0) * μ₀ + algebraMap F K (d 1)
  have hγ_rel c (hcC : c ∈ C) : (∑ j : ι, x j • c j) = γ * (∑ j : ι, b j • c j) := by
    have hx_eval : (∑ j : ι, x j • c j) =
        d 0 • (∑ j : ι, u j • c j) + d 1 • (∑ j : ι, b j • c j) := by
      dsimp only [x]; rw [← hdx]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
        Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
    rw [hx_eval, hrel c hcC, Algebra.smul_def, Algebra.smul_def]; ring
  have hγ0 : γ ≠ 0 := fun h0 ↦ by
    obtain ⟨c, hcC, hcx⟩ := hrow x hx0; exact hcx (by rw [hγ_rel c hcC, h0, zero_mul])
  have hBS_iff c (hc : c ∈ C) : vecMatrixMul K BS c = 0 ↔ ∑ j : ι, b j • c j = 0 :=
    ⟨fun hBS ↦ (mul_eq_zero.mp <| by
        have h0 := congr_fun hBS 0; rw [vecMatrixMul_apply] at h0
        rwa [show (∑ j : ι, BS j 0 • c j) = ∑ j : ι, x j • c j from rfl, hγ_rel c hc] at h0
      ).resolve_left hγ0, fun hb ↦ funext fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        rw [vecMatrixMul_apply, show (∑ j : ι, BS j 0 • c j) = ∑ j : ι, x j • c j from rfl,
          hγ_rel c hc, hb, mul_zero]; rfl⟩
  have hBW_iff c (hc : c ∈ C) : vecMatrixMul K BW c = 0 ↔ ∑ j : ι, b j • c j = 0 :=
    ⟨fun hBW ↦ (vecMatrixMul_eq_zero_iff BW c).mp hBW b
        (hBWW.symm ▸ (Submodule.subset_span ⟨1, rfl⟩ : pair 1 ∈ W)),
     fun hb ↦ (vecMatrixMul_eq_zero_iff BW c).mpr fun v hv ↦ by
        rw [hBWW] at hv; rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hv with ⟨α, rfl⟩
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
        simp [pair, smul_eq_mul, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, mul_smul,
          hrel c hc, hb]⟩
  have hfin {σ : Type} (M : Matrix ι σ F) : finrank K (vecMatrixPuncture M C) +
      finrank K (LinearMap.ker ((vecMatrixMul K M).domRestrict C)) = finrank K C := by
    have h := LinearMap.finrank_range_add_finrank_ker ((vecMatrixMul K M).domRestrict C)
    rwa [show LinearMap.range ((vecMatrixMul K M).domRestrict C) = vecMatrixPuncture M C by
      ext; simp] at h
  have hker_eq : LinearMap.ker ((vecMatrixMul K BS).domRestrict C) =
      LinearMap.ker ((vecMatrixMul K BW).domRestrict C) := by
    ext ⟨c, hcC⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, hBS_iff c hcC, hBW_iff c hcC]
  have h1 := hfin BS; have h2 := hfin BW; rw [hker_eq] at h1; omega
/-- Unconditional Corollary 5.5 at `r = 1` (`arXiv:2607.24295v1`, `paper.tex` lines 1443--1451):
for any nonzero rank row-nondegenerate `K`-linear `1`-rank LRC `C : LinearCode K ι` over a finite
extension `K / F`, `d_R(C) ≤ |ι| - 2 * dim_K C + 2`. -/
theorem cor_singleton_lrc_fqm_one [FiniteDimensional F K] {C : LinearCode K ι} (hC : C ≠ ⊥)
    (hrow : ∀ u : ι → F, u ≠ 0 → ∃ c ∈ C, ∑ j : ι, u j • c j ≠ 0)
    (hlrc : IsVecRankLRC F C 1) :
    (vecMinRankDist F C : ℤ) ≤ (Fintype.card ι : ℤ) - 2 * finrank K C + 2 := by
  have h := cor_singleton_lrc_fqm hC (hasVecUniformLocalSubspaces_one_of_isVecRankLRC hrow hlrc)
  rw [show (finrank K C : ℚ) / ((1 : ℕ) : ℚ) = ((finrank K C : ℤ) : ℚ) by simp,
    Int.ceil_intCast] at h; linarith
/-- Remark 5.6 (`arXiv:2607.24295v1`, `paper.tex` lines 1453--1455): for `1 ≤ dim_K C < |ι|`,
a `K`-linear code `C : LinearCode K ι` is `(dim_K C)`-rank locally recoverable and attains the
vector Singleton-like bound at `r = dim_K C` if and only if `C` is a vector MRD code. -/
theorem isVecMRDCode_iff_optimal_of_locality_eq {C : LinearCode K ι}
    (hk_pos : 1 ≤ finrank K C) (hk_lt : finrank K C < Fintype.card ι) :
    (IsVecRankLRC F C (finrank K C) ∧
      (vecMinRankDist F C : ℤ) =
        (Fintype.card ι : ℤ) - finrank K C + 2 - ⌈(finrank K C : ℚ) / (finrank K C : ℚ)⌉) ↔
      IsVecMRDCode F C := by
  set k := finrank K C
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by
    have h0 : k = 0 := by dsimp [k]; rw [hbot, finrank_bot]
    omega
  have hk_q : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_le : vecMinRankDist F C ≤ Fintype.card ι := by
    classical
    obtain ⟨c, hcC, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    rw [vecMinRankDist_def]
    refine (Nat.sInf_le (⟨c, hcC, hc0, rfl⟩ :
      vecRankWeight F c ∈ {w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ vecRankWeight F c = w})).trans ?_
    rw [vecRankWeight_def]; exact (finrank_span_le_card (Set.range c)).trans
      (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp))
  rw [show (k : ℚ) / (k : ℚ) = ((1 : ℤ) : ℚ) by rw [div_self hk_q, Int.cast_one],
    Int.ceil_intCast, isVecMRDCode_iff]
  exact ⟨fun ⟨_, hd_eq⟩ ↦ ⟨hC_ne, by omega⟩, fun ⟨_, hk_eq⟩ ↦
    ⟨(cor_vec_localite_mrd ((isVecMRDCode_iff F).mpr ⟨hC_ne, hk_eq⟩) hk_lt).1, by omega⟩⟩

end VectorSingletonLRC
end Papers.arxiv_2607_24295
