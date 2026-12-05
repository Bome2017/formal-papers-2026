module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Linghao Zhang, Ioana Dumitriu, and Jiawang Nie,
"Rank One Completion for Higher Order Tensors", arXiv:2604.23104 (v1),
https://arxiv.org/abs/2604.23104. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_23104.RecursiveCompletion

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Worked Benchmarks for Recursive Rank-One Tensor Completion

Verifies extractability, spectral-gap bounds, recursive execution chains, and exact rank-one
completion uniqueness for the worked order-`5` (`2 × 2 × 2 × 2 × 2`) and order-`4`
(`3 × 3 × 5 × 9`) benchmark tensors under standard Lean axioms.

## Source correspondence

Formalizes Example 4.3 and Example 6.1 of `arXiv:2604.23104v1`:
* Example 4.3 (lines 1535–1576): `example43Obs`, `example43Tensor`, `example43Tuple`,
  `example43Obs1`, `example43Obs2`, `example43Obs3`, `example43Obs4`, `example43PaperChain`,
  `example43PaperChain_steps_and_output`, `example43RecursiveChain`,
  `example43RecursiveChain_extractable_and_completion`, `isRankOneDeterminable_example43`,
  `hasUniqueTensorRankOneCompletion_example43`.
* Example 6.1 (lines 2107–2145): `example61Dim`, `example61Obs`, `example61Tensor`,
  `example61Tuple`, `example61StepVec0`, `example61StepVec1`, `example61StepVec2`,
  `example61Chain`, `example61Chain_extractable_and_output`,
  `isRankOneDeterminable_example61`, `hasUniqueTensorRankOneCompletion_example61`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_23104

open Matrix
open scoped InnerProductSpace

/-! ### 1. Extractability and Spectral-Gap Criteria for Worked Tensor Benchmarks -/

section BenchmarkHelpers

private lemma fin_eval_congr {m : ℕ} {d : Fin m → ℕ} (f : (t : Fin m) → Fin (d t))
    {a b : Fin m} (hab : a = b) : (f a).1 = (f b).1 := by subst hab; rfl

private lemma dep_fun_apply_congr {m : ℕ} {d : Fin m → ℕ} (u : (t : Fin m) → Fin (d t) → ℝ)
    {a b : Fin m} (hab : a = b) {x : Fin (d a)} {y : Fin (d b)} (hxy : x.1 = y.1) :
    u a x = u b y := by
  subst hab; exact congrArg (u a) (Fin.ext hxy)

private lemma mem_flatObs_iff_exists {m : ℕ} {n : Fin m → ℕ}
    {Ω : Finset ((t : Fin m) → Fin (n t))} {k : Fin m} {r : FlatRowIdx n k} {j : Fin (n k)} :
    (r, j) ∈ flatObs Ω k ↔
      ∃ idx ∈ Ω, (∀ s : Fin (m - 1), idx (succAbovePred k s) = ofLex r s) ∧ idx k = j := by
  rw [mem_flatObs]
  refine ⟨fun h ↦ ⟨_, h, fun s ↦ modeSplitEquiv_symm_succAbovePred n k (ofLex r) j s,
    modeSplitEquiv_symm_self n k (ofLex r) j⟩, fun ⟨idx, hidx, hs, hk⟩ ↦ ?_⟩
  have heq : modeSplitEquiv n k idx = (ofLex r, j) := Prod.ext
    (funext fun x ↦ (modeSplitEquiv_fst n k idx x).trans (hs x))
    ((modeSplitEquiv_snd n k idx).trans hk)
  rwa [← heq, (modeSplitEquiv n k).symm_apply_apply]

private lemma mem_obsRows_flatObs_iff_exists {m : ℕ} {n : Fin m → ℕ}
    {Ω : Finset ((t : Fin m) → Fin (n t))} {k : Fin m} {r : FlatRowIdx n k} :
    r ∈ obsRows (flatObs Ω k) ↔
      ∃ idx ∈ Ω, ∀ s : Fin (m - 1), idx (succAbovePred k s) = ofLex r s := by
  simp only [mem_obsRows, mem_flatObs_iff_exists]
  exact ⟨fun ⟨_, idx, h, hs, _⟩ ↦ ⟨idx, h, hs⟩, fun ⟨idx, h, hs⟩ ↦ ⟨idx k, idx, h, hs, rfl⟩⟩

private lemma reshapeObsSet_eq_of_subset {m : ℕ} {n : Fin m → ℕ}
    {Ω : Finset ((t : Fin m) → Fin (n t))} {k : Fin m}
    {S : Finset ((t : Fin (m - 1)) → Fin (dropModeDim n k t))}
    (h₁ : ∀ idx ∈ Ω, (fun s ↦ idx (succAbovePred k s)) ∈ S)
    (h₂ : ∀ slice ∈ S, ∃ idx ∈ Ω, ∀ s, idx (succAbovePred k s) = slice s) :
    reshapeObsSet Ω k = S := by
  ext slice; rw [mem_reshapeObsSet, mem_obsRows_flatObs_iff_exists, ofLex_toLex]
  exact ⟨fun ⟨idx, hidx, hs⟩ ↦ funext hs ▸ h₁ idx hidx, h₂ slice⟩

private lemma obsRows_flatObs_eq_map {m : ℕ} {n : Fin m → ℕ}
    {Ω : Finset ((t : Fin m) → Fin (n t))} {k : Fin m}
    {S : Finset ((t : Fin (m - 1)) → Fin (dropModeDim n k t))} (hS : reshapeObsSet Ω k = S) :
    obsRows (flatObs Ω k) = S.map toLex.toEmbedding := by
  ext r; simp [← hS, mem_reshapeObsSet]

private lemma isTensorModeLSMinimizer_of_completion {m : ℕ} {n : Fin m → ℕ}
    {A : ((t : Fin m) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin m) → Fin (n t))} {k : Fin m}
    {u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → ℝ} {u_k : Fin (n k) → ℝ}
    (hcomp : IsTensorRankOneCompletion A Ω (insertModeTuple k u_rem u_k)) :
    IsTensorModeLSMinimizer A Ω k u_rem u_k := by
  rw [isTensorModeLSMinimizer_def]
  have h0 : tensorObsNorm (A - outerProd (insertModeTuple k u_rem u_k)) Ω = 0 :=
    (tensorObsNorm_eq_zero_iff _ _).mpr fun idx hidx ↦
      sub_eq_zero.mpr (isTensorRankOneCompletion_iff.mp hcomp idx hidx)
  exact ⟨⟨u_k, rfl⟩, by rintro _ ⟨v, rfl⟩; rw [h0]; exact tensorObsNorm_nonneg _ _⟩

private lemma isRankOneExtractable_of_completion_of_row_reachable {R_idx C_idx : Type*}
    [DecidableEq R_idx] [LinearOrder R_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)} {a : R_idx → ℝ} {b : C_idx → ℝ}
    (hab : IsMatrixRankOneCompletion A Ω a b) (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) (r₀ : obsRows Ω)
    (hreach : ∀ r : obsRows Ω,
      Relation.ReflTransGen (fun i i' : obsRows Ω ↦ ∃ j : C_idx, (i.1, j) ∈ Ω ∧ (i'.1, j) ∈ Ω)
        r₀ r) : IsRankOneExtractable A Ω := by
  obtain ⟨hv_mem, hv_nz⟩ := obsRow_factor_mem_extractableSolSubspace_and_entirelyNonzero hab hA
  set v : obsRows Ω → ℝ := fun r ↦ a r.1
  have hv_ne : v ≠ 0 := fun h0 ↦ isEntirelyNonzero_iff.mp hv_nz r₀ (congrFun h0 r₀)
  refine isRankOneExtractable_iff_exists_nonzero_span.mpr
    ⟨v, hv_mem, hv_ne, fun w hw ↦ ⟨w r₀ / v r₀, funext fun r ↦ ?_⟩⟩
  have hstep : ∀ {i i' : obsRows Ω}, (∃ j : C_idx, (i.1, j) ∈ Ω ∧ (i'.1, j) ∈ Ω) →
      w i / v i = w i' / v i' := by
    rintro i i' ⟨j, hi, hi'⟩
    have hbj : b j ≠ 0 :=
      right_ne_zero_of_mul (isMatrixRankOneCompletion_iff.mp hab (i.1, j) hi ▸ hA (i.1, j) hi)
    have hminor := mem_extractableSolSubspace_iff_forall.mp hw i i' j hi hi'
    rw [isMatrixRankOneCompletion_iff.mp hab (i.1, j) hi,
      isMatrixRankOneCompletion_iff.mp hab (i'.1, j) hi'] at hminor
    have hmul : v i * w i' = v i' * w i :=
      mul_left_cancel₀ hbj (by linear_combination (norm := ring) hminor)
    rw [div_eq_div_iff (isEntirelyNonzero_iff.mp hv_nz i) (isEntirelyNonzero_iff.mp hv_nz i')]
    linarith
  have hrel : w r₀ / v r₀ = w r / v r := by
    induction hreach r with
    | refl => rfl
    | tail _ hlast ih => exact ih.trans (hstep hlast)
  simp only [Pi.smul_apply, smul_eq_mul, hrel, div_mul_cancel₀ _ (isEntirelyNonzero_iff.mp hv_nz r)]

private lemma list_isChain_reach {α : Type*} {R : α → α → Prop} :
    ∀ {L : List α} (hne : L ≠ []), List.IsChain R L → ∀ {x : α}, x ∈ L →
      Relation.ReflTransGen R (L.head hne) x
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, _, x, hx => by rw [List.mem_singleton.mp hx]; exact .refl
  | a :: b :: rest, _, hch, x, hx => by
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hch
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact .refl
    · exact (Relation.ReflTransGen.single hab).trans
        (list_isChain_reach (List.cons_ne_nil b rest) htail hmem)

private lemma isRankOneExtractable_of_slice_chain {m : ℕ} {n : Fin m → ℕ}
    {A : ((t : Fin m) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin m) → Fin (n t))} {k : Fin m}
    {S : Finset ((t : Fin (m - 1)) → Fin (dropModeDim n k t))} (hS : reshapeObsSet Ω k = S)
    {a : FlatRowIdx n k → ℝ} {b : Fin (n k) → ℝ}
    (hab : IsMatrixRankOneCompletion (flatMatrix A k) (flatObs Ω k) a b)
    (hA : ∀ idx ∈ Ω, A idx ≠ 0) (L : List ((t : Fin (m - 1)) → Fin (dropModeDim n k t)))
    (hne : L ≠ []) (hmemL : ∀ u ∈ L, u ∈ S) (hcov : ∀ s ∈ S, s ∈ L)
    (hch : List.IsChain (fun u v ↦ ∃ idx₁ ∈ Ω, ∃ idx₂ ∈ Ω,
      (∀ s, idx₁ (succAbovePred k s) = u s) ∧ (∀ s, idx₂ (succAbovePred k s) = v s) ∧
        idx₁ k = idx₂ k) L) :
    IsRankOneExtractable (flatMatrix A k) (flatObs Ω k) := by
  have hobs_mem : ∀ s ∈ S, toLex s ∈ obsRows (flatObs Ω k) := fun s hs ↦
    mem_reshapeObsSet.mp (hS.symm ▸ hs)
  have hlift : ∀ {u}, Relation.ReflTransGen
      (fun u v ↦ ∃ idx₁ ∈ Ω, ∃ idx₂ ∈ Ω,
        (∀ s, idx₁ (succAbovePred k s) = u s) ∧ (∀ s, idx₂ (succAbovePred k s) = v s) ∧
          idx₁ k = idx₂ k) (L.head hne) u →
      ∀ (hu : toLex u ∈ obsRows (flatObs Ω k)), Relation.ReflTransGen
        (fun i i' : obsRows (flatObs Ω k) ↦
          ∃ j : Fin (n k), (i.1, j) ∈ flatObs Ω k ∧ (i'.1, j) ∈ flatObs Ω k)
        ⟨toLex (L.head hne), hobs_mem _ (hmemL _ (List.head_mem hne))⟩ ⟨toLex u, hu⟩ := by
    intro u hrel hu
    induction hrel with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      obtain ⟨idx₁, h₁, idx₂, h₂, hb, hc, hj⟩ := hbc
      have hb_obs : toLex b ∈ obsRows (flatObs Ω k) :=
        mem_obsRows.mpr ⟨idx₁ k, mem_flatObs_iff_exists.mpr ⟨idx₁, h₁, hb, rfl⟩⟩
      exact (ih hb_obs).tail ⟨idx₁ k,
        mem_flatObs_iff_exists.mpr ⟨idx₁, h₁, hb, rfl⟩,
        mem_flatObs_iff_exists.mpr ⟨idx₂, h₂, hc, hj.symm⟩⟩
  refine isRankOneExtractable_of_completion_of_row_reachable hab
    (fun p hp ↦ by rw [flatMatrix_apply]; exact hA _ (mem_flatObs.mp hp))
    ⟨toLex (L.head hne), hobs_mem _ (hmemL _ (List.head_mem hne))⟩ fun r ↦ ?_
  have hrS : ofLex r.1 ∈ S := by rw [← hS, mem_reshapeObsSet, toLex_ofLex]; exact r.2
  have hgoal := hlift (list_isChain_reach hne hch (hcov _ hrS)) (by rw [toLex_ofLex]; exact r.2)
  rwa [show (⟨toLex (ofLex r.1), _⟩ : obsRows (flatObs Ω k)) = r from
    Subtype.ext (toLex_ofLex r.1)] at hgoal

private lemma singularValueGap_le_of_orth_ker {ℓ n : Type*} [Fintype ℓ] [Fintype n] [DecidableEq n]
    {B : Matrix ℓ n ℝ} (hrank : B.rank + 1 = Fintype.card n)
    {u₀ : EuclideanSpace ℝ n} (hu₀_ne : u₀ ≠ 0) (hu₀_ker : B.toEuclideanLin u₀ = 0)
    {μ : ℝ} (_hμ : 0 ≤ μ) {x : EuclideanSpace ℝ n} (hx_ne : x ≠ 0) (horth : ⟪u₀, x⟫_ℝ = 0)
    (hbound : ‖B.toEuclideanLin x‖ ^ 2 ≤ μ ^ 2 * ‖x‖ ^ 2) : singularValueGap B ≤ μ := by
  rw [singularValueGap_eq_minPosSingularValue_of_rank_add_one_eq hrank]
  have hker_dim : Module.finrank ℝ (LinearMap.ker B.toEuclideanLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.toEuclideanLin
    rw [← B.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace] at hrn; omega
  have hker_eq : LinearMap.ker B.toEuclideanLin = ℝ ∙ u₀ := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem u₀ _).mpr hu₀_ker)
    (by rw [finrank_span_singleton hu₀_ne, hker_dim])).symm
  have hx_orth : x ∈ (LinearMap.ker B.toEuclideanLin)ᗮ := by
    rw [hker_eq, Submodule.mem_orthogonal]; intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [inner_smul_left, RCLike.conj_to_real, horth, mul_zero]
  have hle := (B.sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker hx_orth).trans hbound
  have hsq := le_of_mul_le_mul_right hle (sq_pos_of_pos (norm_pos_iff.mpr hx_ne))
  nlinarith [B.minPosSingularValue_nonneg]

private lemma le_singularValueGap_of_forall_orth_ker {ℓ n : Type*} [Fintype ℓ] [Fintype n]
    [DecidableEq n] {B : Matrix ℓ n ℝ} (hrank : B.rank + 1 = Fintype.card n)
    (hcard : 2 ≤ Fintype.card n) {u₀ : EuclideanSpace ℝ n} (hu₀_ker : B.toEuclideanLin u₀ = 0)
    {μ : ℝ} (_hμ : 0 ≤ μ) (hbound : ∀ x : EuclideanSpace ℝ n, ⟪u₀, x⟫_ℝ = 0 →
      μ ^ 2 * ‖x‖ ^ 2 ≤ ‖B.toEuclideanLin x‖ ^ 2) : μ ≤ singularValueGap B := by
  rw [singularValueGap_eq_minPosSingularValue_of_rank_add_one_eq hrank]
  have hB_ne : B ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hrank; omega
  have hσ_pos : 0 < B.minPosSingularValue := B.minPosSingularValue_pos_iff.mpr hB_ne
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) :=
    ⟨B.rank - 1, by rw [finrank_euclideanSpace]; omega⟩
  let v := B.toEuclideanLin.rightSingularBasis idx
  have hv_norm : ‖v‖ = 1 := B.toEuclideanLin.rightSingularBasis.norm_eq_one idx
  have hv_gram : (LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin) v =
      (B.minPosSingularValue ^ 2) • v := by
    simpa [idx, B.minPosSingularValue_def] using
      B.toEuclideanLin.adjoint_comp_self_rightSingularBasis idx
  have horth : ⟪u₀, v⟫_ℝ = 0 := by
    have h1 : B.minPosSingularValue ^ 2 * ⟪u₀, v⟫_ℝ = 0 := calc
      B.minPosSingularValue ^ 2 * ⟪u₀, v⟫_ℝ = ⟪u₀, (B.minPosSingularValue ^ 2) • v⟫_ℝ :=
          (inner_smul_right ..).symm
      _ = ⟪B.toEuclideanLin u₀, B.toEuclideanLin v⟫_ℝ := by
          rw [← hv_gram, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      _ = 0 := by rw [hu₀_ker, inner_zero_left]
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hσ_pos.ne')
  have hBv_sq : ‖B.toEuclideanLin v‖ ^ 2 = B.minPosSingularValue ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
      hv_gram, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  have hsq : μ ^ 2 ≤ B.minPosSingularValue ^ 2 := by simpa [hv_norm, hBv_sq] using hbound v horth
  nlinarith [B.minPosSingularValue_nonneg]

private lemma singularValueGap_eq_zero_of_bipartite_split {R_idx : Type*}
    [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx]
    {A : Matrix R_idx (Fin 2) ℝ} {Ω : Finset (R_idx × Fin 2)} {c : ℝ}
    (hA : ∀ p ∈ Ω, A p.1 p.2 = c) (hdisj : ∀ r : R_idx, (r, 0) ∈ Ω → (r, 1) ∈ Ω → False)
    {r₀ r₁ : R_idx} (hr₀ : (r₀, 0) ∈ Ω) (hr₁ : (r₁, 1) ∈ Ω) :
    singularValueGap (extractableSysMatrix A Ω) = 0 := by
  have hr₀_obs : r₀ ∈ obsRows Ω := mem_obsRows.mpr ⟨0, hr₀⟩
  have hr₁_obs : r₁ ∈ obsRows Ω := mem_obsRows.mpr ⟨1, hr₁⟩
  let v₀ : obsRows Ω → ℝ := fun r ↦ if (r.1, 0) ∈ Ω then 1 else 0
  let v₁ : obsRows Ω → ℝ := fun r ↦ if (r.1, 0) ∈ Ω then 0 else 1
  have hv₀_mem : v₀ ∈ extractableSolSubspace A Ω := mem_extractableSolSubspace_iff_forall.mpr
    fun i i' j hi hi' ↦ by
      fin_cases j <;> dsimp at hi hi'
      · simp [v₀, hi, hi', hA _ hi, hA _ hi']
      · have hi0 : (i.1, 0) ∉ Ω := fun h ↦ hdisj i.1 h hi
        have hi'0 : (i'.1, 0) ∉ Ω := fun h ↦ hdisj i'.1 h hi'
        simp [v₀, hi0, hi'0]
  have hv₁_mem : v₁ ∈ extractableSolSubspace A Ω := mem_extractableSolSubspace_iff_forall.mpr
    fun i i' j hi hi' ↦ by
      fin_cases j <;> dsimp at hi hi'
      · simp [v₁, hi, hi']
      · have hi0 : (i.1, 0) ∉ Ω := fun h ↦ hdisj i.1 h hi
        have hi'0 : (i'.1, 0) ∉ Ω := fun h ↦ hdisj i'.1 h hi'
        simp [v₁, hi0, hi'0, hA _ hi, hA _ hi']
  let f : (Fin 2 → ℝ) →ₗ[ℝ] extractableSolSubspace A Ω :=
    { toFun := fun a ↦ ⟨a 0 • v₀ + a 1 • v₁,
        Submodule.add_mem _ (Submodule.smul_mem _ _ hv₀_mem) (Submodule.smul_mem _ _ hv₁_mem)⟩
      map_add' := fun _ _ ↦ by ext; simp [add_smul]; ring
      map_smul' := fun _ _ ↦ by ext; simp; ring }
  have hfinj : Function.Injective f := fun a b hab ↦ by
    have h0 := congrFun (congrArg Subtype.val hab) ⟨r₀, hr₀_obs⟩
    have h1 := congrFun (congrArg Subtype.val hab) ⟨r₁, hr₁_obs⟩
    have hr₁0 : (r₁, 0) ∉ Ω := fun h ↦ hdisj r₁ h hr₁
    ext k; fin_cases k
    · simpa [f, v₀, v₁, hr₀] using h0
    · simpa [f, v₀, v₁, hr₁0] using h1
  have h2le : 2 ≤ Module.finrank ℝ (extractableSolSubspace A Ω) := by
    simpa using LinearMap.finrank_le_finrank_of_injective hfinj
  have hrn := rank_extractableSysMatrix_add_finrank_extractableSolSubspace A Ω
  have hcard2 : 2 ≤ Fintype.card (obsRows Ω) := Fintype.one_lt_card_iff.mpr
    ⟨⟨r₀, hr₀_obs⟩, ⟨r₁, hr₁_obs⟩, fun h ↦ hdisj r₀ hr₀ (Subtype.mk.inj h ▸ hr₁)⟩
  have hmin0 : (extractableSysMatrix A Ω).minSingularValue = 0 := by
    have : Nonempty (obsRows Ω) := ⟨⟨r₀, hr₀_obs⟩⟩
    rw [minSingularValue_eq_zero_iff_rank_lt, Fintype.card_coe]; omega
  by_contra hne0
  have hrank1 := (singularValueGap_pos_iff_rank_add_one_eq hcard2 hmin0).mp
    (lt_of_le_of_ne (singularValueGap_nonneg _) (Ne.symm hne0))
  rw [Fintype.card_coe] at hrank1; omega

private def mkHubEdge {R_idx : Type*} [LinearOrder R_idx] {Ω : Finset (R_idx × Fin 2)}
    (j : Fin 2) {r₀ r : R_idx} (hr₀ : (r₀, j) ∈ Ω) (hr : (r, j) ∈ Ω) (hne : r ≠ r₀) :
    ExtractableRowIdx Ω :=
  if hlt : r₀ < r then ⟨(j, r₀, r), hr₀, hr, hlt⟩
  else ⟨(j, r, r₀), hr, hr₀, lt_of_le_of_ne (not_lt.mp hlt) hne⟩

private lemma mkHubEdge_inj {R_idx : Type*} [LinearOrder R_idx] {Ω : Finset (R_idx × Fin 2)}
    {j₁ j₂ : Fin 2} {r₀ a b : R_idx} {h₀₁ : (r₀, j₁) ∈ Ω} {ha : (a, j₁) ∈ Ω} {hna : a ≠ r₀}
    {h₀₂ : (r₀, j₂) ∈ Ω} {hb : (b, j₂) ∈ Ω} {hnb : b ≠ r₀}
    (heq : mkHubEdge j₁ h₀₁ ha hna = mkHubEdge j₂ h₀₂ hb hnb) : a = b := by
  dsimp [mkHubEdge] at heq; split_ifs at heq with ha_lt hb_lt hb_lt
  · exact (Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj heq)).2).2
  · exact False.elim (hnb (Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj heq)).2).1.symm)
  · exact False.elim (hna (Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj heq)).2).1)
  · exact (Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj heq)).2).1

private lemma mulVec_mkHubEdge_sq {R_idx : Type*} [DecidableEq R_idx] [LinearOrder R_idx]
    {A : Matrix R_idx (Fin 2) ℝ} {Ω : Finset (R_idx × Fin 2)} {c : ℝ}
    (hA : ∀ p ∈ Ω, A p.1 p.2 = c) (j : Fin 2) {r₀ r : R_idx}
    (hr₀ : (r₀, j) ∈ Ω) (hr : (r, j) ∈ Ω) (hne : r ≠ r₀) (x : obsRows Ω → ℝ) :
    ((extractableSysMatrix A Ω *ᵥ x) (mkHubEdge j hr₀ hr hne)) ^ 2 =
      c ^ 2 * (x ⟨r, mem_obsRows.mpr ⟨j, hr⟩⟩ - x ⟨r₀, mem_obsRows.mpr ⟨j, hr₀⟩⟩) ^ 2 := by
  dsimp [mkHubEdge]; split_ifs with hlt
  · rw [extractableSysMatrix_mulVec_apply, hA _ hr₀, hA _ hr]; ring
  · rw [extractableSysMatrix_mulVec_apply, hA _ hr, hA _ hr₀]; ring

private lemma le_singularValueGap_of_star_hub {R_idx : Type*}
    [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx]
    {A : Matrix R_idx (Fin 2) ℝ} {Ω : Finset (R_idx × Fin 2)} {c : ℝ} (hc : 0 < c)
    (hA : ∀ p ∈ Ω, A p.1 p.2 = c) {r₀ r₁ : R_idx} (hr₀_ne : r₁ ≠ r₀)
    (hr₀_mem : r₀ ∈ obsRows Ω) (hr₁_mem : r₁ ∈ obsRows Ω)
    (hstar : ∀ r ∈ obsRows Ω, r ≠ r₀ → ∃ j : Fin 2, (r₀, j) ∈ Ω ∧ (r, j) ∈ Ω) :
    IsRankOneExtractable A Ω ∧ c ≤ singularValueGap (extractableSysMatrix A Ω) := by
  classical
  let r₀' : obsRows Ω := ⟨r₀, hr₀_mem⟩; let r₁' : obsRows Ω := ⟨r₁, hr₁_mem⟩
  have hext : IsRankOneExtractable A Ω := isRankOneExtractable_of_completion_of_row_reachable
    (isMatrixRankOneCompletion_iff.mpr fun p hp ↦ by simp [hA p hp] :
      IsMatrixRankOneCompletion A Ω (fun _ ↦ c) (fun _ ↦ 1))
    (fun p hp ↦ by rw [hA p hp]; exact hc.ne') r₀' fun r ↦
      if h : r.1 = r₀ then (Subtype.ext h : r = r₀') ▸ .refl else .single (hstar r.1 r.2 h)
  refine ⟨hext, ?_⟩; set B := extractableSysMatrix A Ω
  have hrank : B.rank + 1 = Fintype.card (obsRows Ω) := by
    rw [Fintype.card_coe]; exact (isRankOneExtractable_iff_rank_add_one A Ω).mp hext
  have hcard : 2 ≤ Fintype.card (obsRows Ω) :=
    Fintype.one_lt_card_iff.mpr ⟨r₁', r₀', fun h ↦ hr₀_ne (Subtype.mk.inj h)⟩
  let u₀ : EuclideanSpace ℝ (obsRows Ω) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hu₀_ker : B.toEuclideanLin u₀ = 0 := by
    rw [toEuclideanLin_extractableSysMatrix_eq_zero_iff, mem_extractableSolSubspace_iff_forall]
    intro i i' j hi hi'; simp [hA _ hi, hA _ hi']
  refine le_singularValueGap_of_forall_orth_ker hrank hcard hu₀_ker hc.le fun x horth ↦ ?_
  have hsum_zero : ∑ r : obsRows Ω, x r = 0 := by simpa [PiLp.inner_apply, u₀] using horth
  let S' : Finset (obsRows Ω) := Finset.univ.erase r₀'
  let mkEdge : { r // r ∈ S' } → ExtractableRowIdx Ω := fun ⟨r, hr⟩ ↦
    let hj := hstar r.1 r.2 (fun h ↦ (Finset.ne_of_mem_erase hr) (Subtype.ext h))
    mkHubEdge (Classical.choose hj) (Classical.choose_spec hj).1 (Classical.choose_spec hj).2
      (fun h ↦ (Finset.ne_of_mem_erase hr) (Subtype.ext h))
  have hBv_ge : c ^ 2 * ∑ r ∈ S', (x r - x r₀') ^ 2 ≤ ‖B.toEuclideanLin x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hnorm : ∑ e : ExtractableRowIdx Ω, ‖(B.toEuclideanLin x) e‖ ^ 2 =
        ∑ e : ExtractableRowIdx Ω, ((B *ᵥ x.ofLp) e) ^ 2 := Finset.sum_congr rfl fun e _ ↦ by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    let emb : { r // r ∈ S' } ↪ ExtractableRowIdx Ω :=
      ⟨mkEdge, fun ⟨_, _⟩ ⟨_, _⟩ heq ↦ Subtype.ext (Subtype.ext (mkHubEdge_inj heq))⟩
    calc c ^ 2 * ∑ r ∈ S', (x r - x r₀') ^ 2
        = ∑ r : { r // r ∈ S' }, c ^ 2 * (x r.1 - x r₀') ^ 2 := by
          rw [Finset.mul_sum, ← S'.sum_attach (fun r ↦ c ^ 2 * (x r - x r₀') ^ 2)]; rfl
      _ = ∑ r : { r // r ∈ S' }, ((B *ᵥ x.ofLp) (emb r)) ^ 2 := Finset.sum_congr rfl
          fun ⟨r, hr⟩ _ ↦ by
            change c ^ 2 * (x r - x r₀') ^ 2 = ((B *ᵥ x.ofLp) (mkEdge ⟨r, hr⟩)) ^ 2
            dsimp only [mkEdge]; rw [mulVec_mkHubEdge_sq hA]
      _ = ∑ e ∈ Finset.univ.map emb, ((B *ᵥ x.ofLp) e) ^ 2 :=
          (Finset.sum_map Finset.univ emb fun e ↦ ((B *ᵥ x.ofLp) e) ^ 2).symm
      _ ≤ ∑ e : ExtractableRowIdx Ω, ((B *ᵥ x.ofLp) e) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hS'_sum : ∑ r ∈ S', x r = -x r₀' := by
    have := Finset.add_sum_erase Finset.univ (fun r ↦ x r) (Finset.mem_univ r₀'); linarith
  have hS'_sq : ∑ r : obsRows Ω, (x r) ^ 2 = (x r₀') ^ 2 + ∑ r ∈ S', (x r) ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun r ↦ (x r) ^ 2) (Finset.mem_univ r₀')).symm
  have hstar_alg : ∑ r : obsRows Ω, (x r) ^ 2 ≤ ∑ r ∈ S', (x r - x r₀') ^ 2 := by
    have hexp : ∑ r ∈ S', (x r - x r₀') ^ 2 =
        (∑ r ∈ S', (x r) ^ 2) - 2 * x r₀' * (∑ r ∈ S', x r) + S'.card * (x r₀') ^ 2 := by
      have h1 : ∀ r ∈ S', (x r - x r₀') ^ 2 = (x r) ^ 2 - 2 * x r₀' * x r + (x r₀') ^ 2 :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hcard_S' : 1 ≤ (S'.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr
        ⟨r₁', Finset.mem_erase.mpr ⟨fun h ↦ hr₀_ne (Subtype.mk.inj h), Finset.mem_univ _⟩⟩
    rw [hexp, hS'_sum, hS'_sq]; nlinarith [sq_nonneg (x r₀')]
  have hnorm_x : ‖x‖ ^ 2 = ∑ r : obsRows Ω, (x r) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_x]; exact (mul_le_mul_of_nonneg_left hstar_alg (sq_nonneg c)).trans hBv_ge

private lemma singularValueGap_le_of_two_col_one_hub {R_idx : Type*}
    [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx]
    {A : Matrix R_idx (Fin 2) ℝ} {Ω : Finset (R_idx × Fin 2)} {c : ℝ} (hc : 0 < c)
    (hA : ∀ p ∈ Ω, A p.1 p.2 = c) {r₀ r₁ r₂ : R_idx} (hr₀0 : (r₀, 0) ∈ Ω) (hr₀1 : (r₀, 1) ∈ Ω)
    (hinter : ∀ r : R_idx, (r, 0) ∈ Ω → (r, 1) ∈ Ω → r = r₀)
    (hr₁_ne : r₁ ≠ r₀) (hr₁0 : (r₁, 0) ∈ Ω) (hr₂_ne : r₂ ≠ r₀) (hr₂1 : (r₂, 1) ∈ Ω) :
    IsRankOneExtractable A Ω ∧ singularValueGap (extractableSysMatrix A Ω) ≤ c := by
  classical
  have hr₀_mem : r₀ ∈ obsRows Ω := mem_obsRows.mpr ⟨0, hr₀0⟩
  have hr₁_mem : r₁ ∈ obsRows Ω := mem_obsRows.mpr ⟨0, hr₁0⟩
  let r₀' : obsRows Ω := ⟨r₀, hr₀_mem⟩
  obtain ⟨hext, -⟩ := le_singularValueGap_of_star_hub hc hA hr₁_ne hr₀_mem hr₁_mem fun r hr _ ↦ by
    obtain ⟨j, hj⟩ := mem_obsRows.mp hr; fin_cases j <;> dsimp at hj
    · exact ⟨0, hr₀0, hj⟩
    · exact ⟨1, hr₀1, hj⟩
  refine ⟨hext, ?_⟩; set B := extractableSysMatrix A Ω
  have hrank : B.rank + 1 = Fintype.card (obsRows Ω) := by
    rw [Fintype.card_coe]; exact (isRankOneExtractable_iff_rank_add_one A Ω).mp hext
  let u₀ : EuclideanSpace ℝ (obsRows Ω) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun (congrArg WithLp.ofLp h0) r₀')
  have hu₀_ker : B.toEuclideanLin u₀ = 0 := by
    rw [toEuclideanLin_extractableSysMatrix_eq_zero_iff, mem_extractableSolSubspace_iff_forall]
    intro i i' j hi hi'; simp [hA _ hi, hA _ hi']
  let S' : Finset (obsRows Ω) := Finset.univ.erase r₀'
  let U : Finset (obsRows Ω) := S'.filter fun r ↦ (r.1, 0) ∈ Ω
  let V : Finset (obsRows Ω) := S'.filter fun r ↦ (r.1, 1) ∈ Ω
  have hUV_disj : Disjoint U V := Finset.disjoint_left.mpr fun r hU hV ↦
    (Finset.ne_of_mem_erase (Finset.mem_filter.mp hU).1) (Subtype.ext
      (hinter r.1 (Finset.mem_filter.mp hU).2 (Finset.mem_filter.mp hV).2))
  have hS'_eq : S' = U ∪ V := by
    ext r; simp only [Finset.mem_union, U, V, Finset.mem_filter]
    refine ⟨fun hr ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    obtain ⟨j, hj⟩ := mem_obsRows.mp r.2; fin_cases j <;> dsimp at hj
    · exact Or.inl ⟨hr, hj⟩
    · exact Or.inr ⟨hr, hj⟩
  have hV_pos : 0 < V.card := Finset.card_pos.mpr ⟨⟨r₂, mem_obsRows.mpr ⟨1, hr₂1⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨fun h ↦ hr₂_ne (Subtype.mk.inj h), Finset.mem_univ _⟩, hr₂1⟩⟩
  let a' : ℝ := U.card; let b' : ℝ := V.card
  let xFun : obsRows Ω → ℝ := fun r ↦
    if r.1 = r₀ then 0 else if (r.1, 0) ∈ Ω then b' else -a'
  let x : EuclideanSpace ℝ (obsRows Ω) := WithLp.toLp 2 xFun
  have hx_U : ∀ r ∈ U, xFun r = b' := fun r hr ↦ by
    have hne : r.1 ≠ r₀ := fun h ↦ (Finset.ne_of_mem_erase (Finset.mem_filter.mp hr).1)
      (Subtype.ext h)
    simp [xFun, hne, (Finset.mem_filter.mp hr).2]
  have hx_V : ∀ r ∈ V, xFun r = -a' := fun r hr ↦ by
    have hne : r.1 ≠ r₀ := fun h ↦ (Finset.ne_of_mem_erase (Finset.mem_filter.mp hr).1)
      (Subtype.ext h)
    have hn0 : (r.1, 0) ∉ Ω := fun h0 ↦ hne (hinter r.1 h0 (Finset.mem_filter.mp hr).2)
    simp [xFun, hne, hn0]
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrArg WithLp.ofLp h0) ⟨r₁, hr₁_mem⟩
    have hb_pos : (0 : ℝ) < b' := Nat.cast_pos.mpr hV_pos
    simp only [x, xFun, hr₁_ne, hr₁0, ↓reduceIte] at hval; change b' = 0 at hval; linarith
  have horth : ⟪u₀, x⟫_ℝ = 0 := by
    have hsum : ∑ r : obsRows Ω, xFun r = 0 := by
      rw [← Finset.add_sum_erase Finset.univ xFun (Finset.mem_univ r₀'),
        show Finset.univ.erase r₀' = U ∪ V from hS'_eq,
        Finset.sum_union hUV_disj, Finset.sum_congr rfl hx_U, Finset.sum_congr rfl hx_V]
      simp [xFun, r₀', a', b']; ring
    simpa [PiLp.inner_apply, u₀, x] using hsum
  have hr_col1 : ∀ r : obsRows Ω, r.1 ≠ r₀ → (r.1, 0) ∉ Ω → (r.1, 1) ∈ Ω := fun r _ hn0 ↦ by
    obtain ⟨j, hj⟩ := mem_obsRows.mp r.2; fin_cases j <;> dsimp at hj
    · exact False.elim (hn0 hj)
    · exact hj
  let eUVFun : { r // r ∈ S' } → ExtractableRowIdx Ω := fun ⟨r, hr⟩ ↦
    let hne : r.1 ≠ r₀ := fun h ↦ (Finset.ne_of_mem_erase hr) (Subtype.ext h)
    if h0 : (r.1, 0) ∈ Ω then mkHubEdge 0 hr₀0 h0 hne
    else mkHubEdge 1 hr₀1 (hr_col1 r hne h0) hne
  let eUV : { r // r ∈ S' } ↪ ExtractableRowIdx Ω :=
    ⟨eUVFun, fun ⟨_, _⟩ ⟨_, _⟩ heq ↦ by
      dsimp [eUVFun] at heq; split_ifs at heq <;>
        exact Subtype.ext (Subtype.ext (mkHubEdge_inj heq))⟩
  have hzero_outside : ∀ e : ExtractableRowIdx Ω, e ∉ Finset.univ.map eUV →
      ((B *ᵥ xFun) e) ^ 2 = 0 := by
    rintro ⟨⟨j, i, i'⟩, hi, hi', hlt⟩ hnot
    have hi_obs : i ∈ obsRows Ω := mem_obsRows.mpr ⟨j, hi⟩
    have hi'_obs : i' ∈ obsRows Ω := mem_obsRows.mpr ⟨j, hi'⟩
    have hmem_eUV : ∀ (r : obsRows Ω) (hne : r.1 ≠ r₀) (hrj : (r.1, j) ∈ Ω),
        mkHubEdge j (by fin_cases j <;> assumption) hrj hne ∈ Finset.univ.map eUV := by
      intro r hne hrj
      have hrS : r ∈ S' := Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.mk.inj h), Finset.mem_univ _⟩
      refine Finset.mem_map.mpr ⟨⟨r, hrS⟩, Finset.mem_univ _, ?_⟩
      change eUVFun ⟨r, hrS⟩ = _; dsimp [eUVFun]; fin_cases j <;> dsimp at hrj ⊢
      · simp [hrj]
      · have hn0 : (r.1, 0) ∉ Ω := fun h0 ↦ hne (hinter r.1 h0 hrj)
        simp [hn0]
    by_cases hir₀ : i = r₀
    · exfalso; subst hir₀; refine hnot ?_
      convert hmem_eUV ⟨i', hi'_obs⟩ hlt.ne' hi' using 1; dsimp [mkHubEdge]; simp [hlt]
    · by_cases hi'r₀ : i' = r₀
      · exfalso; subst hi'r₀; refine hnot ?_
        convert hmem_eUV ⟨i, hi_obs⟩ hir₀ hi using 1; dsimp [mkHubEdge]; simp [hlt.not_gt]
      · rw [extractableSysMatrix_mulVec_apply, hA _ hi, hA _ hi']
        have hiS : (⟨i, hi_obs⟩ : obsRows Ω) ∈ S' :=
          Finset.mem_erase.mpr ⟨fun h ↦ hir₀ (Subtype.mk.inj h), Finset.mem_univ _⟩
        have hi'S : (⟨i', hi'_obs⟩ : obsRows Ω) ∈ S' :=
          Finset.mem_erase.mpr ⟨fun h ↦ hi'r₀ (Subtype.mk.inj h), Finset.mem_univ _⟩
        fin_cases j <;> dsimp at hi hi'
        · rw [hx_U _ (Finset.mem_filter.mpr ⟨hiS, hi⟩),
            hx_U _ (Finset.mem_filter.mpr ⟨hi'S, hi'⟩)]; ring
        · rw [hx_V _ (Finset.mem_filter.mpr ⟨hiS, hi⟩),
            hx_V _ (Finset.mem_filter.mpr ⟨hi'S, hi'⟩)]; ring
  have heUV_sq : ∀ r : { r // r ∈ S' }, ((B *ᵥ xFun) (eUV r)) ^ 2 = c ^ 2 * (xFun r.1) ^ 2 := by
    rintro ⟨r, hr⟩; change ((B *ᵥ xFun) (eUVFun ⟨r, hr⟩)) ^ 2 = c ^ 2 * (xFun r) ^ 2
    dsimp [eUVFun]; split_ifs <;> · rw [mulVec_mkHubEdge_sq hA]; simp [xFun]
  have hBx_sq : ‖B.toEuclideanLin x‖ ^ 2 ≤ c ^ 2 * ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hnormB : ∑ e : ExtractableRowIdx Ω, ‖(B.toEuclideanLin x) e‖ ^ 2 =
        ∑ e : ExtractableRowIdx Ω, ((B *ᵥ xFun) e) ^ 2 := Finset.sum_congr rfl fun e _ ↦ by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, x, Real.norm_eq_abs, sq_abs]
    have hnormx : ∑ r : obsRows Ω, ‖x r‖ ^ 2 = ∑ r ∈ S', (xFun r) ^ 2 := by
      have h1 : ∑ r : obsRows Ω, ‖x r‖ ^ 2 = ∑ r : obsRows Ω, (xFun r) ^ 2 :=
        Finset.sum_congr rfl fun r _ ↦ by simp [x, Real.norm_eq_abs, sq_abs]
      rw [h1, ← Finset.add_sum_erase Finset.univ (fun r ↦ (xFun r) ^ 2) (Finset.mem_univ r₀')]
      simp [xFun, r₀', S']
    rw [hnormB, hnormx, ← Finset.sum_subset (Finset.subset_univ _)
      (fun e _ hnot ↦ hzero_outside e hnot), Finset.sum_map Finset.univ eUV,
      Finset.sum_congr rfl (fun r _ ↦ heUV_sq r), ← Finset.mul_sum,
      ← S'.sum_attach (fun r ↦ (xFun r) ^ 2), Finset.attach_eq_univ]
  exact singularValueGap_le_of_orth_ker hrank hu₀_ne hu₀_ker hc.le hx_ne horth hBx_sq

private lemma flat2_star_hub {m : ℕ} {A : (Fin m → Fin 2) → ℝ} {Ω : Finset (Fin m → Fin 2)}
    (k : Fin m) {S : Finset (Fin (m - 1) → Fin 2)} (hS : reshapeObsSet Ω k = S) {c : ℝ}
    (hc : 0 < c) (hA : ∀ idx ∈ Ω, A idx = c) (s₀ s₁ : Fin (m - 1) → Fin 2) (hne : s₁ ≠ s₀)
    (hs₀ : s₀ ∈ S) (hs₁ : s₁ ∈ S)
    (hstar : ∀ s ∈ S, s ≠ s₀ → ∃ j : Fin 2,
      (∃ idx ∈ Ω, (∀ t, idx (succAbovePred k t) = s₀ t) ∧ idx k = j) ∧
        (∃ idx ∈ Ω, (∀ t, idx (succAbovePred k t) = s t) ∧ idx k = j)) :
    IsRankOneExtractable (flatMatrix A k) (flatObs Ω k) ∧
      c ≤ singularValueGap (flatSysMatrix A Ω k) := by
  rw [flatSysMatrix_def]
  exact le_singularValueGap_of_star_hub hc
    (fun p hp ↦ by rw [flatMatrix_apply]; exact hA _ (mem_flatObs.mp hp))
    (r₀ := toLex s₀) (r₁ := toLex s₁)
    (fun h ↦ hne (ofLex_toLex s₁ ▸ ofLex_toLex s₀ ▸ congrArg ofLex h))
    (mem_reshapeObsSet.mp (hS.symm ▸ hs₀)) (mem_reshapeObsSet.mp (hS.symm ▸ hs₁)) fun r hr hne' ↦ by
      have hrS : ofLex r ∈ S := by rw [← hS, mem_reshapeObsSet, toLex_ofLex]; exact hr
      obtain ⟨j, h₀, h₁⟩ := hstar (ofLex r) hrS (fun h ↦ hne' (h ▸ toLex_ofLex r).symm)
      exact ⟨j, mem_flatObs_iff_exists.mpr h₀, mem_flatObs_iff_exists.mpr h₁⟩

private lemma flat2_two_col_hub {m : ℕ} {A : (Fin m → Fin 2) → ℝ} {Ω : Finset (Fin m → Fin 2)}
    (k : Fin m) {c : ℝ} (hc : 0 < c) (hA : ∀ idx ∈ Ω, A idx = c)
    (s₀ s₁ s₂ : Fin (m - 1) → Fin 2)
    (h₀0 : ∃ idx ∈ Ω, (∀ t, idx (succAbovePred k t) = s₀ t) ∧ idx k = 0)
    (h₀1 : ∃ idx ∈ Ω, (∀ t, idx (succAbovePred k t) = s₀ t) ∧ idx k = 1)
    (hinter : ∀ idx₁ ∈ Ω, ∀ idx₂ ∈ Ω, idx₁ k = 0 → idx₂ k = 1 →
      (∀ t, idx₁ (succAbovePred k t) = idx₂ (succAbovePred k t)) →
        ∀ t, idx₁ (succAbovePred k t) = s₀ t)
    (hs₁_ne : s₁ ≠ s₀) (h₁0 : ∃ idx ∈ Ω, (∀ t, idx (succAbovePred k t) = s₁ t) ∧ idx k = 0)
    (hs₂_ne : s₂ ≠ s₀) (h₂1 : ∃ idx ∈ Ω, (∀ t, idx (succAbovePred k t) = s₂ t) ∧ idx k = 1) :
    singularValueGap (flatSysMatrix A Ω k) ≤ c := by
  rw [flatSysMatrix_def]
  exact (singularValueGap_le_of_two_col_one_hub hc
    (fun p hp ↦ by rw [flatMatrix_apply]; exact hA _ (mem_flatObs.mp hp))
    (r₀ := toLex s₀) (r₁ := toLex s₁) (r₂ := toLex s₂)
    (mem_flatObs_iff_exists.mpr h₀0) (mem_flatObs_iff_exists.mpr h₀1)
    (fun r hr0 hr1 ↦ by
      obtain ⟨idx₁, h₁, eq₁, hk₁⟩ := mem_flatObs_iff_exists.mp hr0
      obtain ⟨idx₂, h₂, eq₂, hk₂⟩ := mem_flatObs_iff_exists.mp hr1
      exact (toLex_ofLex r).symm.trans (congrArg toLex (funext fun t ↦
        (eq₁ t).symm.trans
          (hinter idx₁ h₁ idx₂ h₂ hk₁ hk₂ (fun s ↦ (eq₁ s).trans (eq₂ s).symm) t))))
    (fun h ↦ hs₁_ne (congrArg ofLex h)) (mem_flatObs_iff_exists.mpr h₁0)
    (fun h ↦ hs₂_ne (congrArg ofLex h)) (mem_flatObs_iff_exists.mpr h₂1)).2

private lemma flat2_bipartite_split {m : ℕ} {A : (Fin m → Fin 2) → ℝ} {Ω : Finset (Fin m → Fin 2)}
    (k : Fin m) {c : ℝ} (hA : ∀ idx ∈ Ω, A idx = c) (s₀ s₁ : Fin (m - 1) → Fin 2)
    (hdisj : ∀ idx₁ ∈ Ω, ∀ idx₂ ∈ Ω, idx₁ k = 0 → idx₂ k = 1 →
      (∀ t, idx₁ (succAbovePred k t) = idx₂ (succAbovePred k t)) → False)
    (h₀ : ∃ idx ∈ Ω, (∀ t, idx (succAbovePred k t) = s₀ t) ∧ idx k = 0)
    (h₁ : ∃ idx ∈ Ω, (∀ t, idx (succAbovePred k t) = s₁ t) ∧ idx k = 1) :
    singularValueGap (flatSysMatrix A Ω k) = 0 := by
  rw [flatSysMatrix_def]
  exact singularValueGap_eq_zero_of_bipartite_split
    (fun p hp ↦ by rw [flatMatrix_apply]; exact hA _ (mem_flatObs.mp hp))
    (fun r hr0 hr1 ↦ by
      obtain ⟨idx₁, h₁', eq₁, hk₁⟩ := mem_flatObs_iff_exists.mp hr0
      obtain ⟨idx₂, h₂', eq₂, hk₂⟩ := mem_flatObs_iff_exists.mp hr1
      exact hdisj idx₁ h₁' idx₂ h₂' hk₁ hk₂ fun t ↦ (eq₁ t).trans (eq₂ t).symm)
    (r₀ := toLex s₀) (r₁ := toLex s₁) (mem_flatObs_iff_exists.mpr h₀)
    (mem_flatObs_iff_exists.mpr h₁)

private lemma isStep2Vec_smul_of_completion {m : ℕ} {n : Fin m → ℕ}
    {A : ((t : Fin m) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin m) → Fin (n t))} {k : Fin m}
    (hext : IsRankOneExtractable (flatMatrix A k) (flatObs Ω k)) (hA : ∀ idx ∈ Ω, A idx ≠ 0)
    {a : FlatRowIdx n k → ℝ} {b : Fin (n k) → ℝ}
    (hab : IsMatrixRankOneCompletion (flatMatrix A k) (flatObs Ω k) a b) {c : ℝ}
    (hsq : c ^ 2 * ∑ r ∈ obsRows (flatObs Ω k), (a r) ^ 2 = 1) :
    IsStep2Vec A Ω k (fun r ↦ c * a r.1) := by
  rw [isStep2Vec_iff_mem_extractableSolSubspace_of_minSingularValue_eq_zero
    (minSingularValue_flatSysMatrix_eq_zero_of_isRankOneExtractable hext)]
  have hmem := (obsRow_factor_mem_extractableSolSubspace_and_entirelyNonzero hab
    (fun p hp ↦ by rw [flatMatrix_apply]; exact hA _ (mem_flatObs.mp hp))).1
  refine ⟨Submodule.smul_mem _ c hmem, (sq_eq_one_iff.mp ?_).resolve_right
    (fun h ↦ by linarith [norm_nonneg (WithLp.toLp 2 fun r : obsRows (flatObs Ω k) ↦ c * a r.1)])⟩
  rw [PiLp.norm_sq_eq_of_L2]
  have h1 : ∑ r : obsRows (flatObs Ω k), ‖c * a r.1‖ ^ 2 =
      c ^ 2 * ∑ r ∈ obsRows (flatObs Ω k), (a r) ^ 2 := by
    rw [Finset.mul_sum, ← (obsRows (flatObs Ω k)).sum_attach (fun r ↦ c ^ 2 * (a r) ^ 2)]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Real.norm_eq_abs, sq_abs, mul_pow]
  exact h1.trans hsq

private lemma isStep2Vec_const {m : ℕ} {n : Fin m → ℕ}
    {A : ((t : Fin m) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin m) → Fin (n t))} {k : Fin m}
    {S : Finset ((t : Fin (m - 1)) → Fin (dropModeDim n k t))} (hS : reshapeObsSet Ω k = S)
    (hext : IsRankOneExtractable (flatMatrix A k) (flatObs Ω k)) {v : ℝ} (hv : v ≠ 0)
    (hA : ∀ idx ∈ Ω, A idx = v) {d : ℕ} (hd : 0 < d) (hcard : S.card = d) :
    IsStep2Vec A Ω k (fun _ ↦ 1 / Real.sqrt d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq : (1 / Real.sqrt d) ^ 2 * ∑ _r ∈ obsRows (flatObs Ω k), (1 : ℝ) ^ 2 = 1 := by
    rw [Finset.sum_const, obsRows_flatObs_eq_map hS, Finset.card_map, hcard]
    simp [Real.sq_sqrt hd_pos.le, hd_pos.ne']
  simpa only [mul_one] using isStep2Vec_smul_of_completion (a := fun _ ↦ 1) (b := fun _ ↦ v)
    (c := 1 / Real.sqrt d) hext (fun idx h ↦ hA idx h ▸ hv)
    (isMatrixRankOneCompletion_iff.mpr fun p hp ↦ by
      rw [flatMatrix_apply, hA _ (mem_flatObs.mp hp)]; ring) hsq

end BenchmarkHelpers

/-! ### 2. Worked Order-`5` (`2 × 2 × 2 × 2 × 2`) Recursive Completion Benchmark -/

section Example43

/-- The `7`-element observation set in `Fin 5 → Fin 2` for the `2^5` benchmark tensor. -/
def example43Obs : Finset (Fin 5 → Fin 2) :=
  {![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 1, 1, 1], ![0, 1, 0, 0, 0],
   ![1, 0, 1, 0, 0], ![1, 0, 1, 1, 1], ![1, 1, 0, 1, 0]}

theorem example43Obs_def : example43Obs =
    {![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 1, 1, 1], ![0, 1, 0, 0, 0],
     ![1, 0, 1, 0, 0], ![1, 0, 1, 1, 1], ![1, 1, 0, 1, 0]} := by rfl

/-- Constant-`1` order-`5` tensor `A ∈ ℝ^{2 × 2 × 2 × 2 × 2}` on `example43Obs`. -/
def example43Tensor : (Fin 5 → Fin 2) → ℝ := fun _ ↦ 1

theorem example43Tensor_def : example43Tensor = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem example43Tensor_apply (idx : Fin 5 → Fin 2) : example43Tensor idx = 1 :=
  by rfl

/-- Decomposing factor tuple `(u₁, u₂, u₃, u₄, u₅)` for `(example43Tensor, example43Obs)`. -/
noncomputable def example43Tuple : (t : Fin 5) → Fin 2 → ℝ
  | ⟨0, _⟩ => fun _ ↦ 1 / Real.sqrt 2
  | ⟨1, _⟩ => fun _ ↦ 1 / Real.sqrt 2
  | ⟨2, _⟩ => fun _ ↦ 2 / Real.sqrt 5
  | ⟨3, _⟩ => fun _ ↦ Real.sqrt (5 / 6)
  | ⟨4, _⟩ => fun _ ↦ Real.sqrt 6

/-- Intermediate order-`4` observation set (`6` entries) along mode `4`. -/
def example43Obs1 : Finset (Fin 4 → Fin 2) :=
  {![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 1, 1], ![1, 1, 0, 1]}
/-- Intermediate order-`3` observation set (`5` entries) along modes `(4, 3)`. -/
def example43Obs2 : Finset (Fin 3 → Fin 2) :=
  {![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![1, 0, 1], ![1, 1, 0]}
/-- Intermediate order-`2` observation set (`4` entries) along modes `(4, 3, 2)`. -/
def example43Obs3 : Finset (Fin 2 → Fin 2) := {![0, 0], ![0, 1], ![1, 0], ![1, 1]}
/-- Intermediate order-`1` observation set (`2` entries) along modes `(4, 3, 2, 1)`. -/
def example43Obs4 : Finset (Fin 1 → Fin 2) := {![0], ![1]}

theorem reshapeObsSet_example43 :
    reshapeObsSet example43Obs 4 = example43Obs1 ∧
      reshapeObsSet example43Obs1 3 = example43Obs2 ∧
      reshapeObsSet example43Obs2 2 = example43Obs3 ∧
      reshapeObsSet example43Obs3 1 = example43Obs4 :=
  ⟨reshapeObsSet_eq_of_subset (by decide) (by decide),
    reshapeObsSet_eq_of_subset (by decide) (by decide),
    reshapeObsSet_eq_of_subset (by decide) (by decide),
    reshapeObsSet_eq_of_subset (by decide) (by decide)⟩

theorem isModeFull_example43Obs : ∀ t : Fin 5, IsModeFull example43Obs t := by
  simp only [isModeFull_iff]; decide

theorem outerProd_example43Tuple : outerProd example43Tuple = example43Tensor := by
  ext idx; rw [outerProd_apply, Fin.prod_univ_five, example43Tensor_apply]; dsimp [example43Tuple]
  rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 5) 6]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
  have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [h5, h6]; nlinarith [h2]

theorem isTensorRankOneCompletion_example43 :
    IsTensorRankOneCompletion example43Tensor example43Obs example43Tuple :=
  isTensorRankOneCompletion_iff.mpr fun idx _ ↦ (congrFun outerProd_example43Tuple idx).symm

/-- Extracted step-`0` vector `1 / √6` on `example43Obs` along mode `4`. -/
noncomputable def ex43Vec0 : obsRows (flatObs example43Obs 4) → ℝ :=
  fun _ ↦ 1 / Real.sqrt 6
/-- Extracted step-`1` vector `1 / √5` along mode `3` on `example43Obs1`. -/
noncomputable def ex43Vec1 : obsRows (flatObs (reshapeObsSet example43Obs 4) 3) → ℝ :=
  fun _ ↦ 1 / Real.sqrt 5
/-- Extracted step-`2` vector `1 / 2` along mode `2` on `example43Obs2`. -/
noncomputable def ex43Vec2 :
    obsRows (flatObs (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 2) → ℝ := fun _ ↦ 1 / 2
/-- Extracted step-`3` vector `1 / √2` along mode `1` on `example43Obs3`. -/
noncomputable def ex43Vec3 :
    obsRows (flatObs (reshapeObsSet (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 2) 1) → ℝ :=
  fun _ ↦ 1 / Real.sqrt 2

private lemma ex43_paper_ext :
    (IsRankOneExtractable (flatMatrix example43Tensor 4) (flatObs example43Obs 4) ∧
      1 ≤ singularValueGap (flatSysMatrix example43Tensor example43Obs 4)) ∧
    (IsRankOneExtractable (flatMatrix (reshapeObsTensor ex43Vec0) 3)
        (flatObs (reshapeObsSet example43Obs 4) 3) ∧
      1 / Real.sqrt 6 ≤ singularValueGap
        (flatSysMatrix (reshapeObsTensor ex43Vec0) (reshapeObsSet example43Obs 4) 3)) ∧
    IsRankOneExtractable (flatMatrix (reshapeObsTensor ex43Vec1) 2)
      (flatObs (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 2) ∧
    IsRankOneExtractable (flatMatrix (reshapeObsTensor ex43Vec2) 1)
      (flatObs (reshapeObsSet (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 2) 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := reshapeObsSet_example43
  refine ⟨flat2_star_hub 4 h1 zero_lt_one (fun _ _ ↦ rfl) ![0, 0, 0, 0] ![0, 0, 1, 1]
      (by decide) (by decide) (by decide) (by decide), ?_, ?_, ?_⟩
  · have h2' : reshapeObsSet (reshapeObsSet example43Obs 4) 3 = example43Obs2 := h1 ▸ h2
    exact flat2_star_hub 3 h2' (c := 1 / Real.sqrt 6) (by positivity)
      (fun s hs ↦ reshapeObsTensor_of_mem ex43Vec0 hs)
      ![1, 0, 1] ![0, 0, 0] (by decide) (by decide) (by decide) (by rw [h1]; decide)
  · have h3' : reshapeObsSet (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 2 = example43Obs3 :=
      h1 ▸ h2 ▸ h3
    exact (flat2_star_hub 2 h3' (c := 1 / Real.sqrt 5) (by positivity)
      (fun s hs ↦ reshapeObsTensor_of_mem ex43Vec1 hs)
      ![0, 0] ![0, 1] (by decide) (by decide) (by decide) (by rw [h1, h2]; decide)).1
  · have h4' : reshapeObsSet (reshapeObsSet (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 2) 1 =
        example43Obs4 := h1 ▸ h2 ▸ h3 ▸ h4
    exact (flat2_star_hub 1 h4' (c := 1 / 2) (by positivity)
      (fun s hs ↦ reshapeObsTensor_of_mem ex43Vec2 hs)
      ![0] ![1] (by decide) (by decide) (by decide) (by rw [h1, h2, h3]; decide)).1

private lemma ex43_paper_vecs :
    IsStep2Vec example43Tensor example43Obs 4 ex43Vec0 ∧
      IsStep2Vec (reshapeObsTensor ex43Vec0) (reshapeObsSet example43Obs 4) 3 ex43Vec1 ∧
      IsStep2Vec (reshapeObsTensor ex43Vec1)
        (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 2 ex43Vec2 ∧
      IsStep2Vec (reshapeObsTensor ex43Vec2)
        (reshapeObsSet (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 2) 1 ex43Vec3 := by
  obtain ⟨h1, h2, h3, h4⟩ := reshapeObsSet_example43
  obtain ⟨⟨hext0, -⟩, ⟨hext1, -⟩, hext2, hext3⟩ := ex43_paper_ext
  have hx0 : IsStep2Vec example43Tensor example43Obs 4 ex43Vec0 :=
    isStep2Vec_const h1 hext0 one_ne_zero (fun _ _ ↦ rfl) (by decide)
      (by rw [show example43Obs1.card = 6 from by decide])
  have hx1 : IsStep2Vec (reshapeObsTensor ex43Vec0) (reshapeObsSet example43Obs 4) 3 ex43Vec1 :=
    isStep2Vec_const (h1 ▸ h2) hext1 (v := 1 / Real.sqrt 6) (by positivity)
      (fun _ hs ↦ reshapeObsTensor_of_mem ex43Vec0 hs) (by decide) (by decide)
  have hx2 : IsStep2Vec (reshapeObsTensor ex43Vec1)
      (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 2 ex43Vec2 := by
    have hvec : (fun _ : obsRows
        (flatObs (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 2) ↦
        1 / Real.sqrt (4 : ℕ)) = ex43Vec2 := by
      ext _; dsimp only [ex43Vec2]
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← hvec]
    exact isStep2Vec_const (h1 ▸ h2 ▸ h3) hext2 (v := 1 / Real.sqrt 5) (by positivity)
      (fun _ hs ↦ reshapeObsTensor_of_mem ex43Vec1 hs) (d := 4) (by decide) (by decide)
  have hx3 : IsStep2Vec (reshapeObsTensor ex43Vec2)
      (reshapeObsSet (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 2) 1 ex43Vec3 :=
    isStep2Vec_const (h1 ▸ h2 ▸ h3 ▸ h4) hext3 (v := 1 / 2) (by positivity)
      (fun _ hs ↦ reshapeObsTensor_of_mem ex43Vec2 hs) (by decide) (by decide)
  exact ⟨hx0, hx1, hx2, hx3⟩

/-- Extractable execution chain along modes `(4, 3, 2, 1)` producing `example43Tuple`. -/
noncomputable def example43PaperChain :
    AlgChain (fun _ _ B S k ↦ IsRankOneExtractable (flatMatrix B k) (flatObs S k))
      example43Tensor example43Obs := by
  obtain ⟨⟨hext0, -⟩, ⟨hext1, -⟩, hext2, hext3⟩ := ex43_paper_ext
  obtain ⟨hx0, hx1, hx2, hx3⟩ := ex43_paper_vecs
  let u3 := fun s ↦ example43Tuple (succAbovePred 4 s)
  let u2 := fun s ↦ u3 (succAbovePred 3 s)
  let u1 := fun s ↦ u2 (succAbovePred 2 s)
  let u0 := fun s ↦ u1 (succAbovePred 1 s)
  have hs40 : succAbovePred (4 : Fin 5) 0 = 0 := by rw [succAbovePred_def]; decide
  have hs41 : succAbovePred (4 : Fin 5) 1 = 1 := by rw [succAbovePred_def]; decide
  have hs42 : succAbovePred (4 : Fin 5) 2 = 2 := by rw [succAbovePred_def]; decide
  have hs43 : succAbovePred (4 : Fin 5) 3 = 3 := by rw [succAbovePred_def]; decide
  have hs30 : succAbovePred (3 : Fin 4) 0 = 0 := by rw [succAbovePred_def]; decide
  have hs31 : succAbovePred (3 : Fin 4) 1 = 1 := by rw [succAbovePred_def]; decide
  have hs32 : succAbovePred (3 : Fin 4) 2 = 2 := by rw [succAbovePred_def]; decide
  have hs20 : succAbovePred (2 : Fin 3) 0 = 0 := by rw [succAbovePred_def]; decide
  have hs21 : succAbovePred (2 : Fin 3) 1 = 1 := by rw [succAbovePred_def]; decide
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
  have h5ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h6ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc3 : IsTensorRankOneCompletion (reshapeObsTensor ex43Vec2)
      (reshapeObsSet (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 2)
      (insertModeTuple 1 u0 (u1 1)) := isTensorRankOneCompletion_iff.mpr fun s hs ↦ by
    rw [insertModeTuple_drop_self, reshapeObsTensor_of_mem ex43Vec2 hs, outerProd_apply,
      Fin.prod_univ_two]
    dsimp only [ex43Vec2, u1, u2, u3]
    rw [hs20, hs21, hs30, hs31, hs40, hs41]
    dsimp [example43Tuple]
    field_simp; linarith
  let c_b := AlgChain.base (P := fun _ _ B S k ↦ IsRankOneExtractable (flatMatrix B k)
      (flatObs S k)) 1 hext3 ex43Vec3 hx3 u0
    (isOrderOneCompletion_iff.mpr fun s hs ↦ (reshapeObsTensor_of_mem ex43Vec3 hs).symm)
    (u1 1) (isTensorModeLSMinimizer_of_completion hc3)
  have hc2 : IsTensorRankOneCompletion (reshapeObsTensor ex43Vec1)
      (reshapeObsSet (reshapeObsSet example43Obs 4) 3) (insertModeTuple 2 c_b.output (u2 2)) :=
    isTensorRankOneCompletion_iff.mpr fun s hs ↦ by
      rw [AlgChain.output_base, insertModeTuple_drop_self 1 u1, insertModeTuple_drop_self 2 u2,
        reshapeObsTensor_of_mem ex43Vec1 hs, outerProd_apply, Fin.prod_univ_three]
      dsimp only [ex43Vec1, u2, u3]
      rw [hs30, hs31, hs32, hs40, hs41, hs42]
      dsimp [example43Tuple]
      field_simp [h5ne]; nlinarith [h2sq]
  let c_2 := AlgChain.step 2 hext2 ex43Vec2 hx2 c_b (u2 2)
    (isTensorModeLSMinimizer_of_completion hc2)
  have hc1 : IsTensorRankOneCompletion (reshapeObsTensor ex43Vec0) (reshapeObsSet example43Obs 4)
      (insertModeTuple 3 c_2.output (u3 3)) := isTensorRankOneCompletion_iff.mpr fun s hs ↦ by
    rw [AlgChain.output_step, AlgChain.output_base, insertModeTuple_drop_self 1 u1,
      insertModeTuple_drop_self 2 u2, insertModeTuple_drop_self 3 u3,
      reshapeObsTensor_of_mem ex43Vec0 hs, outerProd_apply, Fin.prod_univ_four]
    dsimp only [ex43Vec0, u3]
    rw [hs40, hs41, hs42, hs43]
    dsimp [example43Tuple]
    rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 5) 6]; field_simp [h5ne, h6ne]; nlinarith [h2sq]
  let c_1 := AlgChain.step 3 hext1 ex43Vec1 hx1 c_2 (u3 3)
    (isTensorModeLSMinimizer_of_completion hc1)
  have hc0 : IsTensorRankOneCompletion example43Tensor example43Obs
      (insertModeTuple 4 c_1.output (example43Tuple 4)) := by
    rw [AlgChain.output_step, AlgChain.output_step, AlgChain.output_base,
      insertModeTuple_drop_self 1 u1, insertModeTuple_drop_self 2 u2,
      insertModeTuple_drop_self 3 u3, insertModeTuple_drop_self 4 example43Tuple]
    exact isTensorRankOneCompletion_example43
  exact AlgChain.step 4 hext0 ex43Vec0 hx0 c_1 (example43Tuple 4)
    (isTensorModeLSMinimizer_of_completion hc0)

/-- `example43PaperChain` has all steps extractable, produces intermediate reshaped tensors equal to
`1/√6`, `1/√5`, `1/2`, and `1/√2` on `example43Obs1..4`, and outputs `example43Tuple`. -/
theorem example43PaperChain_steps_and_output :
    example43PaperChain.AllStepsExtractable ∧
      example43PaperChain.output = example43Tuple ∧
      (∀ s ∈ example43Obs1, reshapeObsTensor ex43Vec0 s = 1 / Real.sqrt 6) ∧
      (∀ s ∈ example43Obs2, reshapeObsTensor ex43Vec1 s = 1 / Real.sqrt 5) ∧
      (∀ s ∈ example43Obs3, reshapeObsTensor ex43Vec2 s = 1 / 2) ∧
      (∀ s ∈ example43Obs4, reshapeObsTensor ex43Vec3 s = 1 / Real.sqrt 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := reshapeObsSet_example43
  obtain ⟨⟨hext0, -⟩, ⟨hext1, -⟩, hext2, hext3⟩ := ex43_paper_ext
  refine ⟨?_, ?_, fun s hs ↦ reshapeObsTensor_of_mem _ (h1.symm ▸ hs),
    fun s hs ↦ reshapeObsTensor_of_mem _ ((h1 ▸ h2).symm ▸ hs),
    fun s hs ↦ reshapeObsTensor_of_mem _ ((h1 ▸ h2 ▸ h3).symm ▸ hs),
    fun s hs ↦ reshapeObsTensor_of_mem _ ((h1 ▸ h2 ▸ h3 ▸ h4).symm ▸ hs)⟩
  · dsimp [example43PaperChain]
    rw [AlgChain.allStepsExtractable_step, AlgChain.allStepsExtractable_step,
      AlgChain.allStepsExtractable_step, AlgChain.allStepsExtractable_base]
    exact ⟨hext0, hext1, hext2, hext3⟩
  · dsimp [example43PaperChain]
    rw [AlgChain.output_step, AlgChain.output_step, AlgChain.output_step, AlgChain.output_base,
      insertModeTuple_drop_self 1
        (fun s ↦ example43Tuple (succAbovePred 4 (succAbovePred 3 (succAbovePred 2 s)))),
      insertModeTuple_drop_self 2 (fun s ↦ example43Tuple (succAbovePred 4 (succAbovePred 3 s))),
      insertModeTuple_drop_self 3 (fun s ↦ example43Tuple (succAbovePred 4 s)),
      insertModeTuple_drop_self 4 example43Tuple]

theorem isRankOneDeterminable_example43 : IsRankOneDeterminable example43Tensor example43Obs :=
  isRankOneDeterminable_of_allStepsExtractable example43PaperChain
    example43PaperChain_steps_and_output.1

theorem hasUniqueTensorRankOneCompletion_example43 :
    HasUniqueTensorRankOneCompletion example43Tensor example43Obs :=
  hasUniqueTensorRankOneCompletion_of_isRankOneDeterminable isModeFull_example43Obs
    (fun _ _ ↦ one_ne_zero) isRankOneDeterminable_example43
    (isTensorRankOneCompletable_iff.mpr ⟨example43Tuple, isTensorRankOneCompletion_example43⟩)

private noncomputable def ex43RecVec2 :
    obsRows (flatObs (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 0) → ℝ :=
  fun _ ↦ 1 / Real.sqrt 3
private noncomputable def ex43RecVec3 :
    obsRows (flatObs (reshapeObsSet (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 0) 1) → ℝ :=
  fun _ ↦ 1 / Real.sqrt 2

private lemma ex43_rec_ext :
    (IsRankOneExtractable (flatMatrix (reshapeObsTensor ex43Vec1) 0)
        (flatObs (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 0) ∧
      1 / Real.sqrt 5 ≤ singularValueGap (flatSysMatrix (reshapeObsTensor ex43Vec1)
        (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 0)) ∧
    IsRankOneExtractable (flatMatrix (reshapeObsTensor ex43RecVec2) 1)
      (flatObs (reshapeObsSet (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 0) 1) := by
  obtain ⟨h1, h2, -, -⟩ := reshapeObsSet_example43
  have h2' : reshapeObsSet (reshapeObsSet example43Obs 4) 3 = example43Obs2 := h1 ▸ h2
  have hS3 : reshapeObsSet example43Obs2 0 =
      ({![0, 0], ![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) :=
    reshapeObsSet_eq_of_subset (by decide) (by decide)
  have hS3' : reshapeObsSet (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 0 =
      ({![0, 0], ![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) := h2'.symm ▸ hS3
  have hS4 : reshapeObsSet ({![0, 0], ![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) 1 =
      example43Obs4 := reshapeObsSet_eq_of_subset (by decide) (by decide)
  refine ⟨flat2_star_hub 0 hS3' (c := 1 / Real.sqrt 5) (by positivity)
      (fun _ hs ↦ reshapeObsTensor_of_mem ex43Vec1 hs)
      ![0, 0] ![0, 1] (by decide) (by decide) (by decide) (by rw [h2']; decide),
    (flat2_star_hub 1 (hS3'.symm ▸ hS4) (c := 1 / Real.sqrt 3) (by positivity)
      (fun _ hs ↦ reshapeObsTensor_of_mem ex43RecVec2 hs) ![0] ![1]
      (by decide) (by decide) (by decide) (by rw [hS3']; decide)).1⟩

private lemma ex43_rec_vecs :
    IsStep2Vec example43Tensor example43Obs 4 ex43Vec0 ∧
      IsStep2Vec (reshapeObsTensor ex43Vec0) (reshapeObsSet example43Obs 4) 3 ex43Vec1 ∧
      IsStep2Vec (reshapeObsTensor ex43Vec1)
        (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 0 ex43RecVec2 ∧
      IsStep2Vec (reshapeObsTensor ex43RecVec2)
        (reshapeObsSet (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 0) 1 ex43RecVec3 := by
  obtain ⟨h1, h2, -, -⟩ := reshapeObsSet_example43
  obtain ⟨⟨hext0, -⟩, ⟨hext1, -⟩, -, -⟩ := ex43_paper_ext
  obtain ⟨⟨hext2, -⟩, hext3⟩ := ex43_rec_ext
  have hΩ2 : reshapeObsSet (reshapeObsSet example43Obs 4) 3 = example43Obs2 := h1 ▸ h2
  have hΩ3 : reshapeObsSet (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 0 =
      ({![0, 0], ![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) :=
    hΩ2.symm ▸ reshapeObsSet_eq_of_subset (by decide) (by decide)
  have hΩ4 : reshapeObsSet (reshapeObsSet (reshapeObsSet (reshapeObsSet example43Obs 4) 3) 0) 1 =
      example43Obs4 := hΩ3.symm ▸ reshapeObsSet_eq_of_subset (by decide) (by decide)
  refine ⟨isStep2Vec_const h1 hext0 one_ne_zero (fun _ _ ↦ rfl) (by decide) (by decide),
    isStep2Vec_const hΩ2 hext1 (v := 1 / Real.sqrt 6) (by positivity)
      (fun _ hs ↦ reshapeObsTensor_of_mem ex43Vec0 hs) (by decide) (by decide),
    isStep2Vec_const hΩ3 hext2 (v := 1 / Real.sqrt 5) (by positivity)
      (fun _ hs ↦ reshapeObsTensor_of_mem ex43Vec1 hs) (by decide) (by decide),
    isStep2Vec_const hΩ4 hext3 (v := 1 / Real.sqrt 3) (by positivity)
      (fun _ hs ↦ reshapeObsTensor_of_mem ex43RecVec2 hs) (by decide) (by decide)⟩

/-- Explicit `RecursiveChain` (`IsStep1Mode` verified under all-pairs `flatSysMatrix`) on
`(example43Tensor, example43Obs)` selecting modes `(4, 3, 0, 1)`. -/
noncomputable def example43RecursiveChain : RecursiveChain example43Tensor example43Obs := by
  obtain ⟨h1, h2, -, -⟩ := reshapeObsSet_example43
  obtain ⟨⟨hext0, hgap0⟩, ⟨hext1, hgap1⟩, -, -⟩ := ex43_paper_ext
  obtain ⟨⟨hext2, hgap2⟩, hext3⟩ := ex43_rec_ext
  obtain ⟨hx0, hx1, hx2, hx3⟩ := ex43_rec_vecs
  let Ω1 := reshapeObsSet example43Obs 4; let A1 := reshapeObsTensor ex43Vec0
  let Ω2 := reshapeObsSet Ω1 3; let A2 := reshapeObsTensor ex43Vec1
  let Ω3 := reshapeObsSet Ω2 0; let A3 := reshapeObsTensor ex43RecVec2
  have hΩ2 : Ω2 = example43Obs2 := by dsimp only [Ω2, Ω1]; rw [h1, h2]
  have hΩ3 : Ω3 = ({![0, 0], ![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) := by
    rw [show Ω3 = reshapeObsSet example43Obs2 0 from congrArg (reshapeObsSet · 0) hΩ2]
    exact reshapeObsSet_eq_of_subset (by decide) (by decide)
  have hΩ4 : reshapeObsSet Ω3 1 = example43Obs4 := by
    rw [hΩ3]; exact reshapeObsSet_eq_of_subset (by decide) (by decide)
  have hm0 : IsStep1Mode example43Tensor example43Obs 4 := by
    rw [isStep1Mode_iff_isStep1GapMode_of_minSingularValue_eq_zero
      (minSingularValue_flatSysMatrix_eq_zero_of_completable (isTensorRankOneCompletable_iff.mpr
        ⟨example43Tuple, isTensorRankOneCompletion_example43⟩) (fun _ _ ↦ one_ne_zero)
        ⟨![0, 0, 0, 0, 0], by decide⟩), isStep1GapMode_iff]
    intro i; fin_cases i <;> dsimp
    · exact (flat2_two_col_hub 0 zero_lt_one (fun _ _ ↦ rfl) ![0, 1, 1, 1] ![0, 0, 0, 0]
        ![0, 1, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hgap0
    · exact (flat2_two_col_hub 1 zero_lt_one (fun _ _ ↦ rfl) ![0, 0, 0, 0] ![0, 0, 0, 1]
        ![1, 0, 1, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hgap0
    · rw [flat2_bipartite_split 2 (A := example43Tensor) (c := 1) (fun _ _ ↦ rfl)
          ![0, 0, 0, 0] ![0, 0, 1, 1] (by decide) (by decide) (by decide)]
      exact singularValueGap_nonneg _
    · rw [flat2_bipartite_split 3 (A := example43Tensor) (c := 1) (fun _ _ ↦ rfl)
          ![0, 0, 0, 0] ![0, 0, 1, 1] (by decide) (by decide) (by decide)]
      exact singularValueGap_nonneg _
    · exact le_rfl
  have hcomp1 : IsTensorRankOneCompletable A1 Ω1 := isTensorRankOneCompletable_iff.mpr
    ⟨fun t _ ↦ if t = 0 then 1 / Real.sqrt 6 else 1, isTensorRankOneCompletion_iff.mpr fun s hs ↦ by
      dsimp only [A1]
      rw [reshapeObsTensor_of_mem ex43Vec0 hs, outerProd_apply, Fin.prod_univ_four]
      dsimp [ex43Vec0]; simp⟩
  have hm1 : IsStep1Mode A1 Ω1 3 := by
    rw [isStep1Mode_iff_isStep1GapMode_of_minSingularValue_eq_zero
      (minSingularValue_flatSysMatrix_eq_zero_of_completable hcomp1
        (fun s hs ↦ by
          dsimp only [A1]; rw [reshapeObsTensor_of_mem ex43Vec0 hs]; dsimp [ex43Vec0]; positivity)
        ((show Ω1 = example43Obs1 from h1) ▸
          (⟨![0, 0, 0, 0], by decide⟩ : example43Obs1.Nonempty))), isStep1GapMode_iff]
    have hA1 : ∀ s ∈ Ω1, A1 s = 1 / Real.sqrt 6 := fun s hs ↦ by
      dsimp only [A1]; exact reshapeObsTensor_of_mem ex43Vec0 hs
    intro i; fin_cases i <;> dsimp
    · exact (flat2_two_col_hub 0 (by positivity) hA1 ![0, 1, 1] ![0, 0, 0] ![0, 1, 0]
        (by rw [show Ω1 = example43Obs1 from h1]; decide)
        (by rw [show Ω1 = example43Obs1 from h1]; decide)
        (by rw [show Ω1 = example43Obs1 from h1]; decide) (by decide)
        (by rw [show Ω1 = example43Obs1 from h1]; decide) (by decide)
        (by rw [show Ω1 = example43Obs1 from h1]; decide)).trans hgap1
    · exact (flat2_two_col_hub 1 (by positivity) hA1 ![0, 0, 0] ![0, 1, 1] ![1, 0, 1]
        (by rw [show Ω1 = example43Obs1 from h1]; decide)
        (by rw [show Ω1 = example43Obs1 from h1]; decide)
        (by rw [show Ω1 = example43Obs1 from h1]; decide) (by decide)
        (by rw [show Ω1 = example43Obs1 from h1]; decide) (by decide)
        (by rw [show Ω1 = example43Obs1 from h1]; decide)).trans hgap1
    · rw [flat2_bipartite_split 2 hA1 ![0, 0, 0] ![0, 0, 1]
        (by rw [show Ω1 = example43Obs1 from h1]; decide)
        (by rw [show Ω1 = example43Obs1 from h1]; decide)
        (by rw [show Ω1 = example43Obs1 from h1]; decide)]; exact singularValueGap_nonneg _
    · exact le_rfl
  have hcomp2 : IsTensorRankOneCompletable A2 Ω2 := isTensorRankOneCompletable_iff.mpr
    ⟨fun t _ ↦ if t = 0 then 1 / Real.sqrt 5 else 1, isTensorRankOneCompletion_iff.mpr fun s hs ↦ by
      dsimp only [A2]
      rw [reshapeObsTensor_of_mem ex43Vec1 hs, outerProd_apply, Fin.prod_univ_three]
      dsimp [ex43Vec1]; simp⟩
  have hm2 : IsStep1Mode A2 Ω2 0 := by
    rw [isStep1Mode_iff_isStep1GapMode_of_minSingularValue_eq_zero
      (minSingularValue_flatSysMatrix_eq_zero_of_completable hcomp2
        (fun s hs ↦ by
          dsimp only [A2]; rw [reshapeObsTensor_of_mem ex43Vec1 hs]; dsimp [ex43Vec1]; positivity)
        (hΩ2 ▸ (⟨![0, 0, 0], by decide⟩ : example43Obs2.Nonempty))), isStep1GapMode_iff]
    have hA2 : ∀ s ∈ Ω2, A2 s = 1 / Real.sqrt 5 := fun s hs ↦ by
      dsimp only [A2]; exact reshapeObsTensor_of_mem ex43Vec1 hs
    intro i; fin_cases i <;> dsimp
    · exact le_rfl
    · exact (flat2_two_col_hub 1 (by positivity) hA2 ![0, 0] ![0, 1] ![1, 0]
        (by rw [hΩ2]; decide) (by rw [hΩ2]; decide) (by rw [hΩ2]; decide)
        (by decide) (by rw [hΩ2]; decide) (by decide) (by rw [hΩ2]; decide)).trans hgap2
    · exact (flat2_two_col_hub 2 (by positivity) hA2 ![0, 0] ![0, 1] ![1, 0]
        (by rw [hΩ2]; decide) (by rw [hΩ2]; decide) (by rw [hΩ2]; decide)
        (by decide) (by rw [hΩ2]; decide) (by decide) (by rw [hΩ2]; decide)).trans hgap2
  have hcomp3 : IsTensorRankOneCompletable A3 Ω3 := isTensorRankOneCompletable_iff.mpr
    ⟨fun t _ ↦ if t = 0 then 1 / Real.sqrt 3 else 1, isTensorRankOneCompletion_iff.mpr fun s hs ↦ by
      dsimp only [A3]
      rw [reshapeObsTensor_of_mem ex43RecVec2 hs, outerProd_apply, Fin.prod_univ_two]
      dsimp [ex43RecVec2]; simp⟩
  have hm3 : IsStep1Mode A3 Ω3 1 := by
    rw [isStep1Mode_iff_isStep1GapMode_of_minSingularValue_eq_zero
      (minSingularValue_flatSysMatrix_eq_zero_of_completable hcomp3
        (fun s hs ↦ by
          dsimp only [A3]
          rw [reshapeObsTensor_of_mem ex43RecVec2 hs]; dsimp [ex43RecVec2]; positivity)
        (hΩ3 ▸ (⟨![0, 0], by decide⟩ :
          ({![0, 0], ![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)).Nonempty))), isStep1GapMode_iff]
    intro i; fin_cases i <;> dsimp
    · have hΩ_eq : flatObs Ω3 0 = flatObs Ω3 1 := by
        ext ⟨r, j⟩; rw [mem_flatObs_iff_exists, mem_flatObs_iff_exists, hΩ3]
        have hr0 : (r 0).1 = 0 ∨ (r 0).1 = 1 := by
          have hlt : (r 0).1 < 2 := (ofLex r 0).2; omega
        have hj0 : j.1 = 0 ∨ j.1 = 1 := by have hlt : j.1 < 2 := j.2; omega
        have hs00 : succAbovePred (0 : Fin 2) 0 = 1 := by rw [succAbovePred_def]; decide
        have hs10 : succAbovePred (1 : Fin 2) 0 = 0 := by rw [succAbovePred_def]; decide
        have hfa : ∀ {P : Fin 1 → Prop}, (∀ s : Fin 1, P s) ↔ P 0 :=
          fun {P} ↦ ⟨fun h ↦ h 0, fun h s ↦ Subsingleton.elim (0 : Fin 1) s ▸ h⟩
        have hiff0 : (∃ idx ∈ ({![0, 0], ![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)),
            (∀ s, idx (succAbovePred 0 s) = ofLex r s) ∧ idx 0 = j) ↔
            ((r 0).1 = 0 ∧ j.1 = 0) ∨ ((r 0).1 = 1 ∧ j.1 = 0) ∨
              ((r 0).1 = 0 ∧ j.1 = 1) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
            hfa, hs00, Fin.ext_iff]
          rcases hr0 with hr | hr <;> rcases hj0 with hj | hj <;>
            simp [-Fin.val_eq_zero_iff, hr, hj]
        have hiff1 : (∃ idx ∈ ({![0, 0], ![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)),
            (∀ s, idx (succAbovePred 1 s) = ofLex r s) ∧ idx 1 = j) ↔
            ((r 0).1 = 0 ∧ j.1 = 0) ∨ ((r 0).1 = 0 ∧ j.1 = 1) ∨
              ((r 0).1 = 1 ∧ j.1 = 0) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
            hfa, hs10, Fin.ext_iff]
          rcases hr0 with hr | hr <;> rcases hj0 with hj | hj <;>
            simp [-Fin.val_eq_zero_iff, hr, hj]
        rw [hiff0, hiff1]; exact or_congr_right or_comm
      have hM_eq : flatMatrix A3 0 = flatMatrix A3 1 := by
        ext r j
        have hiff : ((modeSplitEquiv (fun _ : Fin 2 ↦ 2) 0).symm (ofLex r, j) ∈ Ω3) ↔
            ((modeSplitEquiv (fun _ : Fin 2 ↦ 2) 1).symm (ofLex r, j) ∈ Ω3) := by
          simpa only [mem_flatObs] using Finset.ext_iff.mp hΩ_eq (r, j)
        rw [flatMatrix_apply, flatMatrix_apply]; dsimp only [A3]
        by_cases hm : (modeSplitEquiv (fun _ : Fin 2 ↦ 2) 0).symm (ofLex r, j) ∈ Ω3
        · rw [reshapeObsTensor_of_mem ex43RecVec2 hm,
            reshapeObsTensor_of_mem ex43RecVec2 (hiff.mp hm)]; rfl
        · rw [reshapeObsTensor_apply, extendObsRows_of_notMem _ (mt mem_reshapeObsSet.mpr hm),
            reshapeObsTensor_apply,
            extendObsRows_of_notMem _ (mt mem_reshapeObsSet.mpr (mt hiff.mpr hm))]
      have hgap_eq : ∀ {R C : Type} [DecidableEq R] [DecidableEq C] [LinearOrder R]
          [Fintype R] [Fintype C] {M₁ M₂ : Matrix R C ℝ} {S₁ S₂ : Finset (R × C)},
          M₁ = M₂ → S₁ = S₂ →
          singularValueGap (extractableSysMatrix M₁ S₁) =
            singularValueGap (extractableSysMatrix M₂ S₂) := by
        intro R C _ _ _ _ _ M₁ M₂ S₁ S₂ hM hS; subst hM hS; congr
      rw [flatSysMatrix_def, flatSysMatrix_def]
      exact (hgap_eq hM_eq hΩ_eq).le
    · exact le_rfl
  let c_b := AlgChain.base (P := fun _ _ ↦ IsStep1Mode) 1 hm3 ex43RecVec3 hx3
    (canonicalOrderOneCompletion (reshapeObsTensor ex43RecVec3))
    (isOrderOneCompletion_canonicalOrderOneCompletion _ _)
    (tensorModeLSVec A3 Ω3 1 (canonicalOrderOneCompletion (reshapeObsTensor ex43RecVec3)))
    (isTensorModeLSMinimizer_tensorModeLSVec _ _ _ _)
  let c_2 := AlgChain.step 0 hm2 ex43RecVec2 hx2 c_b
    (tensorModeLSVec A2 Ω2 0 c_b.output) (isTensorModeLSMinimizer_tensorModeLSVec _ _ _ _)
  let c_1 := AlgChain.step 3 hm1 ex43Vec1 hx1 c_2
    (tensorModeLSVec A1 Ω1 3 c_2.output) (isTensorModeLSMinimizer_tensorModeLSVec _ _ _ _)
  exact AlgChain.step 4 hm0 ex43Vec0 hx0 c_1
    (tensorModeLSVec example43Tensor example43Obs 4 c_1.output)
    (isTensorModeLSMinimizer_tensorModeLSVec _ _ _ _)

/-- `example43RecursiveChain` satisfies all hypotheses of `thm_alg_unique` and recovers the exact
same rank-one tensor `outerProd example43Tuple`. -/
theorem example43RecursiveChain_extractable_and_completion :
    example43RecursiveChain.AllStepsExtractable ∧
      IsTensorRankOneCompletion example43Tensor example43Obs example43RecursiveChain.output ∧
      outerProd example43RecursiveChain.output = outerProd example43Tuple := by
  obtain ⟨⟨hext0, -⟩, ⟨hext1, -⟩, -, -⟩ := ex43_paper_ext
  obtain ⟨⟨hext2, -⟩, hext3⟩ := ex43_rec_ext
  have hext : example43RecursiveChain.AllStepsExtractable := by
    dsimp [example43RecursiveChain]
    rw [AlgChain.allStepsExtractable_step, AlgChain.allStepsExtractable_step,
      AlgChain.allStepsExtractable_step, AlgChain.allStepsExtractable_base]
    exact ⟨hext0, hext1, hext2, hext3⟩
  obtain ⟨hcomp_out, huniq⟩ := thm_alg_unique isModeFull_example43Obs (fun _ _ ↦ one_ne_zero)
    (isTensorRankOneCompletable_iff.mpr ⟨example43Tuple, isTensorRankOneCompletion_example43⟩)
    isRankOneDeterminable_example43 example43RecursiveChain hext
  exact ⟨hext, hcomp_out, (huniq.exists_smul_prod_eq_one_and_outerProd_eq
    ⟨![0, 0, 0, 0, 0], by decide, one_ne_zero⟩ hcomp_out isTensorRankOneCompletion_example43).2⟩

end Example43

/-! ### 3. Worked Order-`4` (`3 × 3 × 5 × 9`) Exact Completion Benchmark -/

section Example61

/-- Mode dimensions `(3, 3, 5, 9)` of the order-`4` exact-completion benchmark tensor. -/
@[expose] def example61Dim : Fin 4 → ℕ
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 9

/-- Constructs a `4`-mode index for `example61Dim`. -/
@[expose] def mkIdx61 (i₀ : Fin 3) (i₁ : Fin 3) (i₂ : Fin 5) (i₃ : Fin 9) :
    (t : Fin 4) → Fin (example61Dim t)
  | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂ | ⟨3, _⟩ => i₃

/-- The `17` observed multi-indices of the `3 × 3 × 5 × 9` benchmark tensor. -/
def example61Obs : Finset ((t : Fin 4) → Fin (example61Dim t)) :=
  {mkIdx61 0 1 3 3, mkIdx61 0 1 3 5, mkIdx61 0 2 1 3, mkIdx61 0 2 1 6, mkIdx61 0 2 3 2,
   mkIdx61 1 0 1 1, mkIdx61 1 0 1 2, mkIdx61 1 0 4 4, mkIdx61 1 0 4 8, mkIdx61 1 1 0 0,
   mkIdx61 1 1 0 7, mkIdx61 1 1 2 1, mkIdx61 1 1 2 5, mkIdx61 2 2 0 6, mkIdx61 2 2 0 8,
   mkIdx61 2 2 4 0, mkIdx61 2 2 4 4}

/-- Partially observed `3 × 3 × 5 × 9` benchmark tensor specified by its `17` rational entries. -/
noncomputable def example61Tensor (idx : (t : Fin 4) → Fin (example61Dim t)) : ℝ :=
  match (idx 0).1, (idx 1).1, (idx 2).1, (idx 3).1 with
  | 0, 1, 3, 3 | 0, 1, 3, 5 => 1 / 2
  | 0, 2, 1, 3 | 0, 2, 1, 6 => 2
  | 0, 2, 3, 2 => 1
  | 1, 0, 1, 1 | 1, 0, 1, 2 => 4 / 3
  | 1, 0, 4, 4 | 1, 0, 4, 8 => 2
  | 1, 1, 0, 0 | 1, 1, 0, 7 => 1
  | 1, 1, 2, 1 | 1, 1, 2, 5 => 2
  | 2, 2, 0, 6 | 2, 2, 0, 8 => 3
  | 2, 2, 4, 0 | 2, 2, 4, 4 => 9
  | _, _, _, _ => 0

/-- Exact rank-one decomposing factor tuple `(u₁, u₂, u₃, u₄)` for `example61Tensor`. -/
noncomputable def example61Tuple : (t : Fin 4) → Fin (example61Dim t) → ℝ
  | ⟨0, _⟩ => (1 / Real.sqrt 14) • ![1, 2, 3]
  | ⟨1, _⟩ => Real.sqrt (14 / 421) • ![2, 3, 6]
  | ⟨2, _⟩ => Real.sqrt (421 / 3817) • ![1, 2, 2, 1, 3]
  | ⟨3, _⟩ => (Real.sqrt 3817 / 6) • fun _ ↦ 1

private def mk61_3 (i₀ : Fin 3) (i₁ : Fin 3) (i₂ : Fin 5) :
    (t : Fin 3) → Fin (dropModeDim example61Dim 3 t)
  | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂
private def mk61_2 (i₀ : Fin 3) (i₁ : Fin 3) :
    (t : Fin 2) → Fin (dropModeDim (dropModeDim example61Dim 3) 2 t)
  | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁
private def mk61_1 (i₀ : Fin 3) :
    (t : Fin 1) → Fin (dropModeDim (dropModeDim (dropModeDim example61Dim 3) 2) 1 t)
  | ⟨0, _⟩ => i₀

private def ex61Obs1 : Finset ((t : Fin 3) → Fin (dropModeDim example61Dim 3 t)) :=
  {mk61_3 1 1 0, mk61_3 2 2 4, mk61_3 1 0 4, mk61_3 2 2 0, mk61_3 0 2 1,
   mk61_3 0 1 3, mk61_3 1 1 2, mk61_3 1 0 1, mk61_3 0 2 3}
private def ex61Obs2 :
    Finset ((t : Fin 2) → Fin (dropModeDim (dropModeDim example61Dim 3) 2 t)) :=
  {mk61_2 0 1, mk61_2 0 2, mk61_2 1 0, mk61_2 2 2, mk61_2 1 1}
private def ex61Obs3 :
    Finset ((t : Fin 1) → Fin (dropModeDim (dropModeDim (dropModeDim example61Dim 3) 2) 1 t)) :=
  {mk61_1 1, mk61_1 0, mk61_1 2}

theorem card_example61Obs : example61Obs.card = 17 := by decide
theorem isModeFull_example61Obs : ∀ t : Fin 4, IsModeFull example61Obs t := by
  simp only [isModeFull_iff]; decide

theorem example61Tensor_ne_zero : ∀ idx ∈ example61Obs, example61Tensor idx ≠ 0 := by
  intro idx hidx; fin_cases hidx <;> norm_num [example61Tensor, mkIdx61]

private def v61_0 (i : Fin (example61Dim 0)) : ℝ := ![(1 : ℝ), 2, 3] i
private def v61_1 (i : Fin (example61Dim 1)) : ℝ := ![(2 : ℝ), 3, 6] i
private def v61_2 (i : Fin (example61Dim 2)) : ℝ := ![(1 : ℝ), 2, 2, 1, 3] i

theorem isTensorRankOneCompletion_example61 :
    IsTensorRankOneCompletion example61Tensor example61Obs example61Tuple := by
  have hprod : ∀ idx : (t : Fin 4) → Fin (example61Dim t), outerProd example61Tuple idx =
      (v61_0 (idx 0) * v61_1 (idx 1) * v61_2 (idx 2)) / 6 := fun idx ↦ by
    rw [outerProd_apply, Fin.prod_univ_four]
    change ((1 / Real.sqrt 14) * ![1, 2, 3] (idx 0)) *
        (Real.sqrt (14 / 421) * ![2, 3, 6] (idx 1)) *
        (Real.sqrt (421 / 3817) * ![1, 2, 2, 1, 3] (idx 2)) *
        ((Real.sqrt 3817 / 6) * (1 : ℝ)) =
      (![1, 2, 3] (idx 0) * ![2, 3, 6] (idx 1) * ![1, 2, 2, 1, 3] (idx 2)) / 6
    rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 14) 421,
      Real.sqrt_div (by positivity : (0 : ℝ) ≤ 421) 3817]
    have h14 : Real.sqrt 14 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h421 : Real.sqrt 421 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h3817 : Real.sqrt 3817 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [h14, h421, h3817]
  rw [isTensorRankOneCompletion_iff]; intro idx hidx
  rw [hprod idx]; fin_cases hidx <;> norm_num [example61Tensor, mkIdx61, v61_0, v61_1, v61_2]

private def a0Nat61 (s : (t : Fin 3) → Fin (dropModeDim example61Dim 3 t)) : ℕ :=
  ![1, 2, 3] (s 0) * ![2, 3, 6] (s 1) * ![1, 2, 2, 1, 3] (s 2)
private def a1Nat61 (s : (t : Fin 2) → Fin (dropModeDim (dropModeDim example61Dim 3) 2 t)) : ℕ :=
  ![1, 2, 3] (s 0) * ![2, 3, 6] (s 1)
private def a2Nat61
    (s : (t : Fin 1) → Fin (dropModeDim (dropModeDim (dropModeDim example61Dim 3) 2) 1 t)) : ℕ :=
  ![1, 2, 3] (s 0)

/-- Unit-norm extracted vector `(1 / √3817) • a₀` at step `0` (`k = 3`) on `example61Tensor`. -/
noncomputable def example61StepVec0 : obsRows (flatObs example61Obs 3) → ℝ :=
  fun r ↦ (1 / Real.sqrt 3817) * (a0Nat61 (ofLex r.1) : ℝ)
/-- Unit-norm extracted vector `(1 / √421) • a₁` at step `1` (`k = 2`) on `example61Tensor`. -/
noncomputable def example61StepVec1 :
    obsRows (flatObs (reshapeObsSet example61Obs 3) 2) → ℝ :=
  fun r ↦ (1 / Real.sqrt 421) * (a1Nat61 (ofLex r.1) : ℝ)
/-- Unit-norm extracted vector `(1 / √14) • a₂` at step `2` (`k = 1`) on `example61Tensor`. -/
noncomputable def example61StepVec2 :
    obsRows (flatObs (reshapeObsSet (reshapeObsSet example61Obs 3) 2) 1) → ℝ :=
  fun r ↦ (1 / Real.sqrt 14) * (a2Nat61 (ofLex r.1) : ℝ)

private lemma nat_vec3a_cast61 (i : Fin 3) : ((![1, 2, 3] i : ℕ) : ℝ) = ![(1 : ℝ), 2, 3] i := by
  fin_cases i <;> norm_num
private lemma nat_vec3b_cast61 (i : Fin 3) : ((![2, 3, 6] i : ℕ) : ℝ) = ![(2 : ℝ), 3, 6] i := by
  fin_cases i <;> norm_num
private lemma nat_vec5_cast61 (i : Fin 5) :
    ((![1, 2, 2, 1, 3] i : ℕ) : ℝ) = ![(1 : ℝ), 2, 2, 1, 3] i := by
  fin_cases i <;> norm_num

private lemma a0Nat61_cast (s : (t : Fin 3) → Fin (dropModeDim example61Dim 3 t)) :
    (a0Nat61 s : ℝ) = v61_0 (s 0) * v61_1 (s 1) * v61_2 (s 2) := by
  dsimp [a0Nat61, v61_0, v61_1, v61_2]
  push_cast
  exact congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (nat_vec3a_cast61 (s 0)) (nat_vec3b_cast61 (s 1)))
    (nat_vec5_cast61 (s 2))

private lemma a1Nat61_cast
    (s : (t : Fin 2) → Fin (dropModeDim (dropModeDim example61Dim 3) 2 t)) :
    (a1Nat61 s : ℝ) = v61_0 (s 0) * v61_1 (s 1) := by
  dsimp [a1Nat61, v61_0, v61_1]
  push_cast
  exact congrArg₂ (· * ·) (nat_vec3a_cast61 (s 0)) (nat_vec3b_cast61 (s 1))

private lemma a2Nat61_cast
    (s : (t : Fin 1) → Fin (dropModeDim (dropModeDim (dropModeDim example61Dim 3) 2) 1 t)) :
    (a2Nat61 s : ℝ) = v61_0 (s 0) := by
  dsimp [a2Nat61, v61_0]
  exact nat_vec3a_cast61 (s 0)

private lemma ex61_steps :
    (IsRankOneExtractable (flatMatrix example61Tensor 3) (flatObs example61Obs 3) ∧
      IsStep2Vec example61Tensor example61Obs 3 example61StepVec0) ∧
    (IsRankOneExtractable (flatMatrix (reshapeObsTensor example61StepVec0) 2)
        (flatObs (reshapeObsSet example61Obs 3) 2) ∧
      IsStep2Vec (reshapeObsTensor example61StepVec0) (reshapeObsSet example61Obs 3) 2
        example61StepVec1) ∧
    (IsRankOneExtractable (flatMatrix (reshapeObsTensor example61StepVec1) 1)
        (flatObs (reshapeObsSet (reshapeObsSet example61Obs 3) 2) 1) ∧
      IsStep2Vec (reshapeObsTensor example61StepVec1)
        (reshapeObsSet (reshapeObsSet example61Obs 3) 2) 1 example61StepVec2) := by
  have hS1 : reshapeObsSet example61Obs 3 = ex61Obs1 :=
    reshapeObsSet_eq_of_subset (fun idx hidx ↦ by fin_cases hidx <;> decide)
      (fun slice hs ↦ by
        fin_cases hs
        · exact ⟨mkIdx61 1 1 0 0, by decide, by decide⟩
        · exact ⟨mkIdx61 2 2 4 0, by decide, by decide⟩
        · exact ⟨mkIdx61 1 0 4 4, by decide, by decide⟩
        · exact ⟨mkIdx61 2 2 0 6, by decide, by decide⟩
        · exact ⟨mkIdx61 0 2 1 3, by decide, by decide⟩
        · exact ⟨mkIdx61 0 1 3 3, by decide, by decide⟩
        · exact ⟨mkIdx61 1 1 2 1, by decide, by decide⟩
        · exact ⟨mkIdx61 1 0 1 1, by decide, by decide⟩
        · exact ⟨mkIdx61 0 2 3 2, by decide, by decide⟩)
  have hS2 : reshapeObsSet (reshapeObsSet example61Obs 3) 2 = ex61Obs2 := by
    rw [hS1]; exact reshapeObsSet_eq_of_subset (by decide) (by decide)
  have hS3 : reshapeObsSet (reshapeObsSet (reshapeObsSet example61Obs 3) 2) 1 = ex61Obs3 := by
    rw [hS2]; exact reshapeObsSet_eq_of_subset (by decide) (by decide)
  have h14 : Real.sqrt 14 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h421 : Real.sqrt 421 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h3817 : Real.sqrt 3817 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcomp0 : IsMatrixRankOneCompletion (flatMatrix example61Tensor 3)
      (flatObs example61Obs 3) (fun r ↦ (a0Nat61 (ofLex r) : ℝ)) (fun _ ↦ 1 / 6) := by
    have hm := isMatrixRankOneCompletion_flatMatrix_iff.mpr
      ((insertModeTuple_drop_self 3 example61Tuple).symm ▸ isTensorRankOneCompletion_example61)
    refine isMatrixRankOneCompletion_iff.mpr fun ⟨r, j⟩ hrj ↦ ?_
    rw [isMatrixRankOneCompletion_iff.mp hm (r, j) hrj, outerProd_apply, Fin.prod_univ_three,
      a0Nat61_cast]
    change ((1 / Real.sqrt 14) * v61_0 (ofLex r 0)) *
        (Real.sqrt (14 / 421) * v61_1 (ofLex r 1)) *
        (Real.sqrt (421 / 3817) * v61_2 (ofLex r 2)) *
        ((Real.sqrt 3817 / 6) * (1 : ℝ)) =
      v61_0 (ofLex r 0) * v61_1 (ofLex r 1) * v61_2 (ofLex r 2) * (1 / 6)
    rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 14) 421,
      Real.sqrt_div (by positivity : (0 : ℝ) ≤ 421) 3817]
    field_simp [h14, h421, h3817]
  have hext0 : IsRankOneExtractable (flatMatrix example61Tensor 3) (flatObs example61Obs 3) :=
    isRankOneExtractable_of_slice_chain hS1 hcomp0 example61Tensor_ne_zero
      [mk61_3 1 1 0, mk61_3 2 2 4, mk61_3 1 0 4, mk61_3 2 2 0, mk61_3 0 2 1,
       mk61_3 0 1 3, mk61_3 1 1 2, mk61_3 1 0 1, mk61_3 0 2 3]
      (by simp) (by decide) (by decide) (by decide)
  have hx0 : IsStep2Vec example61Tensor example61Obs 3 example61StepVec0 := by
    refine isStep2Vec_smul_of_completion hext0 example61Tensor_ne_zero hcomp0 ?_
    have hsum : ∑ r ∈ obsRows (flatObs example61Obs 3), ((a0Nat61 (ofLex r) : ℝ)) ^ 2 = 3817 := by
      rw [obsRows_flatObs_eq_map hS1, Finset.sum_map]
      exact_mod_cast (by decide : ∑ s ∈ ex61Obs1, a0Nat61 s ^ 2 = 3817)
    rw [hsum, div_pow, one_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hA1_pos : ∀ s ∈ ex61Obs1, 0 < a0Nat61 s := by decide
  have hA1_nz : ∀ s ∈ reshapeObsSet example61Obs 3, reshapeObsTensor example61StepVec0 s ≠ 0 :=
    fun s hs ↦ by
      rw [reshapeObsTensor_of_mem example61StepVec0 hs]; dsimp [example61StepVec0]
      exact mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (hA1_pos s (hS1 ▸ hs)).ne')
  have hs20 : succAbovePred (2 : Fin 3) 0 = 0 := by rw [succAbovePred_def]; decide
  have hs21 : succAbovePred (2 : Fin 3) 1 = 1 := by rw [succAbovePred_def]; decide
  have hdim32 : dropModeDim example61Dim 3 2 = example61Dim 2 :=
    congrArg example61Dim (by rw [succAbovePred_def]; decide)
  have hcomp1 : IsMatrixRankOneCompletion (flatMatrix (reshapeObsTensor example61StepVec0) 2)
      (flatObs (reshapeObsSet example61Obs 3) 2) (fun r ↦ (a1Nat61 (ofLex r) : ℝ))
      (fun j ↦ (1 / Real.sqrt 3817) * v61_2 (Fin.cast hdim32 j)) :=
    isMatrixRankOneCompletion_iff.mpr fun ⟨r, j⟩ hrj ↦ by
      rw [flatMatrix_apply, reshapeObsTensor_of_mem example61StepVec0 (mem_flatObs.mp hrj)]
      dsimp [example61StepVec0]; rw [a0Nat61_cast, a1Nat61_cast]
      have h0 : v61_0 ((modeSplitEquiv (dropModeDim example61Dim 3) 2).symm (ofLex r, j) 0) =
          v61_0 (ofLex r 0) := congrArg v61_0 <| Fin.ext <|
        (fin_eval_congr _ hs20.symm).trans
          (congrArg Fin.val (modeSplitEquiv_symm_succAbovePred _ 2 (ofLex r) j 0))
      have h1 : v61_1 ((modeSplitEquiv (dropModeDim example61Dim 3) 2).symm (ofLex r, j) 1) =
          v61_1 (ofLex r 1) := congrArg v61_1 <| Fin.ext <|
        (fin_eval_congr _ hs21.symm).trans
          (congrArg Fin.val (modeSplitEquiv_symm_succAbovePred _ 2 (ofLex r) j 1))
      have h2 : v61_2 ((modeSplitEquiv (dropModeDim example61Dim 3) 2).symm (ofLex r, j) 2) =
          v61_2 (Fin.cast hdim32 j) :=
        congrArg v61_2 (Fin.ext (congrArg Fin.val (modeSplitEquiv_symm_self _ 2 (ofLex r) j)))
      rw [h0, h1, h2]; ring
  have hext1 : IsRankOneExtractable (flatMatrix (reshapeObsTensor example61StepVec0) 2)
      (flatObs (reshapeObsSet example61Obs 3) 2) :=
    isRankOneExtractable_of_slice_chain hS2 hcomp1 hA1_nz
      [mk61_2 0 1, mk61_2 0 2, mk61_2 1 0, mk61_2 2 2, mk61_2 1 1]
      (by simp) (by decide) (by decide) (by rw [hS1]; decide)
  have hx1 : IsStep2Vec (reshapeObsTensor example61StepVec0) (reshapeObsSet example61Obs 3) 2
      example61StepVec1 := by
    refine isStep2Vec_smul_of_completion hext1 hA1_nz hcomp1 ?_
    have hsum : ∑ r ∈ obsRows (flatObs (reshapeObsSet example61Obs 3) 2),
        ((a1Nat61 (ofLex r) : ℝ)) ^ 2 = 421 := by
      rw [obsRows_flatObs_eq_map hS2, Finset.sum_map]
      exact_mod_cast (by decide : ∑ s ∈ ex61Obs2, a1Nat61 s ^ 2 = 421)
    rw [hsum, div_pow, one_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hA2_pos : ∀ s ∈ ex61Obs2, 0 < a1Nat61 s := by decide
  have hA2_nz : ∀ s ∈ reshapeObsSet (reshapeObsSet example61Obs 3) 2,
      reshapeObsTensor example61StepVec1 s ≠ 0 := fun s hs ↦ by
    rw [reshapeObsTensor_of_mem example61StepVec1 hs]; dsimp [example61StepVec1]
    exact mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (hA2_pos s (hS2 ▸ hs)).ne')
  have hs10 : succAbovePred (1 : Fin 2) 0 = 0 := by rw [succAbovePred_def]; decide
  have hs31 : succAbovePred (3 : Fin 4) 1 = 1 := by rw [succAbovePred_def]; decide
  have hdim321 : dropModeDim (dropModeDim example61Dim 3) 2 1 = example61Dim 1 :=
    congrArg example61Dim ((congrArg (succAbovePred 3) hs21).trans hs31)
  have hcomp2 : IsMatrixRankOneCompletion (flatMatrix (reshapeObsTensor example61StepVec1) 1)
      (flatObs (reshapeObsSet (reshapeObsSet example61Obs 3) 2) 1)
      (fun r ↦ (a2Nat61 (ofLex r) : ℝ))
      (fun j ↦ (1 / Real.sqrt 421) * v61_1 (Fin.cast hdim321 j)) :=
    isMatrixRankOneCompletion_iff.mpr fun ⟨r, j⟩ hrj ↦ by
      rw [flatMatrix_apply, reshapeObsTensor_of_mem example61StepVec1 (mem_flatObs.mp hrj)]
      dsimp [example61StepVec1]; rw [a1Nat61_cast, a2Nat61_cast]
      have h0 : v61_0 ((modeSplitEquiv (dropModeDim (dropModeDim example61Dim 3) 2) 1).symm
          (ofLex r, j) 0) = v61_0 (ofLex r 0) := congrArg v61_0 <| Fin.ext <|
        (fin_eval_congr _ hs10.symm).trans
          (congrArg Fin.val (modeSplitEquiv_symm_succAbovePred _ 1 (ofLex r) j 0))
      have h1 : v61_1 ((modeSplitEquiv (dropModeDim (dropModeDim example61Dim 3) 2) 1).symm
          (ofLex r, j) 1) = v61_1 (Fin.cast hdim321 j) :=
        congrArg v61_1 (Fin.ext (congrArg Fin.val (modeSplitEquiv_symm_self _ 1 (ofLex r) j)))
      rw [h0, h1]; ring
  have hext2 : IsRankOneExtractable (flatMatrix (reshapeObsTensor example61StepVec1) 1)
      (flatObs (reshapeObsSet (reshapeObsSet example61Obs 3) 2) 1) :=
    isRankOneExtractable_of_slice_chain hS3 hcomp2 hA2_nz [mk61_1 1, mk61_1 0, mk61_1 2]
      (by simp) (by decide) (by decide) (by rw [hS2]; decide)
  have hx2 : IsStep2Vec (reshapeObsTensor example61StepVec1)
      (reshapeObsSet (reshapeObsSet example61Obs 3) 2) 1 example61StepVec2 := by
    refine isStep2Vec_smul_of_completion hext2 hA2_nz hcomp2 ?_
    have hsum : ∑ r ∈ obsRows (flatObs (reshapeObsSet (reshapeObsSet example61Obs 3) 2) 1),
        ((a2Nat61 (ofLex r) : ℝ)) ^ 2 = 14 := by
      rw [obsRows_flatObs_eq_map hS3, Finset.sum_map]
      exact_mod_cast (by decide : ∑ s ∈ ex61Obs3, a2Nat61 s ^ 2 = 14)
    rw [hsum, div_pow, one_pow, Real.sq_sqrt (by positivity)]; norm_num
  exact ⟨⟨hext0, hx0⟩, ⟨hext1, hx1⟩, ⟨hext2, hx2⟩⟩

/-- Extractable execution chain along modes `(3, 2, 1)` with unit-norm vectors `example61StepVec0`,
`example61StepVec1`, and `example61StepVec2`, recovering `example61Tuple`. -/
noncomputable def example61Chain :
    AlgChain (fun _ _ B S k ↦ IsRankOneExtractable (flatMatrix B k) (flatObs S k))
      example61Tensor example61Obs := by
  obtain ⟨⟨hext0, hx0⟩, ⟨hext1, hx1⟩, ⟨hext2, hx2⟩⟩ := ex61_steps
  let u2 := fun s ↦ example61Tuple (succAbovePred 3 s)
  let u1 := fun s ↦ u2 (succAbovePred 2 s)
  let u0 := fun s ↦ u1 (succAbovePred 1 s)
  have hs30 : succAbovePred (3 : Fin 4) 0 = 0 := by rw [succAbovePred_def]; decide
  have hs31 : succAbovePred (3 : Fin 4) 1 = 1 := by rw [succAbovePred_def]; decide
  have hs32 : succAbovePred (3 : Fin 4) 2 = 2 := by rw [succAbovePred_def]; decide
  have hs20 : succAbovePred (2 : Fin 3) 0 = 0 := by rw [succAbovePred_def]; decide
  have hs21 : succAbovePred (2 : Fin 3) 1 = 1 := by rw [succAbovePred_def]; decide
  have hs10 : succAbovePred (1 : Fin 2) 0 = 0 := by rw [succAbovePred_def]; decide
  have h14 : Real.sqrt 14 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h421 : Real.sqrt 421 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h3817 : Real.sqrt 3817 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hu0_ord : IsOrderOneCompletion (reshapeObsTensor example61StepVec2)
      (reshapeObsSet (reshapeObsSet (reshapeObsSet example61Obs 3) 2) 1) u0 :=
    isOrderOneCompletion_iff.mpr fun s hs ↦ by
      rw [reshapeObsTensor_of_mem example61StepVec2 hs]
      dsimp [example61StepVec2]; rw [a2Nat61_cast]
      exact (dep_fun_apply_congr example61Tuple
        (show succAbovePred 3 (succAbovePred 2 (succAbovePred 1 0)) = 0 by
          rw [hs10, hs20, hs30]) (x := s 0) (y := ⟨(s 0).1, (s 0).2⟩) rfl).trans rfl
  have hc2 : IsTensorRankOneCompletion (reshapeObsTensor example61StepVec1)
      (reshapeObsSet (reshapeObsSet example61Obs 3) 2) (insertModeTuple 1 u0 (u1 1)) :=
    isTensorRankOneCompletion_iff.mpr fun s hs ↦ by
      rw [insertModeTuple_drop_self, reshapeObsTensor_of_mem example61StepVec1 hs,
        outerProd_apply, Fin.prod_univ_two]
      dsimp [example61StepVec1]; rw [a1Nat61_cast]
      have hu10 : u1 0 (s 0) = (1 / Real.sqrt 14) * v61_0 (s 0) :=
        dep_fun_apply_congr example61Tuple
          (show succAbovePred 3 (succAbovePred 2 0) = 0 by rw [hs20, hs30])
          (y := ⟨(s 0).1, (s 0).2⟩) rfl
      have hu11 : u1 1 (s 1) = Real.sqrt (14 / 421) * v61_1 (s 1) :=
        dep_fun_apply_congr example61Tuple
          (show succAbovePred 3 (succAbovePred 2 1) = 1 by rw [hs21, hs31])
          (y := ⟨(s 1).1, (s 1).2⟩) rfl
      rw [hu10, hu11]
      rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 14) 421]; field_simp [h14, h421]
  let c_b := AlgChain.base (P := fun _ _ B S k ↦ IsRankOneExtractable (flatMatrix B k)
      (flatObs S k)) 1 hext2 example61StepVec2 hx2 u0 hu0_ord (u1 1)
    (isTensorModeLSMinimizer_of_completion hc2)
  have hc1 : IsTensorRankOneCompletion (reshapeObsTensor example61StepVec0)
      (reshapeObsSet example61Obs 3) (insertModeTuple 2 c_b.output (u2 2)) :=
    isTensorRankOneCompletion_iff.mpr fun s hs ↦ by
      rw [AlgChain.output_base, insertModeTuple_drop_self 1 u1, insertModeTuple_drop_self 2 u2,
        reshapeObsTensor_of_mem example61StepVec0 hs, outerProd_apply, Fin.prod_univ_three]
      dsimp [example61StepVec0]; rw [a0Nat61_cast]
      have hu20 : u2 0 (s 0) = (1 / Real.sqrt 14) * v61_0 (s 0) :=
        dep_fun_apply_congr example61Tuple hs30 (y := ⟨(s 0).1, (s 0).2⟩) rfl
      have hu21 : u2 1 (s 1) = Real.sqrt (14 / 421) * v61_1 (s 1) :=
        dep_fun_apply_congr example61Tuple hs31 (y := ⟨(s 1).1, (s 1).2⟩) rfl
      have hu22 : u2 2 (s 2) = Real.sqrt (421 / 3817) * v61_2 (s 2) :=
        dep_fun_apply_congr example61Tuple hs32 (y := ⟨(s 2).1, (s 2).2⟩) rfl
      rw [hu20, hu21, hu22]
      rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 14) 421,
        Real.sqrt_div (by positivity : (0 : ℝ) ≤ 421) 3817]; field_simp [h14, h421, h3817]
  let c_1 := AlgChain.step 2 hext1 example61StepVec1 hx1 c_b (u2 2)
    (isTensorModeLSMinimizer_of_completion hc1)
  have hc0 : IsTensorRankOneCompletion example61Tensor example61Obs
      (insertModeTuple 3 c_1.output (example61Tuple 3)) := by
    rw [AlgChain.output_step, AlgChain.output_base, insertModeTuple_drop_self 1 u1,
      insertModeTuple_drop_self 2 u2, insertModeTuple_drop_self 3 example61Tuple]
    exact isTensorRankOneCompletion_example61
  exact AlgChain.step 3 hext0 example61StepVec0 hx0 c_1 (example61Tuple 3)
    (isTensorModeLSMinimizer_of_completion hc0)

theorem example61Chain_extractable_and_output :
    example61Chain.AllStepsExtractable ∧ example61Chain.output = example61Tuple ∧
      IsStep2Vec example61Tensor example61Obs 3 example61StepVec0 ∧
      IsStep2Vec (reshapeObsTensor example61StepVec0) (reshapeObsSet example61Obs 3) 2
        example61StepVec1 ∧
      IsStep2Vec (reshapeObsTensor example61StepVec1)
        (reshapeObsSet (reshapeObsSet example61Obs 3) 2) 1 example61StepVec2 := by
  obtain ⟨⟨hext0, hx0⟩, ⟨hext1, hx1⟩, ⟨hext2, hx2⟩⟩ := ex61_steps
  refine ⟨?_, ?_, hx0, hx1, hx2⟩
  · dsimp [example61Chain]
    rw [AlgChain.allStepsExtractable_step, AlgChain.allStepsExtractable_step,
      AlgChain.allStepsExtractable_base]
    exact ⟨hext0, hext1, hext2⟩
  · dsimp [example61Chain]
    rw [AlgChain.output_step, AlgChain.output_step, AlgChain.output_base,
      insertModeTuple_drop_self 1 (fun t ↦ example61Tuple (succAbovePred 3 (succAbovePred 2 t))),
      insertModeTuple_drop_self 2 (fun t ↦ example61Tuple (succAbovePred 3 t)),
      insertModeTuple_drop_self 3 example61Tuple]

theorem isRankOneDeterminable_example61 : IsRankOneDeterminable example61Tensor example61Obs :=
  isRankOneDeterminable_of_allStepsExtractable example61Chain
    example61Chain_extractable_and_output.1

theorem hasUniqueTensorRankOneCompletion_example61 :
    HasUniqueTensorRankOneCompletion example61Tensor example61Obs :=
  hasUniqueTensorRankOneCompletion_of_isRankOneDeterminable isModeFull_example61Obs
    example61Tensor_ne_zero isRankOneDeterminable_example61
    (isTensorRankOneCompletable_iff.mpr ⟨example61Tuple, isTensorRankOneCompletion_example61⟩)

end Example61

end Papers.arxiv_2604_23104
