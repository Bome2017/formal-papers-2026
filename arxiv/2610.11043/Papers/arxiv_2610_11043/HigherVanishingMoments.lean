module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deguang Han, Shankhadeep Mondal, Kai Liu,
   Omar Nour, "Vanishing Moment Dilations and Applications to Balanced and Graph Frames",
   arXiv:2610.11043, https://arxiv.org/abs/2610.11043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11043.DualFrames
public import Papers.arxiv_2610_11043.TotalNonsingularity
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Higher-Order Frame Vanishing Moments

Formalization of Section 4 (prior to Subsection 4.1) of `arXiv:2610.11043`, developing polynomial
moment vectors `v_r = (1^r, 2^r, ..., N^r)^t`, `k`-vanishing moments for finite frames, the
`k`-dimensional moment subspace `P_k`, existence and redundancy bounds for dual frames with
`k`-vanishing moments, polynomial and Vandermonde-kernel factorization characterizations, moment
analysis operator range inclusions, and the concrete 4-vector example in `ℝ²`.

## Main declarations

* `momentVec`, `momentVec_def`, `momentVec_apply`, `linearIndependent_momentVec`:
  `1`-based polynomial moment vectors in `EuclideanSpace 𝕜 (Fin N)` and their linear independence
  for `k ≤ N`.
* `HasKVanishingMoments`, `hasKVanishingMoments_def`, `hasKVanishingMoments_iff`,
  `hasKVanishingMoments_zero`, `HasKVanishingMoments.mono`, `hasKVanishingMoments_one_iff`,
  `hasKVanishingMoments_iff_hasVanishingAMoment_vandermondeRect`,
  `hasKVanishingMoments_real_iff_hasVanishingAMoment_vandermondeRect`,
  `hasKVanishingMoments_iff_synthesisMap`: `k`-vanishing moments and Vandermonde equivalence.
* `momentSpan`, `momentSpan_def`, `momentVec_mem_momentSpan`, `momentSpan_zero`,
  `momentSpan_mono`, `finrank_momentSpan`: the `k`-th moment subspace `P_k` of dimension `k`.
* `exists_isDualFrame_hasKVanishingMoments_iff`,
  `le_sub_finrank_of_exists_isDualFrame_hasKVanishingMoments`,
  `exists_isDualFrame_hasKVanishingMoments_and_le`: Proposition 4.1 characterizing dual frames with
  `k`-vanishing moments via `P_k ⊓ range Θ_F = ⊥` and bounding `k ≤ N - dim E`.
* `hasKVanishingMoments_iff_momentSpan_le_ker`: Remark 4.2 (`P_k ≤ ker Θ_F^*`).
* `hasKVanishingMoments_iff_forall_polynomial_degree_lt`,
  `hasKVanishingMoments_iff_forall_polynomial_natDegree_lt`: Proposition 4.3 characterizing
  `k`-vanishing moments by polynomial cancellation for `deg p < k`.
* `hasKVanishingMoments_iff_exists_factorization`: Proposition 4.4 factoring `F` through an
  `(N - k)`-element frame `H` and full-column-rank matrix `B` with `V_kᴴ * B = 0`.
* `analysisMap_momentFamily_eq_comp`, `range_analysisMap_momentFamily_le`: Proposition 4.5 showing
  `range Θ_U ≤ range Θ_V`.
* `example46Frame`, `example46Dual`, `isFrame_example46Frame`, `isDualFrame_example46`,
  `hasKVanishingMoments_two_example46Dual`, `not_hasKVanishingMoments_one_example46Frame`:
  Example 4.6 exhibiting a frame without `1`-vanishing moment admitting a dual with `2`-vanishing
  moments.

## Source correspondence

Corresponds to `main.tex` Section 4 (lines 1364–1560):
* Lines 1367–1371: `momentVec`, `HasKVanishingMoments`, `momentSpan`, `finrank_momentSpan`.
* Lines 1375–1411 (Proposition 4.1): `exists_isDualFrame_hasKVanishingMoments_iff`,
  `le_sub_finrank_of_exists_isDualFrame_hasKVanishingMoments`,
  `exists_isDualFrame_hasKVanishingMoments_and_le`.
* Lines 1414–1416 (Remark 4.2): `hasKVanishingMoments_iff_momentSpan_le_ker`.
* Lines 1419–1436 (Proposition 4.3): `hasKVanishingMoments_iff_forall_polynomial_degree_lt`,
  `hasKVanishingMoments_iff_forall_polynomial_natDegree_lt`.
* Lines 1439–1484 (Proposition 4.4): `hasKVanishingMoments_iff_exists_factorization`.
* Lines 1490–1525 (Proposition 4.5): `range_analysisMap_momentFamily_le`.
* Lines 1527–1560 (Example 4.6): `example46Frame`, `example46Dual`, `isDualFrame_example46`,
  `hasKVanishingMoments_two_example46Dual`, `not_hasKVanishingMoments_one_example46Frame`.

## Formalization Notes

* In `main.tex` lines 1440–1444 (Proposition 4.4), the ambient finite-dimensional Hilbert space is
  written $\mathcal H_n$ in the hypothesis and $\mathcal H_d$ in the conclusion; both denote the
  same ambient Hilbert space `E`.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_11043

open Module (finrank)
open FiniteFrame Matrix Polynomial
open scoped InnerProductSpace InnerProduct Matrix

/-! ### Moment Vectors and `k`-Vanishing Moments -/

section MomentVectors

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The `r`-th `1`-based polynomial moment vector `v_r = (1^r, 2^r, ..., N^r)^t` in
`EuclideanSpace 𝕜 (Fin N)`. -/
def momentVec (N r : ℕ) : EuclideanSpace 𝕜 (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ ((i.1 + 1 : ℕ) : 𝕜) ^ r)

/-- Definitional equation for `momentVec`. -/
theorem momentVec_def (N r : ℕ) :
    momentVec 𝕜 N r = WithLp.toLp 2 (fun i : Fin N ↦ ((i.1 + 1 : ℕ) : 𝕜) ^ r) := by
  unfold momentVec
  rfl

/-- Coordinate evaluation of `momentVec`. -/
@[simp, grind =]
theorem momentVec_apply (N r : ℕ) (i : Fin N) :
    momentVec 𝕜 N r i = ((i.1 + 1 : ℕ) : 𝕜) ^ r := by
  unfold momentVec
  rfl

/-- The `k`-th moment subspace `P_k = span {v_0, ..., v_{k-1}} ≤ EuclideanSpace 𝕜 (Fin N)`. -/
def momentSpan (N k : ℕ) : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N)) :=
  Submodule.span 𝕜 (Set.range fun r : Fin k ↦ momentVec 𝕜 N r.1)

/-- Definitional equation for `momentSpan`. -/
theorem momentSpan_def (N k : ℕ) :
    momentSpan 𝕜 N k = Submodule.span 𝕜 (Set.range fun r : Fin k ↦ momentVec 𝕜 N r.1) := by
  unfold momentSpan
  rfl

end MomentVectors

section MomentSpanProperties

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Every moment vector `momentVec 𝕜 N r` with `r < k` lies in `momentSpan 𝕜 N k`. -/
theorem momentVec_mem_momentSpan {N k r : ℕ} (hr : r < k) :
    momentVec 𝕜 N r ∈ momentSpan 𝕜 N k := by
  rw [momentSpan_def]
  exact Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩

/-- The `0`-th moment subspace is trivial (`⊥`). -/
@[simp]
theorem momentSpan_zero (N : ℕ) : momentSpan 𝕜 N 0 = ⊥ := by
  rw [momentSpan_def]
  simp

/-- Monotonicity of `momentSpan 𝕜 N k` in `k`. -/
theorem momentSpan_mono {N k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    momentSpan 𝕜 N k₁ ≤ momentSpan 𝕜 N k₂ := by
  rw [momentSpan_def, momentSpan_def, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  exact momentVec_mem_momentSpan (lt_of_lt_of_le r.2 hk)

end MomentSpanProperties

section VanishingMomentsDef

variable (𝕜 : Type*) [Semiring 𝕜]

/-- A finite family `F : Fin N → E` has `k`-vanishing moments over `𝕜` if
`∑ i : Fin N, ((i.1 + 1 : ℕ) : 𝕜) ^ r • F i = 0` for all `r < k`. -/
def HasKVanishingMoments {N : ℕ} {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
    (k : ℕ) (F : Fin N → E) : Prop :=
  ∀ r : ℕ, r < k → ∑ i : Fin N, ((i.1 + 1 : ℕ) : 𝕜) ^ r • F i = 0

/-- Definitional equation for `HasKVanishingMoments`. -/
theorem hasKVanishingMoments_def {N : ℕ} {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
    (k : ℕ) (F : Fin N → E) :
    HasKVanishingMoments 𝕜 k F =
      (∀ r : ℕ, r < k → ∑ i : Fin N, ((i.1 + 1 : ℕ) : 𝕜) ^ r • F i = 0) := by
  unfold HasKVanishingMoments
  rfl

/-- Characterization of `HasKVanishingMoments`. -/
@[simp, grind =]
theorem hasKVanishingMoments_iff {N k : ℕ} {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
    {F : Fin N → E} :
    HasKVanishingMoments 𝕜 k F ↔
      ∀ r : ℕ, r < k → ∑ i : Fin N, ((i.1 + 1 : ℕ) : 𝕜) ^ r • F i = 0 := by
  rw [hasKVanishingMoments_def]

/-- Every family trivially has `0`-vanishing moments. -/
theorem hasKVanishingMoments_zero {N : ℕ} {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
    (F : Fin N → E) : HasKVanishingMoments 𝕜 0 F := by
  rw [hasKVanishingMoments_iff]
  exact fun _ hr ↦ absurd hr (Nat.not_lt_zero _)

/-- Monotonicity of `HasKVanishingMoments` in the order `k`. -/
theorem HasKVanishingMoments.mono {N k₁ k₂ : ℕ} {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
    {F : Fin N → E} (h : HasKVanishingMoments 𝕜 k₂ F) (hk : k₁ ≤ k₂) :
    HasKVanishingMoments 𝕜 k₁ F := by
  rw [hasKVanishingMoments_iff] at h ⊢
  exact fun r hr ↦ h r (lt_of_lt_of_le hr hk)

/-- Having `1`-vanishing moment is equivalent to the balanced sum condition `∑ i, F i = 0`. -/
theorem hasKVanishingMoments_one_iff {N : ℕ} {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
    (F : Fin N → E) :
    HasKVanishingMoments 𝕜 1 F ↔ ∑ i : Fin N, F i = 0 := by
  simp only [hasKVanishingMoments_iff, Nat.lt_one_iff]
  exact ⟨fun h ↦ by simpa using h 0 rfl, fun h r hr ↦ by subst hr; simpa using h⟩

end VanishingMomentsDef

section VandermondeBridges

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma algebraMap_oneBasedNodes_eq (N : ℕ) (i : Fin N) :
    algebraMap ℝ 𝕜 (oneBasedNodes N i) = ((i.1 + 1 : ℕ) : 𝕜) := by
  simp [oneBasedNodes_apply, Nat.cast_add]

/-- `k`-vanishing moments coincide with vanishing `A`-moments for the `k × N` rectangular
Vandermonde matrix on `1`-based nodes `1, ..., N`. -/
theorem hasKVanishingMoments_iff_hasVanishingAMoment_vandermondeRect {N k : ℕ} (F : Fin N → E) :
    HasKVanishingMoments 𝕜 k F ↔
      HasVanishingAMoment 𝕜 ((vandermondeRect k (oneBasedNodes N)).map (algebraMap ℝ 𝕜)) F := by
  rw [hasKVanishingMoments_iff, hasVanishingAMoment_iff]
  have hentry : ∀ (r : Fin k) (i : Fin N),
      ((vandermondeRect k (oneBasedNodes N)).map (algebraMap ℝ 𝕜)) r i =
        ((i.1 + 1 : ℕ) : 𝕜) ^ r.1 := by
    intro r i
    rw [Matrix.map_apply, vandermondeRect_apply, map_pow, algebraMap_oneBasedNodes_eq]
  simp_rw [hentry]
  exact ⟨fun h r ↦ h r.1 r.2, fun h r hr ↦ h ⟨r, hr⟩⟩

/-- Real specialization of `hasKVanishingMoments_iff_hasVanishingAMoment_vandermondeRect`. -/
theorem hasKVanishingMoments_real_iff_hasVanishingAMoment_vandermondeRect {N k : ℕ}
    (F : Fin N → EuclideanSpace ℝ (Fin 2)) :
    HasKVanishingMoments ℝ k F ↔ HasVanishingAMoment ℝ (vandermondeRect k (oneBasedNodes N)) F := by
  have hmap : (vandermondeRect k (oneBasedNodes N)).map (algebraMap ℝ ℝ) =
      vandermondeRect k (oneBasedNodes N) := by
    ext i j
    simp
  rw [hasKVanishingMoments_iff_hasVanishingAMoment_vandermondeRect, hmap]

/-- Synthesis-operator characterization of `HasKVanishingMoments`: `F` has `k`-vanishing moments
iff `TauCeti.synthesisMap 𝕜 F (momentVec 𝕜 N r) = 0` for all `r < k`. -/
theorem hasKVanishingMoments_iff_synthesisMap {N k : ℕ} (F : Fin N → E) :
    HasKVanishingMoments 𝕜 k F ↔
      ∀ r : ℕ, r < k → TauCeti.synthesisMap 𝕜 F (momentVec 𝕜 N r) = 0 := by
  simp only [hasKVanishingMoments_iff, TauCeti.synthesisMap_apply, momentVec_apply]

end VandermondeBridges

section LinearIndependenceMoment

private lemma linearIndependent_vandermonde_oneBased_cols (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    (k : ℕ) :
    LinearIndependent 𝕜
      (Matrix.vandermonde (fun a : Fin k ↦ ((a.1 + 1 : ℕ) : 𝕜))).col := by
  have hnodes_inj : Function.Injective (fun a : Fin k ↦ ((a.1 + 1 : ℕ) : 𝕜)) := fun a b hab ↦
    Fin.ext (Nat.succ.inj (Nat.cast_injective hab))
  have hdet : (Matrix.vandermonde (fun a : Fin k ↦ ((a.1 + 1 : ℕ) : 𝕜))).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr fun heq ↦ ne_of_gt hj (hnodes_inj heq)
  exact Matrix.linearIndependent_cols_of_det_ne_zero hdet

variable (𝕜 : Type*) [RCLike 𝕜]

/-- When `k ≤ N`, the first `k` moment vectors `v_0, ..., v_{k-1}` in `EuclideanSpace 𝕜 (Fin N)`
are linearly independent over `𝕜`. -/
theorem linearIndependent_momentVec {N k : ℕ} (hk : k ≤ N) :
    LinearIndependent 𝕜 (fun r : Fin k ↦ momentVec 𝕜 N r.1) := by
  have hli_cols := linearIndependent_vandermonde_oneBased_cols 𝕜 k
  rw [Fintype.linearIndependent_iff] at hli_cols ⊢
  intro c hc
  refine hli_cols c (funext fun a ↦ ?_)
  have ha := congrArg (fun v : EuclideanSpace 𝕜 (Fin N) ↦ v (Fin.castLE hk a)) hc
  simp only [PiLp.zero_apply] at ha
  simpa [Matrix.vandermonde_apply, momentVec_apply, Fin.val_castLE, mul_comm] using ha

/-- When `k ≤ N`, the `k`-th moment subspace `momentSpan 𝕜 N k` has dimension `k`. -/
theorem finrank_momentSpan {N k : ℕ} (hk : k ≤ N) :
    finrank 𝕜 (momentSpan 𝕜 N k) = k := by
  rw [momentSpan_def, finrank_span_eq_card (linearIndependent_momentVec 𝕜 hk), Fintype.card_fin]

end LinearIndependenceMoment

/-! ### Proposition 4.1, Remark 4.2, and Proposition 4.3 -/

section DualAndPolynomial

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Remark 4.2**: `F` has `k`-vanishing moments if and only if
`momentSpan 𝕜 N k ≤ LinearMap.ker (TauCeti.synthesisMap 𝕜 F)`. -/
theorem hasKVanishingMoments_iff_momentSpan_le_ker {N k : ℕ} (F : Fin N → E) :
    HasKVanishingMoments 𝕜 k F ↔
      momentSpan 𝕜 N k ≤ LinearMap.ker (TauCeti.synthesisMap 𝕜 F) := by
  rw [hasKVanishingMoments_iff_synthesisMap, momentSpan_def, Submodule.span_le]
  refine ⟨?_, fun h r hr ↦ h ⟨⟨r, hr⟩, rfl⟩⟩
  rintro h _ ⟨r, rfl⟩
  exact h r.1 r.2

/-- **Proposition 4.1 (existence equivalence)**: a frame `F : Fin N → E` admits a dual frame `G`
with `k`-vanishing moments if and only if
`momentSpan 𝕜 N k ⊓ LinearMap.range (TauCeti.analysisMap 𝕜 F) = ⊥`. -/
theorem exists_isDualFrame_hasKVanishingMoments_iff {N : ℕ}
    {F : Fin N → E} (hF : IsFrame 𝕜 F) (k : ℕ) :
    (∃ G : Fin N → E, IsDualFrame 𝕜 F G ∧ HasKVanishingMoments 𝕜 k G) ↔
      momentSpan 𝕜 N k ⊓ LinearMap.range (TauCeti.analysisMap 𝕜 F) = ⊥ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨G, hG, hkG⟩
    have hle : momentSpan 𝕜 N k ≤ LinearMap.ker (TauCeti.synthesisMap 𝕜 G) :=
      (hasKVanishingMoments_iff_momentSpan_le_ker G).mp hkG
    rw [Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨hyP, x, rfl⟩ := Submodule.mem_inf.mp hy
    have hker : TauCeti.synthesisMap 𝕜 G (TauCeti.analysisMap 𝕜 F x) = 0 := hle hyP
    have hx : x = 0 := by
      have hid := LinearMap.congr_fun hG.synthesis_comp_analysis_eq_id x
      simpa [LinearMap.comp_apply, hker] using hid.symm
    rw [hx, map_zero]
  · intro hinf
    set P := momentSpan 𝕜 N k
    set R := LinearMap.range (TauCeti.analysisMap 𝕜 F)
    have hdisjPR : Disjoint P R := disjoint_iff.mpr hinf
    obtain ⟨Z, hZ⟩ := Submodule.exists_isCompl (P ⊔ R)
    set Y := P ⊔ Z
    have hRY : IsCompl R Y := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        intro x hxR hxY
        obtain ⟨p, hp, z, hz, rfl⟩ := Submodule.mem_sup.mp hxY
        have hzPR : z ∈ P ⊔ R := by
          have hsub : (p + z) - p ∈ P ⊔ R :=
            Submodule.sub_mem _ (Submodule.mem_sup_right hxR) (Submodule.mem_sup_left hp)
          simpa using hsub
        have hz0 : z = 0 := (Submodule.disjoint_def.mp hZ.disjoint) z hzPR hz
        rw [hz0, add_zero] at hxR ⊢
        exact (Submodule.disjoint_def.mp hdisjPR) p hp hxR
      · rw [codisjoint_iff]
        calc R ⊔ (P ⊔ Z) = (P ⊔ R) ⊔ Z := by ac_rfl
          _ = ⊤ := hZ.codisjoint.eq_top
    let qMap : R →ₗ[𝕜] (EuclideanSpace 𝕜 (Fin N) ⧸ Y) := Y.mkQ ∘ₗ R.subtype
    have hq_inj : Function.Injective qMap := by
      rw [injective_iff_map_eq_zero]
      intro r hr
      have hrY : (r : EuclideanSpace 𝕜 (Fin N)) ∈ Y := (Submodule.Quotient.mk_eq_zero Y).mp hr
      exact Subtype.ext ((Submodule.disjoint_def.mp hRY.disjoint) r r.2 hrY)
    have hq_surj : Function.Surjective qMap := by
      intro q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Y q
      have hx_sup : x ∈ R ⊔ Y := by
        rw [hRY.codisjoint.eq_top]
        trivial
      obtain ⟨r, hr, y, hy, rfl⟩ := Submodule.mem_sup.mp hx_sup
      refine ⟨⟨r, hr⟩, ?_⟩
      change Y.mkQ r = Y.mkQ (r + y)
      rw [map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero Y).mpr hy, add_zero]
    let eQ : R ≃ₗ[𝕜] (EuclideanSpace 𝕜 (Fin N) ⧸ Y) :=
      LinearEquiv.ofBijective qMap ⟨hq_inj, hq_surj⟩
    have hinjR : Function.Injective (TauCeti.analysisMap 𝕜 F).rangeRestrict := fun x y hxy ↦
      IsFrame.injective_analysisMap hF (congrArg Subtype.val hxy)
    have hsurjR : Function.Surjective (TauCeti.analysisMap 𝕜 F).rangeRestrict := by
      rintro ⟨y, x, rfl⟩
      exact ⟨x, rfl⟩
    let eR : E ≃ₗ[𝕜] R :=
      LinearEquiv.ofBijective (TauCeti.analysisMap 𝕜 F).rangeRestrict ⟨hinjR, hsurjR⟩
    let T : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] E :=
      eR.symm.toLinearMap ∘ₗ eQ.symm.toLinearMap ∘ₗ Y.mkQ
    let G : Fin N → E := fun i ↦ T (EuclideanSpace.single i (1 : 𝕜))
    have hsynG : TauCeti.synthesisMap 𝕜 G = T := by
      ext a
      have ha : a = ∑ i : Fin N, a i • EuclideanSpace.single i (1 : 𝕜) := by
        ext j
        simp [Pi.single_apply]
      conv_rhs => rw [ha, map_sum]
      simp [TauCeti.synthesisMap_apply, G]
    have hcomp : TauCeti.synthesisMap 𝕜 G ∘ₗ TauCeti.analysisMap 𝕜 F = LinearMap.id := by
      ext x
      rw [hsynG, LinearMap.comp_apply, LinearMap.id_apply]
      change eR.symm (eQ.symm (Y.mkQ (TauCeti.analysisMap 𝕜 F x))) = x
      have hq_val : eQ ⟨TauCeti.analysisMap 𝕜 F x, ⟨x, rfl⟩⟩ =
          Y.mkQ (TauCeti.analysisMap 𝕜 F x) := rfl
      rw [← hq_val, eQ.symm_apply_apply]
      exact eR.symm_apply_eq.mpr rfl
    refine ⟨G, isDualFrame_iff_synthesis_comp_analysis.mpr hcomp, ?_⟩
    rw [hasKVanishingMoments_iff_momentSpan_le_ker, hsynG]
    intro v hv
    rw [LinearMap.mem_ker]
    change eR.symm (eQ.symm (Y.mkQ v)) = 0
    have hvY : v ∈ Y := Submodule.mem_sup_left hv
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Y).mpr hvY, map_zero, map_zero]

/-- **Proposition 4.1 (redundancy bound)**: if `k ≤ N` and a frame `F : Fin N → E` admits a dual
frame with `k`-vanishing moments, then `k ≤ N - finrank 𝕜 E`. -/
theorem le_sub_finrank_of_exists_isDualFrame_hasKVanishingMoments [FiniteDimensional 𝕜 E]
    {N k : ℕ} (hk : k ≤ N) {F : Fin N → E} (hF : IsFrame 𝕜 F)
    (hex : ∃ G : Fin N → E, IsDualFrame 𝕜 F G ∧ HasKVanishingMoments 𝕜 k G) :
    k ≤ N - finrank 𝕜 E := by
  have hinf : momentSpan 𝕜 N k ⊓ LinearMap.range (TauCeti.analysisMap 𝕜 F) = ⊥ :=
    (exists_isDualFrame_hasKVanishingMoments_iff hF k).mp hex
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (momentSpan 𝕜 N k) (LinearMap.range (TauCeti.analysisMap 𝕜 F))
  rw [hinf, finrank_bot, add_zero, finrank_momentSpan 𝕜 hk,
    IsFrame.finrank_range_analysisMap hF] at hdim
  have hleN :
      finrank 𝕜 ↥(momentSpan 𝕜 N k ⊔ LinearMap.range (TauCeti.analysisMap 𝕜 F)) ≤ N := by
    have htop := LinearMap.finrank_le_finrank_of_injective
      (Submodule.injective_subtype (momentSpan 𝕜 N k ⊔ LinearMap.range (TauCeti.analysisMap 𝕜 F)))
    simpa [finrank_euclideanSpace] using htop
  omega

/-- **Proposition 4.1**: combined characterization and redundancy bound for `1 ≤ k ≤ N`. -/
theorem exists_isDualFrame_hasKVanishingMoments_and_le [FiniteDimensional 𝕜 E]
    {N k : ℕ} (_hk1 : 1 ≤ k) (hkN : k ≤ N) {F : Fin N → E} (hF : IsFrame 𝕜 F) :
    ((∃ G : Fin N → E, IsDualFrame 𝕜 F G ∧ HasKVanishingMoments 𝕜 k G) ↔
        momentSpan 𝕜 N k ⊓ LinearMap.range (TauCeti.analysisMap 𝕜 F) = ⊥) ∧
      ((∃ G : Fin N → E, IsDualFrame 𝕜 F G ∧ HasKVanishingMoments 𝕜 k G) →
        k ≤ N - finrank 𝕜 E) :=
  ⟨exists_isDualFrame_hasKVanishingMoments_iff hF k,
    le_sub_finrank_of_exists_isDualFrame_hasKVanishingMoments hkN hF⟩

end DualAndPolynomial

section PolynomialCharacterization

variable {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]

private lemma eq_sum_range_of_degree_lt_nat {p : 𝕜[X]} {k : ℕ}
    (hp : p.degree < (k : WithBot ℕ)) :
    p = ∑ r ∈ Finset.range k, Polynomial.monomial r (p.coeff r) := by
  by_cases hp0 : p = 0
  · subst hp0
    simp
  · rw [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt] at hp
    exact p.as_sum_range' k hp

/-- **Proposition 4.3 (degree form)**: `F` has `k`-vanishing moments if and only if
`∑ i, p.eval (i + 1) • F i = 0` for every polynomial `p` of degree `< k`. -/
theorem hasKVanishingMoments_iff_forall_polynomial_degree_lt {N k : ℕ} (F : Fin N → E) :
    HasKVanishingMoments 𝕜 k F ↔
      ∀ p : 𝕜[X], p.degree < (k : WithBot ℕ) →
        ∑ i : Fin N, p.eval ((i.1 + 1 : ℕ) : 𝕜) • F i = 0 := by
  refine ⟨fun hF p hp ↦ ?_, fun hp r hr ↦ ?_⟩
  · have hsum_p := eq_sum_range_of_degree_lt_nat hp
    have heval : ∀ i : Fin N, p.eval ((i.1 + 1 : ℕ) : 𝕜) =
        ∑ r ∈ Finset.range k, p.coeff r * ((i.1 + 1 : ℕ) : 𝕜) ^ r := by
      intro i
      conv_lhs => rw [hsum_p]
      rw [Polynomial.eval, Polynomial.eval₂_finsetSum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Polynomial.eval, Polynomial.eval_monomial]
    simp_rw [heval, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    calc ∑ i : Fin N, (p.coeff r * ((i.1 + 1 : ℕ) : 𝕜) ^ r) • F i
        = p.coeff r • ∑ i : Fin N, ((i.1 + 1 : ℕ) : 𝕜) ^ r • F i := by
          simp_rw [mul_smul, Finset.smul_sum]
      _ = 0 := by rw [hF r hr, smul_zero]
  · have hdeg : ((Polynomial.X : 𝕜[X]) ^ r).degree < (k : WithBot ℕ) := by
      calc ((Polynomial.X : 𝕜[X]) ^ r).degree ≤ (r : WithBot ℕ) := Polynomial.degree_X_pow_le r
        _ < (k : WithBot ℕ) := Nat.cast_lt.mpr hr
    have heval_pow : ∀ i : Fin N,
        ((Polynomial.X : 𝕜[X]) ^ r).eval ((i.1 + 1 : ℕ) : 𝕜) = ((i.1 + 1 : ℕ) : 𝕜) ^ r :=
      fun _ ↦ Polynomial.eval_X_pow r
    have hpr := hp ((Polynomial.X : 𝕜[X]) ^ r) hdeg
    simpa only [heval_pow] using hpr

/-- **Proposition 4.3 (`natDegree` form)**: for `1 ≤ k`, `F` has `k`-vanishing moments if and
only if `∑ i, p.eval (i + 1) • F i = 0` for every polynomial `p` with `p.natDegree < k`. -/
theorem hasKVanishingMoments_iff_forall_polynomial_natDegree_lt {N k : ℕ} (hk : 1 ≤ k)
    (F : Fin N → E) :
    HasKVanishingMoments 𝕜 k F ↔
      ∀ p : 𝕜[X], p.natDegree < k →
        ∑ i : Fin N, p.eval ((i.1 + 1 : ℕ) : 𝕜) • F i = 0 := by
  rw [hasKVanishingMoments_iff_forall_polynomial_degree_lt]
  refine forall_congr' fun p ↦ imp_congr_left ?_
  by_cases hp0 : p = 0
  · subst hp0
    simp only [Polynomial.degree_zero, Polynomial.natDegree_zero]
    exact ⟨fun _ ↦ hk, fun _ ↦ WithBot.bot_lt_coe k⟩
  · rw [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt]

end PolynomialCharacterization

/-! ### Proposition 4.4 and Proposition 4.5 -/

section FactorizationAndMomentRange

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma vandermonde_transpose_conjTranspose_mul_eq_zero_iff {N k : ℕ}
    (B : Matrix (Fin N) (Fin (N - k)) 𝕜) :
    (((vandermondeRect k (oneBasedNodes N)).map (algebraMap ℝ 𝕜))ᵀ)ᴴ * B = 0 ↔
      ∀ (r : Fin k) (j : Fin (N - k)),
        ⟪momentVec 𝕜 N r.1, WithLp.toLp 2 (B.col j)⟫_𝕜 = 0 := by
  rw [← Matrix.ext_iff]
  refine ⟨fun h r j ↦ ?_, fun h r j ↦ ?_⟩
  · have hrj := h r j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.map_apply, vandermondeRect_apply, algebraMap_oneBasedNodes_eq,
      PiLp.inner_apply, RCLike.inner_apply, momentVec_apply, mul_comm] using hrj
  · have hrj := h r j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.map_apply, vandermondeRect_apply, algebraMap_oneBasedNodes_eq,
      PiLp.inner_apply, RCLike.inner_apply, momentVec_apply, mul_comm] using hrj

private lemma synthesisMap_eq_comp_toEuclideanLin_conjTranspose_iff {N m : ℕ}
    (F : Fin N → E) (H : Fin m → E) (B : Matrix (Fin N) (Fin m) 𝕜) :
    TauCeti.synthesisMap 𝕜 F = TauCeti.synthesisMap 𝕜 H ∘ₗ Matrix.toEuclideanLin Bᴴ ↔
      ∀ i : Fin N, F i = ∑ j : Fin m, star (B i j) • H j := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hi := LinearMap.congr_fun h (EuclideanSpace.single i (1 : 𝕜))
    have hmul : Matrix.toEuclideanLin Bᴴ (EuclideanSpace.single i (1 : 𝕜)) =
        WithLp.toLp 2 (fun j : Fin m ↦ star (B i j)) := by
      ext j
      simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply]
    rw [LinearMap.comp_apply, TauCeti.synthesisMap_single, one_smul, hmul,
      TauCeti.synthesisMap_apply] at hi
    exact hi
  · ext a
    have ha : a = ∑ i : Fin N, a i • EuclideanSpace.single i (1 : 𝕜) := by
      ext l
      simp [Pi.single_apply]
    conv_lhs => rw [ha, map_sum]
    conv_rhs => rw [ha, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : Matrix.toEuclideanLin Bᴴ (EuclideanSpace.single i (1 : 𝕜)) =
        WithLp.toLp 2 (fun j : Fin m ↦ star (B i j)) := by
      ext j
      simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply]
    simp [hmul, TauCeti.synthesisMap_apply, h i]

/-- **Proposition 4.4**: for `k ≤ N` and `V_k = ((vandermondeRect k (oneBasedNodes N)).map
(algebraMap ℝ 𝕜))ᵀ`, a frame `F : Fin N → E` has `k`-vanishing moments if and only if there exist
`B : Matrix (Fin N) (Fin (N - k)) 𝕜` of rank `N - k` with `V_kᴴ * B = 0` and a frame
`H : Fin (N - k) → E` satisfying `F i = ∑ j, star (B i j) • H j` for all `i` (equivalently
`TauCeti.synthesisMap 𝕜 F = TauCeti.synthesisMap 𝕜 H ∘ₗ Matrix.toEuclideanLin Bᴴ`). -/
theorem hasKVanishingMoments_iff_exists_factorization [FiniteDimensional 𝕜 E] {N k : ℕ}
    (hk : k ≤ N) {F : Fin N → E} (hF : IsFrame 𝕜 F) :
    HasKVanishingMoments 𝕜 k F ↔
      ∃ (B : Matrix (Fin N) (Fin (N - k)) 𝕜) (H : Fin (N - k) → E),
        B.rank = N - k ∧
        (((vandermondeRect k (oneBasedNodes N)).map (algebraMap ℝ 𝕜))ᵀ)ᴴ * B = 0 ∧
        IsFrame 𝕜 H ∧
        TauCeti.synthesisMap 𝕜 F = TauCeti.synthesisMap 𝕜 H ∘ₗ Matrix.toEuclideanLin Bᴴ ∧
        ∀ i : Fin N, F i = ∑ j : Fin (N - k), star (B i j) • H j := by
  refine ⟨fun hF_vm ↦ ?_, ?_⟩
  · set P := momentSpan 𝕜 N k
    have hfinP : finrank 𝕜 P = k := finrank_momentSpan 𝕜 hk
    have hfinP_orth : finrank 𝕜 Pᗮ = N - k := by
      have horth := Submodule.finrank_add_finrank_orthogonal P
      rw [hfinP, finrank_euclideanSpace, Fintype.card_fin] at horth
      omega
    let b : Module.Basis (Fin (N - k)) 𝕜 Pᗮ := Module.finBasisOfFinrankEq 𝕜 Pᗮ hfinP_orth
    let B : Matrix (Fin N) (Fin (N - k)) 𝕜 :=
      Matrix.of fun i j ↦ (b j : EuclideanSpace 𝕜 (Fin N)) i
    have hB_rank : B.rank = N - k := by
      rw [Matrix.rank_eq_finrank_span_cols]
      have hli_cols : LinearIndependent 𝕜 B.col := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsumP : ∑ j : Fin (N - k), c j • b j = 0 := by
          apply Subtype.ext
          ext i
          have hi := congrFun hc i
          simpa [B, Submodule.coe_sum, Submodule.coe_smul] using hi
        exact Fintype.linearIndependent_iff.mp b.linearIndependent c hsumP
      rw [finrank_span_eq_card hli_cols, Fintype.card_fin]
    have hVB : (((vandermondeRect k (oneBasedNodes N)).map (algebraMap ℝ 𝕜))ᵀ)ᴴ * B = 0 := by
      rw [vandermonde_transpose_conjTranspose_mul_eq_zero_iff]
      intro r j
      have hb_col : WithLp.toLp 2 (B.col j) = (b j : EuclideanSpace 𝕜 (Fin N)) := by
        ext i
        rfl
      rw [hb_col]
      exact (Submodule.mem_orthogonal P _).mp (b j).2 _ (momentVec_mem_momentSpan r.2)
    have hker_eq : LinearMap.ker (Matrix.toEuclideanLin Bᴴ) = P := by
      ext x
      rw [LinearMap.mem_ker]
      have hinner_iff : Matrix.toEuclideanLin Bᴴ x = 0 ↔
          ∀ j : Fin (N - k), ⟪(b j : EuclideanSpace 𝕜 (Fin N)), x⟫_𝕜 = 0 := by
        rw [PiLp.ext_iff]
        refine forall_congr' fun j ↦ ?_
        simp [Matrix.mulVec, dotProduct, B, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
      rw [hinner_iff]
      refine ⟨fun hx ↦ ?_, fun hx j ↦ ?_⟩
      · have hx_orth : x ∈ Pᗮᗮ := by
          rw [Submodule.mem_orthogonal]
          intro y hy
          have hy_repr : (⟨y, hy⟩ : Pᗮ) = ∑ j : Fin (N - k), b.repr ⟨y, hy⟩ j • b j :=
            (b.sum_repr ⟨y, hy⟩).symm
          have hy_val : (y : EuclideanSpace 𝕜 (Fin N)) =
              ∑ j : Fin (N - k), b.repr ⟨y, hy⟩ j • (b j : EuclideanSpace 𝕜 (Fin N)) := by
            simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hy_repr
          rw [hy_val, sum_inner]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [inner_smul_left, hx j, mul_zero]
        rwa [P.orthogonal_orthogonal] at hx_orth
      · exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal P _).mp (b j).2 x hx)
    have hker_le : LinearMap.ker (Matrix.toEuclideanLin Bᴴ) ≤
        LinearMap.ker (TauCeti.synthesisMap 𝕜 F) := by
      rw [hker_eq]
      exact (hasKVanishingMoments_iff_momentSpan_le_ker F).mp hF_vm
    obtain ⟨M, hM⟩ := (exists_comp_eq_iff_ker_le
      (Matrix.toEuclideanLin Bᴴ) (TauCeti.synthesisMap 𝕜 F)).mpr hker_le
    let H : Fin (N - k) → E := fun j ↦ M (EuclideanSpace.single j (1 : 𝕜))
    have hsynH : TauCeti.synthesisMap 𝕜 H = M := by
      ext y
      have hy : y = ∑ j : Fin (N - k), y j • EuclideanSpace.single j (1 : 𝕜) := by
        ext l
        simp [Pi.single_apply]
      conv_lhs => rw [hy, map_sum]
      conv_rhs => rw [hy, map_sum]
      simp [TauCeti.synthesisMap_apply, H]
    have hcomp : TauCeti.synthesisMap 𝕜 F =
        TauCeti.synthesisMap 𝕜 H ∘ₗ Matrix.toEuclideanLin Bᴴ := by
      rw [hsynH, hM.symm]
    have hH_frame : IsFrame 𝕜 H := by
      rw [isFrame_iff_surjective_synthesisMap]
      have hsurjF : Function.Surjective (TauCeti.synthesisMap 𝕜 F) :=
        IsFrame.surjective_synthesisMap hF
      rw [hcomp] at hsurjF
      exact Function.Surjective.of_comp hsurjF
    exact ⟨B, H, hB_rank, hVB, hH_frame, hcomp,
      (synthesisMap_eq_comp_toEuclideanLin_conjTranspose_iff F H B).mp hcomp⟩
  · rintro ⟨B, H, _, hVB, _, _, hF_eq⟩
    rw [vandermonde_transpose_conjTranspose_mul_eq_zero_iff] at hVB
    intro r hr
    simp_rw [hF_eq, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hcoef : ∑ i : Fin N, ((i.1 + 1 : ℕ) : 𝕜) ^ r * star (B i j) = 0 := by
      have hj := hVB ⟨r, hr⟩ j
      have hj_star := congrArg star hj
      simpa [PiLp.inner_apply, RCLike.inner_apply, momentVec_apply, mul_comm] using hj_star
    calc ∑ i : Fin N, (((i.1 + 1 : ℕ) : 𝕜) ^ r * star (B i j)) • H j
        = (∑ i : Fin N, ((i.1 + 1 : ℕ) : 𝕜) ^ r * star (B i j)) • H j :=
          (Finset.sum_smul).symm
      _ = 0 := by rw [hcoef, zero_smul]

/-- Operator factorization `Θ_U = Θ_V ∘ₗ Θ_F` for the moment families
`U j = ∑ i, (i + 1)^j • F i` and `V j = momentVec 𝕜 N j`. -/
theorem analysisMap_momentFamily_eq_comp {N k : ℕ} (F : Fin N → E) :
    TauCeti.analysisMap 𝕜 (fun j : Fin k ↦ ∑ i : Fin N, ((i.1 + 1 : ℕ) : 𝕜) ^ j.1 • F i) =
      TauCeti.analysisMap 𝕜 (fun j : Fin k ↦ momentVec 𝕜 N j.1) ∘ₗ TauCeti.analysisMap 𝕜 F := by
  ext f j
  simp only [TauCeti.analysisMap_apply, LinearMap.comp_apply, sum_inner, inner_smul_left,
    PiLp.inner_apply, RCLike.inner_apply, momentVec_apply, mul_comm]

/-- **Proposition 4.5**: if `F : Fin N → E` admits a dual frame with `k`-vanishing moments, then
`LinearMap.range (TauCeti.analysisMap 𝕜 U) ≤ LinearMap.range (TauCeti.analysisMap 𝕜 V)`, where
`U j = ∑ i, (i + 1)^j • F i` and `V j = momentVec 𝕜 N j`. -/
theorem range_analysisMap_momentFamily_le {N k : ℕ} {F : Fin N → E}
    (_hex : ∃ G : Fin N → E, IsDualFrame 𝕜 F G ∧ HasKVanishingMoments 𝕜 k G) :
    LinearMap.range
        (TauCeti.analysisMap 𝕜 (fun j : Fin k ↦ ∑ i : Fin N, ((i.1 + 1 : ℕ) : 𝕜) ^ j.1 • F i)) ≤
      LinearMap.range (TauCeti.analysisMap 𝕜 (fun j : Fin k ↦ momentVec 𝕜 N j.1)) := by
  rw [analysisMap_momentFamily_eq_comp]
  exact LinearMap.range_comp_le_range _ _

end FactorizationAndMomentRange

/-! ### Example 4.6 -/

section Example46

/-- The 4-vector frame `F = {(2,1), (1,2), (1,3), (1,5)}` in `EuclideanSpace ℝ (Fin 2)` from
Example 4.6. -/
def example46Frame : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![2, 1]
  | 1 => WithLp.toLp 2 ![1, 2]
  | 2 => WithLp.toLp 2 ![1, 3]
  | 3 => WithLp.toLp 2 ![1, 5]

/-- Definitional equation for `example46Frame`. -/
theorem example46Frame_def :
    example46Frame = fun i : Fin 4 ↦ match i with
      | 0 => WithLp.toLp 2 ![2, 1]
      | 1 => WithLp.toLp 2 ![1, 2]
      | 2 => WithLp.toLp 2 ![1, 3]
      | 3 => WithLp.toLp 2 ![1, 5] := by
  ext i
  fin_cases i <;> rfl

/-- The 4-vector dual frame `G = {(1,0), (-2,1), (1,-2), (0,1)}` in `EuclideanSpace ℝ (Fin 2)` from
Example 4.6. -/
def example46Dual : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![-2, 1]
  | 2 => WithLp.toLp 2 ![1, -2]
  | 3 => WithLp.toLp 2 ![0, 1]

/-- Definitional equation for `example46Dual`. -/
theorem example46Dual_def :
    example46Dual = fun i : Fin 4 ↦ match i with
      | 0 => WithLp.toLp 2 ![1, 0]
      | 1 => WithLp.toLp 2 ![-2, 1]
      | 2 => WithLp.toLp 2 ![1, -2]
      | 3 => WithLp.toLp 2 ![0, 1] := by
  ext i
  fin_cases i <;> rfl

/-- `example46Frame` is a finite frame for `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_example46Frame : IsFrame ℝ example46Frame := by
  rw [isFrame_iff_span_range_eq_top, eq_top_iff]
  intro x _
  set W := Submodule.span ℝ (Set.range example46Frame)
  have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
      ((3 : ℝ)⁻¹) • ((2 : ℝ) • example46Frame 0 - example46Frame 1) := by
    ext j
    fin_cases j
    · simp [example46Frame, EuclideanSpace.single]
      norm_num
    · simp [example46Frame, EuclideanSpace.single]
  have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) =
      ((3 : ℝ)⁻¹) • ((2 : ℝ) • example46Frame 1 - example46Frame 0) := by
    ext j
    fin_cases j
    · simp [example46Frame, EuclideanSpace.single]
    · simp [example46Frame, EuclideanSpace.single]
      norm_num
  have h0W : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ W := by
    rw [he0]
    exact W.smul_mem _ (W.sub_mem (W.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.subset_span ⟨1, rfl⟩))
  have h1W : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ W := by
    rw [he1]
    exact W.smul_mem _ (W.sub_mem (W.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.subset_span ⟨0, rfl⟩))
  have hx : x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext j
    fin_cases j <;> simp [EuclideanSpace.single]
  rw [hx]
  exact W.add_mem (W.smul_mem _ h0W) (W.smul_mem _ h1W)

/-- `example46Dual` is a dual frame of `example46Frame`. -/
theorem isDualFrame_example46 : IsDualFrame ℝ example46Frame example46Dual := by
  refine isDualFrame_of_forall_sum_inner_smul isFrame_example46Frame fun x ↦ ?_
  ext j
  fin_cases j
  · simp [Fin.sum_univ_four, PiLp.inner_apply, example46Frame, example46Dual]
    ring
  · simp [Fin.sum_univ_four, PiLp.inner_apply, example46Frame, example46Dual]
    ring

/-- `example46Dual` has `2`-vanishing moments. -/
theorem hasKVanishingMoments_two_example46Dual : HasKVanishingMoments ℝ 2 example46Dual := by
  intro r hr
  interval_cases r
  · ext j
    fin_cases j <;> (simp [Fin.sum_univ_four, example46Dual]; norm_num)
  · ext j
    fin_cases j <;> (simp [Fin.sum_univ_four, example46Dual]; norm_num)

/-- `example46Frame` does not have `1`-vanishing moment (`∑ i, F i = (5, 11) ≠ 0`). -/
theorem not_hasKVanishingMoments_one_example46Frame :
    ¬ HasKVanishingMoments ℝ 1 example46Frame := by
  rw [hasKVanishingMoments_one_iff]
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp [Fin.sum_univ_four, example46Frame] at h0
  norm_num at h0

end Example46

end Papers.arxiv_2610_11043
