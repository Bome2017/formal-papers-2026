module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13972.Building
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Busemann Functions, Subgradients, and Closed Convex Boxes in `B(K^n)`

Formalizes the remainder of Section 2.4 of Hiroshi Hirai, *Horospherically convex optimization for
fractional subspace packing and its applications* (`arXiv:2608.13972`, `main.tex:564-666`)
unconditionally under standard Lean axioms:

* **Lemma 2.5 (`lem:b_S`, `eqn:Busemann_formula`)**: exact Busemann formula
  `b_S(p, X) = -∑_i p_i (dim(S ∩ X_i) - dim(S ∩ X_{i-1}))` and `b_{-K^n}(p, X) = ∑_i p_i`.
* **Lemma 2.6 (`main.tex:609-619`)**: Busemann subgradients of `b_S` and `b_{-K^n}` via geodesic
  rays inside an adapted apartment.
* **Lemma 2.7 (`lem:[0,cK^n]`)**: the closed convex box `[0, c K^n]` (`buildingBox K n c`) is
  closed and geodesically convex with exact diameter `c √n`, and its nearest-point projection is
  coordinatewise clamping `p_i ↦ min c (max 0 p_i)`.

## Main definitions

* `Papers.arxiv_2608_13972.EuclideanBuilding.indicatorVec`: characteristic vector `1_J ∈ ℝⁿ`.
* `Papers.arxiv_2608_13972.EuclideanBuilding.subspaceRay`, `negTopRay`: rays `γ_S`, `γ_{-K^n}`.
* `Papers.arxiv_2608_13972.EuclideanBuilding.busemannSubspace`, `busemannNegTop`:
  Busemann functions `b_S` and `b_{-K^n}`.
* `Papers.arxiv_2608_13972.EuclideanBuilding.apartmentRay`: ray `t ↦ apartmentMap b (p + t • v)`.
* `Papers.arxiv_2608_13972.EuclideanBuilding.buildingBox`, `clampBox`: `[0, c K^n]` and clamping.

## Main results

* `Papers.arxiv_2608_13972.EuclideanBuilding.busemannSubspace_eq` (Lemma 2.5).
* `Papers.arxiv_2608_13972.EuclideanBuilding.busemannFn_apartmentRay_indicator` and
  `isBusemannSubgradient_busemannSubspace` (Lemma 2.6).
* `Papers.arxiv_2608_13972.EuclideanBuilding.diam_buildingBox` and
  `projConvex_buildingBox_eq` (Lemma 2.7).
-/

public section

namespace Papers.arxiv_2608_13972

namespace EuclideanBuilding

open Submodule Finset Filter Topology
open scoped InnerProductSpace

section SubspaceRays

variable {K : Type*} [Field K] {n : ℕ}

/-! ### Helper: characteristic vectors and subspace pairing in adapted apartments -/

/-- Characteristic vector `1_J ∈ EuclideanSpace ℝ (Fin n)` of a subset `J : Finset (Fin n)`. -/
@[expose]
def indicatorVec (J : Finset (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n => if j ∈ J then (1 : ℝ) else 0

theorem norm_indicatorVec (J : Finset (Fin n)) : ‖indicatorVec J‖ = Real.sqrt (J.card : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  calc ∑ i : Fin n, ‖indicatorVec J i‖ ^ 2
      = ∑ i : Fin n, if i ∈ J then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [indicatorVec]
        split_ifs <;> simp
    _ = (J.card : ℝ) := by simp

/-- If `S = span (b '' J)` in an apartment `A(b)`, then `J` is the unique matroid basis of `S`
relative to `b`, so `subspacePairing S (apartmentMap b a) = ∑ j ∈ J, a j` for every `a ∈ ℝⁿ`. -/
theorem subspacePairing_apartmentMap_of_span_eq {S : Submodule K (Fin n → K)}
    {b : Module.Basis (Fin n) K (Fin n → K)} {J : Finset (Fin n)}
    (hS : S = Submodule.span K (b '' (J : Set (Fin n)))) (a : EuclideanSpace ℝ (Fin n)) :
    subspacePairing S (apartmentMap b a) = ∑ j ∈ J, a j := by
  have hJ_card : J.card = Module.finrank K S := by
    rw [hS]
    have hli : LinearIndependent K (fun j : {j : Fin n // j ∈ J} => b j.1) :=
      b.linearIndependent.comp Subtype.val Subtype.val_injective
    have hr : Set.range (fun j : {j : Fin n // j ∈ J} => b j.1) = b '' (J : Set (Fin n)) := by
      ext v; simp
    rw [← hr, finrank_span_eq_card hli, Fintype.card_coe]
  obtain ⟨⟨B, hB, hEq⟩, _⟩ := subspacePairing_apartmentMap_eq_min b S a
  obtain ⟨hB_card, hB_inf⟩ := (Finset.mem_filter.mp hB).2
  have hJB : J ⊆ B := by
    intro j hj
    by_contra hjB
    have hbj_S : b j ∈ S := by
      rw [hS]
      exact Submodule.subset_span ⟨j, hj, rfl⟩
    have hbj_span : b j ∈ Submodule.span K (b '' {r : Fin n | r ∉ B}) :=
      Submodule.subset_span ⟨j, hjB, rfl⟩
    have hbj0 : b j = 0 := ((Submodule.eq_bot_iff _).mp hB_inf) (b j) ⟨hbj_S, hbj_span⟩
    exact b.ne_zero j hbj0
  have hEqJB : J = B := Finset.eq_of_subset_of_card_le hJB (by omega)
  rw [hEq, hEqJB]

/-! ### Lemma 2.5: Busemann functions `b_S` and `b_{-K^n}` -/

private theorem antitone_subspaceRayVec (k : ℕ) (t : ℝ) :
    Antitone (fun i : Fin n => if i.val < k then max t 0 else 0) := by
  intro i j hij
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 (lt_of_le_of_lt hij h1)
  · exact le_max_right t 0
  · exact le_rfl

private theorem mk_eq_apartmentMap_of_basis (r : BuildingRep K n)
    {b : Module.Basis (Fin n) K (Fin n → K)} (hb : CompleteFlag.ofBasis b = r.flag) :
    mk r = apartmentMap b (WithLp.toLp 2 r.vec) := by
  have hanti : Antitone (fun i : Fin n => (WithLp.toLp 2 r.vec : EuclideanSpace ℝ (Fin n))
      (Equiv.refl _ i)) := fun _ _ hij => r.antitone hij
  rw [apartmentMap_eq_of_antitone b (WithLp.toLp 2 r.vec) hanti, ofPair_eq]
  apply mk_eq_mk_of_rel
  exact ⟨rfl, fun i _ _ => by simp [hb]⟩

/-- The geodesic ray `γ_S(t) = (t 1_{[dim S]}, X) = t S` associated with a subspace `S`
(`main.tex:565`), of speed `√(dim S)`. -/
noncomputable def subspaceRay (S : Submodule K (Fin n → K)) :
    GeodesicRay (EuclideanBuilding K n) where
  toFun t :=
    let X := (CompleteFlag.exists_containing_subspace S).choose
    ofPair (fun i : Fin n => if i.val < Module.finrank K S then max t 0 else 0)
      (antitone_subspaceRayVec (Module.finrank K S) t) X
  speed := Real.sqrt (Module.finrank K S : ℝ)
  speed_nonneg := Real.sqrt_nonneg _
  dist_eq s t hs ht := by
    set X := (CompleteFlag.exists_containing_subspace S).choose
    obtain ⟨b, hb⟩ := X.exists_basis
    set J := Finset.univ.filter fun i : Fin n => i.val < Module.finrank K S
    have hcardJ : J.card = Module.finrank K S := by
      have hk : Module.finrank K S ≤ n := by
        simpa [Module.finrank_pi] using Submodule.finrank_le S
      refine (Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
          by simp [Finset.mem_range.mp hm], rfl⟩)).trans (Finset.card_range _)
    have hap : ∀ u : ℝ, 0 ≤ u →
        ofPair (fun i : Fin n => if i.val < Module.finrank K S then max u 0 else 0)
          (antitone_subspaceRayVec (Module.finrank K S) u) X =
        apartmentMap b (u • indicatorVec J) := by
      intro u hu
      have hanti : Antitone (fun i : Fin n => (u • indicatorVec J) (Equiv.refl _ i)) := by
        intro i j hij
        simp only [Equiv.refl_apply, PiLp.smul_apply, indicatorVec, smul_eq_mul, J,
          Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; exact h2 (lt_of_le_of_lt hij h1)
        · exact mul_le_mul_of_nonneg_left zero_le_one hu
        · exact le_rfl
      rw [apartmentMap_eq_of_antitone b (u • indicatorVec J) hanti, ofPair_eq, ofPair_eq]
      apply mk_eq_mk_of_rel
      refine ⟨funext fun i => ?_, fun i _ _ => by simp [hb]⟩
      simp [max_eq_left hu, indicatorVec, J]
    rw [hap s hs, hap t ht, (isometry_apartmentMap b).dist_eq, dist_eq_norm, ← sub_smul,
      norm_smul, Real.norm_eq_abs, mul_comm, norm_indicatorVec, hcardJ]

/-- The Busemann function `b_S := b_{γ_S}` (`main.tex:574`). -/
noncomputable def busemannSubspace (S : Submodule K (Fin n → K)) :
    EuclideanBuilding K n → ℝ :=
  busemannFn (subspaceRay S)

end SubspaceRays

/-- The geodesic ray `γ_{-K^n}(t) = -t K^n` in the negative direction (`main.tex:572`),
of speed `√n`. -/
noncomputable def negTopRay (K : Type*) [Field K] (n : ℕ) :
    GeodesicRay (EuclideanBuilding K n) where
  toFun t := ofPair (fun _ => -t) antitone_const (CompleteFlag.standard K n)
  speed := Real.sqrt (n : ℝ)
  speed_nonneg := Real.sqrt_nonneg _
  dist_eq s t _ _ := by
    let b := Pi.basisFun K (Fin n)
    have hap : ∀ u : ℝ,
        ofPair (fun _ => -u) antitone_const (CompleteFlag.standard K n) =
        apartmentMap b ((-u) • indicatorVec Finset.univ) := by
      intro u
      have hanti : Antitone (fun r : Fin n => ((-u) • indicatorVec Finset.univ) (Equiv.refl _ r)) :=
        fun _ _ _ => by simp [indicatorVec]
      rw [apartmentMap_eq_of_antitone b ((-u) • indicatorVec Finset.univ) hanti, ofPair_eq,
        ofPair_eq]
      apply mk_eq_mk_of_rel
      refine ⟨funext fun i => by simp [indicatorVec],
        fun _ _ hlt => (lt_irrefl _ hlt).elim⟩
    rw [hap s, hap t, (isometry_apartmentMap b).dist_eq, dist_eq_norm, ← sub_smul,
      norm_smul, Real.norm_eq_abs, neg_sub_neg, abs_sub_comm, mul_comm, norm_indicatorVec]
    simp

/-- The Busemann function `b_{-K^n} := b_{γ_{-K^n}}` (`main.tex:574`). -/
noncomputable def busemannNegTop (K : Type*) [Field K] (n : ℕ) :
    EuclideanBuilding K n → ℝ :=
  busemannFn (negTopRay K n)

section BusemannFormulas

variable {K : Type*} [Field K] {n : ℕ}

/-- Representation of `subspaceRay S t` (`t ≥ 0`) in any apartment `b` containing
`S = span {b j | j ∈ J}`. -/
private theorem subspaceRay_eq_apartmentMap {S : Submodule K (Fin n → K)}
    {b : Module.Basis (Fin n) K (Fin n → K)} {J : Finset (Fin n)}
    (hS : S = Submodule.span K (b '' (J : Set (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    subspaceRay S t = apartmentMap b (t • indicatorVec J) := by
  have hJ_card : J.card = Module.finrank K S := by
    rw [hS]
    have hli : LinearIndependent K (fun j : {j : Fin n // j ∈ J} => b j.1) :=
      b.linearIndependent.comp Subtype.val Subtype.val_injective
    have hr : Set.range (fun j : {j : Fin n // j ∈ J} => b j.1) = b '' (J : Set (Fin n)) := by
      ext v; simp
    rw [← hr, finrank_span_eq_card hli, Fintype.card_coe]
  set k := Module.finrank K S
  have hk : k ≤ n := by simpa [Module.finrank_pi] using Submodule.finrank_le S
  have hcard1 : (Finset.univ.filter fun i : Fin n => i.val < k).card = J.card := by
    rw [hJ_card]
    refine (Finset.card_bij (fun i _ => i.val)
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
        by simp [Finset.mem_range.mp hm], rfl⟩)).trans (Finset.card_range _)
  have hcard2 : (Finset.univ.filter fun i : Fin n => ¬ i.val < k).card =
      (Finset.univ \ J).card := by
    have hcompl : (Finset.univ.filter fun i : Fin n => ¬ i.val < k) =
        Finset.univ \ (Finset.univ.filter fun i : Fin n => i.val < k) := by
      ext i; simp
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ, hcard1]
  let e1 : {i : Fin n // i.val < k} ≃ {j : Fin n // j ∈ J} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype, hcard1])
  let e2 : {i : Fin n // ¬ i.val < k} ≃ {j : Fin n // j ∉ J} :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype]
      have h1 : (Finset.univ.filter fun j : Fin n => j ∉ J) = Finset.univ \ J := by
        ext j; simp
      rw [h1, hcard2])
  let π : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (fun i : Fin n => i.val < k)).symm.trans <|
      (Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (fun j : Fin n => j ∈ J))
  have hπ_iff : ∀ i : Fin n, π i ∈ J ↔ i.val < k := by
    intro i
    by_cases hi : i.val < k
    · have : π i = (e1 ⟨i, hi⟩).1 := by simp [π, hi]
      rw [this]; exact ⟨fun _ => hi, fun _ => (e1 ⟨i, hi⟩).2⟩
    · have : π i = (e2 ⟨i, hi⟩).1 := by simp [π, hi]
      rw [this]; exact ⟨fun h => ((e2 ⟨i, hi⟩).2 h).elim, fun h => (hi h).elim⟩
  have hanti : Antitone (fun i : Fin n => (t • indicatorVec J) (π i)) := by
    intro i j hij
    simp only [PiLp.smul_apply, indicatorVec, smul_eq_mul, hπ_iff]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (lt_of_le_of_lt hij h1)
    · exact mul_le_mul_of_nonneg_left zero_le_one ht
    · exact le_rfl
  rw [apartmentMap_eq_of_antitone b (t • indicatorVec J) hanti]
  change ofPair _ (antitone_subspaceRayVec _ _) _ = ofPair _ _ _
  rw [ofPair_eq, ofPair_eq]
  apply mk_eq_mk_of_rel
  refine ⟨funext fun i => ?_, fun i hi hlt => ?_⟩
  · simp [max_eq_left ht, indicatorVec, hπ_iff, k]
  · change (if i.val + 1 < k then max t 0 else 0) < (if i.val < k then max t 0 else 0) at hlt
    rw [max_eq_left ht] at hlt
    have hi_lt : i.val < k := by
      by_contra h'
      have h'' : ¬ i.val + 1 < k := by omega
      simp [h', h''] at hlt
    have hi1_nlt : ¬ i.val + 1 < k := by
      intro h'; simp [hi_lt, h'] at hlt
    have hi_eq : i.val + 1 = k := by omega
    have hidx : i.succ = ⟨k, Nat.lt_succ_of_le hk⟩ := Fin.ext hi_eq
    have hX_S : (CompleteFlag.exists_containing_subspace S).choose.subspace i.succ = S := by
      rw [hidx]; exact (CompleteFlag.exists_containing_subspace S).choose_spec
    rw [hX_S, hS, CompleteFlag.ofBasis_subspace, Module.Basis.flag]
    congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Module.Basis.reindex_apply, Equiv.symm_symm,
      Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hi_eq, Finset.mem_coe]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨π.symm j, (hπ_iff (π.symm j)).mp (by simpa using hj), by simp⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨π r, (hπ_iff r).mpr hr, rfl⟩

/-- **Lemma 2.5** (`lem:b_S`, `eqn:Busemann_formula`, `main.tex:577-586`):
`b_S(p, X) = -∑_{i=1}^n p_i (dim(S ∩ X_i) - dim(S ∩ X_{i-1}))`. -/
theorem busemannSubspace_eq (S : Submodule K (Fin n → K)) (x : EuclideanBuilding K n) :
    busemannSubspace S x = -subspacePairing S x := by
  induction x using EuclideanBuilding.ind with
  | h r =>
    obtain ⟨Y, hY_S⟩ := CompleteFlag.exists_containing_subspace S
    obtain ⟨b, σ, hX, hY⟩ := exists_common_apartment_basis_perm r.flag Y
    set k := Module.finrank K S
    have hk : k ≤ n := by simpa [Module.finrank_pi] using Submodule.finrank_le S
    let J : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (σ i).val < k
    have hS_span : S = Submodule.span K (b '' (J : Set (Fin n))) := by
      rw [← hY_S, hY ⟨k, Nat.lt_succ_of_le hk⟩]
      congr 2; ext i; simp [J, Fin.lt_def]
    let pVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 r.vec
    have hr_ap : mk r = apartmentMap b pVec := mk_eq_apartmentMap_of_basis r hX
    have hJ_card : J.card = k := by
      dsimp only [k]
      rw [hS_span]
      have hli : LinearIndependent K (fun j : {j : Fin n // j ∈ J} => b j.1) :=
        b.linearIndependent.comp Subtype.val Subtype.val_injective
      have hrg : Set.range (fun j : {j : Fin n // j ∈ J} => b j.1) = b '' (J : Set (Fin n)) := by
        ext v; simp
      rw [← hrg, finrank_span_eq_card hli, Fintype.card_coe]
    have hlim : Tendsto (fun u : ℝ =>
        (subspaceRay S).speed * (dist (mk r) (subspaceRay S u) - (subspaceRay S).speed * u))
        atTop (𝓝 (-⟪indicatorVec J, pVec - 0⟫_ℝ)) := by
      have heuc := tendsto_busemannFn_param
        (GeodesicRay.affine (0 : EuclideanSpace ℝ (Fin n)) (indicatorVec J)) pVec
      rw [busemannFn_euclidean] at heuc
      have hspd : ‖indicatorVec J‖ = (subspaceRay S).speed := by
        rw [norm_indicatorVec, hJ_card]; rfl
      refine heuc.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      simp only [GeodesicRay.affine_apply, GeodesicRay.affine_speed, zero_add, hspd, hr_ap,
        subspaceRay_eq_apartmentMap hS_span hu, (isometry_apartmentMap b).dist_eq]
    have hbus := busemannFn_eq_of_tendsto (subspaceRay S) (mk r) hlim
    have hinner_eq : ⟪indicatorVec J, pVec - 0⟫_ℝ = subspacePairing S (mk r) := by
      rw [sub_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hr_ap,
        subspacePairing_apartmentMap_of_span_eq hS_span pVec]
      simp only [indicatorVec, star_trivial, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
    rw [busemannSubspace, hbus, hinner_eq]

/-- **Lemma 2.5 (negative top ray)**: `b_{-K^n}(p, X) = ∑_i p_i`. -/
theorem busemannNegTop_eq (x : EuclideanBuilding K n) :
    busemannNegTop K n x = ∑ i : Fin n, x.vec i := by
  induction x using EuclideanBuilding.ind with
  | h r =>
    obtain ⟨b, hb⟩ := r.flag.exists_basis
    let pVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 r.vec
    have hr_ap : mk r = apartmentMap b pVec := mk_eq_apartmentMap_of_basis r hb
    have hray_ap : ∀ u : ℝ,
        negTopRay K n u = apartmentMap b ((-u) • indicatorVec Finset.univ) := by
      intro u
      have hanti : Antitone (fun j : Fin n => ((-u) • indicatorVec Finset.univ) (Equiv.refl _ j)) :=
        fun _ _ _ => by simp [indicatorVec]
      rw [apartmentMap_eq_of_antitone b ((-u) • indicatorVec Finset.univ) hanti]
      change ofPair _ antitone_const _ = ofPair _ _ _
      rw [ofPair_eq, ofPair_eq]
      apply mk_eq_mk_of_rel
      exact ⟨funext fun i => by simp [indicatorVec], fun i _ hlt => by linarith⟩
    have hlim : Tendsto (fun u : ℝ =>
        (negTopRay K n).speed * (dist (mk r) (negTopRay K n u) - (negTopRay K n).speed * u))
        atTop (𝓝 (-⟪-indicatorVec (Finset.univ : Finset (Fin n)), pVec - 0⟫_ℝ)) := by
      have heuc := tendsto_busemannFn_param
        (GeodesicRay.affine (0 : EuclideanSpace ℝ (Fin n))
          (-indicatorVec (Finset.univ : Finset (Fin n)))) pVec
      rw [busemannFn_euclidean] at heuc
      have hspd : ‖-indicatorVec (Finset.univ : Finset (Fin n))‖ = (negTopRay K n).speed := by
        rw [norm_neg, norm_indicatorVec]; simp [negTopRay]
      refine heuc.congr' ?_
      filter_upwards with u
      simp only [GeodesicRay.affine_apply, GeodesicRay.affine_speed, zero_add, hspd, hr_ap,
        hray_ap u, (isometry_apartmentMap b).dist_eq, smul_neg, neg_smul]
    rw [busemannNegTop, busemannFn_eq_of_tendsto (negTopRay K n) (mk r) hlim]
    rw [sub_zero, inner_neg_left, neg_neg, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp [pVec, indicatorVec]

/-! ### Lemma 2.6: Busemann subgradients of `b_S` and `b_{-K^n}` -/

/-- Geodesic ray in an apartment `A(b)` starting at `p` in direction `v`:
`t ↦ apartmentMap b (p + t • v)`. -/
noncomputable def apartmentRay (b : Module.Basis (Fin n) K (Fin n → K))
    (p v : EuclideanSpace ℝ (Fin n)) : GeodesicRay (EuclideanBuilding K n) where
  toFun t := apartmentMap b (p + t • v)
  speed := ‖v‖
  speed_nonneg := norm_nonneg v
  dist_eq s t _ _ := by
    rw [(isometry_apartmentMap b).dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul,
      norm_smul, Real.norm_eq_abs, mul_comm]

@[simp] theorem apartmentRay_apply (b : Module.Basis (Fin n) K (Fin n → K))
    (p v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    apartmentRay b p v t = apartmentMap b (p + t • v) := by rfl

@[simp] theorem apartmentRay_speed (b : Module.Basis (Fin n) K (Fin n → K))
    (p v : EuclideanSpace ℝ (Fin n)) :
    (apartmentRay b p v).speed = ‖v‖ := by rfl

/-- **Lemma 2.6 (1)** (`main.tex:609-616`):
in any apartment `A(b)` containing `S = span {b j | j ∈ J}`, the geodesic ray
`γ(t) = apartmentMap b (p + t • 1_J)` satisfies the exact Busemann identity
`b_S(y) = b_S(x) + b_γ(y)` for all `y ∈ B(K^n)`. -/
theorem busemannFn_apartmentRay_indicator {S : Submodule K (Fin n → K)}
    {b : Module.Basis (Fin n) K (Fin n → K)} {J : Finset (Fin n)}
    (hS : S = Submodule.span K (b '' (J : Set (Fin n))))
    (p : EuclideanSpace ℝ (Fin n)) (y : EuclideanBuilding K n) :
    busemannSubspace S y =
      busemannSubspace S (apartmentMap b p) +
        busemannFn (apartmentRay b p (indicatorVec J)) y := by
  classical
  -- Step 1: Build a fixed permutation `π` that sorts `p + u • 1_J` for all `u ≥ 2 M`.
  let M : ℝ := (∑ i : Fin n, |p i|) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin n, |p i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hp_bound : ∀ i : Fin n, |p i| < M := fun i => by
    have hle : |p i| ≤ ∑ j : Fin n, |p j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (p j)) (Finset.mem_univ i)
    linarith
  let pBoost : Fin n → ℝ := fun j => p j + if j ∈ J then 2 * M else 0
  let π : Equiv.Perm (Fin n) := sortDescPerm pBoost
  have hπ_anti : Antitone (fun i : Fin n => pBoost (π i)) := antitone_comp_sortDescPerm pBoost
  have hboost_hi : ∀ j ∈ J, M < pBoost j := fun j hj => by
    have h1 := (abs_lt.mp (hp_bound j)).1
    simp only [pBoost, hj, ↓reduceIte]; linarith
  have hboost_lo : ∀ j ∉ J, pBoost j < M := fun j hj => by
    have h1 := (abs_lt.mp (hp_bound j)).2
    simp only [pBoost, hj, ↓reduceIte, add_zero]; linarith
  have hanti_u : ∀ u : ℝ, 2 * M ≤ u →
      Antitone (fun i : Fin n => (p + u • indicatorVec J) (π i)) := by
    intro u hu i j hij
    have hle := hπ_anti hij
    simp only [PiLp.add_apply, PiLp.smul_apply, indicatorVec, smul_eq_mul]
    by_cases hiJ : π i ∈ J <;> by_cases hjJ : π j ∈ J
    · simp only [hiJ, hjJ, ↓reduceIte, mul_one] at hle ⊢
      simp only [pBoost, hiJ, hjJ, ↓reduceIte] at hle
      linarith
    · simp only [hiJ, hjJ, ↓reduceIte, mul_one, mul_zero, add_zero]
      have h1 := (abs_lt.mp (hp_bound (π i))).1
      have h2 := (abs_lt.mp (hp_bound (π j))).2
      linarith
    · exfalso
      have h1 := hboost_lo (π i) hiJ
      have h2 := hboost_hi (π j) hjJ
      linarith
    · simp only [hiJ, hjJ, ↓reduceIte, mul_zero, add_zero]
      simp only [pBoost, hiJ, hjJ, ↓reduceIte, add_zero] at hle
      exact hle
  -- Step 2: `π i ∈ J ↔ i.val < J.card`.
  have hπ_iff : ∀ i : Fin n, π i ∈ J ↔ i.val < J.card := by
    -- All `i` with `π i ∈ J` precede all `j` with `π j ∉ J`.
    have hprec : ∀ i j : Fin n, π i ∈ J → π j ∉ J → i < j := by
      intro i j hiJ hjJ
      by_contra hnot
      have hji : j ≤ i := not_lt.mp hnot
      have hle := hπ_anti hji
      have h1 := hboost_hi (π i) hiJ
      have h2 := hboost_lo (π j) hjJ
      linarith
    have hcard_eq : (Finset.univ.filter fun i : Fin n => π i ∈ J).card = J.card := by
      refine Finset.card_bij (fun i _ => π i)
        (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => π.injective h)
        (fun j hj => ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩,
          by simp⟩)
    have hcard_lt : (Finset.univ.filter fun i : Fin n => i.val < J.card).card = J.card := by
      have hJle : J.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ J
      refine (Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hJle⟩,
          by simp [Finset.mem_range.mp hm], rfl⟩)).trans (Finset.card_range _)
    have hsub : (Finset.univ.filter fun i : Fin n => π i ∈ J) ⊆
        Finset.univ.filter fun i : Fin n => i.val < J.card := by
      intro i hi
      have hiJ : π i ∈ J := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hle_set : (Finset.univ.filter fun r : Fin n => r.val ≤ i.val) ⊆
          Finset.univ.filter fun r : Fin n => π r ∈ J := by
        intro r hr
        rw [Finset.mem_filter] at hr ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hrJ
        have hlt := hprec i r hiJ hrJ
        exact (not_le_of_gt hlt) (Fin.le_def.mpr hr.2)
      have hcard_le_i : (Finset.univ.filter fun r : Fin n => r.val ≤ i.val).card = i.val + 1 := by
        refine (Finset.card_bij (fun r _ => r.val)
          (fun r hr => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2))
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) i.isLt⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
               exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm), rfl⟩)).trans
          (Finset.card_range _)
      have hc := Finset.card_le_card hle_set
      rw [hcard_le_i, hcard_eq] at hc
      omega
    have heq : (Finset.univ.filter fun i : Fin n => π i ∈ J) =
        Finset.univ.filter fun i : Fin n => i.val < J.card :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq, hcard_lt])
    intro i
    have hmem := Finset.ext_iff.mp heq i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  -- Step 3: Put `y` and the constant large-`u` flag `F = ofBasis (b.reindex π.symm)` into a
  -- single common apartment `(c, σ)`.
  let F : CompleteFlag K n := CompleteFlag.ofBasis (b.reindex π.symm)
  have hF_S : F.subspace ⟨J.card, Nat.lt_succ_of_le
      (by simpa [Fintype.card_fin] using Finset.card_le_univ J)⟩ = S := by
    rw [hS, CompleteFlag.ofBasis_subspace, Module.Basis.flag]
    congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Module.Basis.reindex_apply, Equiv.symm_symm,
      Fin.lt_def, Fin.val_castSucc, Finset.mem_coe]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨π r, (hπ_iff r).mpr hr, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨π.symm j, (hπ_iff (π.symm j)).mp (by simpa using hj), by simp⟩
  induction y using EuclideanBuilding.ind with
  | h ry =>
    obtain ⟨c, σ, hY_c, hF_c⟩ := exists_common_apartment_basis_perm ry.flag F
    have hF_reindex : F = CompleteFlag.ofBasis (c.reindex σ) := by
      apply CompleteFlag.ext; funext m
      rw [hF_c m, CompleteFlag.ofBasis_subspace, Module.Basis.flag]
      congr 1; ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, Module.Basis.reindex_apply]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨σ r, hr, by simp⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨σ.symm r, by simpa using hr, rfl⟩
    let qVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ry.vec
    have hy_ap : mk ry = apartmentMap c qVec := mk_eq_apartmentMap_of_basis ry hY_c
    let Jc : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (σ i).val < J.card
    let w₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n => p (π (σ i))
    have hJc_card : Jc.card = J.card := by
      have hcard_lt : (Finset.univ.filter fun r : Fin n => r.val < J.card).card = J.card := by
        have hJle : J.card ≤ n := by
          simpa [Fintype.card_fin] using Finset.card_le_univ J
        refine (Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hJle⟩,
            by simp [Finset.mem_range.mp hm], rfl⟩)).trans (Finset.card_range _)
      rw [← hcard_lt]
      refine Finset.card_bij (fun i _ => σ i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => σ.injective h)
        (fun r hr => ⟨σ.symm r, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hr).2⟩, by simp⟩)
    have hS_c : S = Submodule.span K (c '' (Jc : Set (Fin n))) := by
      rw [← hF_S, hF_c]
      congr 2; ext i; simp [Jc, Fin.lt_def]
    have hray_ap : ∀ u : ℝ, 2 * M ≤ u →
        apartmentRay b p (indicatorVec J) u = apartmentMap c (w₀ + u • indicatorVec Jc) := by
      intro u hu
      rw [apartmentRay_apply,
        apartmentMap_eq_of_antitone b (p + u • indicatorVec J) (hanti_u u hu)]
      have hcoord : ∀ r : Fin n,
          (w₀ + u • indicatorVec Jc) (σ.symm r) = (p + u • indicatorVec J) (π r) := by
        intro r
        simp only [PiLp.add_apply, PiLp.smul_apply, w₀, indicatorVec, smul_eq_mul, Jc,
          Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply, hπ_iff]
      have hanti_c : Antitone (fun r : Fin n => (w₀ + u • indicatorVec Jc) (σ.symm r)) := by
        intro i j hij
        dsimp only
        rw [hcoord i, hcoord j]
        exact hanti_u u hu hij
      rw [apartmentMap_eq_of_antitone c (w₀ + u • indicatorVec Jc) hanti_c, ofPair_eq, ofPair_eq]
      apply mk_eq_mk_of_rel
      refine ⟨funext fun r => (hcoord r).symm, fun i _ _ => ?_⟩
      change F.subspace i.succ = (CompleteFlag.ofBasis (c.reindex σ.symm.symm)).subspace i.succ
      rw [Equiv.symm_symm, hF_reindex]
    -- Step 4: Compute `busemannFn` via the Euclidean formula in `A(c)`.
    have hlim : Tendsto (fun u : ℝ =>
        (apartmentRay b p (indicatorVec J)).speed *
          (dist (mk ry) (apartmentRay b p (indicatorVec J) u) -
            (apartmentRay b p (indicatorVec J)).speed * u))
        atTop (𝓝 (-⟪indicatorVec Jc, qVec - w₀⟫_ℝ)) := by
      have heuc := tendsto_busemannFn_param (GeodesicRay.affine w₀ (indicatorVec Jc)) qVec
      rw [busemannFn_euclidean] at heuc
      have hspd : ‖indicatorVec Jc‖ = (apartmentRay b p (indicatorVec J)).speed := by
        rw [apartmentRay_speed, norm_indicatorVec, norm_indicatorVec, hJc_card]
      refine heuc.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * M)] with u hu
      simp only [GeodesicRay.affine_apply, GeodesicRay.affine_speed, hspd, hy_ap, hray_ap u hu,
        (isometry_apartmentMap c).dist_eq]
    have hbus := busemannFn_eq_of_tendsto (apartmentRay b p (indicatorVec J)) (mk ry) hlim
    have hinner_q : ⟪indicatorVec Jc, qVec⟫_ℝ = subspacePairing S (mk ry) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hy_ap,
        subspacePairing_apartmentMap_of_span_eq hS_c qVec]
      simp only [indicatorVec, star_trivial, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
    have hinner_w : ⟪indicatorVec Jc, w₀⟫_ℝ = subspacePairing S (apartmentMap b p) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        subspacePairing_apartmentMap_of_span_eq hS p]
      simp only [indicatorVec, w₀, star_trivial, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ Jc) = Jc := by ext i; simp
      rw [hfilt]
      refine Finset.sum_bij (fun i _ => π (σ i)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi
        exact (hπ_iff (σ i)).mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        exact σ.injective (π.injective h)
      · intro j hj
        refine ⟨σ.symm (π.symm j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        simpa using (hπ_iff (π.symm j)).mp (by simpa using hj)
    rw [busemannSubspace_eq, busemannSubspace_eq, hbus, inner_sub_right, hinner_q, hinner_w]
    ring

/-- **Lemma 2.6 (2)** (`main.tex:617-619`):
for any apartment `A(b)` and `p ∈ ℝⁿ`, the geodesic ray `γ(t) = apartmentMap b (p - t • 1)`
satisfies the exact Busemann identity `b_{-K^n}(y) = b_{-K^n}(x) + b_γ(y)` for all `y ∈ B(K^n)`. -/
theorem busemannFn_apartmentRay_negTop (b : Module.Basis (Fin n) K (Fin n → K))
    (p : EuclideanSpace ℝ (Fin n)) (y : EuclideanBuilding K n) :
    busemannNegTop K n y =
      busemannNegTop K n (apartmentMap b p) +
        busemannFn (apartmentRay b p (-indicatorVec Finset.univ)) y := by
  let π : Equiv.Perm (Fin n) := sortDescPerm (fun j => p j)
  have hπ_anti : Antitone (fun i : Fin n => p (π i)) := antitone_comp_sortDescPerm (fun j => p j)
  let F : CompleteFlag K n := CompleteFlag.ofBasis (b.reindex π.symm)
  induction y using EuclideanBuilding.ind with
  | h ry =>
    obtain ⟨c, σ, hY_c, hF_c⟩ := exists_common_apartment_basis_perm ry.flag F
    have hF_reindex : F = CompleteFlag.ofBasis (c.reindex σ) := by
      apply CompleteFlag.ext; funext m
      rw [hF_c m, CompleteFlag.ofBasis_subspace, Module.Basis.flag]
      congr 1; ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, Module.Basis.reindex_apply]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact ⟨σ r, hr, by simp⟩
      · rintro ⟨r, hr, rfl⟩; exact ⟨σ.symm r, by simpa using hr, rfl⟩
    let qVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ry.vec
    have hy_ap : mk ry = apartmentMap c qVec := mk_eq_apartmentMap_of_basis ry hY_c
    let w₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n => p (π (σ i))
    let negOne : EuclideanSpace ℝ (Fin n) := -indicatorVec Finset.univ
    have hray_ap : ∀ u : ℝ,
        apartmentRay b p negOne u = apartmentMap c (w₀ + u • negOne) := by
      intro u
      have hanti_b : Antitone (fun i : Fin n => (p + u • negOne) (π i)) := by
        intro i j hij
        simp only [PiLp.add_apply, PiLp.smul_apply, negOne, PiLp.neg_apply, indicatorVec,
          Finset.mem_univ, ↓reduceIte, smul_eq_mul, mul_neg, mul_one]
        linarith [hπ_anti hij]
      rw [apartmentRay_apply, apartmentMap_eq_of_antitone b (p + u • negOne) hanti_b]
      have hcoord : ∀ r : Fin n,
          (w₀ + u • negOne) (σ.symm r) = (p + u • negOne) (π r) := by
        intro r
        simp only [PiLp.add_apply, PiLp.smul_apply, negOne, PiLp.neg_apply, w₀, indicatorVec,
          Finset.mem_univ, ↓reduceIte, smul_eq_mul, Equiv.apply_symm_apply]
      have hanti_c : Antitone (fun r : Fin n => (w₀ + u • negOne) (σ.symm r)) := by
        intro i j hij; dsimp only; rw [hcoord i, hcoord j]; exact hanti_b hij
      rw [apartmentMap_eq_of_antitone c (w₀ + u • negOne) hanti_c, ofPair_eq, ofPair_eq]
      apply mk_eq_mk_of_rel
      refine ⟨funext fun r => (hcoord r).symm, fun i _ _ => ?_⟩
      change F.subspace i.succ = (CompleteFlag.ofBasis (c.reindex σ.symm.symm)).subspace i.succ
      rw [Equiv.symm_symm, hF_reindex]
    have hlim : Tendsto (fun u : ℝ =>
        (apartmentRay b p negOne).speed *
          (dist (mk ry) (apartmentRay b p negOne u) - (apartmentRay b p negOne).speed * u))
        atTop (𝓝 (-⟪negOne, qVec - w₀⟫_ℝ)) := by
      have heuc := tendsto_busemannFn_param (GeodesicRay.affine w₀ negOne) qVec
      rw [busemannFn_euclidean] at heuc
      refine heuc.congr' ?_
      filter_upwards with u
      simp only [GeodesicRay.affine_apply, GeodesicRay.affine_speed, apartmentRay_speed, hy_ap,
        hray_ap u, (isometry_apartmentMap c).dist_eq]
    have hbus := busemannFn_eq_of_tendsto (apartmentRay b p negOne) (mk ry) hlim
    have hsum_w : ∑ i : Fin n, w₀ i = ∑ i : Fin n, (apartmentMap b p).vec i := by
      have h1 : ∑ i : Fin n, w₀ i = ∑ j : Fin n, p j := by
        simpa [w₀] using Equiv.sum_comp (σ.trans π) (fun j : Fin n => p j)
      have h2 : ∑ i : Fin n, (apartmentMap b p).vec i = ∑ j : Fin n, p j := by
        rw [apartmentMap_eq_of_antitone b p hπ_anti, vec_ofPair]
        exact Equiv.sum_comp π (fun j : Fin n => p j)
      exact h1.trans h2.symm
    rw [busemannNegTop_eq, busemannNegTop_eq, hbus]
    dsimp only [negOne]
    rw [inner_neg_left, neg_neg, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [PiLp.sub_apply, indicatorVec, Finset.mem_univ, ↓reduceIte, star_trivial, mul_one,
      Finset.sum_sub_distrib, qVec, vec_mk, hsum_w]
    ring

/-- **Lemma 2.6 (1) as a Busemann subgradient**: for `α ≥ 0` and `S = span (b '' J)`, the scaled
apartment ray `γ(t) = apartmentMap b (p + (α t) • 1_J)` is a Busemann subgradient of `α • b_S`
at `x = apartmentMap b p`, with speed `α √(dim S) ≤ α √n`. -/
theorem isBusemannSubgradient_busemannSubspace (K_set : Set (EuclideanBuilding K n))
    {S : Submodule K (Fin n → K)} {b : Module.Basis (Fin n) K (Fin n → K)} {J : Finset (Fin n)}
    (hS : S = Submodule.span K (b '' (J : Set (Fin n))))
    (p : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 ≤ α) :
    IsBusemannSubgradient K_set (fun z => α * busemannSubspace S z) (apartmentMap b p)
      ((apartmentRay b p (indicatorVec J)).scale hα) := by
  refine ⟨by simp, fun y _ => ?_⟩
  dsimp only
  rw [busemannFn_scale, busemannFn_apartmentRay_indicator hS p y]
  linarith

/-- **Lemma 2.6 (2) as a Busemann subgradient**: for `α ≥ 0`, the scaled apartment ray
`γ(t) = apartmentMap b (p - (α t) • 1)` is a Busemann subgradient of `α • b_{-K^n}` at
`x = apartmentMap b p`, with speed `α √n`. -/
theorem isBusemannSubgradient_busemannNegTop (K_set : Set (EuclideanBuilding K n))
    (b : Module.Basis (Fin n) K (Fin n → K))
    (p : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 ≤ α) :
    IsBusemannSubgradient K_set (fun z => α * busemannNegTop K n z) (apartmentMap b p)
      ((apartmentRay b p (-indicatorVec Finset.univ)).scale hα) := by
  refine ⟨by simp, fun y _ => ?_⟩
  dsimp only
  rw [busemannFn_scale, busemannFn_apartmentRay_negTop b p y]
  linarith

/-- Every `α • b_S` (`α ≥ 0`) is horospherically convex on `B(K^n)`. -/
theorem isHorosphericallyConvex_busemannSubspace (K_set : Set (EuclideanBuilding K n))
    (S : Submodule K (Fin n → K)) {α : ℝ} (hα : 0 ≤ α) :
    IsHorosphericallyConvex K_set (fun z => α * busemannSubspace S z) := by
  intro x _
  induction x using EuclideanBuilding.ind with
  | h rx =>
    obtain ⟨Y, hY_S⟩ := CompleteFlag.exists_containing_subspace S
    obtain ⟨b, σ, hX, hY⟩ := exists_common_apartment_basis_perm rx.flag Y
    set k := Module.finrank K S
    have hk : k ≤ n := by simpa [Module.finrank_pi] using Submodule.finrank_le S
    let J : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (σ i).val < k
    have hS_span : S = Submodule.span K (b '' (J : Set (Fin n))) := by
      rw [← hY_S, hY ⟨k, Nat.lt_succ_of_le hk⟩]
      congr 2; ext i; simp [J, Fin.lt_def]
    let pVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 rx.vec
    have hx_ap : mk rx = apartmentMap b pVec := mk_eq_apartmentMap_of_basis rx hX
    rw [hx_ap]
    exact ⟨(apartmentRay b pVec (indicatorVec J)).scale hα,
      isBusemannSubgradient_busemannSubspace K_set hS_span pVec hα⟩

/-- Every `α • b_{-K^n}` (`α ≥ 0`) is horospherically convex on `B(K^n)`. -/
theorem isHorosphericallyConvex_busemannNegTop (K_set : Set (EuclideanBuilding K n))
    {α : ℝ} (hα : 0 ≤ α) :
    IsHorosphericallyConvex K_set (fun z => α * busemannNegTop K n z) := by
  intro x _
  induction x using EuclideanBuilding.ind with
  | h rx =>
    obtain ⟨b, hb⟩ := rx.flag.exists_basis
    let pVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 rx.vec
    have hx_ap : mk rx = apartmentMap b pVec := mk_eq_apartmentMap_of_basis rx hb
    rw [hx_ap]
    exact ⟨(apartmentRay b pVec (-indicatorVec Finset.univ)).scale hα,
      isBusemannSubgradient_busemannNegTop K_set b pVec hα⟩

end BusemannFormulas

/-! ### Lemma 2.7: The closed convex box `[0, c K^n]` -/

/-- The closed convex box `[0, c K^n] = {(p, X) ∈ B(K^n) | 0 ≤ p_i ≤ c}` (`main.tex:656`). -/
@[expose]
def buildingBox (K : Type*) [Field K] (n : ℕ) (c : ℝ) : Set (EuclideanBuilding K n) :=
  {x | ∀ i : Fin n, 0 ≤ x.vec i ∧ x.vec i ≤ c}

section BuildingBoxProps

variable {K : Type*} [Field K] {n : ℕ}

/-- `0 ∈ [0, c K^n]` whenever `0 ≤ c`. -/
theorem zero_mem_buildingBox {c : ℝ} (hc : 0 ≤ c) : zero K n ∈ buildingBox K n c :=
  fun _ => by rw [vec_zero]; exact ⟨le_rfl, hc⟩

/-- `[0, c K^n]` is nonempty whenever `0 ≤ c`. -/
theorem nonempty_buildingBox {c : ℝ} (hc : 0 ≤ c) : (buildingBox K n c).Nonempty :=
  ⟨zero K n, zero_mem_buildingBox hc⟩

/-- Coordinate extraction `x ↦ x.vec i` is 1-Lipschitz on `B(K^n)`. -/
theorem abs_vec_sub_le_dist (x y : EuclideanBuilding K n) (i : Fin n) :
    |x.vec i - y.vec i| ≤ dist x y := by
  have h1 : (x.vec i - y.vec i) ^ 2 ≤ ∑ j : Fin n, (x.vec j - y.vec j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x.vec j - y.vec j)) (Finset.mem_univ i)
  have h2 := h1.trans (sum_vec_sub_sq_le_dist_sq x y)
  rw [← sq_abs] at h2
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) dist_nonneg two_ne_zero).mp h2

/-- Coordinate extraction `x ↦ x.vec i` is continuous on `B(K^n)`. -/
theorem continuous_vec (i : Fin n) : Continuous (fun x : EuclideanBuilding K n => x.vec i) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_vec_sub_le_dist x y i).continuous

/-- **Lemma 2.7 (closedness)** (`lem:[0,cK^n]`, `main.tex:656-663`):
`[0, c K^n]` is closed in `B(K^n)`. -/
theorem isClosed_buildingBox (c : ℝ) : IsClosed (buildingBox K n c) := by
  have hEq : buildingBox K n c = ⋂ i : Fin n, (fun x : EuclideanBuilding K n => x.vec i) ⁻¹'
      Set.Icc 0 c := by
    ext x; simp [buildingBox, Set.mem_Icc]
  rw [hEq]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_vec i)

/-- **Lemma 2.7 (geodesic convexity)**: `[0, c K^n]` is geodesically convex in `B(K^n)`. -/
theorem isGeodesicallyConvex_buildingBox (c : ℝ) : IsGeodesicallyConvex (buildingBox K n c) := by
  intro x hx y hy t ht0 ht1 m hm
  obtain ⟨b, a₁, a₂, rfl, rfl⟩ := exists_apartment_containing_two x y
  -- Uniqueness of geodesic interpolants in CAT(0) spaces gives
  -- `m = apartmentMap b ((1 - t) • a₁ + t • a₂)`.
  let m' := apartmentMap b ((1 - t) • a₁ + t • a₂)
  have hdist0 : dist m' m = 0 := by
    have hd1 : dist m' (apartmentMap b a₁) =
        t * dist (apartmentMap b a₁) (apartmentMap b a₂) := by
      rw [(isometry_apartmentMap b).dist_eq, (isometry_apartmentMap b).dist_eq,
        dist_eq_norm, dist_eq_norm]
      have hsub : (1 - t) • a₁ + t • a₂ - a₁ = t • (a₂ - a₁) := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, norm_sub_rev]
    have hd2 : dist m' (apartmentMap b a₂) =
        (1 - t) * dist (apartmentMap b a₁) (apartmentMap b a₂) := by
      rw [(isometry_apartmentMap b).dist_eq, (isometry_apartmentMap b).dist_eq,
        dist_eq_norm, dist_eq_norm]
      have hsub : (1 - t) • a₁ + t • a₂ - a₂ = (1 - t) • (a₁ - a₂) := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have h1' := hm m'
    rw [hd1, hd2] at h1'
    have halg : (1 - t) * (t * dist (apartmentMap b a₁) (apartmentMap b a₂)) ^ 2 +
        t * ((1 - t) * dist (apartmentMap b a₁) (apartmentMap b a₂)) ^ 2 -
        t * (1 - t) * dist (apartmentMap b a₁) (apartmentMap b a₂) ^ 2 = 0 := by ring
    rw [halg] at h1'
    exact (sq_nonpos_iff _).mp h1'
  have hmm' : m = m' := (dist_eq_zero.mp hdist0).symm
  rw [hmm']
  -- Coordinates of `a₁` and `a₂` lie in `[0, c]`.
  have ha₁ : ∀ j : Fin n, 0 ≤ a₁ j ∧ a₁ j ≤ c := fun j => by
    let π₁ := sortDescPerm (fun i => a₁ i)
    have hvec : (apartmentMap b a₁).vec (π₁.symm j) = a₁ j := by
      rw [apartmentMap_eq_of_antitone b a₁ (antitone_comp_sortDescPerm _)]
      simp [π₁]
    rw [← hvec]
    exact hx (π₁.symm j)
  have ha₂ : ∀ j : Fin n, 0 ≤ a₂ j ∧ a₂ j ≤ c := fun j => by
    let π₂ := sortDescPerm (fun i => a₂ i)
    have hvec : (apartmentMap b a₂).vec (π₂.symm j) = a₂ j := by
      rw [apartmentMap_eq_of_antitone b a₂ (antitone_comp_sortDescPerm _)]
      simp [π₂]
    rw [← hvec]
    exact hy (π₂.symm j)
  intro i
  let πm := sortDescPerm (fun j => ((1 - t) • a₁ + t • a₂) j)
  have hvecm : m'.vec i = (1 - t) * a₁ (πm i) + t * a₂ (πm i) := by
    dsimp only [m']
    rw [apartmentMap_eq_of_antitone b ((1 - t) • a₁ + t • a₂)
      (π := πm) (antitone_comp_sortDescPerm _), vec_ofPair]
    simp
  rw [hvecm]
  have h1 := ha₁ (πm i)
  have h2 := ha₂ (πm i)
  constructor <;> nlinarith

/-- **Lemma 2.7 (diameter upper bound)**: for `0 ≤ c` and `x, y ∈ [0, c K^n]`,
`dist x y ≤ c * √n`. -/
theorem dist_le_of_mem_buildingBox {c : ℝ} (hc : 0 ≤ c) {x y : EuclideanBuilding K n}
    (hx : x ∈ buildingBox K n c) (hy : y ∈ buildingBox K n c) :
    dist x y ≤ c * Real.sqrt (n : ℝ) := by
  obtain ⟨b, a₁, a₂, rfl, rfl⟩ := exists_apartment_containing_two x y
  have ha₁ : ∀ j : Fin n, 0 ≤ a₁ j ∧ a₁ j ≤ c := fun j => by
    let π₁ := sortDescPerm (fun i => a₁ i)
    have hvec : (apartmentMap b a₁).vec (π₁.symm j) = a₁ j := by
      rw [apartmentMap_eq_of_antitone b a₁ (antitone_comp_sortDescPerm _)]; simp [π₁]
    rw [← hvec]; exact hx (π₁.symm j)
  have ha₂ : ∀ j : Fin n, 0 ≤ a₂ j ∧ a₂ j ≤ c := fun j => by
    let π₂ := sortDescPerm (fun i => a₂ i)
    have hvec : (apartmentMap b a₂).vec (π₂.symm j) = a₂ j := by
      rw [apartmentMap_eq_of_antitone b a₂ (antitone_comp_sortDescPerm _)]; simp [π₂]
    rw [← hvec]; exact hy (π₂.symm j)
  rw [(isometry_apartmentMap b).dist_eq, EuclideanSpace.dist_eq]
  have hsum : ∑ j : Fin n, dist (a₁ j) (a₂ j) ^ 2 ≤ c ^ 2 * (n : ℝ) := by
    calc ∑ j : Fin n, dist (a₁ j) (a₂ j) ^ 2
        ≤ ∑ _j : Fin n, c ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Real.dist_eq, sq_abs]
          have h1 := ha₁ j
          have h2 := ha₂ j
          nlinarith
      _ = c ^ 2 * (n : ℝ) := by simp [mul_comm]
  calc Real.sqrt (∑ j : Fin n, dist (a₁ j) (a₂ j) ^ 2)
      ≤ Real.sqrt (c ^ 2 * (n : ℝ)) := Real.sqrt_le_sqrt hsum
    _ = c * Real.sqrt (n : ℝ) := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- **Lemma 2.7 (exact diameter)** (`lem:[0,cK^n]`, `main.tex:656-663`):
for `0 ≤ c`, `Metric.diam (buildingBox K n c) = c * √n`. -/
theorem diam_buildingBox {c : ℝ} (hc : 0 ≤ c) :
    Metric.diam (buildingBox K n c) = c * Real.sqrt (n : ℝ) := by
  have hle : Metric.diam (buildingBox K n c) ≤ c * Real.sqrt (n : ℝ) :=
    Metric.diam_le_of_forall_dist_le (mul_nonneg hc (Real.sqrt_nonneg _))
      fun x hx y hy => dist_le_of_mem_buildingBox hc hx hy
  have hbdd : Bornology.IsBounded (buildingBox K n c) :=
    Metric.isBounded_iff.mpr ⟨c * Real.sqrt (n : ℝ),
      fun x hx y hy => dist_le_of_mem_buildingBox hc hx hy⟩
  let b := Pi.basisFun K (Fin n)
  let topPt : EuclideanBuilding K n := apartmentMap b (c • indicatorVec Finset.univ)
  have hzero_ap : zero K n = apartmentMap b 0 := by
    have hanti : Antitone (fun r : Fin n => (0 : EuclideanSpace ℝ (Fin n)) (Equiv.refl _ r)) :=
      antitone_const
    have h1 : zero K n = mk ⟨0, fun _ _ _ => le_rfl, CompleteFlag.standard K n⟩ :=
      (zero_eq (K := K) (n := n)).trans (ofPair_eq _ _ _)
    have h2 : apartmentMap b 0 =
        mk ⟨fun r => (0 : EuclideanSpace ℝ (Fin n)) (Equiv.refl _ r), hanti,
          CompleteFlag.ofBasis (b.reindex (Equiv.refl _).symm)⟩ :=
      (apartmentMap_eq_of_antitone b 0 hanti).trans (ofPair_eq _ _ _)
    rw [h1, h2]
    apply mk_eq_mk_of_rel
    exact ⟨funext fun _ => rfl, fun _ _ hlt => (lt_irrefl _ hlt).elim⟩
  have htop_mem : topPt ∈ buildingBox K n c := by
    intro i
    dsimp only [topPt]
    have hanti : Antitone (fun r : Fin n => (c • indicatorVec Finset.univ) (Equiv.refl _ r)) :=
      fun _ _ _ => by simp [indicatorVec]
    rw [apartmentMap_eq_of_antitone b (c • indicatorVec Finset.univ) hanti, vec_ofPair]
    simp [indicatorVec, hc]
  have hdist_top : dist (zero K n) topPt = c * Real.sqrt (n : ℝ) := by
    rw [hzero_ap, (isometry_apartmentMap b).dist_eq, dist_zero_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hc, norm_indicatorVec]
    simp
  have hge : c * Real.sqrt (n : ℝ) ≤ Metric.diam (buildingBox K n c) := by
    rw [← hdist_top]
    exact Metric.dist_le_diam_of_mem hbdd (zero_mem_buildingBox hc) htop_mem
  exact le_antisymm hle hge

theorem antitone_clamp (c : ℝ) {p : Fin n → ℝ} (hp : Antitone p) :
    Antitone (fun i => min c (max 0 (p i))) :=
  fun _ _ hij => min_le_min_left c (max_le_max_left 0 (hp hij))

/-- Coordinatewise clamping `p_i ↦ min c (max 0 p_i)` on `B(K^n)` (`main.tex:658`). -/
def clampBox (c : ℝ) (x : EuclideanBuilding K n) : EuclideanBuilding K n :=
  EuclideanBuilding.lift
    (fun r => ofPair (fun i => min c (max 0 (r.vec i))) (antitone_clamp c r.antitone) r.flag)
    (fun r₁ r₂ ⟨hvec, hflag⟩ => by
      rw [ofPair_eq, ofPair_eq]
      apply mk_eq_mk_of_rel
      refine ⟨funext fun i => ?_, fun i hi hlt => ?_⟩
      · dsimp only; rw [hvec]
      · have hlt_orig : r₁.vec ⟨i.val + 1, hi⟩ < r₁.vec i := by
          by_contra hnot
          have hle := not_lt.mp hnot
          have hclamp : min c (max 0 (r₁.vec i)) ≤ min c (max 0 (r₁.vec ⟨i.val + 1, hi⟩)) :=
            min_le_min_left c (max_le_max_left 0 hle)
          linarith
        exact hflag i hi hlt_orig)
    x

theorem clampBox_mk (c : ℝ) (r : BuildingRep K n) :
    clampBox c (mk r) =
      ofPair (fun i => min c (max 0 (r.vec i))) (antitone_clamp c r.antitone) r.flag := by
  unfold clampBox
  rw [EuclideanBuilding.lift_mk]

theorem clampBox_vec (c : ℝ) (x : EuclideanBuilding K n) (i : Fin n) :
    (clampBox c x).vec i = min c (max 0 (x.vec i)) := by
  induction x using EuclideanBuilding.ind with
  | h r => rw [clampBox_mk, vec_ofPair, vec_mk]

theorem clampBox_mem_buildingBox {c : ℝ} (hc : 0 ≤ c) (x : EuclideanBuilding K n) :
    clampBox c x ∈ buildingBox K n c := fun i => by
  rw [clampBox_vec]
  exact ⟨le_min hc (le_max_left 0 _), min_le_left c _⟩

/-- In any apartment `A(b)`, `clampBox c` acts coordinatewise on `a : ℝⁿ`. -/
theorem clampBox_apartmentMap (b : Module.Basis (Fin n) K (Fin n → K)) (c : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    clampBox c (apartmentMap b a) =
      apartmentMap b (WithLp.toLp 2 fun j : Fin n => min c (max 0 (a j))) := by
  let π := sortDescPerm (fun j => a j)
  have hπ := antitone_comp_sortDescPerm (fun j => a j)
  have hπ_clamp : Antitone (fun i : Fin n =>
      (WithLp.toLp 2 fun j : Fin n => min c (max 0 (a j))) (π i)) :=
    fun _ _ hij => min_le_min_left c (max_le_max_left 0 (hπ hij))
  rw [apartmentMap_eq_of_antitone b a hπ, ofPair_eq, clampBox_mk,
    apartmentMap_eq_of_antitone b _ hπ_clamp]

/-- **Lemma 2.7 (nearest-point projection formula)** (`lem:[0,cK^n]`, `main.tex:656-663`):
for `0 ≤ c`, the nearest-point projection of `(p, X)` onto `[0, c K^n]` is
`(min(c 1, max(0, p)), X)`. -/
theorem projConvex_buildingBox_eq {c : ℝ} (hc : 0 ≤ c) (x : EuclideanBuilding K n) :
    projConvex (isClosed_buildingBox (K := K) (n := n) c)
      (nonempty_buildingBox hc) (isGeodesicallyConvex_buildingBox c) x = clampBox c x := by
  symm
  refine eq_projConvex_of_dist_le _ _ _ (clampBox_mem_buildingBox hc x) fun y hy => ?_
  induction x using EuclideanBuilding.ind with
  | h rx =>
    obtain ⟨b, hb⟩ := rx.flag.exists_basis
    let pVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 rx.vec
    let cVec : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n => min c (max 0 (rx.vec i))
    have hx_ap : mk rx = apartmentMap b pVec := mk_eq_apartmentMap_of_basis rx hb
    have hcx_ap : clampBox c (mk rx) = apartmentMap b cVec := by
      rw [hx_ap, clampBox_apartmentMap]
    have hdist_clamp : dist (mk rx) (clampBox c (mk rx)) ^ 2 =
        ∑ i : Fin n, (rx.vec i - min c (max 0 (rx.vec i))) ^ 2 := by
      rw [hcx_ap, hx_ap, (isometry_apartmentMap b).dist_eq, EuclideanSpace.dist_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.dist_eq, sq_abs]
    have hcoord : ∀ i : Fin n,
        (rx.vec i - min c (max 0 (rx.vec i))) ^ 2 ≤ (rx.vec i - y.vec i) ^ 2 := by
      intro i
      obtain ⟨hy0, hyc⟩ := hy i
      by_cases h0 : rx.vec i ≤ 0
      · rw [max_eq_left h0, min_eq_right hc]
        nlinarith
      · push Not at h0
        rw [max_eq_right h0.le]
        by_cases hle : rx.vec i ≤ c
        · rw [min_eq_right hle]
          nlinarith [sq_nonneg (rx.vec i - y.vec i)]
        · push Not at hle
          rw [min_eq_left hle.le]
          nlinarith
    have hsq : dist (mk rx) (clampBox c (mk rx)) ^ 2 ≤ dist (mk rx) y ^ 2 :=
      (hdist_clamp.le.trans (Finset.sum_le_sum fun i _ => hcoord i)).trans
        (by simpa [vec_mk] using sum_vec_sub_sq_le_dist_sq (mk rx) y)
    exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp hsq

end BuildingBoxProps

end EuclideanBuilding

end Papers.arxiv_2608_13972
