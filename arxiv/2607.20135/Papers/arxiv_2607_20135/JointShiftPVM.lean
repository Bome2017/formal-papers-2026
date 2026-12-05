module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Dogon and Thomas Vidick,
   "Polynomial Hilbert-Schmidt stability of the lamplighter group",
   arXiv:2607.20135 (v1), https://arxiv.org/abs/2607.20135.
   Original paper copyright (c) 2026 Alon Dogon and Thomas Vidick, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map
public import Papers.arxiv_2607_20135.HilbertSchmidt
public import Papers.arxiv_2607_20135.PeriodicExtension
public import Papers.arxiv_2607_20135.LamplighterRep
public import Papers.arxiv_2607_20135.LampPreprocessing

import Mathlib.Tactic.NoncommRing

/-!
# Joint-Eigenspace PVM on the Full Shift and Approximate Equivariance

Construction of the finite joint-eigenspace projection-valued measure $\bar{E}$ on
$\{0, 1\}^{F_M}$ associated to pairwise commuting self-adjoint involutions $(B_i)_{i \in F_M}$,
its pushforward `jointShiftPVM` onto the full shift `ℤ → Bool` along the $(2M + 1)$-periodic
extension section `periodicWindowExt`, coordinate-zero eigenrelations, and $(M - 1, 4 M^2
\varepsilon')$-equivariance under `cantorShift` (inducing $(M - 1, 4 M^2 \varepsilon')$-invariance
of the trace probability measure), following Section 4.1 of Dogon–Vidick (`arXiv:2607.20135v1`).

## Main declarations

- `jointEigenAtom`, `jointEigenPVM`: joint-eigenspace projections $\bar{E}_x$ and finite PVM
  $\bar{E}$ on `symmWindow M → Bool`.
- `periodicWindowExt`: $(2M + 1)$-periodic extension section from `symmWindow M → Bool` to
  `ℤ → Bool`.
- `jointShiftPVM`: pushforward PVM $E$ on `ℤ → Bool`.
- `pvmLin_jointShiftPVM_windowCyl`, `pvmLin_jointShiftPVM_of_isWindowDefined`,
  `mul_pvmLin_jointShiftPVM_of_isWindowDefined`: cylinder and $M$-definable evaluations of $E$ and
  the coordinate-zero eigenrelation for $B_0$.
- `isApproxEquivariantPVM_jointShiftPVM`, `isApproxInvariantMeasure_pvmTraceMeasure_jointShiftPVM`:
  $(M - 1, 4 M^2 \varepsilon')$-equivariance of $E$ and invariance of `pvmTraceMeasure E`.

## Source correspondence

- `main_v1.tex` (`arXiv:2607.20135v1`):
  - Section 4.1 (`\label{sec:rep_to_meas_main_proof}`, lines 686–697) and Claim 4.5 (line 836):
    `jointEigenAtom`, `jointEigenPVM`, `periodicWindowExt`, `jointShiftPVM`,
    `pvmLin_jointShiftPVM_windowCyl`, `pvmLin_jointShiftPVM_of_isWindowDefined`,
    `mul_pvmLin_jointShiftPVM_of_isWindowDefined`.
  - Section 4.1, Lemma 4.2 (`\label{lem:mu-invariance}`, lines 699–733):
    `pvmLin_jointShiftPVM_windowCyl_sub_one`, `pvmLin_jointShiftPVM_cantorShift_windowCyl_sub_one`,
    `isApproxEquivariantPVM_jointShiftPVM`,
    `isApproxInvariantMeasure_pvmTraceMeasure_jointShiftPVM`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_20135

open scoped InnerProductSpace ComplexOrder ComplexConjugate

section JointEigenspacePVM

open MeasureTheory
open scoped ENNReal

section JointEigenAlg

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def signScalar (b : Bool) : ℂ := if b then -1 else 1

private noncomputable def signProj (R : H →ₗ[ℂ] H) (b : Bool) : H →ₗ[ℂ] H :=
  (2 : ℂ)⁻¹ • (1 + signScalar b • R)

private noncomputable def listEigenProd {ι : Type*} (L : List ι) (B : ι → (H →ₗ[ℂ] H))
    (x : ι → Bool) : H →ₗ[ℂ] H :=
  (L.map fun i ↦ signProj (B i) (x i)).prod

private lemma isStarProjection_signProj [FiniteDimensional ℂ H] {R : H →ₗ[ℂ] H}
    (hsa : IsSelfAdjoint R) (hsq : R ^ 2 = 1) (b : Bool) : IsStarProjection (signProj R b) := by
  rw [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint]
  refine ⟨?_, ?_⟩
  · have hmul : (1 + signScalar b • R) * (1 + signScalar b • R) =
        (2 : ℂ) • (1 + signScalar b • R) := by
      have hss : signScalar b * signScalar b = 1 := by cases b <;> norm_num [signScalar]
      have hR : R * R = 1 := by rw [← sq, hsq]
      calc (1 + signScalar b • R) * (1 + signScalar b • R)
          = 1 + signScalar b • R +
              (signScalar b • R + (signScalar b * signScalar b) • (R * R)) := by
            rw [add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm]
        _ = 1 + 1 + (signScalar b • R + signScalar b • R) := by rw [hss, hR, one_smul]; abel
        _ = (2 : ℂ) • (1 + signScalar b • R) := by rw [smul_add, ← two_smul ℂ, ← two_smul ℂ]
    dsimp [signProj]; rw [smul_mul_smul_comm, hmul, smul_smul]; congr 1; norm_num
  · dsimp [signProj]; rw [star_smul, star_add, star_one, star_smul, hsa.star_eq]
    cases b <;> norm_num [signScalar]

private lemma signProj_mul_eq_zero_of_ne {R : H →ₗ[ℂ] H} (hsq : R ^ 2 = 1) {b₁ b₂ : Bool}
    (hne : b₁ ≠ b₂) : signProj R b₁ * signProj R b₂ = 0 := by
  cases b₁ <;> cases b₂
  · exact absurd rfl hne
  · dsimp [signProj, signScalar]; rw [smul_mul_smul_comm, one_smul, neg_one_smul,
      show (1 + R) * (1 + -R) = 1 - R ^ 2 by noncomm_ring, hsq, sub_self, smul_zero]
  · dsimp [signProj, signScalar]; rw [smul_mul_smul_comm, one_smul, neg_one_smul,
      show (1 + -R) * (1 + R) = 1 - R ^ 2 by noncomm_ring, hsq, sub_self, smul_zero]
  · exact absurd rfl hne

private lemma signProj_false_add_true (R : H →ₗ[ℂ] H) : signProj R false + signProj R true = 1 := by
  dsimp [signProj, signScalar]
  rw [← smul_add, one_smul, neg_one_smul,
    show (1 : H →ₗ[ℂ] H) + R + (1 + -R) = (2 : ℂ) • 1 by rw [two_smul]; abel, smul_smul]; norm_num

private lemma mul_signProj {R : H →ₗ[ℂ] H} (hsq : R ^ 2 = 1) (b : Bool) :
    R * signProj R b = signScalar b • signProj R b := by
  cases b <;> dsimp [signProj, signScalar]
  · rw [one_smul, one_smul, mul_smul_comm, mul_add, mul_one, ← sq, hsq, add_comm]
  · rw [neg_one_smul, neg_one_smul, mul_smul_comm, ← smul_neg, mul_add, mul_one, mul_neg, ← sq,
      hsq]; congr 1; abel

private lemma commute_signProj {R₁ R₂ : H →ₗ[ℂ] H} (h : Commute R₁ R₂) (b₁ b₂ : Bool) :
    Commute (signProj R₁ b₁) (signProj R₂ b₂) :=
  (((Commute.one_left _).add_left
    ((Commute.one_right _).add_right (h.smul_left _ |>.smul_right _))).smul_left _).smul_right _

private lemma pairwise_commute_map_signProj {ι : Type*} {B : ι → (H →ₗ[ℂ] H)}
    (hB_comm : ∀ i j, Commute (B i) (B j)) (L : List ι) (x : ι → Bool) :
    (L.map fun i ↦ signProj (B i) (x i)).Pairwise Commute := by
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  exact fun i j _ _ _ ↦ commute_signProj (hB_comm L[i] L[j]) _ _

private lemma listEigenProd_perm {ι : Type*} {B : ι → (H →ₗ[ℂ] H)}
    (hB_comm : ∀ i j, Commute (B i) (B j)) {L₁ L₂ : List ι} (hp : L₁.Perm L₂) (x : ι → Bool) :
    listEigenProd L₁ B x = listEigenProd L₂ B x :=
  (hp.map _).prod_eq' (pairwise_commute_map_signProj hB_comm L₁ x)

private lemma listEigenProd_congr {ι : Type*} {L : List ι} {B : ι → (H →ₗ[ℂ] H)} {x y : ι → Bool}
    (h : ∀ i ∈ L, x i = y i) : listEigenProd L B x = listEigenProd L B y := by
  dsimp [listEigenProd]; congr 1; exact List.map_congr_left fun i hi ↦ by rw [h i hi]

private lemma commute_listEigenProd_right {ι : Type*} {B : ι → (H →ₗ[ℂ] H)}
    (hB_comm : ∀ i j, Commute (B i) (B j)) (j : ι) (b : Bool) (L : List ι) (x : ι → Bool) :
    Commute (signProj (B j) b) (listEigenProd L B x) := by
  refine Commute.list_prod_right _ _ fun P hP ↦ ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP; exact commute_signProj (hB_comm j i) b (x i)

private lemma isStarProjection_listEigenProd [FiniteDimensional ℂ H] {ι : Type*}
    {B : ι → (H →ₗ[ℂ] H)} (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_sq : ∀ i, B i ^ 2 = 1)
    (hB_comm : ∀ i j, Commute (B i) (B j)) (L : List ι) (x : ι → Bool) :
    IsStarProjection (listEigenProd L B x) := by
  induction L with
  | nil =>
    rw [listEigenProd, List.map_nil, List.prod_nil, isStarProjection_iff]
    exact ⟨IsIdempotentElem.one, IsSelfAdjoint.one _⟩
  | cons a L ih =>
    have hcons : listEigenProd (a :: L) B x = signProj (B a) (x a) * listEigenProd L B x := by
      simp [listEigenProd]
    have hP := isStarProjection_signProj (hB_sa a) (hB_sq a) (x a)
    have hc := (commute_listEigenProd_right hB_comm a (x a) L x).eq
    rw [hcons, isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint]
    refine ⟨?_, by rw [star_mul, ih.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq, hc]⟩
    rw [mul_assoc (signProj (B a) (x a)), ← mul_assoc (listEigenProd L B x), ← hc]
    simp only [mul_assoc, ← mul_assoc (signProj (B a) (x a)) (signProj (B a) (x a)),
      hP.isIdempotentElem.eq, ih.isIdempotentElem.eq]

private lemma listEigenProd_mul_eq_zero_of_exists_ne {ι : Type*} {B : ι → (H →ₗ[ℂ] H)}
    (hB_sq : ∀ i, B i ^ 2 = 1) (hB_comm : ∀ i j, Commute (B i) (B j))
    {L : List ι} {x y : ι → Bool} {i : ι} (hi : i ∈ L) (hne : x i ≠ y i) :
    listEigenProd L B x * listEigenProd L B y = 0 := by
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    have hx : listEigenProd (a :: L) B x = signProj (B a) (x a) * listEigenProd L B x := by
      simp [listEigenProd]
    have hy : listEigenProd (a :: L) B y = signProj (B a) (y a) * listEigenProd L B y := by
      simp [listEigenProd]
    have hc := (commute_listEigenProd_right hB_comm a (y a) L x).symm.eq
    have hreg : listEigenProd (a :: L) B x * listEigenProd (a :: L) B y =
        (signProj (B a) (x a) * signProj (B a) (y a)) *
          (listEigenProd L B x * listEigenProd L B y) := by
      calc listEigenProd (a :: L) B x * listEigenProd (a :: L) B y
          = (signProj (B a) (x a) * listEigenProd L B x) *
              (signProj (B a) (y a) * listEigenProd L B y) := by rw [hx, hy]
        _ = signProj (B a) (x a) *
              ((listEigenProd L B x * signProj (B a) (y a)) * listEigenProd L B y) := by
            simp only [mul_assoc]
        _ = signProj (B a) (x a) *
              ((signProj (B a) (y a) * listEigenProd L B x) * listEigenProd L B y) := by
            rw [hc]
        _ = (signProj (B a) (x a) * signProj (B a) (y a)) *
              (listEigenProd L B x * listEigenProd L B y) := by
            simp only [mul_assoc]
    rw [hreg]
    rcases List.mem_cons.mp hi with rfl | hiL
    · rw [signProj_mul_eq_zero_of_ne (hB_sq i) hne, zero_mul]
    · rw [ih hiL, mul_zero]

private lemma mul_listEigenProd {ι : Type*} {B : ι → (H →ₗ[ℂ] H)} (hB_sq : ∀ i, B i ^ 2 = 1)
    (hB_comm : ∀ i j, Commute (B i) (B j)) {L : List ι} {i : ι} (hi : i ∈ L) (x : ι → Bool) :
    B i * listEigenProd L B x = signScalar (x i) • listEigenProd L B x := by
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    have hcons : listEigenProd (a :: L) B x = signProj (B a) (x a) * listEigenProd L B x := by
      simp [listEigenProd]
    rw [hcons]
    rcases List.mem_cons.mp hi with rfl | hiL
    · rw [← mul_assoc, mul_signProj (hB_sq i), smul_mul_assoc]
    · have hcomm : Commute (B i) (signProj (B a) (x a)) :=
        ((Commute.one_right _).add_right ((hB_comm i a).smul_right _)).smul_right _
      rw [← mul_assoc, hcomm.eq, mul_assoc, ih hiL, mul_smul_comm]

private lemma list_eq_take_cons_drop {α : Type*} (L : List α) (k : Fin L.length) :
    L = L.take k.1 ++ L[k.1] :: L.drop (k.1 + 1) := by
  induction L with
  | nil => exact Fin.elim0 k
  | cons a tail ih =>
    cases k using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.val_succ, List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons,
        List.cons_append]
      exact congr_arg (a :: ·) (ih j)

private lemma sum_take_sub_drop_prod {α R : Type*} [Ring R] (f g : α → R) (L : List α) :
    ∑ k : Fin L.length,
        ((L.take k.1).map f).prod * (f L[k.1] - g L[k.1]) * ((L.drop (k.1 + 1)).map g).prod =
      (L.map f).prod - (L.map g).prod := by
  induction L with
  | nil => simp
  | cons a tail ih =>
    change ∑ k : Fin (tail.length + 1), _ = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, List.map_nil, List.prod_nil, one_mul,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero, Fin.val_succ,
      List.take_succ_cons, List.map_cons, List.prod_cons, List.getElem_cons_succ]
    have hmul : ∑ j : Fin tail.length,
        (f a * ((tail.take j.1).map f).prod) * (f tail[j.1] - g tail[j.1]) *
          ((tail.drop (j.1 + 1)).map g).prod =
        f a * ∑ j : Fin tail.length,
          ((tail.take j.1).map f).prod * (f tail[j.1] - g tail[j.1]) *
            ((tail.drop (j.1 + 1)).map g).prod := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]
    rw [hmul, ih]; noncomm_ring

private noncomputable def extListBool {ι : Type*} (L : List ι) (u : {i : ι // i ∈ L} → Bool)
    (i : ι) : Bool := by
  classical exact if hi : i ∈ L then u ⟨i, hi⟩ else false

private lemma sum_listEigenProd_extListBool_eq_one {ι : Type*} [DecidableEq ι]
    {B : ι → (H →ₗ[ℂ] H)} (L : List ι) (hL : L.Nodup) :
    ∑ u : {i : ι // i ∈ L} → Bool, listEigenProd L B (extListBool L u) = 1 := by
  classical
  induction L with
  | nil =>
    let f₀ : {i : ι // i ∈ ([] : List ι)} → Bool := fun i ↦ False.elim (List.not_mem_nil i.2)
    rw [Finset.sum_eq_single f₀]
    · simp [listEigenProd]
    · intro g _ hg; exact absurd (funext fun i ↦ False.elim (List.not_mem_nil i.2)) hg
    · intro h; exact absurd (Finset.mem_univ f₀) h
  | cons a L ih =>
    obtain ⟨haL, hL'⟩ := List.nodup_cons.mp hL
    let e : ({i : ι // i ∈ a :: L} → Bool) ≃ Bool × ({i : ι // i ∈ L} → Bool) :=
      { toFun := fun u ↦ (u ⟨a, List.mem_cons_self⟩, fun j ↦ u ⟨j.1, List.mem_cons_of_mem a j.2⟩)
        invFun := fun p k ↦
          if hk : k.1 = a then p.1 else p.2 ⟨k.1, (List.mem_cons.mp k.2).resolve_left hk⟩
        left_inv := fun u ↦ funext fun ⟨k, hk⟩ ↦ by by_cases hka : k = a <;> simp [hka]
        right_inv := fun ⟨b, u₀⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by
          simp [show j ≠ a from fun h ↦ haL (h ▸ hj)]) }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hterm (b : Bool) (u₀ : {i : ι // i ∈ L} → Bool) :
        listEigenProd (a :: L) B (extListBool (a :: L) (e.symm (b, u₀))) =
          signProj (B a) b * listEigenProd L B (extListBool L u₀) := by
      simp only [listEigenProd, List.map_cons, List.prod_cons]
      rw [show extListBool (a :: L) (e.symm (b, u₀)) a = b by simp [extListBool, e]]
      congr 2; refine List.map_congr_left fun j hj ↦ ?_
      have hj_ne : j ≠ a := fun h ↦ haL (h ▸ hj)
      simp [extListBool, e, hj_ne, hj]
    simp_rw [hterm, ← Finset.mul_sum, ih hL', mul_one, Fintype.sum_bool, add_comm,
      signProj_false_add_true]

private lemma sum_ite_listEigenProd_embedding {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {Lι : List ι} (hLι : Lι.Nodup) (hmemι : ∀ i, i ∈ Lι)
    {Lκ : List κ} (hLκ : Lκ.Nodup) (hmemκ : ∀ k, k ∈ Lκ)
    {B : ι → (H →ₗ[ℂ] H)} (hB_comm : ∀ i j, Commute (B i) (B j))
    (e : κ ↪ ι) (x : κ → Bool) :
    ∑ y : ι → Bool, (if ∀ k : κ, y (e k) = x k then listEigenProd Lι B y else 0) =
      listEigenProd Lκ (B ∘ e) x := by
  classical
  let L₁ : List ι := Lκ.map e
  let L₂ : List ι := Lι.filter fun i ↦ decide (i ∉ L₁)
  have hL₁_nd : L₁.Nodup := hLκ.map e.injective
  have hL₂_nd : L₂.Nodup := hLι.filter _
  have hL12_nd : (L₁ ++ L₂).Nodup := List.nodup_append.mpr
    ⟨hL₁_nd, hL₂_nd, fun a h1 b h2 hab ↦ by
      subst hab; have hf := (List.mem_filter.mp h2).2; simp only [decide_eq_true_eq] at hf
      exact hf h1⟩
  have hperm : Lι.Perm (L₁ ++ L₂) := by
    rw [List.perm_ext_iff_of_nodup hLι hL12_nd]; intro a
    rw [List.mem_append, List.mem_filter]
    exact ⟨fun ha ↦ (em (a ∈ L₁)).elim Or.inl fun hna ↦ Or.inr ⟨ha, decide_eq_true hna⟩,
      fun _ ↦ hmemι a⟩
  let x₀ : ι → Bool := fun i ↦ if h : ∃ k, e k = i then x h.choose else false
  have hx₀ (k : κ) : x₀ (e k) = x k := by
    have hex : ∃ k', e k' = e k := ⟨k, rfl⟩
    simp only [x₀, hex, ↓reduceDIte]; rw [e.injective hex.choose_spec]
  have hiff (y : ι → Bool) :
      (∀ k : κ, y (e k) = x k) ↔ ∀ i : {i : ι // i ∈ L₁}, y i.1 = x₀ i.1 := by
    refine ⟨fun h ⟨i, hi⟩ ↦ ?_, fun h k ↦ ?_⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi; rw [h k, hx₀ k]
    · exact (h ⟨e k, List.mem_map.mpr ⟨k, hmemκ k, rfl⟩⟩).trans (hx₀ k)
  let ePi : (ι → Bool) ≃ ({i : ι // i ∈ L₁} → Bool) × ({i : ι // ¬ (i ∈ L₁)} → Bool) :=
    Equiv.piEquivPiSubtypeProd (· ∈ L₁) (fun _ : ι ↦ Bool)
  let eRest : ({i : ι // i ∈ L₂} → Bool) ≃ ({i : ι // ¬ (i ∈ L₁)} → Bool) :=
    Equiv.piCongrLeft' (fun _ ↦ Bool)
      { toFun := fun j ↦ ⟨j.1, by simpa [L₂] using (List.mem_filter.mp j.2).2⟩
        invFun := fun j ↦ ⟨j.1, List.mem_filter.mpr ⟨hmemι j.1, decide_eq_true j.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let target : {i : ι // i ∈ L₁} → Bool := fun i ↦ x₀ i.1
  rw [← ePi.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hcond (u₁ : {i : ι // i ∈ L₁} → Bool) (u₂ : {i : ι // ¬ (i ∈ L₁)} → Bool) :
      (∀ k : κ, ePi.symm (u₁, u₂) (e k) = x k) ↔ u₁ = target := by
    rw [hiff, funext_iff]; refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · simpa [ePi, i.2, target] using h i
    · simpa [ePi, i.2, target] using h i
  have hsum_single (u₂ : {i : ι // ¬ (i ∈ L₁)} → Bool) :
      (∑ u₁ : {i : ι // i ∈ L₁} → Bool,
        if ∀ k : κ, ePi.symm (u₁, u₂) (e k) = x k then
          listEigenProd Lι B (ePi.symm (u₁, u₂)) else 0) =
      listEigenProd Lι B (ePi.symm (target, u₂)) := by
    have hcong : ∀ u₁ : {i : ι // i ∈ L₁} → Bool,
        (if ∀ k : κ, ePi.symm (u₁, u₂) (e k) = x k then
            listEigenProd Lι B (ePi.symm (u₁, u₂)) else 0) =
          if u₁ = target then listEigenProd Lι B (ePi.symm (u₁, u₂)) else 0 :=
      fun u₁ ↦ if_congr (hcond u₁ u₂) rfl rfl
    rw [Finset.sum_congr rfl fun u₁ _ ↦ hcong u₁, Finset.sum_ite_eq' Finset.univ target]
    simp only [Finset.mem_univ, ↓reduceIte]
  simp_rw [hsum_single]
  rw [← eRest.sum_comp]
  have hval (u : {i : ι // i ∈ L₂} → Bool) :
      listEigenProd Lι B (ePi.symm (target, eRest u)) =
        listEigenProd L₁ B x₀ * listEigenProd L₂ B (extListBool L₂ u) := by
    rw [listEigenProd_perm hB_comm hperm]
    simp only [listEigenProd, List.map_append, List.prod_append]
    congr 1
    · congr 1; exact List.map_congr_left fun i hi ↦ by
        simp [ePi, hi, target]
    · congr 1; refine List.map_congr_left fun i hi ↦ ?_
      have hi1 : i ∉ L₁ := by simpa [L₂] using (List.mem_filter.mp hi).2
      simp [ePi, eRest, hi1, extListBool, hi]
  simp_rw [hval, ← Finset.mul_sum, sum_listEigenProd_extListBool_eq_one L₂ hL₂_nd, mul_one]
  dsimp [listEigenProd, L₁]
  rw [List.map_map]; exact congr_arg List.prod (List.map_congr_left fun k _ ↦ by simp [hx₀ k])

private lemma sum_hsNorm_listEigenProd_sub_sq_le [FiniteDimensional ℂ H] {ι : Type*}
    [DecidableEq ι] (L : List ι) (hL_nd : L.Nodup) {B₁ B₂ : ι → (H →ₗ[ℂ] H)} {ε' : ℝ}
    (hB₁_sa : ∀ i, IsSelfAdjoint (B₁ i)) (hB₁_sq : ∀ i, B₁ i ^ 2 = 1)
    (hB₁_comm : ∀ i j, Commute (B₁ i) (B₁ j))
    (hB₂_sa : ∀ i, IsSelfAdjoint (B₂ i)) (hB₂_sq : ∀ i, B₂ i ^ 2 = 1)
    (hB₂_comm : ∀ i j, Commute (B₂ i) (B₂ j))
    (hmem : ∀ i, i ∈ L) [Fintype ι] (hdiff : ∀ i, LinearMap.hsNorm (B₁ i - B₂ i) ^ 2 ≤ ε') :
    ∑ x : ι → Bool, LinearMap.hsNorm (listEigenProd L B₁ x - listEigenProd L B₂ x) ^ 2 ≤
      (1 / 2) * (L.length : ℝ) ^ 2 * ε' := by
  classical
  let term (k : Fin L.length) (x : ι → Bool) : H →ₗ[ℂ] H :=
    ((L.take k.1).map fun i ↦ signProj (B₁ i) (x i)).prod *
      (signProj (B₁ L[k.1]) (x L[k.1]) - signProj (B₂ L[k.1]) (x L[k.1])) *
      ((L.drop (k.1 + 1)).map fun i ↦ signProj (B₂ i) (x i)).prod
  have hsemi (x : ι → Bool) :
      LinearMap.hsNorm (listEigenProd L B₁ x - listEigenProd L B₂ x) ^ 2 ≤
        (L.length : ℝ) * ∑ k : Fin L.length, LinearMap.hsNorm (term k x) ^ 2 := by
    rw [show listEigenProd L B₁ x - listEigenProd L B₂ x = ∑ k : Fin L.length, term k x from
      (sum_take_sub_drop_prod _ _ L).symm]
    simpa using LinearMap.hsNorm_sum_sq_le Finset.univ (fun k ↦ term k x)
  have hstep_k (k : Fin L.length) :
      ∑ x : ι → Bool, LinearMap.hsNorm (term k x) ^ 2 ≤ (1 / 2) * ε' := by
    let L₁ := L.take k.1; let a := L[k.1]; let L₂ := L.drop (k.1 + 1)
    have hsplit_L : L = L₁ ++ a :: L₂ := list_eq_take_cons_drop L k
    obtain ⟨hL₁_nd, htail_nd, hdisj_list⟩ := List.nodup_append.mp (hsplit_L ▸ hL_nd)
    obtain ⟨ha_not_L₂, hL₂_nd⟩ := List.nodup_cons.mp htail_nd
    have ha_not_L₁ : a ∉ L₁ := fun h ↦ hdisj_list a h a List.mem_cons_self rfl
    have hmem_part (i : ι) (h1 : i ∉ L₁) (ha_ne : i ≠ a) : i ∈ L₂ := by
      have hiL := hmem i
      rw [hsplit_L, List.mem_append, List.mem_cons] at hiL
      rcases hiL with h | (rfl | h)
      · exact absurd h h1
      · exact absurd rfl ha_ne
      · exact h
    let eSplit : (ι → Bool) ≃
        ({i : ι // i ∈ L₁} → Bool) × Bool × ({i : ι // i ∈ L₂} → Bool) :=
      { toFun := fun x ↦ (fun i ↦ x i.1, x a, fun i ↦ x i.1)
        invFun := fun p i ↦
          if h1 : i ∈ L₁ then p.1 ⟨i, h1⟩
          else if ha_eq : i = a then p.2.1
          else p.2.2 ⟨i, hmem_part i h1 ha_eq⟩
        left_inv := fun x ↦ funext fun i ↦ by
          by_cases h1 : i ∈ L₁
          · simp [h1]
          · by_cases ha_eq : i = a <;> simp [h1, ha_eq]
        right_inv := fun ⟨u₁, b, u₂⟩ ↦ Prod.ext (funext fun ⟨i, hi⟩ ↦ by simp [hi])
          (Prod.ext (by simp [ha_not_L₁]) (funext fun ⟨i, hi⟩ ↦ by
            have h1 : i ∉ L₁ := fun h ↦ hdisj_list i h i (List.mem_cons_of_mem a hi) rfl
            have ha_ne : i ≠ a := fun h ↦ ha_not_L₂ (h ▸ hi)
            simp [h1, ha_ne])) }
    let P_fam (u₁ : {i : ι // i ∈ L₁} → Bool) := listEigenProd L₁ B₁ (extListBool L₁ u₁)
    let Q_fam (u₂ : {i : ι // i ∈ L₂} → Bool) := listEigenProd L₂ B₂ (extListBool L₂ u₂)
    let Δ (b : Bool) : H →ₗ[ℂ] H := signProj (B₁ a) b - signProj (B₂ a) b
    have hterm_eq (u₁ : {i : ι // i ∈ L₁} → Bool) (b : Bool) (u₂ : {i : ι // i ∈ L₂} → Bool) :
        term k (eSplit.symm (u₁, b, u₂)) = P_fam u₁ * Δ b * Q_fam u₂ := by
      have hx₁ : listEigenProd L₁ B₁ (eSplit.symm (u₁, b, u₂)) = P_fam u₁ :=
        listEigenProd_congr fun i hi ↦ by
          simp only [eSplit, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte, extListBool]
      have hxa : eSplit.symm (u₁, b, u₂) a = b := by
        simp only [eSplit, Equiv.coe_fn_symm_mk, ha_not_L₁, ↓reduceDIte]
      have hx₂ : listEigenProd L₂ B₂ (eSplit.symm (u₁, b, u₂)) = Q_fam u₂ :=
        listEigenProd_congr fun i hi ↦ by
          have h1 : i ∉ L₁ := fun h ↦ hdisj_list i h i (List.mem_cons_of_mem a hi) rfl
          have ha_ne : i ≠ a := fun h ↦ ha_not_L₂ (h ▸ hi)
          simp only [eSplit, Equiv.coe_fn_symm_mk, h1, ha_ne, hi, ↓reduceDIte, extListBool]
      change listEigenProd L₁ B₁ (eSplit.symm (u₁, b, u₂)) *
        (signProj (B₁ a) (eSplit.symm (u₁, b, u₂) a) -
          signProj (B₂ a) (eSplit.symm (u₁, b, u₂) a)) *
        listEigenProd L₂ B₂ (eSplit.symm (u₁, b, u₂)) = _
      rw [hx₁, hxa, hx₂]
    have hP_orth : ((Finset.univ : Finset ({i : ι // i ∈ L₁} → Bool)) :
        Set ({i : ι // i ∈ L₁} → Bool)).Pairwise fun u v ↦ P_fam u * P_fam v = 0 := by
      intro u _ v _ huv
      obtain ⟨j, hj⟩ := Function.ne_iff.mp huv
      exact listEigenProd_mul_eq_zero_of_exists_ne hB₁_sq hB₁_comm j.2
        (by simpa [extListBool, j.2] using hj)
    have hQ_orth : ((Finset.univ : Finset ({i : ι // i ∈ L₂} → Bool)) :
        Set ({i : ι // i ∈ L₂} → Bool)).Pairwise fun u v ↦ Q_fam u * Q_fam v = 0 := by
      intro u _ v _ huv
      obtain ⟨j, hj⟩ := Function.ne_iff.mp huv
      exact listEigenProd_mul_eq_zero_of_exists_ne hB₂_sq hB₂_comm j.2
        (by simpa [extListBool, j.2] using hj)
    have hswap (b : Bool) :
        ∑ u₁ : {i : ι // i ∈ L₁} → Bool, ∑ u₂ : {i : ι // i ∈ L₂} → Bool,
          LinearMap.hsNorm (P_fam u₁ * Δ b * Q_fam u₂) ^ 2 =
          (1 / 4) * LinearMap.hsNorm (B₁ a - B₂ a) ^ 2 := by
      rw [← LinearMap.hsNorm_sq_eq_sum_sum_block Finset.univ Finset.univ
        (fun u _ ↦ isStarProjection_listEigenProd hB₁_sa hB₁_sq hB₁_comm L₁ _)
        hP_orth (sum_listEigenProd_extListBool_eq_one L₁ hL₁_nd)
        (fun u _ ↦ isStarProjection_listEigenProd hB₂_sa hB₂_sq hB₂_comm L₂ _)
        hQ_orth (sum_listEigenProd_extListBool_eq_one L₂ hL₂_nd) (Δ b)]
      have heq : Δ b = ((2 : ℂ)⁻¹ * signScalar b) • (B₁ a - B₂ a) := by
        dsimp [Δ, signProj]; rw [← smul_sub, add_sub_add_left_eq_sub, ← smul_sub, smul_smul]
      rw [heq, LinearMap.hsNorm_smul,
        show ‖(2 : ℂ)⁻¹ * signScalar b‖ = 1 / 2 by cases b <;> norm_num [signScalar]]; ring
    rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hterm_eq]
    rw [Finset.sum_comm]; simp_rw [hswap, Fintype.sum_bool]
    linarith [hdiff a]
  calc
    ∑ x : ι → Bool, LinearMap.hsNorm (listEigenProd L B₁ x - listEigenProd L B₂ x) ^ 2
      ≤ (L.length : ℝ) * ∑ k : Fin L.length, ∑ x : ι → Bool, LinearMap.hsNorm (term k x) ^ 2 := by
        refine (Finset.sum_le_sum fun x _ ↦ hsemi x).trans_eq ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (L.length : ℝ) * ∑ _ : Fin L.length, (1 / 2) * ε' :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hstep_k k) (by positivity)
    _ = (1 / 2) * (L.length : ℝ) ^ 2 * ε' := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

end JointEigenAlg

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Joint-eigenspace projection atom
$\bar{E}_x = \prod_{i \in F_M} \frac{1 + (-1)^{x_i} B_i}{2}$ associated to a family
$B : F_M \to \mathrm{End}_{\mathbb{C}}(H)$ and a pattern $x : F_M \to \mathrm{Bool}$. -/
noncomputable def jointEigenAtom {M : ℕ} (B : symmWindow M → (H →ₗ[ℂ] H))
    (x : symmWindow M → Bool) : H →ₗ[ℂ] H :=
  (((Finset.univ : Finset (symmWindow M)).sort (· ≤ ·)).map fun i ↦
    (2 : ℂ)⁻¹ • (1 + (if x i then (-1 : ℂ) else 1) • B i)).prod

/-- Definitional unfolding of `jointEigenAtom`. -/
lemma jointEigenAtom_def {M : ℕ} (B : symmWindow M → (H →ₗ[ℂ] H)) (x : symmWindow M → Bool) :
    jointEigenAtom B x =
      (((Finset.univ : Finset (symmWindow M)).sort (· ≤ ·)).map fun i ↦
        (2 : ℂ)⁻¹ • (1 + (if x i then (-1 : ℂ) else 1) • B i)).prod := by rfl

private lemma jointEigenAtom_eq_list {M : ℕ} (B : symmWindow M → (H →ₗ[ℂ] H))
    (x : symmWindow M → Bool) :
    jointEigenAtom B x =
      listEigenProd ((Finset.univ : Finset (symmWindow M)).sort (· ≤ ·)) B x := rfl

/-- Distinct patterns give orthogonal joint-eigenspace projections. -/
theorem jointEigenAtom_mul_eq_zero_of_ne {M : ℕ} {B : symmWindow M → (H →ₗ[ℂ] H)}
    (hB_sq : ∀ i, B i ^ 2 = 1) (hB_comm : ∀ i j, Commute (B i) (B j))
    {x y : symmWindow M → Bool} (hne : x ≠ y) :
    jointEigenAtom B x * jointEigenAtom B y = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact listEigenProd_mul_eq_zero_of_exists_ne hB_sq hB_comm
    ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ i)) hi

/-- The joint-eigenspace projections sum to the identity operator. -/
theorem sum_jointEigenAtom_eq_one {M : ℕ} (B : symmWindow M → (H →ₗ[ℂ] H)) :
    ∑ x : symmWindow M → Bool, jointEigenAtom B x = 1 := by
  classical
  let L := (Finset.univ : Finset (symmWindow M)).sort (· ≤ ·)
  have hmem (i : symmWindow M) : i ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ i)
  let e : ({i : symmWindow M // i ∈ L} → Bool) ≃ (symmWindow M → Bool) :=
    { toFun := fun u i ↦ u ⟨i, hmem i⟩
      invFun := fun x j ↦ x j.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hconv : (∑ u : {i : symmWindow M // i ∈ L} → Bool, listEigenProd L B (extListBool L u)) =
      ∑ x : symmWindow M → Bool, jointEigenAtom B x := by
    rw [← e.symm.sum_comp]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [jointEigenAtom_eq_list]
    exact listEigenProd_congr fun i hi ↦ by simp [extListBool, e, hi]
  convert hconv.symm.trans (sum_listEigenProd_extListBool_eq_one L (Finset.sort_nodup _ _))

/-- Joint-eigenvalue relation $B_i \bar{E}_x = (-1)^{x_i} \bar{E}_x$. -/
theorem mul_jointEigenAtom {M : ℕ} {B : symmWindow M → (H →ₗ[ℂ] H)} (hB_sq : ∀ i, B i ^ 2 = 1)
    (hB_comm : ∀ i j, Commute (B i) (B j)) (i : symmWindow M) (x : symmWindow M → Bool) :
    B i * jointEigenAtom B x = (if x i then (-1 : ℂ) else 1) • jointEigenAtom B x :=
  mul_listEigenProd hB_sq hB_comm ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ i)) x

section JointEigenProps

variable [FiniteDimensional ℂ H]

/-- For commuting self-adjoint involutions $B$, every `jointEigenAtom B x` is a self-adjoint
projection. -/
theorem isStarProjection_jointEigenAtom {M : ℕ} {B : symmWindow M → (H →ₗ[ℂ] H)}
    (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_sq : ∀ i, B i ^ 2 = 1)
    (hB_comm : ∀ i j, Commute (B i) (B j)) (x : symmWindow M → Bool) :
    IsStarProjection (jointEigenAtom B x) :=
  isStarProjection_listEigenProd hB_sa hB_sq hB_comm _ x

/-- Finite projection-valued measure $\bar{E}$ on $\{0, 1\}^{F_M}$ (`symmWindow M → Bool`)
assigning $\sum_{x \in S} \bar{E}_x$ to each measurable subset $S$. -/
noncomputable def jointEigenPVM {M : ℕ} (B : symmWindow M → (H →ₗ[ℂ] H))
    (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_sq : ∀ i, B i ^ 2 = 1)
    (hB_comm : ∀ i j, Commute (B i) (B j)) :
    TauCeti.ProjValMeasure (symmWindow M → Bool) H where
  proj S _ := (∑ x : symmWindow M → Bool, S.indicator (jointEigenAtom B) x).toContinuousLinearMap
  diag ξ := ∑ x : symmWindow M → Bool,
    ENNReal.ofReal (‖jointEigenAtom B x ξ‖ ^ 2) • Measure.dirac x
  diag_finite ξ := ⟨by
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.sum_lt_top.mpr fun x _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  inner_proj S hS ξ := by
    classical
    have hinner (x : symmWindow M → Bool) :
        ⟪ξ, jointEigenAtom B x ξ⟫_ℂ = ((‖jointEigenAtom B x ξ‖ ^ 2 : ℝ) : ℂ) := by
      have hp := isStarProjection_jointEigenAtom hB_sa hB_sq hB_comm x
      calc ⟪ξ, jointEigenAtom B x ξ⟫_ℂ
          = ⟪ξ, (_root_.LinearMap.adjoint (jointEigenAtom B x) * jointEigenAtom B x) ξ⟫_ℂ := by
            rw [← _root_.LinearMap.star_eq_adjoint, hp.isSelfAdjoint.star_eq,
              hp.isIdempotentElem.eq]
        _ = ⟪jointEigenAtom B x ξ, jointEigenAtom B x ξ⟫_ℂ := by
            rw [Module.End.mul_eq_comp, _root_.LinearMap.comp_apply,
              _root_.LinearMap.adjoint_inner_right]
        _ = ((‖jointEigenAtom B x ξ‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K]; norm_cast
    simp only [_root_.LinearMap.coe_toContinuousLinearMap', _root_.LinearMap.sum_apply, inner_sum,
      FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hS]
    rw [ENNReal.toReal_sum fun x _ ↦ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by by_cases hx : x ∈ S <;> simp [hx])).ne, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ S <;> simp [hx, hinner x]
  proj_univ := by ext ξ; simp [sum_jointEigenAtom_eq_one]
  proj_inter S₁ S₂ _ _ := by
    classical
    ext ξ
    have hop : (∑ x, S₁.indicator (jointEigenAtom B) x) *
          (∑ y, S₂.indicator (jointEigenAtom B) y) =
        ∑ x, (S₁ ∩ S₂).indicator (jointEigenAtom B) x := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single x]
      · have hp := (isStarProjection_jointEigenAtom hB_sa hB_sq hB_comm x).isIdempotentElem.eq
        by_cases h1 : x ∈ S₁ <;> by_cases h2 : x ∈ S₂ <;> simp [h1, h2, hp]
      · intro y _ hyx
        by_cases h1 : x ∈ S₁ <;> by_cases h2 : y ∈ S₂ <;>
          simp [h1, h2, jointEigenAtom_mul_eq_zero_of_ne hB_sq hB_comm hyx.symm]
      · intro h; exact absurd (Finset.mem_univ x) h
    change (∑ x, S₁.indicator (jointEigenAtom B) x)
        ((∑ y, S₂.indicator (jointEigenAtom B) y) ξ) = _
    rw [← mul_apply_eq_comp, hop]; rfl

/-- Evaluation of `pvmLin` on `jointEigenPVM`. -/
@[simp] theorem pvmLin_jointEigenPVM {M : ℕ} (B : symmWindow M → (H →ₗ[ℂ] H))
    (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_sq : ∀ i, B i ^ 2 = 1)
    (hB_comm : ∀ i j, Commute (B i) (B j)) (S : Set (symmWindow M → Bool)) (hS : MeasurableSet S) :
    pvmLin (jointEigenPVM B hB_sa hB_sq hB_comm) S hS =
      ∑ x : symmWindow M → Bool, S.indicator (jointEigenAtom B) x := by
  rw [pvmLin_def]; ext ξ; rfl

end JointEigenProps

/-- Remainder representative `(k + M) % (2 M + 1) - M` lies in `symmWindow M`. -/
lemma modWindow_mem_symmWindow (M : ℕ) (k : ℤ) :
    (k + (M : ℤ)) % (2 * (M : ℤ) + 1) - (M : ℤ) ∈ symmWindow M := by
  have h0 : 0 ≤ (k + (M : ℤ)) % (2 * (M : ℤ) + 1) := Int.emod_nonneg _ (by omega)
  have h1 : (k + (M : ℤ)) % (2 * (M : ℤ) + 1) < 2 * (M : ℤ) + 1 :=
    Int.emod_lt_of_pos _ (by omega)
  rw [mem_symmWindow_iff]; omega

/-- The $(2M + 1)$-periodic extension section $\{0, 1\}^{F_M} \to \{0, 1\}^{\mathbb{Z}}$ sending
$x$ to the $(2M + 1)$-periodic configuration agreeing with $x$ on $F_M$. -/
def periodicWindowExt (M : ℕ) (x : symmWindow M → Bool) (k : ℤ) : Bool :=
  x ⟨(k + (M : ℤ)) % (2 * (M : ℤ) + 1) - (M : ℤ), modWindow_mem_symmWindow M k⟩

/-- Definitional unfolding of `periodicWindowExt`. -/
lemma periodicWindowExt_def (M : ℕ) (x : symmWindow M → Bool) :
    periodicWindowExt M x = fun k ↦
      x ⟨(k + (M : ℤ)) % (2 * (M : ℤ) + 1) - (M : ℤ), modWindow_mem_symmWindow M k⟩ := by rfl

/-- Pointwise evaluation of `periodicWindowExt`. -/
@[simp, grind =] theorem periodicWindowExt_apply (M : ℕ) (x : symmWindow M → Bool) (k : ℤ) :
    periodicWindowExt M x k =
      x ⟨(k + (M : ℤ)) % (2 * (M : ℤ) + 1) - (M : ℤ), modWindow_mem_symmWindow M k⟩ := by rfl

/-- Restricting `periodicWindowExt M x` back to `symmWindow M` recovers `x`. -/
@[simp, grind =] theorem windowProj_periodicWindowExt (M : ℕ) (x : symmWindow M → Bool) :
    windowProj M (periodicWindowExt M x) = x := by
  ext ⟨i, hi⟩
  rw [windowProj_apply, periodicWindowExt_apply]
  have hi' := mem_symmWindow_iff.mp hi
  congr 1; apply Subtype.ext; dsimp
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; ring

/-- Every `periodicWindowExt M x` has period dividing $2 M + 1$ under `cantorShift`. -/
theorem periodicWindowExt_mem_periodicSet (M : ℕ) (x : symmWindow M → Bool) :
    periodicWindowExt M x ∈ periodicSet cantorShift (2 * M + 1) := by
  rw [mem_periodicSet_iff_exists_nat]
  refine ⟨2 * M + 1, by omega, le_rfl, funext fun k ↦ ?_⟩
  rw [cantorShift_zpow_apply, periodicWindowExt_apply, periodicWindowExt_apply]
  congr 1; apply Subtype.ext; dsimp
  rw [show k - (2 * (M : ℤ) + 1) + (M : ℤ) =
    (k + (M : ℤ)) + (-1) * (2 * (M : ℤ) + 1) by ring, Int.add_mul_emod_self_right]

/-- Continuity of `periodicWindowExt M`. -/
@[fun_prop] theorem continuous_periodicWindowExt (M : ℕ) : Continuous (periodicWindowExt M) :=
  continuous_pi fun _ ↦ continuous_apply _

/-- Measurability of `periodicWindowExt M`. -/
@[fun_prop] theorem measurable_periodicWindowExt (M : ℕ) : Measurable (periodicWindowExt M) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

section JointShiftPVM

variable [FiniteDimensional ℂ H]

/-- Pushforward projection-valued measure $E$ on the full shift `ℤ → Bool` obtained from
`jointEigenPVM` along `periodicWindowExt M`. -/
noncomputable def jointShiftPVM {M : ℕ} (B : symmWindow M → (H →ₗ[ℂ] H))
    (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_sq : ∀ i, B i ^ 2 = 1)
    (hB_comm : ∀ i j, Commute (B i) (B j)) :
    TauCeti.ProjValMeasure (ℤ → Bool) H :=
  (jointEigenPVM B hB_sa hB_sq hB_comm).map (periodicWindowExt M) (measurable_periodicWindowExt M)

/-- Definitional unfolding of `jointShiftPVM`. -/
lemma jointShiftPVM_def {M : ℕ} (B : symmWindow M → (H →ₗ[ℂ] H))
    (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_sq : ∀ i, B i ^ 2 = 1)
    (hB_comm : ∀ i j, Commute (B i) (B j)) :
    jointShiftPVM B hB_sa hB_sq hB_comm =
      (jointEigenPVM B hB_sa hB_sq hB_comm).map (periodicWindowExt M)
        (measurable_periodicWindowExt M) := by rfl

private lemma pvmLin_jointShiftPVM_apply {M : ℕ} (B : symmWindow M → (H →ₗ[ℂ] H))
    (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_sq : ∀ i, B i ^ 2 = 1)
    (hB_comm : ∀ i j, Commute (B i) (B j)) (s : Set (ℤ → Bool)) (hs : MeasurableSet s) :
    pvmLin (jointShiftPVM B hB_sa hB_sq hB_comm) s hs =
      ∑ x : symmWindow M → Bool, (periodicWindowExt M ⁻¹' s).indicator (jointEigenAtom B) x := by
  rw [pvmLin_def, jointShiftPVM_def, TauCeti.ProjValMeasure.map_proj, ← pvmLin_def,
    pvmLin_jointEigenPVM]

/-- Evaluation of `jointShiftPVM` on a generalized $M$-cylinder `windowCylSet A`. -/
theorem pvmLin_jointShiftPVM_windowCylSet {M : ℕ} (B : symmWindow M → (H →ₗ[ℂ] H))
    (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_sq : ∀ i, B i ^ 2 = 1)
    (hB_comm : ∀ i j, Commute (B i) (B j)) (A : Set (symmWindow M → Bool)) :
    pvmLin (jointShiftPVM B hB_sa hB_sq hB_comm) (windowCylSet A) (measurableSet_windowCylSet A) =
      ∑ x : symmWindow M → Bool, A.indicator (jointEigenAtom B) x := by
  classical
  rw [pvmLin_jointShiftPVM_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmem : periodicWindowExt M x ∈ windowCylSet A ↔ x ∈ A := by
    rw [mem_windowCylSet_iff, windowProj_periodicWindowExt]
  rw [Set.indicator_apply, Set.indicator_apply, Set.mem_preimage, hmem]

/-- Evaluation of `jointShiftPVM` on a single $M$-cylinder:
$E_{\llbracket x \rrbracket} = \bar{E}_x$. -/
@[simp] theorem pvmLin_jointShiftPVM_windowCyl {M : ℕ} (B : symmWindow M → (H →ₗ[ℂ] H))
    (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_sq : ∀ i, B i ^ 2 = 1)
    (hB_comm : ∀ i j, Commute (B i) (B j)) (x : symmWindow M → Bool) :
    pvmLin (jointShiftPVM B hB_sa hB_sq hB_comm) (windowCyl x) (measurableSet_windowCyl x) =
      jointEigenAtom B x := by
  classical
  rw [pvmLin_congr _ (windowCylSet_singleton x).symm _ (measurableSet_windowCylSet {x}),
    pvmLin_jointShiftPVM_windowCylSet]; simp [Set.indicator_apply]

/-- Evaluation of `jointShiftPVM` on any $M$-defined subset $s \subseteq \{0, 1\}^{\mathbb{Z}}$:
$E_s = \sum_{x \in \pi_M(s)} \bar{E}_x$. -/
theorem pvmLin_jointShiftPVM_of_isWindowDefined {M : ℕ} (B : symmWindow M → (H →ₗ[ℂ] H))
    (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_sq : ∀ i, B i ^ 2 = 1)
    (hB_comm : ∀ i j, Commute (B i) (B j)) {s : Set (ℤ → Bool)} (hs : IsWindowDefined M s) :
    pvmLin (jointShiftPVM B hB_sa hB_sq hB_comm) s hs.measurableSet =
      ∑ x : symmWindow M → Bool, (windowProj M '' s).indicator (jointEigenAtom B) x := by
  rw [pvmLin_congr _ hs.windowCylSet_image.symm _ (measurableSet_windowCylSet _),
    pvmLin_jointShiftPVM_windowCylSet]

/-- Coordinate-zero eigenrelation on an $M$-defined set $s$: if $z_0 = c$ for all $z \in s$, then
$B_0 E_s = (-1)^c E_s$. -/
theorem mul_pvmLin_jointShiftPVM_of_isWindowDefined {M : ℕ} (B : symmWindow M → (H →ₗ[ℂ] H))
    (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_sq : ∀ i, B i ^ 2 = 1)
    (hB_comm : ∀ i j, Commute (B i) (B j)) {s : Set (ℤ → Bool)} (hs : IsWindowDefined M s)
    {c : Bool} (hc : ∀ z ∈ s, z 0 = c) :
    B ⟨0, zero_mem_symmWindow M⟩ *
        pvmLin (jointShiftPVM B hB_sa hB_sq hB_comm) s hs.measurableSet =
      (if c then (-1 : ℂ) else 1) •
        pvmLin (jointShiftPVM B hB_sa hB_sq hB_comm) s hs.measurableSet := by
  classical
  rw [pvmLin_jointShiftPVM_of_isWindowDefined B hB_sa hB_sq hB_comm hs, Finset.mul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ windowProj M '' s
  · rw [Set.indicator_of_mem hx]
    obtain ⟨z, hz, rfl⟩ := hx
    rw [mul_jointEigenAtom hB_sq hB_comm, windowProj_apply, hc z hz]
  · simp [Set.indicator_of_notMem hx]

/-- Marginal product formula for `jointShiftPVM` on an $(M - 1)$-cylinder
$\llbracket x \rrbracket$. -/
theorem pvmLin_jointShiftPVM_windowCyl_sub_one {M : ℕ} (B : symmWindow M → (H →ₗ[ℂ] H))
    (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_sq : ∀ i, B i ^ 2 = 1)
    (hB_comm : ∀ i j, Commute (B i) (B j)) (x : symmWindow (M - 1) → Bool) :
    pvmLin (jointShiftPVM B hB_sa hB_sq hB_comm) (windowCyl x) (measurableSet_windowCyl x) =
      jointEigenAtom (fun i : symmWindow (M - 1) ↦ B ⟨i.1, symmWindow_mono (Nat.sub_le M 1) i.2⟩)
        x := by
  classical
  let emb : symmWindow (M - 1) ↪ symmWindow M :=
    { toFun := fun i ↦ ⟨i.1, symmWindow_mono (Nat.sub_le M 1) i.2⟩
      inj' := fun i j h ↦ Subtype.ext (by simpa using congr_arg Subtype.val h) }
  have hmem (y : symmWindow M → Bool) :
      periodicWindowExt M y ∈ windowCyl x ↔ ∀ i : symmWindow (M - 1), y (emb i) = x i := by
    rw [mem_windowCyl_iff, funext_iff]; refine forall_congr' fun i ↦ ?_
    have hi : periodicWindowExt M y i.1 = y (emb i) := by
      have h0 := congr_fun (windowProj_periodicWindowExt M y) (emb i)
      rwa [windowProj_apply] at h0
    rw [windowProj_apply, hi]
  rw [pvmLin_jointShiftPVM_apply]
  have hind (y : symmWindow M → Bool) :
      (periodicWindowExt M ⁻¹' windowCyl x).indicator (jointEigenAtom B) y =
        if ∀ i : symmWindow (M - 1), y (emb i) = x i then
          listEigenProd ((Finset.univ : Finset (symmWindow M)).sort (· ≤ ·)) B y else 0 := by
    rw [Set.indicator_apply, Set.mem_preimage, hmem y, jointEigenAtom_eq_list]
    exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp_rw [hind]
  exact sum_ite_listEigenProd_embedding (Finset.sort_nodup _ _)
    (fun i ↦ (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ i)) (Finset.sort_nodup _ _)
    (fun i ↦ (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ i)) hB_comm emb x

/-- Marginal product formula for `jointShiftPVM` on a shifted $(M - 1)$-cylinder
$\alpha \llbracket x \rrbracket$ (`cantorShift '' windowCyl x`) when $1 \le M$. -/
theorem pvmLin_jointShiftPVM_cantorShift_windowCyl_sub_one {M : ℕ} (hM : 1 ≤ M)
    (B : symmWindow M → (H →ₗ[ℂ] H)) (hB_sa : ∀ i, IsSelfAdjoint (B i))
    (hB_sq : ∀ i, B i ^ 2 = 1) (hB_comm : ∀ i j, Commute (B i) (B j))
    (x : symmWindow (M - 1) → Bool) :
    pvmLin (jointShiftPVM B hB_sa hB_sq hB_comm) (cantorShift '' windowCyl x)
        (measurableSet_homeomorph_image_windowCyl cantorShift x) =
      jointEigenAtom (fun i : symmWindow (M - 1) ↦ B ⟨i.1 + 1, add_one_mem_symmWindow hM i.2⟩)
        x := by
  classical
  let emb : symmWindow (M - 1) ↪ symmWindow M :=
    { toFun := fun i ↦ ⟨i.1 + 1, add_one_mem_symmWindow hM i.2⟩
      inj' := fun i j h ↦ Subtype.ext (by have := congr_arg Subtype.val h; dsimp at this; omega) }
  have hmem (y : symmWindow M → Bool) :
      periodicWindowExt M y ∈ cantorShift '' windowCyl x ↔
        ∀ i : symmWindow (M - 1), y (emb i) = x i := by
    rw [← cantorShift.preimage_symm, Set.mem_preimage, mem_windowCyl_iff, funext_iff]
    refine forall_congr' fun i ↦ ?_
    have hi : periodicWindowExt M y (i.1 + 1) = y (emb i) := by
      have h0 := congr_fun (windowProj_periodicWindowExt M y) (emb i)
      rwa [windowProj_apply] at h0
    rw [windowProj_apply, cantorShift_symm_apply, hi]
  rw [pvmLin_jointShiftPVM_apply]
  have hind (y : symmWindow M → Bool) :
      (periodicWindowExt M ⁻¹' (cantorShift '' windowCyl x)).indicator (jointEigenAtom B) y =
        if ∀ i : symmWindow (M - 1), y (emb i) = x i then
          listEigenProd ((Finset.univ : Finset (symmWindow M)).sort (· ≤ ·)) B y else 0 := by
    rw [Set.indicator_apply, Set.mem_preimage, hmem y, jointEigenAtom_eq_list]
    exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp_rw [hind]
  exact sum_ite_listEigenProd_embedding (Finset.sort_nodup _ _)
    (fun i ↦ (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ i)) (Finset.sort_nodup _ _)
    (fun i ↦ (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ i)) hB_comm emb x

private lemma star_mul_list_prod_mul_of_mem_unitary {T : H →ₗ[ℂ] H}
    (hT : T ∈ unitary (H →ₗ[ℂ] H)) (L : List (H →ₗ[ℂ] H)) :
    star T * L.prod * T = (L.map fun X ↦ star T * X * T).prod := by
  induction L with
  | nil => simp only [List.prod_nil, List.map_nil, mul_one, Unitary.star_mul_self_of_mem hT]
  | cons A tail ih =>
    simp only [List.prod_cons, List.map_cons, ← ih]
    calc star T * (A * tail.prod) * T
        = star T * A * (T * star T) * tail.prod * T := by
            rw [Unitary.mul_star_self_of_mem hT]; simp only [mul_one, mul_assoc]
      _ = star T * A * T * (star T * tail.prod * T) := by simp only [mul_assoc]

/-- Approximate $(M - 1, 4 M^2 \varepsilon')$-equivariance of `jointShiftPVM` under `cantorShift`
when $1 \le M$ and $T^* B_i T$ approximates $B_{i + 1}$ within $\varepsilon'$ in squared
Hilbert–Schmidt norm on $F_{M - 1}$. -/
theorem isApproxEquivariantPVM_jointShiftPVM {M : ℕ} (hM : 1 ≤ M) {T : H →ₗ[ℂ] H}
    (hT : T ∈ unitary (H →ₗ[ℂ] H)) {B : symmWindow M → (H →ₗ[ℂ] H)}
    (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_sq : ∀ i, B i ^ 2 = 1)
    (hB_comm : ∀ i j, Commute (B i) (B j)) {ε' : ℝ}
    (hshift : ∀ i : symmWindow (M - 1), LinearMap.hsNorm
      (star T * B ⟨i.1, symmWindow_mono (Nat.sub_le M 1) i.2⟩ * T -
        B ⟨i.1 + 1, add_one_mem_symmWindow hM i.2⟩) ^ 2 ≤ ε') :
    IsApproxEquivariantPVM cantorShift (M - 1) (4 * (M : ℝ) ^ 2 * ε') T
      (jointShiftPVM B hB_sa hB_sq hB_comm) := by
  have hε' : 0 ≤ ε' := (sq_nonneg _).trans (hshift ⟨0, zero_mem_symmWindow (M - 1)⟩)
  rw [isApproxEquivariantPVM_iff]; refine ⟨hT, ?_⟩
  let B_sub : symmWindow (M - 1) → (H →ₗ[ℂ] H) :=
    fun i ↦ B ⟨i.1, symmWindow_mono (Nat.sub_le M 1) i.2⟩
  let B₁ : symmWindow (M - 1) → (H →ₗ[ℂ] H) :=
    fun i ↦ B ⟨i.1 + 1, add_one_mem_symmWindow hM i.2⟩
  let B₂ : symmWindow (M - 1) → (H →ₗ[ℂ] H) := fun i ↦ star T * B_sub i * T
  have hconj_mul (X Y : H →ₗ[ℂ] H) :
      (star T * X * T) * (star T * Y * T) = star T * (X * Y) * T := by
    calc (star T * X * T) * (star T * Y * T)
        = star T * X * (T * star T) * Y * T := by simp only [mul_assoc]
      _ = star T * (X * Y) * T := by
        rw [Unitary.mul_star_self_of_mem hT]; simp only [mul_one, mul_assoc]
  have hB₂_sa (i) : IsSelfAdjoint (B₂ i) := by
    dsimp [B₂]; rw [IsSelfAdjoint, star_mul, star_mul, star_star, (hB_sa _).star_eq, mul_assoc]
  have hB₂_sq (i) : B₂ i ^ 2 = 1 := by
    dsimp [B₂]; rw [sq, hconj_mul, ← sq, hB_sq _, mul_one, Unitary.star_mul_self_of_mem hT]
  have hB₂_comm (i j) : Commute (B₂ i) (B₂ j) := by
    rw [commute_iff_eq]; dsimp [B₂]; rw [hconj_mul, hconj_mul, (hB_comm _ _).eq]
  have hconj_atom (x : symmWindow (M - 1) → Bool) :
      star T * jointEigenAtom B_sub x * T = jointEigenAtom B₂ x := by
    rw [jointEigenAtom_def, jointEigenAtom_def, star_mul_list_prod_mul_of_mem_unitary hT,
      List.map_map]
    congr 1; refine List.map_congr_left fun i _ ↦ ?_
    dsimp [Function.comp_def, B₂]
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one,
      Unitary.star_mul_self_of_mem hT, mul_smul_comm, smul_mul_assoc]
  let L := (Finset.univ : Finset (symmWindow (M - 1))).sort (· ≤ ·)
  have hrew (x : symmWindow (M - 1) → Bool) :
      pvmLin (jointShiftPVM B hB_sa hB_sq hB_comm) (cantorShift '' windowCyl x)
          (measurableSet_homeomorph_image_windowCyl cantorShift x) -
        star T * pvmLin (jointShiftPVM B hB_sa hB_sq hB_comm) (windowCyl x)
          (measurableSet_windowCyl x) * T =
        listEigenProd L B₁ x - listEigenProd L B₂ x := by
    rw [pvmLin_jointShiftPVM_cantorShift_windowCyl_sub_one hM B hB_sa hB_sq hB_comm x,
      pvmLin_jointShiftPVM_windowCyl_sub_one B hB_sa hB_sq hB_comm x, hconj_atom x]; rfl
  simp_rw [hrew]
  have htele : ∑ x : symmWindow (M - 1) → Bool,
      LinearMap.hsNorm (listEigenProd L B₁ x - listEigenProd L B₂ x) ^ 2 ≤
      (1 / 2) * (L.length : ℝ) ^ 2 * ε' :=
    sum_hsNorm_listEigenProd_sub_sq_le L (Finset.sort_nodup _ _)
      (fun i ↦ hB_sa _) (fun i ↦ hB_sq _) (fun i j ↦ hB_comm _ _)
      hB₂_sa hB₂_sq hB₂_comm (fun i ↦ (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ i))
      (fun i ↦ by rw [LinearMap.hsNorm_sub_comm]; exact hshift i)
  have hlen : (L.length : ℝ) ≤ 2 * (M : ℝ) := by
    rw [show L.length = Fintype.card (symmWindow (M - 1)) by simp [L], Fintype.card_coe,
      card_symmWindow]
    exact_mod_cast (show 2 * (M - 1) + 1 ≤ 2 * M by omega)
  have hlen_sq : (L.length : ℝ) ^ 2 ≤ 4 * (M : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hlen 2).trans_eq (by ring)
  nlinarith [sq_nonneg (M : ℝ)]

/-- Approximate $(M - 1, 4 M^2 \varepsilon')$-invariance of the normalized trace probability
measure $\mu = \mathrm{pvmTraceMeasure}(E)$ of `jointShiftPVM` on a nontrivial Hilbert space $H$. -/
theorem isApproxInvariantMeasure_pvmTraceMeasure_jointShiftPVM [Nontrivial H] {M : ℕ} (hM : 1 ≤ M)
    {T : H →ₗ[ℂ] H} (hT : T ∈ unitary (H →ₗ[ℂ] H)) {B : symmWindow M → (H →ₗ[ℂ] H)}
    (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_sq : ∀ i, B i ^ 2 = 1)
    (hB_comm : ∀ i j, Commute (B i) (B j)) {ε' : ℝ}
    (hshift : ∀ i : symmWindow (M - 1), LinearMap.hsNorm
      (star T * B ⟨i.1, symmWindow_mono (Nat.sub_le M 1) i.2⟩ * T -
        B ⟨i.1 + 1, add_one_mem_symmWindow hM i.2⟩) ^ 2 ≤ ε') :
    IsApproxInvariantMeasure cantorShift (M - 1) (4 * (M : ℝ) ^ 2 * ε')
      (pvmTraceMeasure (jointShiftPVM B hB_sa hB_sq hB_comm)) :=
  (isApproxEquivariantPVM_jointShiftPVM hM hT hB_sa hB_sq hB_comm hshift).isApproxInvariantMeasure

end JointShiftPVM

section JointShiftWitness

private lemma toEuclideanLin_mul_eq'' {d : ℕ} (A B : _root_.Matrix (Fin d) (Fin d) ℂ) :
    _root_.Matrix.toEuclideanLin (A * B) =
      _root_.Matrix.toEuclideanLin A * _root_.Matrix.toEuclideanLin B := by
  rw [Module.End.mul_eq_comp]
  exact _root_.Matrix.toLpLin_mul_same 2 A B

private lemma star_toEuclideanLin_eq'' {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ) :
    star (_root_.Matrix.toEuclideanLin A) = _root_.Matrix.toEuclideanLin (star A) := by
  rw [_root_.LinearMap.star_eq_adjoint,
    ← _root_.Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← _root_.Matrix.star_eq_conjTranspose]

/-- Unconditional, non-degenerate finite-dimensional witness on `EuclideanSpace ℂ (Fin 2)` with
$M = 1$, non-scalar commuting self-adjoint involutions $B$ ($B_0 = \mathrm{diag}(1, -1)$,
$B_1 = \mathrm{diag}(-1, 1)$), coordinate-swap unitary $T$ ($e_0 \leftrightarrow e_1$), and
$\varepsilon' = 1 / 8$, instantiating `isApproxEquivariantPVM_jointShiftPVM`,
`IsApproxEquivariantPVM.isApproxInvariantMeasure`, and
`isApproxInvariantMeasure_pvmTraceMeasure_jointShiftPVM`. -/
theorem witness_jointShiftPVM_and_traceMeasure :
    ∃ (B : symmWindow 1 →
        (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))
      (hB_sa : ∀ i, IsSelfAdjoint (B i))
      (hB_sq : ∀ i, B i ^ 2 = 1)
      (hB_comm : ∀ i j, Commute (B i) (B j))
      (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (ε' : ℝ),
      T ∈ unitary (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      B ⟨0, zero_mem_symmWindow 1⟩ ≠ 1 ∧
      B ⟨0, zero_mem_symmWindow 1⟩ ≠ -1 ∧
      B ⟨1, mem_symmWindow_iff.mpr (by omega)⟩ ≠ B ⟨0, zero_mem_symmWindow 1⟩ ∧
      T ≠ 1 ∧
      0 < ε' ∧
      IsApproxEquivariantPVM cantorShift (1 - 1) (4 * ((1 : ℕ) : ℝ) ^ 2 * ε') T
        (jointShiftPVM B hB_sa hB_sq hB_comm) ∧
      IsApproxInvariantMeasure cantorShift (1 - 1) (4 * ((1 : ℕ) : ℝ) ^ 2 * ε')
        (pvmTraceMeasure (jointShiftPVM B hB_sa hB_sq hB_comm)) ∧
      IsApproxInvariantMeasure cantorShift (1 - 1) (4 * ((1 : ℕ) : ℝ) ^ 2 * (0 : ℝ))
        (pvmTraceMeasure (jointShiftPVM B hB_sa hB_sq hB_comm)) := by
  let BM : symmWindow 1 → _root_.Matrix (Fin 2) (Fin 2) ℂ := fun i ↦
    _root_.Matrix.diagonal (if i.1 = 1 then ![-1, 1] else ![1, -1])
  let TM : _root_.Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let B : symmWindow 1 → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun i ↦ _root_.Matrix.toEuclideanLin (BM i)
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    _root_.Matrix.toEuclideanLin TM
  have hB_sa : ∀ i, IsSelfAdjoint (B i) := fun i ↦ by
    rw [IsSelfAdjoint, star_toEuclideanLin_eq'']
    congr 1; rw [_root_.Matrix.star_eq_conjTranspose, _root_.Matrix.diagonal_conjTranspose]
    congr 1; ext k; by_cases hi : i.1 = 1 <;> fin_cases k <;> simp [hi]
  have hB_sq : ∀ i, B i ^ 2 = 1 := fun i ↦ by
    rw [sq]
    change _root_.Matrix.toEuclideanLin (BM i) * _root_.Matrix.toEuclideanLin (BM i) = 1
    rw [← toEuclideanLin_mul_eq'']
    have hsq : BM i * BM i = 1 := by
      dsimp [BM]; rw [_root_.Matrix.diagonal_mul_diagonal, ← _root_.Matrix.diagonal_one]
      congr 1; ext k; by_cases hi : i.1 = 1 <;> fin_cases k <;> simp [hi]
    rw [hsq, _root_.Matrix.toLpLin_one 2]; rfl
  have hB_comm : ∀ i j, Commute (B i) (B j) := fun i j ↦ by
    rw [commute_iff_eq]
    change _root_.Matrix.toEuclideanLin (BM i) * _root_.Matrix.toEuclideanLin (BM j) =
      _root_.Matrix.toEuclideanLin (BM j) * _root_.Matrix.toEuclideanLin (BM i)
    rw [← toEuclideanLin_mul_eq'', ← toEuclideanLin_mul_eq'']
    congr 1; dsimp [BM]
    rw [_root_.Matrix.diagonal_mul_diagonal, _root_.Matrix.diagonal_mul_diagonal]
    congr 1; ext k; exact mul_comm _ _
  have hstar_TM : star TM = TM := by
    rw [_root_.Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [TM]
  have hTM_sq : TM * TM = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [TM, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  have hT : T ∈ unitary (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [Unitary.mem_iff, star_toEuclideanLin_eq'', hstar_TM]
    change _root_.Matrix.toEuclideanLin TM * _root_.Matrix.toEuclideanLin TM = 1 ∧
      _root_.Matrix.toEuclideanLin TM * _root_.Matrix.toEuclideanLin TM = 1
    rw [← toEuclideanLin_mul_eq'', hTM_sq, _root_.Matrix.toLpLin_one 2]
    exact ⟨rfl, rfl⟩
  have hB0_ne_one : B ⟨0, zero_mem_symmWindow 1⟩ ≠ 1 := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp
      (_root_.LinearMap.congr_fun h (EuclideanSpace.single 1 (1 : ℂ)))) 1
    simp [B, BM, _root_.Matrix.toLpLin_apply] at h1
    norm_num at h1
  have hB0_ne_neg_one : B ⟨0, zero_mem_symmWindow 1⟩ ≠ -1 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp
      (_root_.LinearMap.congr_fun h (EuclideanSpace.single 0 (1 : ℂ)))) 0
    simp [B, BM, _root_.Matrix.toLpLin_apply] at h0
    norm_num at h0
  have hB1_ne_B0 :
      B ⟨1, mem_symmWindow_iff.mpr (by omega)⟩ ≠ B ⟨0, zero_mem_symmWindow 1⟩ := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp
      (_root_.LinearMap.congr_fun h (EuclideanSpace.single 0 (1 : ℂ)))) 0
    simp [B, BM, _root_.Matrix.toLpLin_apply] at h0
    norm_num at h0
  have hT_ne_one : T ≠ 1 := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp
      (_root_.LinearMap.congr_fun h (EuclideanSpace.single 0 (1 : ℂ)))) 1
    simp [T, TM, _root_.Matrix.toLpLin_apply] at h1
  have hshift_zero : ∀ i : symmWindow (1 - 1), LinearMap.hsNorm
      (star T * B ⟨i.1, symmWindow_mono (Nat.sub_le 1 1) i.2⟩ * T -
        B ⟨i.1 + 1, add_one_mem_symmWindow (le_refl 1) i.2⟩) ^ 2 ≤ (0 : ℝ) := fun i ↦ by
    have hi0 : i.1 = 0 := by have hi := mem_symmWindow_iff.mp i.2; omega
    have hzero : star T * B ⟨i.1, symmWindow_mono (Nat.sub_le 1 1) i.2⟩ * T -
        B ⟨i.1 + 1, add_one_mem_symmWindow (le_refl 1) i.2⟩ = 0 := by
      dsimp [T, B]
      rw [star_toEuclideanLin_eq'', ← toEuclideanLin_mul_eq'', ← toEuclideanLin_mul_eq'', ← map_sub]
      have hm : star TM * BM ⟨i.1, symmWindow_mono (Nat.sub_le 1 1) i.2⟩ * TM -
          BM ⟨i.1 + 1, add_one_mem_symmWindow (le_refl 1) i.2⟩ = 0 := by
        rw [hstar_TM]
        ext k l
        simp only [_root_.Matrix.sub_apply, _root_.Matrix.mul_apply, Fin.sum_univ_two,
          _root_.Matrix.zero_apply]
        fin_cases k <;> fin_cases l <;> simp [TM, BM, hi0]
      rw [hm, map_zero]
    rw [hzero, LinearMap.hsNorm_zero]; norm_num
  have hshift_eps : ∀ i : symmWindow (1 - 1), LinearMap.hsNorm
      (star T * B ⟨i.1, symmWindow_mono (Nat.sub_le 1 1) i.2⟩ * T -
        B ⟨i.1 + 1, add_one_mem_symmWindow (le_refl 1) i.2⟩) ^ 2 ≤ (1 / 8 : ℝ) :=
    fun i ↦ (hshift_zero i).trans (by norm_num)
  have heq := isApproxEquivariantPVM_jointShiftPVM (le_refl 1) hT hB_sa hB_sq hB_comm hshift_eps
  exact ⟨B, hB_sa, hB_sq, hB_comm, T, (1 / 8 : ℝ), hT, hB0_ne_one, hB0_ne_neg_one, hB1_ne_B0,
    hT_ne_one, by norm_num, heq, heq.isApproxInvariantMeasure,
    isApproxInvariantMeasure_pvmTraceMeasure_jointShiftPVM (le_refl 1) hT hB_sa hB_sq hB_comm
      hshift_zero⟩

end JointShiftWitness

end JointEigenspacePVM

end Papers.arxiv_2607_20135
