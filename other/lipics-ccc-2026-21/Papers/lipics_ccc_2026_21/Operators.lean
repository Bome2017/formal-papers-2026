module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Cohen, Itay Cohen, "Wide Replacement
   Products Meet Gray Codes: Toward Optimal Small-Bias Sets", lipics-ccc-2026-21, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.21. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2026_21.Defs
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Orthogonal Decomposition, Operator Norms, and Spectral Lemmas

Orthogonal projection calculus, operator norm bounds, and spectral contraction lemmas (Lemmas 6,
8, 9 and Corollary 7) for the wide replacement product operators from Cohen and Cohen
(LIPIcs CCC 2026), *Wide Replacement Products Meet Gray Codes: Toward Optimal Small-Bias Sets*.

## Main definitions

* `Papers.lipics_ccc_2026_21.avgG`, `avgCoord`, `coordProj`: explicit register averaging and
  coordinate projection operators on `WideSpace V Λ s`.

## Main results

* Explicit projections & decompositions: `projPar_eq_avgG`, `projPerp_eq_id_sub_avgG`,
  `projPerpS_eq_noncommProd`, `sum_projPerpS_eq_id`, `projPerpSG_eq_comp`,
  `mem_subspaceWithoutPair_iff`, `projWithoutPair_eq_sum`, `projWithoutPair_eq_avgCoord_comp`,
  `mem_subspacePMPerp_iff`, `mem_subspacePMPerpG_iff`.
* Operator norms & spectral lemmas: `norm_opH_le_one`, `norm_opG_apply`, `norm_opG_le_one`,
  `norm_opPi_le_one`, `norm_letterOp_le_one`, `norm_wordOp_le_one`, Lemmas 6, 8, 9, Corollary 7.
* Averaging commutation: `opH_comm_avgCoord`, `opPi_comm_avgCoord`, `opG_comm_avgCoord`.
-/

public section

namespace Papers.lipics_ccc_2026_21

open Finset
open scoped BigOperators RealInnerProductSpace

section PrivateHelpers

private lemma inner_wideSpace_eq {V Λ : Type*} {s : ℕ} [Fintype V] [Fintype Λ]
    (f h : WideSpace V Λ s) :
    ⟪f, h⟫ = ∑ g : V, ∑ x : Fin s → Λ, f (g, x) * h (g, x) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_wideSpace_eq {V Λ : Type*} {s : ℕ} [Fintype V] [Fintype Λ]
    (f : WideSpace V Λ s) :
    ‖f‖ ^ 2 = ∑ g : V, ∑ x : Fin s → Λ, (f (g, x)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs]

private lemma updateCoordInvolution {Λ : Type*} {s : ℕ} (i : Fin s) :
    Function.Involutive (fun p : (Fin s → Λ) × Λ ↦ (Function.update p.1 i p.2, p.1 i)) := by
  intro p
  ext1
  · ext j; by_cases hj : j = i <;> simp [hj]
  · simp

private lemma update_add_eq {Λ : Type*} [Add Λ] {s : ℕ} (x c : Fin s → Λ) (i : Fin s) (a : Λ) :
    Function.update x i a + c = Function.update (x + c) i (a + c i) := by
  ext j; by_cases hj : j = i <;> simp [hj]

private lemma opGInvolution {V Λ : Type*} {s : ℕ} (G : Cslib.RotationMap V Λ) (i : Fin s) :
    Function.Involutive (fun p : V × (Fin s → Λ) ↦
      ((G.rot (p.1, p.2 i)).1, Function.update p.2 i (G.rot (p.1, p.2 i)).2)) := by
  intro p
  ext1
  · simp only [Function.update_self, Prod.mk.eta, G.rot_rot]
  · ext j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self, Prod.mk.eta, G.rot_rot]
    · simp [hj]

private lemma card_mul_sum_eq_sum_sum_update {Λ : Type*} {s : ℕ} [Fintype Λ]
    (i : Fin s) (F : (Fin s → Λ) → ℝ) :
    (Fintype.card Λ : ℝ) * ∑ x : Fin s → Λ, F x =
      ∑ x : Fin s → Λ, ∑ a : Λ, F (Function.update x i a) := by
  have h1 : (Fintype.card Λ : ℝ) * ∑ x : Fin s → Λ, F x =
      ∑ p : (Fin s → Λ) × Λ, F p.1 := by
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h1]
  trans ∑ p : (Fin s → Λ) × Λ, F (Function.update p.1 i p.2)
  · refine Fintype.sum_equiv (updateCoordInvolution (Λ := Λ) i).toPerm _ _ fun p ↦ ?_
    simp only [Function.Involutive.coe_toPerm]
    congr 1; ext j; by_cases hj : j = i <;> simp [hj]
  · exact Fintype.sum_prod_type _

private lemma sum_eq_zero_of_sum_update_eq_zero {Λ : Type*} {s : ℕ} [Fintype Λ] [Nonempty Λ]
    (i : Fin s) {F : (Fin s → Λ) → ℝ}
    (hF : ∀ x : Fin s → Λ, ∑ a : Λ, F (Function.update x i a) = 0) :
    ∑ x : Fin s → Λ, F x = 0 := by
  have hmul : (Fintype.card Λ : ℝ) * ∑ x : Fin s → Λ, F x = 0 := by
    rw [card_mul_sum_eq_sum_sum_update i F]; simp [hF]
  exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private lemma sum_expect_mul_eq_of_involutive {α β : Type*} [Fintype α] [Fintype β]
    {e : α × β → α × β} (he : Function.Involutive e) (u v : α → ℝ) :
    ∑ x : α, (𝔼 b : β, u (e (x, b)).1) * v x = ∑ x : α, u x * (𝔼 b : β, v (e (x, b)).1) := by
  have hL : ∑ x : α, (𝔼 b : β, u (e (x, b)).1) * v x =
      (∑ p : α × β, u (e p).1 * v p.1) / (Fintype.card β : ℝ) := by
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, div_mul_eq_mul_div,
      ← Finset.sum_div, Finset.sum_mul]; rw [Fintype.sum_prod_type]
  have hR : ∑ x : α, u x * (𝔼 b : β, v (e (x, b)).1) =
      (∑ p : α × β, u p.1 * v (e p).1) / (Fintype.card β : ℝ) := by
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, mul_div_assoc',
      ← Finset.sum_div, Finset.mul_sum]; rw [Fintype.sum_prod_type]
  rw [hL, hR]
  congr 1
  exact Fintype.sum_equiv he.toPerm _ _ fun p ↦ by
    simp only [Function.Involutive.coe_toPerm, he p]

private lemma sum_sub_expect_eq_zero {α : Type*} [Fintype α] (u : α → ℝ) :
    ∑ a : α, (u a - 𝔼 b : α, u b) = 0 := by
  by_cases hα : Nonempty α
  · have hne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.expect_eq_sum_div_card]
    field_simp [hne]; ring
  · have : IsEmpty α := not_nonempty_iff.mp hα; simp

private lemma sq_expect_le_expect_sq {α : Type*} [Fintype α] [Nonempty α] (u : α → ℝ) :
    (𝔼 a : α, u a) ^ 2 ≤ 𝔼 a : α, (u a) ^ 2 := by
  set m := 𝔼 a : α, u a
  have h0 : 0 ≤ 𝔼 a : α, (u a - m) ^ 2 := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (𝔼 a : α, (u a - m) ^ 2) = (𝔼 a : α, (u a) ^ 2) - m ^ 2 := by
    have hsub : (fun a : α ↦ (u a - m) ^ 2) = fun a ↦ (u a) ^ 2 - 2 * m * u a + m ^ 2 := by
      ext a; ring
    rw [hsub, Finset.expect_add_distrib, Finset.expect_sub_distrib,
      Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
    change (𝔼 a : α, (u a) ^ 2) - 2 * m * m + m ^ 2 = (𝔼 a : α, (u a) ^ 2) - m ^ 2
    ring
  linarith

private lemma sum_walk_sq_le_of_sum_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    (R : Cslib.RotationMap α β) {u : α → ℝ} (hu : ∑ a : α, u a = 0) :
    ∑ a : α, (R.walk u a) ^ 2 ≤ R.spectralExpansion ^ 2 * ∑ a : α, (u a) ^ 2 := by
  by_cases hα : Nonempty α
  · have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    have hexp := R.expect_walk_sq_le_spectralExpansion_sq_mul
      (by rw [Finset.expect_eq_sum_div_card, hu, zero_div])
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp hpos.le
    have hne : (Fintype.card α : ℝ) ≠ 0 := hpos.ne'
    have hL : (Fintype.card α : ℝ) * ((∑ a : α, (R.walk u a) ^ 2) / Fintype.card α) =
        ∑ a : α, (R.walk u a) ^ 2 := by field_simp [hne]
    have hR : (Fintype.card α : ℝ) *
        (R.spectralExpansion ^ 2 * ((∑ a : α, (u a) ^ 2) / Fintype.card α)) =
        R.spectralExpansion ^ 2 * ∑ a : α, (u a) ^ 2 := by field_simp [hne]
    linarith
  · have : IsEmpty α := not_nonempty_iff.mp hα; simp

private lemma starProjection_eq_of_mem_of_sub_mem_orthogonal {V Λ : Type*} {s : ℕ}
    [Fintype V] [Fintype Λ]
    (K : Submodule ℝ (WideSpace V Λ s)) (P : WideSpace V Λ s →L[ℝ] WideSpace V Λ s)
    (hmem : ∀ f, P f ∈ K) (horth : ∀ f, f - P f ∈ Kᗮ) :
    K.starProjection = P := by
  ext f
  conv_lhs => rw [(add_sub_cancel (P f) f).symm]
  rw [map_add, (Submodule.starProjection_eq_self_iff (K := K)).mpr (hmem f),
    (Submodule.starProjection_apply_eq_zero_iff K).mpr (horth f), add_zero]

private lemma inner_starProjection_left {V Λ : Type*} {s : ℕ} [Fintype V] [Fintype Λ]
    (K : Submodule ℝ (WideSpace V Λ s)) (f h : WideSpace V Λ s) :
    ⟪K.starProjection f, h⟫ = ⟪f, K.starProjection h⟫ := by
  have h1 := (Submodule.sub_starProjection_mem_orthogonal h) _ (K.starProjection_apply_mem f)
  have h2 := (Submodule.sub_starProjection_mem_orthogonal f) _ (K.starProjection_apply_mem h)
  rw [inner_sub_right] at h1; rw [real_inner_comm, inner_sub_left] at h2; linarith

private lemma starProjection_comp_self {V Λ : Type*} {s : ℕ} [Fintype V] [Fintype Λ]
    (K : Submodule ℝ (WideSpace V Λ s)) :
    K.starProjection.comp K.starProjection = K.starProjection := by
  ext1 f; exact (Submodule.starProjection_eq_self_iff (K := K)).mpr (K.starProjection_apply_mem f)

private lemma norm_starProjection_le_one {V Λ : Type*} {s : ℕ} [Fintype V] [Fintype Λ]
    (K : Submodule ℝ (WideSpace V Λ s)) : ‖K.starProjection‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]; exact Submodule.norm_starProjection_apply_le K f

private lemma norm_sum_sq_of_pairwise_orthogonal {V Λ ι : Type*} {s : ℕ}
    [Fintype V] [Fintype Λ] (I : Finset ι) (v : ι → WideSpace V Λ s)
    (horth : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪v i, v j⟫ = 0) :
    ‖∑ i ∈ I, v i‖ ^ 2 = ∑ i ∈ I, ‖v i‖ ^ 2 := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real]
    have hinner : ⟪v a, ∑ i ∈ I, v i⟫ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_insert_self a I) i
        (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [hinner, mul_zero, add_zero, ih]
    exact fun i hi j hj hij ↦
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij

private lemma wideSpace_eq_of_isEmpty_snd {V Λ : Type*} {s : ℕ}
    (hΛ : IsEmpty Λ) (i : Fin s) (f h : WideSpace V Λ s) : f = h := by
  ext p; exact hΛ.elim (p.2 i)

private noncomputable def avgCoordFun {V Λ : Type*} {s : ℕ} [Fintype Λ]
    (i : Fin s) (f : WideSpace V Λ s) : WideSpace V Λ s :=
  WithLp.toLp 2 fun p ↦ 𝔼 a : Λ, f (p.1, Function.update p.2 i a)

private lemma avgCoordFun_apply {V Λ : Type*} {s : ℕ} [Fintype Λ]
    (i : Fin s) (f : WideSpace V Λ s) (g : V) (x : Fin s → Λ) :
    avgCoordFun i f (g, x) = 𝔼 a : Λ, f (g, Function.update x i a) := rfl

private lemma avgCoordFun_const_self {V Λ : Type*} {s : ℕ} [Fintype Λ]
    (i : Fin s) (f : WideSpace V Λ s) (g : V) (x : Fin s → Λ) (a : Λ) :
    avgCoordFun i f (g, Function.update x i a) = avgCoordFun i f (g, x) := by
  simp only [avgCoordFun_apply, Function.update_idem]

private lemma avgCoordFun_const_ne {V Λ : Type*} {s : ℕ} [Fintype Λ]
    {i j : Fin s} (hji : j ≠ i) {f : WideSpace V Λ s}
    (hf : ∀ g x a, f (g, Function.update x j a) = f (g, x)) (g : V) (x : Fin s → Λ) (a : Λ) :
    avgCoordFun i f (g, Function.update x j a) = avgCoordFun i f (g, x) := by
  simp only [avgCoordFun_apply]
  exact Finset.expect_congr rfl fun b _ ↦ by rw [Function.update_comm hji, hf]

private lemma avgCoordFun_sum_ne {V Λ : Type*} {s : ℕ} [Fintype Λ]
    {i j : Fin s} (hji : j ≠ i) {f : WideSpace V Λ s}
    (hf : ∀ g x, ∑ a : Λ, f (g, Function.update x j a) = 0) (g : V) (x : Fin s → Λ) :
    ∑ a : Λ, avgCoordFun i f (g, Function.update x j a) = 0 := by
  simp only [avgCoordFun_apply]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_eq_zero fun b _ ↦ ?_
  have hrew : ∀ a : Λ, f (g, Function.update (Function.update x j a) i b) =
      f (g, Function.update (Function.update x i b) j a) := fun a ↦ by rw [Function.update_comm hji]
  simp only [hrew, hf]

private lemma sub_avgCoordFun_sum_self {V Λ : Type*} {s : ℕ} [Fintype Λ]
    (i : Fin s) (f : WideSpace V Λ s) (g : V) (x : Fin s → Λ) :
    ∑ a : Λ, (f - avgCoordFun i f) (g, Function.update x i a) = 0 := by
  simp only [PiLp.sub_apply, avgCoordFun_apply, Function.update_idem]
  exact sum_sub_expect_eq_zero (fun a ↦ f (g, Function.update x i a))

private lemma avgCoordFun_mem_subspacePerpS_erase {V Λ : Type*} {s : ℕ} [Fintype Λ]
    {S : Finset (Fin s)} {i : Fin s} {f : WideSpace V Λ s}
    (h1 : ∀ j ≠ i, j ∉ S → ∀ g x a, f (g, Function.update x j a) = f (g, x))
    (h2 : ∀ j ≠ i, j ∈ S → ∀ g x, ∑ a : Λ, f (g, Function.update x j a) = 0) :
    avgCoordFun i f ∈ subspacePerpS V Λ s (S.erase i) := by
  rw [mem_subspacePerpS_iff]
  refine ⟨fun j hj g x a ↦ ?_, fun j hj g x ↦ ?_⟩
  · by_cases hji : j = i
    · subst hji; exact avgCoordFun_const_self j f g x a
    · exact avgCoordFun_const_ne hji (h1 j hji (fun h ↦ hj (Finset.mem_erase.mpr ⟨hji, h⟩))) g x a
  · exact avgCoordFun_sum_ne (Finset.mem_erase.mp hj).1
      (h2 j (Finset.mem_erase.mp hj).1 (Finset.mem_erase.mp hj).2) g x

private lemma sub_avgCoordFun_mem_subspacePerpS_insert {V Λ : Type*} {s : ℕ}
    [Fintype Λ] {S : Finset (Fin s)} {i : Fin s} {f : WideSpace V Λ s}
    (h1 : ∀ j ≠ i, j ∉ S → ∀ g x a, f (g, Function.update x j a) = f (g, x))
    (h2 : ∀ j ≠ i, j ∈ S → ∀ g x, ∑ a : Λ, f (g, Function.update x j a) = 0) :
    f - avgCoordFun i f ∈ subspacePerpS V Λ s (insert i S) := by
  rw [mem_subspacePerpS_iff]
  refine ⟨fun j hj g x a ↦ ?_, fun j hj g x ↦ ?_⟩
  · have hji : j ≠ i := fun h ↦ hj (h ▸ Finset.mem_insert_self i S)
    have hjS : j ∉ S := fun h ↦ hj (Finset.mem_insert_of_mem h)
    simp only [PiLp.sub_apply, h1 j hji hjS g x a, avgCoordFun_const_ne hji (h1 j hji hjS) g x a]
  · by_cases hji : j = i
    · subst hji; exact sub_avgCoordFun_sum_self j f g x
    · have hjS : j ∈ S := (Finset.mem_insert.mp hj).resolve_left hji
      simp only [PiLp.sub_apply, Finset.sum_sub_distrib, h2 j hji hjS g x,
        avgCoordFun_sum_ne hji (h2 j hji hjS) g x, sub_self]

private lemma mem_iSup_subspacePerpS_of_conds {V Λ : Type*} {s : ℕ} [Fintype Λ]
    (I J : Finset (Fin s)) (hdisj : Disjoint I J) {f : WideSpace V Λ s}
    (h1 : ∀ j ∉ I ∪ J, ∀ g x a, f (g, Function.update x j a) = f (g, x))
    (h2 : ∀ j ∈ J, ∀ g x, ∑ a : Λ, f (g, Function.update x j a) = 0) :
    f ∈ ⨆ (S : Finset (Fin s)) (_ : J ⊆ S ∧ S ⊆ I ∪ J), subspacePerpS V Λ s S := by
  induction I using Finset.induction generalizing J f with
  | empty =>
    refine Submodule.mem_iSup_of_mem J (Submodule.mem_iSup_of_mem ⟨Subset.rfl, by simp⟩ ?_)
    rw [mem_subspacePerpS_iff]
    exact ⟨fun j hj ↦ h1 j (by simpa using hj), h2⟩
  | @insert i I hi ih =>
    have hiJ : i ∉ J := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self i I)
    have hdisj1 : Disjoint I J := Finset.disjoint_of_subset_left (Finset.subset_insert i I) hdisj
    have havg_mem := ih J hdisj1 (f := avgCoordFun i f)
      (fun j hj g x a ↦ by
        by_cases hji : j = i
        · subst hji; exact avgCoordFun_const_self j f g x a
        · exact avgCoordFun_const_ne hji (h1 j (by simp [hji, hj])) g x a)
      (fun j hj g x ↦ avgCoordFun_sum_ne (by rintro rfl; exact hiJ hj) (h2 j hj) g x)
    have hsub_mem := ih (insert i J) (Finset.disjoint_insert_right.mpr ⟨hi, hdisj1⟩)
      (f := f - avgCoordFun i f)
      (fun j hj g x a ↦ by
        have hji : j ≠ i := fun h ↦ hj (by simp [h])
        have hj' : j ∉ insert i I ∪ J := by simp at hj ⊢; tauto
        simp only [PiLp.sub_apply, h1 j hj' g x a, avgCoordFun_const_ne hji (h1 j hj') g x a])
      (fun j hj g x ↦ by
        by_cases hji : j = i
        · subst hji; exact sub_avgCoordFun_sum_self j f g x
        · have hjJ : j ∈ J := (Finset.mem_insert.mp hj).resolve_left hji
          simp only [PiLp.sub_apply, Finset.sum_sub_distrib, h2 j hjJ g x,
            avgCoordFun_sum_ne hji (h2 j hjJ) g x, sub_self])
    have hle1 : (⨆ (S : Finset (Fin s)) (_ : J ⊆ S ∧ S ⊆ I ∪ J), subspacePerpS V Λ s S) ≤
        ⨆ (S : Finset (Fin s)) (_ : J ⊆ S ∧ S ⊆ insert i I ∪ J), subspacePerpS V Λ s S :=
      iSup₂_le fun S hS ↦ le_iSup₂_of_le S ⟨hS.1, hS.2.trans (Finset.union_subset_union_left
        (Finset.subset_insert i I))⟩ le_rfl
    have hle2 : (⨆ (S : Finset (Fin s)) (_ : insert i J ⊆ S ∧ S ⊆ I ∪ insert i J),
        subspacePerpS V Λ s S) ≤
        ⨆ (S : Finset (Fin s)) (_ : J ⊆ S ∧ S ⊆ insert i I ∪ J), subspacePerpS V Λ s S := by
      refine iSup₂_le fun S hS ↦ le_iSup₂_of_le S ⟨(Finset.subset_insert i J).trans hS.1, ?_⟩ le_rfl
      have hunion : I ∪ insert i J = insert i I ∪ J := by ext k; simp
      rw [← hunion]; exact hS.2
    rw [(add_sub_cancel (avgCoordFun i f) f).symm]
    exact Submodule.add_mem _ (hle1 havg_mem) (hle2 hsub_mem)

end PrivateHelpers

section SubspaceCharacterizations

private def constCoordSubmodule (V Λ : Type*) (s : ℕ) (i : Fin s) :
    Submodule ℝ (WideSpace V Λ s) where
  carrier := {h | ∀ g x a, h (g, Function.update x i a) = h (g, x)}
  add_mem' h₁ h₂ g x a := by simp only [PiLp.add_apply, h₁ g x a, h₂ g x a]
  zero_mem' _ _ _ := rfl
  smul_mem' _ {_} hh g x a := by simp only [PiLp.smul_apply, smul_eq_mul, hh g x a]

private def zeroSumCoordSubmodule (V Λ : Type*) (s : ℕ) [Fintype Λ] (i : Fin s) :
    Submodule ℝ (WideSpace V Λ s) where
  carrier := {h | ∀ g x, ∑ a : Λ, h (g, Function.update x i a) = 0}
  add_mem' h₁ h₂ g x := by
    simp only [PiLp.add_apply, Finset.sum_add_distrib, h₁ g x, h₂ g x, add_zero]
  zero_mem' _ _ := by simp
  smul_mem' _ {_} hh g x := by
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hh g x, mul_zero]

variable {V Λ : Type*} {s : ℕ} [Fintype Λ]

/-- Characterization of `V_{-{σ, σ'}}^⫫`: functions independent of coordinates `σ` and `σ'`. -/
theorem mem_subspaceWithoutPair_iff {σ σ' : Fin s} {f : WideSpace V Λ s} :
    f ∈ subspaceWithoutPair V Λ s σ σ' ↔
      (∀ g x a, f (g, Function.update x σ a) = f (g, x)) ∧
      (∀ g x a, f (g, Function.update x σ' a) = f (g, x)) := by
  rw [subspaceWithoutPair_eq]
  constructor
  · intro hf
    have hle : (⨆ (S : Finset (Fin s)) (_ : σ ∉ S ∧ σ' ∉ S), subspacePerpS V Λ s S) ≤
        constCoordSubmodule V Λ s σ ⊓ constCoordSubmodule V Λ s σ' :=
      iSup₂_le fun S hS h hh ↦ by
        rw [mem_subspacePerpS_iff] at hh; exact ⟨hh.1 σ hS.1, hh.1 σ' hS.2⟩
    exact hle hf
  · rintro ⟨hσ, hσ'⟩
    let I : Finset (Fin s) := (Finset.univ.erase σ).erase σ'
    have hmem := mem_iSup_subspacePerpS_of_conds (V := V) (Λ := Λ) I ∅
      (Finset.disjoint_empty_right I)
      (fun j hj g x a ↦ by
        have hcases : j = σ ∨ j = σ' := by
          simp only [I, Finset.union_empty, Finset.mem_erase, Finset.mem_univ, and_true] at hj
          tauto
        rcases hcases with rfl | rfl <;> [exact hσ g x a; exact hσ' g x a])
      (fun j hj ↦ (Finset.notMem_empty j hj).elim)
    have hle : (⨆ (S : Finset (Fin s)) (_ : ∅ ⊆ S ∧ S ⊆ I ∪ ∅), subspacePerpS V Λ s S) ≤
        ⨆ (S : Finset (Fin s)) (_ : σ ∉ S ∧ σ' ∉ S), subspacePerpS V Λ s S := by
      refine iSup₂_le fun S hS ↦ le_iSup₂_of_le S ?_ le_rfl
      have hsub : S ⊆ I := by simpa using hS.2
      exact ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub h)).2).1 rfl,
        fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl⟩
    exact hle hmem

/-- Characterization of `V_{S ± i}^⫫`: conditions on every coordinate `j ≠ i`. -/
theorem mem_subspacePMPerp_iff {S : Finset (Fin s)} {i : Fin s} {f : WideSpace V Λ s} :
    f ∈ subspacePMPerp V Λ s S i ↔
      (∀ j ≠ i, j ∉ S → ∀ g x a, f (g, Function.update x j a) = f (g, x)) ∧
      (∀ j ≠ i, j ∈ S → ∀ g x, ∑ a : Λ, f (g, Function.update x j a) = 0) := by
  rw [subspacePMPerp_eq]
  constructor
  · intro hf
    refine ⟨fun j hji hj ↦ ?_, fun j hji hj ↦ ?_⟩
    · have hle : subspacePerpS V Λ s (S.erase i) ⊔ subspacePerpS V Λ s (insert i S) ≤
          constCoordSubmodule V Λ s j :=
        sup_le (fun _ hh ↦ (mem_subspacePerpS_iff.mp hh).1 j
            (fun h ↦ hj (Finset.mem_of_mem_erase h)))
          (fun _ hh ↦ (mem_subspacePerpS_iff.mp hh).1 j (by simp [hji, hj]))
      exact hle hf
    · have hle : subspacePerpS V Λ s (S.erase i) ⊔ subspacePerpS V Λ s (insert i S) ≤
          zeroSumCoordSubmodule V Λ s j :=
        sup_le (fun _ hh ↦ (mem_subspacePerpS_iff.mp hh).2 j (Finset.mem_erase.mpr ⟨hji, hj⟩))
          (fun _ hh ↦ (mem_subspacePerpS_iff.mp hh).2 j (Finset.mem_insert_of_mem hj))
      exact hle hf
  · rintro ⟨h1, h2⟩
    rw [(add_sub_cancel (avgCoordFun i f) f).symm]
    exact Submodule.add_mem_sup (avgCoordFun_mem_subspacePerpS_erase h1 h2)
      (sub_avgCoordFun_mem_subspacePerpS_insert h1 h2)

/-- Characterization of `V_{S ± i}^⊥ = V_{S ± i}^⫫ ∩ V^⊥`. -/
theorem mem_subspacePMPerpG_iff [Fintype V] {S : Finset (Fin s)} {i : Fin s}
    {f : WideSpace V Λ s} :
    f ∈ subspacePMPerpG V Λ s S i ↔
      f ∈ subspacePMPerp V Λ s S i ∧ f ∈ subspacePerp V Λ s := by
  rw [subspacePMPerpG_eq]
  constructor
  · intro hf
    have hle : subspacePerpSG V Λ s (S.erase i) ⊔ subspacePerpSG V Λ s (insert i S) ≤
        subspacePMPerp V Λ s S i ⊓ subspacePerp V Λ s :=
      sup_le
        (fun _ hh ↦ by
          refine ⟨?_, (mem_subspacePerpSG_iff.mp hh).2⟩
          rw [subspacePMPerp_eq]
          exact Submodule.mem_sup_left (mem_subspacePerpSG_iff.mp hh).1)
        (fun _ hh ↦ by
          refine ⟨?_, (mem_subspacePerpSG_iff.mp hh).2⟩
          rw [subspacePMPerp_eq]
          exact Submodule.mem_sup_right (mem_subspacePerpSG_iff.mp hh).1)
    exact hle hf
  · rintro ⟨hpm, hperp⟩
    rw [mem_subspacePMPerp_iff] at hpm
    have havgPerp : avgCoordFun i f ∈ subspacePerp V Λ s := by
      rw [mem_subspacePerp_iff] at hperp ⊢; intro x
      simp only [avgCoordFun_apply]; rw [← Finset.expect_sum_comm]
      exact Finset.expect_eq_zero fun a _ ↦ hperp (Function.update x i a)
    rw [(add_sub_cancel (avgCoordFun i f) f).symm]
    exact Submodule.add_mem_sup
      (mem_subspacePerpSG_iff.mpr ⟨avgCoordFun_mem_subspacePerpS_erase hpm.1 hpm.2, havgPerp⟩)
      (mem_subspacePerpSG_iff.mpr ⟨sub_avgCoordFun_mem_subspacePerpS_insert hpm.1 hpm.2,
        Submodule.sub_mem _ hperp havgPerp⟩)

end SubspaceCharacterizations

section ExplicitProjections

/-- Explicit averaging operator over the outer vertex register `V`:
`(avgG f)(g, x) = 𝔼_{g' ∈ V} [f(g', x)]`. -/
noncomputable def avgG (V Λ : Type*) (s : ℕ) [Fintype V] [Fintype Λ] :
    WideSpace V Λ s →L[ℝ] WideSpace V Λ s :=
  LinearMap.toContinuousLinearMap
    { toFun f := WithLp.toLp 2 fun p ↦ 𝔼 g' : V, f (g', p.2)
      map_add' f₁ f₂ := by ext p; simp only [PiLp.add_apply, Finset.expect_add_distrib]
      map_smul' c f := by
        ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_expect] }

/-- Explicit averaging operator over the `i`-th inner coordinate `Λ`:
`(avgCoord i f)(g, x) = 𝔼_{a ∈ Λ} [f(g, update x i a)]`. -/
noncomputable def avgCoord (V Λ : Type*) (s : ℕ) [Fintype V] [Fintype Λ] (i : Fin s) :
    WideSpace V Λ s →L[ℝ] WideSpace V Λ s :=
  LinearMap.toContinuousLinearMap
    { toFun f := WithLp.toLp 2 fun p ↦ 𝔼 a : Λ, f (p.1, Function.update p.2 i a)
      map_add' f₁ f₂ := by ext p; simp only [PiLp.add_apply, Finset.expect_add_distrib]
      map_smul' c f := by
        ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_expect] }

/-- Coordinate projection factor for `S ⊆ Fin s` at coordinate `i`:
`id - avgCoord i` if `i ∈ S`, and `avgCoord i` if `i ∉ S`. -/
noncomputable def coordProj (V Λ : Type*) (s : ℕ) [Fintype V] [Fintype Λ]
    (S : Finset (Fin s)) (i : Fin s) : WideSpace V Λ s →L[ℝ] WideSpace V Λ s :=
  if i ∈ S then ContinuousLinearMap.id ℝ (WideSpace V Λ s) - avgCoord V Λ s i
  else avgCoord V Λ s i

variable {V Λ : Type*} {s : ℕ} [Fintype V] [Fintype Λ]

theorem avgG_apply (f : WideSpace V Λ s) (g : V) (x : Fin s → Λ) :
    avgG V Λ s f (g, x) = 𝔼 g' : V, f (g', x) := by rfl

theorem avgCoord_apply (i : Fin s) (f : WideSpace V Λ s) (g : V) (x : Fin s → Λ) :
    avgCoord V Λ s i f (g, x) = 𝔼 a : Λ, f (g, Function.update x i a) := by rfl

theorem avgG_mem_subspacePar (f : WideSpace V Λ s) : avgG V Λ s f ∈ subspacePar V Λ s := by
  rw [mem_subspacePar_iff]; intro _ _ _; rfl

theorem sub_avgG_mem_subspacePerp (f : WideSpace V Λ s) :
    f - avgG V Λ s f ∈ subspacePerp V Λ s := by
  rw [mem_subspacePerp_iff]; intro x; simp only [PiLp.sub_apply, avgG_apply]
  exact sum_sub_expect_eq_zero (fun g ↦ f (g, x))

/-- The `G`-perpendicular subspace `V^⊥` is the orthogonal complement of `V^‖`. -/
theorem subspacePerp_eq_orthogonal_subspacePar :
    subspacePerp V Λ s = (subspacePar V Λ s)ᗮ := by
  classical
  ext f; rw [mem_subspacePerp_iff, Submodule.mem_orthogonal]
  constructor
  · intro hf h hh
    rw [mem_subspacePar_iff] at hh; rw [inner_wideSpace_eq]
    by_cases hV : Nonempty V
    · obtain ⟨g₀⟩ := hV; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hconst : ∀ g : V, h (g, x) * f (g, x) = h (g₀, x) * f (g, x) := fun g ↦ by rw [hh g g₀ x]
      simp only [hconst, ← Finset.mul_sum, hf x, mul_zero]
    · have : IsEmpty V := not_nonempty_iff.mp hV; simp
  · intro hf x₀
    let h : WideSpace V Λ s := WithLp.toLp 2 fun p ↦ if p.2 = x₀ then (1 : ℝ) else 0
    have h0 := hf h (by rw [mem_subspacePar_iff]; intro _ _ _; rfl)
    rw [inner_wideSpace_eq] at h0
    have heq : (∑ g : V, ∑ x : Fin s → Λ, h (g, x) * f (g, x)) = ∑ g : V, f (g, x₀) :=
      Finset.sum_congr rfl fun g _ ↦ by simp [h]
    linarith

/-- Explicit formula `P^‖ = avgG`. -/
theorem projPar_eq_avgG : projPar V Λ s = avgG V Λ s := by
  rw [projPar_eq]
  refine starProjection_eq_of_mem_of_sub_mem_orthogonal _ _ avgG_mem_subspacePar fun f ↦ ?_
  rw [← subspacePerp_eq_orthogonal_subspacePar]; exact sub_avgG_mem_subspacePerp f

/-- Explicit formula `P^⊥ = id - avgG`. -/
theorem projPerp_eq_id_sub_avgG :
    projPerp V Λ s = ContinuousLinearMap.id ℝ (WideSpace V Λ s) - avgG V Λ s := by
  rw [projPerp_eq, subspacePerp_eq_orthogonal_subspacePar, Submodule.starProjection_orthogonal,
    ← projPar_eq, projPar_eq_avgG]

theorem avgCoord_comm (i j : Fin s) :
    (avgCoord V Λ s i).comp (avgCoord V Λ s j) = (avgCoord V Λ s j).comp (avgCoord V Λ s i) := by
  ext f ⟨g, x⟩
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [ContinuousLinearMap.comp_apply, avgCoord_apply]; rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_congr rfl fun _ _ ↦ by
      rw [Function.update_comm hij]

theorem avgCoord_comp_self (i : Fin s) :
    (avgCoord V Λ s i).comp (avgCoord V Λ s i) = avgCoord V Λ s i := by
  ext f ⟨g, x⟩
  by_cases hΛ : Nonempty Λ
  · simp only [ContinuousLinearMap.comp_apply, avgCoord_apply, Function.update_idem,
      Finset.expect_const Finset.univ_nonempty]
  · exact (not_nonempty_iff.mp hΛ).elim (x i)

theorem avgCoord_comm_avgG (i : Fin s) :
    (avgCoord V Λ s i).comp (avgG V Λ s) = (avgG V Λ s).comp (avgCoord V Λ s i) := by
  ext f ⟨g, x⟩; simp only [ContinuousLinearMap.comp_apply, avgCoord_apply, avgG_apply]
  rw [Finset.expect_comm]

theorem inner_avgCoord_left (i : Fin s) (f h : WideSpace V Λ s) :
    ⟪avgCoord V Λ s i f, h⟫ = ⟪f, avgCoord V Λ s i h⟫ := by
  simp only [inner_wideSpace_eq, avgCoord_apply]
  exact Finset.sum_congr rfl fun g _ ↦ sum_expect_mul_eq_of_involutive
    (updateCoordInvolution (Λ := Λ) i) (fun x ↦ f (g, x)) (fun x ↦ h (g, x))

theorem inner_avgG_left (f h : WideSpace V Λ s) :
    ⟪avgG V Λ s f, h⟫ = ⟪f, avgG V Λ s h⟫ := by
  rw [← projPar_eq_avgG, projPar_eq]; exact inner_starProjection_left (subspacePar V Λ s) f h

/-- Pairwise orthogonality of distinct subspaces `V_S^⫫` and `V_T^⫫` (`S ≠ T`). -/
theorem inner_eq_zero_of_mem_subspacePerpS {S T : Finset (Fin s)}
    (hST : S ≠ T) {f h : WideSpace V Λ s}
    (hf : f ∈ subspacePerpS V Λ s S) (hh : h ∈ subspacePerpS V Λ s T) :
    ⟪f, h⟫ = 0 := by
  rw [mem_subspacePerpS_iff] at hf hh
  have hex : ∃ i : Fin s, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
    by_contra hall
    push Not at hall
    apply hST
    ext i
    exact ⟨(hall i).1, fun hi ↦ by_contra fun hni ↦ (hall i).2 hni hi⟩
  obtain ⟨i, hi⟩ := hex
  by_cases hΛ : Nonempty Λ
  · rw [inner_wideSpace_eq]
    refine Finset.sum_eq_zero fun g _ ↦ sum_eq_zero_of_sum_update_eq_zero i fun x ↦ ?_
    rcases hi with ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩
    · have hconst : ∀ a : Λ, f (g, Function.update x i a) * h (g, Function.update x i a) =
          f (g, Function.update x i a) * h (g, x) := fun a ↦ by rw [hh.1 i hiT g x a]
      simp only [hconst, ← Finset.sum_mul, hf.2 i hiS g x, zero_mul]
    · have hconst : ∀ a : Λ, f (g, Function.update x i a) * h (g, Function.update x i a) =
          f (g, x) * h (g, Function.update x i a) := fun a ↦ by rw [hf.1 i hiS g x a]
      simp only [hconst, ← Finset.mul_sum, hh.2 i hiT g x, mul_zero]
  · rw [wideSpace_eq_of_isEmpty_snd (not_nonempty_iff.mp hΛ) i f 0, inner_zero_left]

theorem subspacePerpS_le_orthogonal {S T : Finset (Fin s)} (hST : S ≠ T) :
    subspacePerpS V Λ s T ≤ (subspacePerpS V Λ s S)ᗮ := fun _ hh _ hf ↦
  inner_eq_zero_of_mem_subspacePerpS hST hf hh

theorem coordProj_of_mem {S : Finset (Fin s)} {i : Fin s} (hi : i ∈ S) :
    coordProj V Λ s S i = ContinuousLinearMap.id ℝ (WideSpace V Λ s) - avgCoord V Λ s i := by
  simp [coordProj, hi]

theorem coordProj_of_notMem {S : Finset (Fin s)} {i : Fin s} (hi : i ∉ S) :
    coordProj V Λ s S i = avgCoord V Λ s i := by
  simp [coordProj, hi]

theorem commute_coordProj (S T : Finset (Fin s)) (i j : Fin s) :
    Commute (coordProj V Λ s S i) (coordProj V Λ s T j) := by
  have hcomm : Commute (avgCoord V Λ s i) (avgCoord V Λ s j) := avgCoord_comm i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ T
  · simp only [coordProj_of_mem hi, coordProj_of_mem hj]
    exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right hcomm)
  · simp only [coordProj_of_mem hi,
    coordProj_of_notMem hj]; exact (Commute.one_left _).sub_left hcomm
  · simp only [coordProj_of_notMem hi, coordProj_of_mem hj]
    exact (Commute.one_right _).sub_right hcomm
  · simp only [coordProj_of_notMem hi, coordProj_of_notMem hj]; exact hcomm

private lemma coordProj_pairwise_comm (I S : Finset (Fin s)) :
    (I : Set (Fin s)).Pairwise (Function.onFun Commute (coordProj V Λ s S)) :=
  fun i _ j _ _ ↦ commute_coordProj S S i j

end ExplicitProjections

private noncomputable def prodCoordProj (V Λ : Type*) (s : ℕ) [Fintype V] [Fintype Λ]
    (I S : Finset (Fin s)) : WideSpace V Λ s →L[ℝ] WideSpace V Λ s :=
  I.noncommProd (coordProj V Λ s S) (coordProj_pairwise_comm I S)

section ExplicitProjectionsCont

variable {V Λ : Type*} {s : ℕ} [Fintype V] [Fintype Λ]

private lemma prodCoordProj_congr {I S T : Finset (Fin s)} (h : ∀ i ∈ I, (i ∈ S ↔ i ∈ T)) :
    prodCoordProj V Λ s I S = prodCoordProj V Λ s I T := by
  unfold prodCoordProj
  refine Finset.noncommProd_congr rfl (fun i hi ↦ ?_) _
  by_cases hiS : i ∈ S
  · rw [coordProj_of_mem hiS, coordProj_of_mem ((h i hi).mp hiS)]
  · rw [coordProj_of_notMem hiS, coordProj_of_notMem (mt (h i hi).mpr hiS)]

private lemma sum_powerset_prodCoordProj (I : Finset (Fin s)) :
    ∑ S ∈ I.powerset, prodCoordProj V Λ s I S = ContinuousLinearMap.id ℝ (WideSpace V Λ s) := by
  induction I using Finset.induction with
  | empty => simp [prodCoordProj]; rfl
  | @insert i I hi ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, ← Finset.sum_add_distrib]
    · refine (Finset.sum_congr rfl fun S hS ↦ ?_).trans ih
      have hiS : i ∉ S := fun h ↦ hi (Finset.mem_powerset.mp hS h)
      have h1 : prodCoordProj V Λ s (insert i I) S =
          avgCoord V Λ s i * prodCoordProj V Λ s I S := by
        unfold prodCoordProj
        rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, coordProj_of_notMem hiS]
      have h2 : prodCoordProj V Λ s (insert i I) (insert i S) =
          (ContinuousLinearMap.id ℝ (WideSpace V Λ s) - avgCoord V Λ s i) *
            prodCoordProj V Λ s I S := by
        unfold prodCoordProj
        rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,
          coordProj_of_mem (Finset.mem_insert_self i S)]
        exact congrArg _ (prodCoordProj_congr fun j hj ↦ by
          have hji : j ≠ i := fun h ↦ hi (h ▸ hj); simp [hji])
      rw [h1, h2, ← add_mul]
      change (avgCoord V Λ s i + (1 - avgCoord V Λ s i)) * prodCoordProj V Λ s I S = _
      rw [add_sub_cancel, one_mul]
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hi₁ : i ∉ S₁ := fun h ↦ hi (Finset.mem_powerset.mp hS₁ h)
      have hi₂ : i ∉ S₂ := fun h ↦ hi (Finset.mem_powerset.mp hS₂ h)
      simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using congrArg (·.erase i) hEq
    · rw [Finset.disjoint_left]
      intro S hS hmem
      rcases Finset.mem_image.mp hmem with ⟨T, _, rfl⟩
      exact hi (Finset.mem_powerset.mp hS (Finset.mem_insert_self i T))

private lemma avgCoord_comp_prodCoordProj_univ (S : Finset (Fin s)) (i : Fin s) :
    (avgCoord V Λ s i).comp (prodCoordProj V Λ s Finset.univ S) =
      if i ∈ S then 0 else prodCoordProj V Λ s Finset.univ S := by
  have hprod : prodCoordProj V Λ s Finset.univ S =
      coordProj V Λ s S i * prodCoordProj V Λ s (Finset.univ.erase i) S := by
    unfold prodCoordProj
    conv_lhs => rw [(Finset.insert_erase (Finset.mem_univ i)).symm]
    exact Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase i _)
  change avgCoord V Λ s i * prodCoordProj V Λ s Finset.univ S = _
  rw [hprod, ← mul_assoc]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, coordProj_of_mem hi]
    have hzero : avgCoord V Λ s i * (1 - avgCoord V Λ s i) = 0 := by
      rw [mul_sub, mul_one]; exact sub_eq_zero.mpr (avgCoord_comp_self i).symm
    change (avgCoord V Λ s i * (1 - avgCoord V Λ s i)) * _ = 0
    rw [hzero, zero_mul]
  · simp only [hi, ↓reduceIte, coordProj_of_notMem hi]
    have hidem : avgCoord V Λ s i * avgCoord V Λ s i = avgCoord V Λ s i := avgCoord_comp_self i
    rw [hidem]

private lemma prodCoordProj_univ_mem_subspacePerpS
    (S : Finset (Fin s)) (f : WideSpace V Λ s) :
    prodCoordProj V Λ s Finset.univ S f ∈ subspacePerpS V Λ s S := by
  rw [mem_subspacePerpS_iff]
  refine ⟨fun i hi g x a ↦ ?_, fun i hi g x ↦ ?_⟩
  · have hfix := avgCoord_comp_prodCoordProj_univ (V := V) (Λ := Λ) S i
    simp only [hi, ↓reduceIte] at hfix
    have hap : ∀ y, prodCoordProj V Λ s Finset.univ S f (g, y) =
        avgCoord V Λ s i (prodCoordProj V Λ s Finset.univ S f) (g, y) := fun y ↦
      (congrArg (fun T : WideSpace V Λ s →L[ℝ] WideSpace V Λ s ↦ T f (g, y)) hfix).symm
    rw [hap _, hap x, avgCoord_apply, avgCoord_apply]
    simp only [Function.update_idem]
  · by_cases hΛ : Nonempty Λ
    · have hzero := avgCoord_comp_prodCoordProj_univ (V := V) (Λ := Λ) S i
      simp only [hi, ↓reduceIte] at hzero
      have h0 : avgCoord V Λ s i (prodCoordProj V Λ s Finset.univ S f) (g, x) = 0 := by
        simpa using congrArg (fun T : WideSpace V Λ s →L[ℝ] WideSpace V Λ s ↦ T f (g, x)) hzero
      rw [avgCoord_apply, Finset.expect_eq_sum_div_card, Finset.card_univ] at h0
      exact (div_eq_zero_iff.mp h0).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    · have : IsEmpty Λ := not_nonempty_iff.mp hΛ; simp

/-- Explicit formula for `P_S^⫫` as the commuting product of `coordProj V Λ s S i` over
`i : Fin s`. -/
theorem projPerpS_eq_noncommProd (S : Finset (Fin s)) :
    projPerpS V Λ s S =
      Finset.univ.noncommProd (coordProj V Λ s S)
        (fun i _ j _ _ ↦ commute_coordProj S S i j) := by
  change projPerpS V Λ s S = prodCoordProj V Λ s Finset.univ S
  rw [projPerpS_eq]
  refine starProjection_eq_of_mem_of_sub_mem_orthogonal _ _
    (prodCoordProj_univ_mem_subspacePerpS S) fun f ↦ ?_
  have hsum : ∑ T : Finset (Fin s), prodCoordProj V Λ s Finset.univ T =
      ContinuousLinearMap.id ℝ (WideSpace V Λ s) := by
    have hpow : (Finset.univ : Finset (Fin s)).powerset = Finset.univ := by ext T; simp
    simpa [hpow] using sum_powerset_prodCoordProj (V := V) (Λ := Λ) (Finset.univ : Finset (Fin s))
  have hf : f = ∑ T : Finset (Fin s), prodCoordProj V Λ s Finset.univ T f := by
    have := congrArg (fun L : WideSpace V Λ s →L[ℝ] WideSpace V Λ s ↦ L f) hsum
    simpa [sum_apply] using this.symm
  have hdiff : f - prodCoordProj V Λ s Finset.univ S f =
      ∑ T ∈ Finset.univ.erase S, prodCoordProj V Λ s Finset.univ T f := by
    conv_lhs => arg 1; rw [hf]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S), add_sub_cancel_left]
  rw [hdiff]
  exact Submodule.sum_mem _ fun T hT ↦
    subspacePerpS_le_orthogonal (Finset.ne_of_mem_erase hT).symm
      (prodCoordProj_univ_mem_subspacePerpS T f)

/-- Resolution of the identity: `∑_{S ⊆ [s]} P_S^⫫ = id`. -/
theorem sum_projPerpS_eq_id :
    ∑ S : Finset (Fin s), projPerpS V Λ s S = ContinuousLinearMap.id ℝ (WideSpace V Λ s) := by
  have hcongr : ∑ S : Finset (Fin s), projPerpS V Λ s S =
      ∑ S : Finset (Fin s), prodCoordProj V Λ s Finset.univ S :=
    Finset.sum_congr rfl fun S _ ↦ projPerpS_eq_noncommProd (V := V) (Λ := Λ) S
  rw [hcongr]
  have hpow : (Finset.univ : Finset (Fin s)).powerset = Finset.univ := by ext T; simp
  simpa [hpow] using sum_powerset_prodCoordProj (V := V) (Λ := Λ) (Finset.univ : Finset (Fin s))

theorem projPerp_comm_projPerpS (S : Finset (Fin s)) :
    (projPerp V Λ s).comp (projPerpS V Λ s S) =
      (projPerpS V Λ s S).comp (projPerp V Λ s) := by
  rw [projPerp_eq_id_sub_avgG, projPerpS_eq_noncommProd]
  refine Finset.noncommProd_commute _ _ _ _ fun i _ ↦ ?_
  have hcomm' : Commute (ContinuousLinearMap.id ℝ (WideSpace V Λ s) - avgG V Λ s)
      (avgCoord V Λ s i) :=
    (Commute.one_left _).sub_left (avgCoord_comm_avgG i).symm
  by_cases hi : i ∈ S
  · rw [coordProj_of_mem hi]; exact (Commute.one_right _).sub_right hcomm'
  · rw [coordProj_of_notMem hi]; exact hcomm'

/-- `P_S^⊥ = P_S^⫫ ∘ P^⊥`. -/
theorem projPerpSG_eq_comp (S : Finset (Fin s)) :
    projPerpSG V Λ s S = (projPerpS V Λ s S).comp (projPerp V Λ s) := by
  rw [projPerpSG_eq]
  refine starProjection_eq_of_mem_of_sub_mem_orthogonal _ _ (fun f ↦ ?_) (fun f ↦ ?_)
  · rw [mem_subspacePerpSG_iff]
    exact ⟨by rw [ContinuousLinearMap.comp_apply, projPerpS_eq]
              exact Submodule.starProjection_apply_mem _ _,
      by rw [← projPerp_comm_projPerpS, ContinuousLinearMap.comp_apply, projPerp_eq]
         exact Submodule.starProjection_apply_mem _ _⟩
  · intro h hh
    rw [mem_subspacePerpSG_iff] at hh
    have hsplit : f - projPerpS V Λ s S (projPerp V Λ s f) =
        (f - projPerp V Λ s f) + (projPerp V Λ s f - projPerpS V Λ s S (projPerp V Λ s f)) := by
      abel
    rw [ContinuousLinearMap.comp_apply, hsplit, inner_add_right]
    have h1 : ⟪h, f - projPerp V Λ s f⟫ = 0 := by
      rw [projPerp_eq]; exact (Submodule.sub_starProjection_mem_orthogonal f) h hh.2
    have h2 : ⟪h, projPerp V Λ s f - projPerpS V Λ s S (projPerp V Λ s f)⟫ = 0 := by
      rw [projPerpS_eq]; exact (Submodule.sub_starProjection_mem_orthogonal _) h hh.1
    rw [h1, h2, add_zero]

/-- `P^⊥ ∘ P_S^⫫ = P_S^⊥`. -/
theorem projPerp_comp_projPerpS (S : Finset (Fin s)) :
    (projPerp V Λ s).comp (projPerpS V Λ s S) = projPerpSG V Λ s S := by
  rw [projPerp_comm_projPerpS, projPerpSG_eq_comp]

/-- `P_{-{σ, σ'}}^⫫ = ∑_{S : σ, σ' ∉ S} P_S^⫫`. -/
theorem projWithoutPair_eq_sum (σ σ' : Fin s) :
    projWithoutPair V Λ s σ σ' =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin s) ↦ σ ∉ S ∧ σ' ∉ S),
        projPerpS V Λ s S := by
  rw [projWithoutPair_eq]
  refine starProjection_eq_of_mem_of_sub_mem_orthogonal _ _ (fun f ↦ ?_) (fun f ↦ ?_)
  · rw [sum_apply, subspaceWithoutPair_eq]
    refine Submodule.sum_mem _ fun S hS ↦
      Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem (Finset.mem_filter.mp hS).2 ?_)
    rw [projPerpS_eq]; exact Submodule.starProjection_apply_mem _ _
  · have hf : f = ∑ S : Finset (Fin s), projPerpS V Λ s S f := by
      simpa [sum_apply] using (congrArg (fun L : WideSpace V Λ s →L[ℝ] WideSpace V Λ s ↦ L f)
        (sum_projPerpS_eq_id (V := V) (Λ := Λ) (s := s))).symm
    have hdiff : f - (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin s) ↦ σ ∉ S ∧ σ' ∉ S),
        projPerpS V Λ s S) f =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin s) ↦ ¬(σ ∉ S ∧ σ' ∉ S)),
          projPerpS V Λ s S f := by
      rw [sum_apply]; conv_lhs => arg 1; rw [hf]
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun S : Finset (Fin s) ↦ σ ∉ S ∧ σ' ∉ S),
        add_sub_cancel_left]
    rw [hdiff, Submodule.mem_orthogonal]; intro h hh; rw [subspaceWithoutPair_eq] at hh
    let d := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin s) ↦ ¬(σ ∉ S ∧ σ' ∉ S)),
      projPerpS V Λ s S f
    have hle : (⨆ (T : Finset (Fin s)) (_ : σ ∉ T ∧ σ' ∉ T), subspacePerpS V Λ s T) ≤
        (Submodule.span ℝ {d})ᗮ := by
      refine iSup₂_le fun T hT u hu ↦ ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sum]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hTS : T ≠ S := by rintro rfl; exact (Finset.mem_filter.mp hS).2 hT
      refine inner_eq_zero_of_mem_subspacePerpS hTS hu ?_
      rw [projPerpS_eq]; exact Submodule.starProjection_apply_mem _ _
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp (hle hh)

private lemma avgCoord_eq_self_of_const (i : Fin s) {h : WideSpace V Λ s}
    (hh : ∀ g x a, h (g, Function.update x i a) = h (g, x)) : avgCoord V Λ s i h = h := by
  by_cases hΛ : Nonempty Λ
  · ext ⟨g, x⟩; simp only [avgCoord_apply, hh g x, Finset.expect_const Finset.univ_nonempty]
  · exact wideSpace_eq_of_isEmpty_snd (not_nonempty_iff.mp hΛ) i _ _

/-- Explicit coordinate-averaging formula: `P_{-{σ, σ'}}^⫫ = avgCoord σ ∘ avgCoord σ'`. -/
theorem projWithoutPair_eq_avgCoord_comp (σ σ' : Fin s) :
    projWithoutPair V Λ s σ σ' =
      (avgCoord V Λ s σ).comp (avgCoord V Λ s σ') := by
  rw [projWithoutPair_eq]
  refine starProjection_eq_of_mem_of_sub_mem_orthogonal _ _ (fun f ↦ ?_) (fun f ↦ ?_)
  · rw [mem_subspaceWithoutPair_iff]
    exact ⟨fun _ _ _ ↦ by simp only [ContinuousLinearMap.comp_apply, avgCoord_apply,
        Function.update_idem],
      fun _ _ _ ↦ by
        rw [avgCoord_comm σ σ']; simp only [ContinuousLinearMap.comp_apply, avgCoord_apply,
          Function.update_idem]⟩
  · intro h hh
    rw [mem_subspaceWithoutPair_iff] at hh
    rw [inner_sub_right, ContinuousLinearMap.comp_apply, ← inner_avgCoord_left σ,
      ← inner_avgCoord_left σ', avgCoord_eq_self_of_const σ hh.1,
      avgCoord_eq_self_of_const σ' hh.2, sub_self]

end ExplicitProjectionsCont

section OperatorNorms

variable {V Λ ι : Type*} {s : ℕ} [Fintype V] [Fintype Λ]

/-- The Cayley walk operator `H̃` is a contraction: `‖H̃‖ ≤ 1`. -/
theorem norm_opH_le_one [AddGroup Λ] [Fintype ι] (gen : ι → Fin s → Λ) :
    ‖opH (V := V) gen‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  by_cases hι : Nonempty ι
  · have hsq : ‖opH (V := V) gen f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [norm_sq_wideSpace_eq, norm_sq_wideSpace_eq]
      calc
        ∑ g : V, ∑ x : Fin s → Λ, (opH (V := V) gen f (g, x)) ^ 2
            ≤ ∑ g : V, ∑ x : Fin s → Λ, 𝔼 j : ι, (f (g, x + gen j)) ^ 2 :=
              Finset.sum_le_sum fun g _ ↦ Finset.sum_le_sum fun x _ ↦ by
                rw [opH_apply]; exact sq_expect_le_expect_sq (fun j ↦ f (g, x + gen j))
        _ = ∑ g : V, 𝔼 j : ι, ∑ x : Fin s → Λ, (f (g, x + gen j)) ^ 2 :=
              Finset.sum_congr rfl fun g _ ↦ (Finset.expect_sum_comm _ _ _).symm
        _ = ∑ g : V, 𝔼 _j : ι, ∑ x : Fin s → Λ, (f (g, x)) ^ 2 :=
              Finset.sum_congr rfl fun g _ ↦ Finset.expect_congr rfl fun j _ ↦
                Fintype.sum_equiv (Equiv.addRight (gen j)) _ _ fun _ ↦ rfl
        _ = ∑ g : V, ∑ x : Fin s → Λ, (f (g, x)) ^ 2 :=
              Finset.sum_congr rfl fun g _ ↦ Finset.expect_const Finset.univ_nonempty _
    nlinarith [norm_nonneg (opH (V := V) gen f), norm_nonneg f]
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have h0 : opH (V := V) gen f = 0 := by ext ⟨g, x⟩; simp [opH_apply]
    rw [h0, norm_zero]; exact norm_nonneg f

/-- Self-adjointness of `H̃` when `gen` is closed under negation via an involution `inv`. -/
theorem inner_opH_left [AddGroup Λ] [Fintype ι] (gen : ι → Fin s → Λ)
    (inv : ι → ι) (hinv : Function.Involutive inv) (hneg : ∀ j, gen (inv j) = -gen j)
    (f h : WideSpace V Λ s) :
    ⟪opH (V := V) gen f, h⟫ = ⟪f, opH (V := V) gen h⟫ := by
  have he : Function.Involutive (fun p : (Fin s → Λ) × ι ↦ (p.1 + gen p.2, inv p.2)) := fun p ↦ by
    ext1
    · change p.1 + gen p.2 + gen (inv p.2) = p.1; rw [hneg, add_neg_cancel_right]
    · exact hinv p.2
  simp only [inner_wideSpace_eq, opH_apply]
  exact Finset.sum_congr rfl fun g _ ↦
    sum_expect_mul_eq_of_involutive he (fun x ↦ f (g, x)) (fun x ↦ h (g, x))

/-- `Ġ_i` is an involutive orthogonal operator: `Ġ_i ∘ Ġ_i = id`. -/
theorem opG_comp_self (G : Cslib.RotationMap V Λ) (i : Fin s) :
    (opG G i).comp (opG G i) = ContinuousLinearMap.id ℝ (WideSpace V Λ s) := by
  ext f ⟨g, x⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, opG_apply]
  exact congrArg f (opGInvolution G i (g, x))

/-- `Ġ_i` is self-adjoint. -/
theorem inner_opG_left (G : Cslib.RotationMap V Λ) (i : Fin s) (f h : WideSpace V Λ s) :
    ⟪opG G i f, h⟫ = ⟪f, opG G i h⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Fintype.sum_equiv (opGInvolution G i).toPerm _ _ fun ⟨g, x⟩ ↦ ?_
  have hinv := opGInvolution G i (g, x)
  simp only [RCLike.inner_apply, conj_trivial, Function.Involutive.coe_toPerm]
  change h (g, x) * opG G i f (g, x) =
    opG G i h ((G.rot (g, x i)).1, Function.update x i (G.rot (g, x i)).2) *
      f ((G.rot (g, x i)).1, Function.update x i (G.rot (g, x i)).2)
  rw [opG_apply, opG_apply]
  exact congrArg (· * f ((G.rot (g, x i)).1, Function.update x i (G.rot (g, x i)).2))
    (congrArg h hinv).symm

/-- `Ġ_i` is an isometry: `‖Ġ_i f‖ = ‖f‖`. -/
theorem norm_opG_apply (G : Cslib.RotationMap V Λ) (i : Fin s) (f : WideSpace V Λ s) :
    ‖opG G i f‖ = ‖f‖ := by
  have hsq : ‖opG G i f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Fintype.sum_equiv (opGInvolution G i).toPerm _ _ fun ⟨g, x⟩ ↦ ?_
    simp only [Function.Involutive.coe_toPerm, opG_apply]
  nlinarith [norm_nonneg (opG G i f), norm_nonneg f]

/-- `‖Ġ_i‖ ≤ 1`. -/
theorem norm_opG_le_one (G : Cslib.RotationMap V Λ) (i : Fin s) :
    ‖opG G i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by rw [one_mul, norm_opG_apply]

/-- `Π` is self-adjoint. -/
theorem inner_opPi_left (π : V → ℝ) (f h : WideSpace V Λ s) :
    ⟪opPi (Λ := Λ) (s := s) π f, h⟫ = ⟪f, opPi (Λ := Λ) (s := s) π h⟫ := by
  simp only [inner_wideSpace_eq, opPi_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- If `|π(g)| ≤ 1` for all `g ∈ V`, then `‖Π‖ ≤ 1`. -/
theorem norm_opPi_le_one {π : V → ℝ} (hπ : ∀ g, |π g| ≤ 1) :
    ‖opPi (Λ := Λ) (s := s) π‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  have hsq : ‖opPi (Λ := Λ) (s := s) π f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_wideSpace_eq, norm_sq_wideSpace_eq]
    refine Finset.sum_le_sum fun g _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
    rw [opPi_apply, mul_pow]
    have hπsq : (π g) ^ 2 ≤ 1 := by
      simpa using sq_le_sq.mpr (by simpa using hπ g : |π g| ≤ |(1 : ℝ)|)
    nlinarith [sq_nonneg (f (g, x))]
  nlinarith [norm_nonneg (opPi (Λ := Λ) (s := s) π f), norm_nonneg f]

/-- Every single-letter operator `σ̂ = Π Ġ_σ H̃` has norm at most `1`. -/
theorem norm_letterOp_le_one [AddGroup Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) {π : V → ℝ}
    (hπ : ∀ g, |π g| ≤ 1) (σ : Fin s) :
    ‖letterOp G gen π σ‖ ≤ 1 := by
  rw [letterOp_eq]
  have h1 := ContinuousLinearMap.opNorm_comp_le (opPi (Λ := Λ) (s := s) π)
    ((opG G σ).comp (opH gen))
  have h2 := ContinuousLinearMap.opNorm_comp_le (opG G σ) (opH (V := V) gen)
  have h3 := mul_le_mul (norm_opG_le_one G σ) (norm_opH_le_one (V := V) gen)
    (norm_nonneg _) zero_le_one
  have h4 := mul_le_mul (norm_opPi_le_one (Λ := Λ) (s := s) hπ) (h2.trans h3)
    (norm_nonneg _) zero_le_one
  linarith

/-- Every word operator `Ŵ` has norm at most `1`. -/
theorem norm_wordOp_le_one [AddGroup Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) {π : V → ℝ}
    (hπ : ∀ g, |π g| ≤ 1) (w : List (Fin s)) :
    ‖wordOp G gen π w‖ ≤ 1 := by
  induction w with
  | nil => rw [wordOp_nil]; exact ContinuousLinearMap.norm_id_le
  | cons σ u ih =>
    rw [wordOp_cons]
    have h1 := ContinuousLinearMap.opNorm_comp_le (letterOp G gen π σ) (wordOp G gen π u)
    have h2 := mul_le_mul (norm_letterOp_le_one G gen hπ σ) ih (norm_nonneg _) zero_le_one
    linarith

end OperatorNorms

section Lemma6AndCorollary7

private lemma eq_of_mem_subspacePerpS_empty {V Λ : Type*} {s : ℕ} [Fintype Λ]
    {f : WideSpace V Λ s} (hf : f ∈ subspacePerpS V Λ s ∅) (g : V) (x y : Fin s → Λ) :
    f (g, x) = f (g, y) := by
  rw [mem_subspacePerpS_iff] at hf
  let z : ℕ → Fin s → Λ := fun k j ↦ if j.1 < k then y j else x j
  have hstep : ∀ k ≤ s, f (g, z k) = f (g, x) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hupd : z (k + 1) = Function.update (z k) ⟨k, hk⟩ (y ⟨k, hk⟩) := by
        ext j
        by_cases hj : j = ⟨k, hk⟩
        · subst hj; simp [z]
        · have hne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
          simp only [z, Function.update_of_ne hj, Nat.lt_succ_iff, le_iff_lt_or_eq, hne, or_false]
      rw [hupd, hf.1 ⟨k, hk⟩ (Finset.notMem_empty _), ih (Nat.le_of_succ_le hk)]
  have hzs : z s = y := funext fun j ↦ by simp [z, j.2]
  rw [← hzs, hstep s le_rfl]

variable {V Λ ι : Type*} {s : ℕ} [Fintype V] [Fintype Λ] [AddGroup Λ] [Fintype ι]

/-- **Lemma 6(1)**: `H̃` preserves every subspace `V_S^⫫`. -/
theorem lemma_6_mapsTo_subspacePerpS (gen : ι → Fin s → Λ)
    (S : Finset (Fin s)) {f : WideSpace V Λ s} (hf : f ∈ subspacePerpS V Λ s S) :
    opH (V := V) gen f ∈ subspacePerpS V Λ s S := by
  rw [mem_subspacePerpS_iff] at hf ⊢
  refine ⟨fun i hi g x a ↦ ?_, fun i hi g x ↦ ?_⟩
  · simp only [opH_apply]
    exact Finset.expect_congr rfl fun j _ ↦ by
      rw [update_add_eq]; exact hf.1 i hi g (x + gen j) (a + gen j i)
  · simp only [opH_apply]; rw [← Finset.expect_sum_comm]
    refine Finset.expect_eq_zero fun j _ ↦ ?_
    simp only [update_add_eq]
    exact (Fintype.sum_equiv (Equiv.addRight (gen j i)) _
      (fun b ↦ f (g, Function.update (x + gen j) i b)) (fun _ ↦ rfl)).trans
      (hf.2 i hi g (x + gen j))

/-- **Lemma 6(1a)**: `H̃` acts as the identity on `V_∅^⫫`. -/
theorem lemma_6_eq_self_on_empty [Nonempty ι] (gen : ι → Fin s → Λ)
    {f : WideSpace V Λ s} (hf : f ∈ subspacePerpS V Λ s ∅) : opH (V := V) gen f = f := by
  ext ⟨g, x⟩; rw [opH_apply]
  have hconst : ∀ j : ι, f (g, x + gen j) = f (g, x) := fun j ↦
    eq_of_mem_subspacePerpS_empty hf g (x + gen j) x
  simp only [hconst, Finset.expect_const Finset.univ_nonempty]

/-- **Lemma 6(1b)**: on `V_S^⫫` with `S ≠ ∅`, `H̃` contracts norms by `λ(H)`. -/
theorem lemma_6_norm_le_of_ne_empty
    (gen : ι → Fin s → Λ) (inv : ι → ι) (hinv : Function.Involutive inv)
    (hneg : ∀ j, gen (inv j) = -gen j)
    {S : Finset (Fin s)} (hS : S ≠ ∅) {f : WideSpace V Λ s}
    (hf : f ∈ subspacePerpS V Λ s S) :
    ‖opH (V := V) gen f‖ ≤ (cayleyRotationMap gen inv hinv hneg).spectralExpansion * ‖f‖ := by
  let H := cayleyRotationMap gen inv hinv hneg
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  rw [mem_subspacePerpS_iff] at hf
  by_cases hΛ : Nonempty Λ
  · have hsq : ‖opH (V := V) gen f‖ ^ 2 ≤ (H.spectralExpansion * ‖f‖) ^ 2 := by
      rw [mul_pow, norm_sq_wideSpace_eq, norm_sq_wideSpace_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun g _ ↦ ?_
      have hwalk : ∀ x : Fin s → Λ, H.walk (fun y ↦ f (g, y)) x = opH (V := V) gen f (g, x) :=
        fun x ↦ by
          rw [Cslib.RotationMap.walk_apply, opH_apply]
          exact Finset.expect_congr rfl fun j _ ↦ by simp [H, cayleyRotationMap_neighbor]
      have hzero : ∑ x : Fin s → Λ, f (g, x) = 0 :=
        sum_eq_zero_of_sum_update_eq_zero (F := fun y ↦ f (g, y)) i (fun x ↦ hf.2 i hi g x)
      simpa only [hwalk] using sum_walk_sq_le_of_sum_eq_zero H hzero
    nlinarith [norm_nonneg (opH (V := V) gen f),
      mul_nonneg H.spectralExpansion_nonneg (norm_nonneg f)]
  · rw [wideSpace_eq_of_isEmpty_snd (not_nonempty_iff.mp hΛ) i (opH (V := V) gen f) 0, norm_zero]
    exact mul_nonneg H.spectralExpansion_nonneg (norm_nonneg f)

/-- **Lemma 6(2)** (parallel part): `H̃` preserves `V^‖`. -/
theorem lemma_6_mapsTo_subspacePar (gen : ι → Fin s → Λ) {f : WideSpace V Λ s}
    (hf : f ∈ subspacePar V Λ s) : opH (V := V) gen f ∈ subspacePar V Λ s := by
  rw [mem_subspacePar_iff] at hf ⊢; intro g₁ g₂ x; simp only [opH_apply]
  exact Finset.expect_congr rfl fun j _ ↦ hf g₁ g₂ (x + gen j)

/-- **Lemma 6(2)** (perpendicular part): `H̃` preserves `V^⊥`. -/
theorem lemma_6_mapsTo_subspacePerp (gen : ι → Fin s → Λ) {f : WideSpace V Λ s}
    (hf : f ∈ subspacePerp V Λ s) : opH (V := V) gen f ∈ subspacePerp V Λ s := by
  rw [mem_subspacePerp_iff] at hf ⊢; intro x; simp only [opH_apply]
  rw [← Finset.expect_sum_comm]; exact Finset.expect_eq_zero fun j _ ↦ hf (x + gen j)

/-- **Corollary 7** (parallel part): `H̃` preserves `V_S^‖`. -/
theorem corollary_7_mapsTo_subspaceParS (gen : ι → Fin s → Λ)
    (S : Finset (Fin s)) {f : WideSpace V Λ s} (hf : f ∈ subspaceParS V Λ s S) :
    opH (V := V) gen f ∈ subspaceParS V Λ s S := by
  rw [mem_subspaceParS_iff] at hf ⊢
  exact ⟨lemma_6_mapsTo_subspacePerpS gen S hf.1, lemma_6_mapsTo_subspacePar gen hf.2⟩

/-- **Corollary 7** (perpendicular part): `H̃` preserves `V_S^⊥`. -/
theorem corollary_7_mapsTo_subspacePerpSG (gen : ι → Fin s → Λ)
    (S : Finset (Fin s)) {f : WideSpace V Λ s} (hf : f ∈ subspacePerpSG V Λ s S) :
    opH (V := V) gen f ∈ subspacePerpSG V Λ s S := by
  rw [mem_subspacePerpSG_iff] at hf ⊢
  exact ⟨lemma_6_mapsTo_subspacePerpS gen S hf.1, lemma_6_mapsTo_subspacePerp gen hf.2⟩

end Lemma6AndCorollary7

section Lemma8

variable {V Λ : Type*} {s : ℕ} [Fintype V] [Fintype Λ]

/-- On `V^‖`, `P^‖ (Π f) = (𝔼_g π(g)) • f`. -/
theorem projPar_opPi_eq_smul (π : V → ℝ) {f : WideSpace V Λ s} (hf : f ∈ subspacePar V Λ s) :
    projPar V Λ s (opPi π f) = (𝔼 g : V, π g) • f := by
  rw [mem_subspacePar_iff] at hf; rw [projPar_eq_avgG]; ext ⟨g, x⟩
  simp only [avgG_apply, opPi_apply, PiLp.smul_apply, smul_eq_mul]
  have hconst : ∀ g' : V, π g' * f (g', x) = π g' * f (g, x) := fun g' ↦ by rw [hf g' g x]
  simp only [hconst, Finset.expect_mul]

/-- **Lemma 8(1)**: for `f ∈ V^‖`, `‖P^‖ (Π f)‖ ≤ ε ‖f‖` where `ε = biasOf π`. -/
theorem lemma_8_norm_projPar_opPi_le (π : V → ℝ) {f : WideSpace V Λ s}
    (hf : f ∈ subspacePar V Λ s) : ‖projPar V Λ s (opPi π f)‖ ≤ biasOf π * ‖f‖ := by
  rw [projPar_opPi_eq_smul π hf, norm_smul, Real.norm_eq_abs, biasOf_eq]

/-- **Lemma 8(2)**: `Π` preserves every subspace `V_S^⫫`. -/
theorem lemma_8_mapsTo_subspacePerpS (π : V → ℝ) (S : Finset (Fin s))
    {f : WideSpace V Λ s} (hf : f ∈ subspacePerpS V Λ s S) :
    opPi π f ∈ subspacePerpS V Λ s S := by
  rw [mem_subspacePerpS_iff] at hf ⊢
  exact ⟨fun i hi g x a ↦ by simp only [opPi_apply, hf.1 i hi g x a],
    fun i hi g x ↦ by simp only [opPi_apply, ← Finset.mul_sum, hf.2 i hi g x, mul_zero]⟩

end Lemma8

section Lemma9

variable {V Λ : Type*} {s : ℕ} [Fintype V] [Fintype Λ]

private lemma opG_apply_of_locallyInvertible {G : Cslib.RotationMap V Λ} {φ : Λ → Λ}
    (hφ : ∀ (g : V) (a : Λ), (G.rot (g, a)).2 = φ a) (i : Fin s)
    (f : WideSpace V Λ s) (g : V) (x : Fin s → Λ) :
    opG G i f (g, x) = f (G.neighbor g (x i), Function.update x i (φ (x i))) := by
  rw [opG_apply, hφ g (x i)]; rfl

/-- **Lemma 9(1)**: if `G` is locally invertible, `Ġ_i` preserves `V_S^‖`. -/
theorem lemma_9_mapsTo_subspaceParS {G : Cslib.RotationMap V Λ}
    (hG : IsLocallyInvertible G) (i : Fin s) (S : Finset (Fin s))
    {f : WideSpace V Λ s} (hf : f ∈ subspaceParS V Λ s S) :
    opG G i f ∈ subspaceParS V Λ s S := by
  obtain ⟨φ, hφ⟩ := (isLocallyInvertible_iff G).mp hG
  rw [mem_subspaceParS_iff, mem_subspacePerpS_iff, mem_subspacePar_iff] at hf ⊢
  have hval : ∀ g x, opG G i f (g, x) = f (g, Function.update x i (φ (x i))) := fun g x ↦ by
    rw [opG_apply_of_locallyInvertible hφ]; exact hf.2 (G.neighbor g (x i)) g _
  refine ⟨⟨fun j hj g x a ↦ ?_, fun j hj g x ↦ ?_⟩, fun g₁ g₂ x ↦ ?_⟩
  · rw [hval, hval]
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self, Function.update_idem]
      rw [hf.1.1 j hj g x (φ a), hf.1.1 j hj g x (φ (x j))]
    · rw [Function.update_of_ne (Ne.symm hji), Function.update_comm hji]
      exact hf.1.1 j hj g (Function.update x i (φ (x i))) a
  · simp only [hval]
    by_cases hji : j = i
    · subst hji
      have : Nonempty V := ⟨g⟩
      have hφinv : Function.Involutive φ := IsLocallyInvertible.phi_involutive hφ
      have hrew : ∀ a : Λ, f (g, Function.update (Function.update x j a) j
          (φ (Function.update x j a j))) = f (g, Function.update x j (φ a)) := fun a ↦ by simp
      simp only [hrew]
      exact (Fintype.sum_equiv hφinv.toPerm _ (fun b ↦ f (g, Function.update x j b))
        (fun _ ↦ rfl)).trans (hf.1.2 j hj g x)
    · have hrew : ∀ a : Λ, f (g, Function.update (Function.update x j a) i
          (φ (Function.update x j a i))) =
          f (g, Function.update (Function.update x i (φ (x i))) j a) := fun a ↦ by
        rw [Function.update_of_ne (Ne.symm hji), Function.update_comm hji]
      simp only [hrew]
      exact hf.1.2 j hj g (Function.update x i (φ (x i)))
  · rw [hval, hval]; exact hf.2 g₁ g₂ _

/-- If `G` is locally invertible, `Ġ_i` preserves `V^⊥`. -/
theorem opG_mapsTo_subspacePerp {G : Cslib.RotationMap V Λ}
    (hG : IsLocallyInvertible G) (i : Fin s) {f : WideSpace V Λ s}
    (hf : f ∈ subspacePerp V Λ s) : opG G i f ∈ subspacePerp V Λ s := by
  obtain ⟨φ, hφ⟩ := (isLocallyInvertible_iff G).mp hG
  rw [mem_subspacePerp_iff] at hf ⊢; intro x
  simp only [opG_apply_of_locallyInvertible hφ]
  exact (Fintype.sum_equiv (Equiv.ofBijective _ (IsLocallyInvertible.neighbor_bijective hφ (x i)))
    _ (fun h ↦ f (h, Function.update x i (φ (x i)))) (fun _ ↦ rfl)).trans
    (hf (Function.update x i (φ (x i))))

/-- If `G` is locally invertible, `Ġ_i` preserves `V_{S ± i}^⫫`. -/
theorem opG_mapsTo_subspacePMPerp {G : Cslib.RotationMap V Λ}
    (hG : IsLocallyInvertible G) (i : Fin s) (S : Finset (Fin s)) {f : WideSpace V Λ s}
    (hf : f ∈ subspacePMPerp V Λ s S i) : opG G i f ∈ subspacePMPerp V Λ s S i := by
  obtain ⟨φ, hφ⟩ := (isLocallyInvertible_iff G).mp hG
  rw [mem_subspacePMPerp_iff] at hf ⊢
  refine ⟨fun j hji hjS g x a ↦ ?_, fun j hji hjS g x ↦ ?_⟩
  · rw [opG_apply_of_locallyInvertible hφ, opG_apply_of_locallyInvertible hφ,
      Function.update_of_ne (Ne.symm hji), Function.update_comm hji]
    exact hf.1 j hji hjS (G.neighbor g (x i)) (Function.update x i (φ (x i))) a
  · simp only [opG_apply_of_locallyInvertible hφ, Function.update_of_ne (Ne.symm hji),
      Function.update_comm hji]
    exact hf.2 j hji hjS (G.neighbor g (x i)) (Function.update x i (φ (x i)))

/-- **Lemma 9(2)**: if `G` is locally invertible, `Ġ_i` preserves `V_{S ± i}^⊥`. -/
theorem lemma_9_mapsTo_subspacePMPerpG {G : Cslib.RotationMap V Λ}
    (hG : IsLocallyInvertible G) (i : Fin s) (S : Finset (Fin s)) {f : WideSpace V Λ s}
    (hf : f ∈ subspacePMPerpG V Λ s S i) : opG G i f ∈ subspacePMPerpG V Λ s S i := by
  rw [mem_subspacePMPerpG_iff] at hf ⊢
  exact ⟨opG_mapsTo_subspacePMPerp hG i S hf.1, opG_mapsTo_subspacePerp hG i hf.2⟩

private lemma projPerpSG_eq_avgCoord_of_mem_subspacePMPerpG
    {S : Finset (Fin s)} {i : Fin s} (hi : i ∉ S) {h : WideSpace V Λ s}
    (hh : h ∈ subspacePMPerpG V Λ s S i) : projPerpSG V Λ s S h = avgCoord V Λ s i h := by
  rw [mem_subspacePMPerpG_iff, mem_subspacePMPerp_iff, mem_subspacePerp_iff] at hh
  have havgEq : avgCoord V Λ s i h = avgCoordFun i h := rfl
  have havgPerp : avgCoord V Λ s i h ∈ subspacePerp V Λ s := by
    rw [mem_subspacePerp_iff]; intro x; simp only [avgCoord_apply]; rw [← Finset.expect_sum_comm]
    exact Finset.expect_eq_zero fun a _ ↦ hh.2 (Function.update x i a)
  have h1 : avgCoord V Λ s i h ∈ subspacePerpSG V Λ s S := by
    rw [mem_subspacePerpSG_iff, ← Finset.erase_eq_of_notMem hi, havgEq]
    exact ⟨avgCoordFun_mem_subspacePerpS_erase hh.1.1 hh.1.2, by rwa [← havgEq]⟩
  have h2 : h - avgCoord V Λ s i h ∈ subspacePerpS V Λ s (insert i S) := by
    rw [havgEq]; exact sub_avgCoordFun_mem_subspacePerpS_insert hh.1.1 hh.1.2
  have hne : S ≠ insert i S := fun heq ↦ hi (heq ▸ Finset.mem_insert_self i S)
  have horth : h - avgCoord V Λ s i h ∈ (subspacePerpSG V Λ s S)ᗮ := fun u hu ↦
    inner_eq_zero_of_mem_subspacePerpS hne (mem_subspacePerpSG_iff.mp hu).1 h2
  rw [projPerpSG_eq]; conv_lhs => rw [(add_sub_cancel (avgCoord V Λ s i h) h).symm]
  rw [map_add, (Submodule.starProjection_eq_self_iff (K := subspacePerpSG V Λ s S)).mpr h1,
    (Submodule.starProjection_apply_eq_zero_iff (subspacePerpSG V Λ s S)).mpr horth, add_zero]

/-- **Lemma 9(3)**: if `G` is locally invertible and `i ∉ S`, then for `f ∈ V_S^⊥`,
`‖P_S^⊥ (Ġ_i f)‖ ≤ λ(G) ‖f‖`. -/
theorem lemma_9_norm_projPerpSG_opG_le {G : Cslib.RotationMap V Λ}
    (hG : IsLocallyInvertible G) (i : Fin s) {S : Finset (Fin s)} (hi : i ∉ S)
    {f : WideSpace V Λ s} (hf : f ∈ subspacePerpSG V Λ s S) :
    ‖projPerpSG V Λ s S (opG G i f)‖ ≤ G.spectralExpansion * ‖f‖ := by
  obtain ⟨φ, hφ⟩ := (isLocallyInvertible_iff G).mp hG
  have hfpm : f ∈ subspacePMPerpG V Λ s S i := by
    rw [subspacePMPerpG_eq, Finset.erase_eq_of_notMem hi]; exact Submodule.mem_sup_left hf
  rw [projPerpSG_eq_avgCoord_of_mem_subspacePMPerpG hi (lemma_9_mapsTo_subspacePMPerpG hG i S hfpm)]
  rw [mem_subspacePerpSG_iff, mem_subspacePerpS_iff, mem_subspacePerp_iff] at hf
  have hsq : ‖avgCoord V Λ s i (opG G i f)‖ ^ 2 ≤ (G.spectralExpansion * ‖f‖) ^ 2 := by
    rw [mul_pow, norm_sq_wideSpace_eq, norm_sq_wideSpace_eq]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => arg 2; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hwalk : ∀ g : V, G.walk (fun g' ↦ f (g', x)) g = avgCoord V Λ s i (opG G i f) (g, x) :=
      fun g ↦ by
        rw [Cslib.RotationMap.walk_apply, avgCoord_apply]
        refine Finset.expect_congr rfl fun a _ ↦ ?_
        rw [opG_apply_of_locallyInvertible hφ, Function.update_self, Function.update_idem]
        exact (hf.1.1 i hi (G.neighbor g a) x (φ a)).symm
    simpa only [hwalk] using sum_walk_sq_le_of_sum_eq_zero G (hf.2 x)
  nlinarith [norm_nonneg (avgCoord V Λ s i (opG G i f)),
    mul_nonneg G.spectralExpansion_nonneg (norm_nonneg f)]

end Lemma9

section AvgCoordCommutation

variable {V Λ ι : Type*} {s : ℕ} [Fintype V] [Fintype Λ]

theorem opH_comm_avgCoord [AddGroup Λ] [Fintype ι] (gen : ι → Fin s → Λ) (i : Fin s) :
    (opH (V := V) gen).comp (avgCoord V Λ s i) =
      (avgCoord V Λ s i).comp (opH (V := V) gen) := by
  ext f ⟨g, x⟩
  simp only [ContinuousLinearMap.comp_apply, opH_apply, avgCoord_apply]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun j _ ↦ ?_
  have hrew : ∀ a : Λ, f (g, Function.update x i a + gen j) =
      f (g, Function.update (x + gen j) i (a + gen j i)) := fun a ↦ by rw [update_add_eq]
  simp only [hrew, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  exact (Fintype.sum_equiv (Equiv.addRight (gen j i)) _
    (fun b ↦ f (g, Function.update (x + gen j) i b)) (fun _ ↦ rfl)).symm

theorem opPi_comm_avgCoord (π : V → ℝ) (i : Fin s) :
    (opPi (Λ := Λ) (s := s) π).comp (avgCoord V Λ s i) =
      (avgCoord V Λ s i).comp (opPi (Λ := Λ) (s := s) π) := by
  ext f ⟨g, x⟩
  simp only [ContinuousLinearMap.comp_apply, opPi_apply, avgCoord_apply, Finset.mul_expect]

theorem opG_comm_avgCoord (G : Cslib.RotationMap V Λ) {τ i : Fin s} (hτi : τ ≠ i) :
    (opG G τ).comp (avgCoord V Λ s i) = (avgCoord V Λ s i).comp (opG G τ) := by
  ext f ⟨g, x⟩
  simp only [ContinuousLinearMap.comp_apply, opG_apply, avgCoord_apply]
  exact Finset.expect_congr rfl fun _ _ ↦ by rw [Function.update_of_ne hτi,
    Function.update_comm hτi]

end AvgCoordCommutation

end Papers.lipics_ccc_2026_21
