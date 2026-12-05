module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2610_28224.GmtOrthonormal
public import Papers.arxiv_2610_28224.GmtSystems
public import Papers.arxiv_2610_28224.ModelSpace

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The GMT Transformation and Weak Model Space Realization

Core formalization of the causal prefix agreement lemmas, the unitary Generalized
Malmquist–Takenaka (GMT) transformation (`def:GMTtransform`, `thm:unitary`), the extended weak
reduced-order model `weakRom` (`eq:weakROM`), and its Hilbert-complement isometric extension into
`weakModelSpace` from Section 5.3 of *Norm-optimal model order reduction in reproducing kernel
Hilbert spaces* (`arXiv:2610.28224`).

## Main declarations

- **Causal prefix agreement**: `concatTuple`, `concatTuple_of_lt`, `concatTuple_of_ge_lt`,
  `concatTuple_add`, `extendTuple_eq_concatTuple_of_lt`, `gmtOccCount_congr_le`,
  `gmtInputVec_congr_le`, `gmtFun_congr_le`, `gmtSubspace_congr_le`,
  `gmtSubspace_extendTuple_le_concatTuple_left`, `gmtSubspace_extendTuple_le_concatTuple_right`,
  `linearIndependent_extendTuple_of_concat`.
- **Unitary GMT transformation & weak ROM (`§5.3`)**: `gmtTransform`,
  `gmtTransform_apply_gmtFun`, `gmtTransform_symm_apply_gmtFun`, `gmtTransform_apply_eq_sum`,
  `gmtTransform_inner`, `gmtTransform_unitary_of_assumptions`, `gmtTransform_concat_eq`,
  `weakRom`, `exists_linearIsometryEquiv_of_submodule`, `weakRom_mem_weakModelSpace`.
-/

@[expose] public section
noncomputable section

open Complex Filter InnerProductSpace Metric Set Submodule Topology
open scoped Cardinal ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2610_28224

section CausalPrefixAndTransform

/-- Concatenation of `lam : Fin n → α` followed by `lamtilde : Fin r → α` extended to `ℕ → α`
by `fallback` (`eq:extendedKerCenters`). -/
def concatTuple {α : Type*} {n r : ℕ} (lam : Fin n → α) (lamtilde : Fin r → α)
    (fallback : α) (k : ℕ) : α :=
  if hk : k < n then lam ⟨k, hk⟩
  else if hkr : k < n + r then lamtilde ⟨k - n, by omega⟩
  else fallback

theorem concatTuple_of_lt {α : Type*} {n r : ℕ} (lam : Fin n → α) (lamtilde : Fin r → α)
    (fallback : α) {k : ℕ} (hk : k < n) :
    concatTuple lam lamtilde fallback k = lam ⟨k, hk⟩ := by
  simp [concatTuple, hk]

theorem concatTuple_of_ge_lt {α : Type*} {n r : ℕ} (lam : Fin n → α) (lamtilde : Fin r → α)
    (fallback : α) {k : ℕ} (hge : n ≤ k) (hkr : k < n + r) :
    concatTuple lam lamtilde fallback k = lamtilde ⟨k - n, by omega⟩ := by
  have hn : ¬ k < n := not_lt.mpr hge
  simp [concatTuple, hn, hkr]

theorem concatTuple_add {α : Type*} {n r : ℕ} (lam : Fin n → α) (lamtilde : Fin r → α)
    (fallback : α) (j : Fin r) :
    concatTuple lam lamtilde fallback (n + j.1) = lamtilde j := by
  rw [concatTuple_of_ge_lt _ _ _ (Nat.le_add_right n j.1) (by omega)]
  simp

theorem concatTuple_def {α : Type*} {n r : ℕ} (lam : Fin n → α) (lamtilde : Fin r → α)
    (fallback : α) (k : ℕ) :
    concatTuple lam lamtilde fallback k =
      if hk : k < n then lam ⟨k, hk⟩
      else if hkr : k < n + r then lamtilde ⟨k - n, by omega⟩
      else fallback := rfl

theorem extendTuple_eq_concatTuple_of_lt {α : Type*} {n r : ℕ} (lam : Fin n → α)
    (lamtilde : Fin r → α) (fb fb' : α) {k : ℕ} (hk : k < n) :
    extendTuple lam fb k = concatTuple lam lamtilde fb' k := by
  rw [extendTuple_of_lt _ _ hk, concatTuple_of_lt _ _ _ hk]

theorem gmtOccCount_congr_le {α : Type*} {seq₁ seq₂ : ℕ → α} {n : ℕ}
    (h : ∀ k < n, seq₁ k = seq₂ k) {k : ℕ} (hk : k < n) :
    gmtOccCount seq₁ k = gmtOccCount seq₂ k := by
  classical
  rw [gmtOccCount_def, gmtOccCount_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hik, heq⟩
    exact ⟨hik, by rw [← h i (hik.trans hk), ← h k hk, heq]⟩
  · rintro ⟨hik, heq⟩
    exact ⟨hik, by rw [h i (hik.trans hk), h k hk, heq]⟩

section CausalRkhs

variable {Ω : Set ℂ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [RKHS ℂ H ↥Ω ℂ]

theorem gmtInputVec_congr_le {seq₁ seq₂ : ℕ → ↥Ω} {n : ℕ}
    (h : ∀ k < n, seq₁ k = seq₂ k) {k : ℕ} (hk : k < n) :
    gmtInputVec H Ω seq₁ k = gmtInputVec H Ω seq₂ k := by
  rw [gmtInputVec_def, gmtInputVec_def, gmtOccCount_congr_le h hk, h k hk]

private lemma gramSchmidt_congr_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {f₁ f₂ : ℕ → E} :
    ∀ n : ℕ, (∀ k ≤ n, f₁ k = f₂ k) → gramSchmidt 𝕜 f₁ n = gramSchmidt 𝕜 f₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h
    have hf (f : ℕ → E) : gramSchmidt 𝕜 f n =
        f n - ∑ i ∈ Finset.Iio n,
          (⟪gramSchmidt 𝕜 f i, f n⟫_𝕜 / (‖gramSchmidt 𝕜 f i‖ : 𝕜) ^ 2) •
            gramSchmidt 𝕜 f i :=
      eq_sub_of_add_eq (gramSchmidt_def'' 𝕜 f n).symm
    rw [hf f₁, hf f₂, h n le_rfl]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_Iio.mp hi
    rw [ih i hi_lt (fun k hk ↦ h k (hk.trans hi_lt.le))]

theorem gmtFun_congr_le {seq₁ seq₂ : ℕ → ↥Ω} {n : ℕ}
    (h : ∀ k < n, seq₁ k = seq₂ k) {k : ℕ} (hk : k < n) :
    gmtFun H Ω seq₁ k = gmtFun H Ω seq₂ k := by
  rw [gmtFun_def, gmtFun_def, gramSchmidtNormed, gramSchmidtNormed]
  have hgs : gramSchmidt ℂ (gmtInputVec H Ω seq₁) k =
      gramSchmidt ℂ (gmtInputVec H Ω seq₂) k :=
    gramSchmidt_congr_le k fun j hj ↦ gmtInputVec_congr_le h (lt_of_le_of_lt hj hk)
  rw [hgs]

theorem gmtSubspace_congr_le {seq₁ seq₂ : ℕ → ↥Ω} {n m : ℕ} (hmn : m ≤ n)
    (h : ∀ k < n, seq₁ k = seq₂ k) :
    gmtSubspace H Ω seq₁ m = gmtSubspace H Ω seq₂ m := by
  ext x
  change x ∈ (gmtSubspace H Ω seq₁ m : Submodule ℂ H) ↔
    x ∈ (gmtSubspace H Ω seq₂ m : Submodule ℂ H)
  rw [gmtSubspace_coe, gmtSubspace_coe]
  have heq : (fun k : Fin m ↦ gmtInputVec H Ω seq₁ k) =
      fun k : Fin m ↦ gmtInputVec H Ω seq₂ k := by
    funext k
    exact gmtInputVec_congr_le h (lt_of_lt_of_le k.2 hmn)
  rw [heq]

private lemma exists_occ_lt_of_lt_card {α : Type*} [DecidableEq α] (seq : ℕ → α) (z : α)
    (N d : ℕ) (hd : d < ((Finset.range N).filter fun i ↦ seq i = z).card) :
    ∃ i < N, seq i = z ∧ gmtOccCount seq i = d := by
  induction N with
  | zero => simp at hd
  | succ N ih =>
    by_cases hN : seq N = z
    · rw [Finset.range_add_one, Finset.filter_insert] at hd
      simp only [hN, ↓reduceIte] at hd
      rw [Finset.card_insert_of_notMem (by simp)] at hd
      have hocc : gmtOccCount seq N = ((Finset.range N).filter fun i ↦ seq i = z).card := by
        classical
        rw [gmtOccCount_def]
        congr 1
        ext i
        simp [hN]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hd) with hlt | heq
      · obtain ⟨i, hiN, hiz, hio⟩ := ih hlt
        exact ⟨i, hiN.trans (Nat.lt_succ_self N), hiz, hio⟩
      · exact ⟨N, Nat.lt_succ_self N, hN, hocc.trans heq.symm⟩
    · rw [Finset.range_add_one, Finset.filter_insert] at hd
      simp only [hN, ↓reduceIte] at hd
      obtain ⟨i, hiN, hiz, hio⟩ := ih hd
      exact ⟨i, hiN.trans (Nat.lt_succ_self N), hiz, hio⟩

private lemma count_le_concatTuple_left {α : Type*} [DecidableEq α] {n r : ℕ} (lam : Fin n → α)
    (lamtilde : Fin r → α) (fb fb' : α) (z : α) :
    ((Finset.range n).filter fun i ↦ extendTuple lam fb i = z).card ≤
      ((Finset.range (n + r)).filter fun i ↦ concatTuple lam lamtilde fb' i = z).card := by
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨hi.1.trans_le (Nat.le_add_right n r),
    by rw [← extendTuple_eq_concatTuple_of_lt lam lamtilde fb fb' hi.1]; exact hi.2⟩

private lemma count_le_concatTuple_right {α : Type*} [DecidableEq α] {n r : ℕ} (lam : Fin n → α)
    (lamtilde : Fin r → α) (fb fb' : α) (z : α) :
    ((Finset.range r).filter fun j ↦ extendTuple lamtilde fb j = z).card ≤
      ((Finset.range (n + r)).filter fun i ↦ concatTuple lam lamtilde fb' i = z).card := by
  let s₁ := (Finset.range r).filter fun j ↦ extendTuple lamtilde fb j = z
  let s₂ := (Finset.range (n + r)).filter fun i ↦ concatTuple lam lamtilde fb' i = z
  change s₁.card ≤ s₂.card
  refine Finset.card_le_card_of_injOn (fun j ↦ n + j) ?_ (fun a _ b _ h ↦ Nat.add_left_cancel h)
  intro j hj
  simp only [s₁, s₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
  refine ⟨by omega, ?_⟩
  rw [concatTuple_of_ge_lt _ _ _ (Nat.le_add_right n j) (by omega)]
  have hfin : (⟨n + j - n, by omega⟩ : Fin r) = ⟨j, hj.1⟩ :=
    Fin.ext (Nat.add_sub_cancel_left n j)
  rw [hfin]
  simpa [extendTuple_of_lt _ _ hj.1] using hj.2

private lemma gmtSubspace_le_of_count_le [DecidableEq ↥Ω] {seq₁ seq₂ : ℕ → ↥Ω} {n₁ n₂ : ℕ}
    (hcnt : ∀ z : ↥Ω,
      ((Finset.range n₁).filter fun i ↦ seq₁ i = z).card ≤
        ((Finset.range n₂).filter fun i ↦ seq₂ i = z).card) :
    (gmtSubspace H Ω seq₁ n₁ : Submodule ℂ H) ≤
      (gmtSubspace H Ω seq₂ n₂ : Submodule ℂ H) := by
  rw [gmtSubspace_coe, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  have hlt1 : gmtOccCount seq₁ k.1 <
      ((Finset.range n₁).filter fun i ↦ seq₁ i = seq₁ k.1).card := by
    classical
    rw [gmtOccCount_def]
    refine Finset.card_lt_card ⟨fun i hi ↦ ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨hi.1.trans k.2, hi.2⟩
    · intro hsub
      have hk_mem : k.1 ∈ (Finset.range n₁).filter fun i ↦ seq₁ i = seq₁ k.1 := by
        simp [k.2]
      have hk_in := hsub hk_mem
      simp only [Finset.mem_filter, Finset.mem_range] at hk_in
      exact (lt_irrefl k.1) hk_in.1
  obtain ⟨i, hi2, hseq, hocc⟩ :=
    exists_occ_lt_of_lt_card seq₂ (seq₁ k.1) n₂ (gmtOccCount seq₁ k.1) (hlt1.trans_le (hcnt _))
  have heq : gmtInputVec H Ω seq₁ k.1 = gmtInputVec H Ω seq₂ i := by
    rw [gmtInputVec_def, gmtInputVec_def, hocc, hseq]
  dsimp only
  rw [heq]
  exact gmtInputVec_mem_gmtSubspace hi2

theorem gmtSubspace_extendTuple_le_concatTuple_left {n r : ℕ} (lam : Fin n → ↥Ω)
    (lamtilde : Fin r → ↥Ω) (fb fb' : ↥Ω) :
    (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H) ≤
      (gmtSubspace H Ω (concatTuple lam lamtilde fb') (n + r) : Submodule ℂ H) := by
  classical
  exact gmtSubspace_le_of_count_le (count_le_concatTuple_left lam lamtilde fb fb')

theorem gmtSubspace_extendTuple_le_concatTuple_right {n r : ℕ} (lam : Fin n → ↥Ω)
    (lamtilde : Fin r → ↥Ω) (fb fb' : ↥Ω) :
    (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H) ≤
      (gmtSubspace H Ω (concatTuple lam lamtilde fb') (n + r) : Submodule ℂ H) := by
  classical
  exact gmtSubspace_le_of_count_le (count_le_concatTuple_right lam lamtilde fb fb')

theorem linearIndependent_extendTuple_of_concat {n r : ℕ} {lam : Fin n → ↥Ω}
    {lamtilde : Fin r → ↥Ω} {fb fb' : ↥Ω}
    (hli : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb') k)) :
    LinearIndependent ℂ (fun k : Fin n ↦ gmtInputVec H Ω (extendTuple lam fb) k) := by
  let f : Fin n → Fin (n + r) := fun k ↦ ⟨k.1, by omega⟩
  have hf : Function.Injective f := fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (n + r) → ℕ) h)
  have heq : (fun k : Fin n ↦ gmtInputVec H Ω (extendTuple lam fb) k.1) =
      (fun k : Fin (n + r) ↦ gmtInputVec H Ω (concatTuple lam lamtilde fb') k.1) ∘ f := by
    funext k
    exact gmtInputVec_congr_le
      (fun j hj ↦ extendTuple_eq_concatTuple_of_lt lam lamtilde fb fb' hj) k.2
  rw [heq]
  exact hli.comp f hf

end CausalRkhs

section GmtTransformation

variable (H Hhat : Type*)
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup Hhat] [InnerProductSpace ℂ Hhat] [CompleteSpace Hhat]
variable (Ω Ωhat : Set ℂ) [RKHS ℂ H ↥Ω ℂ] [RKHS ℂ Hhat ↥Ωhat ℂ]

/-- Canonical `OrthonormalBasis` on `gmtSubspace H Ω lam n` formed by `gmtFun H Ω lam`. -/
def gmtOrthonormalBasis (lam : ℕ → ↥Ω) (n : ℕ)
    (hli : LinearIndependent ℂ (fun k : Fin n ↦ gmtInputVec H Ω lam k)) :
    OrthonormalBasis (Fin n) ℂ (gmtSubspace H Ω lam n : Submodule ℂ H) :=
  let φ : Fin n → (gmtSubspace H Ω lam n : Submodule ℂ H) := fun k ↦
    ⟨gmtFun H Ω lam k, by rw [← span_gmtFun_eq_gmtSubspace]; exact Submodule.subset_span ⟨k, rfl⟩⟩
  have hon : Orthonormal ℂ φ := by
    refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩
    · change ‖gmtFun H Ω lam k.1‖ = 1
      exact (gmtFun_orthonormal hli).1 k
    · change ⟪gmtFun H Ω lam j.1, gmtFun H Ω lam k.1⟫_ℂ = 0
      exact (gmtFun_orthonormal hli).2 hjk
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range φ) := by
    rintro ⟨x, hx⟩ _
    have hx' : x ∈ Submodule.span ℂ (Set.range fun k : Fin n ↦ gmtFun H Ω lam k) := by
      rwa [span_gmtFun_eq_gmtSubspace]
    rw [Submodule.mem_span_range_iff_exists_fun] at hx'
    obtain ⟨c, hc⟩ := hx'
    have hsum : (⟨x, hx⟩ : (gmtSubspace H Ω lam n : Submodule ℂ H)) = ∑ k : Fin n, c k • φ k := by
      ext1
      change (∑ k : Fin n, c k • gmtFun H Ω lam k) = x at hc
      simpa [φ, Submodule.coe_sum, Submodule.coe_smul] using hc.symm
    rw [hsum]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  OrthonormalBasis.mk hon hsp

/-- The unitary GMT transformation
`\mathcal{F}_{V_n^\lambda} : V_n^\lambda \to \hat{V}_n^{\hat\lambda}` mapping
`\varphi_k^\lambda \mapsto \hat{\varphi}_k^{\hat\lambda}` (`def:GMTtransform`). -/
def gmtTransform (lam : ℕ → ↥Ω) (lamHat : ℕ → ↥Ωhat) (n : ℕ)
    (hli : LinearIndependent ℂ (fun k : Fin n ↦ gmtInputVec H Ω lam k))
    (hliHat : LinearIndependent ℂ (fun k : Fin n ↦ gmtInputVec Hhat Ωhat lamHat k)) :
    (gmtSubspace H Ω lam n : Submodule ℂ H) ≃ₗᵢ[ℂ]
      (gmtSubspace Hhat Ωhat lamHat n : Submodule ℂ Hhat) :=
  (gmtOrthonormalBasis H Ω lam n hli).repr.trans
    (gmtOrthonormalBasis Hhat Ωhat lamHat n hliHat).repr.symm

variable {H Hhat Ω Ωhat}

@[simp]
theorem gmtTransform_apply_gmtFun {lam : ℕ → ↥Ω} {lamHat : ℕ → ↥Ωhat} {n : ℕ}
    (hli : LinearIndependent ℂ (fun k : Fin n ↦ gmtInputVec H Ω lam k))
    (hliHat : LinearIndependent ℂ (fun k : Fin n ↦ gmtInputVec Hhat Ωhat lamHat k))
    (k : Fin n) (hk : gmtFun H Ω lam k ∈ (gmtSubspace H Ω lam n : Submodule ℂ H)) :
    ((gmtTransform H Hhat Ω Ωhat lam lamHat n hli hliHat ⟨gmtFun H Ω lam k, hk⟩ :
        (gmtSubspace Hhat Ωhat lamHat n : Submodule ℂ Hhat)) : Hhat) =
      gmtFun Hhat Ωhat lamHat k := by
  let b := gmtOrthonormalBasis H Ω lam n hli
  let bHat := gmtOrthonormalBasis Hhat Ωhat lamHat n hliHat
  have hk_b : (⟨gmtFun H Ω lam k, hk⟩ : (gmtSubspace H Ω lam n : Submodule ℂ H)) = b k := by
    ext1
    simp [b, gmtOrthonormalBasis]
  change (bHat.repr.symm (b.repr ⟨gmtFun H Ω lam k, hk⟩) : Hhat) = gmtFun Hhat Ωhat lamHat k
  rw [hk_b, b.repr_self]
  have hsymm : bHat.repr.symm (EuclideanSpace.single k 1) = bHat k := bHat.repr_symm_single k
  rw [hsymm]
  simp [bHat, gmtOrthonormalBasis]

@[simp]
theorem gmtTransform_symm_apply_gmtFun {lam : ℕ → ↥Ω} {lamHat : ℕ → ↥Ωhat} {n : ℕ}
    (hli : LinearIndependent ℂ (fun k : Fin n ↦ gmtInputVec H Ω lam k))
    (hliHat : LinearIndependent ℂ (fun k : Fin n ↦ gmtInputVec Hhat Ωhat lamHat k))
    (k : Fin n) (hk : gmtFun Hhat Ωhat lamHat k ∈
      (gmtSubspace Hhat Ωhat lamHat n : Submodule ℂ Hhat)) :
    (((gmtTransform H Hhat Ω Ωhat lam lamHat n hli hliHat).symm
        ⟨gmtFun Hhat Ωhat lamHat k, hk⟩ : (gmtSubspace H Ω lam n : Submodule ℂ H)) : H) =
      gmtFun H Ω lam k := by
  have hk0 : gmtFun H Ω lam k ∈ (gmtSubspace H Ω lam n : Submodule ℂ H) := by
    rw [← span_gmtFun_eq_gmtSubspace]
    exact Submodule.subset_span ⟨k, rfl⟩
  let T := gmtTransform H Hhat Ω Ωhat lam lamHat n hli hliHat
  have heq : T ⟨gmtFun H Ω lam k, hk0⟩ = ⟨gmtFun Hhat Ωhat lamHat k, hk⟩ := by
    ext1
    exact gmtTransform_apply_gmtFun hli hliHat k hk0
  exact congrArg Subtype.val ((T.symm_apply_eq).mpr heq.symm)

/-- Expansion of `gmtTransform` matching `eq:GMTtransfrom`. -/
theorem gmtTransform_apply_eq_sum {lam : ℕ → ↥Ω} {lamHat : ℕ → ↥Ωhat} {n : ℕ}
    (hli : LinearIndependent ℂ (fun k : Fin n ↦ gmtInputVec H Ω lam k))
    (hliHat : LinearIndependent ℂ (fun k : Fin n ↦ gmtInputVec Hhat Ωhat lamHat k))
    (G : (gmtSubspace H Ω lam n : Submodule ℂ H)) :
    ((gmtTransform H Hhat Ω Ωhat lam lamHat n hli hliHat G :
        (gmtSubspace Hhat Ωhat lamHat n : Submodule ℂ Hhat)) : Hhat) =
      ∑ k : Fin n, ⟪gmtFun H Ω lam k, (G : H)⟫_ℂ • gmtFun Hhat Ωhat lamHat k := by
  have hmem : ∀ k : Fin n, gmtFun H Ω lam k ∈ (gmtSubspace H Ω lam n : Submodule ℂ H) := fun k ↦ by
    rw [← span_gmtFun_eq_gmtSubspace]
    exact Submodule.subset_span ⟨k, rfl⟩
  have hG : (G : H) = ∑ k : Fin n, ⟪gmtFun H Ω lam k, (G : H)⟫_ℂ • gmtFun H Ω lam k := by
    have hproj := gmtPartialSum_eq_starProjection hli le_rfl (G : H)
    rw [Submodule.starProjection_eq_self_iff.mpr G.2] at hproj
    exact hproj.symm
  have hG_sub : G = ∑ k : Fin n,
      ⟪gmtFun H Ω lam k, (G : H)⟫_ℂ •
        (⟨gmtFun H Ω lam k, hmem k⟩ : (gmtSubspace H Ω lam n : Submodule ℂ H)) := by
    ext1
    simpa [Submodule.coe_sum, Submodule.coe_smul] using hG
  nth_rw 1 [hG_sub]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gmtTransform_apply_gmtFun hli hliHat k (hmem k)]

/-- Unitarity of the GMT transformation (`thm:unitary`): inner products are preserved on
`V_n^\lambda`. -/
theorem gmtTransform_inner {lam : ℕ → ↥Ω} {lamHat : ℕ → ↥Ωhat} {n : ℕ}
    (hli : LinearIndependent ℂ (fun k : Fin n ↦ gmtInputVec H Ω lam k))
    (hliHat : LinearIndependent ℂ (fun k : Fin n ↦ gmtInputVec Hhat Ωhat lamHat k))
    (G F : (gmtSubspace H Ω lam n : Submodule ℂ H)) :
    ⟪gmtTransform H Hhat Ω Ωhat lam lamHat n hli hliHat G,
        gmtTransform H Hhat Ω Ωhat lam lamHat n hli hliHat F⟫_ℂ = ⟪G, F⟫_ℂ :=
  (gmtTransform H Hhat Ω Ωhat lam lamHat n hli hliHat).inner_map_map G F

/-- Unitarity of `gmtTransform` under `GmtFiniteAssumptions` (`thm:unitary`). -/
theorem gmtTransform_unitary_of_assumptions {lam : ℕ → ↥Ω} {lamHat : ℕ → ↥Ωhat} {n m : ℕ}
    (hass : GmtFiniteAssumptions H Ω lam n m)
    (hassHat : GmtFiniteAssumptions Hhat Ωhat lamHat n m) :
    let T := gmtTransform H Hhat Ω Ωhat lam lamHat n
      hass.linearIndependent_lt hassHat.linearIndependent_lt
    ∀ G F : (gmtSubspace H Ω lam n : Submodule ℂ H), ⟪T G, T F⟫_ℂ = ⟪G, F⟫_ℂ :=
  fun G F ↦ gmtTransform_inner hass.linearIndependent_lt hassHat.linearIndependent_lt G F

/-- Prefix consistency (`eq:sameBasis`): restricting the `(n + r)`-dimensional GMT transform along
`concatTuple` back to `V_n` agrees with the `n`-dimensional GMT transform. -/
theorem gmtTransform_concat_eq {n r : ℕ} {lam : Fin n → ↥Ω} {lamtilde : Fin r → ↥Ω}
    {lamHat : Fin n → ↥Ωhat} {lamtildeHat : Fin r → ↥Ωhat} {fb fb' : ↥Ω} {fbH fbH' : ↥Ωhat}
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb') k))
    (hliHat_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec Hhat Ωhat (concatTuple lamHat lamtildeHat fbH') k))
    {G : H} (hG_n : G ∈ (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H)) :
    let μ := concatTuple lam lamtilde fb'
    let μHat := concatTuple lamHat lamtildeHat fbH'
    let hli_n := linearIndependent_extendTuple_of_concat hli_nr
    let hliHat_n := linearIndependent_extendTuple_of_concat hliHat_nr
    let hG_nr : G ∈ (gmtSubspace H Ω μ (n + r) : Submodule ℂ H) :=
      gmtSubspace_extendTuple_le_concatTuple_left lam lamtilde fb fb' hG_n
    ((gmtTransform H Hhat Ω Ωhat μ μHat (n + r) hli_nr hliHat_nr ⟨G, hG_nr⟩ :
        (gmtSubspace Hhat Ωhat μHat (n + r) : Submodule ℂ Hhat)) : Hhat) =
      ((gmtTransform H Hhat Ω Ωhat (extendTuple lam fb) (extendTuple lamHat fbH) n
          hli_n hliHat_n ⟨G, hG_n⟩ :
        (gmtSubspace Hhat Ωhat (extendTuple lamHat fbH) n : Submodule ℂ Hhat)) : Hhat) := by
  intro μ μHat hli_n hliHat_n hG_nr
  have hmem : ∀ k : Fin n, gmtFun H Ω (extendTuple lam fb) k ∈
      (gmtSubspace H Ω μ (n + r) : Submodule ℂ H) := fun k ↦ by
    refine gmtSubspace_extendTuple_le_concatTuple_left lam lamtilde fb fb' ?_
    rw [← span_gmtFun_eq_gmtSubspace]
    exact Submodule.subset_span ⟨k, rfl⟩
  have hG_sum : G = ∑ k : Fin n,
      ⟪gmtFun H Ω (extendTuple lam fb) k, G⟫_ℂ • gmtFun H Ω (extendTuple lam fb) k := by
    have hproj := gmtPartialSum_eq_starProjection hli_n le_rfl G
    rw [Submodule.starProjection_eq_self_iff.mpr hG_n] at hproj
    exact hproj.symm
  have hG_sub : (⟨G, hG_nr⟩ : (gmtSubspace H Ω μ (n + r) : Submodule ℂ H)) = ∑ k : Fin n,
      ⟪gmtFun H Ω (extendTuple lam fb) k, G⟫_ℂ •
        (⟨gmtFun H Ω (extendTuple lam fb) k, hmem k⟩ :
          (gmtSubspace H Ω μ (n + r) : Submodule ℂ H)) := by
    ext1
    simpa [Submodule.coe_sum, Submodule.coe_smul] using hG_sum
  rw [gmtTransform_apply_eq_sum hli_n hliHat_n ⟨G, hG_n⟩]
  conv_lhs => rw [hG_sub]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfun_eq : gmtFun H Ω (extendTuple lam fb) k = gmtFun H Ω μ k :=
    gmtFun_congr_le (fun j hj ↦ extendTuple_eq_concatTuple_of_lt lam lamtilde fb fb' hj) k.2
  have hfunHat_eq : gmtFun Hhat Ωhat (extendTuple lamHat fbH) k = gmtFun Hhat Ωhat μHat k :=
    gmtFun_congr_le
      (fun j hj ↦ extendTuple_eq_concatTuple_of_lt lamHat lamtildeHat fbH fbH' hj) k.2
  have hmem_k : gmtFun H Ω μ k ∈ (gmtSubspace H Ω μ (n + r) : Submodule ℂ H) := by
    rw [← span_gmtFun_eq_gmtSubspace]
    exact Submodule.subset_span ⟨⟨k.1, by omega⟩, rfl⟩
  have hsub_k : (⟨gmtFun H Ω (extendTuple lam fb) k, hmem k⟩ :
        (gmtSubspace H Ω μ (n + r) : Submodule ℂ H)) =
      ⟨gmtFun H Ω μ k.1, hmem_k⟩ := by
    ext1; exact hfun_eq
  rw [hsub_k, gmtTransform_apply_gmtFun hli_nr hliHat_nr ⟨k.1, by omega⟩ hmem_k, hfunHat_eq]

/-- Weak reduced-order model `\tilde{G}_r = \mathcal{F}_{V_{n+r}^\mu}^{-1}[\hat{G}_r]`
(`eq:weakROM`). -/
def weakRom {n r : ℕ} (lam : Fin n → ↥Ω) (lamtilde : Fin r → ↥Ω)
    (lamHat : Fin n → ↥Ωhat) (lamtildeHat : Fin r → ↥Ωhat)
    (fb : ↥Ω) (fbHat : ↥Ωhat)
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hliHat_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) k))
    {Ghat_r : Hhat} (hGhat_r : Ghat_r ∈
      (gmtSubspace Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) (n + r) : Submodule ℂ Hhat)) :
    H :=
  ((gmtTransform H Hhat Ω Ωhat (concatTuple lam lamtilde fb)
      (concatTuple lamHat lamtildeHat fbHat) (n + r) hli_nr hliHat_nr).symm
    ⟨Ghat_r, hGhat_r⟩ : H)

theorem weakRom_def {n r : ℕ} (lam : Fin n → ↥Ω) (lamtilde : Fin r → ↥Ω)
    (lamHat : Fin n → ↥Ωhat) (lamtildeHat : Fin r → ↥Ωhat)
    (fb : ↥Ω) (fbHat : ↥Ωhat)
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hliHat_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) k))
    {Ghat_r : Hhat} (hGhat_r : Ghat_r ∈
      (gmtSubspace Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) (n + r) : Submodule ℂ Hhat)) :
    weakRom lam lamtilde lamHat lamtildeHat fb fbHat hli_nr hliHat_nr hGhat_r =
      ((gmtTransform H Hhat Ω Ωhat (concatTuple lam lamtilde fb)
          (concatTuple lamHat lamtildeHat fbHat) (n + r) hli_nr hliHat_nr).symm
        ⟨Ghat_r, hGhat_r⟩ : H) := rfl

section WeakModelSpaceExtension

private lemma countable_of_orthonormal {H₁ ι : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [TopologicalSpace.SeparableSpace H₁] {v : ι → H₁}
    (hv : Orthonormal ℂ v) : Countable ι := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense H₁
  have hne : ∀ i : ι, (Metric.ball (v i) (1 / 2) ∩ D).Nonempty := fun i ↦
    hD_dense.inter_open_nonempty (Metric.ball (v i) (1 / 2)) Metric.isOpen_ball
      ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  let f : ι → D := fun i ↦ ⟨(hne i).choose, (hne i).choose_spec.2⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne_ij
    have hi : dist (f i : H₁) (v i) < 1 / 2 := (hne i).choose_spec.1
    have hj : dist (f j : H₁) (v j) < 1 / 2 := (hne j).choose_spec.1
    have hval : (f i : H₁) = (f j : H₁) := congrArg Subtype.val hij
    have hsq : ‖v i - v j‖ ^ 2 = 2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right,
        inner_sub_right, map_sub, map_sub, map_sub,
        ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (v i),
        ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (v j),
        hv.1 i, hv.1 j, hv.2 hne_ij, hv.2 (Ne.symm hne_ij)]
      norm_num
    have hdist : dist (v i) (v j) = Real.sqrt 2 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (v i - v j)), hsq]
    have htri : dist (v i) (v j) ≤ dist (v i) (f i : H₁) + dist (f j : H₁) (v j) := by
      rw [← hval]
      exact dist_triangle (v i) (f i : H₁) (v j)
    rw [dist_comm (v i) (f i : H₁)] at htri
    have hsqrt_gt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have _ : Countable D := hD_cnt.to_subtype
  exact hf_inj.countable

private lemma hilbertBasis_cardinal_eq_aleph0 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [TopologicalSpace.SeparableSpace E]
    (hinf : ¬ Module.Finite ℂ E) {ι : Type*} (b : HilbertBasis ι ℂ E) :
    #ι = ℵ₀ := by
  have hcnt : Countable ι := countable_of_orthonormal b.orthonormal
  have hinf_ι : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have _ : Fintype ι := Fintype.ofFinite ι
    exact hinf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  exact Cardinal.mk_eq_aleph0 ι

/-- Any linear isometry equivalence between finite-dimensional subspaces of separable
infinite-dimensional complex Hilbert spaces extends to a global linear isometry equivalence. -/
theorem exists_linearIsometryEquiv_of_submodule {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [TopologicalSpace.SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [TopologicalSpace.SeparableSpace H₂]
    (hinf₁ : ¬ Module.Finite ℂ H₁) (hinf₂ : ¬ Module.Finite ℂ H₂)
    {U₁ : Submodule ℂ H₁} {U₂ : Submodule ℂ H₂}
    [FiniteDimensional ℂ U₁] [FiniteDimensional ℂ U₂] (T : U₁ ≃ₗᵢ[ℂ] U₂) :
    ∃ F : H₁ ≃ₗᵢ[ℂ] H₂, (∀ u : U₁, (F u.1 : H₂) = T u) ∧
      (∀ v : U₂, F.symm v.1 = (T.symm v : H₁)) := by
  have _ : IsClosed (U₁ : Set H₁) := Submodule.isClosed_of_finiteDimensional U₁
  have _ : IsClosed (U₂ : Set H₂) := Submodule.isClosed_of_finiteDimensional U₂
  have _ : CompleteSpace U₁ᗮ := U₁.isClosed_orthogonal.completeSpace_coe
  have _ : CompleteSpace U₂ᗮ := U₂.isClosed_orthogonal.completeSpace_coe
  have hsep₁ : TopologicalSpace.SeparableSpace U₁ᗮ := inferInstance
  have hsep₂ : TopologicalSpace.SeparableSpace U₂ᗮ := inferInstance
  have hinf₁p : ¬ Module.Finite ℂ U₁ᗮ := by
    intro hfin
    have _ : Module.Finite ℂ (U₁ × U₁ᗮ) := Module.Finite.prod
    have _ : Module.Finite ℂ (WithLp 2 (U₁ × U₁ᗮ)) :=
      Module.Finite.equiv (WithLp.linearEquiv 2 ℂ (U₁ × U₁ᗮ)).symm
    exact hinf₁ (Module.Finite.equiv U₁.orthogonalDecomposition.toLinearEquiv.symm)
  have hinf₂p : ¬ Module.Finite ℂ U₂ᗮ := by
    intro hfin
    have _ : Module.Finite ℂ (U₂ × U₂ᗮ) := Module.Finite.prod
    have _ : Module.Finite ℂ (WithLp 2 (U₂ × U₂ᗮ)) :=
      Module.Finite.equiv (WithLp.linearEquiv 2 ℂ (U₂ × U₂ᗮ)).symm
    exact hinf₂ (Module.Finite.equiv U₂.orthogonalDecomposition.toLinearEquiv.symm)
  obtain ⟨ι₁, b₁, -⟩ := exists_hilbertBasis ℂ U₁ᗮ
  obtain ⟨ι₂, b₂, -⟩ := exists_hilbertBasis ℂ U₂ᗮ
  have hc₁ := hilbertBasis_cardinal_eq_aleph0 hinf₁p b₁
  have hc₂ := hilbertBasis_cardinal_eq_aleph0 hinf₂p b₂
  obtain ⟨Eperp⟩ := (hilbertIsometryEquiv_iff_cardinal_eq b₁ b₂).mpr (by simp [hc₁, hc₂])
  let Eprod : WithLp 2 (U₁ × U₁ᗮ) ≃ₗᵢ[ℂ] WithLp 2 (U₂ × U₂ᗮ) :=
    { toFun := fun p ↦ WithLp.toLp 2 (T p.fst, Eperp p.snd)
      invFun := fun q ↦ WithLp.toLp 2 (T.symm q.fst, Eperp.symm q.snd)
      left_inv := fun p ↦ by
        change WithLp.toLp 2 (T.symm (T p.fst), Eperp.symm (Eperp p.snd)) = p
        rw [T.symm_apply_apply, Eperp.symm_apply_apply]
        rfl
      right_inv := fun q ↦ by
        change WithLp.toLp 2 (T (T.symm q.fst), Eperp (Eperp.symm q.snd)) = q
        rw [T.apply_symm_apply, Eperp.apply_symm_apply]
        rfl
      map_add' := fun p q ↦ by
        change WithLp.toLp 2 (T (p.fst + q.fst), Eperp (p.snd + q.snd)) =
          WithLp.toLp 2 (T p.fst + T q.fst, Eperp p.snd + Eperp q.snd)
        rw [map_add, map_add]
      map_smul' := fun c p ↦ by
        change WithLp.toLp 2 (T (c • p.fst), Eperp (c • p.snd)) =
          WithLp.toLp 2 (c • T p.fst, c • Eperp p.snd)
        rw [map_smul, map_smul]
      norm_map' := fun p ↦ by
        rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
        simp [T.norm_map, Eperp.norm_map] }
  let F : H₁ ≃ₗᵢ[ℂ] H₂ :=
    U₁.orthogonalDecomposition.trans (Eprod.trans U₂.orthogonalDecomposition.symm)
  refine ⟨F, fun u ↦ ?_, fun v ↦ ?_⟩
  · have hdec1 : U₁.orthogonalDecomposition u.1 = WithLp.toLp 2 (u, 0) := by
      calc U₁.orthogonalDecomposition u.1
          = U₁.orthogonalDecomposition
              (U₁.orthogonalDecomposition.symm (WithLp.toLp 2 (u, 0))) := by
              congr 1
              change (u.1 : H₁) = (u.1 : H₁) + (0 : H₁)
              simp
        _ = WithLp.toLp 2 (u, 0) := U₁.orthogonalDecomposition.apply_symm_apply _
    have hdec2 : U₂.orthogonalDecomposition.symm (WithLp.toLp 2 (T u, 0)) = (T u : H₂) := by
      change (T u : H₂) + (0 : H₂) = (T u : H₂)
      simp
    simp only [F, LinearIsometryEquiv.trans_apply, hdec1]
    change U₂.orthogonalDecomposition.symm (WithLp.toLp 2 (T u, Eperp 0)) = (T u : H₂)
    rw [map_zero]
    exact hdec2
  · have hdec2 : U₂.orthogonalDecomposition v.1 = WithLp.toLp 2 (v, 0) := by
      calc U₂.orthogonalDecomposition v.1
          = U₂.orthogonalDecomposition
              (U₂.orthogonalDecomposition.symm (WithLp.toLp 2 (v, 0))) := by
              congr 1
              change (v.1 : H₂) = (v.1 : H₂) + (0 : H₂)
              simp
        _ = WithLp.toLp 2 (v, 0) := U₂.orthogonalDecomposition.apply_symm_apply _
    have hdec1 : U₁.orthogonalDecomposition.symm (WithLp.toLp 2 (T.symm v, 0)) =
        (T.symm v : H₁) := by
      change (T.symm v : H₁) + (0 : H₁) = (T.symm v : H₁)
      simp
    simp only [F, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.trans_apply, hdec2]
    change U₁.orthogonalDecomposition.symm (WithLp.toLp 2 (T.symm v, Eperp.symm 0)) = _
    rw [map_zero]
    exact hdec1

/-- Under separability and infinite dimensionality of `H` and `Hhat`, `weakRom` lies in
`weakModelSpace H Hhat Ωhat r` whenever `Ghat_r ∈ genModelSpace Hhat Ωhat r`. -/
theorem weakRom_mem_weakModelSpace [TopologicalSpace.SeparableSpace H]
    [TopologicalSpace.SeparableSpace Hhat]
    (hinf : ¬ Module.Finite ℂ H) (hinfHat : ¬ Module.Finite ℂ Hhat)
    {n r : ℕ} (lam : Fin n → ↥Ω) (lamtilde : Fin r → ↥Ω)
    (lamHat : Fin n → ↥Ωhat) (lamtildeHat : Fin r → ↥Ωhat)
    (fb : ↥Ω) (fbHat : ↥Ωhat)
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hliHat_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) k))
    {Ghat_r : Hhat}
    (hGhat_r : Ghat_r ∈
      (gmtSubspace Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) (n + r) : Submodule ℂ Hhat))
    (hgen : Ghat_r ∈ genModelSpace Hhat Ωhat r) :
    weakRom lam lamtilde lamHat lamtildeHat fb fbHat hli_nr hliHat_nr hGhat_r ∈
      weakModelSpace H Hhat Ωhat r := by
  have _ : FiniteDimensional ℂ
      (gmtSubspace H Ω (concatTuple lam lamtilde fb) (n + r) : Submodule ℂ H) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have _ : FiniteDimensional ℂ
      (gmtSubspace Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) (n + r) :
        Submodule ℂ Hhat) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let T := gmtTransform H Hhat Ω Ωhat (concatTuple lam lamtilde fb)
    (concatTuple lamHat lamtildeHat fbHat) (n + r) hli_nr hliHat_nr
  obtain ⟨F, _, hFsymm⟩ := exists_linearIsometryEquiv_of_submodule hinf hinfHat T
  refine ⟨F, Ghat_r, hgen, ?_⟩
  exact (hFsymm ⟨Ghat_r, hGhat_r⟩).symm

end WeakModelSpaceExtension

end GmtTransformation

end CausalPrefixAndTransform

end Papers.arxiv_2610_28224
