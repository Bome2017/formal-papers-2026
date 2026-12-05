module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Sai Mineesh Reddy, Navin Kashyap,
   "Asymptotically good CSS codes that realize the logical transversal Clifford group
   fault-tolerantly", arXiv:2601.08568 (v2), https://arxiv.org/abs/2601.08568. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08568.DivisibleCSS
public import Papers.arxiv_2601_08568.SignedCSS
public import Papers.arxiv_2601_08568.Preliminaries
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# $2^p$-Fold Repetition of Divisible CSS Codes (`arXiv:2601.08568v2`, §3.1–§3.2)

Formalizes Step 2 of Section 3.1, Section 3.2, and the corresponding Appendix A proofs of
Reddy–Kashyap (`arXiv:2601.08568v2`) under standard Lean axioms:

1. **$2^p$-fold repetition code (`repPowTwoVec`, `repPowTwoCode`)**: embeds $\mathbb{F}_2^m$
   into $\mathbb{F}_2^{2^p m}$ via `finProdFinEquiv`, preserving code dimension and coset bases
   while scaling Hamming weights by $2^p$.
2. **Block-zero embedding (`blockZeroEmbed`)**: embeds $\mathbb{F}_2^m$ into the first block of
   $\mathbb{F}_2^{2^p m}$, preserving Hamming weights and dual membership.
3. **Parameters and stabilizers (`lemma_11_dim`, `lemma_11_dist`, `remark_13_stabilizers`,
   `lemma_13_params`)**: dimension preservation, distance identities $d_X^{(p)} = 2^p d_X$ and
   $d_Z^{(p)} = d_Z$, stabilizer weight bounds, and $[[2^p (n - t), t, \ge t]]_2$ parameters of
   $\mathrm{CSS}(C_1^{(p)}, C_2^{(p)})$.
4. **Logical transversal $Z$-rotations (`lemma_16_action_ket`, `lemma_16_rotation`,
   `lemma_16_identity`)**: physical transversal $R_Z(\pi / 2^l)$ realizes logical transversal
   $R_Z(\pi / 2^{l - p})^\dagger$ for $p \le l \le m + p - 1$ and the logical identity for
   $l < p$.
-/

public section

namespace Papers.arxiv_2601_08568

open QuantumInformation TauCeti

section RepetitionCode

/-- The $2^p$-fold repetition $(v, \dots, v) \in \mathbb{F}_2^{2^p m}$ of a binary vector
$v \in \mathbb{F}_2^m$, indexed via `finProdFinEquiv`. -/
def repPowTwoVec {m : ℕ} (p : ℕ) (v : Fin m → ZMod 2) : Fin (2 ^ p * m) → ZMod 2 :=
  fun i ↦ v (finProdFinEquiv.symm i).2

/-- Definitional expansion of `repPowTwoVec`. -/
lemma repPowTwoVec_def {m : ℕ} (p : ℕ) (v : Fin m → ZMod 2) :
    repPowTwoVec p v = fun i ↦ v (finProdFinEquiv.symm i).2 := by
  rfl

/-- Coordinate evaluation of `repPowTwoVec`. -/
@[simp, grind =]
lemma repPowTwoVec_apply {m : ℕ} (p : ℕ) (v : Fin m → ZMod 2) (i : Fin (2 ^ p * m)) :
    repPowTwoVec p v i = v (finProdFinEquiv.symm i).2 := by
  rfl

/-- Evaluation of `repPowTwoVec` on paired block and coordinate indices. -/
lemma repPowTwoVec_finProdFinEquiv {m : ℕ} (p : ℕ) (v : Fin m → ZMod 2)
    (j : Fin (2 ^ p)) (r : Fin m) :
    repPowTwoVec p v (finProdFinEquiv (j, r)) = v r := by
  rw [repPowTwoVec_apply, Equiv.symm_apply_apply]

/-- Repeating the zero vector yields the zero vector. -/
@[simp]
lemma repPowTwoVec_zero {m : ℕ} (p : ℕ) :
    repPowTwoVec p (0 : Fin m → ZMod 2) = 0 := by
  ext i; rfl

/-- `repPowTwoVec` preserves vector addition. -/
lemma repPowTwoVec_add {m : ℕ} (p : ℕ) (u v : Fin m → ZMod 2) :
    repPowTwoVec p (u + v) = repPowTwoVec p u + repPowTwoVec p v := by
  ext i; rfl

/-- `repPowTwoVec` preserves scalar multiplication. -/
lemma repPowTwoVec_smul {m : ℕ} (p : ℕ) (c : ZMod 2) (v : Fin m → ZMod 2) :
    repPowTwoVec p (c • v) = c • repPowTwoVec p v := by
  ext i; rfl

/-- `repPowTwoVec` preserves componentwise (Schur) multiplication. -/
lemma repPowTwoVec_mul {m : ℕ} (p : ℕ) (u v : Fin m → ZMod 2) :
    repPowTwoVec p (u * v) = repPowTwoVec p u * repPowTwoVec p v := by
  ext i; rfl

/-- `repPowTwoVec` is injective because $2^p \ge 1$. -/
lemma repPowTwoVec_injective {m : ℕ} (p : ℕ) :
    Function.Injective (repPowTwoVec (m := m) p) := by
  intro u v huv
  ext r
  have h := congrFun huv (finProdFinEquiv (⟨0, Nat.two_pow_pos p⟩, r))
  rwa [repPowTwoVec_finProdFinEquiv, repPowTwoVec_finProdFinEquiv] at h

/-- The $2^p$-fold repetition embedding as an $\mathbb{F}_2$-linear map. -/
def repPowTwoLinearMap (p m : ℕ) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ p * m) → ZMod 2) where
  toFun := repPowTwoVec p
  map_add' := repPowTwoVec_add p
  map_smul' := repPowTwoVec_smul p

/-- Application of `repPowTwoLinearMap`. -/
@[simp]
lemma repPowTwoLinearMap_apply (p m : ℕ) (v : Fin m → ZMod 2) :
    repPowTwoLinearMap p m v = repPowTwoVec p v := by
  rfl

/-- `repPowTwoLinearMap` is injective. -/
lemma repPowTwoLinearMap_injective (p m : ℕ) :
    Function.Injective (repPowTwoLinearMap p m) :=
  repPowTwoVec_injective p

/-- The $2^p$-fold repetition code $C^{(p)} = \{ (v, \dots, v) : v \in C \}$. -/
def repPowTwoCode {m : ℕ} (p : ℕ) (C : LinearCode (ZMod 2) (Fin m)) :
    LinearCode (ZMod 2) (Fin (2 ^ p * m)) :=
  C.map (repPowTwoLinearMap p m)

/-- Definitional expansion of `repPowTwoCode`. -/
lemma repPowTwoCode_def {m : ℕ} (p : ℕ) (C : LinearCode (ZMod 2) (Fin m)) :
    repPowTwoCode p C = C.map (repPowTwoLinearMap p m) := by
  rfl

/-- Membership characterization for `repPowTwoCode`. -/
@[simp]
lemma mem_repPowTwoCode {m : ℕ} (p : ℕ) (C : LinearCode (ZMod 2) (Fin m))
    {w : Fin (2 ^ p * m) → ZMod 2} :
    w ∈ repPowTwoCode p C ↔ ∃ v ∈ C, repPowTwoVec p v = w := by
  rw [repPowTwoCode_def, Submodule.mem_map]
  rfl

/-- A repeated vector belongs to $C^{(p)}$ if and only if the base vector belongs to $C$. -/
lemma repPowTwoVec_mem_repPowTwoCode_iff {m : ℕ} (p : ℕ)
    {C : LinearCode (ZMod 2) (Fin m)} {v : Fin m → ZMod 2} :
    repPowTwoVec p v ∈ repPowTwoCode p C ↔ v ∈ C := by
  rw [mem_repPowTwoCode]
  exact ⟨fun ⟨u, hu, huv⟩ ↦ repPowTwoVec_injective p huv ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩

/-- Inclusion monotonicity of $2^p$-fold repetition codes. -/
lemma repPowTwoCode_mono {m : ℕ} (p : ℕ) {C₁ C₂ : LinearCode (ZMod 2) (Fin m)}
    (h : C₂ ≤ C₁) :
    repPowTwoCode p C₂ ≤ repPowTwoCode p C₁ := by
  rw [repPowTwoCode_def, repPowTwoCode_def]
  exact Submodule.map_mono h

/-- Strict inclusion monotonicity of $2^p$-fold repetition codes. -/
lemma repPowTwoCode_strictMono {m : ℕ} (p : ℕ) {C₁ C₂ : LinearCode (ZMod 2) (Fin m)}
    (h : C₂ < C₁) :
    repPowTwoCode p C₂ < repPowTwoCode p C₁ := by
  refine lt_of_le_of_ne (repPowTwoCode_mono p h.le) fun heq ↦ ?_
  obtain ⟨x, hx₁, hx₂⟩ := IsConcreteLE.exists_of_lt h
  have hmem : repPowTwoVec p x ∈ repPowTwoCode p C₂ := by
    rw [heq]
    exact (repPowTwoVec_mem_repPowTwoCode_iff p).mpr hx₁
  exact hx₂ ((repPowTwoVec_mem_repPowTwoCode_iff p).mp hmem)

private lemma hammingNorm_eq_sum_ite {ι : Type*} [Fintype ι] (v : ι → ZMod 2) :
    hammingNorm v = ∑ i : ι, if v i ≠ 0 then 1 else 0 := by
  classical
  rw [hammingNorm, Finset.card_filter]

/-- Repeating a vector $2^p$ times multiplies its Hamming weight by $2^p$. -/
theorem hammingNorm_repPowTwoVec {m : ℕ} (p : ℕ) (v : Fin m → ZMod 2) :
    hammingNorm (repPowTwoVec p v) = 2 ^ p * hammingNorm v := by
  rw [hammingNorm_eq_sum_ite, hammingNorm_eq_sum_ite]
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin (2 ^ p) × Fin m ↦ if v q.2 ≠ 0 then 1 else 0)
    (fun i : Fin (2 ^ p * m) ↦ if repPowTwoVec p v i ≠ 0 then 1 else 0)
    fun ⟨j, r⟩ ↦ by rw [repPowTwoVec_finProdFinEquiv]]
  rw [Fintype.sum_prod_type]
  have hconst : (∑ _ : Fin (2 ^ p), ∑ y : Fin m, if v y ≠ 0 then 1 else 0) =
      (Finset.univ : Finset (Fin (2 ^ p))).card • ∑ y : Fin m, if v y ≠ 0 then 1 else 0 :=
    Finset.sum_const _
  rw [hconst, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- $2^p$-fold repetition preserves the $\mathbb{F}_2$-dimension of a linear code. -/
theorem finrank_repPowTwoCode {m : ℕ} (p : ℕ) (C : LinearCode (ZMod 2) (Fin m)) :
    Module.finrank (ZMod 2) (repPowTwoCode p C) = Module.finrank (ZMod 2) C := by
  rw [repPowTwoCode_def]
  exact (Submodule.equivMapOfInjective (repPowTwoLinearMap p m)
    (repPowTwoLinearMap_injective p m) C).finrank_eq.symm

/-- Repeating coset basis vectors commutes with forming coset representatives. -/
lemma cosetRep_repPowTwo {k m : ℕ} (p : ℕ) (y : Fin k → (Fin m → ZMod 2))
    (a : Fin k → ZMod 2) :
    cosetRep (fun i ↦ repPowTwoVec p (y i)) a = repPowTwoVec p (cosetRep y a) := by
  rw [cosetRep_def, cosetRep_def]
  change (∑ i : Fin k, a i • repPowTwoLinearMap p m (y i)) =
    repPowTwoLinearMap p m (∑ i : Fin k, a i • y i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]

/-- Repeating a coset basis of $C_1 / C_2$ yields a coset basis of $C_1^{(p)} / C_2^{(p)}$. -/
theorem repPowTwo_isCosetBasis {k m : ℕ} (p : ℕ) {C₁ C₂ : LinearCode (ZMod 2) (Fin m)}
    {y : Fin k → (Fin m → ZMod 2)} (hy : IsCosetBasis C₁ C₂ y) :
    IsCosetBasis (repPowTwoCode p C₁) (repPowTwoCode p C₂) (fun i ↦ repPowTwoVec p (y i)) := by
  have hmem : ∀ i : Fin k, repPowTwoVec p (y i) ∈ repPowTwoCode p C₁ := fun i ↦
    (repPowTwoVec_mem_repPowTwoCode_iff p).mpr (hy.mem i)
  refine ⟨hmem, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    let qP := (repPowTwoCode p C₂).comap (repPowTwoCode p C₁).subtype
    have hmem_rep : cosetRep (fun i ↦ repPowTwoVec p (y i)) a ∈ repPowTwoCode p C₁ := by
      rw [cosetRep_def]
      exact (repPowTwoCode p C₁).sum_mem fun i _ ↦
        (repPowTwoCode p C₁).smul_mem (a i) (hmem i)
    have hsumP : (⟨cosetRep (fun i ↦ repPowTwoVec p (y i)) a, hmem_rep⟩ :
        repPowTwoCode p C₁) = ∑ i : Fin k, a i • ⟨repPowTwoVec p (y i), hmem i⟩ := by
      ext1; simp [cosetRep_def]
    have hqP : Submodule.Quotient.mk (p := qP)
        ⟨cosetRep (fun i ↦ repPowTwoVec p (y i)) a, hmem_rep⟩ = 0 := by
      change qP.mkQ _ = 0
      rw [hsumP, map_sum]; simp only [map_smul]; exact ha
    rw [Submodule.Quotient.mk_eq_zero] at hqP
    have hcoset : cosetRep y a ∈ C₂ := by
      have h1 : cosetRep (fun i ↦ repPowTwoVec p (y i)) a ∈ repPowTwoCode p C₂ := hqP
      rwa [cosetRep_repPowTwo, repPowTwoVec_mem_repPowTwoCode_iff] at h1
    let q := C₂.comap C₁.subtype
    have hsum : (⟨cosetRep y a, hy.cosetRep_mem a⟩ : C₁) =
        ∑ i : Fin k, a i • ⟨y i, hy.mem i⟩ := by
      ext1; simp [cosetRep_def]
    have hq : ∑ i : Fin k, a i • Submodule.Quotient.mk (p := q) ⟨y i, hy.mem i⟩ = 0 := by
      change ∑ i : Fin k, a i • q.mkQ ⟨y i, hy.mem i⟩ = 0
      simp_rw [← map_smul]
      rw [← map_sum, ← hsum]
      exact (Submodule.Quotient.mk_eq_zero q).mpr hcoset
    exact Fintype.linearIndependent_iff.mp hy.linIndep a hq
  · rw [eq_top_iff]
    rintro ⟨w, hw⟩ _
    obtain ⟨v, hv, rfl⟩ := (mem_repPowTwoCode p C₁).mp hw
    obtain ⟨⟨a, ⟨x, hx⟩⟩, hdecomp, _⟩ := hy.existsUnique_decomp hv
    dsimp only at hdecomp
    let qP := (repPowTwoCode p C₂).comap (repPowTwoCode p C₁).subtype
    have hx₁ : x ∈ C₁ := by
      have hsub : v - cosetRep y a = x := by rw [hdecomp, add_sub_cancel_left]
      exact hsub ▸ C₁.sub_mem hv (hy.cosetRep_mem a)
    have hdiff : (⟨repPowTwoVec p v, hw⟩ : repPowTwoCode p C₁) -
        ∑ i : Fin k, a i • ⟨repPowTwoVec p (y i), hmem i⟩ =
        ⟨repPowTwoVec p x, (repPowTwoVec_mem_repPowTwoCode_iff p).mpr hx₁⟩ := by
      ext1
      simp only [Submodule.coe_sub, Submodule.coe_sum, SetLike.val_smul]
      rw [← cosetRep_def, cosetRep_repPowTwo, hdecomp, repPowTwoVec_add, add_sub_cancel_left]
    have hq_eq : Submodule.Quotient.mk (p := qP) ⟨repPowTwoVec p v, hw⟩ =
        ∑ i : Fin k, a i • Submodule.Quotient.mk (p := qP) ⟨repPowTwoVec p (y i), hmem i⟩ := by
      change qP.mkQ _ = ∑ i : Fin k, a i • qP.mkQ _
      rw [← sub_eq_zero]
      simp_rw [← map_smul]
      rw [← map_sum, ← map_sub, hdiff]
      exact (Submodule.Quotient.mk_eq_zero qP).mpr
        ((repPowTwoVec_mem_repPowTwoCode_iff p).mpr hx)
    change Submodule.Quotient.mk (p := qP) ⟨repPowTwoVec p v, hw⟩ ∈ _
    rw [hq_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end RepetitionCode

section BlockZeroAndBlockSum

/-- Embedding of $z \in \mathbb{F}_2^m$ into block $0$ of $\mathbb{F}_2^{2^p m}$, producing
$(z, 0, \dots, 0)$. -/
def blockZeroEmbed {m : ℕ} (p : ℕ) (z : Fin m → ZMod 2) : Fin (2 ^ p * m) → ZMod 2 :=
  fun i ↦ if (finProdFinEquiv.symm i).1 = ⟨0, Nat.two_pow_pos p⟩ then
    z (finProdFinEquiv.symm i).2 else 0

/-- Definitional expansion of `blockZeroEmbed`. -/
lemma blockZeroEmbed_def {m : ℕ} (p : ℕ) (z : Fin m → ZMod 2) :
    blockZeroEmbed p z =
      fun i ↦ if (finProdFinEquiv.symm i).1 = ⟨0, Nat.two_pow_pos p⟩ then
        z (finProdFinEquiv.symm i).2 else 0 := by
  rfl

/-- Coordinate evaluation of `blockZeroEmbed`. -/
@[simp, grind =]
lemma blockZeroEmbed_apply {m : ℕ} (p : ℕ) (z : Fin m → ZMod 2) (i : Fin (2 ^ p * m)) :
    blockZeroEmbed p z i =
      if (finProdFinEquiv.symm i).1 = ⟨0, Nat.two_pow_pos p⟩ then
        z (finProdFinEquiv.symm i).2 else 0 := by
  rfl

/-- Evaluation of `blockZeroEmbed` on paired block and coordinate indices. -/
lemma blockZeroEmbed_finProdFinEquiv {m : ℕ} (p : ℕ) (z : Fin m → ZMod 2)
    (j : Fin (2 ^ p)) (r : Fin m) :
    blockZeroEmbed p z (finProdFinEquiv (j, r)) =
      if j = ⟨0, Nat.two_pow_pos p⟩ then z r else 0 := by
  rw [blockZeroEmbed_apply, Equiv.symm_apply_apply]

/-- `blockZeroEmbed` preserves Hamming weight. -/
theorem hammingNorm_blockZeroEmbed {m : ℕ} (p : ℕ) (z : Fin m → ZMod 2) :
    hammingNorm (blockZeroEmbed p z) = hammingNorm z := by
  rw [hammingNorm_eq_sum_ite, hammingNorm_eq_sum_ite]
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin (2 ^ p) × Fin m ↦
      if (if q.1 = ⟨0, Nat.two_pow_pos p⟩ then z q.2 else 0) ≠ 0 then 1 else 0)
    (fun i : Fin (2 ^ p * m) ↦ if blockZeroEmbed p z i ≠ 0 then 1 else 0)
    fun ⟨j, r⟩ ↦ by rw [blockZeroEmbed_finProdFinEquiv]]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (⟨0, Nat.two_pow_pos p⟩ : Fin (2 ^ p))]
  · simp
  · intro j _ hj
    exact Finset.sum_eq_zero fun r _ ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `blockZeroEmbed` is injective. -/
lemma blockZeroEmbed_injective {m : ℕ} (p : ℕ) :
    Function.Injective (blockZeroEmbed (m := m) p) := by
  intro u v huv
  ext r
  have h := congrFun huv (finProdFinEquiv (⟨0, Nat.two_pow_pos p⟩, r))
  simpa [blockZeroEmbed_finProdFinEquiv] using h

/-- `blockZeroEmbed` preserves nonzeroness. -/
lemma blockZeroEmbed_ne_zero {m : ℕ} (p : ℕ) {z : Fin m → ZMod 2} (hz : z ≠ 0) :
    blockZeroEmbed p z ≠ 0 := by
  intro h0
  apply hz
  apply blockZeroEmbed_injective p
  rw [h0]
  ext i; simp

/-- Dot product between `blockZeroEmbed p z` and `repPowTwoVec p v` equals `z ⬝ᵥ v`. -/
lemma dotProduct_blockZeroEmbed_repPowTwoVec {m : ℕ} (p : ℕ) (z v : Fin m → ZMod 2) :
    blockZeroEmbed p z ⬝ᵥ repPowTwoVec p v = z ⬝ᵥ v := by
  rw [dotProduct, dotProduct]
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin (2 ^ p) × Fin m ↦
      (if q.1 = ⟨0, Nat.two_pow_pos p⟩ then z q.2 else 0) * v q.2)
    (fun i : Fin (2 ^ p * m) ↦ blockZeroEmbed p z i * repPowTwoVec p v i)
    fun ⟨j, r⟩ ↦ by rw [blockZeroEmbed_finProdFinEquiv, repPowTwoVec_finProdFinEquiv]]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (⟨0, Nat.two_pow_pos p⟩ : Fin (2 ^ p))]
  · simp
  · intro j _ hj
    exact Finset.sum_eq_zero fun r _ ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Block-zero embedding membership in the Euclidean dual of $C^{(p)}$ is equivalent to
membership in $C^\perp$. -/
theorem blockZeroEmbed_mem_repPowTwoCode_euclideanDual_iff {m : ℕ} (p : ℕ)
    {C : LinearCode (ZMod 2) (Fin m)} {z : Fin m → ZMod 2} :
    blockZeroEmbed p z ∈ (repPowTwoCode p C).euclideanDual ↔ z ∈ C.euclideanDual := by
  rw [Submodule.mem_euclideanDual', Submodule.mem_euclideanDual']
  constructor
  · intro h v hv
    rw [← dotProduct_blockZeroEmbed_repPowTwoVec p z v]
    exact h (repPowTwoVec p v) ((repPowTwoVec_mem_repPowTwoCode_iff p).mpr hv)
  · intro h w hw
    obtain ⟨v, hv, rfl⟩ := (mem_repPowTwoCode p C).mp hw
    rw [dotProduct_blockZeroEmbed_repPowTwoVec]
    exact h v hv

/-- If $z \in C^\perp$, then $(z, 0, \dots, 0) \in (C^{(p)})^\perp$. -/
lemma blockZeroEmbed_mem_repPowTwoCode_euclideanDual {m : ℕ} (p : ℕ)
    {C : LinearCode (ZMod 2) (Fin m)} {z : Fin m → ZMod 2} (hz : z ∈ C.euclideanDual) :
    blockZeroEmbed p z ∈ (repPowTwoCode p C).euclideanDual :=
  (blockZeroEmbed_mem_repPowTwoCode_euclideanDual_iff p).mpr hz

private def blockSum {m : ℕ} (p : ℕ) (z : Fin (2 ^ p * m) → ZMod 2) : Fin m → ZMod 2 :=
  fun r ↦ ∑ j : Fin (2 ^ p), z (finProdFinEquiv (j, r))

private lemma dotProduct_blockSum {m : ℕ} (p : ℕ) (z : Fin (2 ^ p * m) → ZMod 2)
    (v : Fin m → ZMod 2) :
    blockSum p z ⬝ᵥ v = z ⬝ᵥ repPowTwoVec p v := by
  rw [dotProduct, dotProduct]
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin (2 ^ p) × Fin m ↦ z (finProdFinEquiv q) * v q.2)
    (fun i : Fin (2 ^ p * m) ↦ z i * repPowTwoVec p v i)
    fun ⟨j, r⟩ ↦ by rw [repPowTwoVec_finProdFinEquiv]]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [blockSum, Finset.sum_mul]

private lemma blockSum_mem_euclideanDual_iff {m : ℕ} (p : ℕ)
    {C : LinearCode (ZMod 2) (Fin m)} {z : Fin (2 ^ p * m) → ZMod 2} :
    blockSum p z ∈ C.euclideanDual ↔ z ∈ (repPowTwoCode p C).euclideanDual := by
  rw [Submodule.mem_euclideanDual', Submodule.mem_euclideanDual']
  constructor
  · intro h w hw
    obtain ⟨v, hv, rfl⟩ := (mem_repPowTwoCode p C).mp hw
    rw [← dotProduct_blockSum]
    exact h v hv
  · intro h v hv
    rw [dotProduct_blockSum]
    exact h (repPowTwoVec p v) ((repPowTwoVec_mem_repPowTwoCode_iff p).mpr hv)

private lemma hammingNorm_blockSum_le {m : ℕ} (p : ℕ) (z : Fin (2 ^ p * m) → ZMod 2) :
    hammingNorm (blockSum p z) ≤ hammingNorm z := by
  rw [hammingNorm_eq_sum_ite, hammingNorm_eq_sum_ite]
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin (2 ^ p) × Fin m ↦ if z (finProdFinEquiv q) ≠ 0 then 1 else 0)
    (fun i : Fin (2 ^ p * m) ↦ if z i ≠ 0 then 1 else 0)
    fun _ ↦ rfl]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  by_cases hr : blockSum p z r = 0
  · simp [hr]
  · simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte]
    have hex : ∃ j ∈ (Finset.univ : Finset (Fin (2 ^ p))), z (finProdFinEquiv (j, r)) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hr
      exact Finset.sum_eq_zero fun j hj ↦ hall j hj
    obtain ⟨j, hj, hjne⟩ := hex
    calc (1 : ℕ) = if z (finProdFinEquiv (j, r)) ≠ 0 then 1 else 0 := by simp [hjne]
      _ ≤ ∑ x : Fin (2 ^ p), if z (finProdFinEquiv (x, r)) ≠ 0 then 1 else 0 :=
        Finset.single_le_sum
          (f := fun x : Fin (2 ^ p) ↦ if z (finProdFinEquiv (x, r)) ≠ 0 then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) hj

end BlockZeroAndBlockSum

section Lemma11Remark13Lemma13

/-- Lemma 4, Item 1: $2^p$-fold repetition preserves the dimensions of both codes,
$\dim(C_1^{(p)}) = \dim(C_1)$ and $\dim(C_2^{(p)}) = \dim(C_2)$. -/
theorem lemma_11_dim {m : ℕ} (p : ℕ) (C₁ C₂ : LinearCode (ZMod 2) (Fin m)) :
    Module.finrank (ZMod 2) (repPowTwoCode p C₁) = Module.finrank (ZMod 2) C₁ ∧
      Module.finrank (ZMod 2) (repPowTwoCode p C₂) = Module.finrank (ZMod 2) C₂ :=
  ⟨finrank_repPowTwoCode p C₁, finrank_repPowTwoCode p C₂⟩

/-- Lemma 4, Item 2: for $C_2 \le C_1$, $2^p$-fold repetition scales the CSS $X$-distance by
$2^p$ and leaves the CSS $Z$-distance unchanged: $d_X^{(p)} = 2^p d_X$ and $d_Z^{(p)} = d_Z$. -/
theorem lemma_11_dist {m : ℕ} (p : ℕ) {C₁ C₂ : LinearCode (ZMod 2) (Fin m)}
    (hOrth : C₂ ≤ C₁) :
    cssXDist (repPowTwoCode p C₁) (repPowTwoCode p C₂) = 2 ^ p * cssXDist C₁ C₂ ∧
      cssZDist (repPowTwoCode p C₁) (repPowTwoCode p C₂) = cssZDist C₁ C₂ := by
  by_cases heq : C₂ = C₁
  · subst heq
    rw [cssXDist_eq_zero_of_le le_rfl, cssXDist_eq_zero_of_le le_rfl, mul_zero,
      cssZDist_eq_zero_of_le le_rfl, cssZDist_eq_zero_of_le le_rfl]
    exact ⟨rfl, rfl⟩
  · have hLt : C₂ < C₁ := lt_of_le_of_ne hOrth heq
    have hLt' : repPowTwoCode p C₂ < repPowTwoCode p C₁ := repPowTwoCode_strictMono p hLt
    constructor
    · refine le_antisymm ?_ ?_
      · obtain ⟨x, hx₁, hx₂, hwx⟩ := exists_mem_sdiff_hammingNorm_eq_cssXDist hLt
        have h1 : repPowTwoVec p x ∈ repPowTwoCode p C₁ :=
          (repPowTwoVec_mem_repPowTwoCode_iff p).mpr hx₁
        have h2 : repPowTwoVec p x ∉ repPowTwoCode p C₂ := fun hm ↦
          hx₂ ((repPowTwoVec_mem_repPowTwoCode_iff p).mp hm)
        calc cssXDist (repPowTwoCode p C₁) (repPowTwoCode p C₂)
            ≤ hammingNorm (repPowTwoVec p x) := cssXDist_le_hammingNorm h1 h2
          _ = 2 ^ p * hammingNorm x := hammingNorm_repPowTwoVec p x
          _ = 2 ^ p * cssXDist C₁ C₂ := by rw [hwx]
      · rw [le_cssXDist_iff hLt']
        intro w hw₁ hw₂
        obtain ⟨x, hx₁, rfl⟩ := (mem_repPowTwoCode p C₁).mp hw₁
        have hx₂ : x ∉ C₂ := fun hm ↦ hw₂ ((repPowTwoVec_mem_repPowTwoCode_iff p).mpr hm)
        rw [hammingNorm_repPowTwoVec]
        exact Nat.mul_le_mul_left (2 ^ p) (cssXDist_le_hammingNorm hx₁ hx₂)
    · refine le_antisymm ?_ ?_
      · obtain ⟨z, hz₂, hz₁, hwz⟩ := exists_mem_sdiff_hammingNorm_eq_cssZDist hLt
        have h2 : blockZeroEmbed p z ∈ (repPowTwoCode p C₂).euclideanDual :=
          (blockZeroEmbed_mem_repPowTwoCode_euclideanDual_iff p).mpr hz₂
        have h1 : blockZeroEmbed p z ∉ (repPowTwoCode p C₁).euclideanDual := fun hm ↦
          hz₁ ((blockZeroEmbed_mem_repPowTwoCode_euclideanDual_iff p).mp hm)
        calc cssZDist (repPowTwoCode p C₁) (repPowTwoCode p C₂)
            ≤ hammingNorm (blockZeroEmbed p z) := cssZDist_le_hammingNorm h2 h1
          _ = hammingNorm z := hammingNorm_blockZeroEmbed p z
          _ = cssZDist C₁ C₂ := hwz
      · rw [le_cssZDist_iff hLt']
        intro z hz₂ hz₁
        have hs₂ : blockSum p z ∈ C₂.euclideanDual :=
          (blockSum_mem_euclideanDual_iff p).mpr hz₂
        have hs₁ : blockSum p z ∉ C₁.euclideanDual := fun hm ↦
          hz₁ ((blockSum_mem_euclideanDual_iff p).mp hm)
        exact (cssZDist_le_hammingNorm hs₂ hs₁).trans (hammingNorm_blockSum_le p z)

/-- Remark 5: for every $x \in C_2$ and $z \in C_1^\perp$, the repeated vector $(x, \dots, x)$
belongs to $C_2^{(p)}$ with weight $2^p w_H(x)$ and the block-zero vector $(z, 0, \dots, 0)$
belongs to $(C_1^{(p)})^\perp$ with weight $w_H(z)$, giving $X$- and $Z$-stabilizers of
$\mathrm{CSS}(C_1^{(p)}, C_2^{(p)})$ of weight at least $2^p t \ge t$ and $t$, respectively,
when $x \ne 0$ or $z \ne 0$. -/
theorem remark_13_stabilizers {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (p : ℕ)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2))
    (hd : 2 * t ≤ (systematicCode hkn A : Set (Fin n → ZMod 2)).hammingMinDist)
    (hdDual : 2 * t ≤
      ((systematicCode hkn A).euclideanDual : Set (Fin n → ZMod 2)).hammingMinDist) :
    (∀ x ∈ step1Code₂ htk hkn A,
      repPowTwoVec p x ∈ repPowTwoCode p (step1Code₂ htk hkn A) ∧
      signedPauliX 0 (repPowTwoVec p x) ∈
        signedCSSStabilizerGroup (repPowTwoCode p (step1Code₁ htk hkn A))
          (repPowTwoCode p (step1Code₂ htk hkn A)) 0 0 ∧
      hammingNorm (repPowTwoVec p x) = 2 ^ p * hammingNorm x ∧
      (x ≠ 0 → 2 ^ p * t ≤ hammingNorm (repPowTwoVec p x) ∧
        t ≤ hammingNorm (repPowTwoVec p x))) ∧
    (∀ z ∈ (step1Code₁ htk hkn A).euclideanDual,
      blockZeroEmbed p z ∈ (repPowTwoCode p (step1Code₁ htk hkn A)).euclideanDual ∧
      signedPauliZ 0 (blockZeroEmbed p z) ∈
        signedCSSStabilizerGroup (repPowTwoCode p (step1Code₁ htk hkn A))
          (repPowTwoCode p (step1Code₂ htk hkn A)) 0 0 ∧
      hammingNorm (blockZeroEmbed p z) = hammingNorm z ∧
      (z ≠ 0 → t ≤ hammingNorm (blockZeroEmbed p z))) := by
  obtain ⟨hX_wt, hZ_wt⟩ := remark_10 htk hkn A hd hdDual
  refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · have hmem : repPowTwoVec p x ∈ repPowTwoCode p (step1Code₂ htk hkn A) :=
      (repPowTwoVec_mem_repPowTwoCode_iff p).mpr hx
    have hwt : hammingNorm (repPowTwoVec p x) = 2 ^ p * hammingNorm x :=
      hammingNorm_repPowTwoVec p x
    refine ⟨hmem, signedPauliX_mem_signedCSSStabilizerGroup _ _ 0 0 hmem, hwt, fun hx0 ↦ ?_⟩
    have hge : 2 ^ p * t ≤ hammingNorm (repPowTwoVec p x) := by
      rw [hwt]
      exact Nat.mul_le_mul_left (2 ^ p) (hX_wt x hx hx0)
    have h1 : t ≤ 2 ^ p * t := by
      simpa using Nat.mul_le_mul_right t (Nat.one_le_two_pow (n := p))
    exact ⟨hge, h1.trans hge⟩
  · have hmem : blockZeroEmbed p z ∈ (repPowTwoCode p (step1Code₁ htk hkn A)).euclideanDual :=
      blockZeroEmbed_mem_repPowTwoCode_euclideanDual p hz
    have hwt : hammingNorm (blockZeroEmbed p z) = hammingNorm z :=
      hammingNorm_blockZeroEmbed p z
    refine ⟨hmem, signedPauliZ_mem_signedCSSStabilizerGroup _ _ 0 0 hmem, hwt, fun hz0 ↦ ?_⟩
    rw [hwt]
    exact hZ_wt z hz hz0

/-- Lemma 6: $\mathrm{CSS}(C_1^{(p)}, C_2^{(p)})$ is a $[[2^p (n - t), t, \ge t]]_2$ quantum
CSS code. -/
theorem lemma_13_params {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hm : 2 ≤ m) (p : ℕ)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    (hd : 2 * t ≤ (systematicCode hkn A : Set (Fin n → ZMod 2)).hammingMinDist)
    (hdDual : 2 * t ≤
      ((systematicCode hkn A).euclideanDual : Set (Fin n → ZMod 2)).hammingMinDist) :
    repPowTwoCode p (step1Code₂ htk hkn A) ≤ repPowTwoCode p (step1Code₁ htk hkn A) ∧
      Module.finrank (ZMod 2) (repPowTwoCode p (step1Code₁ htk hkn A)) -
        Module.finrank (ZMod 2) (repPowTwoCode p (step1Code₂ htk hkn A)) = t ∧
      Module.finrank ℂ (signedCSSCodeSpace
        (repPowTwoCode p (step1Code₁ htk hkn A))
        (repPowTwoCode p (step1Code₂ htk hkn A)) 0 0) = 2 ^ t ∧
      t ≤ cssXDist (repPowTwoCode p (step1Code₁ htk hkn A))
        (repPowTwoCode p (step1Code₂ htk hkn A)) ∧
      t ≤ cssZDist (repPowTwoCode p (step1Code₁ htk hkn A))
        (repPowTwoCode p (step1Code₂ htk hkn A)) ∧
      t ≤ cssMinDist (repPowTwoCode p (step1Code₁ htk hkn A))
        (repPowTwoCode p (step1Code₂ htk hkn A)) := by
  obtain ⟨hle1, _, hx1, hz1, _⟩ := lemma_9a htk hkn hm hdiv hd hdDual
  obtain ⟨hdim1, hdim2⟩ := lemma_7_dim htk hkn hm hdiv
  obtain ⟨hrep_dim1, hrep_dim2⟩ := lemma_11_dim p (step1Code₁ htk hkn A) (step1Code₂ htk hkn A)
  obtain ⟨hrep_dx, hrep_dz⟩ := lemma_11_dist p hle1
  have hle : repPowTwoCode p (step1Code₂ htk hkn A) ≤
      repPowTwoCode p (step1Code₁ htk hkn A) :=
    repPowTwoCode_mono p hle1
  have hsub : Module.finrank (ZMod 2) (repPowTwoCode p (step1Code₁ htk hkn A)) -
      Module.finrank (ZMod 2) (repPowTwoCode p (step1Code₂ htk hkn A)) = t := by
    rw [hrep_dim1, hrep_dim2, hdim1, hdim2, Nat.sub_sub_self htk]
  have hcode_dim : Module.finrank ℂ (signedCSSCodeSpace
      (repPowTwoCode p (step1Code₁ htk hkn A))
      (repPowTwoCode p (step1Code₂ htk hkn A)) 0 0) = 2 ^ t := by
    rw [finrank_signedCSSCodeSpace hle 0 0, hsub]
  have hx : t ≤ cssXDist (repPowTwoCode p (step1Code₁ htk hkn A))
      (repPowTwoCode p (step1Code₂ htk hkn A)) := by
    rw [hrep_dx]
    calc t = 1 * t := (one_mul t).symm
      _ ≤ 2 ^ p * cssXDist (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) :=
        Nat.mul_le_mul (Nat.one_le_two_pow (n := p)) hx1
  have hz : t ≤ cssZDist (repPowTwoCode p (step1Code₁ htk hkn A))
      (repPowTwoCode p (step1Code₂ htk hkn A)) := by
    rw [hrep_dz]
    exact hz1
  refine ⟨hle, hsub, hcode_dim, hx, hz, ?_⟩
  rw [cssMinDist_def]
  exact le_min hx hz

end Lemma11Remark13Lemma13

section Lemma16

/-- Action of the inverse transversal $Z$-rotation $(R_Z(\pi / 2^m)^\dagger)^{\otimes n}$ on a
computational basis ket $|v\rangle$. -/
lemma applyUnitary_transversalU_rzPowTwoU_inv_ket {n : ℕ} (m : ℕ) (v : Fin n → ZMod 2) :
    applyUnitary (transversalU (n := n) (rzPowTwoU m))⁻¹ (ket (fun i ↦ decide (v i = 1))) =
      Complex.exp (-Complex.I * Real.pi * (hammingNorm v : ℂ) / 2 ^ m) •
        ket (fun i ↦ decide (v i = 1)) := by
  let U := transversalU (n := n) (rzPowTwoU m)
  let φ : QubitSpace n := ket (fun i ↦ decide (v i = 1))
  let θ : ℂ := Complex.I * Real.pi * (hammingNorm v : ℂ) / 2 ^ m
  have hfwd : applyUnitary U φ = Complex.exp θ • φ :=
    applyUnitary_transversalU_rzPowTwoU_ket m v
  have h1 : applyUnitary U⁻¹ (applyUnitary U φ) = φ := by
    rw [← applyUnitary_mul_apply, inv_mul_cancel, applyUnitary_one]; rfl
  rw [hfwd, map_smul] at h1
  have hmul := congrArg (Complex.exp (-θ) • ·) h1
  rw [smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul] at hmul
  rw [hmul]
  congr 2
  dsimp only [θ]
  ring

private lemma zmod2_val_add_int (a b : ZMod 2) :
    ((a + b).val : ℤ) = (a.val : ℤ) + (b.val : ℤ) - 2 * ((a * b).val : ℤ) := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma hammingNorm_add_int {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    (hammingNorm (u + v) : ℤ) =
      (hammingNorm u : ℤ) + (hammingNorm v : ℤ) - 2 * (hammingNorm (u * v) : ℤ) := by
  rw [← sum_val_eq_hammingNorm (u + v), ← sum_val_eq_hammingNorm u,
    ← sum_val_eq_hammingNorm v, ← sum_val_eq_hammingNorm (u * v)]
  push_cast
  simp only [Pi.add_apply, Pi.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact zmod2_val_add_int (u i) (v i)

private lemma exp_rzPowTwo_phase_eq {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    {p l : ℕ} (hl : l + 1 ≤ m + p) (a : Fin t → ZMod 2)
    {w : Fin (2 ^ p * (n - t)) → ZMod 2} (hw : w ∈ repPowTwoCode p (step1Code₂ htk hkn A)) :
    Complex.exp (Complex.I * Real.pi *
        (hammingNorm (cosetRep (fun i ↦ repPowTwoVec p (step1CosetBasis htk hkn A i)) a + w) : ℂ) /
        2 ^ l) =
      Complex.exp (-Complex.I * Real.pi * (2 ^ p : ℂ) * (hammingNorm a : ℂ) / 2 ^ l) := by
  obtain ⟨x, hx, rfl⟩ := (mem_repPowTwoCode p (step1Code₂ htk hkn A)).mp hw
  let y := step1CosetBasis htk hkn A
  have hya_mem : cosetRep y a ∈ step1Code₁ htk hkn A :=
    (isCosetBasis_step1 htk hkn hm hdiv).cosetRep_mem a
  have h1 : (2 : ℤ) ^ m ∣ (hammingNorm x : ℤ) :=
    Int.natCast_dvd_natCast.mpr ((LinearCode.isDivisible_iff.mp
      (proposition_22_part1 htk hkn hdiv)) x hx)
  have h2 : (2 : ℤ) ^ m ∣ 2 * (hammingNorm (cosetRep y a * x) : ℤ) := by
    have hd := Int.natCast_dvd_natCast.mpr
      (proposition_22_part2 htk hkn hm hdiv hx hya_mem)
    rw [mul_comm x (cosetRep y a)] at hd
    have hmul := mul_dvd_mul_left (2 : ℤ) hd
    push_cast at hmul
    rwa [← pow_succ', show m - 1 + 1 = m by omega] at hmul
  have h3 : (2 : ℤ) ^ m ∣ (hammingNorm (cosetRep y a) : ℤ) + (hammingNorm a : ℤ) := by
    simpa [Nat.cast_add] using Int.natCast_dvd_natCast.mpr
      (proposition_22_part3_dvd htk hkn hdiv a)
  have hsum_dvd : (2 : ℤ) ^ m ∣ (hammingNorm (cosetRep y a + x) : ℤ) + (hammingNorm a : ℤ) := by
    have heq : (hammingNorm (cosetRep y a + x) : ℤ) + (hammingNorm a : ℤ) =
        ((hammingNorm (cosetRep y a) : ℤ) + (hammingNorm a : ℤ)) +
          (hammingNorm x : ℤ) - 2 * (hammingNorm (cosetRep y a * x) : ℤ) := by
      rw [hammingNorm_add_int]; ring
    rw [heq]
    exact dvd_sub (dvd_add h3 h1) h2
  have hscaled : (2 : ℤ) ^ (l + 1) ∣
      (hammingNorm (cosetRep (fun i ↦ repPowTwoVec p (y i)) a + repPowTwoVec p x) : ℤ) +
        (2 : ℤ) ^ p * (hammingNorm a : ℤ) := by
    rw [cosetRep_repPowTwo, ← repPowTwoVec_add, hammingNorm_repPowTwoVec]
    push_cast
    rw [← mul_add]
    have hmp : (2 : ℤ) ^ (l + 1) ∣ (2 : ℤ) ^ p * (2 : ℤ) ^ m := by
      rw [← pow_add]
      exact pow_dvd_pow 2 (by omega)
    exact dvd_trans hmp (mul_dvd_mul_left ((2 : ℤ) ^ p) hsum_dvd)
  obtain ⟨q, hq⟩ := hscaled
  have hwtC : (hammingNorm (cosetRep (fun i ↦ repPowTwoVec p (y i)) a + repPowTwoVec p x) : ℂ) =
      -((2 : ℂ) ^ p * (hammingNorm a : ℂ)) + (2 : ℂ) ^ (l + 1) * (q : ℂ) := by
    have hwtZ : (hammingNorm (cosetRep (fun i ↦ repPowTwoVec p (y i)) a + repPowTwoVec p x) : ℤ) =
        -((2 : ℤ) ^ p * (hammingNorm a : ℤ)) + (2 : ℤ) ^ (l + 1) * q := by
      linarith
    exact_mod_cast hwtZ
  have h2l : (2 : ℂ) ^ l ≠ 0 := pow_ne_zero l two_ne_zero
  have hexp : Complex.I * Real.pi *
      (hammingNorm (cosetRep (fun i ↦ repPowTwoVec p (y i)) a + repPowTwoVec p x) : ℂ) / 2 ^ l =
      (-Complex.I * Real.pi * (2 ^ p : ℂ) * (hammingNorm a : ℂ) / 2 ^ l) +
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hwtC, pow_succ]
    field_simp [h2l]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Explicit ket action in Lemma 7: for $l + 1 \le m + p$, the physical transversal rotation
$R_Z(\pi / 2^l)^{\otimes 2^p(n-t)}$ acts on every encoded computational basis state $|a\rangle_L$
of $\mathrm{CSS}(C_1^{(p)}, C_2^{(p)})$ by the phase
$\exp(-i \pi \cdot 2^p w_H(a) / 2^l)$. -/
theorem lemma_16_action_ket {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    {p l : ℕ} (hl : l + 1 ≤ m + p) (a : Fin t → ZMod 2) :
    applyUnitary (transversalU (n := 2 ^ p * (n - t)) (rzPowTwoU l))
      (encodedKet (repPowTwoCode p (step1Code₂ htk hkn A)) 0 0
        (fun i ↦ repPowTwoVec p (step1CosetBasis htk hkn A i)) a) =
      Complex.exp (-Complex.I * Real.pi * (2 ^ p : ℂ) * (hammingNorm a : ℂ) / 2 ^ l) •
        encodedKet (repPowTwoCode p (step1Code₂ htk hkn A)) 0 0
          (fun i ↦ repPowTwoVec p (step1CosetBasis htk hkn A i)) a := by
  classical
  let C₂p := repPowTwoCode p (step1Code₂ htk hkn A)
  let yp : Fin t → (Fin (2 ^ p * (n - t)) → ZMod 2) :=
    fun i ↦ repPowTwoVec p (step1CosetBasis htk hkn A i)
  let _ : Fintype C₂p := Fintype.ofFinite C₂p
  rw [encodedKet_eq_sum C₂p 0 0 yp a]
  rw [map_smul, map_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [zero_mul, hammingNorm_zero, pow_zero, one_smul, add_zero]
  rw [applyUnitary_transversalU_rzPowTwoU_ket l (cosetRep yp a + x.1)]
  rw [exp_rzPowTwo_phase_eq htk hkn hm hdiv hl a x.2]

/-- Lemma 7 (rotation regime): for $p \le l$ and $l + 1 \le m + p$, the physical transversal
$R_Z(\pi / 2^l)$ on $\mathrm{CSS}(C_1^{(p)}, C_2^{(p)})$ realizes the logical transversal
$(R_Z(\pi / 2^{l - p})^\dagger)^{\otimes t}$. -/
theorem lemma_16_rotation {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    {p l : ℕ} (hpl : p ≤ l) (hl : l + 1 ≤ m + p) :
    RealizesLogicalUnitary
      (repPowTwoCode p (step1Code₁ htk hkn A))
      (repPowTwoCode p (step1Code₂ htk hkn A))
      0 0
      (fun i ↦ repPowTwoVec p (step1CosetBasis htk hkn A i))
      (transversalU (n := 2 ^ p * (n - t)) (rzPowTwoU l))
      (transversalU (n := t) (rzPowTwoU (l - p)))⁻¹ := by
  have hOrth : repPowTwoCode p (step1Code₂ htk hkn A) ≤
      repPowTwoCode p (step1Code₁ htk hkn A) :=
    repPowTwoCode_mono p (step1Code₂_le_step1Code₁ htk hkn A)
  have hbasis : IsCosetBasis (repPowTwoCode p (step1Code₁ htk hkn A))
      (repPowTwoCode p (step1Code₂ htk hkn A))
      (fun i ↦ repPowTwoVec p (step1CosetBasis htk hkn A i)) :=
    repPowTwo_isCosetBasis p (isCosetBasis_step1 htk hkn hm hdiv)
  refine realizesLogicalUnitary_of_basis hOrth 0 0 hbasis 1 fun a ↦ ?_
  rw [applyUnitary_transversalU_rzPowTwoU_inv_ket (l - p) a, map_smul, encodeLinearMap_ket]
  simp only [Submonoid.coe_one, one_smul]
  rw [lemma_16_action_ket htk hkn hm hdiv hl a]
  congr 2
  have h2p : (2 : ℂ) ^ p ≠ 0 := pow_ne_zero p two_ne_zero
  have h2lp : (2 : ℂ) ^ (l - p) ≠ 0 := pow_ne_zero (l - p) two_ne_zero
  have hpow : (2 : ℂ) ^ l = (2 : ℂ) ^ p * (2 : ℂ) ^ (l - p) := by
    rw [← pow_add, Nat.add_sub_cancel' hpl]
  rw [hpow]
  field_simp [h2p, h2lp]

/-- Lemma 7 (identity regime): for $l < p$, the physical transversal $R_Z(\pi / 2^l)$ on
$\mathrm{CSS}(C_1^{(p)}, C_2^{(p)})$ realizes the logical identity. -/
theorem lemma_16_identity {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    {p l : ℕ} (hlp : l < p) :
    RealizesLogicalUnitary
      (repPowTwoCode p (step1Code₁ htk hkn A))
      (repPowTwoCode p (step1Code₂ htk hkn A))
      0 0
      (fun i ↦ repPowTwoVec p (step1CosetBasis htk hkn A i))
      (transversalU (n := 2 ^ p * (n - t)) (rzPowTwoU l))
      1 := by
  have hOrth : repPowTwoCode p (step1Code₂ htk hkn A) ≤
      repPowTwoCode p (step1Code₁ htk hkn A) :=
    repPowTwoCode_mono p (step1Code₂_le_step1Code₁ htk hkn A)
  have hbasis : IsCosetBasis (repPowTwoCode p (step1Code₁ htk hkn A))
      (repPowTwoCode p (step1Code₂ htk hkn A))
      (fun i ↦ repPowTwoVec p (step1CosetBasis htk hkn A i)) :=
    repPowTwo_isCosetBasis p (isCosetBasis_step1 htk hkn hm hdiv)
  refine realizesLogicalUnitary_of_basis hOrth 0 0 hbasis 1 fun a ↦ ?_
  simp only [applyUnitary_one, LinearIsometryEquiv.coe_refl, id_eq, encodeLinearMap_ket,
    Submonoid.coe_one, one_smul]
  rw [lemma_16_action_ket htk hkn hm hdiv (by omega : l + 1 ≤ m + p) a]
  have hphase : Complex.exp (-Complex.I * Real.pi * (2 ^ p : ℂ) * (hammingNorm a : ℂ) / 2 ^ l) =
      1 := by
    let q : ℤ := -((2 ^ (p - (l + 1)) * hammingNorm a : ℕ) : ℤ)
    have h2l : (2 : ℂ) ^ l ≠ 0 := pow_ne_zero l two_ne_zero
    have hpow : (2 : ℂ) ^ p = (2 : ℂ) ^ l * 2 * (2 : ℂ) ^ (p - (l + 1)) := by
      rw [← pow_succ, ← pow_add, Nat.add_sub_cancel' (by omega : l + 1 ≤ p)]
    have hexp : -Complex.I * Real.pi * (2 ^ p : ℂ) * (hammingNorm a : ℂ) / 2 ^ l =
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [q]
      push_cast
      rw [hpow]
      field_simp [h2l]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  rw [hphase, one_smul]

end Lemma16

end Papers.arxiv_2601_08568
