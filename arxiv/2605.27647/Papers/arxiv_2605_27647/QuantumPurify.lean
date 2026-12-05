module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Eli Goldin, "A Note on
   Boosting Uncloneable Encryption in Microcrypt", arXiv:2605.27647,
   https://arxiv.org/abs/2605.27647. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27647.QuantumGadgets
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deferred-Measurement Unitary Purification for `QProg`

Constructive Stinespring / deferred-measurement purification of any concrete gate-level quantum
program `P : QProg m n` into a unitary circuit `prog : QProg (m + anc) (n + env)` acting on
`|input, 0^anc⟩` whose partial trace over the `env` purification qubits recovers `P.eval`
exactly, with polynomially bounded ancilla width and gate cost (`main.tex` Construction 3).

## Main definitions

* `equivUnitary`, `tensorUnitary`: permutation and tensor-product unitaries on qubit registers.
* `QProg.copyBitsUnitary`, `QProg.cnotCopyPerm`: unitary CNOT ladder purifying `QProg.dephase`.
* `QProg.Purification`, `QProg.purify`: constructive unitary purification of any `QProg m n`.

## Main results

* `partialTraceRight_comp_onRight_ofUnitary`: tracing out a register after applying an arbitrary
  unitary on that register is invariant.
* `QProg.eq_of_cost_eq_zero`: zero-cost `QProg` programs are wire-reindexing identities.
* `QProg.purify`: every `P : QProg m n` admits a unitary purification with `anc ≤ P.cost` and
  `prog.cost ≤ 4 * P.cost * (m + P.cost) ^ 2 + P.cost`.
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder
open Matrix Cslib.Quantum

public section

/-- Permutation unitary matrix on `α` induced by a bijection `e : Equiv.Perm α`. -/
noncomputable def equivUnitary {α : Type*} [Fintype α] [DecidableEq α] (e : Equiv.Perm α) :
    unitaryGroup α ℂ :=
  ⟨Matrix.of fun y x => if y = e x then (1 : ℂ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : e i ≠ e j := fun h => hij (e.injective h)
        simp [hij, hne]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

theorem equivUnitary_apply {α : Type*} [Fintype α] [DecidableEq α] (e : Equiv.Perm α) (y x : α) :
    (equivUnitary e : Matrix α α ℂ) y x = if y = e x then 1 else 0 := by
  rfl

theorem ofUnitary_equivUnitary {α : Type*} [Fintype α] [DecidableEq α] (e : Equiv.Perm α) :
    CPTPChannel.ofUnitary (equivUnitary e) = CPTPChannel.reindex e := by
  apply CPTPChannel.ext
  ext M a b
  simp only [CPTPChannel.ofUnitary_toLinearMap, CPTPChannel.reindex_toLinearMap_apply,
    Matrix.mul_apply, conjTranspose_apply, equivUnitary_apply]
  rw [Finset.sum_eq_single (e.symm b)]
  · rw [Finset.sum_eq_single (e.symm a)]
    · simp
    · intro x _ hx
      have hne : a ≠ e x := fun h => hx (by rw [h, e.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    have hne : b ≠ e y := fun h => hy (by rw [h, e.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ofUnitary_one {α : Type*} [Fintype α] [DecidableEq α] :
    CPTPChannel.ofUnitary (1 : unitaryGroup α ℂ) = CPTPChannel.id := by
  apply CPTPChannel.ext
  ext M a b
  simp [CPTPChannel.ofUnitary_toLinearMap, CPTPChannel.id_toLinearMap]

theorem ofUnitary_mul {α : Type*} [Fintype α] [DecidableEq α] (U V : unitaryGroup α ℂ) :
    (CPTPChannel.ofUnitary U).comp (CPTPChannel.ofUnitary V) =
      CPTPChannel.ofUnitary (U * V) := by
  apply CPTPChannel.ext
  ext M a b
  have hmul : ((U * V : unitaryGroup α ℂ) : Matrix α α ℂ) = (U : Matrix α α ℂ) * V := rfl
  simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.ofUnitary_toLinearMap, hmul, conjTranspose_mul, Matrix.mul_assoc]

theorem reindex_refl {α : Type*} [Fintype α] [DecidableEq α] :
    CPTPChannel.reindex (Equiv.refl α) = CPTPChannel.id := by
  apply CPTPChannel.ext
  ext M a b
  simp [CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.id_toLinearMap]

theorem reindex_comp_reindex {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (CPTPChannel.reindex e₂).comp (CPTPChannel.reindex e₁) =
      CPTPChannel.reindex (e₁.trans e₂) := by
  apply CPTPChannel.ext
  ext M a b
  simp [CPTPChannel.comp_toLinearMap, CPTPChannel.reindex_toLinearMap_apply]

/-- Pull back a unitary matrix along a basis bijection `e : α ≃ β`. -/
private noncomputable def conjUnitary {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (U : unitaryGroup β ℂ) : unitaryGroup α ℂ :=
  ⟨U.val.submatrix e e, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) (e i)) (e j)
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      submatrix_apply, Matrix.one_apply] at h ⊢
    rw [Equiv.sum_comp e (fun k => star (U.val k (e i)) * U.val k (e j))]
    simpa [e.injective.eq_iff] using h⟩

private theorem ofUnitary_comp_reindex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (U : unitaryGroup β ℂ) :
    (CPTPChannel.ofUnitary U).comp (CPTPChannel.reindex e) =
      (CPTPChannel.reindex e).comp (CPTPChannel.ofUnitary (conjUnitary e U)) := by
  apply CPTPChannel.ext
  ext M a b
  simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.ofUnitary_toLinearMap,
    Matrix.mul_apply, conjTranspose_apply, submatrix_apply, conjUnitary]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp e]
  simp

/-- Tensor product of two qubit unitaries on `m₁` and `m₂` qubits. -/
noncomputable def tensorUnitary {m₁ m₂ : ℕ}
    (U₁ : unitaryGroup (Fin m₁ → Bool) ℂ) (U₂ : unitaryGroup (Fin m₂ → Bool) ℂ) :
    unitaryGroup (Fin (m₁ + m₂) → Bool) ℂ :=
  ⟨Matrix.of fun y x =>
      U₁.val (splitBitsEquiv m₁ m₂ y).1 (splitBitsEquiv m₁ m₂ x).1 *
      U₂.val (splitBitsEquiv m₁ m₂ y).2 (splitBitsEquiv m₁ m₂ x).2, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext x y
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply, star_mul']
    rw [← Equiv.sum_comp (splitBitsEquiv m₁ m₂).symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    have hfact : ∑ p₁ : Fin m₁ → Bool, ∑ p₂ : Fin m₂ → Bool,
        star (U₁.val p₁ (splitBitsEquiv m₁ m₂ x).1) *
          star (U₂.val p₂ (splitBitsEquiv m₁ m₂ x).2) *
          (U₁.val p₁ (splitBitsEquiv m₁ m₂ y).1 * U₂.val p₂ (splitBitsEquiv m₁ m₂ y).2) =
        (∑ p₁ : Fin m₁ → Bool,
          star (U₁.val p₁ (splitBitsEquiv m₁ m₂ x).1) * U₁.val p₁ (splitBitsEquiv m₁ m₂ y).1) *
        (∑ p₂ : Fin m₂ → Bool,
          star (U₂.val p₂ (splitBitsEquiv m₁ m₂ x).2) * U₂.val p₂ (splitBitsEquiv m₁ m₂ y).2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => by ring
    rw [hfact]
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U₁.2)
      (splitBitsEquiv m₁ m₂ x).1) (splitBitsEquiv m₁ m₂ y).1
    have h2 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U₂.2)
      (splitBitsEquiv m₁ m₂ x).2) (splitBitsEquiv m₁ m₂ y).2
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at h1 h2
    rw [h1, h2]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : splitBitsEquiv m₁ m₂ x ≠ splitBitsEquiv m₁ m₂ y :=
        fun h => hxy ((splitBitsEquiv m₁ m₂).injective h)
      have hdisj : (splitBitsEquiv m₁ m₂ x).1 ≠ (splitBitsEquiv m₁ m₂ y).1 ∨
          (splitBitsEquiv m₁ m₂ x).2 ≠ (splitBitsEquiv m₁ m₂ y).2 := by
        by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
      rcases hdisj with hne1 | hne2
      · simp [hxy, hne1]
      · simp [hxy, hne2]⟩

theorem tensor_ofUnitary {m₁ m₂ : ℕ}
    (U₁ : unitaryGroup (Fin m₁ → Bool) ℂ) (U₂ : unitaryGroup (Fin m₂ → Bool) ℂ) :
    (CPTPChannel.reindex (splitBitsEquiv m₁ m₂).symm).comp
      (((CPTPChannel.ofUnitary U₁).tensor (CPTPChannel.ofUnitary U₂)).comp
        (CPTPChannel.reindex (splitBitsEquiv m₁ m₂))) =
      CPTPChannel.ofUnitary (tensorUnitary U₁ U₂) := by
  apply CPTPChannel.ext
  ext M a b
  simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.tensor_eq,
    CPTPChannel.onRight_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
    CPTPChannel.ofUnitary_toLinearMap, Equiv.symm_symm, Matrix.mul_apply,
    conjTranspose_apply, Matrix.of_apply, tensorUnitary, star_mul']
  have hL :
      ∑ w₂ : Fin m₂ → Bool,
        (∑ z₂ : Fin m₂ → Bool,
          U₂.val (splitBitsEquiv m₁ m₂ a).2 z₂ *
            ∑ w₁ : Fin m₁ → Bool,
              (∑ z₁ : Fin m₁ → Bool,
                U₁.val (splitBitsEquiv m₁ m₂ a).1 z₁ *
                  M ((splitBitsEquiv m₁ m₂).symm (z₁, z₂))
                    ((splitBitsEquiv m₁ m₂).symm (w₁, w₂))) *
                star (U₁.val (splitBitsEquiv m₁ m₂ b).1 w₁)) *
        star (U₂.val (splitBitsEquiv m₁ m₂ b).2 w₂) =
      ∑ w₁ : Fin m₁ → Bool, ∑ w₂ : Fin m₂ → Bool,
        ∑ z₁ : Fin m₁ → Bool, ∑ z₂ : Fin m₂ → Bool,
          U₁.val (splitBitsEquiv m₁ m₂ a).1 z₁ * U₂.val (splitBitsEquiv m₁ m₂ a).2 z₂ *
            M ((splitBitsEquiv m₁ m₂).symm (z₁, z₂)) ((splitBitsEquiv m₁ m₂).symm (w₁, w₂)) *
            (star (U₁.val (splitBitsEquiv m₁ m₂ b).1 w₁) *
             star (U₂.val (splitBitsEquiv m₁ m₂ b).2 w₂)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    have h1 : ∀ w₂ : Fin m₂ → Bool,
        (∑ z₂ : Fin m₂ → Bool, ∑ w₁ : Fin m₁ → Bool, ∑ z₁ : Fin m₁ → Bool,
          U₂.val (splitBitsEquiv m₁ m₂ a).2 z₂ *
            (U₁.val (splitBitsEquiv m₁ m₂ a).1 z₁ *
              M ((splitBitsEquiv m₁ m₂).symm (z₁, z₂)) ((splitBitsEquiv m₁ m₂).symm (w₁, w₂)) *
              star (U₁.val (splitBitsEquiv m₁ m₂ b).1 w₁)) *
            star (U₂.val (splitBitsEquiv m₁ m₂ b).2 w₂)) =
        ∑ w₁ : Fin m₁ → Bool, ∑ z₁ : Fin m₁ → Bool, ∑ z₂ : Fin m₂ → Bool,
          U₁.val (splitBitsEquiv m₁ m₂ a).1 z₁ * U₂.val (splitBitsEquiv m₁ m₂ a).2 z₂ *
            M ((splitBitsEquiv m₁ m₂).symm (z₁, z₂)) ((splitBitsEquiv m₁ m₂).symm (w₁, w₂)) *
            (star (U₁.val (splitBitsEquiv m₁ m₂ b).1 w₁) *
             star (U₂.val (splitBitsEquiv m₁ m₂ b).2 w₂)) := by
      intro w₂
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => by ring
    exact (Finset.sum_congr rfl fun w₂ _ => h1 w₂).trans Finset.sum_comm
  rw [hL]
  symm
  rw [← (splitBitsEquiv m₁ m₂).symm.sum_comp (fun w =>
    (∑ z, U₁.val (splitBitsEquiv m₁ m₂ a).1 (splitBitsEquiv m₁ m₂ z).1 *
      U₂.val (splitBitsEquiv m₁ m₂ a).2 (splitBitsEquiv m₁ m₂ z).2 * M z w) *
      (star (U₁.val (splitBitsEquiv m₁ m₂ b).1 (splitBitsEquiv m₁ m₂ w).1) *
       star (U₂.val (splitBitsEquiv m₁ m₂ b).2 (splitBitsEquiv m₁ m₂ w).2)))]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
  rw [← (splitBitsEquiv m₁ m₂).symm.sum_comp (fun z =>
    U₁.val (splitBitsEquiv m₁ m₂ a).1 (splitBitsEquiv m₁ m₂ z).1 *
      U₂.val (splitBitsEquiv m₁ m₂ a).2 (splitBitsEquiv m₁ m₂ z).2 *
      M z ((splitBitsEquiv m₁ m₂).symm (w₁, w₂)))]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Finset.sum_mul]

theorem partialTraceRight_comp_onRight_ofUnitary {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (U : unitaryGroup κ ℂ) :
    CPTPChannel.partialTraceRight.comp (CPTPChannel.onRight ι (CPTPChannel.ofUnitary U)) =
      CPTPChannel.partialTraceRight := by
  apply CPTPChannel.ext
  ext M a b
  simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.partialTraceRight_toLinearMap, CPTPChannel.onRight_toLinearMap_apply,
    CPTPChannel.ofUnitary_toLinearMap, partialTraceRight_apply, Matrix.mul_apply,
    conjTranspose_apply, Matrix.of_apply]
  have hswap :
      ∑ k : κ, ∑ w : κ, (∑ z : κ, U.val k z * M (a, z) (b, w)) * star (U.val k w) =
      ∑ w : κ, ∑ z : κ, M (a, z) (b, w) * (∑ k : κ, star (U.val k w) * U.val k z) := by
    calc ∑ k : κ, ∑ w : κ, (∑ z : κ, U.val k z * M (a, z) (b, w)) * star (U.val k w)
        = ∑ w : κ, ∑ k : κ, ∑ z : κ, U.val k z * M (a, z) (b, w) * star (U.val k w) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ w : κ, ∑ z : κ, ∑ k : κ, M (a, z) (b, w) * (star (U.val k w) * U.val k z) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single w]
  · have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) w) w
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ite_true] at h
    rw [h, mul_one]
  · intro z _ hzw
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) w) z
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Ne.symm hzw,
      ite_false] at h
    rw [h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

namespace QProg

private theorem eval_appendZero_zero (m : ℕ) : (QProg.appendZero m 0).eval = CPTPChannel.id := by
  apply CPTPChannel.ext; ext M x y
  simp only [eval_appendZero, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.appendAncilla_toLinearMap,
    CPTPChannel.id_toLinearMap, kroneckerMap_apply, zeroState_eq, basisState_mat_apply,
    Equiv.symm_symm]
  have hx : (splitBitsEquiv m 0 x).1 = x := by
    ext i; rw [splitBitsEquiv_fst]; exact congrArg x (Fin.ext rfl)
  have hy : (splitBitsEquiv m 0 y).1 = y := by
    ext i; rw [splitBitsEquiv_fst]; exact congrArg y (Fin.ext rfl)
  have hx2 : (splitBitsEquiv m 0 x).2 = fun _ => false := by ext i; exact Fin.elim0 i
  have hy2 : (splitBitsEquiv m 0 y).2 = fun _ => false := by ext i; exact Fin.elim0 i
  simp [hx, hy, hx2, hy2]

private theorem eval_traceRight_zero (m : ℕ) : (QProg.traceRight m 0).eval = CPTPChannel.id := by
  apply CPTPChannel.ext; ext M x y
  simp only [eval_traceRight, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.partialTraceRight_toLinearMap, CPTPChannel.reindex_toLinearMap_apply,
    CPTPChannel.id_toLinearMap, LinearMap.id_apply, partialTraceRight_apply,
    splitBitsEquiv_symm_apply]
  rw [Fintype.sum_unique]
  have h0 : ∀ (u : Fin m → Bool) (v : Fin 0 → Bool), appendBits u v = u := by
    intro u v; ext i; rw [appendBits_apply]; simp
  rw [h0, h0]

theorem eq_dim_of_cost_eq_zero : {m n : ℕ} → (P : QProg m n) → P.cost = 0 → m = n
  | _, _, .id _, _ => rfl
  | _, _, .gate _ _, h => by simp at h
  | m, n, .reindex e, h => by
      simp only [cost_reindex] at h
      subst h
      exact (by simpa using (Fintype.card_congr e).symm : n = 0).symm
  | _, _, .appendZero _ a, h => by simp only [cost_appendZero] at h; omega
  | _, _, .traceRight _ b, h => by simp only [cost_traceRight] at h; omega
  | _, _, .dephase _, _ => rfl
  | _, _, .comp P Q, h => by
      simp only [cost_comp, Nat.add_eq_zero_iff] at h
      exact (eq_dim_of_cost_eq_zero P h.1).trans (eq_dim_of_cost_eq_zero Q h.2)
  | _, _, .tensor P Q, h => by
      simp only [cost_tensor, Nat.add_eq_zero_iff] at h
      rw [eq_dim_of_cost_eq_zero P h.1, eq_dim_of_cost_eq_zero Q h.2]

theorem eval_of_cost_eq_zero : {m n : ℕ} → (P : QProg m n) → (h : P.cost = 0) →
    P.eval = CPTPChannel.reindex (bitEquiv (finCongr (eq_dim_of_cost_eq_zero P h)))
  | m, _, .id _, _ => by rw [bitEquiv_finCongr_refl, reindex_refl, eval_id]
  | _, _, .gate _ _, h => by simp at h
  | m, n, .reindex e, h => by
      have hm : m = 0 := by simpa using h
      subst hm
      have hn : n = 0 := by simpa using (Fintype.card_congr e).symm
      subst hn
      rw [eval_reindex]
      congr 1; ext x i; exact Fin.elim0 i
  | n, _, .appendZero _ a, h => by
      have ha : a = 0 := by simpa using h
      subst ha
      rw [bitEquiv_finCongr_refl, reindex_refl, eval_appendZero_zero]
  | _, n, .traceRight _ b, h => by
      have hb : b = 0 := by simpa using h
      subst hb
      rw [bitEquiv_finCongr_refl, reindex_refl, eval_traceRight_zero]
  | n, _, .dephase _, h => by
      have hn : n = 0 := by simpa using h
      subst hn
      rw [bitEquiv_finCongr_refl, reindex_refl]
      apply CPTPChannel.ext; ext M x y
      have hxy : x = y := by ext i; exact Fin.elim0 i
      subst hxy
      simp only [eval_dephase, CPTPChannel.measureAndApply_toLinearMap_apply,
        CPTPChannel.id_toLinearMap, LinearMap.id_apply, classicalDensityBranch_apply, id_eq]
      rw [Finset.sum_eq_single x]
      · simp
      · intro a _ hax; exact absurd (Subsingleton.elim a x) hax
      · intro h; exact absurd (Finset.mem_univ _) h
  | _, _, .comp P Q, h => by
      have h1 : P.cost = 0 := (Nat.add_eq_zero_iff.mp (by simpa using h)).1
      have h2 : Q.cost = 0 := (Nat.add_eq_zero_iff.mp (by simpa using h)).2
      have hd1 := eq_dim_of_cost_eq_zero P h1
      have hd2 := eq_dim_of_cost_eq_zero Q h2
      have he1 := eval_of_cost_eq_zero P h1
      have he2 := eval_of_cost_eq_zero Q h2
      subst hd1; subst hd2
      rw [eval_comp, he1, he2]
      simp only [bitEquiv_finCongr_refl, reindex_refl, CPTPChannel.comp_id]
  | _, _, .tensor P Q, h => by
      have h1 : P.cost = 0 := (Nat.add_eq_zero_iff.mp (by simpa using h)).1
      have h2 : Q.cost = 0 := (Nat.add_eq_zero_iff.mp (by simpa using h)).2
      have hd1 := eq_dim_of_cost_eq_zero P h1
      have hd2 := eq_dim_of_cost_eq_zero Q h2
      have he1 := eval_of_cost_eq_zero P h1
      have he2 := eval_of_cost_eq_zero Q h2
      subst hd1; subst hd2
      rw [bitEquiv_finCongr_refl, reindex_refl] at he1 he2 ⊢
      apply CPTPChannel.ext; ext M a b
      simp [eval_tensor, he1, he2, CPTPChannel.comp_toLinearMap,
        CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.tensor_eq,
        CPTPChannel.onRight_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
        CPTPChannel.id_toLinearMap]

/-- Unitary CNOT ladder `|x, y⟩ ↦ |x, y ⊕ x⟩` on `n + n` qubits implementing the
deferred-measurement purification of `QProg.dephase n`. -/
noncomputable def copyBitsUnitary (n : ℕ) : QProg (n + n) (n + n) :=
  QProg.seq (List.ofFn fun i : Fin n =>
    cnotGate (Fin.castAdd n i) (Fin.natAdd n i) (by
      intro h; have := congrArg Fin.val h; simp [Fin.castAdd, Fin.natAdd] at this; omega))

theorem cost_copyBitsUnitary (n : ℕ) : (copyBitsUnitary n).cost = n := by
  simp [copyBitsUnitary, cost_seq, List.map_ofFn, List.sum_ofFn]

/-- Classical involution `|x, y⟩ ↦ |x, y ⊕ x⟩` realized by `copyBitsUnitary n`. -/
def cnotCopyPerm (n : ℕ) : Equiv.Perm (Fin (n + n) → Bool) :=
  Function.Involutive.toPerm
    (fun z => appendBits (splitBitsEquiv n n z).1
      (fun i => (splitBitsEquiv n n z).2 i ^^ (splitBitsEquiv n n z).1 i))
    (fun z => by
      ext j; dsimp only; rw [appendBits_apply]
      by_cases hj : j.val < n
      · simp only [hj, ↓reduceDIte, splitBitsEquiv_appendBits, splitBitsEquiv_fst]
        exact congrArg z (Fin.ext rfl)
      · simp only [hj, ↓reduceDIte, splitBitsEquiv_appendBits, splitBitsEquiv_fst,
          splitBitsEquiv_snd, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        exact congrArg z (Fin.ext (by simp [Fin.natAdd]; omega)))

/-- Pointwise action of `cnotCopyPerm n` on `appendBits x y`. -/
theorem cnotCopyPerm_apply (n : ℕ) (x y : Fin n → Bool) :
    cnotCopyPerm n (appendBits x y) = appendBits x (fun i => y i ^^ x i) := by
  simp only [cnotCopyPerm, Function.Involutive.toPerm, Equiv.coe_fn_mk, splitBitsEquiv_appendBits]

theorem eval_copyBitsUnitary (n : ℕ) :
    (copyBitsUnitary n).eval = CPTPChannel.ofUnitary (equivUnitary (cnotCopyPerm n)) := by
  let stepPerm : (k : ℕ) → k ≤ n → Equiv.Perm (Fin (n + n) → Bool) := fun k _ =>
    Function.Involutive.toPerm
      (fun z => appendBits (splitBitsEquiv n n z).1
        (fun i => if i.val < k then (splitBitsEquiv n n z).2 i ^^ (splitBitsEquiv n n z).1 i
          else (splitBitsEquiv n n z).2 i))
      (fun z => by
        ext j; dsimp only; rw [appendBits_apply]
        by_cases hj : j.val < n
        · simp only [hj, ↓reduceDIte, splitBitsEquiv_appendBits, splitBitsEquiv_fst]
          exact congrArg z (Fin.ext rfl)
        · simp only [hj, ↓reduceDIte, splitBitsEquiv_appendBits, splitBitsEquiv_fst,
            splitBitsEquiv_snd]
          split_ifs
          · simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
            exact congrArg z (Fin.ext (by simp [Fin.natAdd]; omega))
          · exact congrArg z (Fin.ext (by simp [Fin.natAdd]; omega)))
  have hstep : ∀ (k : ℕ) (hk : k ≤ n),
      (QProg.seq (List.ofFn fun i : Fin k =>
        cnotGate (Fin.castAdd n (Fin.castLE hk i)) (Fin.natAdd n (Fin.castLE hk i)) (by
          intro h; have := congrArg Fin.val h
          simp [Fin.castAdd, Fin.natAdd] at this; omega))).eval =
      CPTPChannel.ofUnitary (equivUnitary (stepPerm k hk)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.ofFn_zero, eval_seq_nil, ofUnitary_equivUnitary]
      have hsp : stepPerm 0 hk = Equiv.refl _ := by
        ext z j
        simp only [stepPerm, Function.Involutive.toPerm, Equiv.coe_fn_mk, Equiv.refl_apply,
          appendBits_apply]
        by_cases hj : j.val < n
        · simp only [hj, ↓reduceDIte, splitBitsEquiv_fst]
          exact congrArg z (Fin.ext rfl)
        · simp only [hj, ↓reduceDIte, Nat.not_lt_zero, ite_false, splitBitsEquiv_snd]
          exact congrArg z (Fin.ext (by simp [Fin.natAdd]; omega))
      rw [hsp, reindex_refl]
    | succ k ih =>
      rw [List.ofFn_succ', List.concat_eq_append, eval_seq_append, eval_seq_cons, eval_seq_nil,
        CPTPChannel.id_comp]
      have hprev : (List.ofFn fun i : Fin k =>
          cnotGate (Fin.castAdd n (Fin.castLE hk i.castSucc))
            (Fin.natAdd n (Fin.castLE hk i.castSucc)) (by
              intro h; have := congrArg Fin.val h
              simp [Fin.castAdd, Fin.natAdd] at this; omega)) =
          (List.ofFn fun i : Fin k =>
            cnotGate (Fin.castAdd n (Fin.castLE (Nat.le_of_succ_le hk) i))
              (Fin.natAdd n (Fin.castLE (Nat.le_of_succ_le hk) i)) (by
                intro h; have := congrArg Fin.val h
                simp [Fin.castAdd, Fin.natAdd] at this; omega)) := rfl
      rw [hprev, ih (Nat.le_of_succ_le hk), eval_cnotGate_eq_reindex,
        ofUnitary_equivUnitary, reindex_comp_reindex, ofUnitary_equivUnitary]
      congr 1
      ext z j
      simp only [Equiv.trans_apply, stepPerm, Function.Involutive.toPerm, Equiv.coe_fn_mk]
      have hlast : Fin.castLE hk (Fin.last k) = (⟨k, hk⟩ : Fin n) := rfl
      rw [hlast]
      by_cases hj : j.val < n
      · have hne : j ≠ Fin.natAdd n ⟨k, hk⟩ := by
          intro h; have := congrArg Fin.val h; simp [Fin.natAdd] at this; omega
        rw [Function.update_of_ne hne, appendBits_apply, appendBits_apply]
        simp [hj]
      · by_cases hjk : j.val = n + k
        · have hjeq : j = Fin.natAdd n ⟨k, hk⟩ := Fin.ext (by simp [Fin.natAdd, hjk])
          subst hjeq
          rw [Function.update_self, appendBits_snd, appendBits_fst, appendBits_snd]
          simp
        · have hne : j ≠ Fin.natAdd n ⟨k, hk⟩ := by
            intro h; have := congrArg Fin.val h; simp [Fin.natAdd] at this; omega
          have hlt : j.val - n < k + 1 ↔ j.val - n < k := by omega
          rw [Function.update_of_ne hne, appendBits_apply, appendBits_apply]
          simp [hj, hlt]
  have hfull := hstep n le_rfl
  have hpeq : stepPerm n le_rfl = cnotCopyPerm n := by
    ext z j; simp [stepPerm, cnotCopyPerm, appendBits_apply]
  have hlist : (List.ofFn fun i : Fin n =>
      cnotGate (Fin.castAdd n i) (Fin.natAdd n i) (by
        intro h; have := congrArg Fin.val h; simp [Fin.castAdd, Fin.natAdd] at this; omega)) =
      (List.ofFn fun i : Fin n =>
        cnotGate (Fin.castAdd n (Fin.castLE le_rfl i))
          (Fin.natAdd n (Fin.castLE le_rfl i)) (by
            intro h; have := congrArg Fin.val h
            simp [Fin.castAdd, Fin.natAdd] at this; omega)) := rfl
  rw [copyBitsUnitary, hlist, hfull, hpeq]

/-- A deferred-measurement unitary purification of `P : QProg m n`: a unitary circuit
`prog : QProg (m + anc) (n + env)` acting on `|input, 0^anc⟩` such that tracing out the `env`
purification qubits recovers `P.eval` exactly, with polynomial ancilla and gate overhead. -/
structure Purification {m n : ℕ} (P : QProg m n) : Type where
  /-- Number of `|0⟩` ancilla qubits supplied to the purified unitary. -/
  anc : ℕ
  /-- Number of purification/environment qubits traced out at the end. -/
  env : ℕ
  /-- Qubit-count conservation `m + anc = n + env`. -/
  hdim : m + anc = n + env
  /-- Unitary quantum program implementing the Stinespring dilation. -/
  prog : QProg (m + anc) (n + env)
  /-- Exact unitary matrix on `m + anc` qubits realized by `prog`. -/
  unitary : unitaryGroup (Fin (m + anc) → Bool) ℂ
  /-- `prog` implements `unitary` (up to the definitional wire-count cast `hdim`). -/
  eval_prog : prog.eval = (CPTPChannel.reindex (bitEquiv (finCongr hdim))).comp
    (CPTPChannel.ofUnitary unitary)
  /-- Tracing out `env` after appending `|0^anc⟩` and running `prog` recovers `P.eval`. -/
  eval_purify :
    ((QProg.appendZero m anc).comp (prog.comp (QProg.traceRight n env))).eval = P.eval
  /-- Ancilla count is bounded by `P.cost`. -/
  anc_le : anc ≤ P.cost
  /-- Gate/wire cost of `prog` is polynomially bounded in `m` and `P.cost`. -/
  cost_le : prog.cost ≤ 4 * P.cost * (m + P.cost) ^ 2 + P.cost

private noncomputable def purifyZero {m n : ℕ} (P : QProg m n) (h0 : P.cost = 0) :
    Purification P := by
  have hmn : m = n := eq_dim_of_cost_eq_zero P h0
  have heval := eval_of_cost_eq_zero P h0
  subst hmn
  rw [bitEquiv_finCongr_refl, reindex_refl] at heval
  exact
    { anc := 0
      env := 0
      hdim := rfl
      prog := QProg.id m
      unitary := 1
      eval_prog := by
        rw [bitEquiv_finCongr_refl, reindex_refl, ofUnitary_one, CPTPChannel.id_comp]
        exact eval_id m
      eval_purify := by
        rw [heval]
        simp [eval_comp, eval_id, eval_appendZero_zero, eval_traceRight_zero]
      anc_le := by omega
      cost_le := by simp }

private noncomputable def transportPurification {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) {P₁ : QProg m₁ n₁} {P₂ : QProg m₂ n₂}
    (hcost : P₁.cost = P₂.cost)
    (heval : P₂.eval = (CPTPChannel.reindex (bitEquiv (finCongr hn))).comp
      (P₁.eval.comp (CPTPChannel.reindex (bitEquiv (finCongr hm.symm)))))
    (p : Purification P₁) : Purification P₂ := by
  subst hm; subst hn
  simp only [bitEquiv_finCongr_refl, reindex_refl, CPTPChannel.id_comp,
    CPTPChannel.comp_id] at heval
  exact
    { anc := p.anc
      env := p.env
      hdim := p.hdim
      prog := p.prog
      unitary := p.unitary
      eval_prog := p.eval_prog
      eval_purify := by rw [heval]; exact p.eval_purify
      anc_le := by rw [← hcost]; exact p.anc_le
      cost_le := by rw [← hcost]; exact p.cost_le }

private theorem traceRight_comp_onLeft {m n k : ℕ} (Φ : CPTPChannel (Fin m → Bool) (Fin n → Bool)) :
    (QProg.traceRight n k).eval.comp
      ((CPTPChannel.reindex (splitBitsEquiv n k).symm).comp
        ((Φ.onLeft (Fin k → Bool)).comp (CPTPChannel.reindex (splitBitsEquiv m k)))) =
    Φ.comp (QProg.traceRight m k).eval := by
  apply CPTPChannel.ext; ext M a b
  simp only [eval_traceRight, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.partialTraceRight_toLinearMap, CPTPChannel.reindex_toLinearMap_apply,
    CPTPChannel.onLeft_toLinearMap_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    partialTraceRight_apply]
  have hsum : (∑ t : Fin k → Bool,
      Φ.toLinearMap (Matrix.of fun i i' =>
        M ((splitBitsEquiv m k).symm (i, t)) ((splitBitsEquiv m k).symm (i', t))) a b) =
      Φ.toLinearMap (∑ t : Fin k → Bool, Matrix.of fun i i' =>
        M ((splitBitsEquiv m k).symm (i, t)) ((splitBitsEquiv m k).symm (i', t))) a b := by
    rw [map_sum, Matrix.sum_apply]
  rw [hsum]
  have hmat : (∑ t : Fin k → Bool, Matrix.of fun i i' =>
      M ((splitBitsEquiv m k).symm (i, t)) ((splitBitsEquiv m k).symm (i', t))) =
      Cslib.Quantum.partialTraceRight
        ((CPTPChannel.reindex (splitBitsEquiv m k)).toLinearMap M) := by
    ext i i'
    simp [Matrix.sum_apply, partialTraceRight_apply, CPTPChannel.reindex_toLinearMap_apply]
  exact congrArg (fun N => Φ.toLinearMap N a b) hmat

private theorem onLeft_comp_appendZero {m n a : ℕ}
    (Φ : CPTPChannel (Fin m → Bool) (Fin n → Bool)) :
    ((CPTPChannel.reindex (splitBitsEquiv n a).symm).comp
      ((Φ.onLeft (Fin a → Bool)).comp (CPTPChannel.reindex (splitBitsEquiv m a)))).comp
      (QProg.appendZero m a).eval =
    (QProg.appendZero n a).eval.comp Φ := by
  apply CPTPChannel.ext; ext M x y
  simp only [eval_appendZero, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
    CPTPChannel.appendAncilla_toLinearMap, Equiv.symm_symm, Equiv.apply_symm_apply,
    kroneckerMap_apply]
  have hmat : (Matrix.of fun i i' =>
      M i i' * (zeroState a).mat (splitBitsEquiv n a x).2 (splitBitsEquiv n a y).2) =
      (zeroState a).mat (splitBitsEquiv n a x).2 (splitBitsEquiv n a y).2 • M := by
    ext i i'; simp [mul_comm]
  rw [hmat, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

private theorem assocZero_fst {m a b : ℕ} (x : Fin ((m + a) + b) → Bool) :
    (splitBitsEquiv m (a + b) ((bitEquiv (finCongr (Nat.add_assoc m a b).symm)).symm x)).1 =
      (splitBitsEquiv m a (splitBitsEquiv (m + a) b x).1).1 := by
  ext i
  simp only [splitBitsEquiv_fst, bitEquiv_symm_apply]
  exact congrArg x (Fin.ext rfl)

private theorem assocZero_snd_iff {m a b : ℕ} (x : Fin ((m + a) + b) → Bool) :
    ((splitBitsEquiv m (a + b)
        ((bitEquiv (finCongr (Nat.add_assoc m a b).symm)).symm x)).2 = (fun _ => false)) ↔
      (((splitBitsEquiv m a (splitBitsEquiv (m + a) b x).1).2 = (fun _ => false)) ∧
       ((splitBitsEquiv (m + a) b x).2 = (fun _ => false))) := by
  constructor
  · intro h
    constructor <;> ext i
    · have := congrFun h (Fin.castAdd b i)
      simp only [splitBitsEquiv_snd, splitBitsEquiv_fst, bitEquiv_symm_apply] at this ⊢
      exact (congrArg x (Fin.ext (by simp [Fin.natAdd, Fin.castAdd]))).symm.trans this
    · have := congrFun h (Fin.natAdd a i)
      simp only [splitBitsEquiv_snd, bitEquiv_symm_apply] at this ⊢
      exact (congrArg x (Fin.ext (by simp [Fin.natAdd]; omega))).symm.trans this
  · rintro ⟨h1, h2⟩
    ext i
    simp only [splitBitsEquiv_snd, bitEquiv_symm_apply]
    by_cases hi : i.val < a
    · have := congrFun h1 ⟨i.val, hi⟩
      simp only [splitBitsEquiv_snd, splitBitsEquiv_fst] at this
      exact (congrArg x (Fin.ext (by simp [Fin.natAdd, Fin.castAdd]))).trans this
    · have := congrFun h2 ⟨i.val - a, by omega⟩
      simp only [splitBitsEquiv_snd] at this
      exact (congrArg x (Fin.ext (by simp [Fin.natAdd]; omega))).trans this

private theorem appendZero_add_eq (m a b : ℕ) :
    (QProg.reindex (finCongr (Nat.add_assoc m a b).symm)).eval.comp
      (QProg.appendZero m (a + b)).eval =
    (QProg.appendZero (m + a) b).eval.comp (QProg.appendZero m a).eval := by
  apply CPTPChannel.ext; ext M x y
  simp only [eval_reindex, eval_appendZero, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.appendAncilla_toLinearMap,
    Equiv.symm_symm, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
  rw [assocZero_fst x, assocZero_fst y]
  by_cases hxa : (splitBitsEquiv m a (splitBitsEquiv (m + a) b x).1).2 = fun _ => false <;>
    by_cases hxb : (splitBitsEquiv (m + a) b x).2 = fun _ => false <;>
    by_cases hya : (splitBitsEquiv m a (splitBitsEquiv (m + a) b y).1).2 = fun _ => false <;>
    by_cases hyb : (splitBitsEquiv (m + a) b y).2 = fun _ => false <;>
    simp [assocZero_snd_iff, hxa, hxb, hya, hyb]

private theorem traceRight_add_eq (n a b : ℕ) :
    (QProg.traceRight n (a + b)).eval.comp
      (QProg.reindex (finCongr (Nat.add_assoc n a b))).eval =
    (QProg.traceRight n a).eval.comp (QProg.traceRight (n + a) b).eval := by
  apply CPTPChannel.ext; ext M x y
  simp only [eval_traceRight, eval_reindex, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.partialTraceRight_toLinearMap, CPTPChannel.reindex_toLinearMap_apply,
    partialTraceRight_apply, splitBitsEquiv_symm_apply]
  rw [← Equiv.sum_comp (splitBitsEquiv a b).symm, Fintype.sum_prod_type]
  have hvec : ∀ (u : Fin n → Bool) (t₁ : Fin a → Bool) (t₂ : Fin b → Bool),
      (bitEquiv (finCongr (Nat.add_assoc n a b))).symm
        (appendBits u ((splitBitsEquiv a b).symm (t₁, t₂))) =
      appendBits (appendBits u t₁) t₂ := by
    intro u t₁ t₂; ext i
    simp only [bitEquiv_symm_apply, splitBitsEquiv_symm_apply, appendBits_apply, finCongr_apply,
      Fin.val_cast]
    by_cases hi : i.val < n
    · have hlt : i.val < n + a := by omega
      simp [hi, hlt]
    · by_cases hi2 : i.val < n + a
      · have h2 : i.val - n < a := by omega
        simp [hi, hi2, h2]
      · have h2 : ¬(i.val - n < a) := by omega
        simp only [hi, hi2, h2, ↓reduceDIte]
        exact congrArg t₂ (Fin.ext (by dsimp only; omega))
  refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
  rw [hvec x t₁ t₂, hvec y t₁ t₂]

/-- Swap the middle and right registers `(k + a) + b ≃ (k + b) + a`. -/
private def swapRightEquiv (k a b : ℕ) : Fin ((k + a) + b) ≃ Fin ((k + b) + a) where
  toFun i :=
    if h1 : i.val < k then ⟨i.val, by omega⟩
    else if h2 : i.val < k + a then ⟨i.val + b, by omega⟩
    else ⟨i.val - a, by omega⟩
  invFun i :=
    if h1 : i.val < k then ⟨i.val, by omega⟩
    else if h2 : i.val < k + b then ⟨i.val + a, by omega⟩
    else ⟨i.val - b, by omega⟩
  left_inv i := by
    ext; dsimp only
    by_cases h1 : i.val < k
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : i.val < k + a <;>
        simp only [h1, h2, ↓reduceDIte] <;> split_ifs <;> dsimp only <;> omega
  right_inv i := by
    ext; dsimp only
    by_cases h1 : i.val < k
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : i.val < k + b <;>
        simp only [h1, h2, ↓reduceDIte] <;> split_ifs <;> dsimp only <;> omega

/-- Interleave `(m₁ + m₂) + (a₁ + a₂) ≃ (m₁ + a₁) + (m₂ + a₂)`. -/
private def interleaveEquiv (m₁ m₂ a₁ a₂ : ℕ) :
    Fin ((m₁ + m₂) + (a₁ + a₂)) ≃ Fin ((m₁ + a₁) + (m₂ + a₂)) where
  toFun i :=
    if h1 : i.val < m₁ then ⟨i.val, by omega⟩
    else if h2 : i.val < m₁ + m₂ then ⟨i.val + a₁, by omega⟩
    else if h3 : i.val < m₁ + m₂ + a₁ then ⟨i.val - m₂, by omega⟩
    else ⟨i.val, by omega⟩
  invFun i :=
    if h1 : i.val < m₁ then ⟨i.val, by omega⟩
    else if h2 : i.val < m₁ + a₁ then ⟨i.val + m₂, by omega⟩
    else if h3 : i.val < m₁ + a₁ + m₂ then ⟨i.val - a₁, by omega⟩
    else ⟨i.val, by omega⟩
  left_inv i := by
    ext; dsimp only
    by_cases h1 : i.val < m₁
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : i.val < m₁ + m₂
      · simp only [h1, h2, ↓reduceDIte]; split_ifs <;> dsimp only <;> omega
      · by_cases h3 : i.val < m₁ + m₂ + a₁ <;>
          simp only [h1, h2, h3, ↓reduceDIte] <;> split_ifs <;> dsimp only <;> omega
  right_inv i := by
    ext; dsimp only
    by_cases h1 : i.val < m₁
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : i.val < m₁ + a₁
      · simp only [h1, h2, ↓reduceDIte]; split_ifs <;> dsimp only <;> omega
      · by_cases h3 : i.val < m₁ + a₁ + m₂ <;>
          simp only [h1, h2, h3, ↓reduceDIte] <;> split_ifs <;> dsimp only <;> omega

private theorem tensor_reindex_ofUnitary {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂)
    (U₁ : unitaryGroup (Fin a₁ → Bool) ℂ) (U₂ : unitaryGroup (Fin a₂ → Bool) ℂ) :
    (CPTPChannel.reindex (splitBitsEquiv b₁ b₂).symm).comp
      ((((CPTPChannel.reindex (bitEquiv (finCongr h₁))).comp (CPTPChannel.ofUnitary U₁)).tensor
        ((CPTPChannel.reindex (bitEquiv (finCongr h₂))).comp (CPTPChannel.ofUnitary U₂))).comp
        (CPTPChannel.reindex (splitBitsEquiv a₁ a₂))) =
      (CPTPChannel.reindex (bitEquiv (finCongr (by rw [h₁, h₂])))).comp
        (CPTPChannel.ofUnitary (tensorUnitary U₁ U₂)) := by
  subst h₁; subst h₂
  simp only [bitEquiv_finCongr_refl, reindex_refl, CPTPChannel.id_comp]
  exact tensor_ofUnitary U₁ U₂

private theorem splitBitsEquiv_interleave_out {n₁ n₂ e₁ e₂ : ℕ}
    (a : Fin (n₁ + n₂) → Bool) (t₁ : Fin e₁ → Bool) (t₂ : Fin e₂ → Bool) :
    splitBitsEquiv (n₁ + e₁) (n₂ + e₂)
      ((bitEquiv (interleaveEquiv n₁ n₂ e₁ e₂).symm).symm
        (appendBits a (appendBits t₁ t₂))) =
      (appendBits (splitBitsEquiv n₁ n₂ a).1 t₁,
       appendBits (splitBitsEquiv n₁ n₂ a).2 t₂) := by
  apply Prod.ext <;> ext i
  · dsimp only
    rw [splitBitsEquiv_fst, bitEquiv_symm_apply, appendBits_apply, appendBits_apply]
    simp only [interleaveEquiv, Equiv.coe_fn_symm_mk, Fin.val_castAdd]
    by_cases hi : i.val < n₁
    · have h1 : i.val < n₁ + n₂ := by omega
      simp only [hi, h1, ↓reduceDIte, splitBitsEquiv_fst]
      exact congrArg a (Fin.ext rfl)
    · have h1 : i.val < n₁ + e₁ := i.isLt
      have h2 : ¬(i.val + n₂ < n₁ + n₂) := by omega
      have h3 : i.val + n₂ - (n₁ + n₂) < e₁ := by omega
      simp only [hi, h1, h2, h3, ↓reduceDIte, appendBits_apply]
      exact congrArg t₁ (Fin.ext (by dsimp only; omega))
  · dsimp only
    rw [splitBitsEquiv_snd, bitEquiv_symm_apply, appendBits_apply, appendBits_apply]
    simp only [interleaveEquiv, Equiv.coe_fn_symm_mk, Fin.val_natAdd]
    by_cases hi : i.val < n₂
    · have h1 : ¬(n₁ + e₁ + i.val < n₁) := by omega
      have h2 : ¬(n₁ + e₁ + i.val < n₁ + e₁) := by omega
      have h3 : n₁ + e₁ + i.val < n₁ + e₁ + n₂ := by omega
      have h4 : n₁ + e₁ + i.val - e₁ < n₁ + n₂ := by omega
      simp only [hi, h1, h2, h3, h4, ↓reduceDIte, splitBitsEquiv_snd]
      exact congrArg a (Fin.ext (by simp [Fin.natAdd]; omega))
    · have h1 : ¬(n₁ + e₁ + i.val < n₁) := by omega
      have h2 : ¬(n₁ + e₁ + i.val < n₁ + e₁) := by omega
      have h3 : ¬(n₁ + e₁ + i.val < n₁ + e₁ + n₂) := by omega
      have h4 : ¬(n₁ + e₁ + i.val < n₁ + n₂) := by omega
      have h5 : ¬(n₁ + e₁ + i.val - (n₁ + n₂) < e₁) := by omega
      simp only [hi, h1, h2, h3, h4, h5, ↓reduceDIte, appendBits_apply]
      exact congrArg t₂ (Fin.ext (by dsimp only; omega))

private theorem splitBitsEquiv_interleave_in_fst {m₁ m₂ a₁ a₂ : ℕ}
    (j : Fin (m₁ + a₁) → Bool) (i : Fin (m₂ + a₂) → Bool) :
    (splitBitsEquiv (m₁ + m₂) (a₁ + a₂)
      ((bitEquiv (interleaveEquiv m₁ m₂ a₁ a₂)).symm (appendBits j i))).1 =
      appendBits (splitBitsEquiv m₁ a₁ j).1 (splitBitsEquiv m₂ a₂ i).1 := by
  ext r
  rw [splitBitsEquiv_fst, bitEquiv_symm_apply, appendBits_apply, appendBits_apply]
  simp only [interleaveEquiv, Equiv.coe_fn_mk, Fin.val_castAdd]
  by_cases hr : r.val < m₁
  · have h1 : r.val < m₁ + a₁ := by omega
    simp only [hr, h1, ↓reduceDIte, splitBitsEquiv_fst]
    exact congrArg j (Fin.ext rfl)
  · have h1 : r.val < m₁ + m₂ := r.isLt
    have h2 : ¬(r.val + a₁ < m₁ + a₁) := by omega
    simp only [hr, h1, h2, ↓reduceDIte, splitBitsEquiv_fst]
    exact congrArg i (Fin.ext (by simp [Fin.castAdd]; omega))

private theorem splitBitsEquiv_interleave_in_snd_iff {m₁ m₂ a₁ a₂ : ℕ}
    (j : Fin (m₁ + a₁) → Bool) (i : Fin (m₂ + a₂) → Bool) :
    ((splitBitsEquiv (m₁ + m₂) (a₁ + a₂)
        ((bitEquiv (interleaveEquiv m₁ m₂ a₁ a₂)).symm (appendBits j i))).2 = (fun _ => false)) ↔
      (((splitBitsEquiv m₁ a₁ j).2 = (fun _ => false)) ∧
       ((splitBitsEquiv m₂ a₂ i).2 = (fun _ => false))) := by
  constructor
  · intro h; constructor <;> ext r
    · have := congrFun h (Fin.castAdd a₂ r)
      simp only [splitBitsEquiv_snd, bitEquiv_symm_apply, interleaveEquiv, Equiv.coe_fn_mk,
        appendBits_apply, Fin.val_natAdd, Fin.val_castAdd] at this ⊢
      have h1 : ¬(m₁ + m₂ + r.val < m₁) := by omega
      have h2 : ¬(m₁ + m₂ + r.val < m₁ + m₂) := by omega
      have h3 : m₁ + m₂ + r.val < m₁ + m₂ + a₁ := by omega
      have h4 : m₁ + m₂ + r.val - m₂ < m₁ + a₁ := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte] at this
      exact (congrArg j (Fin.ext (by simp [Fin.natAdd]; omega))).symm.trans this
    · have := congrFun h (Fin.natAdd a₁ r)
      simp only [splitBitsEquiv_snd, bitEquiv_symm_apply, interleaveEquiv, Equiv.coe_fn_mk,
        appendBits_apply, Fin.val_natAdd] at this ⊢
      have h1 : ¬(m₁ + m₂ + (a₁ + r.val) < m₁) := by omega
      have h2 : ¬(m₁ + m₂ + (a₁ + r.val) < m₁ + m₂) := by omega
      have h3 : ¬(m₁ + m₂ + (a₁ + r.val) < m₁ + m₂ + a₁) := by omega
      have h4 : ¬(m₁ + m₂ + (a₁ + r.val) < m₁ + a₁) := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte] at this
      exact (congrArg i (Fin.ext (by simp [Fin.natAdd]; omega))).symm.trans this
  · rintro ⟨h1, h2⟩; ext r
    simp only [splitBitsEquiv_snd, bitEquiv_symm_apply, interleaveEquiv, Equiv.coe_fn_mk,
      appendBits_apply, Fin.val_natAdd]
    by_cases hr : r.val < a₁
    · have h1r := congrFun h1 ⟨r.val, hr⟩
      simp only [splitBitsEquiv_snd] at h1r
      have ha : ¬(m₁ + m₂ + r.val < m₁) := by omega
      have hb : ¬(m₁ + m₂ + r.val < m₁ + m₂) := by omega
      have hc : m₁ + m₂ + r.val < m₁ + m₂ + a₁ := by omega
      have hd : m₁ + m₂ + r.val - m₂ < m₁ + a₁ := by omega
      simp only [ha, hb, hc, hd, ↓reduceDIte]
      exact (congrArg j (Fin.ext (by simp [Fin.natAdd]; omega))).trans h1r
    · have h2r := congrFun h2 ⟨r.val - a₁, by omega⟩
      simp only [splitBitsEquiv_snd] at h2r
      have ha : ¬(m₁ + m₂ + r.val < m₁) := by omega
      have hb : ¬(m₁ + m₂ + r.val < m₁ + m₂) := by omega
      have hc : ¬(m₁ + m₂ + r.val < m₁ + m₂ + a₁) := by omega
      have hd : ¬(m₁ + m₂ + r.val < m₁ + a₁) := by omega
      simp only [ha, hb, hc, hd, ↓reduceDIte]
      exact (congrArg i (Fin.ext (by simp [Fin.natAdd]; omega))).trans h2r

private theorem cost_tensor_arith {m₁ m₂ c₁ c₂ a₁ a₂ p₁ p₂ : ℕ}
    (ha1 : a₁ ≤ c₁) (ha2 : a₂ ≤ c₂)
    (hp1 : p₁ ≤ 4 * c₁ * (m₁ + c₁) ^ 2 + c₁) (hp2 : p₂ ≤ 4 * c₂ * (m₂ + c₂) ^ 2 + c₂)
    (h1 : c₁ = 0 → 1 ≤ m₁) (h2 : c₂ = 0 → 1 ≤ m₂) (hb : ¬(c₁ = 0 ∧ c₂ = 0)) :
    (m₁ + m₂ + (a₁ + a₂)) + (p₁ + p₂ + (m₁ + m₂ + (a₁ + a₂))) ≤
      4 * (c₁ + c₂) * (m₁ + m₂ + (c₁ + c₂)) ^ 2 + (c₁ + c₂) := by
  have hw : m₁ + m₂ + (a₁ + a₂) ≤ m₁ + m₂ + (c₁ + c₂) := by omega
  by_cases hc1 : c₁ = 0
  · subst hc1
    have hm1 : 1 ≤ m₁ := h1 rfl
    have hc2 : 1 ≤ c₂ := Nat.one_le_iff_ne_zero.mpr fun h => hb ⟨rfl, h⟩
    have hp10 : p₁ = 0 := by simpa using hp1
    have hmul : 1 ≤ c₂ * m₁ := Nat.mul_pos hc2 hm1
    have hdiff : 4 * c₂ * (m₂ + c₂) ^ 2 + 2 * (m₁ + m₂ + c₂) ≤ 4 * c₂ * (m₁ + m₂ + c₂) ^ 2 := by
      have h1' : 2 * (m₁ + m₂ + c₂) ≤ 4 * (c₂ * m₁) * (m₁ + 2 * m₂ + 2 * c₂) := by nlinarith
      nlinarith
    simp only [Nat.zero_add] at *; omega
  · by_cases hc2 : c₂ = 0
    · subst hc2
      have hm2 : 1 ≤ m₂ := h2 rfl
      have hc1' : 1 ≤ c₁ := Nat.one_le_iff_ne_zero.mpr hc1
      have hp20 : p₂ = 0 := by simpa using hp2
      have hmul : 1 ≤ c₁ * m₂ := Nat.mul_pos hc1' hm2
      have hdiff : 4 * c₁ * (m₁ + c₁) ^ 2 + 2 * (m₁ + m₂ + c₁) ≤
          4 * c₁ * (m₁ + m₂ + c₁) ^ 2 := by
        have h1' : 2 * (m₁ + m₂ + c₁) ≤ 4 * (c₁ * m₂) * (2 * m₁ + m₂ + 2 * c₁) := by nlinarith
        nlinarith
      simp only [Nat.add_zero] at *; omega
    · have hc1' : 1 ≤ c₁ := Nat.one_le_iff_ne_zero.mpr hc1
      have hc2' : 1 ≤ c₂ := Nat.one_le_iff_ne_zero.mpr hc2
      have hb1 : 4 * c₁ * (m₁ + c₁) ^ 2 ≤ 4 * c₁ * (m₁ + m₂ + c₁) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      have hb2 : 4 * c₂ * (m₂ + c₂) ^ 2 ≤ 4 * c₂ * (m₁ + m₂ + (c₁ + c₂)) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      have hmul : 1 ≤ c₁ * c₂ := Nat.mul_pos hc1' hc2'
      have hdiff : 4 * c₁ * (m₁ + m₂ + c₁) ^ 2 + 4 * c₂ * (m₁ + m₂ + (c₁ + c₂)) ^ 2 +
          2 * (m₁ + m₂ + (c₁ + c₂)) ≤ 4 * (c₁ + c₂) * (m₁ + m₂ + (c₁ + c₂)) ^ 2 := by
        have h1' : 2 * (m₁ + m₂ + (c₁ + c₂)) ≤
            4 * (c₁ * c₂) * (2 * (m₁ + m₂) + 2 * c₁ + c₂) := by nlinarith
        nlinarith
      omega

private noncomputable def purifyDephase (n : ℕ) : Purification (QProg.dephase n) where
  anc := n
  env := n
  hdim := rfl
  prog := copyBitsUnitary n
  unitary := equivUnitary (cnotCopyPerm n)
  eval_prog := by
    rw [bitEquiv_finCongr_refl, reindex_refl, CPTPChannel.id_comp, eval_copyBitsUnitary]
  eval_purify := by
    apply CPTPChannel.ext; ext M x y
    simp only [eval_comp, eval_copyBitsUnitary, ofUnitary_equivUnitary, eval_traceRight,
      eval_appendZero, eval_dephase, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      CPTPChannel.partialTraceRight_toLinearMap, CPTPChannel.reindex_toLinearMap_apply,
      CPTPChannel.appendAncilla_toLinearMap, partialTraceRight_apply, kroneckerMap_apply,
      zeroState_eq, basisState_mat_apply, Equiv.symm_symm, splitBitsEquiv_symm_apply,
      CPTPChannel.measureAndApply_toLinearMap_apply, CPTPChannel.id_toLinearMap,
      LinearMap.id_apply, classicalDensityBranch_apply, id_eq]
    have hterm : ∀ z : Fin n → Bool,
        let p := (cnotCopyPerm n).symm (appendBits x z)
        let q := (cnotCopyPerm n).symm (appendBits y z)
        M (splitBitsEquiv n n p).1 (splitBitsEquiv n n q).1 *
          (if (splitBitsEquiv n n p).2 = (fun _ => false) ∧
              (splitBitsEquiv n n q).2 = (fun _ => false) then (1 : ℂ) else 0) =
        if z = x ∧ z = y then M x y else 0 := by
      intro z; dsimp only
      have hp1 : (splitBitsEquiv n n ((cnotCopyPerm n).symm (appendBits x z))).1 = x := by
        simp [cnotCopyPerm, Function.Involutive.toPerm_symm]
      have hq1 : (splitBitsEquiv n n ((cnotCopyPerm n).symm (appendBits y z))).1 = y := by
        simp [cnotCopyPerm, Function.Involutive.toPerm_symm]
      have hp2 : ((splitBitsEquiv n n ((cnotCopyPerm n).symm (appendBits x z))).2 =
          fun _ => false) ↔ z = x := by
        simp only [cnotCopyPerm, Function.Involutive.toPerm, Equiv.coe_fn_symm_mk,
          splitBitsEquiv_appendBits, funext_iff]
        refine forall_congr' fun i => ?_
        cases z i <;> cases x i <;> simp
      have hq2 : ((splitBitsEquiv n n ((cnotCopyPerm n).symm (appendBits y z))).2 =
          fun _ => false) ↔ z = y := by
        simp only [cnotCopyPerm, Function.Involutive.toPerm, Equiv.coe_fn_symm_mk,
          splitBitsEquiv_appendBits, funext_iff]
        refine forall_congr' fun i => ?_
        cases z i <;> cases y i <;> simp
      rw [hp1, hq1]
      simp only [hp2, hq2]
      by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp [hzx, hzy]
    simp_rw [hterm]
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy
        simp only [and_self, ite_true]
        rw [Finset.sum_eq_single x]
        · simp
        · intro a _ hax; simp [Ne.symm hax]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hxy, and_false, ite_false]
        rw [Finset.sum_eq_zero]
        intro a _; by_cases hax : x = a
        · subst hax; simp [Ne.symm hxy]
        · simp [hax]
    · intro z _ hzx; simp [hzx]
    · intro h; exact absurd (Finset.mem_univ _) h
  anc_le := by simp
  cost_le := by rw [cost_copyBitsUnitary, cost_dephase]; nlinarith

private noncomputable def purifyComp {m k n : ℕ} (P : QProg m k) (Q : QProg k n)
    (pP : Purification P) (pQ : Purification Q) : Purification (P.comp Q) :=
  if hP0 : P.cost = 0 then
    by
      have hmk : m = k := eq_dim_of_cost_eq_zero P hP0
      have hPe := eval_of_cost_eq_zero P hP0
      subst hmk
      rw [bitEquiv_finCongr_refl, reindex_refl] at hPe
      exact
        { anc := pQ.anc
          env := pQ.env
          hdim := pQ.hdim
          prog := pQ.prog
          unitary := pQ.unitary
          eval_prog := pQ.eval_prog
          eval_purify := by rw [pQ.eval_purify, eval_comp, hPe, CPTPChannel.comp_id]
          anc_le := by simp [hP0, pQ.anc_le]
          cost_le := by simp [hP0, pQ.cost_le] }
  else if hQ0 : Q.cost = 0 then
    by
      have hkn : k = n := eq_dim_of_cost_eq_zero Q hQ0
      have hQe := eval_of_cost_eq_zero Q hQ0
      subst hkn
      rw [bitEquiv_finCongr_refl, reindex_refl] at hQe
      exact
        { anc := pP.anc
          env := pP.env
          hdim := pP.hdim
          prog := pP.prog
          unitary := pP.unitary
          eval_prog := pP.eval_prog
          eval_purify := by rw [pP.eval_purify, eval_comp, hQe, CPTPChannel.id_comp]
          anc_le := by simp [hQ0, pP.anc_le]
          cost_le := by simp [hQ0, pP.cost_le] }
  else
    let e1 : Fin (m + (pP.anc + pQ.anc)) ≃ Fin ((m + pP.anc) + pQ.anc) :=
      finCongr (Nat.add_assoc m pP.anc pQ.anc).symm
    let e2 : Fin ((k + pP.env) + pQ.anc) ≃ Fin ((k + pQ.anc) + pP.env) :=
      swapRightEquiv k pP.env pQ.anc
    let e3 : Fin ((n + pQ.env) + pP.env) ≃ Fin (n + (pQ.env + pP.env)) :=
      finCongr (Nat.add_assoc n pQ.env pP.env)
    let progComp : QProg (m + (pP.anc + pQ.anc)) (n + (pQ.env + pP.env)) :=
      ((QProg.reindex e1).comp (pP.prog.onLeft pQ.anc)).comp
        ((QProg.reindex e2).comp ((pQ.prog.onLeft pP.env).comp (QProg.reindex e3)))
    have hdim : m + (pP.anc + pQ.anc) = n + (pQ.env + pP.env) := by
      have := pP.hdim; have := pQ.hdim; omega
    let U₁ : unitaryGroup (Fin ((m + pP.anc) + pQ.anc) → Bool) ℂ :=
      tensorUnitary pP.unitary 1
    let U₂ : unitaryGroup (Fin ((k + pQ.anc) + pP.env) → Bool) ℂ :=
      tensorUnitary pQ.unitary 1
    let ePshift : Fin ((m + pP.anc) + pQ.anc) ≃ Fin ((k + pP.env) + pQ.anc) :=
      finCongr (by rw [pP.hdim])
    let eQshift : Fin ((k + pQ.anc) + pP.env) ≃ Fin ((n + pQ.env) + pP.env) :=
      finCongr (by rw [pQ.hdim])
    let eAll : Fin (m + (pP.anc + pQ.anc)) ≃ Fin ((k + pQ.anc) + pP.env) :=
      e1.trans (ePshift.trans e2)
    let eEnd : Fin ((k + pQ.anc) + pP.env) ≃ Fin (m + (pP.anc + pQ.anc)) :=
      (eQshift.trans e3).trans (finCongr hdim.symm)
    let Ucomp : unitaryGroup (Fin (m + (pP.anc + pQ.anc)) → Bool) ℂ :=
      equivUnitary (bitEquiv (eAll.trans eEnd)) *
        conjUnitary (bitEquiv eAll) U₂ *
        conjUnitary (bitEquiv e1) U₁
    have hUcomp_eval : progComp.eval =
        (CPTPChannel.reindex (bitEquiv (finCongr hdim))).comp
          (CPTPChannel.ofUnitary Ucomp) := by
      have hstep1 : (pP.prog.onLeft pQ.anc).eval =
          (CPTPChannel.reindex (bitEquiv ePshift)).comp (CPTPChannel.ofUnitary U₁) := by
        have h := tensor_reindex_ofUnitary pP.hdim (rfl : pQ.anc = pQ.anc) pP.unitary 1
        rw [eval_onLeft, ← CPTPChannel.tensor_id_right, pP.eval_prog, ← ofUnitary_one]
        simpa only [bitEquiv_finCongr_refl, reindex_refl, CPTPChannel.id_comp] using h
      have hstep2 : (pQ.prog.onLeft pP.env).eval =
          (CPTPChannel.reindex (bitEquiv eQshift)).comp (CPTPChannel.ofUnitary U₂) := by
        have h := tensor_reindex_ofUnitary pQ.hdim (rfl : pP.env = pP.env) pQ.unitary 1
        rw [eval_onLeft, ← CPTPChannel.tensor_id_right, pQ.eval_prog, ← ofUnitary_one]
        simpa only [bitEquiv_finCongr_refl, reindex_refl, CPTPChannel.id_comp] using h
      have hR1 : (CPTPChannel.reindex (bitEquiv e2)).comp
          ((CPTPChannel.reindex (bitEquiv ePshift)).comp
            (CPTPChannel.reindex (bitEquiv e1))) =
          CPTPChannel.reindex (bitEquiv eAll) := by
        rw [reindex_comp_reindex, reindex_comp_reindex]
        congr 1; ext x i; simp [bitEquiv_apply, eAll]
      have hR2 : (CPTPChannel.reindex (bitEquiv e3)).comp
          ((CPTPChannel.reindex (bitEquiv eQshift)).comp
            (CPTPChannel.reindex (bitEquiv eAll))) =
          (CPTPChannel.reindex (bitEquiv (finCongr hdim))).comp
            (CPTPChannel.ofUnitary (equivUnitary (bitEquiv (eAll.trans eEnd)))) := by
        rw [ofUnitary_equivUnitary, reindex_comp_reindex, reindex_comp_reindex,
          reindex_comp_reindex]
        congr 1; ext x i; simp [bitEquiv_apply, eAll, eEnd]
      have h1 : (CPTPChannel.reindex (bitEquiv e2)).comp
          ((CPTPChannel.reindex (bitEquiv ePshift)).comp
            ((CPTPChannel.ofUnitary U₁).comp (CPTPChannel.reindex (bitEquiv e1)))) =
          (CPTPChannel.reindex (bitEquiv eAll)).comp
            (CPTPChannel.ofUnitary (conjUnitary (bitEquiv e1) U₁)) := by
        rw [ofUnitary_comp_reindex, ← CPTPChannel.comp_assoc, ← CPTPChannel.comp_assoc,
          CPTPChannel.comp_assoc (CPTPChannel.reindex (bitEquiv e2)), hR1]
      have h2 : (CPTPChannel.reindex (bitEquiv e3)).comp
          ((CPTPChannel.reindex (bitEquiv eQshift)).comp
            ((CPTPChannel.ofUnitary U₂).comp (CPTPChannel.reindex (bitEquiv eAll)))) =
          (CPTPChannel.reindex (bitEquiv (finCongr hdim))).comp
            (CPTPChannel.ofUnitary (equivUnitary (bitEquiv (eAll.trans eEnd)) *
              conjUnitary (bitEquiv eAll) U₂)) := by
        rw [ofUnitary_comp_reindex, ← CPTPChannel.comp_assoc, ← CPTPChannel.comp_assoc,
          CPTPChannel.comp_assoc (CPTPChannel.reindex (bitEquiv e3)), hR2,
          CPTPChannel.comp_assoc, ofUnitary_mul]
      simp only [progComp, eval_comp, eval_reindex, hstep1, hstep2, CPTPChannel.comp_assoc]
      calc (CPTPChannel.reindex (bitEquiv e3)).comp
            ((CPTPChannel.reindex (bitEquiv eQshift)).comp
              ((CPTPChannel.ofUnitary U₂).comp
                ((CPTPChannel.reindex (bitEquiv e2)).comp
                  ((CPTPChannel.reindex (bitEquiv ePshift)).comp
                    ((CPTPChannel.ofUnitary U₁).comp (CPTPChannel.reindex (bitEquiv e1)))))))
          = (CPTPChannel.reindex (bitEquiv e3)).comp
              ((CPTPChannel.reindex (bitEquiv eQshift)).comp
                ((CPTPChannel.ofUnitary U₂).comp
                  ((CPTPChannel.reindex (bitEquiv eAll)).comp
                    (CPTPChannel.ofUnitary (conjUnitary (bitEquiv e1) U₁))))) := by
            rw [h1]
        _ = ((CPTPChannel.reindex (bitEquiv e3)).comp
              ((CPTPChannel.reindex (bitEquiv eQshift)).comp
                ((CPTPChannel.ofUnitary U₂).comp (CPTPChannel.reindex (bitEquiv eAll))))).comp
              (CPTPChannel.ofUnitary (conjUnitary (bitEquiv e1) U₁)) := by
            simp only [CPTPChannel.comp_assoc]
        _ = (CPTPChannel.reindex (bitEquiv (finCongr hdim))).comp
              (CPTPChannel.ofUnitary Ucomp) := by
            rw [h2, CPTPChannel.comp_assoc, ofUnitary_mul]
    have hpurify :
        ((QProg.appendZero m (pP.anc + pQ.anc)).comp
          (progComp.comp (QProg.traceRight n (pQ.env + pP.env)))).eval =
        (P.comp Q).eval := by
      have hA := appendZero_add_eq m pP.anc pQ.anc
      have hT := traceRight_add_eq n pQ.env pP.env
      have hcommP : (pP.prog.onLeft pQ.anc).eval.comp
          (QProg.appendZero (m + pP.anc) pQ.anc).eval =
          (QProg.appendZero (k + pP.env) pQ.anc).eval.comp pP.prog.eval := by
        rw [eval_onLeft]; exact onLeft_comp_appendZero pP.prog.eval
      have hcommQ : (QProg.traceRight (n + pQ.env) pP.env).eval.comp
          (pQ.prog.onLeft pP.env).eval =
          pQ.prog.eval.comp (QProg.traceRight (k + pQ.anc) pP.env).eval := by
        rw [eval_onLeft]; exact traceRight_comp_onLeft pQ.prog.eval
      have hmid : (QProg.traceRight (k + pQ.anc) pP.env).eval.comp
          ((QProg.reindex e2).eval.comp (QProg.appendZero (k + pP.env) pQ.anc).eval) =
          (QProg.appendZero k pQ.anc).eval.comp (QProg.traceRight k pP.env).eval := by
        apply CPTPChannel.ext; ext M x y
        simp only [eval_traceRight, eval_reindex, eval_appendZero, CPTPChannel.comp_toLinearMap,
          LinearMap.comp_apply, CPTPChannel.partialTraceRight_toLinearMap,
          CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.appendAncilla_toLinearMap,
          partialTraceRight_apply, kroneckerMap_apply, zeroState_eq, basisState_mat_apply,
          Equiv.symm_symm, splitBitsEquiv_symm_apply]
        rw [Finset.sum_mul]
        have hp1 : ∀ (u : Fin (k + pQ.anc) → Bool) (t : Fin pP.env → Bool),
            (splitBitsEquiv (k + pP.env) pQ.anc
              ((bitEquiv e2).symm (appendBits u t))).1 =
              appendBits (splitBitsEquiv k pQ.anc u).1 t := by
          intro u t; ext i
          simp only [splitBitsEquiv_fst, bitEquiv_symm_apply, e2, swapRightEquiv,
            Equiv.coe_fn_mk, appendBits_apply, Fin.val_castAdd]
          by_cases hi : i.val < k
          · have hlt : i.val < k + pQ.anc := by omega
            simp only [hi, hlt, ↓reduceDIte]
            exact congrArg u (Fin.ext rfl)
          · have hlt : ¬(i.val + pQ.anc < k + pQ.anc) := by omega
            have hi_lt : i.val < k + pP.env := i.isLt
            simp only [hi, hi_lt, hlt, ↓reduceDIte]
            exact congrArg t (Fin.ext (by simp; omega))
        have hp2 : ∀ (u : Fin (k + pQ.anc) → Bool) (t : Fin pP.env → Bool),
            (splitBitsEquiv (k + pP.env) pQ.anc
              ((bitEquiv e2).symm (appendBits u t))).2 =
              (splitBitsEquiv k pQ.anc u).2 := by
          intro u t; ext i
          simp only [splitBitsEquiv_snd, bitEquiv_symm_apply, e2, swapRightEquiv,
            Equiv.coe_fn_mk, appendBits_apply, Fin.val_natAdd]
          have h1 : ¬(k + pP.env + i.val < k) := by omega
          have h2 : ¬(k + pP.env + i.val < k + pP.env) := by omega
          have h3 : k + pP.env + i.val - pP.env < k + pQ.anc := by omega
          simp only [h1, h2, h3, ↓reduceDIte]
          exact congrArg u (Fin.ext (by simp [Fin.natAdd]; omega))
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hp1 x t, hp1 y t, hp2 x t, hp2 y t]
      calc ((QProg.appendZero m (pP.anc + pQ.anc)).comp
              (progComp.comp (QProg.traceRight n (pQ.env + pP.env)))).eval
          = ((QProg.traceRight n (pQ.env + pP.env)).eval.comp (QProg.reindex e3).eval).comp
              ((pQ.prog.onLeft pP.env).eval.comp ((QProg.reindex e2).eval.comp
                ((pP.prog.onLeft pQ.anc).eval.comp ((QProg.reindex e1).eval.comp
                  (QProg.appendZero m (pP.anc + pQ.anc)).eval)))) := by
            simp only [progComp, eval_comp, CPTPChannel.comp_assoc]
        _ = ((QProg.traceRight n pQ.env).eval.comp
              ((QProg.traceRight (n + pQ.env) pP.env).eval.comp
                (pQ.prog.onLeft pP.env).eval)).comp
              ((QProg.reindex e2).eval.comp
                (((pP.prog.onLeft pQ.anc).eval.comp
                  (QProg.appendZero (m + pP.anc) pQ.anc).eval).comp
                  (QProg.appendZero m pP.anc).eval)) := by
            rw [hT, hA]; simp only [CPTPChannel.comp_assoc]
        _ = ((QProg.traceRight n pQ.env).eval.comp (pQ.prog.eval.comp
              ((QProg.traceRight (k + pQ.anc) pP.env).eval.comp
                ((QProg.reindex e2).eval.comp
                  (QProg.appendZero (k + pP.env) pQ.anc).eval)))).comp
              (pP.prog.eval.comp (QProg.appendZero m pP.anc).eval) := by
            rw [hcommQ, hcommP]; simp only [CPTPChannel.comp_assoc]
        _ = ((QProg.traceRight n pQ.env).eval.comp
              (pQ.prog.eval.comp (QProg.appendZero k pQ.anc).eval)).comp
              ((QProg.traceRight k pP.env).eval.comp
                (pP.prog.eval.comp (QProg.appendZero m pP.anc).eval)) := by
            rw [hmid]; simp only [CPTPChannel.comp_assoc]
        _ = Q.eval.comp P.eval := by
            have hP := pP.eval_purify
            have hQ := pQ.eval_purify
            simp only [eval_comp] at hP hQ
            rw [← CPTPChannel.comp_assoc (QProg.traceRight n pQ.env).eval, hQ,
              ← CPTPChannel.comp_assoc (QProg.traceRight k pP.env).eval, hP]
        _ = (P.comp Q).eval := (eval_comp P Q).symm
    have hc1 : 1 ≤ P.cost := Nat.one_le_iff_ne_zero.mpr hP0
    have hc2 : 1 ≤ Q.cost := Nat.one_le_iff_ne_zero.mpr hQ0
    { anc := pP.anc + pQ.anc
      env := pQ.env + pP.env
      hdim := hdim
      prog := progComp
      unitary := Ucomp
      eval_prog := hUcomp_eval
      eval_purify := hpurify
      anc_le := by
        simp only [cost_comp]; have := pP.anc_le; have := pQ.anc_le; omega
      cost_le := by
        simp only [progComp, cost_comp, cost_reindex, cost_onLeft]
        have haP := pP.anc_le
        have haQ := pQ.anc_le
        have hcP := pP.cost_le
        have hcQ := pQ.cost_le
        have hdP := pP.hdim
        have hdQ := pQ.hdim
        have hwidth : m + (pP.anc + pQ.anc) ≤ m + P.cost + Q.cost := by omega
        have hwidth2 : k + pP.env + pQ.anc = m + (pP.anc + pQ.anc) := by omega
        have hwidth3 : n + pQ.env + pP.env = m + (pP.anc + pQ.anc) := by omega
        have hQbound : 4 * Q.cost * (k + Q.cost) ^ 2 ≤
            4 * Q.cost * (m + P.cost + Q.cost) ^ 2 := by
          have hle : k + Q.cost ≤ m + P.cost + Q.cost := by omega
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2)
        have hslack : 4 * P.cost * (m + P.cost) ^ 2 +
            4 * Q.cost * (m + P.cost + Q.cost) ^ 2 +
            3 * (m + P.cost + Q.cost) ≤
            4 * (P.cost + Q.cost) * (m + P.cost + Q.cost) ^ 2 := by
          have h1 : 1 ≤ P.cost * Q.cost := Nat.mul_pos hc1 hc2
          nlinarith
        nlinarith }

private noncomputable def purifyTensor {m₁ n₁ m₂ n₂ : ℕ} (P : QProg m₁ n₁) (Q : QProg m₂ n₂)
    (pP : Purification P) (pQ : Purification Q) : Purification (P.tensor Q) :=
  if hP0 : P.cost = 0 ∧ m₁ = 0 then
    by
      have h1 : m₁ = n₁ := eq_dim_of_cost_eq_zero P hP0.1
      have hPe := eval_of_cost_eq_zero P hP0.1
      have hm1 : m₁ = 0 := hP0.2
      have hn1 : n₁ = 0 := by omega
      subst hm1; subst hn1
      rw [bitEquiv_finCongr_refl, reindex_refl] at hPe
      refine transportPurification (Nat.zero_add m₂).symm (Nat.zero_add n₂).symm
        (by simp [hP0.1]) ?_ pQ
      apply CPTPChannel.ext; ext M a b
      simp only [eval_tensor, hPe, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
        CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.tensor_eq,
        CPTPChannel.onRight_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
        CPTPChannel.id_toLinearMap, LinearMap.id_apply, Equiv.symm_symm,
        splitBitsEquiv_symm_apply]
      have ha : (splitBitsEquiv 0 n₂ a).2 =
          (bitEquiv (finCongr (Nat.zero_add n₂).symm)).symm a := by
        ext i; simp only [splitBitsEquiv_snd, bitEquiv_symm_apply]
        exact congrArg a (Fin.ext (by simp [Fin.natAdd]))
      have hb : (splitBitsEquiv 0 n₂ b).2 =
          (bitEquiv (finCongr (Nat.zero_add n₂).symm)).symm b := by
        ext i; simp only [splitBitsEquiv_snd, bitEquiv_symm_apply]
        exact congrArg b (Fin.ext (by simp [Fin.natAdd]))
      rw [ha, hb]
      have hmat : (Matrix.of fun i i' =>
          M (appendBits (splitBitsEquiv 0 n₂ a).1 i)
            (appendBits (splitBitsEquiv 0 n₂ b).1 i')) =
          (CPTPChannel.reindex (bitEquiv (finCongr (Nat.zero_add m₂).symm).symm)).toLinearMap
            M := by
        ext i i'
        have h1' : appendBits (splitBitsEquiv 0 n₂ a).1 i =
            (bitEquiv (finCongr (Nat.zero_add m₂).symm).symm).symm i := by
          ext j; rw [appendBits_apply, bitEquiv_symm_apply]
          simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
          exact congrArg i (Fin.ext rfl)
        have h2' : appendBits (splitBitsEquiv 0 n₂ b).1 i' =
            (bitEquiv (finCongr (Nat.zero_add m₂).symm).symm).symm i' := by
          ext j; rw [appendBits_apply, bitEquiv_symm_apply]
          simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
          exact congrArg i' (Fin.ext rfl)
        simp only [Matrix.of_apply, CPTPChannel.reindex_toLinearMap_apply, h1', h2']
      exact congrArg (fun N => Q.eval.toLinearMap N _ _) hmat
  else if hQ0 : Q.cost = 0 ∧ m₂ = 0 then
    by
      have h2 : m₂ = n₂ := eq_dim_of_cost_eq_zero Q hQ0.1
      have hQe := eval_of_cost_eq_zero Q hQ0.1
      have hm2 : m₂ = 0 := hQ0.2
      have hn2 : n₂ = 0 := by omega
      subst hm2; subst hn2
      rw [bitEquiv_finCongr_refl, reindex_refl] at hQe
      have heq : (P.tensor Q).eval = P.eval := by
        apply CPTPChannel.ext; ext M a b
        simp only [eval_tensor, hQe, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
          CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.tensor_eq,
          CPTPChannel.onRight_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
          CPTPChannel.id_toLinearMap, Equiv.symm_symm, splitBitsEquiv_symm_apply]
        have ha : (splitBitsEquiv n₁ 0 a).1 = a := by
          ext i; rw [splitBitsEquiv_fst]; exact congrArg a (Fin.ext rfl)
        have hb : (splitBitsEquiv n₁ 0 b).1 = b := by
          ext i; rw [splitBitsEquiv_fst]; exact congrArg b (Fin.ext rfl)
        rw [ha, hb]
        have hmat : (Matrix.of fun i i' =>
            M (appendBits i (splitBitsEquiv n₁ 0 a).2)
              (appendBits i' (splitBitsEquiv n₁ 0 b).2)) = M := by
          ext i i'
          have h1' : appendBits i (splitBitsEquiv n₁ 0 a).2 = i := by
            ext j; rw [appendBits_apply]; simp
          have h2' : appendBits i' (splitBitsEquiv n₁ 0 b).2 = i' := by
            ext j; rw [appendBits_apply]; simp
          simp only [Matrix.of_apply, h1', h2']
        exact congrArg (fun N => P.eval.toLinearMap N a b) hmat
      exact
        { anc := pP.anc
          env := pP.env
          hdim := pP.hdim
          prog := pP.prog
          unitary := pP.unitary
          eval_prog := pP.eval_prog
          eval_purify := by rw [heq]; exact pP.eval_purify
          anc_le := by simp [hQ0.1, pP.anc_le]
          cost_le := by simp [hQ0.1, pP.cost_le] }
  else if hboth : P.cost = 0 ∧ Q.cost = 0 then
    purifyZero (P.tensor Q) (by simp [hboth.1, hboth.2])
  else
    let eIn : Fin ((m₁ + m₂) + (pP.anc + pQ.anc)) ≃ Fin ((m₁ + pP.anc) + (m₂ + pQ.anc)) :=
      interleaveEquiv m₁ m₂ pP.anc pQ.anc
    let eOut : Fin ((n₁ + pP.env) + (n₂ + pQ.env)) ≃ Fin ((n₁ + n₂) + (pP.env + pQ.env)) :=
      (interleaveEquiv n₁ n₂ pP.env pQ.env).symm
    let progTen : QProg ((m₁ + m₂) + (pP.anc + pQ.anc)) ((n₁ + n₂) + (pP.env + pQ.env)) :=
      (QProg.reindex eIn).comp ((pP.prog.tensor pQ.prog).comp (QProg.reindex eOut))
    have hdim : (m₁ + m₂) + (pP.anc + pQ.anc) = (n₁ + n₂) + (pP.env + pQ.env) := by
      have := pP.hdim; have := pQ.hdim; omega
    let eMid : Fin ((m₁ + pP.anc) + (m₂ + pQ.anc)) ≃ Fin ((n₁ + pP.env) + (n₂ + pQ.env)) :=
      finCongr (by rw [pP.hdim, pQ.hdim])
    let Uraw : unitaryGroup (Fin ((m₁ + pP.anc) + (m₂ + pQ.anc)) → Bool) ℂ :=
      tensorUnitary pP.unitary pQ.unitary
    let ePerm : Equiv.Perm (Fin ((m₁ + m₂) + (pP.anc + pQ.anc))) :=
      (eIn.trans (eMid.trans eOut)).trans (finCongr hdim.symm)
    let Uten : unitaryGroup (Fin ((m₁ + m₂) + (pP.anc + pQ.anc)) → Bool) ℂ :=
      equivUnitary (bitEquiv ePerm) * conjUnitary (bitEquiv eIn) Uraw
    have hUten_eval : progTen.eval =
        (CPTPChannel.reindex (bitEquiv (finCongr hdim))).comp
          (CPTPChannel.ofUnitary Uten) := by
      have hstep : (pP.prog.tensor pQ.prog).eval =
          (CPTPChannel.reindex (bitEquiv eMid)).comp (CPTPChannel.ofUnitary Uraw) := by
        rw [eval_tensor, pP.eval_prog, pQ.eval_prog]
        exact tensor_reindex_ofUnitary pP.hdim pQ.hdim pP.unitary pQ.unitary
      have hR : (CPTPChannel.reindex (bitEquiv eOut)).comp
          ((CPTPChannel.reindex (bitEquiv eMid)).comp (CPTPChannel.reindex (bitEquiv eIn))) =
          (CPTPChannel.reindex (bitEquiv (finCongr hdim))).comp
            (CPTPChannel.ofUnitary (equivUnitary (bitEquiv ePerm))) := by
        rw [ofUnitary_equivUnitary, reindex_comp_reindex, reindex_comp_reindex,
          reindex_comp_reindex]
        congr 1; ext x i; simp [bitEquiv_apply, ePerm]
      simp only [progTen, eval_comp, eval_reindex, hstep, CPTPChannel.comp_assoc]
      rw [ofUnitary_comp_reindex, ← CPTPChannel.comp_assoc (CPTPChannel.reindex (bitEquiv eMid)),
        ← CPTPChannel.comp_assoc (CPTPChannel.reindex (bitEquiv eOut)), hR,
        CPTPChannel.comp_assoc, ofUnitary_mul]
    have hpurify :
        ((QProg.appendZero (m₁ + m₂) (pP.anc + pQ.anc)).comp
          (progTen.comp (QProg.traceRight (n₁ + n₂) (pP.env + pQ.env)))).eval =
        (P.tensor Q).eval := by
      have hP := pP.eval_purify
      have hQ := pQ.eval_purify
      simp only [eval_comp, CPTPChannel.comp_assoc] at hP hQ
      have hten_eq : (P.tensor Q).eval =
          (CPTPChannel.reindex (splitBitsEquiv n₁ n₂).symm).comp
            ((((QProg.traceRight n₁ pP.env).eval.comp
                (pP.prog.eval.comp (QProg.appendZero m₁ pP.anc).eval)).tensor
              ((QProg.traceRight n₂ pQ.env).eval.comp
                (pQ.prog.eval.comp (QProg.appendZero m₂ pQ.anc).eval))).comp
              (CPTPChannel.reindex (splitBitsEquiv m₁ m₂))) := by
        rw [eval_tensor, ← hP, ← hQ]
      rw [hten_eq]
      apply CPTPChannel.ext; ext M a b
      have hRHS : ∀ {d k : ℕ} (N : Matrix (Fin d → Bool) (Fin d → Bool) ℂ),
          (CPTPChannel.reindex (splitBitsEquiv d k).symm).toLinearMap
            (kroneckerMap (· * ·) N (basisState (fun _ : Fin k => false)).mat) =
          Matrix.of fun i i' =>
            N (splitBitsEquiv d k i).1 (splitBitsEquiv d k i').1 *
            ((if (splitBitsEquiv d k i).2 = fun _ => false then (1 : ℂ) else 0) *
             (if (splitBitsEquiv d k i').2 = fun _ => false then 1 else 0)) := by
        intro d k N; ext i i'
        simp only [CPTPChannel.reindex_toLinearMap_apply, Equiv.symm_symm, kroneckerMap_apply,
          basisState_mat_apply, Matrix.of_apply]
        by_cases h1 : (splitBitsEquiv d k i).2 = fun _ => false <;>
          by_cases h2 : (splitBitsEquiv d k i').2 = fun _ => false <;> simp [h1, h2]
      have hite : ∀ (p₁ p₂ q₁ q₂ : Prop) [Decidable p₁] [Decidable p₂] [Decidable q₁]
          [Decidable q₂] (c : ℂ),
          c * (if (p₁ ∧ p₂) ∧ (q₁ ∧ q₂) then (1 : ℂ) else 0) =
            c * ((if p₁ then 1 else 0) * (if q₁ then 1 else 0)) *
              ((if p₂ then 1 else 0) * (if q₂ then 1 else 0)) := by
        intro p₁ p₂ q₁ q₂ _ _ _ _ c
        by_cases h1 : p₁ <;> by_cases h2 : p₂ <;> by_cases h3 : q₁ <;> by_cases h4 : q₂ <;>
          simp [h1, h2, h3, h4]
      simp only [progTen, eval_comp, eval_traceRight, eval_reindex, eval_tensor, eval_appendZero,
        CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
        CPTPChannel.partialTraceRight_toLinearMap, CPTPChannel.reindex_toLinearMap_apply,
        CPTPChannel.tensor_eq, CPTPChannel.onRight_toLinearMap_apply,
        CPTPChannel.onLeft_toLinearMap_apply, CPTPChannel.appendAncilla_toLinearMap,
        partialTraceRight_apply, kroneckerMap_apply, zeroState_eq, basisState_mat_apply,
        Equiv.symm_symm, splitBitsEquiv_symm_apply]
      rw [← Equiv.sum_comp (splitBitsEquiv pP.env pQ.env).symm, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      let fQ (i i' : Fin (m₂ + pQ.anc) → Bool) : ℂ :=
        (if (splitBitsEquiv m₂ pQ.anc i).2 = fun _ => false then 1 else 0) *
          (if (splitBitsEquiv m₂ pQ.anc i').2 = fun _ => false then 1 else 0)
      let fP (i i' : Fin (m₂ + pQ.anc) → Bool) :
          Matrix (Fin (m₁ + pP.anc) → Bool) (Fin (m₁ + pP.anc) → Bool) ℂ :=
        Matrix.of fun j j' =>
          M (appendBits (splitBitsEquiv m₁ pP.anc j).1 (splitBitsEquiv m₂ pQ.anc i).1)
            (appendBits (splitBitsEquiv m₁ pP.anc j').1 (splitBitsEquiv m₂ pQ.anc i').1) *
          ((if (splitBitsEquiv m₁ pP.anc j).2 = fun _ => false then (1 : ℂ) else 0) *
           (if (splitBitsEquiv m₁ pP.anc j').2 = fun _ => false then 1 else 0))
      have hinner : ∀ t₂ : Fin pQ.env → Bool,
          ∑ t₁ : Fin pP.env → Bool,
            pQ.prog.eval.toLinearMap
              (Matrix.of fun i i' =>
                pP.prog.eval.toLinearMap (fQ i i' • fP i i')
                  (appendBits (splitBitsEquiv n₁ n₂ a).1 t₁)
                  (appendBits (splitBitsEquiv n₁ n₂ b).1 t₁))
              (appendBits (splitBitsEquiv n₁ n₂ a).2 t₂)
              (appendBits (splitBitsEquiv n₁ n₂ b).2 t₂) =
          pQ.prog.eval.toLinearMap
            (Matrix.of fun i i' =>
              (∑ t₁ : Fin pP.env → Bool,
                pP.prog.eval.toLinearMap (fP i i')
                  (appendBits (splitBitsEquiv n₁ n₂ a).1 t₁)
                  (appendBits (splitBitsEquiv n₁ n₂ b).1 t₁)) * fQ i i')
            (appendBits (splitBitsEquiv n₁ n₂ a).2 t₂)
            (appendBits (splitBitsEquiv n₁ n₂ b).2 t₂) := by
        intro t₂
        rw [← Matrix.sum_apply, ← map_sum]
        refine congrArg (fun N => pQ.prog.eval.toLinearMap N _ _) ?_
        ext i i'
        simp only [Matrix.sum_apply, Matrix.of_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t₁ _ => mul_comm _ _
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      simp_rw [hRHS]
      simp only [Matrix.of_apply]
      rw [← hinner t₂]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [splitBitsEquiv_symm_apply, splitBitsEquiv_interleave_out a t₁ t₂,
        splitBitsEquiv_interleave_out b t₁ t₂]
      refine congrArg (fun N => pQ.prog.eval.toLinearMap N _ _) ?_
      ext i i'
      refine congrArg (fun N => pP.prog.eval.toLinearMap N _ _) ?_
      ext j j'
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, fP, fQ, eIn,
        splitBitsEquiv_interleave_in_fst, splitBitsEquiv_interleave_in_snd_iff]
      rw [mul_comm (fQ i i')]
      exact hite _ _ _ _ _
    { anc := pP.anc + pQ.anc
      env := pP.env + pQ.env
      hdim := hdim
      prog := progTen
      unitary := Uten
      eval_prog := hUten_eval
      eval_purify := hpurify
      anc_le := by
        simp only [cost_tensor]; have := pP.anc_le; have := pQ.anc_le; omega
      cost_le := by
        simp only [progTen, cost_comp, cost_reindex, cost_tensor]
        have hdP := pP.hdim
        have hdQ := pQ.hdim
        have hrew : n₁ + pP.env + (n₂ + pQ.env) = m₁ + m₂ + (pP.anc + pQ.anc) := by omega
        rw [hrew]
        exact cost_tensor_arith pP.anc_le pQ.anc_le pP.cost_le pQ.cost_le
          (fun h => by by_contra h'; exact hP0 ⟨h, by omega⟩)
          (fun h => by by_contra h'; exact hQ0 ⟨h, by omega⟩) hboth }

/-- Constructive Stinespring / deferred-measurement purification of any `QProg m n` with
polynomially bounded ancilla width and gate cost. -/
noncomputable def purify : {m n : ℕ} → (P : QProg m n) → Purification P
  | m, _, .id _ => purifyZero (QProg.id m) (by simp)
  | m, _, .gate g wires =>
    { anc := 0, env := 0, hdim := rfl, prog := QProg.gate g wires
      unitary := PlacedGate.matrix ⟨_, g.toGate, wires⟩
      eval_prog := by rw [bitEquiv_finCongr_refl, reindex_refl, CPTPChannel.id_comp, eval_gate]
      eval_purify := by simp [eval_comp, eval_appendZero_zero, eval_traceRight_zero]
      anc_le := by simp, cost_le := by simp }
  | m, n, .reindex e =>
    if hm : m = 0 then
      purifyZero (QProg.reindex e) (by simp [hm])
    else
      have hmn : m = n := by simpa using Fintype.card_congr e
      { anc := 0, env := 0, hdim := by omega, prog := QProg.reindex e
        unitary := equivUnitary (bitEquiv (e.trans (finCongr hmn.symm)))
        eval_prog := by
          rw [eval_reindex, ofUnitary_equivUnitary, reindex_comp_reindex]
          congr 1; ext x i
          simp only [Equiv.trans_apply, bitEquiv_apply, Equiv.symm_trans_apply, finCongr_symm,
            finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
        eval_purify := by simp [eval_comp, eval_appendZero_zero, eval_traceRight_zero]
        anc_le := by simp, cost_le := by simp }
  | m, _, .appendZero _ a =>
    { anc := a, env := 0, hdim := rfl, prog := QProg.id (m + a), unitary := 1
      eval_prog := by
        rw [bitEquiv_finCongr_refl, reindex_refl, ofUnitary_one, CPTPChannel.id_comp]
        exact eval_id (m + a)
      eval_purify := by simp [eval_comp, eval_id, eval_traceRight_zero]
      anc_le := by simp, cost_le := by simp }
  | _, n, .traceRight _ b =>
    { anc := 0, env := b, hdim := rfl, prog := QProg.id (n + b), unitary := 1
      eval_prog := by
        rw [bitEquiv_finCongr_refl, reindex_refl, ofUnitary_one, CPTPChannel.id_comp]
        exact eval_id (n + b)
      eval_purify := by simp [eval_comp, eval_id, eval_appendZero_zero]
      anc_le := by simp, cost_le := by simp }
  | n, _, .dephase _ => purifyDephase n
  | _, _, .comp P Q => purifyComp P Q (purify P) (purify Q)
  | _, _, .tensor P Q => purifyTensor P Q (purify P) (purify Q)

end QProg

end

end Papers.arxiv_2605_27647
