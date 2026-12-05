module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38668.BlockNoise

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Shared-Matrix Public-Key Hybrid (`arXiv:2609.38668v1`, Lemma 8.2)

Formalizes Section 8, Lemma 8.2 (`\label{lem:hybrid}`) of Andrea Rondelli, *"Z-Sigil: A Public-Key
Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys"*
(`arXiv:2609.38668v1`): the honest public-key distribution `(A, (A s_t + e_t)_{t < T})` and the
uniform public-key distribution `(A, (z_t)_{t < T})` with shared matrix `A` differ in acceptance
probability by at most `T * ε₁`, proved via explicit straight-line `(k, k)`-Module-LWE step and
uniform-index distinguishers.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2609.38668»`.

* `PublicKey`, `pkRealPMF`, `pkUniformPMF`, `pkUniformPMF_eq_uniformPMF`, `pkSingleVecPMF`,
  `pkRealPMF_eq_bind_finPiPMF`:
  honest and uniform public-key distributions and conditional per-fibre factorisation given `A`.
* `pkHybridPMF`, `pkHybridPMF_zero`, `pkHybridPMF_last`, `pkHybridStepDist`, `pkHybridAvgDist`,
  `mlweRealPMF_bind_pkHybridStepDist`, `mlweUniformPMF_bind_pkHybridStepDist`:
  hybrid public-key sequence (`0 ≤ j ≤ T`) and explicit straight-line Module-LWE distinguishers.
* `shared_matrix_hybrid_sum`, `shared_matrix_hybrid_avg`, `shared_matrix_hybrid`,
  `shared_matrix_hybrid_of_avg`:
  concrete `T`-step sum bound, exact uniform-index average identity, and family-supremum `T * ε₁`
  bounds (`\label{lem:hybrid}`).

## Source correspondence

* Section 8, Lemma 8.2 (`\label{lem:hybrid}`, lines 753–760): `PublicKey`, `pkRealPMF`,
  `pkUniformPMF`, `pkHybridPMF`, `pkHybridStepDist`, `pkHybridAvgDist`,
  `shared_matrix_hybrid_sum`, `shared_matrix_hybrid_avg`, `shared_matrix_hybrid`,
  `shared_matrix_hybrid_of_avg`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2609_38668

/-! ### Internal PMF and telescoping combinators -/

section InternalCombinators

private lemma pmf_bind_comm {α β γ : Type*} (P : PMF α) (Q : PMF β) (f : α → β → PMF γ) :
    (P.bind fun a ↦ Q.bind fun b ↦ f a b) = Q.bind fun b ↦ P.bind fun a ↦ f a b := by
  ext c
  simp only [PMF.bind_apply]
  have hmul : ∀ a, P a * (∑' b, Q b * f a b c) = ∑' b, P a * (Q b * f a b c) :=
    fun a ↦ ENNReal.tsum_mul_left.symm
  simp_rw [hmul]
  rw [tsum_comm]
  refine tsum_congr fun b ↦ (ENNReal.tsum_mul_left.symm.trans (tsum_congr fun a ↦ ?_)).symm
  rw [← mul_assoc, mul_comm (Q b) (P a), mul_assoc]

private lemma bind_finPiPMF_update_pure {α : Type*} {m : ℕ} (p : Fin m → PMF α) (j : Fin m)
    (Q : PMF α) :
    (Q.bind fun y ↦ finPiPMF (Function.update p j (PMF.pure y))) =
      finPiPMF (Function.update p j Q) := by
  classical
  ext b
  rw [PMF.bind_apply, finPiPMF_apply]
  have hterm : ∀ y : α, Q y * finPiPMF (Function.update p j (PMF.pure y)) b =
      if y = b j then Q (b j) * ∏ t ∈ Finset.univ.erase j, p t (b t) else 0 := fun y ↦ by
    rw [finPiPMF_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      Function.update_self, PMF.pure_apply]
    have hrest : (∏ t ∈ Finset.univ.erase j, Function.update p j (PMF.pure y) t (b t)) =
        ∏ t ∈ Finset.univ.erase j, p t (b t) :=
      Finset.prod_congr rfl fun t ht ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
    rw [hrest]
    by_cases hy : b j = y
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  simp_rw [hterm, tsum_ite_eq]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun t ht ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]

private lemma finPiPMF_zero_eq {α : Type*} (p : Fin 0 → PMF α) :
    finPiPMF p = PMF.pure finZeroElim := by
  ext f
  rw [finPiPMF_apply, Fin.prod_univ_zero, PMF.pure_apply, ite_eq_left (Subsingleton.elim _ _)]

private lemma finPiPMF_succ_eq {α : Type*} {m : ℕ} (p : Fin (m + 1) → PMF α) :
    finPiPMF p = (p 0).bind fun x ↦ (finPiPMF fun i ↦ p i.succ).map (Fin.cons x) := by
  classical
  ext f
  rw [finPiPMF_apply, Fin.prod_univ_succ, PMF.bind_apply]
  have hpt (x : α) : p 0 x * ((finPiPMF fun i ↦ p i.succ).map (Fin.cons x)) f =
      if x = f 0 then p 0 (f 0) * ∏ i : Fin m, p i.succ (f i.succ) else 0 := by
    rw [PMF.map_apply]
    split_ifs with hx
    · subst hx; congr 1
      refine (tsum_eq_single (Fin.tail f) fun g hg ↦ ?_).trans (by rw [finPiPMF_apply]; simp; rfl)
      simp [show f ≠ Fin.cons (f 0) g from fun h ↦
        hg (by ext i; simpa [Fin.tail] using (congrFun h i.succ).symm)]
    · refine mul_eq_zero_of_right _ ((tsum_congr fun a ↦ ?_).trans tsum_zero)
      simp [show f ≠ Fin.cons x a from fun h ↦ hx (by simpa using (congrFun h 0).symm)]
  simp_rw [hpt]
  rw [tsum_ite_eq]

private lemma finPiPMF_bind_map {α β γ : Type*} :
    ∀ {m : ℕ} (p : Fin m → PMF α) (q : Fin m → PMF β) (φ : Fin m → α → β → γ),
      ((finPiPMF p).bind fun f ↦ (finPiPMF q).map fun g i ↦ φ i (f i) (g i)) =
        finPiPMF fun i ↦ (p i).bind fun a ↦ (q i).map (φ i a)
  | 0, p, q, φ => by
    rw [finPiPMF_zero_eq, finPiPMF_zero_eq, finPiPMF_zero_eq]
    simp only [PMF.pure_bind, PMF.pure_map]
    exact congrArg PMF.pure (funext fun i ↦ Fin.elim0 i)
  | m + 1, p, q, φ => by
    rw [finPiPMF_succ_eq p, finPiPMF_succ_eq q,
      finPiPMF_succ_eq (fun i ↦ (p i).bind fun a ↦ (q i).map (φ i a))]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind (p 0)) (funext fun x ↦ ?_)
    rw [pmf_bind_comm]
    refine congrArg (PMF.bind (q 0)) (funext fun y ↦ ?_)
    have ih := finPiPMF_bind_map (fun i ↦ p i.succ) (fun i ↦ q i.succ) (fun i ↦ φ i.succ)
    have hmap := congrArg (PMF.map (@Fin.cons m (fun _ ↦ γ) (φ 0 x y))) ih
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hmap
    refine Eq.trans ?_ hmap
    refine congrArg (PMF.bind _) (funext fun f' ↦ congrArg (PMF.map · _) (funext fun g' ↦ ?_))
    exact funext (Fin.cases rfl fun _ ↦ rfl)

private lemma sum_fin_sub {M : ℕ} (f : ℕ → ℝ) :
    (∑ j : Fin M, (f j.val - f (j.val + 1))) = f 0 - f M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; ring

private lemma keyGenPMF_eq (q n k T η : ℕ) [NeZero q] [NeZero n] :
    keyGenPMF q n k T η =
      let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      (uniformPMF (Matrix (Fin k) (Fin k) (NegacyclicRing q n))).bind fun A ↦
        (finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).bind fun s ↦
          (finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).map fun e ↦
            (A, fun t ↦ A *ᵥ redModqVec q n (s t) + redModqVec q n (e t), s, e) := rfl

end InternalCombinators

/-! ### Lemma 8.2: Shared-matrix public-key hybrid (`\label{lem:hybrid}`) -/

section SharedMatrixHybrid

/-- Public-key carrier `(A, b) ∈ R_q^{k × k} × (R_q^k)^T` of Z-Sigil (Section 4.1, Lemma 8.2). -/
abbrev PublicKey (q n k T : ℕ) : Type :=
  Matrix (Fin k) (Fin k) (NegacyclicRing q n) × (Fin T → Fin k → NegacyclicRing q n)

/-- Honest public-key distribution `(A, (A s_t + e_t)_{t < T})` marginalized from `keyGenPMF`
(Lemma 8.2, `\label{lem:hybrid}`). -/
def pkRealPMF (q n k T η : ℕ) [NeZero q] [NeZero n] : PMF (PublicKey q n k T) :=
  (keyGenPMF q n k T η).map fun x ↦ (x.1, x.2.1)

/-- Definitional expansion of `pkRealPMF`. -/
theorem pkRealPMF_def (q n k T η : ℕ) [NeZero q] [NeZero n] :
    pkRealPMF q n k T η = (keyGenPMF q n k T η).map fun x ↦ (x.1, x.2.1) := by rfl

/-- Uniform public-key distribution `(A, (z_t)_{t < T})` with independent uniform `A` and `z_t`
(Lemma 8.2, `\label{lem:hybrid}`). -/
def pkUniformPMF (q n k T : ℕ) [NeZero q] [NeZero n] : PMF (PublicKey q n k T) :=
  (uniformPMF (Matrix (Fin k) (Fin k) (NegacyclicRing q n))).bind fun A ↦
    (finPiPMF fun _ : Fin T ↦ uniformPMF (Fin k → NegacyclicRing q n)).map fun z ↦ (A, z)

/-- Definitional expansion of `pkUniformPMF`. -/
theorem pkUniformPMF_def (q n k T : ℕ) [NeZero q] [NeZero n] :
    pkUniformPMF q n k T =
      (uniformPMF (Matrix (Fin k) (Fin k) (NegacyclicRing q n))).bind fun A ↦
        (finPiPMF fun _ : Fin T ↦ uniformPMF (Fin k → NegacyclicRing q n)).map fun z ↦ (A, z) := by
  rfl

/-- `pkUniformPMF q n k T` equals `uniformPMF (PublicKey q n k T)`. -/
theorem pkUniformPMF_eq_uniformPMF (q n k T : ℕ) [NeZero q] [NeZero n] :
    pkUniformPMF q n k T = uniformPMF (PublicKey q n k T) := by
  rw [pkUniformPMF_def, finPiPMF_uniformPMF, uniformPMF_bind_map_prod]

/-- Single public-fibre vector distribution `A s_t + e_t` for a fixed public matrix `A`. -/
def pkSingleVecPMF (q n k η : ℕ) [NeZero n]
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) : PMF (Fin k → NegacyclicRing q n) :=
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  (cbdVecPMF n k η hn).bind fun s ↦
    (cbdVecPMF n k η hn).map fun e ↦ A *ᵥ redModqVec q n s + redModqVec q n e

/-- Definitional expansion of `pkSingleVecPMF`. -/
theorem pkSingleVecPMF_def (q n k η : ℕ) [NeZero n]
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) :
    pkSingleVecPMF q n k η A =
      let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      (cbdVecPMF n k η hn).bind fun s ↦
        (cbdVecPMF n k η hn).map fun e ↦ A *ᵥ redModqVec q n s + redModqVec q n e := by rfl

/-- `pkRealPMF` equals sampling uniform `A` followed by `T` conditionally independent vectors
`A s_t + e_t`. -/
theorem pkRealPMF_eq_bind_finPiPMF (q n k T η : ℕ) [NeZero q] [NeZero n] :
    pkRealPMF q n k T η =
      (uniformPMF (Matrix (Fin k) (Fin k) (NegacyclicRing q n))).bind fun A ↦
        (finPiPMF fun _ : Fin T ↦ pkSingleVecPMF q n k η A).map fun b ↦ (A, b) := by
  rw [pkRealPMF_def, keyGenPMF_eq, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun A ↦ ?_)
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have h1 := finPiPMF_bind_map (fun _ : Fin T ↦ cbdVecPMF n k η hn)
    (fun _ : Fin T ↦ cbdVecPMF n k η hn)
    (fun _ s e ↦ A *ᵥ redModqVec q n s + redModqVec q n e)
  have h2 := congrArg (PMF.map (fun b ↦ (A, b))) h1
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pkSingleVecPMF_def] at h2 ⊢
  exact h2

/-- `j`-th public-key hybrid distribution (`0 ≤ j ≤ T`): uniform `A`, first `j` vectors uniform,
and remaining vectors `A s_t + e_t` (Lemma 8.2 proof, line 757). -/
def pkHybridPMF (q n k T η j : ℕ) [NeZero q] [NeZero n] : PMF (PublicKey q n k T) :=
  (uniformPMF (Matrix (Fin k) (Fin k) (NegacyclicRing q n))).bind fun A ↦
    (finPiPMF fun t : Fin T ↦
      if t.val < j then uniformPMF (Fin k → NegacyclicRing q n)
      else pkSingleVecPMF q n k η A).map fun b ↦ (A, b)

/-- Definitional expansion of `pkHybridPMF`. -/
theorem pkHybridPMF_def (q n k T η j : ℕ) [NeZero q] [NeZero n] :
    pkHybridPMF q n k T η j =
      (uniformPMF (Matrix (Fin k) (Fin k) (NegacyclicRing q n))).bind fun A ↦
        (finPiPMF fun t : Fin T ↦
          if t.val < j then uniformPMF (Fin k → NegacyclicRing q n)
          else pkSingleVecPMF q n k η A).map fun b ↦ (A, b) := by rfl

/-- At `j = 0`, `pkHybridPMF` equals `pkRealPMF`. -/
@[simp] theorem pkHybridPMF_zero (q n k T η : ℕ) [NeZero q] [NeZero n] :
    pkHybridPMF q n k T η 0 = pkRealPMF q n k T η := by
  rw [pkHybridPMF_def, pkRealPMF_eq_bind_finPiPMF]
  simp only [Nat.not_lt_zero, ↓reduceIte]

/-- At `j = T`, `pkHybridPMF` equals `pkUniformPMF`. -/
@[simp] theorem pkHybridPMF_last (q n k T η : ℕ) [NeZero q] [NeZero n] :
    pkHybridPMF q n k T η T = pkUniformPMF q n k T := by
  rw [pkHybridPMF_def, pkUniformPMF_def]
  refine congrArg (PMF.bind _) (funext fun A ↦ ?_)
  have hcond : (fun t : Fin T ↦
      if t.val < T then uniformPMF (Fin k → NegacyclicRing q n)
      else pkSingleVecPMF q n k η A) =
      fun _ : Fin T ↦ uniformPMF (Fin k → NegacyclicRing q n) :=
    funext fun t ↦ ite_eq_left t.isLt
  rw [hcond]

/-- Straight-line `(k, k)`-Module-LWE distinguisher bridging `pkHybridPMF ... j` and
`pkHybridPMF ... (j + 1)` by planting the challenge `(M, y)` at index `j` (Lemma 8.2 proof). -/
def pkHybridStepDist (q n k T η : ℕ) [NeZero q] [NeZero n]
    (D : PublicKey q n k T → PMF Bool) (j : Fin T) (s : MlweSample q n k k) : PMF Bool :=
  (finPiPMF (Function.update
    (fun t : Fin T ↦
      if t.val < j.val then uniformPMF (Fin k → NegacyclicRing q n)
      else pkSingleVecPMF q n k η s.1)
    j (PMF.pure s.2))).bind fun b ↦ D (s.1, b)

/-- Definitional expansion of `pkHybridStepDist`. -/
theorem pkHybridStepDist_def (q n k T η : ℕ) [NeZero q] [NeZero n]
    (D : PublicKey q n k T → PMF Bool) (j : Fin T) (s : MlweSample q n k k) :
    pkHybridStepDist q n k T η D j s =
      (finPiPMF (Function.update
        (fun t : Fin T ↦
          if t.val < j.val then uniformPMF (Fin k → NegacyclicRing q n)
          else pkSingleVecPMF q n k η s.1)
        j (PMF.pure s.2))).bind fun b ↦ D (s.1, b) := by rfl

/-- Uniform-index average `(k, k)`-Module-LWE distinguisher sampling `J ← uniformPMF (Fin T)` and
running `pkHybridStepDist D J` (Lemma 8.2). -/
def pkHybridAvgDist (q n k T η : ℕ) [NeZero q] [NeZero n] [NeZero T]
    (D : PublicKey q n k T → PMF Bool) (s : MlweSample q n k k) : PMF Bool :=
  (uniformPMF (Fin T)).bind fun j ↦ pkHybridStepDist q n k T η D j s

/-- Definitional expansion of `pkHybridAvgDist`. -/
theorem pkHybridAvgDist_def (q n k T η : ℕ) [NeZero q] [NeZero n] [NeZero T]
    (D : PublicKey q n k T → PMF Bool) (s : MlweSample q n k k) :
    pkHybridAvgDist q n k T η D s =
      (uniformPMF (Fin T)).bind fun j ↦ pkHybridStepDist q n k T η D j s := by rfl

/-- On real `(k, k)`-Module-LWE challenges, `pkHybridStepDist D j` simulates `pkHybridPMF ... j`. -/
theorem mlweRealPMF_bind_pkHybridStepDist (q n k T η : ℕ) [NeZero q] [NeZero n]
    (D : PublicKey q n k T → PMF Bool) (j : Fin T) :
    (mlweRealPMF q n k k η).bind (pkHybridStepDist q n k T η D j) =
      (pkHybridPMF q n k T η j.val).bind D := by
  rw [mlweRealPMF_def, pkHybridPMF_def]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun M ↦ ?_)
  have hreal : ((cbdVecPMF n k η (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))).bind fun r ↦
      (cbdVecPMF n k η (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))).bind fun h ↦
        pkHybridStepDist q n k T η D j (M, M *ᵥ redModqVec q n r + redModqVec q n h)) =
      ((pkSingleVecPMF q n k η M).bind fun y ↦ pkHybridStepDist q n k T η D j (M, y)) := by
    simp only [pkSingleVecPMF_def, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [hreal]
  simp only [pkHybridStepDist_def, ← PMF.bind_bind, bind_finPiPMF_update_pure]
  have hupd : Function.update
      (fun t : Fin T ↦
        if t.val < j.val then uniformPMF (Fin k → NegacyclicRing q n)
        else pkSingleVecPMF q n k η M)
      j (pkSingleVecPMF q n k η M) =
      fun t : Fin T ↦
        if t.val < j.val then uniformPMF (Fin k → NegacyclicRing q n)
        else pkSingleVecPMF q n k η M := by
    ext t
    by_cases htj : t = j
    · subst htj; simp
    · rw [Function.update_of_ne htj]
  rw [hupd]

/-- On uniform `(k, k)`-Module-LWE challenges, `pkHybridStepDist D j` simulates
`pkHybridPMF ... (j + 1)`. -/
theorem mlweUniformPMF_bind_pkHybridStepDist (q n k T η : ℕ) [NeZero q] [NeZero n]
    (D : PublicKey q n k T → PMF Bool) (j : Fin T) :
    (mlweUniformPMF q n k k).bind (pkHybridStepDist q n k T η D j) =
      (pkHybridPMF q n k T η (j.val + 1)).bind D := by
  rw [mlweUniformPMF_def, pkHybridPMF_def]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun M ↦ ?_)
  simp only [pkHybridStepDist_def, ← PMF.bind_bind, bind_finPiPMF_update_pure]
  have hupd : Function.update
      (fun t : Fin T ↦
        if t.val < j.val then uniformPMF (Fin k → NegacyclicRing q n)
        else pkSingleVecPMF q n k η M)
      j (uniformPMF (Fin k → NegacyclicRing q n)) =
      fun t : Fin T ↦
        if t.val < j.val + 1 then uniformPMF (Fin k → NegacyclicRing q n)
        else pkSingleVecPMF q n k η M := by
    ext t
    by_cases htj : t = j
    · subst htj; simp
    · rw [Function.update_of_ne htj]
      have hne : t.val ≠ j.val := fun h ↦ htj (Fin.ext h)
      have hiff : (t.val < j.val) ↔ (t.val < j.val + 1) := by omega
      simp [hiff]
  rw [hupd]

/-- Unconditional concrete Lemma 8.2 sum bound (`\label{lem:hybrid}`): public-key distinguishing
advantage is at most the sum of the `T` explicit step-distinguisher advantages, valid for all
`T : ℕ` (including `T = 0`). -/
theorem shared_matrix_hybrid_sum (q n k T η : ℕ) [NeZero q] [NeZero n]
    (D : PublicKey q n k T → PMF Bool) :
    pmfDistAdv (pkRealPMF q n k T η) (pkUniformPMF q n k T) D ≤
      ∑ j : Fin T, mlweDistAdv q n k k η (pkHybridStepDist q n k T η D j) := by
  rw [pmfDistAdv_def, ← pkHybridPMF_zero q n k T η, ← pkHybridPMF_last q n k T η,
    ← sum_fin_sub (fun i ↦ pmfAcceptProb ((pkHybridPMF q n k T η i).bind D))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [mlweDistAdv_def, pmfDistAdv_def, mlweRealPMF_bind_pkHybridStepDist,
    mlweUniformPMF_bind_pkHybridStepDist]

/-- Exact telescoping equality for `pkHybridAvgDist` (`[NeZero T]`): public-key distinguishing
advantage equals `T` times the advantage of the uniform-index distinguisher `pkHybridAvgDist`. -/
theorem shared_matrix_hybrid_avg (q n k T η : ℕ) [NeZero q] [NeZero n] [NeZero T]
    (D : PublicKey q n k T → PMF Bool) :
    pmfDistAdv (pkRealPMF q n k T η) (pkUniformPMF q n k T) D =
      (T : ℝ) * mlweDistAdv q n k k η (pkHybridAvgDist q n k T η D) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have hreal : pmfAcceptProb ((mlweRealPMF q n k k η).bind (pkHybridAvgDist q n k T η D)) =
      (T : ℝ)⁻¹ * ∑ j : Fin T, pmfAcceptProb ((pkHybridPMF q n k T η j.val).bind D) := by
    have hswap : (mlweRealPMF q n k k η).bind (pkHybridAvgDist q n k T η D) =
        (uniformPMF (Fin T)).bind fun j ↦
          (mlweRealPMF q n k k η).bind (pkHybridStepDist q n k T η D j) :=
      pmf_bind_comm _ _ _
    rw [hswap, pmfAcceptProb_uniformPMF_bind, Fintype.card_fin]
    simp_rw [mlweRealPMF_bind_pkHybridStepDist]
  have hunif : pmfAcceptProb ((mlweUniformPMF q n k k).bind (pkHybridAvgDist q n k T η D)) =
      (T : ℝ)⁻¹ * ∑ j : Fin T, pmfAcceptProb ((pkHybridPMF q n k T η (j.val + 1)).bind D) := by
    have hswap : (mlweUniformPMF q n k k).bind (pkHybridAvgDist q n k T η D) =
        (uniformPMF (Fin T)).bind fun j ↦
          (mlweUniformPMF q n k k).bind (pkHybridStepDist q n k T η D j) :=
      pmf_bind_comm _ _ _
    rw [hswap, pmfAcceptProb_uniformPMF_bind, Fintype.card_fin]
    simp_rw [mlweUniformPMF_bind_pkHybridStepDist]
  rw [mlweDistAdv_def, pmfDistAdv_def, pmfDistAdv_def, hreal, hunif, ← mul_sub,
    ← Finset.sum_sub_distrib,
    sum_fin_sub (fun i ↦ pmfAcceptProb ((pkHybridPMF q n k T η i).bind D)),
    pkHybridPMF_zero, pkHybridPMF_last, abs_mul, abs_of_pos (inv_pos.mpr hTpos),
    ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hTpos), one_mul]

/-- **Lemma 8.2 (Shared-matrix hybrid, `\label{lem:hybrid}`)**: for any distinguisher family `𝒟₁`
containing the `T` hybrid step distinguishers `pkHybridStepDist ... D j`, the real and uniform
public-key distributions differ in acceptance probability by at most `T * ε₁`. -/
theorem shared_matrix_hybrid (q n k T η : ℕ) [NeZero q] [NeZero n]
    (D : PublicKey q n k T → PMF Bool)
    {𝒟₁ : Set (MlweSample q n k k → PMF Bool)}
    (h𝒟₁ : ∀ j : Fin T, pkHybridStepDist q n k T η D j ∈ 𝒟₁) :
    pmfDistAdv (pkRealPMF q n k T η) (pkUniformPMF q n k T) D ≤
      (T : ℝ) * mlweAdv q n k k η 𝒟₁ :=
  (shared_matrix_hybrid_sum q n k T η D).trans <|
    (Finset.sum_le_sum fun j _ ↦ mlweDistAdv_le_mlweAdv q n k k η (h𝒟₁ j)).trans <| by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- Average-distinguisher variant of Lemma 8.2 (`\label{lem:hybrid}`): if
`pkHybridAvgDist ... D ∈ 𝒟₁` (`T ≠ 0`), then public-key distinguishing advantage is at most
`T * ε₁`. -/
theorem shared_matrix_hybrid_of_avg (q n k T η : ℕ) [NeZero q] [NeZero n] [NeZero T]
    (D : PublicKey q n k T → PMF Bool)
    {𝒟₁ : Set (MlweSample q n k k → PMF Bool)}
    (h𝒟₁ : pkHybridAvgDist q n k T η D ∈ 𝒟₁) :
    pmfDistAdv (pkRealPMF q n k T η) (pkUniformPMF q n k T) D ≤
      (T : ℝ) * mlweAdv q n k k η 𝒟₁ := by
  rw [shared_matrix_hybrid_avg q n k T η D]
  exact mul_le_mul_of_nonneg_left (mlweDistAdv_le_mlweAdv q n k k η h𝒟₁) (Nat.cast_nonneg T)

end SharedMatrixHybrid

end Papers.arxiv_2609_38668
