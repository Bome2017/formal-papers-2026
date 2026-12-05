module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ma\l{}gorzata Nowak-K\k{e}pczyk, "Stack
   Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras",
   arXiv:2605.01387 (v4), https://arxiv.org/abs/2605.01387v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2605_01387/README.md.
-/

public import Papers.arxiv_2605_01387.BalancedSystem

import Mathlib.Tactic.FinCases

/-!
# The Balanced Branch: Two-Variable Block Extension and Equational API

Formalizes Section 4.3.3 (`\label{subsubsec:transverse-extension}` and
`\label{prop:certified-extension}`) of Ma\l{}gorzata Nowak-K\k{e}pczyk's preprint
*Stack Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras*
(`arXiv:2605.01387v4`, `Stack_simplified.tex`, lines 1562--1672):

1. Two-variable block extension `extendBalancedSystem` advancing `(k, b)` to `(k + 2, b + 2k + 2)`.
2. Rigidity of the enlarged system (`certified_extension`).
3. Public block-coordinate embeddings `extVOld`, `extVP`, `extVQ`, `extWOld`, `extWPV`, `extWQV`,
   `extWP2`, `extWQ2`, multiplication actions, and `C^+` block identities.
-/

public section

namespace Papers.arxiv_2605_01387

open _root_.Matrix
open scoped Matrix

/-! ### 1. Two-Variable Block Extension -/

/-- Block index type for `V^+ = V ⊕ K p ⊕ K q` (and `Z^+ = Z ⊕ K α ⊕ K β`). -/
private inductive IdxV (k : ℕ) : Type
  | old (i : Fin k)
  | p
  | q
  deriving DecidableEq

/-- Block index type for `W^+ = W ⊕ pV ⊕ qV ⊕ K p² ⊕ K q²`. -/
private inductive IdxW (b k : ℕ) : Type
  | old (i : Fin b)
  | pv (i : Fin k)
  | qv (i : Fin k)
  | p2
  | q2
  deriving DecidableEq

private def idxVEquiv (k : ℕ) : IdxV k ≃ Fin (k + 2) where
  toFun
    | .old i => ⟨i.1, by omega⟩
    | .p => ⟨k, by omega⟩
    | .q => ⟨k + 1, by omega⟩
  invFun j :=
    if h : j.1 < k then .old ⟨j.1, h⟩ else if j.1 = k then .p else .q
  left_inv x := by cases x with
    | old i => simp [i.isLt]
    | p => simp
    | q => simp
  right_inv j := by
    by_cases h1 : j.1 < k
    · simp [h1]
    · by_cases h2 : j.1 = k
      · simp [h2, Fin.ext_iff]
      · have h3 : j.1 = k + 1 := by omega
        simp [h3, Fin.ext_iff]

private def idxWEquiv (b k : ℕ) : IdxW b k ≃ Fin (b + 2 * k + 2) where
  toFun
    | .old i => ⟨i.1, by omega⟩
    | .pv i => ⟨b + i.1, by omega⟩
    | .qv i => ⟨b + k + i.1, by omega⟩
    | .p2 => ⟨b + 2 * k, by omega⟩
    | .q2 => ⟨b + 2 * k + 1, by omega⟩
  invFun j :=
    if h1 : j.1 < b then .old ⟨j.1, h1⟩
    else if h2 : j.1 < b + k then .pv ⟨j.1 - b, by omega⟩
    else if h3 : j.1 < b + 2 * k then .qv ⟨j.1 - (b + k), by omega⟩
    else if j.1 = b + 2 * k then .p2 else .q2
  left_inv x := by
    cases x with
    | old i => simp [i.isLt]
    | pv i => simp [show ¬ b + i.1 < b by omega, show b + i.1 < b + k by omega]
    | qv i =>
      simp [show ¬ b + k + i.1 < b by omega, show ¬ b + k + i.1 < b + k by omega,
        show b + k + i.1 < b + 2 * k by omega]
    | p2 => simp [show ¬ b + 2 * k < b by omega, show ¬ b + 2 * k < b + k by omega]
    | q2 =>
      simp [show ¬ b + 2 * k + 1 < b by omega, show ¬ b + 2 * k + 1 < b + k by omega,
        show ¬ b + 2 * k + 1 < b + 2 * k by omega]
  right_inv j := by
    by_cases h1 : j.1 < b
    · simp [h1]
    · by_cases h2 : j.1 < b + k
      · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff]; omega
      · by_cases h3 : j.1 < b + 2 * k
        · simp only [h1, h2, h3, ↓reduceDIte, Fin.ext_iff]; omega
        · by_cases h4 : j.1 = b + 2 * k
          · simp only [h1, h2, h3, ↓reduceDIte]; simp [h4, Fin.ext_iff]
          · have h5 : j.1 = b + 2 * k + 1 := by omega
            simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, Fin.ext_iff]; exact h5.symm

private local instance instFintypeIdxV (k : ℕ) : Fintype (IdxV k) :=
  Fintype.ofEquiv (Fin (k + 2)) (idxVEquiv k).symm

private local instance instFintypeIdxW (b k : ℕ) : Fintype (IdxW b k) :=
  Fintype.ofEquiv (Fin (b + 2 * k + 2)) (idxWEquiv b k).symm

private lemma sum_idxV {M : Type*} [AddCommMonoid M] {k : ℕ} (f : IdxV k → M) :
    ∑ u : IdxV k, f u = (∑ i : Fin k, f (.old i)) + f .p + f .q := by
  have heq : ∀ (j : Fin (k + 2)) (u : IdxV k), j.1 = (idxVEquiv k u).1 →
      (idxVEquiv k).symm j = u := fun j u h ↦ (idxVEquiv k).symm_apply_eq.mpr (Fin.ext h)
  rw [Fintype.sum_equiv (idxVEquiv k) f (fun j ↦ f ((idxVEquiv k).symm j)) (fun _ ↦ by simp),
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg f (heq _ (.old i) rfl)
    · exact congrArg f (heq _ .p rfl)
  · exact congrArg f (heq _ .q rfl)

private lemma sum_idxW {M : Type*} [AddCommMonoid M] {b k : ℕ} (f : IdxW b k → M) :
    ∑ w : IdxW b k, f w =
      (∑ i : Fin b, f (.old i)) + (∑ i : Fin k, f (.pv i)) +
        (∑ i : Fin k, f (.qv i)) + f .p2 + f .q2 := by
  let g : Fin (b + 2 * k + 2) → M := fun j ↦ f ((idxWEquiv b k).symm j)
  have heq : ∀ (j : Fin (b + 2 * k + 2)) (w : IdxW b k), j.1 = (idxWEquiv b k w).1 →
      g j = f w := fun j w h ↦ congrArg f ((idxWEquiv b k).symm_apply_eq.mpr (Fin.ext h))
  rw [Fintype.sum_equiv (idxWEquiv b k) f g (fun _ ↦ by simp [g]),
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hcast : ∀ (m n : ℕ) (h : m = n) (F : Fin m → M),
      ∑ i : Fin m, F i = ∑ i : Fin n, F (i.cast h.symm) := fun _ _ h _ ↦ by subst h; rfl
  have hsplit : ∑ i : Fin (b + 2 * k), g i.castSucc.castSucc =
      (∑ i : Fin b, f (.old i)) + (∑ i : Fin k, f (.pv i)) + (∑ i : Fin k, f (.qv i)) := by
    rw [hcast (b + 2 * k) ((b + k) + k) (by omega), Fin.sum_univ_add, Fin.sum_univ_add]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ heq _ (.old i) rfl
      · exact Finset.sum_congr rfl fun i _ ↦ heq _ (.pv i) rfl
    · exact Finset.sum_congr rfl fun i _ ↦ heq _ (.qv i) rfl
  rw [hsplit, heq (Fin.last (b + 2 * k)).castSucc .p2 rfl, heq (Fin.last (b + 2 * k + 1)) .q2 rfl]

section BlockExtension
variable {K : Type*} [Field K]

/-- Enlarged multiplication matrices `A_u^+` on `IdxV k` / `IdxW b k`
(`\eqref{Aold}`--`\eqref{Anew2}`, lines 1570--1592). -/
private def extA_idx (sys : BalancedMatrixSystem K) :
    IdxV sys.k → Matrix (IdxW sys.b sys.k) (IdxV sys.k) K
  | .old x => Matrix.of fun w v ↦ match w, v with
    | .old w', .old y => sys.A x w' y
    | .pv i, .p => if i = x then 1 else 0
    | .qv i, .q => if i = x then 1 else 0
    | _, _ => 0
  | .p => Matrix.of fun w v ↦ match w, v with
    | .pv i, .old y => if i = y then 1 else 0
    | .p2, .p => 1
    | _, _ => 0
  | .q => Matrix.of fun w v ↦ match w, v with
    | .qv i, .old y => if i = y then 1 else 0
    | .q2, .q => 1
    | _, _ => 0

/-- Enlarged dual matrices `B_u^+` on `IdxV k` / `IdxW b k`
(`\eqref{Aold}`--`\eqref{Anew2}`, lines 1573--1598). -/
private def extB_idx (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys) :
    IdxV sys.k → Matrix (IdxV sys.k) (IdxW sys.b sys.k) K
  | .old x => Matrix.of fun z w ↦ match z, w with
    | .old z', .old w' => sys.B x z' w'
    | .old z', .p2 => sys.Cmat cert.w₀ z' x
    | .old z', .q2 => sys.Cmat cert.w₀ z' x
    | .p, .qv i => sys.Gmat cert.φ x i
    | .q, .pv i => sys.Gmat cert.φ x i
    | _, _ => 0
  | .p => Matrix.of fun z w ↦ match z, w with
    | .old z', .pv i => sys.Cmat cert.w₀ z' i
    | .p, .p2 => 1
    | .q, .old w' => cert.φ (Pi.single w' 1)
    | _, _ => 0
  | .q => Matrix.of fun z w ↦ match z, w with
    | .old z', .qv i => sys.Cmat cert.w₀ z' i
    | .p, .old w' => cert.φ (Pi.single w' 1)
    | .q, .q2 => 1
    | _, _ => 0

private lemma extA_idx_symm_entry (sys : BalancedMatrixSystem K)
    (u v : IdxV sys.k) (w : IdxW sys.b sys.k) :
    extA_idx sys u w v = extA_idx sys v w u := by
  cases u with
  | old x => cases v with
    | old y => cases w with
      | old w' => simpa [extA_idx, Matrix.mulVec, dotProduct, Pi.single_apply] using
          congrFun (sys.symm x y) w'
      | pv _ | qv _ | p2 | q2 => rfl
    | p | q => cases w <;> simp [extA_idx]
  | p | q => cases v <;> cases w <;> simp [extA_idx]

private lemma phi_sum_single (sys : BalancedMatrixSystem K)
    (φ : (Fin sys.b → K) →ₗ[K] K) (v : Fin sys.b → K) :
    ∑ w : Fin sys.b, φ (Pi.single w 1) * v w = φ v := by
  have hv : v = ∑ w : Fin sys.b, v w • Pi.single w (1 : K) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma extB_mul_extA_old_old (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (x y : Fin sys.k) :
    extB_idx sys cert (.old x) * extA_idx sys (.old y) =
      extB_idx sys cert (.old y) * extA_idx sys (.old x) := by
  ext r c; simp only [Matrix.mul_apply, sum_idxW]
  cases r with
  | old z => cases c with
    | old v =>
      simp only [extA_idx, extB_idx, Matrix.of_apply, mul_zero, Finset.sum_const_zero, add_zero]
      exact congrFun (congrFun (sys.comm x y) z) v
    | p | q => simp only [extA_idx, extB_idx, Matrix.of_apply, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
  | p => cases c with
    | old _ | p => simp only [extA_idx, extB_idx, Matrix.of_apply, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
    | q =>
      simp only [extA_idx, extB_idx, Matrix.of_apply, mul_zero, Finset.sum_const_zero, add_zero,
        zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact sys.Gmat_symm cert.φ x y
  | q => cases c with
    | old _ | q => simp only [extA_idx, extB_idx, Matrix.of_apply, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
    | p =>
      simp only [extA_idx, extB_idx, Matrix.of_apply, mul_zero, Finset.sum_const_zero, add_zero,
        zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact sys.Gmat_symm cert.φ x y

private lemma extB_mul_extA_old_p (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (x : Fin sys.k) :
    extB_idx sys cert (.old x) * extA_idx sys .p =
      extB_idx sys cert .p * extA_idx sys (.old x) := by
  ext r c; simp only [Matrix.mul_apply, sum_idxW]
  cases r with
  | old z => cases c with
    | old _ | q => simp only [extA_idx, extB_idx, Matrix.of_apply, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
    | p => simp only [extA_idx, extB_idx, Matrix.of_apply, mul_zero, Finset.sum_const_zero,
        add_zero, zero_add, mul_one, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | p => cases c <;> simp only [extA_idx, extB_idx, Matrix.of_apply, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
  | q => cases c with
    | old v =>
      simp only [extA_idx, extB_idx, Matrix.of_apply, mul_zero, Finset.sum_const_zero, add_zero,
        zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, BalancedMatrixSystem.Gmat_apply] using
        (phi_sum_single sys cert.φ (sys.A x *ᵥ Pi.single v 1)).symm
    | p | q => simp only [extA_idx, extB_idx, Matrix.of_apply, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]

private lemma extB_mul_extA_old_q (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (x : Fin sys.k) :
    extB_idx sys cert (.old x) * extA_idx sys .q =
      extB_idx sys cert .q * extA_idx sys (.old x) := by
  ext r c; simp only [Matrix.mul_apply, sum_idxW]
  cases r with
  | old z => cases c with
    | old _ | p => simp only [extA_idx, extB_idx, Matrix.of_apply, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
    | q => simp only [extA_idx, extB_idx, Matrix.of_apply, mul_zero, Finset.sum_const_zero,
        add_zero, zero_add, mul_one, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | p => cases c with
    | old v =>
      simp only [extA_idx, extB_idx, Matrix.of_apply, mul_zero, Finset.sum_const_zero, add_zero,
        zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, BalancedMatrixSystem.Gmat_apply] using
        (phi_sum_single sys cert.φ (sys.A x *ᵥ Pi.single v 1)).symm
    | p | q => simp only [extA_idx, extB_idx, Matrix.of_apply, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
  | q => cases c <;> simp only [extA_idx, extB_idx, Matrix.of_apply, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]

private lemma extB_mul_extA_p_q (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) :
    extB_idx sys cert .p * extA_idx sys .q = extB_idx sys cert .q * extA_idx sys .p := by
  ext r c; simp only [Matrix.mul_apply, sum_idxW]
  cases r <;> cases c <;>
    simp only [extA_idx, extB_idx, Matrix.of_apply, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero]

private lemma extB_mul_extA_comm (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (u v : IdxV sys.k) :
    extB_idx sys cert u * extA_idx sys v = extB_idx sys cert v * extA_idx sys u := by
  cases u with
  | old x => cases v with
    | old y => exact extB_mul_extA_old_old sys cert x y
    | p => exact extB_mul_extA_old_p sys cert x
    | q => exact extB_mul_extA_old_q sys cert x
  | p => cases v with
    | old y => exact (extB_mul_extA_old_p sys cert y).symm
    | p => rfl
    | q => exact extB_mul_extA_p_q sys cert
  | q => cases v with
    | old y => exact (extB_mul_extA_old_q sys cert y).symm
    | p => exact (extB_mul_extA_p_q sys cert).symm
    | q => rfl

private lemma extA_idx_inj (sys : BalancedMatrixSystem K) :
    Function.Injective fun r : IdxV sys.k → K ↦ ∑ u, r u • extA_idx sys u := by
  intro r₁ r₂ h
  have h_old : (fun i ↦ r₁ (.old i)) = (fun i ↦ r₂ (.old i)) := sys.A_inj <| by
    ext w y
    simpa [Matrix.sum_apply, sum_idxV, extA_idx] using congrFun (congrFun h (.old w)) (.old y)
  have hp : r₁ .p = r₂ .p := by
    simpa [Matrix.sum_apply, sum_idxV, extA_idx] using congrFun (congrFun h .p2) .p
  have hq : r₁ .q = r₂ .q := by
    simpa [Matrix.sum_apply, sum_idxV, extA_idx] using congrFun (congrFun h .q2) .q
  ext u; cases u with
  | old i => exact congrFun h_old i
  | p => exact hp
  | q => exact hq

private lemma extA_idx_spanW (sys : BalancedMatrixSystem K) (w : IdxW sys.b sys.k) :
    Pi.single w (1 : K) ∈
      Submodule.span K { extA_idx sys u *ᵥ v | (u : IdxV sys.k) (v : IdxV sys.k → K) } := by
  cases w with
  | old w' =>
    let liftW : (Fin sys.b → K) →ₗ[K] (IdxW sys.b sys.k → K) :=
      { toFun := fun f x ↦ match x with | .old i => f i | _ => 0
        map_add' := fun _ _ ↦ by ext x; cases x <;> simp
        map_smul' := fun _ _ ↦ by ext x; cases x <;> simp }
    have hlift : liftW (Pi.single w' 1) = Pi.single (.old w') 1 := by
      ext x; cases x <;> simp [liftW, Pi.single_apply]
    rw [← hlift]
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span liftW (sys.spanW w'))
    rintro _ ⟨_, ⟨j, v, rfl⟩, rfl⟩
    refine ⟨.old j, fun u ↦ match u with | .old i => v i | _ => 0, ?_⟩
    ext x; cases x <;> simp [liftW, extA_idx, Matrix.mulVec, dotProduct, sum_idxV]
  | pv i => refine Submodule.subset_span ⟨.p, Pi.single (.old i) 1, by
      ext x; cases x <;> simp [extA_idx, Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  | qv i => refine Submodule.subset_span ⟨.q, Pi.single (.old i) 1, by
      ext x; cases x <;> simp [extA_idx, Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  | p2 => refine Submodule.subset_span ⟨.p, Pi.single .p 1, by
      ext x; cases x <;> simp [extA_idx, Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  | q2 => refine Submodule.subset_span ⟨.q, Pi.single .q 1, by
      ext x; cases x <;> simp [extA_idx, Matrix.mulVec, dotProduct, Pi.single_apply]⟩

private lemma extB_mul_extA_spanZ (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (z : IdxV sys.k) :
    Pi.single z (1 : K) ∈ Submodule.span K
      { (extB_idx sys cert u₁ * extA_idx sys u₂) *ᵥ v |
        (u₁ : IdxV sys.k) (u₂ : IdxV sys.k) (v : IdxV sys.k → K) } := by
  have hGne : ∃ x y : Fin sys.k, sys.Gmat cert.φ x y ≠ 0 := by
    by_contra hall; push Not at hall
    have hG0 : sys.Gmat cert.φ = 0 := by ext x y; exact hall x y
    have : Nonempty (Fin sys.k) := ⟨⟨0, sys.hk⟩⟩
    exact cert.G_nondeg.ne_zero (by rw [hG0, Matrix.det_zero])
  cases z with
  | old z' =>
    let liftZ : (Fin sys.k → K) →ₗ[K] (IdxV sys.k → K) :=
      { toFun := fun f x ↦ match x with | .old i => f i | _ => 0
        map_add' := fun _ _ ↦ by ext x; cases x <;> simp
        map_smul' := fun _ _ ↦ by ext x; cases x <;> simp }
    have hlift : liftZ (Pi.single z' 1) = Pi.single (.old z') 1 := by
      ext x; cases x <;> simp [liftZ, Pi.single_apply]
    rw [← hlift]
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span liftZ (sys.spanZ z'))
    rintro _ ⟨_, ⟨j₁, j₂, v, rfl⟩, rfl⟩
    refine ⟨.old j₁, .old j₂, fun u ↦ match u with | .old i => v i | _ => 0, ?_⟩
    ext x; cases x <;> simp [liftZ, extA_idx, extB_idx, Matrix.mulVec, Matrix.mul_apply,
      dotProduct, sum_idxV, sum_idxW]
  | p =>
    obtain ⟨x, y, hxy⟩ := hGne
    have hvec : (extB_idx sys cert (.old x) * extA_idx sys (.old y)) *ᵥ Pi.single .q (1 : K) =
        sys.Gmat cert.φ x y • Pi.single .p (1 : K) := by
      ext r; cases r <;> simp [extA_idx, extB_idx, Matrix.mulVec, Matrix.mul_apply, dotProduct,
        sum_idxW, Pi.single_apply]
    have hmem : (extB_idx sys cert (.old x) * extA_idx sys (.old y)) *ᵥ Pi.single .q (1 : K) ∈
        Submodule.span K { (extB_idx sys cert u₁ * extA_idx sys u₂) *ᵥ v |
          (u₁ : IdxV sys.k) (u₂ : IdxV sys.k) (v : IdxV sys.k → K) } :=
      Submodule.subset_span ⟨.old x, .old y, Pi.single .q 1, rfl⟩
    rw [hvec] at hmem
    have hmem' := Submodule.smul_mem _ (sys.Gmat cert.φ x y)⁻¹ hmem
    rw [smul_smul, inv_mul_cancel₀ hxy, one_smul] at hmem'; exact hmem'
  | q =>
    obtain ⟨x, y, hxy⟩ := hGne
    have hvec : (extB_idx sys cert (.old x) * extA_idx sys (.old y)) *ᵥ Pi.single .p (1 : K) =
        sys.Gmat cert.φ x y • Pi.single .q (1 : K) := by
      ext r; cases r <;> simp [extA_idx, extB_idx, Matrix.mulVec, Matrix.mul_apply, dotProduct,
        sum_idxW, Pi.single_apply]
    have hmem : (extB_idx sys cert (.old x) * extA_idx sys (.old y)) *ᵥ Pi.single .p (1 : K) ∈
        Submodule.span K { (extB_idx sys cert u₁ * extA_idx sys u₂) *ᵥ v |
          (u₁ : IdxV sys.k) (u₂ : IdxV sys.k) (v : IdxV sys.k → K) } :=
      Submodule.subset_span ⟨.old x, .old y, Pi.single .p 1, rfl⟩
    rw [hvec] at hmem
    have hmem' := Submodule.smul_mem _ (sys.Gmat cert.φ x y)⁻¹ hmem
    rw [smul_smul, inv_mul_cancel₀ hxy, one_smul] at hmem'; exact hmem'

private lemma ext_mul_eq_zero_of_spanW (sys : BalancedMatrixSystem K)
    {M : Matrix (IdxV sys.k) (IdxW sys.b sys.k) K}
    (hMA : ∀ u : IdxV sys.k, M * extA_idx sys u = 0) : M = 0 := by
  have hker : Submodule.span K { extA_idx sys u *ᵥ v | (u : IdxV sys.k) (v : IdxV sys.k → K) } ≤
      LinearMap.ker M.mulVecLin := Submodule.span_le.mpr fun _ ⟨u, v, hx⟩ ↦ by
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hx, Matrix.mulVec_mulVec,
      hMA u, Matrix.zero_mulVec]
  ext r w; have hw := hker (extA_idx_spanW sys w)
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hw r

/-- Core proof of Proposition `\ref{prop:certified-extension}` in block coordinates
(`Stack_simplified.tex`, lines 1615--1672). -/
private lemma ext_oldrig_idx (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys)
    (P : Matrix (IdxW sys.b sys.k) (IdxV sys.k) K)
    (S : Matrix (IdxV sys.k) (IdxW sys.b sys.k) K)
    (hPS : ∀ u : IdxV sys.k, S * extA_idx sys u = extB_idx sys cert u * P) :
    ∃ r : IdxV sys.k → K,
      P = ∑ u, r u • extA_idx sys u ∧ S = ∑ u, r u • extB_idx sys cert u := by
  let M := sys.Cmat cert.w₀; let G := sys.Gmat cert.φ
  let P₀ : Matrix (Fin sys.b) (Fin sys.k) K := fun w x ↦ P (.old w) (.old x)
  let U : Matrix (Fin sys.k) (Fin sys.k) K := fun i x ↦ P (.pv i) (.old x)
  let T : Matrix (Fin sys.k) (Fin sys.k) K := fun i x ↦ P (.qv i) (.old x)
  let f : Fin sys.k → K := fun x ↦ P .p2 (.old x); let g : Fin sys.k → K := fun x ↦ P .q2 (.old x)
  let w_p : Fin sys.b → K := fun w ↦ P (.old w) .p
  let a : Fin sys.k → K := fun i ↦ P (.pv i) .p; let b_v : Fin sys.k → K := fun i ↦ P (.qv i) .p
  let c : K := P .p2 .p; let d : K := P .q2 .p
  let w_q : Fin sys.b → K := fun w ↦ P (.old w) .q
  let e : Fin sys.k → K := fun i ↦ P (.pv i) .q; let h_v : Fin sys.k → K := fun i ↦ P (.qv i) .q
  let c' : K := P .p2 .q; let d' : K := P .q2 .q
  have hMinv : ∀ v : Fin sys.k → K, M *ᵥ v = 0 → v = 0 := fun v hv ↦ by
    have := congrArg (M⁻¹ *ᵥ ·) hv
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M cert.M_inv, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  have hBp_q : ∀ r, (extB_idx sys cert .p * P) r .q = 0 := fun r ↦ by
    rw [← hPS .p]; simp [Matrix.mul_apply, extA_idx]
  have hBq_p : ∀ r, (extB_idx sys cert .q * P) r .p = 0 := fun r ↦ by
    rw [← hPS .q]; simp [Matrix.mul_apply, extA_idx]
  have he : e = 0 := hMinv e (funext fun z ↦ by
    simpa [M, e, extB_idx, Matrix.mul_apply, sum_idxW, Matrix.mulVec, dotProduct] using
      hBp_q (.old z))
  have hc' : c' = 0 := by simpa [c', extB_idx, Matrix.mul_apply, sum_idxW] using hBp_q .p
  have hφwq : cert.φ w_q = 0 := by
    rw [← phi_sum_single sys cert.φ w_q]
    simpa [w_q, extB_idx, Matrix.mul_apply, sum_idxW] using hBp_q .q
  have hb_v : b_v = 0 := hMinv b_v (funext fun z ↦ by
    simpa [M, b_v, extB_idx, Matrix.mul_apply, sum_idxW, Matrix.mulVec, dotProduct] using
      hBq_p (.old z))
  have hd : d = 0 := by simpa [d, extB_idx, Matrix.mul_apply, sum_idxW] using hBq_p .q
  have hφwp : cert.φ w_p = 0 := by
    rw [← phi_sum_single sys cert.φ w_p]
    simpa [w_p, extB_idx, Matrix.mul_apply, sum_idxW] using hBq_p .p
  have hxp : ∀ x r, (extB_idx sys cert (.old x) * P) r .p =
      (extB_idx sys cert .p * P) r (.old x) := fun x r ↦ by
    rw [← hPS (.old x), ← hPS .p]; simp [Matrix.mul_apply, sum_idxW, extA_idx]
  have hxq : ∀ x r, (extB_idx sys cert (.old x) * P) r .q =
      (extB_idx sys cert .q * P) r (.old x) := fun x r ↦ by
    rw [← hPS (.old x), ← hPS .q]; simp [Matrix.mul_apply, sum_idxW, extA_idx]
  have hf : f = 0 := funext fun x ↦ by
    have h1 := hxp x .p
    simp only [extB_idx, Matrix.mul_apply, Matrix.of_apply, sum_idxW, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, one_mul] at h1
    have h0 : ∑ i : Fin sys.k, sys.Gmat cert.φ x i * P (.qv i) .p = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have := congrFun hb_v i; simp [b_v] at this; simp [this]
    rw [h0] at h1; exact h1.symm
  have hg : g = 0 := funext fun x ↦ by
    have h1 := hxq x .q
    simp only [extB_idx, Matrix.mul_apply, Matrix.of_apply, sum_idxW, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, one_mul] at h1
    have h0 : ∑ i : Fin sys.k, sys.Gmat cert.φ x i * P (.pv i) .q = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have := congrFun he i; simp [e] at this; simp [this]
    rw [h0] at h1; exact h1.symm
  have hMU : M * U = sys.Cmat w_p + c • M := by
    ext z x; have h1 := hxp x (.old z)
    simp only [extB_idx, Matrix.mul_apply, Matrix.of_apply, sum_idxW, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add] at h1
    have hd0 : P .q2 .p = 0 := hd; rw [hd0, mul_zero, add_zero] at h1; rw [Matrix.mul_apply]
    simpa [M, U, w_p, c, BalancedMatrixSystem.Cmat_apply, Matrix.mulVec, dotProduct, mul_comm]
      using h1.symm
  have hMT : M * T = sys.Cmat w_q + d' • M := by
    ext z x; have h1 := hxq x (.old z)
    simp only [extB_idx, Matrix.mul_apply, Matrix.of_apply, sum_idxW, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add] at h1
    have hc0 : P .p2 .q = 0 := hc'; rw [hc0, mul_zero, add_zero] at h1; rw [Matrix.mul_apply]
    simpa [M, T, w_q, d', BalancedMatrixSystem.Cmat_apply, Matrix.mulVec, dotProduct, mul_comm]
      using h1.symm
  have hU_eq : U = M⁻¹ * sys.Cmat w_p + c • 1 := by
    have h1 := congrArg (M⁻¹ * ·) hMU
    rwa [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M cert.M_inv,
      Matrix.one_mul] at h1
  have hT_eq : T = M⁻¹ * sys.Cmat w_q + d' • 1 := by
    have h1 := congrArg (M⁻¹ * ·) hMT
    rwa [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M cert.M_inv,
      Matrix.one_mul] at h1
  have hGa : ∀ x, (G *ᵥ a) x = cert.φ (fun w ↦ P₀ w x) := fun x ↦ by
    have h1 := hxp x .q
    simp only [extB_idx, Matrix.mul_apply, Matrix.of_apply, sum_idxW, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add] at h1
    rw [← phi_sum_single sys cert.φ (fun w ↦ P₀ w x)]
    simpa [G, a, P₀, Matrix.mulVec, dotProduct] using h1
  have hGh : ∀ x, (G *ᵥ h_v) x = cert.φ (fun w ↦ P₀ w x) := fun x ↦ by
    have h1 := hxq x .p
    simp only [extB_idx, Matrix.mul_apply, Matrix.of_apply, sum_idxW, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add] at h1
    rw [← phi_sum_single sys cert.φ (fun w ↦ P₀ w x)]
    simpa [G, h_v, P₀, Matrix.mulVec, dotProduct] using h1
  let S₀ : Matrix (Fin sys.k) (Fin sys.b) K := fun z w ↦ S (.old z) (.old w)
  have hS0P0 : (P₀, S₀) ∈ reducedCentralizer sys.A sys.B :=
    mem_reducedCentralizer_iff.mpr fun x ↦ by
      ext z y; have h1 := congrFun (congrFun (hPS (.old x)) (.old z)) (.old y)
      simp only [extA_idx, extB_idx, Matrix.mul_apply, Matrix.of_apply, sum_idxW, zero_mul,
        mul_zero, Finset.sum_const_zero, add_zero] at h1
      have hfy : P .p2 (.old y) = 0 := congrFun hf y
      have hgy : P .q2 (.old y) = 0 := congrFun hg y
      rw [hfy, hgy, mul_zero, add_zero, add_zero] at h1
      rw [Matrix.mul_apply, Matrix.mul_apply]; exact h1
  obtain ⟨r₀, hP0, _⟩ := sys.oldrig P₀ S₀ hS0P0
  let mkψ : (Fin sys.b → K) → ((Fin sys.b → K) →ₗ[K] K) := fun row ↦
    { toFun := fun v ↦ ∑ w : Fin sys.b, row w * v w
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hT_SG : T ∈ sys.SGsub cert.φ :=
    (sys.mem_SGsub_iff cert.φ T).mpr ⟨mkψ (fun w ↦ S .p (.old w)), fun x y ↦ by
      have h1 := congrFun (congrFun (hPS (.old x)) .p) (.old y)
      simp only [extA_idx, extB_idx, Matrix.mul_apply, Matrix.of_apply, sum_idxW, zero_mul,
        mul_zero, Finset.sum_const_zero, add_zero, zero_add] at h1
      rw [Matrix.mul_apply]
      simpa [mkψ, T, Matrix.mulVec, dotProduct, Pi.single_apply] using h1.symm⟩
  have hU_SG : U ∈ sys.SGsub cert.φ :=
    (sys.mem_SGsub_iff cert.φ U).mpr ⟨mkψ (fun w ↦ S .q (.old w)), fun x y ↦ by
      have h1 := congrFun (congrFun (hPS (.old x)) .q) (.old y)
      simp only [extA_idx, extB_idx, Matrix.mul_apply, Matrix.of_apply, sum_idxW, zero_mul,
        mul_zero, Finset.sum_const_zero, add_zero, zero_add] at h1
      rw [Matrix.mul_apply]
      simpa [mkψ, U, Matrix.mulVec, dotProduct, Pi.single_apply] using h1.symm⟩
  have htrans_zero : ∀ w : Fin sys.b → K, cert.φ w = 0 →
      M⁻¹ * sys.Cmat w ∈ sys.SGsub cert.φ → w = 0 := fun w hφw hmemS ↦ by
    obtain ⟨lam, hlam⟩ :=
      cert.trans (M⁻¹ * sys.Cmat w) ((sys.mem_Esub_iff cert.w₀ _).mpr ⟨w, rfl⟩) hmemS
    have hCeq : sys.Cmat w = sys.Cmat (lam • cert.w₀) := by
      have h1 := congrArg (M * ·) hlam
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M cert.M_inv, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one] at h1
      have h2 := (sys.CmatLin.map_smul lam cert.w₀).symm
      simp only [BalancedMatrixSystem.CmatLin_apply] at h2
      exact h1.trans h2
    have hw_lam := cert.C_inj hCeq
    have hlam0 : lam = 0 := (mul_eq_zero.mp (by
      simpa [hw_lam, map_smul, smul_eq_mul] using hφw)).resolve_right cert.φ_w₀_ne
    simp [hw_lam, hlam0]
  have hwp_zero : w_p = 0 := htrans_zero w_p hφwp <| by
    rw [show M⁻¹ * sys.Cmat w_p = U - c • 1 by rw [hU_eq, add_sub_cancel_right]]
    exact (sys.SGsub cert.φ).sub_mem hU_SG
      ((sys.SGsub cert.φ).smul_mem c (sys.one_mem_SGsub cert.φ))
  have hwq_zero : w_q = 0 := htrans_zero w_q hφwq <| by
    rw [show M⁻¹ * sys.Cmat w_q = T - d' • 1 by rw [hT_eq, add_sub_cancel_right]]
    exact (sys.SGsub cert.φ).sub_mem hT_SG
      ((sys.SGsub cert.φ).smul_mem d' (sys.one_mem_SGsub cert.φ))
  have hC0 : sys.Cmat (0 : Fin sys.b → K) = 0 := by
    simpa [BalancedMatrixSystem.CmatLin_apply] using sys.CmatLin.map_zero
  have hU_c : U = c • 1 := by rw [hU_eq, hwp_zero, hC0, Matrix.mul_zero, zero_add]
  have hT_d' : T = d' • 1 := by rw [hT_eq, hwq_zero, hC0, Matrix.mul_zero, zero_add]
  have hGr0 : ∀ x, cert.φ (fun w ↦ P₀ w x) = (G *ᵥ r₀) x := fun x ↦ by
    have hcol : (fun w ↦ P₀ w x) = ∑ i : Fin sys.k, r₀ i • (sys.A i *ᵥ Pi.single x 1) := by
      ext w; simpa [Matrix.sum_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using
        congrFun (congrFun hP0 w) x
    rw [hcol, map_sum]; simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_comm, ← BalancedMatrixSystem.Gmat_apply, sys.Gmat_symm cert.φ i x]
  have hGinv : ∀ v : Fin sys.k → K, (∀ x, (G *ᵥ v) x = cert.φ (fun w ↦ P₀ w x)) → v = r₀ :=
    fun v hv ↦ by
      have hG : G *ᵥ v = G *ᵥ r₀ := funext fun x ↦ (hv x).trans (hGr0 x)
      have := congrArg (G⁻¹ *ᵥ ·) hG
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G cert.G_nondeg,
        Matrix.one_mulVec, Matrix.one_mulVec] at this
  have ha_eq : a = r₀ := hGinv a hGa; have hh_eq : h_v = r₀ := hGinv h_v hGh
  let r : IdxV sys.k → K := fun u ↦ match u with | .old i => r₀ i | .p => c | .q => d'
  have hP_eq : P = ∑ u, r u • extA_idx sys u := by
    ext w v; simp only [Matrix.sum_apply, sum_idxV, Matrix.smul_apply, smul_eq_mul]
    cases w with
    | old w' => cases v with
      | old y => simpa [P₀, r, extA_idx, Matrix.sum_apply] using congrFun (congrFun hP0 w') y
      | p => simpa [r, extA_idx] using congrFun hwp_zero w'
      | q => simpa [r, extA_idx] using congrFun hwq_zero w'
    | pv i => cases v with
      | old y => simpa [U, r, extA_idx, Matrix.one_apply] using congrFun (congrFun hU_c i) y
      | p => simpa [a, r, extA_idx] using congrFun ha_eq i
      | q => simpa [e, r, extA_idx] using congrFun he i
    | qv i => cases v with
      | old y => simpa [T, r, extA_idx, Matrix.one_apply] using congrFun (congrFun hT_d' i) y
      | p => simpa [b_v, r, extA_idx] using congrFun hb_v i
      | q => simpa [h_v, r, extA_idx] using congrFun hh_eq i
    | p2 => cases v with
      | old y => simpa [f, r, extA_idx] using congrFun hf y
      | p => simp [c, r, extA_idx]
      | q => simpa [c', r, extA_idx] using hc'
    | q2 => cases v with
      | old y => simpa [g, r, extA_idx] using congrFun hg y
      | p => simpa [d, r, extA_idx] using hd
      | q => simp [d', r, extA_idx]
  have hS_eq : S = ∑ u, r u • extB_idx sys cert u := by
    apply sub_eq_zero.mp; apply ext_mul_eq_zero_of_spanW sys; intro v
    rw [Matrix.sub_mul, hPS v, hP_eq, Matrix.mul_sum, Matrix.sum_mul, sub_eq_zero]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [Matrix.mul_smul, Matrix.smul_mul, extB_mul_extA_comm sys cert v u]
  exact ⟨r, hP_eq, hS_eq⟩

private lemma reindex_mul_ext {α β γ α' β' γ' : Type*} [Fintype β] [Fintype β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (e₃ : γ ≃ γ') (M : Matrix α β K) (N : Matrix β γ K) :
    Matrix.reindex e₁ e₂ M * Matrix.reindex e₂ e₃ N = Matrix.reindex e₁ e₃ (M * N) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Fintype.sum_equiv e₂ _ _ fun x ↦ by simp).symm

/-- Enlarged multiplication matrices `A_u^+` on `Fin (sys.k + 2)` and
`Fin (sys.b + 2 * sys.k + 2)`. -/
def extendBalancedA (sys : BalancedMatrixSystem K) :
    Fin (sys.k + 2) → Matrix (Fin (sys.b + 2 * sys.k + 2)) (Fin (sys.k + 2)) K :=
  fun u ↦ Matrix.reindex (idxWEquiv sys.b sys.k) (idxVEquiv sys.k)
    (extA_idx sys ((idxVEquiv sys.k).symm u))

/-- Enlarged dual matrices `B_u^+` on `Fin (sys.k + 2)` / `Fin (sys.b + 2 * sys.k + 2)`. -/
def extendBalancedB (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys) :
    Fin (sys.k + 2) → Matrix (Fin (sys.k + 2)) (Fin (sys.b + 2 * sys.k + 2)) K :=
  fun u ↦ Matrix.reindex (idxVEquiv sys.k) (idxWEquiv sys.b sys.k)
    (extB_idx sys cert ((idxVEquiv sys.k).symm u))

/-- Two-variable block extension of a certified `BalancedMatrixSystem`, advancing `(k, b)` to
`(k + 2, b + 2 * k + 2)`. -/
@[expose] def extendBalancedSystem (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) : BalancedMatrixSystem K where
  k := sys.k + 2
  b := sys.b + 2 * sys.k + 2
  hk := by omega
  hb := by have := sys.hb; linarith
  A := extendBalancedA sys
  B := extendBalancedB sys cert
  A_inj := fun r₁ r₂ h ↦ by
    have hidx : ∑ u : IdxV sys.k, r₁ (idxVEquiv sys.k u) • extA_idx sys u =
        ∑ u : IdxV sys.k, r₂ (idxVEquiv sys.k u) • extA_idx sys u := by
      ext w v
      have hwv := congrFun (congrFun h (idxWEquiv sys.b sys.k w)) (idxVEquiv sys.k v)
      simp only [extendBalancedA, Matrix.sum_apply, Matrix.smul_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply] at hwv ⊢
      have h1 := Fintype.sum_equiv (idxVEquiv sys.k)
        (fun u ↦ r₁ (idxVEquiv sys.k u) • extA_idx sys u w v)
        (fun j ↦ r₁ j • extA_idx sys ((idxVEquiv sys.k).symm j) w v) (fun u ↦ by simp)
      have h2 := Fintype.sum_equiv (idxVEquiv sys.k)
        (fun u ↦ r₂ (idxVEquiv sys.k u) • extA_idx sys u w v)
        (fun j ↦ r₂ j • extA_idx sys ((idxVEquiv sys.k).symm j) w v) (fun u ↦ by simp)
      rw [h1, h2]; exact hwv
    have hfun := extA_idx_inj sys hidx
    ext j; simpa using congrFun hfun ((idxVEquiv sys.k).symm j)
  comm := fun i j ↦ by
    simp only [extendBalancedA, extendBalancedB]
    rw [reindex_mul_ext, reindex_mul_ext, extB_mul_extA_comm]
  symm := fun x y ↦ by
    ext w
    simp only [extendBalancedA, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact extA_idx_symm_entry sys ((idxVEquiv sys.k).symm x) ((idxVEquiv sys.k).symm y)
      ((idxWEquiv sys.b sys.k).symm w)
  spanW := fun i ↦ by
    let eW := idxWEquiv sys.b sys.k; let eV := idxVEquiv sys.k
    let transW : (IdxW sys.b sys.k → K) →ₗ[K] (Fin (sys.b + 2 * sys.k + 2) → K) :=
      { toFun := fun f x ↦ f (eW.symm x), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [← show transW (Pi.single (eW.symm i) 1) = Pi.single i 1 by
      ext j; simp [transW, Pi.single_apply, eW.symm_apply_eq]]
    refine Submodule.span_mono ?_
      (Submodule.apply_mem_span_image_of_mem_span transW (extA_idx_spanW sys (eW.symm i)))
    rintro _ ⟨_, ⟨u, v, rfl⟩, rfl⟩; refine ⟨eV u, fun j ↦ v (eV.symm j), ?_⟩; ext x
    simp only [transW, extendBalancedA, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec,
      dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Fintype.sum_equiv eV _ _ fun u' ↦ by simp [eV, eW]).symm
  spanZ := fun i ↦ by
    let eV := idxVEquiv sys.k
    let transZ : (IdxV sys.k → K) →ₗ[K] (Fin (sys.k + 2) → K) :=
      { toFun := fun f x ↦ f (eV.symm x), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [← show transZ (Pi.single (eV.symm i) 1) = Pi.single i 1 by
      ext j; simp [transZ, Pi.single_apply, eV.symm_apply_eq]]
    refine Submodule.span_mono ?_
      (Submodule.apply_mem_span_image_of_mem_span transZ
        (extB_mul_extA_spanZ sys cert (eV.symm i)))
    rintro _ ⟨_, ⟨u₁, u₂, v, rfl⟩, rfl⟩; refine ⟨eV u₁, eV u₂, fun j ↦ v (eV.symm j), ?_⟩
    simp only [extendBalancedA, extendBalancedB]; rw [reindex_mul_ext]; ext x
    simp only [transZ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Fintype.sum_equiv eV _ _ fun u' ↦ by simp [eV]).symm
  oldrig := fun P S hPS ↦ by
    let eV := idxVEquiv sys.k; let eW := idxWEquiv sys.b sys.k
    let P_idx := Matrix.reindex eW.symm eV.symm P; let S_idx := Matrix.reindex eV.symm eW.symm S
    have hPS_idx : ∀ u : IdxV sys.k, S_idx * extA_idx sys u = extB_idx sys cert u * P_idx := by
      intro u; have h1 := mem_reducedCentralizer_iff.mp hPS (eV u)
      simp only [extendBalancedA, extendBalancedB] at h1
      have h2 := congrArg (Matrix.reindex eV.symm eV.symm) h1
      have hL : Matrix.reindex eV.symm eV.symm
          (S * Matrix.reindex eW eV (extA_idx sys (eV.symm (eV u)))) = S_idx * extA_idx sys u := by
        rw [show S = Matrix.reindex eV eW S_idx by ext r c; simp [S_idx], reindex_mul_ext]
        ext r c; simp
      have hR : Matrix.reindex eV.symm eV.symm
          (Matrix.reindex eV eW (extB_idx sys cert (eV.symm (eV u))) * P) =
          extB_idx sys cert u * P_idx := by
        rw [show P = Matrix.reindex eW eV P_idx by ext r c; simp [P_idx], reindex_mul_ext]
        ext r c; simp
      rw [← hL, ← hR]; exact h2
    obtain ⟨r_idx, hP_idx, hS_idx⟩ := ext_oldrig_idx sys cert P_idx S_idx hPS_idx
    refine ⟨fun j ↦ r_idx (eV.symm j), ?_, ?_⟩
    · ext w v; have hwv := congrFun (congrFun hP_idx (eW.symm w)) (eV.symm v)
      simp only [P_idx, extendBalancedA, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, Equiv.apply_symm_apply, Matrix.sum_apply, Matrix.smul_apply] at hwv ⊢
      rw [hwv]; exact Fintype.sum_equiv eV _ _ fun u ↦ by simp [eV, eW]
    · ext z w; have hzw := congrFun (congrFun hS_idx (eV.symm z)) (eW.symm w)
      simp only [S_idx, extendBalancedB, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, Equiv.apply_symm_apply, Matrix.sum_apply, Matrix.smul_apply] at hzw ⊢
      rw [hzw]; exact Fintype.sum_equiv eV _ _ fun u ↦ by simp [eV, eW]

@[simp, grind =]
theorem extendBalancedSystem_k (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys) :
    (extendBalancedSystem sys cert).k = sys.k + 2 := by rfl

@[simp, grind =]
theorem extendBalancedSystem_b (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys) :
    (extendBalancedSystem sys cert).b = sys.b + 2 * sys.k + 2 := by rfl

/-- **Proposition `\ref{prop:certified-extension}` (Conditional block extension)**:
under `\eqref{oldrig}`--`\eqref{trans}`, any `(P^+, S^+)` in the reduced centralizer of the
enlarged system `extendBalancedSystem sys cert` is uniquely of the form `(A_v^+, B_v^+)`. -/
theorem certified_extension (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys)
    (P : Matrix (Fin (extendBalancedSystem sys cert).b) (Fin (extendBalancedSystem sys cert).k) K)
    (S : Matrix (Fin (extendBalancedSystem sys cert).k) (Fin (extendBalancedSystem sys cert).b) K)
    (hPS : (P, S) ∈ reducedCentralizer (extendBalancedSystem sys cert).A
      (extendBalancedSystem sys cert).B) :
    ∃! r : Fin (extendBalancedSystem sys cert).k → K,
      P = ∑ u, r u • (extendBalancedSystem sys cert).A u ∧
      S = ∑ u, r u • (extendBalancedSystem sys cert).B u := by
  obtain ⟨r, hP, hS⟩ := (extendBalancedSystem sys cert).oldrig P S hPS
  exact ⟨r, ⟨hP, hS⟩, fun r' ⟨hP', _⟩ ↦
    (extendBalancedSystem sys cert).A_inj (hP'.symm.trans hP)⟩

/-! ### 4. Public Block-Coordinate, Multiplication, and `C^+` Equational API -/

/-- Old `V`-index `i ∈ Fin k` embedded into `V^+ = Fin (k + 2)`. -/
@[expose] def extVOld (k : ℕ) (i : Fin k) : Fin (k + 2) := ⟨i.1, by omega⟩
/-- New `p`-index in `V^+ = Fin (k + 2)`. -/
@[expose] def extVP (k : ℕ) : Fin (k + 2) := ⟨k, by omega⟩
/-- New `q`-index in `V^+ = Fin (k + 2)`. -/
@[expose] def extVQ (k : ℕ) : Fin (k + 2) := ⟨k + 1, by omega⟩
/-- Old `W`-index `i ∈ Fin b` embedded into `W^+ = Fin (b + 2 * k + 2)`. -/
@[expose] def extWOld (b k : ℕ) (i : Fin b) : Fin (b + 2 * k + 2) := ⟨i.1, by omega⟩
/-- `pV`-block index `i ∈ Fin k` in `W^+ = Fin (b + 2 * k + 2)`. -/
@[expose] def extWPV (b k : ℕ) (i : Fin k) : Fin (b + 2 * k + 2) := ⟨b + i.1, by omega⟩
/-- `qV`-block index `i ∈ Fin k` in `W^+ = Fin (b + 2 * k + 2)`. -/
@[expose] def extWQV (b k : ℕ) (i : Fin k) : Fin (b + 2 * k + 2) := ⟨b + k + i.1, by omega⟩
/-- `p²`-index in `W^+ = Fin (b + 2 * k + 2)`. -/
@[expose] def extWP2 (b k : ℕ) : Fin (b + 2 * k + 2) := ⟨b + 2 * k, by omega⟩
/-- `q²`-index in `W^+ = Fin (b + 2 * k + 2)`. -/
@[expose] def extWQ2 (b k : ℕ) : Fin (b + 2 * k + 2) := ⟨b + 2 * k + 1, by omega⟩

private lemma fin_ne_of_val {n : ℕ} {a b : Fin n} (h : a.1 ≠ b.1) : a ≠ b :=
  fun e ↦ h (congrArg (·.1) e)

section ExtIdxAPI
variable {b k : ℕ}

@[simp] theorem extVOld_inj {i j : Fin k} : extVOld k i = extVOld k j ↔ i = j :=
  ⟨fun h ↦ Fin.ext (congrArg (·.1) h), fun h ↦ h ▸ rfl⟩
@[simp] theorem extVOld_ne_extVP (i : Fin k) : extVOld k i ≠ extVP k :=
  fin_ne_of_val (by dsimp [extVOld, extVP]; omega)
@[simp] theorem extVP_ne_extVOld (i : Fin k) : extVP k ≠ extVOld k i := (extVOld_ne_extVP i).symm
@[simp] theorem extVOld_ne_extVQ (i : Fin k) : extVOld k i ≠ extVQ k :=
  fin_ne_of_val (by dsimp [extVOld, extVQ]; omega)
@[simp] theorem extVQ_ne_extVOld (i : Fin k) : extVQ k ≠ extVOld k i := (extVOld_ne_extVQ i).symm
@[simp] theorem extVP_ne_extVQ : extVP k ≠ extVQ k := fin_ne_of_val (by dsimp [extVP, extVQ]; omega)
@[simp] theorem extVQ_ne_extVP : extVQ k ≠ extVP k := extVP_ne_extVQ.symm

@[simp] theorem extWOld_inj {i j : Fin b} : extWOld b k i = extWOld b k j ↔ i = j :=
  ⟨fun h ↦ Fin.ext (congrArg (·.1) h), fun h ↦ h ▸ rfl⟩
@[simp] theorem extWPV_inj {i j : Fin k} : extWPV b k i = extWPV b k j ↔ i = j :=
  ⟨fun h ↦ Fin.ext (by have := congrArg (·.1) h; dsimp [extWPV] at this; omega), fun h ↦ h ▸ rfl⟩
@[simp] theorem extWQV_inj {i j : Fin k} : extWQV b k i = extWQV b k j ↔ i = j :=
  ⟨fun h ↦ Fin.ext (by have := congrArg (·.1) h; dsimp [extWQV] at this; omega), fun h ↦ h ▸ rfl⟩
@[simp] theorem extWOld_ne_extWPV (i : Fin b) (j : Fin k) : extWOld b k i ≠ extWPV b k j :=
  fin_ne_of_val (by dsimp [extWOld, extWPV]; omega)
@[simp] theorem extWPV_ne_extWOld (j : Fin k) (i : Fin b) : extWPV b k j ≠ extWOld b k i :=
  (extWOld_ne_extWPV i j).symm
@[simp] theorem extWOld_ne_extWQV (i : Fin b) (j : Fin k) : extWOld b k i ≠ extWQV b k j :=
  fin_ne_of_val (by dsimp [extWOld, extWQV]; omega)
@[simp] theorem extWQV_ne_extWOld (j : Fin k) (i : Fin b) : extWQV b k j ≠ extWOld b k i :=
  (extWOld_ne_extWQV i j).symm
@[simp] theorem extWOld_ne_extWP2 (i : Fin b) : extWOld b k i ≠ extWP2 b k :=
  fin_ne_of_val (by dsimp [extWOld, extWP2]; omega)
@[simp] theorem extWP2_ne_extWOld (i : Fin b) : extWP2 b k ≠ extWOld b k i :=
  (extWOld_ne_extWP2 i).symm
@[simp] theorem extWOld_ne_extWQ2 (i : Fin b) : extWOld b k i ≠ extWQ2 b k :=
  fin_ne_of_val (by dsimp [extWOld, extWQ2]; omega)
@[simp] theorem extWQ2_ne_extWOld (i : Fin b) : extWQ2 b k ≠ extWOld b k i :=
  (extWOld_ne_extWQ2 i).symm
@[simp] theorem extWPV_ne_extWQV (i j : Fin k) : extWPV b k i ≠ extWQV b k j :=
  fin_ne_of_val (by dsimp [extWPV, extWQV]; omega)
@[simp] theorem extWQV_ne_extWPV (j i : Fin k) : extWQV b k j ≠ extWPV b k i :=
  (extWPV_ne_extWQV i j).symm
@[simp] theorem extWPV_ne_extWP2 (i : Fin k) : extWPV b k i ≠ extWP2 b k :=
  fin_ne_of_val (by dsimp [extWPV, extWP2]; omega)
@[simp] theorem extWP2_ne_extWPV (i : Fin k) : extWP2 b k ≠ extWPV b k i :=
  (extWPV_ne_extWP2 i).symm
@[simp] theorem extWPV_ne_extWQ2 (i : Fin k) : extWPV b k i ≠ extWQ2 b k :=
  fin_ne_of_val (by dsimp [extWPV, extWQ2]; omega)
@[simp] theorem extWQ2_ne_extWPV (i : Fin k) : extWQ2 b k ≠ extWPV b k i :=
  (extWPV_ne_extWQ2 i).symm
@[simp] theorem extWQV_ne_extWP2 (i : Fin k) : extWQV b k i ≠ extWP2 b k :=
  fin_ne_of_val (by dsimp [extWQV, extWP2]; omega)
@[simp] theorem extWP2_ne_extWQV (i : Fin k) : extWP2 b k ≠ extWQV b k i :=
  (extWQV_ne_extWP2 i).symm
@[simp] theorem extWQV_ne_extWQ2 (i : Fin k) : extWQV b k i ≠ extWQ2 b k :=
  fin_ne_of_val (by dsimp [extWQV, extWQ2]; omega)
@[simp] theorem extWQ2_ne_extWQV (i : Fin k) : extWQ2 b k ≠ extWQV b k i :=
  (extWQV_ne_extWQ2 i).symm
@[simp] theorem extWP2_ne_extWQ2 : extWP2 b k ≠ extWQ2 b k :=
  fin_ne_of_val (by dsimp [extWP2, extWQ2]; omega)
@[simp] theorem extWQ2_ne_extWP2 : extWQ2 b k ≠ extWP2 b k := extWP2_ne_extWQ2.symm

/-- Case split on `Fin (k + 2)` into `extVOld`, `extVP`, and `extVQ`. -/
theorem extV_cases {P : Fin (k + 2) → Prop} (hold : ∀ i : Fin k, P (extVOld k i))
    (hp : P (extVP k)) (hq : P (extVQ k)) (u : Fin (k + 2)) : P u := by
  by_cases h1 : u.1 < k
  · convert hold ⟨u.1, h1⟩; rfl
  · by_cases h2 : u.1 = k
    · convert hp; exact Fin.ext h2
    · convert hq; exact Fin.ext (by dsimp [extVQ]; omega)

/-- Case split on `Fin (b + 2 * k + 2)` into the five blocks of `W^+`. -/
theorem extW_cases {P : Fin (b + 2 * k + 2) → Prop}
    (hold : ∀ i : Fin b, P (extWOld b k i)) (hpv : ∀ i : Fin k, P (extWPV b k i))
    (hqv : ∀ i : Fin k, P (extWQV b k i)) (hp2 : P (extWP2 b k)) (hq2 : P (extWQ2 b k))
    (w : Fin (b + 2 * k + 2)) : P w := by
  by_cases h1 : w.1 < b
  · convert hold ⟨w.1, h1⟩; rfl
  · by_cases h2 : w.1 < b + k
    · convert hpv ⟨w.1 - b, by omega⟩; exact Fin.ext (by dsimp [extWPV]; omega)
    · by_cases h3 : w.1 < b + 2 * k
      · convert hqv ⟨w.1 - (b + k), by omega⟩; exact Fin.ext (by dsimp [extWQV]; omega)
      · by_cases h4 : w.1 = b + 2 * k
        · convert hp2; exact Fin.ext h4
        · convert hq2; exact Fin.ext (by dsimp [extWQ2]; omega)

/-- Block decomposition of a sum over `Fin (k + 2)`. -/
theorem sum_extV {M : Type*} [AddCommMonoid M] (f : Fin (k + 2) → M) :
    ∑ u : Fin (k + 2), f u = (∑ i : Fin k, f (extVOld k i)) + f (extVP k) + f (extVQ k) := by
  rw [← Fintype.sum_equiv (idxVEquiv k) (fun u ↦ f (idxVEquiv k u)) f (fun _ ↦ rfl), sum_idxV]; rfl

/-- Block decomposition of a sum over `Fin (b + 2 * k + 2)`. -/
theorem sum_extW {M : Type*} [AddCommMonoid M] (f : Fin (b + 2 * k + 2) → M) :
    ∑ w : Fin (b + 2 * k + 2), f w =
      (∑ i : Fin b, f (extWOld b k i)) + (∑ i : Fin k, f (extWPV b k i)) +
        (∑ i : Fin k, f (extWQV b k i)) + f (extWP2 b k) + f (extWQ2 b k) := by
  rw [← Fintype.sum_equiv (idxWEquiv b k) (fun w ↦ f (idxWEquiv b k w)) f (fun _ ↦ rfl),
    sum_idxW]; rfl

end ExtIdxAPI

/-- Embeds `W = Fin b → R` into the old `W`-block of `W^+ = Fin (b + 2 * k + 2) → R`. -/
def extWLiftOld (R : Type*) [Semiring R] (b k : ℕ) :
    (Fin b → R) →ₗ[R] (Fin (b + 2 * k + 2) → R) where
  toFun v w := if h : w.1 < b then v ⟨w.1, h⟩ else 0
  map_add' _ _ := by ext w; by_cases h : w.1 < b <;> simp [h]
  map_smul' _ _ := by ext w; by_cases h : w.1 < b <;> simp [h]

section ExtWLiftAPI
variable {R : Type*} [Semiring R] {b k : ℕ} (v : Fin b → R)
@[simp] theorem extWLiftOld_old (i : Fin b) : extWLiftOld R b k v (extWOld b k i) = v i := by
  simp [extWLiftOld, extWOld, i.isLt]
@[simp] theorem extWLiftOld_pv (i : Fin k) : extWLiftOld R b k v (extWPV b k i) = 0 := by
  simp [extWLiftOld, extWPV]
@[simp] theorem extWLiftOld_qv (i : Fin k) : extWLiftOld R b k v (extWQV b k i) = 0 := by
  simp [extWLiftOld, extWQV, show ¬ b + k + i.1 < b by omega]
@[simp] theorem extWLiftOld_p2 : extWLiftOld R b k v (extWP2 b k) = 0 := by
  simp [extWLiftOld, extWP2]
@[simp] theorem extWLiftOld_q2 : extWLiftOld R b k v (extWQ2 b k) = 0 := by
  simp [extWLiftOld, extWQ2, show ¬ b + 2 * k + 1 < b by omega]
end ExtWLiftAPI

section ExtSystemAPI
variable (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys)

private lemma extendBalancedSystem_A_mulVec_eq (u v : IdxV sys.k)
    (rhs : Fin (sys.b + 2 * sys.k + 2) → K)
    (h : ∀ w : IdxW sys.b sys.k, extA_idx sys u w v = rhs (idxWEquiv sys.b sys.k w)) :
    (extendBalancedSystem sys cert).A (idxVEquiv sys.k u) *ᵥ
        Pi.single (idxVEquiv sys.k v) (1 : K) = rhs := by
  ext w; change Fin (sys.b + 2 * sys.k + 2) at w
  rw [← (idxWEquiv sys.b sys.k).apply_symm_apply w, ← h ((idxWEquiv sys.b sys.k).symm w)]
  change (extendBalancedA sys (idxVEquiv sys.k u) *ᵥ Pi.single (idxVEquiv sys.k v) (1 : K))
    (idxWEquiv sys.b sys.k ((idxWEquiv sys.b sys.k).symm w)) = _
  simp only [extendBalancedA, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem extendBalancedSystem_A_mulVec_old_old (i j : Fin sys.k) :
    (extendBalancedSystem sys cert).A (extVOld sys.k i) *ᵥ Pi.single (extVOld sys.k j) (1 : K) =
      extWLiftOld K sys.b sys.k (sys.A i *ᵥ Pi.single j 1) :=
  extendBalancedSystem_A_mulVec_eq sys cert (.old i) (.old j) _ fun w ↦ by
    cases w <;> simp [extA_idx, idxWEquiv, extWLiftOld,
      show ∀ m : Fin sys.k, ¬ sys.b + sys.k + m.1 < sys.b by omega,
      show ¬ sys.b + 2 * sys.k + 1 < sys.b by omega]

theorem extendBalancedSystem_A_mulVec_old_p (i : Fin sys.k) :
    (extendBalancedSystem sys cert).A (extVOld sys.k i) *ᵥ Pi.single (extVP sys.k) (1 : K) =
      Pi.single (extWPV sys.b sys.k i) 1 :=
  extendBalancedSystem_A_mulVec_eq sys cert (.old i) .p _ fun w ↦ by
    cases w <;> simp [extA_idx, idxWEquiv, extWPV, Pi.single_apply, Fin.ext_iff] <;> omega

theorem extendBalancedSystem_A_mulVec_old_q (i : Fin sys.k) :
    (extendBalancedSystem sys cert).A (extVOld sys.k i) *ᵥ Pi.single (extVQ sys.k) (1 : K) =
      Pi.single (extWQV sys.b sys.k i) 1 :=
  extendBalancedSystem_A_mulVec_eq sys cert (.old i) .q _ fun w ↦ by
    cases w <;> simp [extA_idx, idxWEquiv, extWQV, Pi.single_apply, Fin.ext_iff] <;> omega

theorem extendBalancedSystem_A_mulVec_p_old (j : Fin sys.k) :
    (extendBalancedSystem sys cert).A (extVP sys.k) *ᵥ Pi.single (extVOld sys.k j) (1 : K) =
      Pi.single (extWPV sys.b sys.k j) 1 :=
  ((extendBalancedSystem sys cert).symm (extVP sys.k) (extVOld sys.k j)).trans
    (extendBalancedSystem_A_mulVec_old_p sys cert j)

theorem extendBalancedSystem_A_mulVec_p_p :
    (extendBalancedSystem sys cert).A (extVP sys.k) *ᵥ Pi.single (extVP sys.k) (1 : K) =
      Pi.single (extWP2 sys.b sys.k) 1 :=
  extendBalancedSystem_A_mulVec_eq sys cert .p .p _ fun w ↦ by
    cases w <;> simp [extA_idx, idxWEquiv, extWP2, Pi.single_apply, Fin.ext_iff] <;> omega

theorem extendBalancedSystem_A_mulVec_p_q :
    (extendBalancedSystem sys cert).A (extVP sys.k) *ᵥ Pi.single (extVQ sys.k) (1 : K) = 0 :=
  extendBalancedSystem_A_mulVec_eq sys cert .p .q _ fun w ↦ by
    cases w <;> simp [extA_idx]; all_goals rfl

theorem extendBalancedSystem_A_mulVec_q_old (j : Fin sys.k) :
    (extendBalancedSystem sys cert).A (extVQ sys.k) *ᵥ Pi.single (extVOld sys.k j) (1 : K) =
      Pi.single (extWQV sys.b sys.k j) 1 :=
  ((extendBalancedSystem sys cert).symm (extVQ sys.k) (extVOld sys.k j)).trans
    (extendBalancedSystem_A_mulVec_old_q sys cert j)

theorem extendBalancedSystem_A_mulVec_q_p :
    (extendBalancedSystem sys cert).A (extVQ sys.k) *ᵥ Pi.single (extVP sys.k) (1 : K) = 0 :=
  ((extendBalancedSystem sys cert).symm (extVQ sys.k) (extVP sys.k)).trans
    (extendBalancedSystem_A_mulVec_p_q sys cert)

theorem extendBalancedSystem_A_mulVec_q_q :
    (extendBalancedSystem sys cert).A (extVQ sys.k) *ᵥ Pi.single (extVQ sys.k) (1 : K) =
      Pi.single (extWQ2 sys.b sys.k) 1 :=
  extendBalancedSystem_A_mulVec_eq sys cert .q .q _ fun w ↦ by
    cases w <;> simp [extA_idx, idxWEquiv, extWQ2, Pi.single_apply, Fin.ext_iff] <;> omega

private lemma extendBalancedSystem_Cmat_sum (ξ : Fin (sys.b + 2 * sys.k + 2) → K)
    (r c : IdxV sys.k) :
    (extendBalancedSystem sys cert).Cmat ξ (idxVEquiv sys.k r) (idxVEquiv sys.k c) =
      (∑ i : Fin sys.b, extB_idx sys cert c r (.old i) * ξ (extWOld sys.b sys.k i)) +
        (∑ i : Fin sys.k, extB_idx sys cert c r (.pv i) * ξ (extWPV sys.b sys.k i)) +
        (∑ i : Fin sys.k, extB_idx sys cert c r (.qv i) * ξ (extWQV sys.b sys.k i)) +
        extB_idx sys cert c r .p2 * ξ (extWP2 sys.b sys.k) +
        extB_idx sys cert c r .q2 * ξ (extWQ2 sys.b sys.k) := by
  simp only [BalancedMatrixSystem.Cmat_apply, extendBalancedSystem, extendBalancedB,
    Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rw [← Fintype.sum_equiv (idxWEquiv sys.b sys.k)
    (fun w ↦ extB_idx sys cert c r w * ξ (idxWEquiv sys.b sys.k w)) _ (fun _ ↦ by simp),
    sum_idxW]; rfl

theorem extendBalancedSystem_Cmat_old_old (ξ : Fin (sys.b + 2 * sys.k + 2) → K) (r c : Fin sys.k) :
    (extendBalancedSystem sys cert).Cmat ξ (extVOld sys.k r) (extVOld sys.k c) =
      sys.Cmat (fun i ↦ ξ (extWOld sys.b sys.k i)) r c +
        (ξ (extWP2 sys.b sys.k) + ξ (extWQ2 sys.b sys.k)) * sys.Cmat cert.w₀ r c := by
  have hsum := extendBalancedSystem_Cmat_sum sys cert ξ (.old r) (.old c)
  change (extendBalancedSystem sys cert).Cmat ξ (extVOld sys.k r) (extVOld sys.k c) = _ at hsum
  rw [hsum]
  simp only [extB_idx, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
    BalancedMatrixSystem.Cmat_apply, Matrix.mulVec, dotProduct]
  ring

theorem extendBalancedSystem_Cmat_old_p (ξ : Fin (sys.b + 2 * sys.k + 2) → K) (r : Fin sys.k) :
    (extendBalancedSystem sys cert).Cmat ξ (extVOld sys.k r) (extVP sys.k) =
      (sys.Cmat cert.w₀ *ᵥ fun i ↦ ξ (extWPV sys.b sys.k i)) r := by
  have hsum := extendBalancedSystem_Cmat_sum sys cert ξ (.old r) .p
  change (extendBalancedSystem sys cert).Cmat ξ (extVOld sys.k r) (extVP sys.k) = _ at hsum
  rw [hsum]
  simp only [extB_idx, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]; rfl

theorem extendBalancedSystem_Cmat_old_q (ξ : Fin (sys.b + 2 * sys.k + 2) → K) (r : Fin sys.k) :
    (extendBalancedSystem sys cert).Cmat ξ (extVOld sys.k r) (extVQ sys.k) =
      (sys.Cmat cert.w₀ *ᵥ fun i ↦ ξ (extWQV sys.b sys.k i)) r := by
  have hsum := extendBalancedSystem_Cmat_sum sys cert ξ (.old r) .q
  change (extendBalancedSystem sys cert).Cmat ξ (extVOld sys.k r) (extVQ sys.k) = _ at hsum
  rw [hsum]
  simp only [extB_idx, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]; rfl

theorem extendBalancedSystem_Cmat_p_old (ξ : Fin (sys.b + 2 * sys.k + 2) → K) (c : Fin sys.k) :
    (extendBalancedSystem sys cert).Cmat ξ (extVP sys.k) (extVOld sys.k c) =
      (sys.Gmat cert.φ *ᵥ fun i ↦ ξ (extWQV sys.b sys.k i)) c := by
  have hsum := extendBalancedSystem_Cmat_sum sys cert ξ .p (.old c)
  change (extendBalancedSystem sys cert).Cmat ξ (extVP sys.k) (extVOld sys.k c) = _ at hsum
  rw [hsum]
  simp only [extB_idx, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]; rfl

theorem extendBalancedSystem_Cmat_p_p (ξ : Fin (sys.b + 2 * sys.k + 2) → K) :
    (extendBalancedSystem sys cert).Cmat ξ (extVP sys.k) (extVP sys.k) =
      ξ (extWP2 sys.b sys.k) := by
  have hsum := extendBalancedSystem_Cmat_sum sys cert ξ .p .p
  change (extendBalancedSystem sys cert).Cmat ξ (extVP sys.k) (extVP sys.k) = _ at hsum
  rw [hsum]
  simp only [extB_idx, Matrix.of_apply, zero_mul, one_mul, Finset.sum_const_zero, add_zero,
    zero_add]

theorem extendBalancedSystem_Cmat_p_q (ξ : Fin (sys.b + 2 * sys.k + 2) → K) :
    (extendBalancedSystem sys cert).Cmat ξ (extVP sys.k) (extVQ sys.k) =
      cert.φ (fun i ↦ ξ (extWOld sys.b sys.k i)) := by
  have hsum := extendBalancedSystem_Cmat_sum sys cert ξ .p .q
  change (extendBalancedSystem sys cert).Cmat ξ (extVP sys.k) (extVQ sys.k) = _ at hsum
  rw [hsum]
  simp only [extB_idx, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact phi_sum_single sys cert.φ (fun i ↦ ξ (extWOld sys.b sys.k i))

theorem extendBalancedSystem_Cmat_q_old (ξ : Fin (sys.b + 2 * sys.k + 2) → K) (c : Fin sys.k) :
    (extendBalancedSystem sys cert).Cmat ξ (extVQ sys.k) (extVOld sys.k c) =
      (sys.Gmat cert.φ *ᵥ fun i ↦ ξ (extWPV sys.b sys.k i)) c := by
  have hsum := extendBalancedSystem_Cmat_sum sys cert ξ .q (.old c)
  change (extendBalancedSystem sys cert).Cmat ξ (extVQ sys.k) (extVOld sys.k c) = _ at hsum
  rw [hsum]
  simp only [extB_idx, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]; rfl

theorem extendBalancedSystem_Cmat_q_p (ξ : Fin (sys.b + 2 * sys.k + 2) → K) :
    (extendBalancedSystem sys cert).Cmat ξ (extVQ sys.k) (extVP sys.k) =
      cert.φ (fun i ↦ ξ (extWOld sys.b sys.k i)) := by
  have hsum := extendBalancedSystem_Cmat_sum sys cert ξ .q .p
  change (extendBalancedSystem sys cert).Cmat ξ (extVQ sys.k) (extVP sys.k) = _ at hsum
  rw [hsum]
  simp only [extB_idx, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact phi_sum_single sys cert.φ (fun i ↦ ξ (extWOld sys.b sys.k i))

theorem extendBalancedSystem_Cmat_q_q (ξ : Fin (sys.b + 2 * sys.k + 2) → K) :
    (extendBalancedSystem sys cert).Cmat ξ (extVQ sys.k) (extVQ sys.k) =
      ξ (extWQ2 sys.b sys.k) := by
  have hsum := extendBalancedSystem_Cmat_sum sys cert ξ .q .q
  change (extendBalancedSystem sys cert).Cmat ξ (extVQ sys.k) (extVQ sys.k) = _ at hsum
  rw [hsum]
  simp only [extB_idx, Matrix.of_apply, zero_mul, one_mul, Finset.sum_const_zero, zero_add]

end ExtSystemAPI

end BlockExtension

end Papers.arxiv_2605_01387
