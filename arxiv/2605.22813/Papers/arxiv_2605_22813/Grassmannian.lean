module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esty Kelman, Uri Meir, Kai Zhe Zheng,
   "Optimal Testing of Reed-Muller Codes with an Online Adversary", arXiv:2605.22813,
   https://arxiv.org/abs/2605.22813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22813.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Grassmannian Counting and Affine-Invariance API

This module establishes the finite Grassmannian counting formulas, subspace containment counts,
Gaussian $q$-binomial bounds (`p₁`, `p₂`), hyperplane-averaging decomposition (`eq: decomp rej`,
`main.tex:1161`), and coordinate-independence properties of affine-invariant function families
over $\mathbb{F}_q^n$.

## Main results

* `card_linearSubspaceK`: $|\mathcal{G}_k| = \binom{n}{k}_q$ (`main.tex:378`).
* `card_linearSubspaceK_containing`: the number of $m$-dimensional linear subspaces containing a
  fixed $k$-dimensional linear subspace is $\binom{n - k}{m - k}_q$.
* `card_hyperplanes_containing_codim_two`, `card_hyperplanes_containing_codim_three`: at most
  $q + 1 \le q^2$ (resp. $q^2 + q + 1 \le q^3$) hyperplanes contain a fixed codimension-$2$
  (resp. codimension-$3$) linear subspace (`main.tex:697, 730`).
* `qBinom_pred_div_qBinom_ge`, `qBinom_sub_two_div_le_sq`: the containment probabilities
  $p_1 \ge 1 / (2 q^t)$ and $p_2 \le p_1^2$ (`main.tex:817, 825`).
* `restrictedFamily_isAffineInvariant`, `restrictLinear_mem_restrictedFamily_iff`,
  `restrictedFamily_restrictedFamily`: coordinate-independence and stability of restricted families
  (`main.tex:396-400`).
* `semiSampleRejectProb_eq_avg_hyperplanes`: hyperplane decomposition identity
  $\Pr[\mathcal{T}_k^f \text{ rejects}] = \mathbb{E}_W[\Pr[\mathcal{T}_k^{f|_W} \text{ rejects}]]$
  (`main.tex:1161`).
-/

public section

namespace Papers.arxiv_2605_22813

open Finset Submodule

section QBinomCounting

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
private theorem finrank_map_of_inj {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (hf : Function.Injective f) (U : Submodule F V) :
    Module.finrank F (U.map f) = Module.finrank F U := by
  have hinj : Function.Injective (f.domRestrict U) := fun x y h ↦
    Subtype.ext (hf (by simpa using h))
  have hrange : LinearMap.range (f.domRestrict U) = U.map f := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map, Subtype.exists,
      exists_prop]
  rw [← hrange]
  exact LinearMap.finrank_range_of_inj hinj

private theorem natCard_linearIndependent_tuples (n k : ℕ) :
    Nat.card {v : Fin k → (Fin n → F) // LinearIndependent F v} =
      ∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i) := by
  classical
  induction k with
  | zero =>
    rw [Finset.prod_range_zero]
    have : Unique {v : Fin 0 → (Fin n → F) // LinearIndependent F v} :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
        uniq := fun ⟨v, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
    exact Nat.card_unique
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    let e : {v : Fin (k + 1) → (Fin n → F) // LinearIndependent F v} ≃
        Σ u : {v : Fin k → (Fin n → F) // LinearIndependent F v},
          {w : Fin n → F // w ∉ Submodule.span F (Set.range u.1)} :=
      { toFun := fun ⟨v, hv⟩ ↦
          ⟨⟨v ∘ Fin.castSucc, hv.comp Fin.castSucc (Fin.castSucc_injective k)⟩,
           ⟨v (Fin.last k), fun hmem ↦ by
             have hnot := hv.notMem_span_image (x := Fin.last k)
               (s := Set.range (Fin.castSucc : Fin k → Fin (k + 1))) (by
                 rintro ⟨j, hj⟩
                 exact (Fin.castSucc_lt_last j).ne hj)
             rw [← Set.range_comp] at hnot
             exact hnot hmem⟩⟩
        invFun := fun ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ ↦
          ⟨Fin.snoc u w, by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            rw [Fin.sum_univ_castSucc] at hg
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
            have hlast : g (Fin.last k) = 0 := by
              by_contra hne
              have hmem : w ∈ Submodule.span F (Set.range u) := by
                have heq : w = (g (Fin.last k))⁻¹ • (- ∑ i : Fin k, g i.castSucc • u i) := by
                  have h1 : g (Fin.last k) • w = - ∑ i : Fin k, g i.castSucc • u i :=
                    eq_neg_of_add_eq_zero_right hg
                  rw [← h1, inv_smul_smul₀ hne]
                rw [heq]
                refine Submodule.smul_mem _ _ (Submodule.neg_mem _ ?_)
                refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
                exact Submodule.subset_span ⟨i, rfl⟩
              exact hw hmem
            rw [hlast, zero_smul, add_zero] at hg
            intro i
            refine Fin.lastCases hlast (fun j ↦ ?_) i
            exact Fintype.linearIndependent_iff.mp hu (fun j ↦ g j.castSucc) hg j⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (Fin.snoc_init_self v)
        right_inv := fun ⟨⟨u, _⟩, ⟨w, _⟩⟩ ↦ by
          have hinit : Fin.snoc u w ∘ Fin.castSucc = u := funext fun i ↦ by simp
          refine Sigma.ext (Subtype.ext hinit) ?_
          refine (Subtype.heq_iff_coe_eq (fun x ↦ ?_)).mpr (by simp)
          dsimp only
          rw [hinit] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfiber : ∀ u : {v : Fin k → (Fin n → F) // LinearIndependent F v},
        Fintype.card {w : Fin n → F // w ∉ Submodule.span F (Set.range u.1)} =
          Fintype.card F ^ n - Fintype.card F ^ k := fun u ↦ by
      rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin]
      congr 1
      rw [Module.card_eq_pow_finrank (K := F) (V := Submodule.span F (Set.range u.1)),
        finrank_span_eq_card u.2, Fintype.card_fin]
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

private theorem natCard_linearEquiv_fin (k : ℕ) :
    Nat.card ((Fin k → F) ≃ₗ[F] (Fin k → F)) =
      ∏ i ∈ Finset.range k, (Fintype.card F ^ k - Fintype.card F ^ i) := by
  classical
  let e : ((Fin k → F) ≃ₗ[F] (Fin k → F)) ≃
      {v : Fin k → (Fin k → F) // LinearIndependent F v} :=
    { toFun := fun φ ↦
        ⟨fun i ↦ φ (Pi.basisFun F (Fin k) i),
         (Pi.basisFun F (Fin k)).linearIndependent.map' φ.toLinearMap φ.ker⟩
      invFun := fun ⟨v, hv⟩ ↦
        let b : Module.Basis (Fin k) F (Fin k → F) :=
          basisOfLinearIndependentOfCardEqFinrank' v hv (by simp)
        (Pi.basisFun F (Fin k)).equiv b (Equiv.refl (Fin k))
      left_inv := fun φ ↦ by
        apply LinearEquiv.toLinearMap_injective
        apply (Pi.basisFun F (Fin k)).ext
        intro i
        change ((Pi.basisFun F (Fin k)).equiv
          (basisOfLinearIndependentOfCardEqFinrank' (fun i ↦ φ (Pi.basisFun F (Fin k) i))
            ((Pi.basisFun F (Fin k)).linearIndependent.map' φ.toLinearMap φ.ker) (by simp))
          (Equiv.refl (Fin k))) (Pi.basisFun F (Fin k) i) = φ (Pi.basisFun F (Fin k) i)
        rw [Module.Basis.equiv_apply]
        simp [basisOfLinearIndependentOfCardEqFinrank']
      right_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext
        funext i
        change ((Pi.basisFun F (Fin k)).equiv
          (basisOfLinearIndependentOfCardEqFinrank' v hv (by simp))
          (Equiv.refl (Fin k))) (Pi.basisFun F (Fin k) i) = v i
        rw [Module.Basis.equiv_apply]
        simp [basisOfLinearIndependentOfCardEqFinrank'] }
  rw [Nat.card_congr e]
  exact natCard_linearIndependent_tuples (F := F) k k

end QBinomCounting

/-- Fundamental counting identity for the finite Grassmannian:
`|\mathcal{G}_k| \cdot \prod_{i=0}^{k-1} (q^k - q^i) = \prod_{i=0}^{k-1} (q^n - q^i)`. -/
theorem card_linearSubspaceK_mul (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    let _ : Fintype (LinearSubspaceK F n k) := fintypeLinearSubspaceK F n k
    Fintype.card (LinearSubspaceK F n k) *
        (∏ i ∈ Finset.range k, (Fintype.card F ^ k - Fintype.card F ^ i)) =
      ∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i) := by
  classical
  intro _
  have : Finite ((Fin k → F) ≃ₗ[F] (Fin k → F)) :=
    Finite.of_injective (fun φ : (Fin k → F) ≃ₗ[F] (Fin k → F) ↦ (φ : (Fin k → F) → (Fin k → F)))
      DFunLike.coe_injective
  let e : {v : Fin k → (Fin n → F) // LinearIndependent F v} ≃
      (LinearSubspaceK F n k) × ((Fin k → F) ≃ₗ[F] (Fin k → F)) :=
    { toFun := fun ⟨v, hv⟩ ↦
        let W : LinearSubspaceK F n k := ⟨Submodule.span F (Set.range v), by
          rw [finrank_span_eq_card hv, Fintype.card_fin]⟩
        let b : Module.Basis (Fin k) F W.1 := Module.Basis.span hv
        let φ : (Fin k → F) ≃ₗ[F] (Fin k → F) :=
          ((Pi.basisFun F (Fin k)).equiv b (Equiv.refl (Fin k))).trans (linearParam W).symm
        (W, φ)
      invFun := fun ⟨W, φ⟩ ↦
        ⟨fun i ↦ linearEmbed W (φ (Pi.basisFun F (Fin k) i)), by
          have h1 := (Pi.basisFun F (Fin k)).linearIndependent.map' φ.toLinearMap φ.ker
          exact h1.map' (linearEmbed W) (LinearMap.ker_eq_bot.mpr (linearEmbed_injective W))⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext
        funext i
        let W : LinearSubspaceK F n k := ⟨Submodule.span F (Set.range v), by
          rw [finrank_span_eq_card hv, Fintype.card_fin]⟩
        have h1 : (Module.Basis.span hv) i = ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ := by
          simp [Module.Basis.span_apply]
        have h2 : ((Pi.basisFun F (Fin k)).equiv (Module.Basis.span hv) (Equiv.refl (Fin k)))
            (Pi.basisFun F (Fin k) i) = (Module.Basis.span hv) i := by
          rw [Module.Basis.equiv_apply]; rfl
        dsimp only
        rw [linearEmbed_apply]
        change ((linearParam W ((linearParam W).symm
          (((Pi.basisFun F (Fin k)).equiv (Module.Basis.span hv) (Equiv.refl (Fin k)))
            (Pi.basisFun F (Fin k) i))) : W.1) : Fin n → F) = v i
        rw [LinearEquiv.apply_symm_apply, h2, h1]
      right_inv := fun ⟨W, φ⟩ ↦ by
        let v : Fin k → (Fin n → F) := fun i ↦ linearEmbed W (φ (Pi.basisFun F (Fin k) i))
        have hv : LinearIndependent F v :=
          ((Pi.basisFun F (Fin k)).linearIndependent.map' φ.toLinearMap φ.ker).map'
            (linearEmbed W) (LinearMap.ker_eq_bot.mpr (linearEmbed_injective W))
        have hspan : Submodule.span F (Set.range v) = W.1 := by
          have hset : Set.range v =
              (linearEmbed W) '' (Set.range fun i ↦ φ (Pi.basisFun F (Fin k) i)) := by
            ext x; simp [v]
          rw [hset, ← Submodule.map_span,
            (show Submodule.span F (Set.range fun i ↦ φ (Pi.basisFun F (Fin k) i)) = ⊤ by
              have hlin : LinearIndependent F (fun i ↦ φ (Pi.basisFun F (Fin k) i)) :=
                (Pi.basisFun F (Fin k)).linearIndependent.map' φ.toLinearMap φ.ker
              exact Submodule.eq_top_of_finrank_eq (by
                rw [finrank_span_eq_card hlin, Module.finrank_pi, Fintype.card_fin])),
            Submodule.map_top, range_linearEmbed]
        let W' : LinearSubspaceK F n k := ⟨Submodule.span F (Set.range v), by
          rw [finrank_span_eq_card hv, Fintype.card_fin]⟩
        have hW : W' = W := Subtype.ext hspan
        refine Prod.ext hW ?_
        apply LinearEquiv.toLinearMap_injective
        apply (Pi.basisFun F (Fin k)).ext
        intro i
        apply (linearParam W).injective
        apply Subtype.ext
        have hval : ∀ (U₁ U₂ : LinearSubspaceK F n k) (hU : U₁ = U₂) (x : U₁.1),
            ((linearParam U₂ ((linearParam U₁).symm x) : U₂.1) : Fin n → F) = (x : Fin n → F) := by
          rintro U₁ _ rfl x
          simp
        change ((linearParam W ((linearParam W').symm
          (((Pi.basisFun F (Fin k)).equiv (Module.Basis.span hv) (Equiv.refl (Fin k)))
            (Pi.basisFun F (Fin k) i))) : W.1) : Fin n → F) =
          ((linearParam W (φ (Pi.basisFun F (Fin k) i)) : W.1) : Fin n → F)
        rw [hval W' W hW]
        have h2 : ((Pi.basisFun F (Fin k)).equiv (Module.Basis.span hv) (Equiv.refl (Fin k)))
            (Pi.basisFun F (Fin k) i) = (Module.Basis.span hv) i := by
          rw [Module.Basis.equiv_apply]; rfl
        rw [h2]
        simp [Module.Basis.span_apply, v, linearEmbed_apply] }
  have hcard := Nat.card_congr e
  rw [Nat.card_prod, natCard_linearIndependent_tuples, natCard_linearEquiv_fin,
    Nat.card_eq_fintype_card] at hcard
  exact hcard.symm

/-- Cardinality formula for the finite Grassmannian:
`|\mathcal{G}_k| = \binom{n}{k}_q` (`main.tex:378`). -/
theorem card_linearSubspaceK (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    let _ : Fintype (LinearSubspaceK F n k) := fintypeLinearSubspaceK F n k
    (Fintype.card (LinearSubspaceK F n k) : ℝ) = qBinom (Fintype.card F) n k := by
  intro _
  by_cases hkn : k ≤ n
  · rw [qBinom_of_le hkn]
    have hmul := card_linearSubspaceK_mul F n k
    have hmulR : (Fintype.card (LinearSubspaceK F n k) : ℝ) *
        ∏ i ∈ Finset.range k, ((Fintype.card F : ℝ) ^ k - (Fintype.card F : ℝ) ^ i) =
        ∏ i ∈ Finset.range k, ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ) ^ i) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hmul
      have hle_k : ∀ i ∈ Finset.range k, Fintype.card F ^ i ≤ Fintype.card F ^ k := fun i hi ↦
        Nat.pow_le_pow_right Fintype.card_pos (le_of_lt (Finset.mem_range.mp hi))
      have hle_n : ∀ i ∈ Finset.range k, Fintype.card F ^ i ≤ Fintype.card F ^ n := fun i hi ↦
        Nat.pow_le_pow_right Fintype.card_pos ((le_of_lt (Finset.mem_range.mp hi)).trans hkn)
      have hprod_k : ((∏ i ∈ Finset.range k, (Fintype.card F ^ k - Fintype.card F ^ i) : ℕ) : ℝ) =
          (∏ i ∈ Finset.range k, ((Fintype.card F : ℝ) ^ k - (Fintype.card F : ℝ) ^ i)) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Nat.cast_sub (hle_k i hi)]
        push_cast; rfl
      have hprod_n : ((∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i) : ℕ) : ℝ) =
          (∏ i ∈ Finset.range k, ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ) ^ i)) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Nat.cast_sub (hle_n i hi)]
        push_cast; rfl
      rw [Nat.cast_mul, hprod_k, hprod_n] at hcast
      exact hcast
    have hden_pos : (0 : ℝ) < ∏ i ∈ Finset.range k,
        ((Fintype.card F : ℝ) ^ k - (Fintype.card F : ℝ) ^ i) := by
      refine Finset.prod_pos fun i hi ↦ ?_
      have hi' : i < k := Finset.mem_range.mp hi
      have hlt : (Fintype.card F : ℝ) ^ i < (Fintype.card F : ℝ) ^ k :=
        pow_lt_pow_right₀ (by exact_mod_cast Fintype.one_lt_card (α := F)) hi'
      linarith
    rw [Finset.prod_div_distrib]
    exact eq_div_of_mul_eq (ne_of_gt hden_pos) hmulR
  · rw [qBinom_of_gt (Nat.lt_of_not_ge hkn)]
    have : IsEmpty (LinearSubspaceK F n k) := ⟨fun ⟨W, hW⟩ ↦ by
      have hle : Module.finrank F W ≤ Module.finrank F (Fin n → F) := Submodule.finrank_le W
      rw [hW, Module.finrank_pi, Fintype.card_fin] at hle
      exact hkn hle⟩
    simp [Fintype.card_eq_zero]

theorem qBinom_pos {q n k : ℕ} (hq : 2 ≤ q) (hkn : k ≤ n) : 0 < qBinom q n k := by
  rw [qBinom_of_le hkn]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hi' : i < k := Finset.mem_range.mp hi
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hnum : (0 : ℝ) < (q : ℝ) ^ n - (q : ℝ) ^ i := by
    have := pow_lt_pow_right₀ hq1 (hi'.trans_le hkn)
    linarith
  have hden : (0 : ℝ) < (q : ℝ) ^ k - (q : ℝ) ^ i := by
    have := pow_lt_pow_right₀ hq1 hi'
    linarith
  exact div_pos hnum hden

theorem card_linearSubspaceK_pos (F : Type*) [Field F] [Fintype F] {n k : ℕ} (hkn : k ≤ n) :
    let _ : Fintype (LinearSubspaceK F n k) := fintypeLinearSubspaceK F n k
    0 < Fintype.card (LinearSubspaceK F n k) := by
  intro _
  have hpos : (0 : ℝ) < (Fintype.card (LinearSubspaceK F n k) : ℝ) := by
    rw [card_linearSubspaceK]
    exact qBinom_pos (card_field_ge_two F) hkn
  exact_mod_cast hpos

section QBinomCounting

variable {F : Type*} [Field F] [Fintype F]

/-- The number of $m$-dimensional linear subspaces of $\mathbb{F}^n$ containing a fixed
$k$-dimensional linear subspace $W$ equals $|\mathcal{G}_{m - k}(\mathbb{F}^{n - k})|$. -/
theorem card_linearSubspaceK_containing {n k m : ℕ} (W : LinearSubspaceK F n k) (hkm : k ≤ m) :
    let _ : Fintype (LinearSubspaceK F n m) := fintypeLinearSubspaceK F n m
    let _ : Fintype (LinearSubspaceK F (n - k) (m - k)) := fintypeLinearSubspaceK F (n - k) (m - k)
    let _ : DecidablePred (fun U : LinearSubspaceK F n m ↦ W.1 ≤ U.1) := Classical.decPred _
    (Finset.univ.filter fun U : LinearSubspaceK F n m ↦ W.1 ≤ U.1).card =
      Fintype.card (LinearSubspaceK F (n - k) (m - k)) := by
  classical
  intro _ _ _
  have hfinQ : Module.finrank F ((Fin n → F) ⧸ W.1) = n - k := by
    have hadd := Submodule.finrank_quotient_add_finrank W.1
    rw [W.2, Module.finrank_pi, Fintype.card_fin] at hadd
    omega
  let eQ : ((Fin n → F) ⧸ W.1) ≃ₗ[F] (Fin (n - k) → F) :=
    (Module.finBasisOfFinrankEq F ((Fin n → F) ⧸ W.1) hfinQ).equivFun
  let φ : {U : LinearSubspaceK F n m // W.1 ≤ U.1} ≃ LinearSubspaceK F (n - k) (m - k) :=
    { toFun := fun ⟨⟨U, hU⟩, hWU⟩ ↦
        ⟨(U.map W.1.mkQ).map eQ.toLinearMap, by
          rw [LinearEquiv.finrank_map_eq]
          have hker : LinearMap.ker (W.1.mkQ.domRestrict U) = W.1.comap U.subtype := by
            ext ⟨x, hx⟩
            simp [Submodule.Quotient.mk_eq_zero]
          have hrank := LinearMap.finrank_range_add_finrank_ker (W.1.mkQ.domRestrict U)
          have hrange : LinearMap.range (W.1.mkQ.domRestrict U) = U.map W.1.mkQ := by
            ext y
            simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map,
              Subtype.exists, exists_prop]
          have hker_dim : Module.finrank F (W.1.comap U.subtype) = k := by
            have hmap : (W.1.comap U.subtype).map U.subtype = W.1 := by
              rw [Submodule.map_comap_eq_of_le]
              simpa [Submodule.range_subtype] using hWU
            calc
              Module.finrank F (W.1.comap U.subtype)
                = Module.finrank F ((W.1.comap U.subtype).map U.subtype) :=
                  (finrank_map_of_inj U.subtype U.injective_subtype _).symm
              _ = Module.finrank F W.1 := by rw [hmap]
              _ = k := W.2
          rw [hrange, hker, hker_dim, hU] at hrank
          omega⟩
      invFun := fun ⟨V, hV⟩ ↦
        let U : Submodule F (Fin n → F) := (V.comap eQ.toLinearMap).comap W.1.mkQ
        have hWU : W.1 ≤ U := fun x hx ↦ by
          change eQ (W.1.mkQ x) ∈ V
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W.1).mpr hx, map_zero]
          exact V.zero_mem
        have hU_dim : Module.finrank F U = m := by
          have hmap : U.map W.1.mkQ = V.comap eQ.toLinearMap :=
            Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top)
          have hker : LinearMap.ker (W.1.mkQ.domRestrict U) = W.1.comap U.subtype := by
            ext ⟨x, hx⟩; simp [Submodule.Quotient.mk_eq_zero]
          have hrank := LinearMap.finrank_range_add_finrank_ker (W.1.mkQ.domRestrict U)
          have hrange : LinearMap.range (W.1.mkQ.domRestrict U) = U.map W.1.mkQ := by
            ext y; simp
          have hker_dim : Module.finrank F (W.1.comap U.subtype) = k := by
            have hmap' : (W.1.comap U.subtype).map U.subtype = W.1 := by
              rw [Submodule.map_comap_eq_of_le]; simpa [Submodule.range_subtype] using hWU
            calc
              Module.finrank F (W.1.comap U.subtype)
                = Module.finrank F ((W.1.comap U.subtype).map U.subtype) :=
                  (finrank_map_of_inj U.subtype U.injective_subtype _).symm
              _ = Module.finrank F W.1 := by rw [hmap']
              _ = k := W.2
          have hcomap_dim : Module.finrank F (V.comap eQ.toLinearMap) = m - k := by
            have hmeq : (V.comap eQ.toLinearMap).map eQ.toLinearMap = V :=
              Submodule.map_comap_eq_self (by rw [LinearEquiv.range]; exact le_top)
            calc
              Module.finrank F (V.comap eQ.toLinearMap)
                = Module.finrank F ((V.comap eQ.toLinearMap).map eQ.toLinearMap) :=
                  (LinearEquiv.finrank_map_eq eQ _).symm
              _ = Module.finrank F V := by rw [hmeq]
              _ = m - k := hV
          rw [hrange, hmap, hcomap_dim, hker, hker_dim] at hrank
          omega
        ⟨⟨U, hU_dim⟩, hWU⟩
      left_inv := fun ⟨⟨U, hU⟩, hWU⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext
        ext x
        simp only [Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
          EmbeddingLike.apply_eq_iff_eq]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
          have hsub : x - z ∈ W.1 := (Submodule.Quotient.eq W.1).mp hy.symm
          have : x = (x - z) + z := by abel
          rw [this]
          exact U.add_mem (hWU hsub) hz
        · intro hx
          exact ⟨W.1.mkQ x, ⟨x, hx, rfl⟩, rfl⟩
      right_inv := fun ⟨V, hV⟩ ↦ by
        apply Subtype.ext
        ext y
        simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
        constructor
        · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
          exact hx
        · intro hy
          obtain ⟨x, hx⟩ := Submodule.mkQ_surjective W.1 (eQ.symm y)
          refine ⟨eQ.symm y, ⟨x, ?_, hx⟩, eQ.apply_symm_apply y⟩
          simpa [hx] using hy }
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr φ, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- The number of $k$-dimensional linear subspaces contained in a fixed $m$-dimensional linear
subspace $W$ equals $|\mathcal{G}_k(\mathbb{F}^m)|$. -/
theorem card_linearSubspaceK_contained_in {n m k : ℕ} (W : LinearSubspaceK F n m) :
    let _ : Fintype (LinearSubspaceK F n k) := fintypeLinearSubspaceK F n k
    let _ : Fintype (LinearSubspaceK F m k) := fintypeLinearSubspaceK F m k
    let _ : DecidablePred (fun U : LinearSubspaceK F n k ↦ U.1 ≤ W.1) := Classical.decPred _
    (Finset.univ.filter fun U : LinearSubspaceK F n k ↦ U.1 ≤ W.1).card =
      Fintype.card (LinearSubspaceK F m k) := by
  classical
  intro _ _ _
  let eW := linearParam W
  let φ : {U : LinearSubspaceK F n k // U.1 ≤ W.1} ≃ LinearSubspaceK F m k :=
    { toFun := fun ⟨⟨U, hU⟩, hUW⟩ ↦
        ⟨(U.comap W.1.subtype).map eW.symm.toLinearMap, by
          rw [LinearEquiv.finrank_map_eq]
          have hmap : (U.comap W.1.subtype).map W.1.subtype = U := by
            rw [Submodule.map_comap_eq_of_le]; simpa [Submodule.range_subtype] using hUW
          calc
            Module.finrank F (U.comap W.1.subtype)
              = Module.finrank F ((U.comap W.1.subtype).map W.1.subtype) :=
                (finrank_map_of_inj W.1.subtype W.1.injective_subtype _).symm
            _ = Module.finrank F U := by rw [hmap]
            _ = k := hU⟩
      invFun := fun ⟨V, hV⟩ ↦
        ⟨⟨V.map (linearEmbed W), by
          rw [finrank_map_of_inj (linearEmbed W) (linearEmbed_injective W), hV]⟩,
         fun x hx ↦ by
          rcases Submodule.mem_map.mp hx with ⟨z, -, rfl⟩
          rw [linearEmbed_apply]
          exact (linearParam W z).2⟩
      left_inv := fun ⟨⟨U, hU⟩, hUW⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext
        ext x
        simp only [Submodule.mem_map, Submodule.mem_comap, linearEmbed_apply,
          LinearEquiv.coe_toLinearMap, Submodule.coe_subtype]
        constructor
        · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
          simpa [eW] using hy
        · intro hx
          exact ⟨eW.symm ⟨x, hUW hx⟩, ⟨⟨x, hUW hx⟩, hx, rfl⟩, by simp [eW]⟩
      right_inv := fun ⟨V, hV⟩ ↦ by
        apply Subtype.ext
        ext z
        simp only [Submodule.mem_map, Submodule.mem_comap, linearEmbed_apply,
          LinearEquiv.coe_toLinearMap, Submodule.coe_subtype]
        constructor
        · rintro ⟨y, ⟨w, hw, hy⟩, rfl⟩
          have heq : y = eW w := Subtype.ext hy.symm
          rw [heq]; simpa [eW] using hw
        · intro hz
          exact ⟨eW z, ⟨z, hz, rfl⟩, by simp [eW]⟩ }
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr φ, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Formula for `qBinom q n 1`: `(q^n - 1) / (q - 1)` for `1 ≤ n`. -/
theorem qBinom_one {q n : ℕ} (hn : 1 ≤ n) :
    qBinom q n 1 = ((q : ℝ) ^ n - 1) / ((q : ℝ) - 1) := by
  rw [qBinom_of_le hn, Finset.prod_range_one]
  simp

/-- Symmetry `qBinom q n (n - 1) = (q^n - 1) / (q - 1)` for `1 ≤ n` and `2 ≤ q`. -/
theorem qBinom_pred_eq_one {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    qBinom q n (n - 1) = ((q : ℝ) ^ n - 1) / ((q : ℝ) - 1) := by
  rw [qBinom_of_le (Nat.sub_le n 1)]
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_sub_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  by_cases h1 : n = 1
  · subst h1
    simp only [Nat.sub_self, Finset.prod_range_zero, pow_one]
    exact (div_self hq_sub_ne).symm
  · have hden_ne : ∀ i ∈ Finset.range (n - 1), (q : ℝ) ^ (n - 1) - (q : ℝ) ^ i ≠ 0 := fun i hi ↦ by
      have hlt := pow_lt_pow_right₀ hq1 (Finset.mem_range.mp hi)
      linarith
    have hshift : ∏ i ∈ Finset.range (n - 1), ((q : ℝ) ^ n - (q : ℝ) ^ i) =
        ((q : ℝ) ^ n - 1) *
          ∏ j ∈ Finset.range (n - 2), ((q : ℝ) ^ n - (q : ℝ) ^ (j + 1)) := by
      have hm : n - 1 = (n - 2) + 1 := by omega
      rw [hm, Finset.prod_range_succ']
      simp [mul_comm]
    have hden_shift : ∏ i ∈ Finset.range (n - 1), ((q : ℝ) ^ (n - 1) - (q : ℝ) ^ i) =
        ((q : ℝ) ^ (n - 1) - (q : ℝ) ^ (n - 2)) *
          ∏ j ∈ Finset.range (n - 2), ((q : ℝ) ^ (n - 1) - (q : ℝ) ^ j) := by
      have hm : Finset.range (n - 1) = Finset.range ((n - 2) + 1) := by congr 1; omega
      rw [hm, Finset.prod_range_succ, mul_comm]
    have hq_factor : ∏ j ∈ Finset.range (n - 2), ((q : ℝ) ^ n - (q : ℝ) ^ (j + 1)) =
        (q : ℝ) ^ (n - 2) *
          ∏ j ∈ Finset.range (n - 2), ((q : ℝ) ^ (n - 1) - (q : ℝ) ^ j) := by
      have hterm : ∀ j ∈ Finset.range (n - 2),
          (q : ℝ) ^ n - (q : ℝ) ^ (j + 1) = (q : ℝ) * ((q : ℝ) ^ (n - 1) - (q : ℝ) ^ j) := by
        intro j _
        have hpow : (q : ℝ) ^ n = (q : ℝ) * (q : ℝ) ^ (n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hn]
        rw [hpow, pow_succ', mul_sub]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range]
    have hlast : (q : ℝ) ^ (n - 1) - (q : ℝ) ^ (n - 2) = (q : ℝ) ^ (n - 2) * ((q : ℝ) - 1) := by
      have hpow : (q : ℝ) ^ (n - 1) = (q : ℝ) ^ (n - 2) * (q : ℝ) := by
        rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
      rw [hpow]; ring
    rw [Finset.prod_div_distrib, hshift, hden_shift, hq_factor, hlast]
    have hprod_ne : ∏ j ∈ Finset.range (n - 2), ((q : ℝ) ^ (n - 1) - (q : ℝ) ^ j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        hden_ne j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
    have hq_ne : (q : ℝ) ^ (n - 2) ≠ 0 := pow_ne_zero _ (by linarith)
    field_simp

end QBinomCounting

/-- Number of linear hyperplanes in $\mathbb{F}_q^n$ equals $(q^n - 1) / (q - 1)$
(`main.tex:1182`). -/
theorem card_hyperplanes (F : Type*) [Field F] [Fintype F] {n : ℕ} (hn : 1 ≤ n) :
    let _ : Fintype (LinearSubspaceK F n (n - 1)) := fintypeLinearSubspaceK F n (n - 1)
    (Fintype.card (LinearSubspaceK F n (n - 1)) : ℝ) =
      ((Fintype.card F : ℝ) ^ n - 1) / ((Fintype.card F : ℝ) - 1) := by
  intro _
  rw [card_linearSubspaceK, qBinom_pred_eq_one (card_field_ge_two F) hn]

section QBinomCounting

variable {F : Type*} [Field F] [Fintype F]

/-- At most $q + 1 \le q^2$ linear hyperplanes contain a fixed codimension-$2$ subspace
(`main.tex:697`). -/
theorem card_hyperplanes_containing_codim_two {n : ℕ} (hn : 2 ≤ n)
    (V : LinearSubspaceK F n (n - 2)) :
    let _ : Fintype (LinearSubspaceK F n (n - 1)) := fintypeLinearSubspaceK F n (n - 1)
    let _ : DecidablePred (fun W : LinearSubspaceK F n (n - 1) ↦ V.1 ≤ W.1) := Classical.decPred _
    ((Finset.univ.filter fun W : LinearSubspaceK F n (n - 1) ↦ V.1 ≤ W.1).card : ℝ) ≤
      (Fintype.card F : ℝ) ^ 2 := by
  classical
  intro _ _
  let _ : Fintype (LinearSubspaceK F (n - (n - 2)) (n - 1 - (n - 2))) :=
    fintypeLinearSubspaceK F (n - (n - 2)) (n - 1 - (n - 2))
  have hcnt := card_linearSubspaceK_containing V (by omega : n - 2 ≤ n - 1)
  have hcnt' : (Finset.univ.filter fun W : LinearSubspaceK F n (n - 1) ↦ V.1 ≤ W.1).card =
      Fintype.card (LinearSubspaceK F (n - (n - 2)) (n - 1 - (n - 2))) := by
    convert hcnt
  rw [hcnt', card_linearSubspaceK]
  have h1 : n - (n - 2) = 2 := by omega
  have h2 : (n - 1) - (n - 2) = 1 := by omega
  rw [h1, h2, qBinom_one (by omega)]
  have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast card_field_ge_two F
  have hq_sub : (Fintype.card F : ℝ) - 1 ≠ 0 := by linarith
  have hnum : (Fintype.card F : ℝ) ^ 2 - 1 =
      ((Fintype.card F : ℝ) + 1) * ((Fintype.card F : ℝ) - 1) := by ring
  rw [hnum, mul_div_cancel_right₀ _ hq_sub]
  nlinarith

/-- At most $q^2 + q + 1 \le q^3$ linear hyperplanes contain a fixed codimension-$3$ subspace
(`main.tex:730`). -/
theorem card_hyperplanes_containing_codim_three {n : ℕ} (hn : 3 ≤ n)
    (V : LinearSubspaceK F n (n - 3)) :
    let _ : Fintype (LinearSubspaceK F n (n - 1)) := fintypeLinearSubspaceK F n (n - 1)
    let _ : DecidablePred (fun W : LinearSubspaceK F n (n - 1) ↦ V.1 ≤ W.1) := Classical.decPred _
    ((Finset.univ.filter fun W : LinearSubspaceK F n (n - 1) ↦ V.1 ≤ W.1).card : ℝ) ≤
      (Fintype.card F : ℝ) ^ 3 := by
  classical
  intro _ _
  let _ : Fintype (LinearSubspaceK F (n - (n - 3)) (n - 1 - (n - 3))) :=
    fintypeLinearSubspaceK F (n - (n - 3)) (n - 1 - (n - 3))
  have hcnt := card_linearSubspaceK_containing V (by omega : n - 3 ≤ n - 1)
  have hcnt' : (Finset.univ.filter fun W : LinearSubspaceK F n (n - 1) ↦ V.1 ≤ W.1).card =
      Fintype.card (LinearSubspaceK F (n - (n - 3)) (n - 1 - (n - 3))) := by
    convert hcnt
  rw [hcnt', card_linearSubspaceK]
  have h1 : n - (n - 3) = 3 := by omega
  have h2 : (n - 1) - (n - 3) = 2 := by omega
  rw [h1, h2, qBinom_pred_eq_one (card_field_ge_two F) (by omega)]
  have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast card_field_ge_two F
  have hq_sub : (Fintype.card F : ℝ) - 1 ≠ 0 := by linarith
  have hnum : (Fintype.card F : ℝ) ^ 3 - 1 =
      ((Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ) + 1) * ((Fintype.card F : ℝ) - 1) := by
    ring
  rw [hnum, mul_div_cancel_right₀ _ hq_sub]
  nlinarith

/-- Ratio identity for `qBinom q (n - 1) t / qBinom q n t` (`main.tex:825`):
`\binom{n-1}{t}_q / \binom{n}{t}_q = q^{-t} (q^n - q^t) / (q^n - 1)`. -/
theorem qBinom_pred_div_qBinom {q n t : ℕ} (hq : 2 ≤ q) (ht : t + 1 ≤ n) :
    qBinom q (n - 1) t / qBinom q n t =
      ((q : ℝ) ^ n - (q : ℝ) ^ t) / ((q : ℝ) ^ t * ((q : ℝ) ^ n - 1)) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hn1 : 1 ≤ n := by omega
  rw [qBinom_of_le (by omega : t ≤ n - 1), qBinom_of_le (by omega : t ≤ n)]
  have hdiv : (∏ i ∈ Finset.range t, ((q : ℝ) ^ (n - 1) - (q : ℝ) ^ i) /
        ((q : ℝ) ^ t - (q : ℝ) ^ i)) /
      (∏ i ∈ Finset.range t, ((q : ℝ) ^ n - (q : ℝ) ^ i) / ((q : ℝ) ^ t - (q : ℝ) ^ i)) =
      (∏ i ∈ Finset.range t, ((q : ℝ) ^ (n - 1) - (q : ℝ) ^ i)) /
      (∏ i ∈ Finset.range t, ((q : ℝ) ^ n - (q : ℝ) ^ i)) := by
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
    have hden_ne : ∏ i ∈ Finset.range t, ((q : ℝ) ^ t - (q : ℝ) ^ i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
        have := pow_lt_pow_right₀ hq1 (Finset.mem_range.mp hi); linarith
    exact div_div_div_cancel_right₀ hden_ne _ _
  rw [hdiv]
  have hscale : (q : ℝ) ^ t * ∏ i ∈ Finset.range t, ((q : ℝ) ^ (n - 1) - (q : ℝ) ^ i) =
      ∏ i ∈ Finset.range t, ((q : ℝ) ^ n - (q : ℝ) ^ (i + 1)) := by
    have hqt_prod : (q : ℝ) ^ t = ∏ _i ∈ Finset.range t, (q : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hqt_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpow : (q : ℝ) ^ n = (q : ℝ) * (q : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn1]
    rw [hpow, pow_succ', mul_sub]
  have htelescope : (∏ i ∈ Finset.range t, ((q : ℝ) ^ n - (q : ℝ) ^ (i + 1))) *
      ((q : ℝ) ^ n - 1) =
      (∏ i ∈ Finset.range t, ((q : ℝ) ^ n - (q : ℝ) ^ i)) * ((q : ℝ) ^ n - (q : ℝ) ^ t) := by
    have h1 : ∏ i ∈ Finset.range (t + 1), ((q : ℝ) ^ n - (q : ℝ) ^ i) =
        ((q : ℝ) ^ n - 1) * ∏ i ∈ Finset.range t, ((q : ℝ) ^ n - (q : ℝ) ^ (i + 1)) := by
      rw [Finset.prod_range_succ']; simp [mul_comm]
    have h2 : ∏ i ∈ Finset.range (t + 1), ((q : ℝ) ^ n - (q : ℝ) ^ i) =
        (∏ i ∈ Finset.range t, ((q : ℝ) ^ n - (q : ℝ) ^ i)) * ((q : ℝ) ^ n - (q : ℝ) ^ t) :=
      Finset.prod_range_succ _ _
    linarith
  have hden1 : ∏ i ∈ Finset.range t, ((q : ℝ) ^ n - (q : ℝ) ^ i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
      have := pow_lt_pow_right₀ hq1 ((Finset.mem_range.mp hi).trans_le (by omega : t ≤ n))
      linarith
  have hden2 : (q : ℝ) ^ n - 1 ≠ 0 := by
    have := one_lt_pow₀ hq1 (by omega : n ≠ 0); linarith
  have hqt : (q : ℝ) ^ t ≠ 0 := pow_ne_zero _ hq0
  rw [div_eq_div_iff hden1 (mul_ne_zero hqt hden2)]
  calc
    (∏ i ∈ Finset.range t, ((q : ℝ) ^ (n - 1) - (q : ℝ) ^ i)) *
        ((q : ℝ) ^ t * ((q : ℝ) ^ n - 1))
      = ((q : ℝ) ^ t * ∏ i ∈ Finset.range t, ((q : ℝ) ^ (n - 1) - (q : ℝ) ^ i)) *
          ((q : ℝ) ^ n - 1) := by ring
    _ = (∏ i ∈ Finset.range t, ((q : ℝ) ^ n - (q : ℝ) ^ (i + 1))) * ((q : ℝ) ^ n - 1) := by
          rw [hscale]
    _ = (∏ i ∈ Finset.range t, ((q : ℝ) ^ n - (q : ℝ) ^ i)) * ((q : ℝ) ^ n - (q : ℝ) ^ t) :=
          htelescope
    _ = ((q : ℝ) ^ n - (q : ℝ) ^ t) * ∏ i ∈ Finset.range t, ((q : ℝ) ^ n - (q : ℝ) ^ i) := by
          ring

/-- Lower bound $p_1 = \binom{n-1}{t}_q / \binom{n}{t}_q \ge \frac{1}{2 q^t}$ for $t + 1 \le n$
(`main.tex:825`). -/
theorem qBinom_pred_div_qBinom_ge {q n t : ℕ} (hq : 2 ≤ q) (ht : t + 1 ≤ n) :
    1 / (2 * (q : ℝ) ^ t) ≤ qBinom q (n - 1) t / qBinom q n t := by
  rw [qBinom_pred_div_qBinom hq ht]
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqt_pos : (0 : ℝ) < (q : ℝ) ^ t := by positivity
  have hqn_gt : (1 : ℝ) < (q : ℝ) ^ n := one_lt_pow₀ (by linarith) (by omega)
  have hpow : 2 * (q : ℝ) ^ t ≤ (q : ℝ) ^ n := by
    calc
      2 * (q : ℝ) ^ t ≤ (q : ℝ) * (q : ℝ) ^ t := by gcongr
      _ = (q : ℝ) ^ (t + 1) := (pow_succ' _ _).symm
      _ ≤ (q : ℝ) ^ n := pow_le_pow_right₀ (by linarith) ht
  rw [div_le_div_iff₀ (by positivity) (mul_pos hqt_pos (by linarith))]
  nlinarith

/-- Second-moment inequality $p_2 \le p_1^2$ (`main.tex:817`):
`\binom{n-2}{t}_q / \binom{n}{t}_q \le (\binom{n-1}{t}_q / \binom{n}{t}_q)^2`. -/
theorem qBinom_sub_two_div_le_sq {q n t : ℕ} (hq : 2 ≤ q) (ht : t + 1 ≤ n) (hn : 2 ≤ n) :
    qBinom q (n - 2) t / qBinom q n t ≤ (qBinom q (n - 1) t / qBinom q n t) ^ 2 := by
  by_cases htn : t + 2 ≤ n
  · have hp1_pos : 0 < qBinom q (n - 1) t := qBinom_pos hq (by omega)
    have hpn_pos : 0 < qBinom q n t := qBinom_pos hq (by omega)
    have hfac : qBinom q (n - 2) t / qBinom q n t =
        (qBinom q (n - 2) t / qBinom q (n - 1) t) * (qBinom q (n - 1) t / qBinom q n t) := by
      field_simp
    rw [hfac, sq]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hp1_pos.le hpn_pos.le)
    have h1 := qBinom_pred_div_qBinom (n := n - 1) (t := t) hq (by omega)
    have h2 := qBinom_pred_div_qBinom (n := n) (t := t) hq ht
    rw [show n - 1 - 1 = n - 2 by omega] at h1
    rw [h1, h2]
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hqt_pos : (0 : ℝ) < (q : ℝ) ^ t := by positivity
    have hqnm1 : (1 : ℝ) < (q : ℝ) ^ (n - 1) := one_lt_pow₀ hq1 (by omega)
    have hqn : (1 : ℝ) < (q : ℝ) ^ n := one_lt_pow₀ hq1 (by omega)
    have hpow_le : (q : ℝ) ^ (n - 1) ≤ (q : ℝ) ^ n := pow_le_pow_right₀ (by linarith) (by omega)
    have hqt_ge : (1 : ℝ) ≤ (q : ℝ) ^ t := one_le_pow₀ (by linarith)
    rw [div_le_div_iff₀ (mul_pos hqt_pos (by linarith)) (mul_pos hqt_pos (by linarith))]
    have hdiff : ((q : ℝ) ^ n - (q : ℝ) ^ t) * ((q : ℝ) ^ (n - 1) - 1) -
        ((q : ℝ) ^ (n - 1) - (q : ℝ) ^ t) * ((q : ℝ) ^ n - 1) =
        ((q : ℝ) ^ n - (q : ℝ) ^ (n - 1)) * ((q : ℝ) ^ t - 1) := by ring
    have hnonneg : 0 ≤ ((q : ℝ) ^ n - (q : ℝ) ^ t) * ((q : ℝ) ^ (n - 1) - 1) -
        ((q : ℝ) ^ (n - 1) - (q : ℝ) ^ t) * ((q : ℝ) ^ n - 1) := by
      rw [hdiff]; exact mul_nonneg (by linarith) (by linarith)
    nlinarith
  · rw [qBinom_of_gt (by omega : n - 2 < t), zero_div]
    exact sq_nonneg _

end QBinomCounting

section AffineInvarianceAPI

variable {F : Type*} [Field F]

/-- Any two injective linear maps $L_1, L_2 : \mathbb{F}^k \to \mathbb{F}^n$ are intertwined by a
linear automorphism $A : \mathbb{F}^n \simeq_l \mathbb{F}^n$ with $A \circ L_1 = L_2$. -/
theorem exists_linearEquiv_comp_eq {n k : ℕ} (L₁ L₂ : (Fin k → F) →ₗ[F] (Fin n → F))
    (h₁ : Function.Injective L₁) (h₂ : Function.Injective L₂) :
    ∃ A : (Fin n → F) ≃ₗ[F] (Fin n → F), ∀ z, A (L₁ z) = L₂ z := by
  let W₁ := LinearMap.range L₁
  let W₂ := LinearMap.range L₂
  obtain ⟨U₁, hU₁⟩ := Submodule.exists_isCompl W₁
  obtain ⟨U₂, hU₂⟩ := Submodule.exists_isCompl W₂
  have hfinW₁ : Module.finrank F W₁ = k := by
    rw [LinearMap.finrank_range_of_inj h₁, Module.finrank_pi, Fintype.card_fin]
  have hfinW₂ : Module.finrank F W₂ = k := by
    rw [LinearMap.finrank_range_of_inj h₂, Module.finrank_pi, Fintype.card_fin]
  have hfinU₁ : Module.finrank F U₁ = Module.finrank F U₂ := by
    have ha₁ := Submodule.finrank_add_eq_of_isCompl hU₁
    have ha₂ := Submodule.finrank_add_eq_of_isCompl hU₂
    omega
  let eW : W₁ ≃ₗ[F] W₂ :=
    (LinearEquiv.ofInjective L₁ h₁).symm.trans (LinearEquiv.ofInjective L₂ h₂)
  let eU : U₁ ≃ₗ[F] U₂ := LinearEquiv.ofFinrankEq U₁ U₂ hfinU₁
  let A : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    (Submodule.prodEquivOfIsCompl W₁ U₁ hU₁).symm.trans
      ((eW.prodCongr eU).trans (Submodule.prodEquivOfIsCompl W₂ U₂ hU₂))
  refine ⟨A, fun z ↦ ?_⟩
  have hmem : L₁ z ∈ W₁ := LinearMap.mem_range_self L₁ z
  have hpair : (Submodule.prodEquivOfIsCompl W₁ U₁ hU₁).symm (L₁ z) = (⟨L₁ z, hmem⟩, 0) := by
    apply (Submodule.prodEquivOfIsCompl W₁ U₁ hU₁).injective
    rw [LinearEquiv.apply_symm_apply]
    change L₁ z = (L₁ z : Fin n → F) + 0
    simp
  simp only [A, LinearEquiv.trans_apply, hpair, LinearEquiv.prodCongr_apply, map_zero]
  change ((eW ⟨L₁ z, hmem⟩ : W₂) : Fin n → F) + (0 : Fin n → F) = L₂ z
  rw [add_zero]
  have hinv : (LinearEquiv.ofInjective L₁ h₁).symm ⟨L₁ z, hmem⟩ = z :=
    (LinearEquiv.ofInjective L₁ h₁).symm_apply_apply z
  simp [eW, hinv]
  rfl

/-- Every (possibly non-invertible) affine map $S : \mathbb{F}^k \to \mathbb{F}^k$ on a subspace
$W \in \mathcal{G}_k$ extends to an affine map $\tilde{S} : \mathbb{F}^n \to \mathbb{F}^n$
intertwining `linearEmbed W`. -/
theorem exists_affineMap_extend_linearEmbed {n k : ℕ} (W : LinearSubspaceK F n k)
    (S : (Fin k → F) →ᵃ[F] (Fin k → F)) :
    ∃ T : (Fin n → F) →ᵃ[F] (Fin n → F), ∀ z, T (linearEmbed W z) = linearEmbed W (S z) := by
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl W.1
  let projW : (Fin n → F) →ₗ[F] W.1 :=
    (LinearMap.fst F W.1 U).comp (Submodule.prodEquivOfIsCompl W.1 U hU).symm.toLinearMap
  have hproj : ∀ z, projW (linearEmbed W z) = linearParam W z := fun z ↦ by
    have hpair : (Submodule.prodEquivOfIsCompl W.1 U hU).symm (linearEmbed W z) =
        (linearParam W z, 0) := by
      apply (Submodule.prodEquivOfIsCompl W.1 U hU).injective
      rw [LinearEquiv.apply_symm_apply, linearEmbed_apply]
      change ((linearParam W z : W.1) : Fin n → F) = ((linearParam W z : W.1) : Fin n → F) + 0
      simp
    change (LinearMap.fst F W.1 U)
      ((Submodule.prodEquivOfIsCompl W.1 U hU).symm (linearEmbed W z)) = linearParam W z
    rw [hpair]
    rfl
  let L : (Fin n → F) →ₗ[F] (Fin n → F) :=
    (linearEmbed W).comp (S.linear.comp ((linearParam W).symm.toLinearMap.comp projW))
  let T : (Fin n → F) →ᵃ[F] (Fin n → F) :=
    { toFun := fun x ↦ L x + linearEmbed W (S 0)
      linear := L
      map_vadd' := fun p v ↦ by simp only [vadd_eq_add, map_add]; abel }
  refine ⟨T, fun z ↦ ?_⟩
  simp only [T, AffineMap.coe_mk, L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hproj,
    LinearEquiv.symm_apply_apply, ← map_add]
  congr 1
  have hS := S.map_vadd 0 z
  simpa [vadd_eq_add] using hS.symm

/-- For an affine-invariant family $\mathcal{C}_n$, precomposition with any linear equivalence
leaves $\mathcal{C}_n$ invariant. -/
theorem IsAffineInvariant.comp_linearEquiv {n : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) {f : (Fin n → F) → F} (hf : f ∈ C)
    (A : (Fin n → F) ≃ₗ[F] (Fin n → F)) : (f ∘ A) ∈ C :=
  (isAffineInvariant_iff C).mp hC f hf A.toLinearMap.toAffineMap

/-- For an affine-invariant family $\mathcal{C}_n$, its $k$-dimensional restriction $\mathcal{C}_k$
is also affine-invariant (`main.tex:400`). -/
theorem restrictedFamily_isAffineInvariant {n k : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) : IsAffineInvariant (restrictedFamily C k) := by
  rw [isAffineInvariant_iff]
  intro g hg S
  obtain ⟨f, hf, W, rfl⟩ := mem_restrictedFamily_iff.mp hg
  obtain ⟨T, hT⟩ := exists_affineMap_extend_linearEmbed W S
  refine mem_restrictedFamily_iff.mpr ⟨f ∘ T, (isAffineInvariant_iff C).mp hC f hf T, W, ?_⟩
  ext z
  simp [restrictLinear_apply, hT]

/-- Coordinate-free characterization of membership in `restrictedFamily C k` for an
affine-invariant family `C`: `f|_W ∈ C_k` iff there exists `g ∈ C` agreeing with `f` on `W`. -/
theorem restrictLinear_mem_restrictedFamily_iff {n k : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (f : (Fin n → F) → F) (W : LinearSubspaceK F n k) :
    restrictLinear f W ∈ restrictedFamily C k ↔ ∃ g ∈ C, ∀ x ∈ W.1, f x = g x := by
  constructor
  · intro h
    obtain ⟨g, hg, U, hEq⟩ := mem_restrictedFamily_iff.mp h
    obtain ⟨A, hA⟩ := exists_linearEquiv_comp_eq (linearEmbed W) (linearEmbed U)
      (linearEmbed_injective W) (linearEmbed_injective U)
    refine ⟨g ∘ A, hC.comp_linearEquiv hg A, fun x hx ↦ ?_⟩
    let z := (linearParam W).symm ⟨x, hx⟩
    have hxz : linearEmbed W z = x := by simp [z, linearEmbed_apply]
    have hfz := congrFun hEq z
    rw [restrictLinear_apply, restrictLinear_apply] at hfz
    rw [← hxz, hfz, Function.comp_apply, hA z]
  · rintro ⟨g, hg, hagree⟩
    refine mem_restrictedFamily_iff.mpr ⟨g, hg, W, ?_⟩
    ext z
    rw [restrictLinear_apply, restrictLinear_apply]
    exact hagree (linearEmbed W z) (by rw [linearEmbed_apply]; exact (linearParam W z).2)

/-- For an affine-invariant family `C`, membership `f ∘ L ∈ restrictedFamily C k` holds for ANY
injective linear map `L : (Fin k → F) →ₗ[F] (Fin n → F)` iff it holds for `restrictLinear f` on
the range of `L`. -/
theorem comp_inj_mem_restrictedFamily_iff {n k : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (f : (Fin n → F) → F)
    (L : (Fin k → F) →ₗ[F] (Fin n → F)) (hL : Function.Injective L) :
    (f ∘ L) ∈ restrictedFamily C k ↔
      restrictLinear f ⟨LinearMap.range L, by
        rw [LinearMap.finrank_range_of_inj hL, Module.finrank_pi, Fintype.card_fin]⟩ ∈
        restrictedFamily C k := by
  let W : LinearSubspaceK F n k := ⟨LinearMap.range L, by
    rw [LinearMap.finrank_range_of_inj hL, Module.finrank_pi, Fintype.card_fin]⟩
  let e : (Fin k → F) ≃ₗ[F] (Fin k → F) :=
    (LinearEquiv.ofInjective L hL).trans (linearParam W).symm
  have he : ∀ z, linearEmbed W (e z) = L z := fun z ↦ by
    simp [e, linearEmbed_apply]
  have hCk := restrictedFamily_isAffineInvariant (k := k) hC
  constructor
  · intro h
    have h' := hCk.comp_linearEquiv h e.symm
    convert h' using 1
    ext z
    rw [restrictLinear_apply, Function.comp_apply, Function.comp_apply, ← he (e.symm z)]
    simp [W]
  · intro h
    have h' := hCk.comp_linearEquiv h e
    convert h' using 1
    ext z
    rw [Function.comp_apply, Function.comp_apply, restrictLinear_apply, he]

/-- Iterated restriction consistency: `(C_m)_k = C_k` for affine-invariant `C` and `k ≤ m ≤ n`. -/
theorem restrictedFamily_restrictedFamily {n m k : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (hkm : k ≤ m) (hmn : m ≤ n) :
    restrictedFamily (restrictedFamily C m) k = restrictedFamily C k := by
  ext h
  constructor
  · intro hh
    obtain ⟨g, hg, U, rfl⟩ := mem_restrictedFamily_iff.mp hh
    obtain ⟨f, hf, W, rfl⟩ := mem_restrictedFamily_iff.mp hg
    let L : (Fin k → F) →ₗ[F] (Fin n → F) := (linearEmbed W).comp (linearEmbed U)
    have hL : Function.Injective L := (linearEmbed_injective W).comp (linearEmbed_injective U)
    have heq : restrictLinear (restrictLinear f W) U = f ∘ L := by
      ext z; simp [restrictLinear_apply, L]
    rw [heq, comp_inj_mem_restrictedFamily_iff hC f L hL]
    exact mem_restrictedFamily_iff.mpr ⟨f, hf, ⟨LinearMap.range L, by
      rw [LinearMap.finrank_range_of_inj hL, Module.finrank_pi, Fintype.card_fin]⟩, rfl⟩
  · intro hh
    obtain ⟨f, hf, V, rfl⟩ := mem_restrictedFamily_iff.mp hh
    -- Extend `V` to an `m`-dimensional subspace `W` using a complement of `V`
    obtain ⟨U₀, hU₀⟩ := Submodule.exists_isCompl V.1
    have hfinU₀ : Module.finrank F U₀ = n - k := by
      have ha := Submodule.finrank_add_eq_of_isCompl hU₀
      rw [V.2, Module.finrank_pi, Fintype.card_fin] at ha
      omega
    let bU₀ := Module.finBasisOfFinrankEq F U₀ hfinU₀
    let S_sub : Submodule F (Fin n → F) :=
      Submodule.span F (Set.range fun j : Fin (m - k) ↦
        (bU₀ ⟨j.1, by omega⟩ : Fin n → F))
    have hlinS : LinearIndependent F (fun j : Fin (m - k) ↦ (bU₀ ⟨j.1, by omega⟩ : Fin n → F)) := by
      have h1 : LinearIndependent F (fun j : Fin (m - k) ↦ bU₀ ⟨j.1, by omega⟩) :=
        bU₀.linearIndependent.comp (fun j : Fin (m - k) ↦ ⟨j.1, by omega⟩)
          (fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
      exact h1.map' U₀.subtype (LinearMap.ker_eq_bot.mpr U₀.injective_subtype)
    have hSU₀ : S_sub ≤ U₀ := Submodule.span_le.mpr (by
      rintro _ ⟨j, rfl⟩; exact (bU₀ ⟨j.1, by omega⟩).2)
    have hdisj : Disjoint V.1 S_sub := hU₀.disjoint.mono_right hSU₀
    let W : LinearSubspaceK F n m := ⟨V.1 ⊔ S_sub, by
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq V.1 S_sub
      rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, V.2, finrank_span_eq_card hlinS,
        Fintype.card_fin] at hadd
      omega⟩
    have hVW : V.1 ≤ W.1 := le_sup_left
    let U : LinearSubspaceK F m k :=
      ⟨(V.1.comap W.1.subtype).map (linearParam W).symm.toLinearMap, by
        rw [LinearEquiv.finrank_map_eq]
        have hmap : (V.1.comap W.1.subtype).map W.1.subtype = V.1 := by
          rw [Submodule.map_comap_eq_of_le]; simpa [Submodule.range_subtype] using hVW
        calc
          Module.finrank F (V.1.comap W.1.subtype)
            = Module.finrank F ((V.1.comap W.1.subtype).map W.1.subtype) :=
              (finrank_map_of_inj W.1.subtype W.1.injective_subtype _).symm
          _ = Module.finrank F V.1 := by rw [hmap]
          _ = k := V.2⟩
    have hU_range : LinearMap.range ((linearEmbed W).comp (linearEmbed U)) = V.1 := by
      ext x
      simp only [LinearMap.mem_range, LinearMap.comp_apply]
      constructor
      · rintro ⟨z, rfl⟩
        have hz : linearEmbed U z ∈ U.1 := by
          rw [linearEmbed_apply]; exact (linearParam U z).2
        rcases Submodule.mem_map.mp hz with ⟨y, hy, hyEq⟩
        have hy' : (linearParam W) (linearEmbed U z) = y := by
          rw [← hyEq]; simp
        rw [linearEmbed_apply, hy']
        exact hy
      · intro hx
        have hxU : (linearParam W).symm ⟨x, hVW hx⟩ ∈ U.1 :=
          Submodule.mem_map.mpr ⟨⟨x, hVW hx⟩, hx, rfl⟩
        refine ⟨(linearParam U).symm ⟨(linearParam W).symm ⟨x, hVW hx⟩, hxU⟩, ?_⟩
        simp [linearEmbed_apply]
    have hL_inj : Function.Injective ((linearEmbed W).comp (linearEmbed U)) :=
      (linearEmbed_injective W).comp (linearEmbed_injective U)
    have hmem : restrictLinear (restrictLinear f W) U ∈ restrictedFamily (restrictedFamily C m) k :=
      mem_restrictedFamily_iff.mpr
        ⟨restrictLinear f W, mem_restrictedFamily_iff.mpr ⟨f, hf, W, rfl⟩, U, rfl⟩
    let L₁ := linearEmbed V
    let L₂ := (linearEmbed W).comp (linearEmbed U)
    have heq_range : LinearMap.range L₁ = LinearMap.range L₂ := by
      rw [range_linearEmbed, hU_range]
    let e : (Fin k → F) ≃ₗ[F] (Fin k → F) :=
      (LinearEquiv.ofInjective L₁ (linearEmbed_injective V)).trans
        ((LinearEquiv.ofEq _ _ heq_range).trans (LinearEquiv.ofInjective L₂ hL_inj).symm)
    have he : ∀ z, L₂ (e z) = L₁ z := fun z ↦ by
      have h1 : ((LinearEquiv.ofInjective L₂ hL_inj) (e z) : Fin n → F) = L₁ z := by
        simp [e]
      exact h1
    have hCmk := restrictedFamily_isAffineInvariant (k := k)
      (restrictedFamily_isAffineInvariant (k := m) hC)
    have hfin := hCmk.comp_linearEquiv hmem e
    convert hfin using 1
    ext z
    rw [Function.comp_apply, restrictLinear_apply, restrictLinear_apply, restrictLinear_apply]
    exact (congrArg f (he z)).symm

/-- Distance to an affine-invariant family is invariant under linear automorphisms. -/
theorem distToFamily_comp_linearEquiv [Fintype F] {n : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (f : (Fin n → F) → F) (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    distToFamily (f ∘ e) C = distToFamily f C := by
  rw [distToFamily_eq_sInf, distToFamily_eq_sInf]
  congr 1
  ext d
  simp only [Set.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g ∘ e.symm, hC.comp_linearEquiv hg e.symm, ?_⟩
    have h1 := relHammingDist_comp_equiv e.toEquiv f (g ∘ e.symm)
    have h2 : (g ∘ e.symm) ∘ e.toEquiv = g := by ext x; simp
    rw [h2] at h1
    exact h1.symm
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g ∘ e, hC.comp_linearEquiv hg e, relHammingDist_comp_equiv e.toEquiv f g⟩

/-- Sample-based rejection probability for an affine-invariant family is invariant under linear
automorphisms. -/
theorem sampleBasedRejectProb_comp_linearEquiv [Fintype F] {n : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (Q : ℕ) (f : (Fin n → F) → F)
    (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    sampleBasedRejectProb C Q (f ∘ e) = sampleBasedRejectProb C Q f := by
  classical
  rw [sampleBasedRejectProb_eq_div, sampleBasedRejectProb_eq_div]
  congr 1
  apply congrArg (Nat.cast (R := ℝ))
  refine Finset.card_bij (fun S _ ↦ fun i ↦ e (S i)) (fun S hS ↦ ?_)
    (fun S₁ _ S₂ _ h ↦ ?_) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    rintro ⟨g, hg, hagree⟩
    exact hS ⟨g ∘ e, hC.comp_linearEquiv hg e, fun i ↦ hagree i⟩
  · ext i j
    exact congrFun (e.injective (congrFun h i)) j
  · intro S hS
    refine ⟨fun i ↦ e.symm (S i), ?_, by ext i; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    rintro ⟨g, hg, hagree⟩
    refine hS ⟨g ∘ e.symm, hC.comp_linearEquiv hg e.symm, fun i ↦ ?_⟩
    simpa [Function.comp_apply] using hagree i

/-- **Hyperplane Decomposition Identity** (`eq: decomp rej`, `main.tex:1161`):
for an affine-invariant family $\mathcal{C}_n$ and $k + 1 \le n$,
$\Pr[\mathcal{T}_k^f \text{ rejects}] =
\mathbb{E}_{W \in \mathcal{G}_{n-1}}[\Pr[\mathcal{T}_k^{f|_W} \text{ rejects}]]$. -/
theorem semiSampleRejectProb_eq_avg_hyperplanes [Fintype F] {n k Q : ℕ}
    {C : Set ((Fin n → F) → F)} (hC : IsAffineInvariant C) (hkn : k + 1 ≤ n)
    (f : (Fin n → F) → F) :
    let _ : Fintype (LinearSubspaceK F n (n - 1)) := fintypeLinearSubspaceK F n (n - 1)
    semiSampleRejectProb C k Q f =
      (∑ W : LinearSubspaceK F n (n - 1),
          semiSampleRejectProb (restrictedFamily C (n - 1)) k Q (restrictLinear f W)) /
        (Fintype.card (LinearSubspaceK F n (n - 1)) : ℝ) := by
  classical
  intro _
  let _ : Fintype (LinearSubspaceK F n k) := fintypeLinearSubspaceK F n k
  let _ : Fintype (LinearSubspaceK F (n - 1) k) := fintypeLinearSubspaceK F (n - 1) k
  have hC_restr : restrictedFamily (restrictedFamily C (n - 1)) k = restrictedFamily C k :=
    restrictedFamily_restrictedFamily hC (by omega) (by omega)
  have hCk : IsAffineInvariant (restrictedFamily C k) := restrictedFamily_isAffineInvariant hC
  have hinner : ∀ W : LinearSubspaceK F n (n - 1),
      ∑ U : LinearSubspaceK F (n - 1) k,
        sampleBasedRejectProb (restrictedFamily (restrictedFamily C (n - 1)) k) Q
          (restrictLinear (restrictLinear f W) U) =
      ∑ A ∈ Finset.univ.filter (fun A : LinearSubspaceK F n k ↦ A.1 ≤ W.1),
        sampleBasedRejectProb (restrictedFamily C k) Q (restrictLinear f A) := by
    intro W
    rw [hC_restr]
    let emb : LinearSubspaceK F (n - 1) k → LinearSubspaceK F n k := fun U ↦
      ⟨U.1.map (linearEmbed W), by
        rw [finrank_map_of_inj (linearEmbed W) (linearEmbed_injective W), U.2]⟩
    refine Finset.sum_bij (fun U _ ↦ emb U) (fun U _ ↦ ?_) (fun U₁ _ U₂ _ h ↦ ?_) ?_ ?_
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
      rcases Submodule.mem_map.mp hx with ⟨z, -, rfl⟩
      rw [linearEmbed_apply]
      exact (linearParam W z).2
    · apply Subtype.ext
      have hmap : U₁.1.map (linearEmbed W) = U₂.1.map (linearEmbed W) := congrArg Subtype.val h
      exact Submodule.map_injective_of_injective (linearEmbed_injective W) hmap
    · intro A hA
      have hAW : A.1 ≤ W.1 := (Finset.mem_filter.mp hA).2
      let U : LinearSubspaceK F (n - 1) k :=
        ⟨(A.1.comap W.1.subtype).map (linearParam W).symm.toLinearMap, by
          rw [LinearEquiv.finrank_map_eq]
          have hmap : (A.1.comap W.1.subtype).map W.1.subtype = A.1 := by
            rw [Submodule.map_comap_eq_of_le]; simpa [Submodule.range_subtype] using hAW
          calc
            Module.finrank F (A.1.comap W.1.subtype)
              = Module.finrank F ((A.1.comap W.1.subtype).map W.1.subtype) :=
                (finrank_map_of_inj W.1.subtype W.1.injective_subtype _).symm
            _ = Module.finrank F A.1 := by rw [hmap]
            _ = k := A.2⟩
      refine ⟨U, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      ext x
      simp only [emb, U, Submodule.mem_map, Submodule.mem_comap, linearEmbed_apply,
        LinearEquiv.coe_toLinearMap, Submodule.coe_subtype]
      constructor
      · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
      · intro hx
        exact ⟨(linearParam W).symm ⟨x, hAW hx⟩, ⟨⟨x, hAW hx⟩, hx, rfl⟩, by simp⟩
    · intro U _
      let L₁ := (linearEmbed W).comp (linearEmbed U)
      let L₂ := linearEmbed (emb U)
      have hL₁ : Function.Injective L₁ := (linearEmbed_injective W).comp (linearEmbed_injective U)
      have hL₂ : Function.Injective L₂ := linearEmbed_injective (emb U)
      have hrange : LinearMap.range L₁ = LinearMap.range L₂ := by
        rw [range_linearEmbed]
        ext x
        simp only [emb, L₁, LinearMap.mem_range, LinearMap.comp_apply, Submodule.mem_map]
        constructor
        · rintro ⟨z, rfl⟩
          exact ⟨linearEmbed U z, by rw [linearEmbed_apply]; exact (linearParam U z).2, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨(linearParam U).symm ⟨y, hy⟩, by simp [linearEmbed_apply]⟩
      let e : (Fin k → F) ≃ₗ[F] (Fin k → F) :=
        (LinearEquiv.ofInjective L₁ hL₁).trans
          ((LinearEquiv.ofEq _ _ hrange).trans (LinearEquiv.ofInjective L₂ hL₂).symm)
      have he : ∀ z, L₂ (e z) = L₁ z := fun z ↦ by
        have h1 : ((LinearEquiv.ofInjective L₂ hL₂) (e z) : Fin n → F) = L₁ z := by
          simp [e]
        exact h1
      have hfEq : restrictLinear (restrictLinear f W) U = (restrictLinear f (emb U)) ∘ e := by
        ext z
        rw [restrictLinear_apply, restrictLinear_apply, Function.comp_apply, restrictLinear_apply]
        exact congrArg f (he z).symm
      rw [hfEq, sampleBasedRejectProb_comp_linearEquiv hCk Q (restrictLinear f (emb U)) e]
  rw [semiSampleRejectProb_eq_div]
  simp_rw [semiSampleRejectProb_eq_div, hinner]
  have hsum_div :
      (∑ W : LinearSubspaceK F n (n - 1),
        (∑ A ∈ Finset.univ.filter (fun A : LinearSubspaceK F n k ↦ A.1 ≤ W.1),
          sampleBasedRejectProb (restrictedFamily C k) Q (restrictLinear f A)) /
          (Fintype.card (LinearSubspaceK F (n - 1) k) : ℝ)) /
        (Fintype.card (LinearSubspaceK F n (n - 1)) : ℝ) =
      (∑ W : LinearSubspaceK F n (n - 1),
        ∑ A ∈ Finset.univ.filter (fun A : LinearSubspaceK F n k ↦ A.1 ≤ W.1),
          sampleBasedRejectProb (restrictedFamily C k) Q (restrictLinear f A)) /
        ((Fintype.card (LinearSubspaceK F (n - 1) k) : ℝ) *
          (Fintype.card (LinearSubspaceK F n (n - 1)) : ℝ)) := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, mul_assoc, ← mul_inv]
  rw [hsum_div]
  have hswap :
      ∑ W : LinearSubspaceK F n (n - 1),
        ∑ A ∈ Finset.univ.filter (fun A : LinearSubspaceK F n k ↦ A.1 ≤ W.1),
          sampleBasedRejectProb (restrictedFamily C k) Q (restrictLinear f A) =
      ∑ A : LinearSubspaceK F n k,
        ((Finset.univ.filter fun W : LinearSubspaceK F n (n - 1) ↦ A.1 ≤ W.1).card : ℝ) *
          sampleBasedRejectProb (restrictedFamily C k) Q (restrictLinear f A) := by
    trans ∑ W : LinearSubspaceK F n (n - 1), ∑ A : LinearSubspaceK F n k,
        if A.1 ≤ W.1 then sampleBasedRejectProb (restrictedFamily C k) Q (restrictLinear f A) else 0
    · refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_filter _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hconst_cnt : ∀ A : LinearSubspaceK F n k,
      ((Finset.univ.filter fun W : LinearSubspaceK F n (n - 1) ↦ A.1 ≤ W.1).card : ℝ) =
        qBinom (Fintype.card F) (n - k) (n - 1 - k) := fun A ↦ by
    let _ : Fintype (LinearSubspaceK F (n - k) (n - 1 - k)) :=
      fintypeLinearSubspaceK F (n - k) (n - 1 - k)
    have hcnt := card_linearSubspaceK_containing A (by omega : k ≤ n - 1)
    have hcnt' : (Finset.univ.filter fun W : LinearSubspaceK F n (n - 1) ↦ A.1 ≤ W.1).card =
        Fintype.card (LinearSubspaceK F (n - k) (n - 1 - k)) := by convert hcnt
    rw [hcnt', card_linearSubspaceK]
  simp_rw [hconst_cnt, ← Finset.mul_sum]
  have hdouble :
      (Fintype.card (LinearSubspaceK F n k) : ℝ) *
        qBinom (Fintype.card F) (n - k) (n - 1 - k) =
      (Fintype.card (LinearSubspaceK F n (n - 1)) : ℝ) *
        (Fintype.card (LinearSubspaceK F (n - 1) k) : ℝ) := by
    have h1 :
        ∑ A : LinearSubspaceK F n k,
          ((Finset.univ.filter fun W : LinearSubspaceK F n (n - 1) ↦ A.1 ≤ W.1).card : ℝ) =
        ∑ W : LinearSubspaceK F n (n - 1),
          ((Finset.univ.filter fun A : LinearSubspaceK F n k ↦ A.1 ≤ W.1).card : ℝ) := by
      simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      exact Finset.sum_comm
    have hlhs : ∑ A : LinearSubspaceK F n k,
        ((Finset.univ.filter fun W : LinearSubspaceK F n (n - 1) ↦ A.1 ≤ W.1).card : ℝ) =
        (Fintype.card (LinearSubspaceK F n k) : ℝ) *
          qBinom (Fintype.card F) (n - k) (n - 1 - k) := by
      simp_rw [hconst_cnt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hrhs : ∑ W : LinearSubspaceK F n (n - 1),
        ((Finset.univ.filter fun A : LinearSubspaceK F n k ↦ A.1 ≤ W.1).card : ℝ) =
        (Fintype.card (LinearSubspaceK F n (n - 1)) : ℝ) *
          (Fintype.card (LinearSubspaceK F (n - 1) k) : ℝ) := by
      have hW_cnt : ∀ W : LinearSubspaceK F n (n - 1),
          ((Finset.univ.filter fun A : LinearSubspaceK F n k ↦ A.1 ≤ W.1).card : ℝ) =
            (Fintype.card (LinearSubspaceK F (n - 1) k) : ℝ) := fun W ↦ by
        have h := card_linearSubspaceK_contained_in (k := k) W
        exact_mod_cast (by convert h :
          (Finset.univ.filter fun A : LinearSubspaceK F n k ↦ A.1 ≤ W.1).card =
            Fintype.card (LinearSubspaceK F (n - 1) k))
      simp_rw [hW_cnt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hGk_pos : (0 : ℝ) < (Fintype.card (LinearSubspaceK F n k) : ℝ) := by
    exact_mod_cast card_linearSubspaceK_pos F (by omega : k ≤ n)
  have hGn1_pos : (0 : ℝ) < (Fintype.card (LinearSubspaceK F n (n - 1)) : ℝ) := by
    exact_mod_cast card_linearSubspaceK_pos F (by omega : n - 1 ≤ n)
  have hGn1k_pos : (0 : ℝ) < (Fintype.card (LinearSubspaceK F (n - 1) k) : ℝ) := by
    exact_mod_cast card_linearSubspaceK_pos F (by omega : k ≤ n - 1)
  rw [div_eq_div_iff (ne_of_gt hGk_pos) (ne_of_gt (mul_pos hGn1k_pos hGn1_pos))]
  calc
    (∑ A : LinearSubspaceK F n k,
        sampleBasedRejectProb (restrictedFamily C k) Q (restrictLinear f A)) *
        ((Fintype.card (LinearSubspaceK F (n - 1) k) : ℝ) *
          (Fintype.card (LinearSubspaceK F n (n - 1)) : ℝ))
      = (∑ A : LinearSubspaceK F n k,
          sampleBasedRejectProb (restrictedFamily C k) Q (restrictLinear f A)) *
          ((Fintype.card (LinearSubspaceK F n (n - 1)) : ℝ) *
            (Fintype.card (LinearSubspaceK F (n - 1) k) : ℝ)) := by ring
    _ = (∑ A : LinearSubspaceK F n k,
          sampleBasedRejectProb (restrictedFamily C k) Q (restrictLinear f A)) *
          ((Fintype.card (LinearSubspaceK F n k) : ℝ) *
            qBinom (Fintype.card F) (n - k) (n - 1 - k)) := by rw [← hdouble]
    _ = qBinom (Fintype.card F) (n - k) (n - 1 - k) *
          (∑ A : LinearSubspaceK F n k,
            sampleBasedRejectProb (restrictedFamily C k) Q (restrictLinear f A)) *
          (Fintype.card (LinearSubspaceK F n k) : ℝ) := by ring

/-- When `k = n`, the semi-sample-based tester equals the sample-based tester. -/
theorem semiSampleRejectProb_self [Fintype F] {n Q : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (f : (Fin n → F) → F) :
    semiSampleRejectProb C n Q f = sampleBasedRejectProb C Q f := by
  classical
  let _ : Fintype (LinearSubspaceK F n n) := fintypeLinearSubspaceK F n n
  let W₀ : LinearSubspaceK F n n := ⟨⊤, by rw [finrank_top, Module.finrank_pi, Fintype.card_fin]⟩
  have huniq : ∀ W : LinearSubspaceK F n n, W = W₀ := fun ⟨W, hW⟩ ↦
    Subtype.ext (Submodule.eq_top_of_finrank_eq (by rw [hW, Module.finrank_pi, Fintype.card_fin]))
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    (linearParam W₀).trans Submodule.topEquiv
  have hW₀ : ∀ z, linearEmbed W₀ z = e z := fun z ↦ by
    rw [linearEmbed_apply]
    rfl
  have hCn : restrictedFamily C n = C := by
    ext g
    have hg_eq : g = restrictLinear (g ∘ e.symm) W₀ := by
      ext z; simp [restrictLinear_apply, hW₀]
    constructor
    · intro hg
      rw [hg_eq, restrictLinear_mem_restrictedFamily_iff hC] at hg
      obtain ⟨h, hh, hagree⟩ := hg
      have heq : g ∘ e.symm = h := funext fun x ↦ hagree x trivial
      have h' := hC.comp_linearEquiv hh e
      convert h' using 1
      ext z; simp [← heq]
    · intro hg
      rw [hg_eq, restrictLinear_mem_restrictedFamily_iff hC]
      exact ⟨g ∘ e.symm, hC.comp_linearEquiv hg e.symm, fun x _ ↦ rfl⟩
  have huniv : (Finset.univ : Finset (LinearSubspaceK F n n)) = {W₀} := by
    ext W; simp [huniq W]
  have hcard1 : Fintype.card (LinearSubspaceK F n n) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨W₀, huniq⟩
  rw [semiSampleRejectProb_eq_div, huniv, Finset.sum_singleton, hcard1, Nat.cast_one, div_one, hCn]
  have hf : restrictLinear f W₀ = f ∘ e := funext fun z ↦ by simp [restrictLinear_apply, hW₀]
  rw [hf, sampleBasedRejectProb_comp_linearEquiv hC Q f e]

end AffineInvarianceAPI

end Papers.arxiv_2605_22813
