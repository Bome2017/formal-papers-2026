module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhe Liu, "An Algebraic Proof of
   Gauge-Fixing Independence", arXiv:2609.05872 (v1), https://arxiv.org/abs/2609.05872. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05872.ContractionCombinatorics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Wick Expectation and Contraction Recursions

Formalizes Definition 3.7 (Wick theorem) and Propositions 4.2, 4.3, and 4.4 of Jiuhe Liu,
"An Algebraic Proof of Gauge-Fixing Independence" (`arXiv:2609.05872v1`):

* Degree-truncated Wick homomorphisms $\langle \cdot \rangle_{k, B, P} : G^k \to
  h^{\lfloor k/2 \rfloor} A[h^{-1}]$ (`wickTrunc`), the commutative projection diagram
  (`wickTrunc_compatible`), and the induced $A$-linear Wick expectation
  $\langle \cdot \rangle_{B, P} : R \to A[[h]][h^{-1}]$ (`wickExpectation`);
* Propositions 4.2 (`wickExpectation_prod_varX_even`), 4.3
  (`wickExpectation_ghost_col_expansion`, `wickExpectation_ghost_row_expansion`), and 4.4
  (`wickExpectation_mul_ofGhost`).

## Main declarations

* `wickTrunc`, `wickTrunc_compatible`, `wickExpectation`, `laurentUpperProj_wickExpectation`:
  Definition 3.7 truncated and completed Wick expectations and commutative diagram.
* `wickExpectation_prod_varX_even`: Proposition 4.2 bosonic Wick contraction recursion.
* `wickExpectation_ghost_col_expansion`, `wickExpectation_ghost_row_expansion`:
  Proposition 4.3 fermionic Wick cofactor expansions.
* `IsPureBosonic`, `wickExpectation_mul_ofGhost`: Proposition 4.4 bosonic--fermionic factorization.

## Source correspondence

* `Algebraic_Proof_of_Gauge_Fixing_Independence.tex`:
  Definition 3.7 (lines 248--320) and Propositions 4.2--4.4 (lines 400--439) of
  `arXiv:2609.05872v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_05872

open scoped BigOperators
open FormalBRSTSeries

section WickExpectation

variable {A : Type*} [CommRing A] [Algebra ℂ A] {n m : ℕ}

/-- Ordered product $c^{t_0} \cdots c^{t_{M-1}}$ in `FormalBRSTSeries A n m`. -/
noncomputable def varCProd {M : ℕ} (t : Fin M → Fin m) : FormalBRSTSeries A n m :=
  (List.ofFn fun i ↦ (varC (t i) : FormalBRSTSeries A n m)).prod

/-- Ordered product $\bar{c}_{u_0} \cdots \bar{c}_{u_{M-1}}$ in `FormalBRSTSeries A n m`. -/
noncomputable def varCBarProd {M : ℕ} (u : Fin M → Fin m) : FormalBRSTSeries A n m :=
  (List.ofFn fun j ↦ (varCBar (u j) : FormalBRSTSeries A n m)).prod

omit [Algebra ℂ A] in
theorem varCProd_eq_ofGhost {M : ℕ} (t : Fin M → Fin m) :
    (varCProd t : FormalBRSTSeries A n m) = ofGhost (ghostCProd t) := by
  induction M with
  | zero => simp [varCProd, ghostCProd_zero, one_eq_ofCoeff_one, ofCoeff_def, ofGhost_def]
  | succ M ih =>
    have hcons : (varCProd t : FormalBRSTSeries A n m) = varC (t 0) * varCProd (t ∘ Fin.succ) := by
      simp [varCProd, List.ofFn_succ]
    rw [hcons, varC_def, ih (t ∘ Fin.succ), ofGhost_mul, ← ghostCProd_succ]

omit [Algebra ℂ A] in
theorem varCBarProd_eq_ofGhost {M : ℕ} (u : Fin M → Fin m) :
    (varCBarProd u : FormalBRSTSeries A n m) = ofGhost (ghostCBarProd u) := by
  induction M with
  | zero => simp [varCBarProd, ghostCBarProd_zero, one_eq_ofCoeff_one, ofCoeff_def, ofGhost_def]
  | succ M ih =>
    have hcons : (varCBarProd u : FormalBRSTSeries A n m) =
        varCBar (u 0) * varCBarProd (u ∘ Fin.succ) := by
      simp [varCBarProd, List.ofFn_succ]
    rw [hcons, varCBar_def, ih (u ∘ Fin.succ), ofGhost_mul, ← ghostCBarProd_succ]

/-- Scalar Wick contraction weight of a monomial $h^\alpha X^\beta u$ at matrices `B` and `P`. -/
noncomputable def monomialWickWeight (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (idx : BosonIndex n m) : GhostAlgebra A m →ₗ[A] A :=
  ((iCoeff A) ^ ((finsuppList idx.2).length / 2) *
    bosonPairingSum (B⁻¹) (finsuppCoords idx.2)) • ghostWick P

theorem monomialWickWeight_apply (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (idx : BosonIndex n m) (u : GhostAlgebra A m) :
    monomialWickWeight B P idx u =
      (iCoeff A) ^ ((finsuppList idx.2).length / 2) *
        bosonPairingSum (B⁻¹) (finsuppCoords idx.2) * ghostWick P u := by
  simp [monomialWickWeight, smul_eq_mul]

theorem monomialWickWeight_of_odd (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) {idx : BosonIndex n m}
    (hOdd : ¬Even (finsuppList idx.2).length) (u : GhostAlgebra A m) :
    monomialWickWeight B P idx u = 0 := by
  rw [monomialWickWeight_apply, bosonPairingSum_of_odd hOdd]
  ring

private noncomputable def laurentCoeffLinear (B : Type*) [CommRing B] (γ : ℤ) :
    LaurentPowerSeries B →ₗ[B] B where
  toFun f := laurentCoeff f γ
  map_add' f g := laurentCoeff_add f g γ
  map_smul' r f := laurentCoeff_smul r f γ

/-- Upper-degree cutoff on `LaurentPowerSeries A` keeping powers $h^\alpha$ with $\alpha \le d$. -/
noncomputable def laurentCutoff (d : ℤ) : LaurentPowerSeries A →ₗ[A] LaurentPowerSeries A where
  toFun f :=
    { coeff := fun idx ↦ if idx.1 ≤ d then f.coeff idx else 0
      finite_deg := fun b ↦ (f.finite_deg b).subset fun idx hidx ↦
        ⟨fun h0 ↦ hidx.1 (by simp [h0]), hidx.2⟩ }
  map_add' f g := by
    ext α
    rw [laurentCoeff_add, laurentCoeff_def, laurentCoeff_def, laurentCoeff_def]
    dsimp only
    split_ifs <;> simp [map_add]
  map_smul' a f := by
    ext α
    rw [laurentCoeff_smul, laurentCoeff_def, laurentCoeff_def]
    dsimp only [RingHom.id_apply]
    split_ifs with h
    · rw [← laurentCoeff_def, ← laurentCoeff_def, laurentCoeff_smul]
    · simp

omit [Algebra ℂ A] in
@[simp]
theorem laurentCoeff_laurentCutoff (d : ℤ) (f : LaurentPowerSeries A) (α : ℤ) :
    laurentCoeff (laurentCutoff d f) α = if α ≤ d then laurentCoeff f α else 0 := by
  rw [laurentCoeff_def, laurentCoeff_def]
  change ghostZeroToCoeff (if α ≤ d then f.coeff (α, 0) else 0) = _
  split_ifs <;> simp

omit [Algebra ℂ A] in
private theorem laurentCutoff_mem_upper (k : ℤ) (f : LaurentPowerSeries A) :
    laurentCutoff (k / 2) f ∈ laurentUpperSubmodule A k := by
  rw [mem_laurentUpperSubmodule_iff]
  intro α hne
  rw [laurentCoeff_laurentCutoff] at hne
  by_contra hgt
  simp [hgt] at hne

/-- Transition projection
$h^{\lfloor (k+1)/2 \rfloor} A[h^{-1}] \to h^{\lfloor k/2 \rfloor} A[h^{-1}]$
in the commutative diagram of Definition 3.7. -/
noncomputable def laurentUpperProjStep (k : ℤ) :
    laurentUpperSubmodule A (k + 1) →ₗ[A] laurentUpperSubmodule A k where
  toFun f := ⟨laurentCutoff (k / 2) f.1, laurentCutoff_mem_upper k f.1⟩
  map_add' f g := Subtype.ext (map_add (laurentCutoff (k / 2)) f.1 g.1)
  map_smul' a f := Subtype.ext (map_smul (laurentCutoff (k / 2)) a f.1)

/-- Canonical projection $A[[h]][h^{-1}] \to h^{\lfloor k/2 \rfloor} A[h^{-1}]$. -/
noncomputable def laurentUpperProj (k : ℤ) :
    LaurentPowerSeries A →ₗ[A] laurentUpperSubmodule A k where
  toFun f := ⟨laurentCutoff (k / 2) f, laurentCutoff_mem_upper k f⟩
  map_add' f g := Subtype.ext (map_add (laurentCutoff (k / 2)) f g)
  map_smul' a f := Subtype.ext (map_smul (laurentCutoff (k / 2)) a f)

/-- Definition 3.7: truncated Wick $A$-module homomorphism
$\langle \cdot \rangle_{k, B, P} : G^k \to h^{\lfloor k/2 \rfloor} A[h^{-1}]$. -/
noncomputable def wickTrunc (k : ℤ) (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) :
    DegreeTruncationModule A n m k →ₗ[A] laurentUpperSubmodule A k where
  toFun x :=
    ⟨x.1.sum fun idx u ↦
      if Even (finsuppList idx.2).length then
        laurentMonomial (idx.1 + ((finsuppList idx.2).length / 2 : ℕ))
          (monomialWickWeight B P idx u)
      else 0,
     by
       rw [mem_laurentUpperSubmodule_iff]
       intro γ hne
       unfold Finsupp.sum at hne
       have hsum' : (∑ idx ∈ x.1.support, laurentCoeffLinear A γ
           (if Even (finsuppList idx.2).length then
             laurentMonomial (idx.1 + ((finsuppList idx.2).length / 2 : ℕ))
               (monomialWickWeight B P idx (x.1 idx))
           else 0)) ≠ 0 := by
         rw [← map_sum]
         exact hne
       obtain ⟨idx, hidx_mem, hidx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum'
       by_cases hev : Even (finsuppList idx.2).length
       · simp only [laurentCoeffLinear, LinearMap.coe_mk, AddHom.coe_mk, hev, ↓reduceIte,
           laurentCoeff_laurentMonomial, ne_eq, ite_eq_right_iff, not_forall] at hidx_ne
         rcases hidx_ne with ⟨rfl, _⟩
         have hdeg := (mem_degreeTruncationModule_iff.mp x.2) idx hidx_mem
         rw [bosonDeg_eq_two_mul_add_length] at hdeg
         obtain ⟨q, hq⟩ := hev
         have hq' : (finsuppList idx.2).length = 2 * q := by omega
         rw [hq'] at hdeg ⊢
         omega
       · simp [laurentCoeffLinear, hev] at hidx_ne⟩
  map_add' x y := by
    apply Subtype.ext
    dsimp only [Submodule.coe_add]
    exact Finsupp.sum_add_index'
      (fun idx ↦ by split_ifs <;> simp)
      (fun idx u₁ u₂ ↦ by split_ifs <;> simp [map_add, laurentMonomial_add])
  map_smul' a x := by
    apply Subtype.ext
    dsimp only [Submodule.coe_smul, RingHom.id_apply]
    rw [Finsupp.sum_smul_index' (fun idx ↦ by split_ifs <;> simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    dsimp only
    split_ifs with hev
    · ext γ
      rw [map_smul, smul_eq_mul, laurentCoeff_smul, smul_eq_mul,
        laurentCoeff_laurentMonomial, laurentCoeff_laurentMonomial]
      split_ifs <;> ring
    · simp

/-- Completed Wick expectation $\langle \cdot \rangle_{B, P} : R \to A[[h]][h^{-1}]$ induced by
the compatible system $\langle \cdot \rangle_{k, B, P}$ of Definition 3.7. -/
noncomputable def wickExpectation (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) :
    FormalBRSTSeries A n m →ₗ[A] LaurentPowerSeries A where
  toFun f :=
    { coeff := fun j ↦
        algebraMap A (GhostAlgebra A 0)
          (∑ idx ∈ (f.finite_deg (2 * j.1)).toFinset with bosonDeg idx = 2 * j.1,
            monomialWickWeight B P idx (f.coeff idx))
      finite_deg := fun k ↦ by
        let S : Finset (BosonIndex 0 0) :=
          (f.finite_deg k).toFinset.image fun idx ↦ (bosonDeg idx / 2, 0)
        refine S.finite_toSet.subset fun j hj ↦ ?_
        rcases j with ⟨γ, β₀⟩
        have hβ₀ : β₀ = 0 := Finsupp.ext fun i ↦ Fin.elim0 i
        subst hβ₀
        rcases hj with ⟨hne, hdeg⟩
        rw [bosonDeg_single_h] at hdeg
        have hsum_ne : (∑ idx ∈ (f.finite_deg (2 * γ)).toFinset with bosonDeg idx = 2 * γ,
            monomialWickWeight B P idx (f.coeff idx)) ≠ 0 :=
          fun h0 ↦ hne (by simp [h0])
        obtain ⟨idx, hidx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hidx
        simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe,
          Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨idx, ⟨hidx.1.1, by omega⟩, by ext <;> [omega; rfl]⟩ }
  map_add' f g := by
    ext γ
    rw [laurentCoeff_add, laurentCoeff_def, laurentCoeff_def, laurentCoeff_def]
    dsimp only
    rw [ghostZeroToCoeff_algebraMap, ghostZeroToCoeff_algebraMap, ghostZeroToCoeff_algebraMap]
    let U := ((f + g).finite_deg (2 * γ)).toFinset ∪
      ((f.finite_deg (2 * γ)).toFinset ∪ (g.finite_deg (2 * γ)).toFinset)
    have extend_to_U : ∀ (h : FormalBRSTSeries A n m) (S : Finset (BosonIndex n m)),
        S ⊆ U → (∀ idx, h.coeff idx ≠ 0 → bosonDeg idx ≤ 2 * γ → idx ∈ S) →
        (∑ idx ∈ S with bosonDeg idx = 2 * γ, monomialWickWeight B P idx (h.coeff idx)) =
        ∑ idx ∈ U with bosonDeg idx = 2 * γ, monomialWickWeight B P idx (h.coeff idx) := by
      intro h S hSU hmem
      refine Finset.sum_subset (Finset.filter_subset_filter _ hSU) fun idx hidx hnot ↦ ?_
      simp only [Finset.mem_filter] at hidx hnot
      by_cases hh0 : h.coeff idx = 0
      · simp [hh0]
      · exact False.elim (hnot ⟨hmem idx hh0 (by omega), hidx.2⟩)
    rw [extend_to_U (f + g) _ Finset.subset_union_left
      (fun idx h0 hd ↦ ((f + g).finite_deg _).mem_toFinset.mpr ⟨h0, hd⟩)]
    rw [extend_to_U f _ (Finset.subset_union_left.trans Finset.subset_union_right)
      (fun idx h0 hd ↦ (f.finite_deg _).mem_toFinset.mpr ⟨h0, hd⟩)]
    rw [extend_to_U g _ (Finset.subset_union_right.trans Finset.subset_union_right)
      (fun idx h0 hd ↦ (g.finite_deg _).mem_toFinset.mpr ⟨h0, hd⟩)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp [map_add]
  map_smul' a f := by
    ext γ
    rw [laurentCoeff_smul, laurentCoeff_def, laurentCoeff_def]
    dsimp only [RingHom.id_apply]
    rw [ghostZeroToCoeff_algebraMap, ghostZeroToCoeff_algebraMap, smul_eq_mul, Finset.mul_sum]
    have hsub : (((a • f).finite_deg (2 * γ)).toFinset.filter fun idx ↦ bosonDeg idx = 2 * γ) ⊆
        ((f.finite_deg (2 * γ)).toFinset.filter fun idx ↦ bosonDeg idx = 2 * γ) := by
      refine Finset.filter_subset_filter _ fun idx hidx ↦ ?_
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, smul_coeff] at hidx ⊢
      exact ⟨fun hf0 ↦ hidx.1 (by simp [hf0]), hidx.2⟩
    have h1 : (∑ idx ∈ ((a • f).finite_deg (2 * γ)).toFinset with bosonDeg idx = 2 * γ,
        monomialWickWeight B P idx ((a • f).coeff idx)) =
        ∑ idx ∈ (f.finite_deg (2 * γ)).toFinset with bosonDeg idx = 2 * γ,
          monomialWickWeight B P idx ((a • f).coeff idx) := by
      refine Finset.sum_subset hsub fun idx hidx hnot ↦ ?_
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hidx hnot
      have ha0 : (a • f).coeff idx = 0 := by
        by_contra hne
        exact hnot ⟨⟨hne, hidx.1.2⟩, hidx.2⟩
      rw [ha0, map_zero]
    rw [h1]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp [smul_coeff, map_smul, smul_eq_mul]

/-- Explicit $h^\gamma$-coefficient of `wickExpectation B P f`. -/
theorem laurentCoeff_wickExpectation (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (f : FormalBRSTSeries A n m) (γ : ℤ) :
    laurentCoeff (wickExpectation B P f) γ =
      ∑ idx ∈ (f.finite_deg (2 * γ)).toFinset with bosonDeg idx = 2 * γ,
        monomialWickWeight B P idx (f.coeff idx) := by
  rw [laurentCoeff_def]
  change ghostZeroToCoeff (algebraMap A (GhostAlgebra A 0) _) = _
  rw [ghostZeroToCoeff_algebraMap]

private theorem wickTrunc_coe_eq (k : ℤ) (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (x : DegreeTruncationModule A n m k) :
    (wickTrunc k B P x).1 =
      x.1.sum fun idx u ↦
        if Even (finsuppList idx.2).length then
          laurentMonomial (idx.1 + ((finsuppList idx.2).length / 2 : ℕ))
            (monomialWickWeight B P idx u)
        else 0 := rfl

/-- Compatibility between `wickExpectation` and `wickTrunc`: projecting after `wickExpectation`
agrees with applying `wickTrunc k B P` to `degTruncProj k f`. -/
theorem laurentUpperProj_wickExpectation (k : ℤ) (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (f : FormalBRSTSeries A n m) :
    laurentUpperProj k (wickExpectation B P f) = wickTrunc k B P (degTruncProj k f) := by
  ext γ
  have hrhs : laurentCoeff (wickTrunc k B P (degTruncProj k f)).1 γ =
      ∑ idx ∈ (degTruncProj k f).1.support,
        if Even (finsuppList idx.2).length ∧ idx.1 + ((finsuppList idx.2).length / 2 : ℕ) = γ then
          monomialWickWeight B P idx ((degTruncProj k f).1 idx)
        else 0 := by
    rw [wickTrunc_coe_eq]
    change laurentCoeffLinear A γ ((degTruncProj k f).1.sum _) = _
    unfold Finsupp.sum
    rw [map_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    by_cases h1 : Even (finsuppList idx.2).length
    · simp only [laurentCoeffLinear, LinearMap.coe_mk, AddHom.coe_mk, h1, ↓reduceIte,
        laurentCoeff_laurentMonomial, @eq_comm ℤ γ, true_and]
    · simp [laurentCoeffLinear, h1]
  have hlhs : laurentCoeff (laurentUpperProj k (wickExpectation B P f)).1 γ =
      if γ ≤ k / 2 then laurentCoeff (wickExpectation B P f) γ else 0 :=
    laurentCoeff_laurentCutoff (k / 2) (wickExpectation B P f) γ
  change laurentCoeff (laurentUpperProj k (wickExpectation B P f)).1 γ =
    laurentCoeff (wickTrunc k B P (degTruncProj k f)).1 γ
  rw [hlhs, hrhs]
  have hcond_iff : ∀ idx : BosonIndex n m,
      (Even (finsuppList idx.2).length ∧ idx.1 + ((finsuppList idx.2).length / 2 : ℕ) = γ) ↔
        bosonDeg idx = 2 * γ := by
    intro idx
    rw [bosonDeg_eq_two_mul_add_length]
    constructor
    · rintro ⟨⟨q, hq⟩, rfl⟩
      have hq' : (finsuppList idx.2).length = 2 * q := by omega
      rw [hq']
      omega
    · intro hdeg
      have hev : Even (finsuppList idx.2).length := ⟨(γ - idx.1).toNat, by omega⟩
      obtain ⟨q, hq⟩ := hev
      have hq' : (finsuppList idx.2).length = 2 * q := by omega
      refine ⟨⟨q, hq⟩, ?_⟩
      rw [hq'] at hdeg ⊢
      omega
  split_ifs with hγ
  · rw [laurentCoeff_wickExpectation, Finset.sum_filter]
    have hsub : (f.finite_deg (2 * γ)).toFinset ⊆ (degTruncProj k f).1.support := by
      intro idx hidx
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hidx
      rw [Finsupp.mem_support_iff, degTruncProj_apply]
      have hk : bosonDeg idx ≤ k := by omega
      simp [hk, hidx.1]
    have h1 : (∑ idx ∈ (f.finite_deg (2 * γ)).toFinset,
        if bosonDeg idx = 2 * γ then monomialWickWeight B P idx (f.coeff idx) else 0) =
        ∑ idx ∈ (degTruncProj k f).1.support,
          if bosonDeg idx = 2 * γ then monomialWickWeight B P idx (f.coeff idx) else 0 := by
      refine Finset.sum_subset hsub fun idx hidx hnot ↦ ?_
      rw [Finsupp.mem_support_iff, degTruncProj_apply] at hidx
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_and, not_le] at hnot
      by_cases hd : bosonDeg idx = 2 * γ
      · exfalso
        have hf0 : f.coeff idx ≠ 0 := fun h0 ↦ hidx (by simp [h0])
        have := hnot hf0
        omega
      · simp [hd]
    rw [h1]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [hcond_iff idx, degTruncProj_apply]
    by_cases hd : bosonDeg idx = 2 * γ
    · have h2γ : 2 * γ ≤ k := by omega
      simp [hd, h2γ]
    · simp [hd]
  · symm
    refine Finset.sum_eq_zero fun idx hidx ↦ ?_
    simp only [hcond_iff idx]
    have hdeg : bosonDeg idx ≤ k :=
      (mem_degreeTruncationModule_iff.mp (degTruncProj k f).2) idx hidx
    have hne : bosonDeg idx ≠ 2 * γ := by omega
    simp [hne]

/-- Commutative diagram of Definition 3.7:
`laurentUpperProjStep k ∘ wickTrunc (k + 1) B P = wickTrunc k B P ∘ degTruncProjStep k`. -/
theorem wickTrunc_compatible (k : ℤ) (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (x : DegreeTruncationModule A n m (k + 1)) :
    laurentUpperProjStep k (wickTrunc (k + 1) B P x) =
      wickTrunc k B P (degTruncProjStep k x) := by
  let f : FormalBRSTSeries A n m :=
    { coeff := fun idx ↦ x.1 idx
      finite_deg := fun d ↦ x.1.support.finite_toSet.subset fun idx hidx ↦
        Finsupp.mem_support_iff.mpr hidx.1 }
  have hx : degTruncProj (k + 1) f = x := by
    ext idx
    rw [degTruncProj_apply]
    change (if bosonDeg idx ≤ k + 1 then x.1 idx else 0) = x.1 idx
    by_cases h0 : x.1 idx = 0
    · simp [h0]
    · have hle := (mem_degreeTruncationModule_iff.mp x.2) idx (Finsupp.mem_support_iff.mpr h0)
      simp [hle]
  rw [← hx, degTruncProj_compatible, ← laurentUpperProj_wickExpectation,
    ← laurentUpperProj_wickExpectation]
  ext γ
  change laurentCoeff (laurentCutoff (k / 2)
      (laurentCutoff ((k + 1) / 2) (wickExpectation B P f))) γ =
    laurentCoeff (laurentCutoff (k / 2) (wickExpectation B P f)) γ
  rw [laurentCoeff_laurentCutoff, laurentCoeff_laurentCutoff, laurentCoeff_laurentCutoff]
  split_ifs with h1 h2
  · rfl
  · omega
  · rfl

/-- Explicit evaluation of `wickExpectation B P` on a single monomial `monomial idx u`. -/
theorem wickExpectation_monomial (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (idx : BosonIndex n m) (u : GhostAlgebra A m) :
    wickExpectation B P (monomial idx u) =
      if Even (finsuppList idx.2).length then
        laurentMonomial (idx.1 + ((finsuppList idx.2).length / 2 : ℕ))
          (monomialWickWeight B P idx u)
      else 0 := by
  ext γ
  rw [laurentCoeff_wickExpectation]
  by_cases hu0 : u = 0
  · subst hu0
    simp [monomial_zero]
  · split_ifs with hev
    · rw [laurentCoeff_laurentMonomial]
      split_ifs with hγ
      · subst hγ
        let d := 2 * (idx.1 + ((finsuppList idx.2).length / 2 : ℕ))
        have hdeg : bosonDeg idx = d := by
          dsimp only [d]
          rw [bosonDeg_eq_two_mul_add_length]
          obtain ⟨q, hq⟩ := hev
          have hq' : (finsuppList idx.2).length = 2 * q := by omega
          rw [hq']
          omega
        have hmem : idx ∈ ((monomial idx u).finite_deg d).toFinset.filter
            (fun j ↦ bosonDeg j = d) := by
          simp [monomial_coeff, hu0, hdeg]
        rw [Finset.sum_eq_single idx]
        · simp
        · intro j _ hjne
          simp [monomial_coeff_of_ne hjne]
        · intro hnot
          exact False.elim (hnot hmem)
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [Finset.mem_filter] at hj
        have hjne : j ≠ idx := by
          intro hjeq
          subst hjeq
          apply hγ
          rw [bosonDeg_eq_two_mul_add_length] at hj
          obtain ⟨q, hq⟩ := hev
          have hq' : (finsuppList j.2).length = 2 * q := by omega
          rw [hq'] at hj ⊢
          omega
        simp [monomial_coeff_of_ne hjne]
    · rw [laurentCoeff_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hjeq : j = idx
      · subst hjeq
        simp [monomialWickWeight_of_odd B P hev]
      · simp [monomial_coeff_of_ne hjeq]

omit [Algebra ℂ A] in
private theorem bosonPairingSum_finsuppCoords_zero
    (C : Matrix (Fin (n + m)) (Fin (n + m)) A) :
    bosonPairingSum C (finsuppCoords (0 : Fin (n + m) →₀ ℕ)) = 1 := by
  have hlen : (finsuppList (0 : Fin (n + m) →₀ ℕ)).length = 0 := by simp
  let e0 : Fin 0 ≃ Fin (finsuppList (0 : Fin (n + m) →₀ ℕ)).length := finCongr hlen.symm
  rw [bosonPairingSum_def]
  have hcard : Fintype.card (TauCeti.PerfectMatching
      (Fin (finsuppList (0 : Fin (n + m) →₀ ℕ)).length)) = 1 := by
    simp
  obtain ⟨D₀⟩ := Fintype.card_pos_iff.mp (by rw [hcard]; decide)
  have hD₀ : ∀ y, y = D₀ := fun y ↦ Fintype.card_le_one_iff.mp (by rw [hcard]) y D₀
  rw [Finset.sum_eq_single D₀]
  · rw [perfectMatchingWeight_def]
    have hemp : Finset.univ.filter (fun i ↦ i < D₀.val i) = ∅ := by
      ext i
      exact Fin.elim0 (e0.symm i)
    rw [hemp, Finset.prod_empty]
  · intro D _ hne
    exact False.elim (hne (hD₀ D))
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ D₀))

@[simp]
theorem wickExpectation_one (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) :
    wickExpectation B P (1 : FormalBRSTSeries A n m) = 1 := by
  rw [one_def, wickExpectation_monomial]
  have hlen : (finsuppList (0 : Fin (n + m) →₀ ℕ)).length = 0 := by simp
  have hev : Even (finsuppList (0 : Fin (n + m) →₀ ℕ)).length := ⟨0, hlen⟩
  simp only [hev, ↓reduceIte]
  rw [hlen]
  ext γ
  rw [laurentCoeff_laurentMonomial]
  have hw : monomialWickWeight B P (0, 0) (1 : GhostAlgebra A m) = 1 := by
    rw [monomialWickWeight_apply]
    dsimp only
    rw [bosonPairingSum_finsuppCoords_zero, hlen]
    simp
  rw [hw]
  by_cases hγ : γ = 0
  · subst hγ; simp [laurentCoeff_def, one_coeff]
  · have hne : ((γ, 0) : BosonIndex 0 0) ≠ (0, 0) := fun h ↦ hγ (congrArg Prod.fst h)
    simp [laurentCoeff_def, one_coeff, hγ, hne]

@[simp]
theorem wickExpectation_ofCoeff (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (a : A) :
    wickExpectation B P (ofCoeff a : FormalBRSTSeries A n m) = ofCoeff a := by
  have ha : (ofCoeff a : FormalBRSTSeries A n m) = a • 1 := by
    rw [← algebraMap_eq_ofCoeff, Algebra.algebraMap_eq_smul_one]
  have ha' : (ofCoeff a : LaurentPowerSeries A) = a • 1 := by
    rw [← algebraMap_eq_ofCoeff, Algebra.algebraMap_eq_smul_one]
  rw [ha, map_smul, wickExpectation_one, ha']

@[simp]
theorem wickExpectation_ofGhost (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (u : GhostAlgebra A m) :
    wickExpectation B P (ofGhost u : FormalBRSTSeries A n m) = ofCoeff (ghostWick P u) := by
  rw [ofGhost_def, wickExpectation_monomial]
  have hlen : (finsuppList (0 : Fin (n + m) →₀ ℕ)).length = 0 := by simp
  have hev : Even (finsuppList (0 : Fin (n + m) →₀ ℕ)).length := ⟨0, hlen⟩
  simp only [hev, ↓reduceIte]
  rw [hlen]
  have hw : monomialWickWeight B P (0, 0) u = ghostWick P u := by
    rw [monomialWickWeight_apply]
    dsimp only
    rw [bosonPairingSum_finsuppCoords_zero, hlen]
    simp
  rw [hw]
  simp [laurentMonomial_zero_eq_ofCoeff]

@[simp]
theorem wickExpectation_varH_mul (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (f : FormalBRSTSeries A n m) :
    wickExpectation B P ((varH : FormalBRSTSeries A n m) * f) =
      (varH : LaurentPowerSeries A) * wickExpectation B P f := by
  ext γ
  rw [laurentCoeff_varH_mul, laurentCoeff_wickExpectation, laurentCoeff_wickExpectation]
  refine Finset.sum_nbij'
    (fun idx ↦ (idx.1 - 1, idx.2))
    (fun idx ↦ (idx.1 + 1, idx.2))
    (fun idx hidx ↦ by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hidx ⊢
      rw [varH_mul_coeff] at hidx
      have hdeg : bosonDeg (idx.1 - 1, idx.2) = bosonDeg idx - 2 := by
        rw [bosonDeg_def, bosonDeg_def]; dsimp; omega
      exact ⟨⟨hidx.1.1, by omega⟩, by omega⟩)
    (fun idx hidx ↦ by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hidx ⊢
      rw [varH_mul_coeff]
      have hsub : idx.1 + 1 - 1 = idx.1 := by omega
      rw [hsub]
      have hdeg : bosonDeg (idx.1 + 1, idx.2) = bosonDeg idx + 2 := by
        rw [bosonDeg_def, bosonDeg_def]; dsimp; omega
      exact ⟨⟨hidx.1.1, by omega⟩, by omega⟩)
    (fun idx _ ↦ Prod.ext (by dsimp; omega) rfl)
    (fun idx _ ↦ Prod.ext (by dsimp; omega) rfl)
    (fun idx _ ↦ by
      rw [varH_mul_coeff]
      rfl)

@[simp]
theorem wickExpectation_varHInv_mul (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (f : FormalBRSTSeries A n m) :
    wickExpectation B P ((varHInv : FormalBRSTSeries A n m) * f) =
      (varHInv : LaurentPowerSeries A) * wickExpectation B P f := by
  have heq : wickExpectation B P f =
      (varH : LaurentPowerSeries A) * wickExpectation B P (varHInv * f) := by
    rw [← wickExpectation_varH_mul, ← mul_assoc, varH_mul_varHInv, one_mul]
  rw [heq, ← mul_assoc, varHInv_mul_varH, one_mul]

@[simp]
theorem wickExpectation_ofCoeff_mul (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (a : A) (f : FormalBRSTSeries A n m) :
    wickExpectation B P ((ofCoeff a : FormalBRSTSeries A n m) * f) =
      (ofCoeff a : LaurentPowerSeries A) * wickExpectation B P f := by
  have h1 : (ofCoeff a : FormalBRSTSeries A n m) * f = a • f := by
    rw [← algebraMap_eq_ofCoeff, ← Algebra.smul_def]
  have h2 : (ofCoeff a : LaurentPowerSeries A) * wickExpectation B P f =
      a • wickExpectation B P f := by
    rw [← algebraMap_eq_ofCoeff, ← Algebra.smul_def]
  rw [h1, map_smul, h2]

@[simp]
theorem wickExpectation_iSeries_mul (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (f : FormalBRSTSeries A n m) :
    wickExpectation B P ((iSeries : FormalBRSTSeries A n m) * f) =
      (iSeries : LaurentPowerSeries A) * wickExpectation B P f := by
  rw [iSeries_def, iSeries_def, wickExpectation_ofCoeff_mul]

@[simp]
theorem wickExpectation_ihSeries_mul (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (f : FormalBRSTSeries A n m) :
    wickExpectation B P ((ihSeries : FormalBRSTSeries A n m) * f) =
      (ihSeries : LaurentPowerSeries A) * wickExpectation B P f := by
  rw [ihSeries_def, ihSeries_def, mul_assoc, wickExpectation_iSeries_mul,
    wickExpectation_varH_mul, mul_assoc]

@[simp]
theorem wickExpectation_iOverH_mul (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (f : FormalBRSTSeries A n m) :
    wickExpectation B P ((iOverH : FormalBRSTSeries A n m) * f) =
      (iOverH : LaurentPowerSeries A) * wickExpectation B P f := by
  rw [iOverH_def, iOverH_def, mul_assoc, wickExpectation_iSeries_mul,
    wickExpectation_varHInv_mul, mul_assoc]

@[simp]
theorem wickExpectation_invIH_mul (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (f : FormalBRSTSeries A n m) :
    wickExpectation B P ((invIH : FormalBRSTSeries A n m) * f) =
      (invIH : LaurentPowerSeries A) * wickExpectation B P f := by
  rw [invIH_def, invIH_def, neg_mul, map_neg, wickExpectation_iOverH_mul, neg_mul]

omit [Algebra ℂ A] in
/-- Ordered product of bosonic coordinate generators $X^{s_0} \cdots X^{s_{N-1}}$ equals the single
monomial `monomial (0, coordsToFinsupp s) 1`. -/
theorem prod_varX_eq_monomial :
    ∀ {N : ℕ} (s : Fin N → Fin (n + m)),
      (List.ofFn fun i : Fin N ↦ (varX (s i) : FormalBRSTSeries A n m)).prod =
        monomial (0, coordsToFinsupp s) 1
  | 0, s => by
    have h0 : coordsToFinsupp s = 0 := by
      ext k
      rw [coordsToFinsupp_apply]
      simp
    rw [List.ofFn_zero, List.prod_nil, h0, one_def]
  | N + 1, s => by
    rw [List.ofFn_succ, List.prod_cons, varX_def]
    have ih := prod_varX_eq_monomial (s ∘ Fin.succ)
    dsimp only [Function.comp_def] at ih
    rw [ih, monomial_mul_monomial, mul_one]
    congr 1
    apply Prod.ext
    · simp
    · ext k
      simp only [Prod.snd_add, Finsupp.add_apply, coordsToFinsupp_apply, Finset.card_filter]
      have hsum : (∑ i : Fin (N + 1), if s i = k then 1 else 0) =
          (if s 0 = k then 1 else 0) + ∑ i : Fin N, if s i.succ = k then 1 else 0 :=
        Fin.sum_univ_succ fun i ↦ if s i = k then 1 else 0
      change (Finsupp.single (s 0) 1) k + (∑ i : Fin N, if s i.succ = k then 1 else 0) =
        ∑ i : Fin (N + 1), if s i = k then 1 else 0
      rw [hsum]
      by_cases hk : s 0 = k <;> simp [hk]

/-- Explicit Wick expectation of $X^{s_0} \cdots X^{s_{N-1}}$ for symmetric `B`. -/
theorem wickExpectation_prod_varX {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm)
    (P : Matrix (Fin m) (Fin m) A) {N : ℕ} (s : Fin N → Fin (n + m)) :
    wickExpectation B P
        ((List.ofFn fun i : Fin N ↦ (varX (s i) : FormalBRSTSeries A n m)).prod) =
      if Even N then
        laurentMonomial ((N / 2 : ℕ) : ℤ) ((iCoeff A) ^ (N / 2) * bosonPairingSum (B⁻¹) s)
      else 0 := by
  rw [prod_varX_eq_monomial, wickExpectation_monomial]
  have hlen : (finsuppList (coordsToFinsupp s)).length = N := finsuppList_length_coordsToFinsupp s
  by_cases hEv : Even N
  · have hEv' : Even (finsuppList (coordsToFinsupp s)).length := by rwa [hlen]
    simp only [hEv, hEv', ↓reduceIte]
    rw [monomialWickWeight_apply, ghostWick_one, mul_one,
      bosonPairingSum_finsuppCoords_coordsToFinsupp (isSymm_nonsing_inv hB) s, hlen, zero_add]
  · have hEv' : ¬Even (finsuppList (coordsToFinsupp s)).length := by rwa [hlen]
    simp only [hEv, hEv', ↓reduceIte]

@[simp]
theorem wickExpectation_varX (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (j : Fin (n + m)) :
    wickExpectation B P (varX j : FormalBRSTSeries A n m) = 0 := by
  rw [varX_def, wickExpectation_monomial]
  have hlen : (finsuppList (Finsupp.single j 1)).length = 1 := by
    rw [finsuppList_length]
    simp
  have hnot : ¬Even (finsuppList (Finsupp.single j 1)).length := by
    rw [hlen]; decide
  simp [hnot]

/-- Two-point bosonic propagator identity: $\langle X^j X^k \rangle_{B, P} = ih (B^{-1})^{jk}$. -/
theorem wickExpectation_varX_mul_varX {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm)
    (P : Matrix (Fin m) (Fin m) A) (j k : Fin (n + m)) :
    wickExpectation B P ((varX j : FormalBRSTSeries A n m) * varX k) =
      (ihSeries : LaurentPowerSeries A) * ofCoeff ((B⁻¹) j k) := by
  let s : Fin 2 → Fin (n + m) := ![j, k]
  have hprod : (List.ofFn fun i : Fin 2 ↦ (varX (s i) : FormalBRSTSeries A n m)).prod =
      varX j * varX k := by
    simp [s]
  have hEv2 : Even 2 := by decide
  rw [← hprod, wickExpectation_prod_varX hB P s]
  simp only [hEv2, ↓reduceIte, bosonPairingSum_two]
  have hih : (ihSeries : LaurentPowerSeries A) * ofCoeff ((B⁻¹) j k) =
      laurentMonomial 1 (iCoeff A * (B⁻¹) j k) := by
    rw [ihSeries_def, iSeries_def, varH_def]
    have h1 : (monomial (1, 0) 1 : LaurentPowerSeries A) = laurentMonomial 1 1 := by
      simp [laurentMonomial_def]
    rw [← laurentMonomial_zero_eq_ofCoeff (c := iCoeff A),
      ← laurentMonomial_zero_eq_ofCoeff (c := (B⁻¹) j k), h1, laurentMonomial_mul,
      laurentMonomial_mul]
    simp
  rw [hih]
  simp [s]

/-- **Proposition 4.2** (`propofexpectation1`): If $N + 2$ is even, then
$$\langle X^{s_1} \cdots X^{s_{N+2}} \rangle_{B, P} =
  ih \sum_{l=2}^{N+2} (B^{-1})^{s_1 s_l}
    \langle X^{s_2} \cdots \widehat{X^{s_l}} \cdots X^{s_{N+2}} \rangle_{B, P}.$$ -/
theorem wickExpectation_prod_varX_even {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm)
    (P : Matrix (Fin m) (Fin m) A) {N : ℕ} (hEven : Even (N + 2))
    (s : Fin (N + 2) → Fin (n + m)) :
    wickExpectation B P
        ((List.ofFn fun i : Fin (N + 2) ↦ (varX (s i) : FormalBRSTSeries A n m)).prod) =
      (ihSeries : LaurentPowerSeries A) *
        ∑ l : Fin (N + 1),
          (ofCoeff ((B⁻¹) (s 0) (s l.succ)) : LaurentPowerSeries A) *
            wickExpectation B P
              ((List.ofFn fun x : Fin N ↦
                (varX (s (omitZeroAndSucc l x)) : FormalBRSTSeries A n m)).prod) := by
  have hEvenN : Even N := by
    obtain ⟨q, hq⟩ := hEven
    exact ⟨q - 1, by omega⟩
  rw [wickExpectation_prod_varX hB P s]
  simp only [hEven, ↓reduceIte, bosonPairingSum_succ_succ]
  have hih : (ihSeries : LaurentPowerSeries A) = laurentMonomial 1 (iCoeff A) := by
    rw [ihSeries_def, iSeries_def, varH_def, ← laurentMonomial_zero_eq_ofCoeff]
    have h1 : (monomial (1, 0) 1 : LaurentPowerSeries A) = laurentMonomial 1 1 := by
      simp [laurentMonomial_def]
    rw [h1, laurentMonomial_mul]
    simp
  rw [hih, Finset.mul_sum, Finset.mul_sum]
  have hsum_monom : ∀ (S : Finset (Fin (N + 1))) (g : Fin (N + 1) → A),
      laurentMonomial (((N + 2) / 2 : ℕ) : ℤ) (∑ l ∈ S, g l) =
        ∑ l ∈ S, laurentMonomial (((N + 2) / 2 : ℕ) : ℤ) (g l) := by
    intro S g
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, laurentMonomial_add, ih, Finset.sum_insert ha]
  rw [hsum_monom]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsub_prod : (List.ofFn fun x : Fin N ↦
      (varX (s (omitZeroAndSucc l x)) : FormalBRSTSeries A n m)).prod =
      (List.ofFn fun x : Fin N ↦
        (varX ((s ∘ omitZeroAndSucc l) x) : FormalBRSTSeries A n m)).prod := rfl
  rw [hsub_prod, wickExpectation_prod_varX hB P (s ∘ omitZeroAndSucc l)]
  simp only [hEvenN, ↓reduceIte]
  rw [← laurentMonomial_zero_eq_ofCoeff, laurentMonomial_mul, laurentMonomial_mul]
  obtain ⟨q, rfl⟩ := hEvenN
  have hdiv1 : (q + q + 2) / 2 = q + 1 := by omega
  have hdiv2 : (q + q) / 2 = q := by omega
  rw [hdiv1, hdiv2]
  have hexp : ((q + 1 : ℕ) : ℤ) = 1 + (0 + (q : ℤ)) := by omega
  rw [hexp]
  congr 1
  rw [pow_succ']
  ring

/-- **Proposition 4.3, first equality** (`propofexpectation2`):
$$\langle c^{s_1} \cdots c^{s_{K+1}} \bar{c}_{t_1} \cdots \bar{c}_{t_{K+1}} \rangle_{B, P} =
  \sum_{l=1}^{K+1} (-1)^{l + (K+1)} (P^{-1})^{s_l}_{t_1}
    \langle c^{s_1} \cdots \widehat{c^{s_l}} \cdots c^{s_{K+1}}
      \bar{c}_{t_2} \cdots \bar{c}_{t_{K+1}} \rangle_{B, P}.$$ -/
theorem wickExpectation_ghost_col_expansion (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) {K : ℕ} (s t : Fin (K + 1) → Fin m) :
    wickExpectation B P ((varCProd s : FormalBRSTSeries A n m) * varCBarProd t) =
      ∑ l : Fin (K + 1),
        (ofCoeff ((-1 : A) ^ ((l : ℕ) + 1 + (K + 1)) * (P⁻¹) (t 0) (s l)) :
          LaurentPowerSeries A) *
          wickExpectation B P
            ((varCProd (s ∘ l.succAbove) : FormalBRSTSeries A n m) *
              varCBarProd (t ∘ Fin.succ)) := by
  simp only [varCProd_eq_ofGhost, varCBarProd_eq_ofGhost, ofGhost_mul, wickExpectation_ofGhost]
  rw [ghostWick_col_expansion]
  ext γ
  have hsum := map_sum (laurentCoeffLinear A γ)
    (fun l : Fin (K + 1) ↦
      (ofCoeff ((-1 : A) ^ ((l : ℕ) + 1 + (K + 1)) * (P⁻¹) (t 0) (s l)) : LaurentPowerSeries A) *
        ofCoeff (ghostWick P (ghostCProd (s ∘ l.succAbove) * ghostCBarProd (t ∘ Fin.succ))))
    Finset.univ
  change laurentCoeff _ γ = laurentCoeffLinear A γ _
  rw [hsum]
  simp only [laurentCoeffLinear, LinearMap.coe_mk, AddHom.coe_mk, laurentCoeff_ofCoeff_mul,
    laurentCoeff_ofCoeff]
  split_ifs with hγ
  · simp [mul_assoc]
  · simp

/-- **Proposition 4.3, second equality** (`propofexpectation2`):
$$\langle c^{s_1} \cdots c^{s_{K+1}} \bar{c}_{t_1} \cdots \bar{c}_{t_{K+1}} \rangle_{B, P} =
  \sum_{l=1}^{K+1} (-1)^{l + (K+1)} (P^{-1})^{s_1}_{t_l}
    \langle c^{s_2} \cdots c^{s_{K+1}}
      \bar{c}_{t_1} \cdots \widehat{\bar{c}_{t_l}} \cdots \bar{c}_{t_{K+1}} \rangle_{B, P}.$$ -/
theorem wickExpectation_ghost_row_expansion (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) {K : ℕ} (s t : Fin (K + 1) → Fin m) :
    wickExpectation B P ((varCProd s : FormalBRSTSeries A n m) * varCBarProd t) =
      ∑ l : Fin (K + 1),
        (ofCoeff ((-1 : A) ^ ((l : ℕ) + 1 + (K + 1)) * (P⁻¹) (t l) (s 0)) :
          LaurentPowerSeries A) *
          wickExpectation B P
            ((varCProd (s ∘ Fin.succ) : FormalBRSTSeries A n m) *
              varCBarProd (t ∘ l.succAbove)) := by
  simp only [varCProd_eq_ofGhost, varCBarProd_eq_ofGhost, ofGhost_mul, wickExpectation_ofGhost]
  rw [ghostWick_row_expansion]
  ext γ
  have hsum := map_sum (laurentCoeffLinear A γ)
    (fun l : Fin (K + 1) ↦
      (ofCoeff ((-1 : A) ^ ((l : ℕ) + 1 + (K + 1)) * (P⁻¹) (t l) (s 0)) : LaurentPowerSeries A) *
        ofCoeff (ghostWick P (ghostCProd (s ∘ Fin.succ) * ghostCBarProd (t ∘ l.succAbove))))
    Finset.univ
  change laurentCoeff _ γ = laurentCoeffLinear A γ _
  rw [hsum]
  simp only [laurentCoeffLinear, LinearMap.coe_mk, AddHom.coe_mk, laurentCoeff_ofCoeff_mul,
    laurentCoeff_ofCoeff]
  split_ifs with hγ
  · simp [mul_assoc]
  · simp

/-- Predicate characterizing pure-bosonic formal series $g \in R$ whose coefficients lie in the
scalar subalgebra $A \subseteq \bigwedge^* A\{c, \bar{c}\}$ (including all elements of
$h^k A[h^{-1}, X^1, \dots, X^{n+m}]$ as well as completed bosonic series). -/
def IsPureBosonic {B : Type*} [CommRing B] (g : FormalBRSTSeries B n m) : Prop :=
  ∀ idx : BosonIndex n m, g.coeff idx ∈ Set.range (algebraMap B (GhostAlgebra B m))

theorem isPureBosonic_iff {B : Type*} [CommRing B] {g : FormalBRSTSeries B n m} :
    IsPureBosonic g ↔
      ∀ idx : BosonIndex n m, g.coeff idx ∈ Set.range (algebraMap B (GhostAlgebra B m)) :=
  Iff.rfl

theorem isPureBosonic_mem_paritySubmodule_zero {B : Type*} [CommRing B]
    {g : FormalBRSTSeries B n m} (hg : IsPureBosonic g) :
    g ∈ paritySubmodule 0 := by
  rw [mem_paritySubmodule_iff]
  intro idx
  obtain ⟨c, hc⟩ := hg idx
  rw [← hc]
  exact algebraMap_mem_ghostParity_zero c

theorem isPureBosonic_ofCoeff {B : Type*} [CommRing B] (b : B) :
    IsPureBosonic (ofCoeff b : FormalBRSTSeries B n m) := by
  intro idx
  by_cases h : idx = (0, 0)
  · subst h; exact ⟨b, by simp⟩
  · exact ⟨0, by simp [ofCoeff_coeff_of_ne h]⟩

theorem isPureBosonic_varH {B : Type*} [CommRing B] :
    IsPureBosonic (varH : FormalBRSTSeries B n m) := by
  intro idx
  rw [varH_def]
  by_cases h : idx = (1, 0)
  · subst h; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [monomial_coeff_of_ne h]⟩

theorem isPureBosonic_varHInv {B : Type*} [CommRing B] :
    IsPureBosonic (varHInv : FormalBRSTSeries B n m) := by
  intro idx
  rw [varHInv_def]
  by_cases h : idx = (-1, 0)
  · subst h; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [monomial_coeff_of_ne h]⟩

theorem isPureBosonic_varX {B : Type*} [CommRing B] (j : Fin (n + m)) :
    IsPureBosonic (varX j : FormalBRSTSeries B n m) := by
  intro idx
  rw [varX_def]
  by_cases h : idx = (0, Finsupp.single j 1)
  · subst h; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [monomial_coeff_of_ne h]⟩

theorem isPureBosonic_add {B : Type*} [CommRing B] {f g : FormalBRSTSeries B n m}
    (hf : IsPureBosonic f) (hg : IsPureBosonic g) :
    IsPureBosonic (f + g) := by
  intro idx
  obtain ⟨af, haf⟩ := hf idx
  obtain ⟨ag, hag⟩ := hg idx
  exact ⟨af + ag, by simp [← haf, ← hag]⟩

theorem isPureBosonic_mul {B : Type*} [CommRing B] {f g : FormalBRSTSeries B n m}
    (hf : IsPureBosonic f) (hg : IsPureBosonic g) :
    IsPureBosonic (f * g) := by
  intro idx
  rw [mul_coeff]
  choose cf hcf using hf
  choose cg hcg using hg
  refine ⟨∑ p ∈ (f.finite_deg (bosonDeg idx - minDeg g)).toFinset ×ˢ
      (g.finite_deg (bosonDeg idx - minDeg f)).toFinset with p.1 + p.2 = idx,
      cf p.1 * cg p.2, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_mul, hcf p.1, hcg p.2]

omit [Algebra ℂ A] in
theorem mul_ofGhost_coeff (g : FormalBRSTSeries A n m) (u : GhostAlgebra A m)
    (idx : BosonIndex n m) :
    (g * ofGhost u).coeff idx = g.coeff idx * u := by
  let mu : FormalBRSTSeries A n m := monomial ((0, 0) : BosonIndex n m) u
  rw [ofGhost_def]
  change (g * mu).coeff idx = g.coeff idx * u
  by_cases hu0 : u = 0
  · subst hu0
    have hmu0 : mu = 0 := by simp [mu]
    simp [hmu0]
  · rw [mul_coeff_eq_sum_of_bounds g mu idx
      (df := max (bosonDeg idx) (bosonDeg idx - minDeg mu))
      (dg := max 0 (bosonDeg idx - minDeg g))
      (le_max_right _ _) (le_max_right _ _)]
    rw [Finset.sum_filter, Finset.sum_product_right]
    have hmem0 : ((0, 0) : BosonIndex n m) ∈
        (mu.finite_deg (max 0 (bosonDeg idx - minDeg g))).toFinset := by
      simp [mu, monomial_coeff, hu0, show ((0, 0) : BosonIndex n m) = 0 from rfl, bosonDeg_zero]
    rw [Finset.sum_eq_single ((0, 0) : BosonIndex n m)]
    · by_cases hg0 : g.coeff idx = 0
      · rw [hg0, zero_mul]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        split_ifs with hx
        · have hxeq : x = idx := by apply Prod.ext <;> simp [← hx]
          rw [hxeq, hg0, zero_mul]
        · rfl
      · have hmemg : idx ∈
            (g.finite_deg (max (bosonDeg idx) (bosonDeg idx - minDeg mu))).toFinset := by
          simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨hg0, le_max_left _ _⟩
        rw [Finset.sum_eq_single idx]
        · have hadd : idx + (0, 0) = idx := by apply Prod.ext <;> simp
          simp [mu, hadd]
        · intro x _ hxne
          have hne : x + (0, 0) ≠ idx := fun hsum ↦ hxne (by apply Prod.ext <;> simp [← hsum])
          simp [hne]
        · intro hnot
          exact False.elim (hnot hmemg)
    · intro x _ hxne
      simp [mu, monomial_coeff_of_ne hxne]
    · intro hnot
      exact False.elim (hnot hmem0)

/-- **Proposition 4.4**: If $g$ is a pure-bosonic formal series (in particular any
$g \in h^k A[h^{-1}, X^1, \dots, X^{n+m}]$) and $u \in \bigwedge^* A\{c, \bar{c}\}$, then
$$\langle g u \rangle_{B, P} = \langle g \rangle_{B, P} \langle u \rangle_{B, P}.$$ -/
theorem wickExpectation_mul_ofGhost (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) {g : FormalBRSTSeries A n m} (hg : IsPureBosonic g)
    (u : GhostAlgebra A m) :
    wickExpectation B P (g * ofGhost u) =
      wickExpectation B P g * wickExpectation B P (ofGhost u) := by
  rw [wickExpectation_ofGhost, mul_comm (wickExpectation B P g)]
  ext γ
  rw [laurentCoeff_ofCoeff_mul, laurentCoeff_wickExpectation, laurentCoeff_wickExpectation,
    Finset.mul_sum]
  choose c hc using hg
  have hsub : (((g * ofGhost u).finite_deg (2 * γ)).toFinset.filter
      fun idx ↦ bosonDeg idx = 2 * γ) ⊆
      ((g.finite_deg (2 * γ)).toFinset.filter fun idx ↦ bosonDeg idx = 2 * γ) := by
    refine Finset.filter_subset_filter _ fun idx hidx ↦ ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mul_ofGhost_coeff] at hidx ⊢
    exact ⟨fun hg0 ↦ hidx.1 (by simp [hg0]), hidx.2⟩
  have h1 : (∑ idx ∈ ((g * ofGhost u).finite_deg (2 * γ)).toFinset with bosonDeg idx = 2 * γ,
      monomialWickWeight B P idx ((g * ofGhost u).coeff idx)) =
      ∑ idx ∈ (g.finite_deg (2 * γ)).toFinset with bosonDeg idx = 2 * γ,
        monomialWickWeight B P idx ((g * ofGhost u).coeff idx) := by
    refine Finset.sum_subset hsub fun idx hidx hnot ↦ ?_
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hidx hnot
    have hgu0 : (g * ofGhost u).coeff idx = 0 := by
      by_contra hne
      exact hnot ⟨⟨hne, hidx.1.2⟩, hidx.2⟩
    rw [hgu0, map_zero]
  rw [h1]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [mul_ofGhost_coeff, ← hc idx, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one,
    map_smul, map_smul, monomialWickWeight_apply, monomialWickWeight_apply, ghostWick_one]
  simp only [smul_eq_mul]
  ring

end WickExpectation

end Papers.arxiv_2609_05872
