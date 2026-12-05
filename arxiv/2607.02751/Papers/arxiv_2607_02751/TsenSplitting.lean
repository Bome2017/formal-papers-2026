module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "On Factoring
   Quantum-Plane Skew Polynomials over $\mathbb{Q}(ω)(t)$", arXiv:2607.02751,
   https://arxiv.org/abs/2607.02751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02751.QuantumPlane
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.BrauerGroup.Trivial

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.CentralSimple.FiniteGalois
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.Algebra.CentralSimple.Wedderburn
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Tsen's Theorem, C₁-Fields, Trivial Brauer Group, and Theorem 12.1

This module formalizes Section 12.1 of `arXiv:2607.02751`:
- Homogeneous Nullstellensatz over an algebraically closed field (`exists_ne_zero_eval_eq_zero`),
- Definition of a `C₁`-field (`IsC1Field`),
- Tsen's theorem: `RatFunc k` is `C₁` for any algebraically closed field `k` (`isC1Field_ratFunc`),
  and every finite extension of a `C₁`-field is `C₁` (`isC1Field_of_finite`),
- Every `C₁`-field has trivial Brauer group and splits all central simple algebras
  (`index_eq_one_of_isC1Field`, `subsingleton_brauerGroup_of_isC1Field`),
- **Theorem 12.1** (`thm_qbarsplit`, and its general algebraically closed version
  `thm_qbarsplit_general` covering both `ℚ̄` and `ℂ`): over an algebraically closed constant field,
  `A = R_alg / R_alg π` is a split central simple `F_alg`-algebra, every irreducible factor of `g`
  has `x`-degree `s = deg_χ(π)`, and `g` is irreducible iff `deg_x(g) = s`.
-/

public section

namespace Papers.arxiv_2607_02751

open TauCeti
open scoped Polynomial TensorProduct

section TsenAndBrauer

noncomputable section

/-! ### Homogeneous Nullstellensatz over an Algebraically Closed Field -/

/-- Homogeneous Nullstellensatz: over an algebraically closed field `k`, `r < n` homogeneous
polynomials in `n` variables of positive degrees admit a nontrivial common zero `v ≠ 0` in
`Fin n → k`. -/
theorem exists_ne_zero_eval_eq_zero_of_isHomogeneous {k : Type*} [Field k] [IsAlgClosed k]
    {n r : ℕ} (hr : r < n) (P : Fin r → MvPolynomial (Fin n) k) (d : Fin r → ℕ)
    (hd : ∀ j, 0 < d j) (hP : ∀ j, (P j).IsHomogeneous (d j)) :
    ∃ v : Fin n → k, v ≠ 0 ∧ ∀ j : Fin r, MvPolynomial.eval v (P j) = 0 := by
  classical
  let S : Finset (MvPolynomial (Fin n) k) := Finset.univ.image P
  let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span (S : Set (MvPolynomial (Fin n) k))
  let M : Ideal (MvPolynomial (Fin n) k) :=
    MvPolynomial.vanishingIdeal k ({(0 : Fin n → k)} : Set (Fin n → k))
  have hIM : I ≤ M := by
    rw [Ideal.span_le]
    rintro p hp
    rw [Finset.mem_coe, Finset.mem_image] at hp
    rcases hp with ⟨j, _, rfl⟩
    change P j ∈ MvPolynomial.vanishingIdeal k ({(0 : Fin n → k)} : Set (Fin n → k))
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    have hsmul := (hP j).aeval_smul (R := k) (S := k) 0 (0 : Fin n → k)
    simp only [zero_smul, zero_pow (Nat.ne_of_gt (hd j))] at hsmul
    exact hsmul
  obtain ⟨Q, hQmin, hQM⟩ := Ideal.exists_minimalPrimes_le hIM
  have hQprime : Q.IsPrime := hQmin.1.1
  have hQ_height : Q.height ≤ (S.card : ℕ∞) :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset hQmin
  have hS_le : S.card ≤ r := by
    calc S.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := Finset.card_fin r
  have hM_height : M.height = (n : ℕ∞) := by
    rw [MvPolynomial.height_eq_natCard_of_isMaximal M, Nat.card_fin]
  have hQ_ne_M : Q ≠ M := by
    intro hEq
    rw [hEq, hM_height] at hQ_height
    have hle_nat : n ≤ S.card := Nat.cast_le.mp hQ_height
    omega
  have h0_mem : (0 : Fin n → k) ∈ MvPolynomial.zeroLocus k Q := fun p hp =>
    (MvPolynomial.mem_vanishingIdeal_singleton_iff 0 p).mp (hQM hp)
  have hex : ∃ v ∈ MvPolynomial.zeroLocus k Q, v ≠ 0 := by
    by_contra hno
    push Not at hno
    have hzero_eq : MvPolynomial.zeroLocus k Q = {(0 : Fin n → k)} := by
      ext v
      exact ⟨fun hv => hno v hv, fun hv => hv ▸ h0_mem⟩
    have hQ_eq : Q = M := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := k) Q, hzero_eq]
    exact hQ_ne_M hQ_eq
  rcases hex with ⟨v, hvQ, hv0⟩
  refine ⟨v, hv0, fun j => ?_⟩
  have hPj_mem : P j ∈ Q :=
    hQmin.1.2 (Ideal.subset_span (Finset.mem_image_of_mem P (Finset.mem_univ j)))
  exact hvQ (P j) hPj_mem

/-! ### C₁-Fields and Tsen's Theorem -/

/-- A field `F` is a `C₁`-field (quasi-algebraically closed) if every homogeneous polynomial
`P ∈ F[X_0, …, X_{n-1}]` of positive degree `d < n` has a nontrivial zero in `F^n`. -/
def IsC1Field (F : Type*) [Field F] : Prop :=
  ∀ (n d : ℕ) (P : MvPolynomial (Fin n) F),
    0 < d → d < n → P.IsHomogeneous d →
    ∃ v : Fin n → F, v ≠ 0 ∧ MvPolynomial.eval v P = 0

/-- Transport of `IsC1Field` along a ring isomorphism. -/
theorem isC1Field_of_ringEquiv {F E : Type*} [Field F] [Field E] (e : F ≃+* E)
    (hF : IsC1Field F) : IsC1Field E := by
  intro n d P hd0 hdn hP
  let P' : MvPolynomial (Fin n) F := MvPolynomial.map e.symm.toRingHom P
  have hP' : P'.IsHomogeneous d := hP.map e.symm.toRingHom
  obtain ⟨v, hv0, hval⟩ := hF n d P' hd0 hdn hP'
  refine ⟨fun i => e (v i), ?_, ?_⟩
  · intro hz
    apply hv0
    ext i
    have hi : e (v i) = 0 := congrFun hz i
    exact e.injective (by simpa using hi)
  · have hmap : MvPolynomial.map e.toRingHom P' = P := by
      rw [MvPolynomial.map_map]
      have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id E := by
        ext x; exact e.apply_symm_apply x
      rw [hcomp, MvPolynomial.map_id]
    calc MvPolynomial.eval (fun i => e (v i)) P
        = MvPolynomial.eval (fun i => e (v i)) (MvPolynomial.map e.toRingHom P') := by rw [hmap]
      _ = MvPolynomial.eval₂ e.toRingHom (fun i => e (v i)) P' :=
          MvPolynomial.eval_map e.toRingHom (fun i => e (v i)) P'
      _ = e (MvPolynomial.eval v P') := by
          change MvPolynomial.eval₂ (e.toRingHom.comp (RingHom.id F))
            (fun i => e.toRingHom (v i)) P' = e.toRingHom (MvPolynomial.eval₂ (RingHom.id F) v P')
          exact (MvPolynomial.hom_eval₂ P' (RingHom.id F) e.toRingHom v).symm
      _ = 0 := by rw [hval, map_zero]

/-- Arbitrary-index-type form of `IsC1Field`. -/
theorem IsC1Field.exists_ne_zero {F : Type*} [Field F] (hF : IsC1Field F)
    {σ : Type*} [Fintype σ] {d : ℕ} (P : MvPolynomial σ F)
    (hd0 : 0 < d) (hdn : d < Fintype.card σ) (hP : P.IsHomogeneous d) :
    ∃ v : σ → F, v ≠ 0 ∧ MvPolynomial.eval v P = 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let P' : MvPolynomial (Fin (Fintype.card σ)) F := MvPolynomial.rename e P
  have hP' : P'.IsHomogeneous d := hP.rename_isHomogeneous
  obtain ⟨v, hv0, hval⟩ := hF (Fintype.card σ) d P' hd0 hdn hP'
  refine ⟨v ∘ e, ?_, ?_⟩
  · intro hz
    apply hv0
    ext i
    have := congrFun hz (e.symm i)
    simpa using this
  · rwa [MvPolynomial.eval_rename] at hval

/-- Helper: if two polynomials over `MvPolynomial σ k` have all coefficients homogeneous of
degrees `a` and `b` respectively, then their product has all coefficients homogeneous of
degree `a + b`. -/
private theorem poly_mul_coeff_isHomogeneous {σ k : Type*} [CommSemiring k]
    {p q : Polynomial (MvPolynomial σ k)} {a b : ℕ}
    (hp : ∀ r, (p.coeff r).IsHomogeneous a) (hq : ∀ r, (q.coeff r).IsHomogeneous b) :
    ∀ r, ((p * q).coeff r).IsHomogeneous (a + b) := by
  intro r
  rw [Polynomial.coeff_mul]
  exact MvPolynomial.IsHomogeneous.sum _ _ (a + b) fun ij _ => (hp ij.1).mul (hq ij.2)

private theorem poly_pow_coeff_isHomogeneous {σ k : Type*} [CommSemiring k]
    {p : Polynomial (MvPolynomial σ k)} {a : ℕ}
    (hp : ∀ r, (p.coeff r).IsHomogeneous a) (m : ℕ) :
    ∀ r, ((p ^ m).coeff r).IsHomogeneous (m * a) := by
  induction m with
  | zero =>
    intro r
    rw [pow_zero, Polynomial.coeff_one, zero_mul]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ 0
  | succ m ih =>
    intro r
    rw [pow_succ, Nat.succ_mul]
    exact poly_mul_coeff_isHomogeneous ih hp r

private theorem poly_finset_prod_coeff_isHomogeneous {σ k ι : Type*} [CommSemiring k]
    (t : Finset ι) (f : ι → Polynomial (MvPolynomial σ k)) (deg : ι → ℕ)
    (hf : ∀ i ∈ t, ∀ r, ((f i).coeff r).IsHomogeneous (deg i)) :
    ∀ r, ((∏ i ∈ t, f i).coeff r).IsHomogeneous (∑ i ∈ t, deg i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro r
    simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ 0
  | insert a s ha ih =>
    intro r
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact poly_mul_coeff_isHomogeneous (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) r

private theorem natDegree_finset_prod_le {R ι : Type*} [CommSemiring R]
    (t : Finset ι) (f : ι → Polynomial R) :
    (∏ i ∈ t, f i).natDegree ≤ ∑ i ∈ t, (f i).natDegree := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add_left ih _)

/-- **Tsen's Theorem (base case)**: for any algebraically closed field `k`, the rational function
field `RatFunc k = k(T)` is a `C₁`-field. -/
theorem isC1Field_ratFunc (k : Type*) [Field k] [IsAlgClosed k] : IsC1Field (RatFunc k) := by
  classical
  intro n d P hd0 hdn hP
  -- Step 1: Clear denominators in `k[T]`
  let D : k[X] := ∏ μ ∈ P.support, (P.coeff μ).denom
  have hD_ne : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun μ _ => RatFunc.denom_ne_zero (P.coeff μ)
  have hD_rf_ne : algebraMap k[X] (RatFunc k) D ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).mpr hD_ne
  have hclear : ∀ μ : Fin n →₀ ℕ,
      ∃ q : k[X], algebraMap k[X] (RatFunc k) q =
        algebraMap k[X] (RatFunc k) D * P.coeff μ := by
    intro μ
    by_cases hμ : μ ∈ P.support
    · have hdvd : (P.coeff μ).denom ∣ D := Finset.dvd_prod_of_mem _ hμ
      rcases hdvd with ⟨u, hu⟩
      refine ⟨u * (P.coeff μ).num, ?_⟩
      have hden0 : algebraMap k[X] (RatFunc k) (P.coeff μ).denom ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).mpr (RatFunc.denom_ne_zero _)
      have hnd : algebraMap k[X] (RatFunc k) (P.coeff μ).denom * P.coeff μ =
          algebraMap k[X] (RatFunc k) (P.coeff μ).num := by
        calc algebraMap k[X] (RatFunc k) (P.coeff μ).denom * P.coeff μ
            = algebraMap k[X] (RatFunc k) (P.coeff μ).denom *
                (algebraMap k[X] (RatFunc k) (P.coeff μ).num /
                  algebraMap k[X] (RatFunc k) (P.coeff μ).denom) := by
              rw [RatFunc.num_div_denom]
          _ = algebraMap k[X] (RatFunc k) (P.coeff μ).num := mul_div_cancel₀ _ hden0
      rw [hu, map_mul, map_mul, ← hnd]
      ring
    · have hc0 : P.coeff μ = 0 := Finsupp.notMem_support_iff.mp hμ
      exact ⟨0, by simp [hc0]⟩
  let q : (Fin n →₀ ℕ) → k[X] := fun μ => (hclear μ).choose
  have hq_spec : ∀ μ, algebraMap k[X] (RatFunc k) (q μ) =
      algebraMap k[X] (RatFunc k) D * P.coeff μ := fun μ => (hclear μ).choose_spec
  let Q : MvPolynomial (Fin n) k[X] := ∑ μ ∈ P.support, MvPolynomial.monomial μ (q μ)
  have hQ_map : MvPolynomial.map (algebraMap k[X] (RatFunc k)) Q =
      MvPolynomial.C (algebraMap k[X] (RatFunc k) D) * P := by
    ext μ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hμ : μ ∈ P.support
    · rw [Finset.sum_eq_single μ]
      · simp [hq_spec μ]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd hμ h
    · rw [Finset.sum_eq_zero fun b hb => by
        have hbm : b ≠ μ := fun heq => hμ (heq ▸ hb)
        simp [hbm]]
      have hc0 : P.coeff μ = 0 := Finsupp.notMem_support_iff.mp hμ
      simp [hc0]
  have hQ_supp : Q.support ⊆ P.support := by
    intro μ hμ
    rw [MvPolynomial.mem_support_iff] at hμ
    by_contra hnot
    apply hμ
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    exact Finset.sum_eq_zero fun b hb => by
      have hbm : b ≠ μ := fun heq => hnot (heq ▸ hb)
      simp [hbm]
  have hQ_coeff : ∀ μ ∈ P.support, Q.coeff μ = q μ := by
    intro μ hμ
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single μ]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd hμ h
  -- Step 2: Set degree bound `s = M + 1` and expand `Q(Y_0, …, Y_{n-1})` in `T`
  let M : ℕ := P.support.sup fun μ => (q μ).natDegree
  let s : ℕ := M + 1
  let σ := Fin n × Fin (s + 1)
  let Y : Fin n → Polynomial (MvPolynomial σ k) := fun i =>
    ∑ j : Fin (s + 1), Polynomial.monomial j.1 (MvPolynomial.X (i, j))
  have hY_hom : ∀ (i : Fin n) (r : ℕ), ((Y i).coeff r).IsHomogeneous 1 := by
    intro i r
    rw [Polynomial.finsetSum_coeff]
    exact MvPolynomial.IsHomogeneous.sum _ _ 1 fun j _ => by
      change (Finsupp.single j.1 (MvPolynomial.X (i, j) : MvPolynomial σ k) r).IsHomogeneous 1
      rw [Finsupp.single_apply]
      split_ifs
      · exact MvPolynomial.isHomogeneous_X k (i, j)
      · exact MvPolynomial.isHomogeneous_zero _ _ 1
  have hY_deg : ∀ i : Fin n, (Y i).natDegree ≤ s := by
    intro i
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro r hr
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    change Finsupp.single j.1 (MvPolynomial.X (i, j) : MvPolynomial σ k) r = 0
    exact Finsupp.single_eq_of_ne (by omega)
  let F : Polynomial (MvPolynomial σ k) :=
    MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C) Y Q
  have hF_expand : F = ∑ μ ∈ P.support,
      Polynomial.map MvPolynomial.C (q μ) * ∏ i : Fin n, (Y i) ^ (μ i) := by
    change MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C) Y
      (∑ μ ∈ P.support, MvPolynomial.monomial μ (q μ)) = _
    rw [MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.eval₂_monomial]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun i _ => pow_zero _)]
  have hF_hom : ∀ r : ℕ, (F.coeff r).IsHomogeneous d := by
    intro r
    rw [hF_expand, Polynomial.finsetSum_coeff]
    refine MvPolynomial.IsHomogeneous.sum _ _ d fun μ hμ => ?_
    have hdeg_μ : ∑ i : Fin n, μ i = d := by
      have h1 := hP.degree_eq_sum_deg_support hμ
      rw [h1]
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
        Finsupp.notMem_support_iff.mp hi).symm
    have hq_hom : ∀ t,
        ((Polynomial.map (MvPolynomial.C (σ := σ)) (q μ)).coeff t).IsHomogeneous 0 := by
      intro t
      rw [Polynomial.coeff_map]
      exact MvPolynomial.isHomogeneous_C _ _
    have hprod_hom : ∀ t, ((∏ i : Fin n, (Y i) ^ (μ i)).coeff t).IsHomogeneous d := by
      intro t
      have h := poly_finset_prod_coeff_isHomogeneous Finset.univ
        (fun i => (Y i) ^ (μ i)) (fun i => μ i * 1)
        (fun i _ => poly_pow_coeff_isHomogeneous (hY_hom i) (μ i)) t
      simpa only [mul_one, hdeg_μ] using h
    have hm := poly_mul_coeff_isHomogeneous hq_hom hprod_hom r
    simpa only [zero_add] using hm
  have hF_zero_above : ∀ r : ℕ, d * s + M < r → F.coeff r = 0 := by
    intro r hr
    rw [hF_expand, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg_μ : ∑ i : Fin n, μ i = d := by
      have h1 := hP.degree_eq_sum_deg_support hμ
      rw [h1]
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
        Finsupp.notMem_support_iff.mp hi).symm
    have h1 : (Polynomial.map (MvPolynomial.C (σ := σ)) (q μ)).natDegree ≤ M :=
      Polynomial.natDegree_map_le.trans (Finset.le_sup (f := fun μ => (q μ).natDegree) hμ)
    have h2 : (∏ i : Fin n, (Y i) ^ (μ i)).natDegree ≤ d * s := by
      calc (∏ i : Fin n, (Y i) ^ (μ i)).natDegree
          ≤ ∑ i : Fin n, ((Y i) ^ (μ i)).natDegree := natDegree_finset_prod_le _ _
        _ ≤ ∑ i : Fin n, μ i * (Y i).natDegree :=
            Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le
        _ ≤ ∑ i : Fin n, μ i * s :=
            Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hY_deg i)
        _ = (∑ i : Fin n, μ i) * s := (Finset.sum_mul _ _ _).symm
        _ = d * s := by rw [hdeg_μ]
    have h3 : (Polynomial.map MvPolynomial.C (q μ) * ∏ i : Fin n, (Y i) ^ (μ i)).natDegree ≤
        M + d * s := Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 h2)
    omega
  -- Step 3: Solve `d * s + M + 1 < n * (s + 1)` homogeneous equations over `k`
  have hcount : d * s + M + 1 < n * (s + 1) := by
    have h1 : (d + 1) * (s + 1) ≤ n * (s + 1) := Nat.mul_le_mul_right _ hdn
    dsimp only [s] at h1 ⊢
    nlinarith
  let eIdx : σ ≃ Fin (n * (s + 1)) := finProdFinEquiv
  let eqs : Fin (d * s + M + 1) → MvPolynomial (Fin (n * (s + 1))) k :=
    fun r => MvPolynomial.rename eIdx (F.coeff r.1)
  have heqs_hom : ∀ r : Fin (d * s + M + 1), (eqs r).IsHomogeneous d :=
    fun r => (hF_hom r.1).rename_isHomogeneous
  obtain ⟨c', hc'0, hc'_eval⟩ := exists_ne_zero_eval_eq_zero_of_isHomogeneous hcount eqs
    (fun _ => d) (fun _ => hd0) heqs_hom
  let c : σ → k := c' ∘ eIdx
  have hc0 : c ≠ 0 := by
    intro hz
    apply hc'0
    ext p
    have := congrFun hz (eIdx.symm p)
    simpa [c] using this
  have hF_eval_zero : Polynomial.map (MvPolynomial.eval c) F = 0 := by
    ext r
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hr : r < d * s + M + 1
    · have h1 := hc'_eval ⟨r, hr⟩
      simpa only [eqs, c, MvPolynomial.eval_rename] using h1
    · rw [hF_zero_above r (by omega), map_zero]
  -- Step 4: Specialize back to `k[T]` and lift to `RatFunc k`
  let v : Fin n → k[X] := fun i => ∑ j : Fin (s + 1), Polynomial.monomial j.1 (c (i, j))
  have hv_ne : v ≠ 0 := by
    intro hz
    apply hc0
    ext ⟨i, j⟩
    have hi : v i = 0 := congrFun hz i
    have hcj : (v i).coeff j.1 = 0 := by rw [hi, Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j] at hcj
    · simpa [Polynomial.coeff_monomial] using hcj
    · intro b _ hb
      have hne : b.1 ≠ j.1 := fun heq => hb (Fin.ext heq)
      simp [Polynomial.coeff_monomial, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hY_map : ∀ i : Fin n, Polynomial.map (MvPolynomial.eval c) (Y i) = v i := by
    intro i
    simp only [Y, v, Polynomial.map_sum, Polynomial.map_monomial, MvPolynomial.eval_X]
  have hQ_eval : MvPolynomial.eval v Q = 0 := by
    have hhom : Polynomial.map (MvPolynomial.eval c) F = MvPolynomial.eval v Q := by
      change (Polynomial.mapRingHom (MvPolynomial.eval c))
        (MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C) Y Q) = _
      rw [MvPolynomial.hom_eval₂]
      have hcomp : (Polynomial.mapRingHom (MvPolynomial.eval c)).comp
          (Polynomial.mapRingHom MvPolynomial.C) = RingHom.id k[X] := by
        ext p
        · simp
        · simp
      rw [hcomp]
      change MvPolynomial.eval₂ (RingHom.id k[X])
        (fun i => Polynomial.map (MvPolynomial.eval c) (Y i)) Q = _
      simp_rw [hY_map]
      rfl
    rw [← hhom, hF_eval_zero]
  refine ⟨fun i => algebraMap k[X] (RatFunc k) (v i), ?_, ?_⟩
  · intro hz
    apply hv_ne
    funext i
    have hi : algebraMap k[X] (RatFunc k) (v i) = 0 := congrFun hz i
    exact RatFunc.algebraMap_injective k (by simpa using hi)
  · have h1 : MvPolynomial.eval (fun i => algebraMap k[X] (RatFunc k) (v i))
        (MvPolynomial.map (algebraMap k[X] (RatFunc k)) Q) = 0 := by
      rw [MvPolynomial.eval_map]
      have := congrArg (algebraMap k[X] (RatFunc k)) hQ_eval
      rw [map_zero] at this
      rw [← this]
      change MvPolynomial.eval₂ (algebraMap k[X] (RatFunc k))
        (fun i => algebraMap k[X] (RatFunc k) (v i)) Q =
        algebraMap k[X] (RatFunc k) (MvPolynomial.eval₂ (RingHom.id k[X]) v Q)
      rw [MvPolynomial.hom_eval₂]
      rfl
    rw [hQ_map, map_mul, MvPolynomial.eval_C] at h1
    exact (mul_eq_zero.mp h1).resolve_left hD_rf_ne

/-- **Tsen's Theorem (finite extension step)**: any finite extension `E / F` of a `C₁`-field `F`
is again a `C₁`-field. -/
theorem isC1Field_of_finite {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (hF : IsC1Field F) : IsC1Field E := by
  classical
  intro n d P hd0 hdn hP
  let e : ℕ := Module.finrank F E
  have he : 0 < e := Module.finrank_pos
  let b : Module.Basis (Fin e) F E := Module.finBasis F E
  let matE : E →ₐ[F] Matrix (Fin e) (Fin e) F :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul F E)
  have hmatE_det : ∀ x : E, (matE x).det = Algebra.norm F x := by
    intro x
    change (LinearMap.toMatrix b b (Algebra.lmul F E x)).det = Algebra.norm F x
    rw [LinearMap.det_toMatrix, Algebra.norm_apply]
  let σ := Fin n × Fin e
  let Q_E : MvPolynomial σ E :=
    MvPolynomial.aeval
      (fun i : Fin n => ∑ j : Fin e, MvPolynomial.C (b j) * MvPolynomial.X (i, j)) P
  have hQ_E_hom : Q_E.IsHomogeneous d := by
    have hlin : ∀ i : Fin n,
        (∑ j : Fin e, MvPolynomial.C (b j) * MvPolynomial.X (i, j) :
          MvPolynomial σ E).IsHomogeneous 1 :=
      fun i => MvPolynomial.IsHomogeneous.sum _ _ 1 fun j _ =>
        (MvPolynomial.isHomogeneous_X E (i, j)).C_mul (b j)
    simpa only [one_mul] using hP.aeval _ hlin
  let M : Matrix (Fin e) (Fin e) (MvPolynomial σ F) := fun r s =>
    ∑ μ ∈ Q_E.support, MvPolynomial.monomial μ (matE (Q_E.coeff μ) r s)
  have hM_hom : ∀ r s : Fin e, (M r s).IsHomogeneous d := by
    intro r s
    refine MvPolynomial.IsHomogeneous.sum _ _ d fun μ hμ => ?_
    have hdeg : μ.degree = d := by
      have h1 := hQ_E_hom.degree_eq_sum_deg_support hμ
      exact h1.symm
    exact MvPolynomial.isHomogeneous_monomial _ hdeg
  let N : MvPolynomial σ F := M.det
  have hN_hom : N.IsHomogeneous (e * d) := by
    rw [show N = M.det from rfl, Matrix.det_apply']
    refine MvPolynomial.IsHomogeneous.sum _ _ (e * d) fun π _ => ?_
    have hprod : (∏ i : Fin e, M (π i) i).IsHomogeneous (e * d) := by
      have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => M (π i) i)
        (fun _ => d) (fun i _ => hM_hom (π i) i)
      simpa only [Finset.sum_const, Finset.card_fin, smul_eq_mul] using h
    have hsign : ((Equiv.Perm.sign π : ℤ) : MvPolynomial σ F) =
        MvPolynomial.C ((Equiv.Perm.sign π : ℤ) : F) := by
      rw [map_intCast]
    rw [hsign]
    exact hprod.C_mul _
  have hcard : e * d < Fintype.card σ := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm n e]
    exact Nat.mul_lt_mul_of_pos_left hdn he
  obtain ⟨c, hc0, hc_eval⟩ := hF.exists_ne_zero N (Nat.mul_pos he hd0) hcard hN_hom
  let v : Fin n → E := fun i => ∑ j : Fin e, c (i, j) • b j
  have hv0 : v ≠ 0 := by
    intro hz
    apply hc0
    ext ⟨i, j⟩
    have hi : v i = 0 := congrFun hz i
    have hrepr := congrArg (fun x => b.repr x j) hi
    rw [map_zero, map_sum] at hrepr
    have hfs : ∀ (t : Finset (Fin e)) (f : Fin e → Fin e →₀ F) (a : Fin e),
        (∑ k ∈ t, f k) a = ∑ k ∈ t, f k a := by
      intro t f a; induction t using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]
    rw [hfs, Finset.sum_eq_single j] at hrepr
    · simpa [Module.Basis.repr_self, smul_eq_mul] using hrepr
    · intro k _ hk; simp [Module.Basis.repr_self, hk.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hM_eval : M.map (MvPolynomial.eval c) =
      matE (MvPolynomial.eval (algebraMap F E ∘ c) Q_E) := by
    ext r s
    change MvPolynomial.eval c
      (∑ μ ∈ Q_E.support, MvPolynomial.monomial μ (matE (Q_E.coeff μ) r s)) = _
    rw [map_sum]
    have hQ_sum := MvPolynomial.as_sum Q_E
    conv_rhs => rw [hQ_sum]
    rw [map_sum]
    have hmat_sum : ∀ (t : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → E),
        matE (∑ μ ∈ t, g μ) r s = ∑ μ ∈ t, matE (g μ) r s := by
      intro t g
      rw [map_sum, Matrix.sum_apply]
    rw [hmat_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    have hprod_coe : (μ.prod fun a k => (algebraMap F E (c a)) ^ k) =
        algebraMap F E (μ.prod fun a k => c a ^ k) := by
      simp only [Finsupp.prod, map_prod, map_pow]
    change matE (Q_E.coeff μ) r s * (μ.prod fun a k => c a ^ k) =
      matE (Q_E.coeff μ * μ.prod fun a k => (algebraMap F E (c a)) ^ k) r s
    rw [hprod_coe, mul_comm (Q_E.coeff μ), ← Algebra.smul_def, map_smul, Matrix.smul_apply,
      smul_eq_mul, mul_comm]
  have hQ_E_eval : MvPolynomial.eval (algebraMap F E ∘ c) Q_E = MvPolynomial.eval v P := by
    change MvPolynomial.eval (algebraMap F E ∘ c)
      (MvPolynomial.eval₂ MvPolynomial.C
        (fun i : Fin n => ∑ j : Fin e, MvPolynomial.C (b j) * MvPolynomial.X (i, j)) P) = _
    rw [MvPolynomial.hom_eval₂]
    have hcomp : (MvPolynomial.eval (algebraMap F E ∘ c)).comp MvPolynomial.C = RingHom.id E := by
      ext x; simp
    rw [hcomp]
    congr 1
    funext i
    simp only [v, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply,
      Algebra.smul_def, mul_comm]
  have hnorm0 : Algebra.norm F (MvPolynomial.eval v P) = 0 := by
    rw [← hQ_E_eval, ← hmatE_det, ← hM_eval]
    change ((MvPolynomial.eval c).mapMatrix M).det = 0
    rw [← RingHom.map_det, hc_eval]
  exact ⟨v, hv0, (Algebra.norm_eq_zero_iff (R := F)).mp hnorm0⟩

/-! ### C₁-Fields Have Trivial Brauer Group -/

/-- Helper: conjugating a linear matrix pencil `∑ k, X_k • A_k` by constant invertible matrices
preserves its determinant. -/
private theorem det_map_eq_of_conj_pencil {L : Type*} [Field L] {d m : ℕ}
    (σ : L →+* L) (A : Fin m → Matrix (Fin d) (Fin d) L) (U : (Matrix (Fin d) (Fin d) L)ˣ)
    (hconj : ∀ k : Fin m, (A k).map σ = (U : Matrix (Fin d) (Fin d) L) * A k *
      (↑U⁻¹ : Matrix (Fin d) (Fin d) L)) :
    let M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin m) L) :=
      ∑ k : Fin m, MvPolynomial.X (R := L) k • (A k).map (MvPolynomial.C (σ := Fin m))
    MvPolynomial.map σ M.det = M.det := by
  intro M
  let UC : Matrix (Fin d) (Fin d) (MvPolynomial (Fin m) L) :=
    (U : Matrix (Fin d) (Fin d) L).map (MvPolynomial.C (σ := Fin m))
  let UinvC : Matrix (Fin d) (Fin d) (MvPolynomial (Fin m) L) :=
    (↑U⁻¹ : Matrix (Fin d) (Fin d) L).map (MvPolynomial.C (σ := Fin m))
  have hM_map : (MvPolynomial.map σ).mapMatrix M = UC * M * UinvC := by
    have h1 : (MvPolynomial.map σ).mapMatrix M =
        ∑ k : Fin m,
          MvPolynomial.X (R := L) k • ((A k).map σ).map (MvPolynomial.C (σ := Fin m)) := by
      dsimp only [M]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ext i j
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply]
    have h2 : UC * M * UinvC =
        ∑ k : Fin m, MvPolynomial.X (R := L) k •
          (UC * (A k).map (MvPolynomial.C (σ := Fin m)) * UinvC) := by
      dsimp only [M]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [hconj k]
    have hmul : ∀ X Y : Matrix (Fin d) (Fin d) L,
        (X * Y).map (MvPolynomial.C (σ := Fin m)) =
          X.map (MvPolynomial.C (σ := Fin m)) * Y.map (MvPolynomial.C (σ := Fin m)) :=
      fun X Y => (MvPolynomial.C (σ := Fin m) (R := L)).mapMatrix.map_mul X Y
    rw [hmul, hmul]
  have hUdet : UC.det * UinvC.det = 1 := by
    rw [← Matrix.det_mul]
    have hmul1 : UC * UinvC = 1 := by
      have h1 : UC * UinvC = ((U : Matrix (Fin d) (Fin d) L) *
          (↑U⁻¹ : Matrix (Fin d) (Fin d) L)).map (MvPolynomial.C (σ := Fin m)) :=
        ((MvPolynomial.C (σ := Fin m) (R := L)).mapMatrix.map_mul _ _).symm
      rw [h1, Units.mul_inv]
      ext i j; simp [Matrix.one_apply]
    rw [hmul1, Matrix.det_one]
  calc MvPolynomial.map σ M.det
      = ((MvPolynomial.map σ).mapMatrix M).det := RingHom.map_det (MvPolynomial.map σ) M
    _ = (UC * M * UinvC).det := by rw [hM_map]
    _ = UC.det * M.det * UinvC.det := by rw [Matrix.det_mul, Matrix.det_mul]
    _ = (UC.det * UinvC.det) * M.det := by ring
    _ = M.det := by rw [hUdet, one_mul]

private theorem deg_eq_one_of_isC1Field_of_splitting {K D L : Type*} [Field K] [DivisionRing D]
    [Field L] [Algebra K D] [Algebra K L] [Algebra.IsCentral K D] [FiniteDimensional K D]
    [FiniteDimensional K L] [IsGalois K L]
    (hK : IsC1Field K) (hsplitL : TauCeti.Algebra.IsSplittingField K D L) :
    TauCeti.Algebra.deg K D = 1 := by
  classical
  let d := TauCeti.Algebra.deg K D
  have hd_pos : 0 < d := TauCeti.Algebra.deg_pos K D
  by_contra hne1
  have hd_gt1 : 1 < d := by omega
  obtain ⟨e⟩ := TauCeti.Algebra.IsSplittingField.nonempty_algEquiv_matrix_deg K D L hsplitL
  have hfinD : Module.finrank K D = d * d := by
    have hsq := TauCeti.Algebra.deg_sq K D
    rw [sq] at hsq
    exact hsq.symm
  let b : Module.Basis (Fin (d * d)) K D :=
    (Module.finBasis K D).reindex (finCongr hfinD)
  let A : Fin (d * d) → Matrix (Fin d) (Fin d) L := fun k => e (1 ⊗ₜ[K] b k)
  let M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin (d * d)) L) :=
    ∑ k : Fin (d * d), MvPolynomial.X (R := L) k • (A k).map (MvPolynomial.C (σ := Fin (d * d)))
  let Q : MvPolynomial (Fin (d * d)) L := M.det
  have hM_hom : ∀ i j : Fin d, (M i j).IsHomogeneous 1 := fun i j => by
    dsimp only [M]
    rw [Matrix.sum_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ 1 fun k _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    simpa only [mul_comm] using (MvPolynomial.isHomogeneous_X L k).C_mul _
  have hQ_hom : Q.IsHomogeneous d := by
    rw [show Q = M.det from rfl, Matrix.det_apply']
    refine MvPolynomial.IsHomogeneous.sum _ _ d fun π _ => ?_
    have hprod : (∏ i : Fin d, M (π i) i).IsHomogeneous d := by
      have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => M (π i) i)
        (fun _ => 1) (fun i _ => hM_hom (π i) i)
      simpa only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] using h
    have hsign : ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin (d * d)) L) =
        MvPolynomial.C ((Equiv.Perm.sign π : ℤ) : L) := by
      rw [map_intCast]
    rw [hsign]
    exact hprod.C_mul _
  -- Galois invariance of `Q = det(M)` via Skolem–Noether
  have hQ_inv : ∀ σ : L ≃ₐ[K] L, MvPolynomial.map σ.toRingHom Q = Q := by
    intro σ
    let σ_ten : L ⊗[K] D ≃ₐ[K] L ⊗[K] D :=
      Algebra.TensorProduct.congr σ.symm (AlgEquiv.refl (R := K) (A₁ := D))
    let σ_mat : Matrix (Fin d) (Fin d) L ≃+* Matrix (Fin d) (Fin d) L :=
      σ.toRingEquiv.mapMatrix
    let ψ_ring : Matrix (Fin d) (Fin d) L ≃+* Matrix (Fin d) (Fin d) L :=
      (e.toRingEquiv.symm.trans σ_ten.toRingEquiv).trans (e.toRingEquiv.trans σ_mat)
    let ψ : Matrix (Fin d) (Fin d) L ≃ₐ[L] Matrix (Fin d) (Fin d) L :=
      { ψ_ring with
        commutes' := fun l => by
          change σ_mat (e (σ_ten (e.symm (algebraMap L (Matrix (Fin d) (Fin d) L) l)))) =
            algebraMap L (Matrix (Fin d) (Fin d) L) l
          rw [AlgEquiv.commutes e.symm l]
          have h1 : σ_ten (algebraMap L (L ⊗[K] D) l) = algebraMap L (L ⊗[K] D) (σ.symm l) := by
            change σ_ten (l ⊗ₜ[K] 1) = (σ.symm l) ⊗ₜ[K] 1
            simp [σ_ten]
          rw [h1, AlgEquiv.commutes e (σ.symm l)]
          ext i j
          simp only [Algebra.algebraMap_eq_smul_one, σ_mat, RingEquiv.mapMatrix_apply,
            Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij] }
    have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
    obtain ⟨U, hU⟩ := TauCeti.exists_unit_conj_of_algEquiv (K := L) ψ
    have hconj_k : ∀ k : Fin (d * d),
        (A k).map σ.toRingHom =
          (U : Matrix (Fin d) (Fin d) L) * A k * (↑U⁻¹ : Matrix (Fin d) (Fin d) L) := by
      intro k
      have h1 := hU (A k)
      have hlhs : ψ (A k) = (A k).map σ.toRingHom := by
        change σ_mat (e (σ_ten (e.symm (e (1 ⊗ₜ[K] b k))))) = _
        rw [e.symm_apply_apply]
        have hfix : σ_ten (1 ⊗ₜ[K] b k) = 1 ⊗ₜ[K] b k := by simp [σ_ten]
        rw [hfix]
        rfl
      rwa [hlhs] at h1
    exact det_map_eq_of_conj_pencil σ.toRingHom A U hconj_k
  -- Descend `Q` from `L` to `K` via Galois theory (`fixedField ⊤ = ⊥`)
  have hdesc : ∀ μ : Fin (d * d) →₀ ℕ, ∃ c : K, algebraMap K L c = Q.coeff μ := by
    intro μ
    have hmem : Q.coeff μ ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ _
      have := congrArg (fun p => p.coeff μ) (hQ_inv σ)
      rwa [MvPolynomial.coeff_map] at this
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hmem
    exact hmem
  let P : MvPolynomial (Fin (d * d)) K :=
    ∑ μ ∈ Q.support, MvPolynomial.monomial μ (hdesc μ).choose
  have hP_map : MvPolynomial.map (algebraMap K L) P = Q := by
    ext μ
    rw [MvPolynomial.coeff_map]
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hμ : μ ∈ Q.support
    · rw [Finset.sum_eq_single μ]
      · simp [(hdesc μ).choose_spec]
      · intro a _ ha; simp [ha]
      · intro h; exact absurd hμ h
    · rw [Finset.sum_eq_zero fun a ha => by
        have ham : a ≠ μ := fun heq => hμ (heq ▸ ha)
        simp [ham]]
      simp [Finsupp.notMem_support_iff.mp hμ]
  have hP_hom : P.IsHomogeneous d := by
    refine MvPolynomial.IsHomogeneous.sum _ _ d fun μ hμ => ?_
    exact MvPolynomial.isHomogeneous_monomial _ (hQ_hom.degree_eq_sum_deg_support hμ).symm
  have hd_lt : d < d * d := by nlinarith
  obtain ⟨v, hv0, hv_eval⟩ := hK (d * d) d P hd_pos hd_lt hP_hom
  let x : D := ∑ k : Fin (d * d), v k • b k
  have hx0 : x ≠ 0 := by
    intro hz
    apply hv0
    ext k
    have hrepr := congrArg (fun y => b.repr y k) hz
    rw [map_zero, map_sum] at hrepr
    have hfs : ∀ (t : Finset (Fin (d * d))) (f : Fin (d * d) → Fin (d * d) →₀ K)
        (a : Fin (d * d)), (∑ j ∈ t, f j) a = ∑ j ∈ t, f j a := by
      intro t f a; induction t using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    rw [hfs, Finset.sum_eq_single k] at hrepr
    · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one] at hrepr
      exact hrepr
    · intro j _ hj
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hj.symm, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hM_eval : (MvPolynomial.eval (algebraMap K L ∘ v)).mapMatrix M = e (1 ⊗ₜ[K] x) := by
    have hM1 : (MvPolynomial.eval (algebraMap K L ∘ v)).mapMatrix M =
        ∑ k : Fin (d * d), algebraMap K L (v k) • A k := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply]
      dsimp only [M]
      rw [Matrix.sum_apply, Matrix.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Function.comp_apply]
    have hM2 : e (1 ⊗ₜ[K] x) = ∑ k : Fin (d * d), algebraMap K L (v k) • A k := by
      dsimp only [x, A]
      rw [TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsm : (1 : L) ⊗ₜ[K] (v k • b k) = algebraMap K L (v k) • ((1 : L) ⊗ₜ[K] b k) := by
        rw [TensorProduct.tmul_smul]
        exact (algebraMap_smul L (v k) ((1 : L) ⊗ₜ[K] b k)).symm
      rw [hsm, map_smul]
    exact hM1.trans hM2.symm
  have hdet0 : (e (1 ⊗ₜ[K] x)).det = 0 := by
    rw [← hM_eval, ← RingHom.map_det]
    change MvPolynomial.eval (algebraMap K L ∘ v) Q = 0
    rw [← hP_map, MvPolynomial.eval_map]
    have h1 := congrArg (algebraMap K L) hv_eval
    rw [map_zero] at h1
    rw [← h1]
    change MvPolynomial.eval₂ (algebraMap K L) (algebraMap K L ∘ v) P =
      algebraMap K L (MvPolynomial.eval₂ (RingHom.id K) v P)
    rw [MvPolynomial.hom_eval₂]
    rfl
  have hx_unit : IsUnit (e (1 ⊗ₜ[K] x)) := by
    have hxU : IsUnit x := isUnit_iff_ne_zero.mpr hx0
    rcases hxU with ⟨u, hu⟩
    have htU : IsUnit ((1 : L) ⊗ₜ[K] x) := by
      refine ⟨⟨(1 : L) ⊗ₜ[K] (u : D), (1 : L) ⊗ₜ[K] (↑u⁻¹ : D), ?_, ?_⟩, by simp [hu]⟩
      · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.mul_inv]; rfl
      · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.inv_mul]; rfl
    exact htU.map e.toMonoidHom
  have hdet_unit : IsUnit (e (1 ⊗ₜ[K] x)).det := by
    rcases hx_unit with ⟨U, hU⟩
    refine ⟨⟨U.1.det, (↑U⁻¹ : Matrix (Fin d) (Fin d) L).det, ?_, ?_⟩, by simp [hU]⟩
    · rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
    · rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  exact hdet_unit.ne_zero hdet0

/-- Every finite-dimensional central division algebra over a `C₁`-field has degree `1`. -/
theorem deg_eq_one_of_isC1Field_of_divisionRing {K D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] (hK : IsC1Field K) :
    TauCeti.Algebra.deg K D = 1 := by
  obtain ⟨L, hfinL, hgalL, hsplitL⟩ := TauCeti.Algebra.exists_finiteGalois_splittingField K D
  exact deg_eq_one_of_isC1Field_of_splitting hK hsplitL

/-- Over a `C₁`-field `K`, every finite-dimensional central simple algebra has Schur index `1`. -/
theorem index_eq_one_of_isC1Field (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] (hK : IsC1Field K) :
    TauCeti.Algebra.index K A = 1 := by
  obtain ⟨n, hn, D, hD, hDalg, hDcentral, hDfinite, -, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
  rw [TauCeti.Algebra.index_eq_deg_of_algEquiv_matrix e]
  exact deg_eq_one_of_isC1Field_of_divisionRing hK

/-- Over a `C₁`-field `K`, every finite-dimensional central simple algebra splits over `K`. -/
theorem isSplittingField_self_of_isC1Field (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] (hK : IsC1Field K) :
    TauCeti.Algebra.IsSplittingField K A K :=
  (TauCeti.Algebra.isSplittingField_self_iff_index_eq_one K A).mpr
    (index_eq_one_of_isC1Field K A hK)

/-- Every `C₁`-field has trivial Brauer group (`Br(K) = 0`). -/
theorem subsingleton_brauerGroup_of_isC1Field (K : Type*) [Field K] (hK : IsC1Field K) :
    Subsingleton (BrauerGroup K) :=
  TauCeti.subsingleton_brauerGroup_of_forall_isSplittingField K fun A =>
    isSplittingField_self_of_isC1Field K A hK

/-! ### Theorem 12.1: Splitting Over Algebraically Closed Constants (`ℚ̄` and `ℂ`) -/

/-- General version of **Theorem 12.1** (`thm:qbarsplit`, `main.tex:1389–1397`, also covering `ℂ`
as noted in Section 12.3 `subsec:bssfact`): over any algebraically closed field `k`, for any
monic `g ∈ k(t)[x; σ]` with irreducible monic bound `π ∈ k(T)[χ]` (`π ≠ χ`), the quotient
`A = R / R π` is a split central simple `F_π`-algebra (`A ≃ₐ M_m(F_π)`), `ind(A) = 1`, every
irreducible factor of `g` has `x`-degree `s = deg_χ(π)`, and `g` is irreducible iff
`deg_x(g) = s`. -/
theorem thm_qbarsplit_general {k : Type*} [Field k] [IsAlgClosed k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {g : QuantumPlaneRing k hω hm} {π : QuantumPlaneCenter k m}
    (hg : IsMonic g) (hπ_eq : monicBound (isCyclicFixed_dilationAut hω hm) g = π)
    (hπ : Irreducible π) (hπ_ne_X : π ≠ Polynomial.X) :
    have h : IsCyclicFixed (CentralBase k m) (dilationAutOverBase hω hm) m :=
      isCyclicFixed_dilationAut hω hm
    have hX : ¬ Polynomial.X ∣ π :=
      (not_X_dvd_iff_ne_X_of_monic_irreducible
        (hπ_eq ▸ monicBound_monic h hg.ne_zero) hπ).mpr hπ_ne_X
    have : Fact (Irreducible π) := ⟨hπ⟩
    IsC1Field (AdjoinRoot π) ∧
    Subsingleton (BrauerGroup (AdjoinRoot π)) ∧
    cyclicIndex h hπ hX = 1 ∧
    Nonempty (CyclicQuot h π ≃ₐ[AdjoinRoot π] Matrix (Fin m) (Fin m) (AdjoinRoot π)) ∧
    (∀ a p b : QuantumPlaneRing k hω hm, g = a * p * b → Irreducible p → degX p = π.natDegree) ∧
    (Irreducible g ↔ degX g = π.natDegree) := by
  have h : IsCyclicFixed (CentralBase k m) (dilationAutOverBase hω hm) m :=
    isCyclicFixed_dilationAut hω hm
  have hX : ¬ Polynomial.X ∣ π :=
    (not_X_dvd_iff_ne_X_of_monic_irreducible
      (hπ_eq ▸ monicBound_monic h hg.ne_zero) hπ).mpr hπ_ne_X
  have : Fact (Irreducible π) := ⟨hπ⟩
  have hC1_base : IsC1Field (CentralBase k m) :=
    isC1Field_of_ringEquiv (centralBaseEquivRatFunc k hm).toRingEquiv (isC1Field_ratFunc k)
  have hfin_ext : FiniteDimensional (CentralBase k m) (AdjoinRoot π) :=
    (AdjoinRoot.powerBasis hπ.ne_zero).finite
  have hC1_F : IsC1Field (AdjoinRoot π) := isC1Field_of_finite hC1_base
  have hBr : Subsingleton (BrauerGroup (AdjoinRoot π)) :=
    subsingleton_brauerGroup_of_isC1Field (AdjoinRoot π) hC1_F
  have : IsSimpleRing (CyclicQuot h π) := isSimpleRing_cyclicQuot h hπ hX
  have : Algebra.IsCentral (AdjoinRoot π) (CyclicQuot h π) := isCentral_cyclicQuot h hπ hX
  have : FiniteDimensional (AdjoinRoot π) (CyclicQuot h π) := finiteDimensional_cyclicQuot h hπ
  have hidx : cyclicIndex h hπ hX = 1 := by
    rw [cyclicIndex_eq]
    exact index_eq_one_of_isC1Field (AdjoinRoot π) (CyclicQuot h π) hC1_F
  have hsplit :
      Nonempty (CyclicQuot h π ≃ₐ[AdjoinRoot π] Matrix (Fin m) (Fin m) (AdjoinRoot π)) := by
    have hs : TauCeti.Algebra.IsSplittingField (AdjoinRoot π) (CyclicQuot h π) (AdjoinRoot π) :=
      isSplittingField_self_of_isC1Field (AdjoinRoot π) (CyclicQuot h π) hC1_F
    obtain ⟨n, ⟨e⟩⟩ := (TauCeti.Algebra.isSplittingField_self_iff _ _).mp hs
    have hn : n = m := by
      have hrank := e.toLinearEquiv.finrank_eq
      rw [finrank_cyclicQuot h hπ, Module.finrank_matrix, Fintype.card_fin,
        Module.finrank_self, mul_one, sq] at hrank
      nlinarith
    subst hn
    exact ⟨e⟩
  have hfact := fact_degrees hω hm hg.ne_zero hπ_eq hπ hπ_ne_X
  refine ⟨hC1_F, hBr, hidx, hsplit, ?_, ?_⟩
  · intro a p b heq hirr
    have hd := hfact.2.2.2.2.1 a p b heq hirr
    rwa [hidx, mul_one] at hd
  · have hiff := hfact.2.2.2.2.2.2.2.1
    rwa [hidx, mul_one] at hiff

/-- **Theorem 12.1** (`thm:qbarsplit`, `main.tex:1389–1397`): exact specialization to the
algebraic closure `ℚ̄ = AlgebraicClosure ℚ`. -/
theorem thm_qbarsplit {ω : AlgebraicClosure ℚ} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {g : QuantumPlaneRing (AlgebraicClosure ℚ) hω hm}
    {π : QuantumPlaneCenter (AlgebraicClosure ℚ) m}
    (hg : IsMonic g) (hπ_eq : monicBound (isCyclicFixed_dilationAut hω hm) g = π)
    (hπ : Irreducible π) (hπ_ne_X : π ≠ Polynomial.X) :
    have h : IsCyclicFixed (CentralBase (AlgebraicClosure ℚ) m) (dilationAutOverBase hω hm) m :=
      isCyclicFixed_dilationAut hω hm
    have hX : ¬ Polynomial.X ∣ π :=
      (not_X_dvd_iff_ne_X_of_monic_irreducible
        (hπ_eq ▸ monicBound_monic h hg.ne_zero) hπ).mpr hπ_ne_X
    have : Fact (Irreducible π) := ⟨hπ⟩
    IsC1Field (AdjoinRoot π) ∧
    Subsingleton (BrauerGroup (AdjoinRoot π)) ∧
    cyclicIndex h hπ hX = 1 ∧
    Nonempty (CyclicQuot h π ≃ₐ[AdjoinRoot π] Matrix (Fin m) (Fin m) (AdjoinRoot π)) ∧
    (∀ a p b : QuantumPlaneRing (AlgebraicClosure ℚ) hω hm,
      g = a * p * b → Irreducible p → degX p = π.natDegree) ∧
    (Irreducible g ↔ degX g = π.natDegree) :=
  thm_qbarsplit_general hω hm hg hπ_eq hπ hπ_ne_X

end

end TsenAndBrauer

end Papers.arxiv_2607_02751
