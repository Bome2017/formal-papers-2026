module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Polynomial Algebraic and Linear Independence for Lower Bounds

This module proves the algebraic independence of elementary symmetric polynomials
(`esymmPoly_algebraicIndependent`) and the Vieta-based polynomial linear-independence lemma
(`llsz_poly_linear_indep`) used in the lower bound of `arXiv:2611.11550v1` (*Linear bound for
commuting matrix algebra II* by Caihua Luo, Xu Song, and Yilin Zeng, CC0 1.0), under standard
Lean axioms.

## Main Definitions

* `esymmPoly`: elementary symmetric polynomial of degree `s` in `N` variables.
* `llszPolyH`: degree-`2` bilinear polynomials encoding the diagonal/anti-diagonal relations.
* `llszPolyB`: single cross-term monomial `x_0 y_1` separating Vieta root sets.

## Main Results

* `esymmPoly_algebraicIndependent`: elementary symmetric polynomials in `N` variables over a field
  are algebraically independent.
* `llsz_poly_linear_indep`: any polynomial `G` vanishing on `(llszPolyH, llszPolyB)` with
  `degreeOf (p + q - 1) G < choose (p + q - 2) (q - 1)` is identically zero.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11550

open MvPolynomial

/-! ### Elementary Symmetric Polynomials and Algebraic Independence -/

/-- Elementary symmetric polynomial of degree `s` in `N` variables over `F`. -/
def esymmPoly (N s : ℕ) (F : Type*) [CommSemiring F] : MvPolynomial (Fin N) F :=
  ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s, ∏ i ∈ S, MvPolynomial.X i

/-- Definitional expansion of `esymmPoly`. -/
theorem esymmPoly_def (N s : ℕ) (F : Type*) [CommSemiring F] :
    esymmPoly N s F =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s, ∏ i ∈ S, MvPolynomial.X i := by
  rfl

/-- The degree-`0` elementary symmetric polynomial is `1`. -/
@[simp]
theorem esymmPoly_zero (N : ℕ) (F : Type*) [CommSemiring F] :
    esymmPoly N 0 F = 1 := by
  simp [esymmPoly]

private theorem esymmPoly_succ_top (N : ℕ) (F : Type*) [CommSemiring F] :
    esymmPoly (N + 1) (N + 1) F = ∏ i : Fin (N + 1), MvPolynomial.X i := by
  rw [esymmPoly_def, show (Finset.univ : Finset (Fin (N + 1))).powersetCard (N + 1) =
    {Finset.univ} by simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin (N + 1))),
    Finset.sum_singleton]

private theorem eval_snoc_zero_esymmPoly (N s : ℕ) (F : Type*) [CommSemiring F] :
    (MvPolynomial.aeval
      (Fin.snoc (fun i : Fin N ↦ MvPolynomial.X i) (0 : MvPolynomial (Fin N) F)) :
        MvPolynomial (Fin (N + 1)) F →ₐ[F] MvPolynomial (Fin N) F)
      (esymmPoly (N + 1) s F) = esymmPoly N s F := by
  let g : Fin (N + 1) → MvPolynomial (Fin N) F :=
    Fin.snoc (fun i : Fin N ↦ MvPolynomial.X i) 0
  let π : MvPolynomial (Fin (N + 1)) F →ₐ[F] MvPolynomial (Fin N) F := MvPolynomial.aeval g
  change π (esymmPoly (N + 1) s F) = esymmPoly N s F
  rw [esymmPoly_def, map_sum, esymmPoly_def]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Fin (N + 1))).powersetCard s) (fun S ↦ Fin.last N ∈ S)
    (fun S ↦ π (∏ i ∈ S, MvPolynomial.X i))
  have hzero :
      ∑ S ∈ ((Finset.univ : Finset (Fin (N + 1))).powersetCard s).filter
        (fun S ↦ Fin.last N ∈ S), π (∏ i ∈ S, MvPolynomial.X i) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    rw [Finset.mem_filter] at hS
    rw [map_prod]
    exact Finset.prod_eq_zero hS.2 (by simp [π, g])
  rw [← hsplit, hzero, zero_add]
  symm
  refine Finset.sum_bij (fun T _ ↦ T.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, by simpa using hT.2⟩, ?_⟩
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro x _ heq
    have := congrArg Fin.val heq
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega
  · intro T₁ _ T₂ _ h
    exact Finset.map_injective Fin.castSuccEmb h
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    have hmap :
        (S.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn).map Fin.castSuccEmb = S := by
      ext x
      simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        by_cases hxi : x.1 < N
        · exact ⟨⟨x.1, hxi⟩, by simpa [Fin.ext_iff] using hx, Fin.ext rfl⟩
        · have hxlast : x = Fin.last N := by
            rw [Fin.ext_iff, Fin.val_last]
            omega
          exact (hS.2 (hxlast ▸ hx)).elim
    refine ⟨S.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn, ?_, hmap⟩
    rw [Finset.mem_powersetCard]
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map] at hcard
    exact ⟨Finset.subset_univ _, hcard.trans hS.1.2⟩
  · intro T _
    rw [map_prod, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [π, g]

private theorem aeval_snoc_zero_monomial_zero {N : ℕ} {F : Type*} [CommSemiring F]
    (n : Fin (N + 1) →₀ ℕ) (c : F) (hn : n (Fin.last N) = 0) :
    (MvPolynomial.aeval
      (Fin.snoc (fun i : Fin N ↦ MvPolynomial.X i) (0 : MvPolynomial (Fin N) F)) :
        MvPolynomial (Fin (N + 1)) F →ₐ[F] MvPolynomial (Fin N) F)
      (MvPolynomial.monomial n c) =
      MvPolynomial.monomial (n.comapDomain Fin.castSuccEmb Fin.castSuccEmb.injective.injOn) c := by
  rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  congr 1
  rw [Fin.prod_univ_castSucc, hn, pow_zero, mul_one]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Fin.snoc_castSucc]

private theorem aeval_snoc_zero_monomial_pos {N : ℕ} {F : Type*} [CommSemiring F]
    (n : Fin (N + 1) →₀ ℕ) (c : F) (hn : n (Fin.last N) ≠ 0) :
    (MvPolynomial.aeval
      (Fin.snoc (fun i : Fin N ↦ MvPolynomial.X i) (0 : MvPolynomial (Fin N) F)) :
        MvPolynomial (Fin (N + 1)) F →ₐ[F] MvPolynomial (Fin N) F)
      (MvPolynomial.monomial n c) = 0 := by
  rw [MvPolynomial.aeval_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_castSucc]
  simp [hn]

private theorem aeval_snoc_zero_eq_zero_imp_dvd (N : ℕ) (F : Type*) [CommSemiring F]
    (p : MvPolynomial (Fin (N + 1)) F)
    (hp : (MvPolynomial.aeval
      (Fin.snoc (fun i : Fin N ↦ MvPolynomial.X i) (0 : MvPolynomial (Fin N) F)) :
        MvPolynomial (Fin (N + 1)) F →ₐ[F] MvPolynomial (Fin N) F) p = 0) :
    ∃ q : MvPolynomial (Fin (N + 1)) F, p = MvPolynomial.X (Fin.last N) * q ∧
      (p ≠ 0 → q.totalDegree < p.totalDegree) := by
  have hlast : ∀ m ∈ p.support, 1 ≤ m (Fin.last N) := by
    intro m hm
    by_contra hlt
    have hm0 : m (Fin.last N) = 0 := by omega
    let m' : Fin N →₀ ℕ := m.comapDomain Fin.castSuccEmb Fin.castSuccEmb.injective.injOn
    let π : MvPolynomial (Fin (N + 1)) F →ₐ[F] MvPolynomial (Fin N) F := MvPolynomial.aeval
      (Fin.snoc (fun i : Fin N ↦ MvPolynomial.X i) (0 : MvPolynomial (Fin N) F))
    have hcoeff : (π p).coeff m' = p.coeff m := by
      conv_lhs => rw [MvPolynomial.as_sum p, map_sum, MvPolynomial.coeff_sum]
      have hterm : ∀ n ∈ p.support,
          (π (MvPolynomial.monomial n (p.coeff n))).coeff m' =
            if n = m then p.coeff n else 0 := by
        intro n _
        by_cases hn0 : n (Fin.last N) = 0
        · rw [aeval_snoc_zero_monomial_zero n (p.coeff n) hn0, MvPolynomial.coeff_monomial]
          have hiff :
              (n.comapDomain Fin.castSuccEmb Fin.castSuccEmb.injective.injOn = m') ↔ n = m := by
            refine ⟨fun heq ↦ ?_, fun heq ↦ heq ▸ rfl⟩
            ext x
            by_cases hxi : x.1 < N
            · exact DFunLike.congr_fun heq ⟨x.1, hxi⟩
            · have hxlast : x = Fin.last N := by rw [Fin.ext_iff, Fin.val_last]; omega
              rw [hxlast]
              exact hn0.trans hm0.symm
          change (if n.comapDomain Fin.castSuccEmb Fin.castSuccEmb.injective.injOn = m'
              then p.coeff n else 0) = if n = m then p.coeff n else 0
          simp only [hiff]
        · rw [show π (MvPolynomial.monomial n (p.coeff n)) = 0 from
            aeval_snoc_zero_monomial_pos n (p.coeff n) hn0]
          split_ifs with hnm <;> simp_all
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hm]
    have h0 : (π p).coeff m' = 0 := by simp [π, hp]
    rw [hcoeff] at h0
    exact (MvPolynomial.mem_support_iff.mp hm) h0
  let q : MvPolynomial (Fin (N + 1)) F :=
    ∑ m ∈ p.support, MvPolynomial.monomial (m - Finsupp.single (Fin.last N) 1) (p.coeff m)
  refine ⟨q, ?_, ?_⟩
  · conv_lhs => rw [MvPolynomial.as_sum p]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (hlast m hm))]
  · intro hpne
    have hsupp_ne : p.support.Nonempty := by
      rwa [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
    have htot_pos : 0 < p.totalDegree := by
      obtain ⟨m, hm⟩ := hsupp_ne
      have hm_deg : 1 ≤ m.sum (fun _ k ↦ k) := by
        calc
          1 ≤ m (Fin.last N) := hlast m hm
          _ ≤ ∑ i : Fin (N + 1), m i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
          _ = m.sum (fun _ k ↦ k) :=
            (Finsupp.sum_fintype m (fun _ k ↦ k) (fun _ ↦ rfl)).symm
      exact lt_of_lt_of_le hm_deg (Finset.le_sup (f := fun n : Fin (N + 1) →₀ ℕ ↦
        n.sum (fun _ k ↦ k)) hm)
    rw [MvPolynomial.totalDegree, Finset.sup_lt_iff htot_pos]
    intro d hd
    have hd' : ∃ m ∈ p.support, d = m - Finsupp.single (Fin.last N) 1 := by
      by_contra hno
      push Not at hno
      have hcd : q.coeff d = 0 := by
        simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun m hm ↦ ite_eq_right_iff.mpr fun heq ↦ (hno m hm heq.symm).elim
      exact (MvPolynomial.mem_support_iff.mp hd) hcd
    obtain ⟨m, hm, rfl⟩ := hd'
    have hsum_add :
        (m - Finsupp.single (Fin.last N) 1).sum (fun _ k ↦ k) + 1 = m.sum (fun _ k ↦ k) := by
      rw [Finsupp.sum_fintype _ (fun _ k ↦ k) (fun _ ↦ rfl),
        Finsupp.sum_fintype _ (fun _ k ↦ k) (fun _ ↦ rfl)]
      have hle : Finsupp.single (Fin.last N) 1 ≤ m := Finsupp.single_le_iff.mpr (hlast m hm)
      have := congrArg (fun f : Fin (N + 1) →₀ ℕ ↦ ∑ i : Fin (N + 1), f i)
        (add_tsub_cancel_of_le hle)
      simpa [Finset.sum_add_distrib, add_comm] using this
    have hm_le : m.sum (fun _ k ↦ k) ≤ p.totalDegree :=
      Finset.le_sup (f := fun n : Fin (N + 1) →₀ ℕ ↦ n.sum (fun _ k ↦ k)) hm
    omega

/-- Elementary symmetric polynomials `esymmPoly N 1, ..., esymmPoly N N` are algebraically
independent over any field `F`. -/
theorem esymmPoly_algebraicIndependent (F : Type*) [Field F] (N : ℕ)
    (p : MvPolynomial (Fin N) F)
    (hp : MvPolynomial.aeval (fun s : Fin N ↦ esymmPoly N (s.1 + 1) F) p = 0) :
    p = 0 := by
  induction N with
  | zero =>
    have hconst : p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
      ext m
      have hm : m = 0 := Subsingleton.elim m 0
      subst hm
      rw [MvPolynomial.coeff_C, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        MvPolynomial.constantCoeff_eq]
    rw [hconst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at hp
    rw [← map_zero (MvPolynomial.C (σ := Fin 0) (R := F))] at hp
    have hc : MvPolynomial.constantCoeff p = 0 := MvPolynomial.C_injective (Fin 0) F hp
    rw [hconst, hc, map_zero]
  | succ N ih =>
    suffices h : ∀ d : ℕ, ∀ p : MvPolynomial (Fin (N + 1)) F, p.totalDegree ≤ d →
        MvPolynomial.aeval (fun s : Fin (N + 1) ↦ esymmPoly (N + 1) (s.1 + 1) F) p = 0 →
        p = 0 from
      h p.totalDegree p le_rfl hp
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ihd =>
      intro p hdeg hp
      let π : MvPolynomial (Fin (N + 1)) F →ₐ[F] MvPolynomial (Fin N) F := MvPolynomial.aeval
        (Fin.snoc (fun i : Fin N ↦ MvPolynomial.X i) (0 : MvPolynomial (Fin N) F))
      have hπ :
          MvPolynomial.aeval (fun i : Fin N ↦ esymmPoly N (i.1 + 1) F) (π p) = 0 := by
        have hcomp :
            MvPolynomial.aeval (fun i : Fin N ↦ esymmPoly N (i.1 + 1) F) (π p) =
              π (MvPolynomial.aeval (fun s : Fin (N + 1) ↦ esymmPoly (N + 1) (s.1 + 1) F) p) := by
          rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
            MvPolynomial.comp_aeval]
          refine DFunLike.congr_fun (congrArg MvPolynomial.aeval (funext fun s ↦ ?_)) p
          by_cases hs : s.1 < N
          · obtain ⟨i, rfl⟩ : ∃ i : Fin N, i.castSucc = s := ⟨⟨s.1, hs⟩, Fin.ext rfl⟩
            simpa [π] using (eval_snoc_zero_esymmPoly N (i.1 + 1) F).symm
          · have hsl : s = Fin.last N := by rw [Fin.ext_iff, Fin.val_last]; omega
            subst hsl
            simp only [π, Fin.snoc_last, map_zero, Fin.val_last]
            rw [esymmPoly_succ_top, map_prod]
            exact (Finset.prod_eq_zero (Finset.mem_univ (Fin.last N)) (by simp)).symm
        rw [hcomp, hp, map_zero]
      have hp_dvd : π p = 0 := ih (π p) hπ
      obtain ⟨q, hpq, hdegq⟩ := aeval_snoc_zero_eq_zero_imp_dvd N F p hp_dvd
      by_cases hp0 : p = 0
      · exact hp0
      · have hq0_eval :
            MvPolynomial.aeval (fun s : Fin (N + 1) ↦ esymmPoly (N + 1) (s.1 + 1) F) q = 0 := by
          have hmul :
              esymmPoly (N + 1) (N + 1) F *
                MvPolynomial.aeval (fun s : Fin (N + 1) ↦ esymmPoly (N + 1) (s.1 + 1) F) q = 0 := by
            have hlast :
                (MvPolynomial.aeval (R := F)
                  (fun s : Fin (N + 1) ↦ esymmPoly (N + 1) (s.1 + 1) F))
                  (MvPolynomial.X (Fin.last N)) = esymmPoly (N + 1) (N + 1) F := by
              rw [MvPolynomial.aeval_X, Fin.val_last]
            rw [← hlast, ← map_mul, ← hpq, hp]
          have hne : esymmPoly (N + 1) (N + 1) F ≠ 0 := by
            rw [esymmPoly_succ_top]
            exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ MvPolynomial.X_ne_zero i
          exact (mul_eq_zero.mp hmul).resolve_left hne
        have hqdeg : q.totalDegree < d := lt_of_lt_of_le (hdegq hp0) hdeg
        have hq0 : q = 0 := ihd q.totalDegree hqdeg q le_rfl hq0_eval
        rw [hpq, hq0, mul_zero]

/-! ### LLSZ Polynomials and Vieta Linear Independence -/

/-- Degree-`2` bilinear polynomials `H_s = ∑_{i+j=s} x_i y_j` for `0 ≤ s < p + q - 1`. -/
def llszPolyH (p q : ℕ) (F : Type*) [CommSemiring F] (s : Fin (p + q - 1)) :
    MvPolynomial (Fin p ⊕ Fin q) F :=
  ∑ i : Fin p, ∑ j : Fin q,
    if i.1 + j.1 = s.1 then MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) else 0

/-- Definitional expansion of `llszPolyH`. -/
theorem llszPolyH_def (p q : ℕ) (F : Type*) [CommSemiring F] (s : Fin (p + q - 1)) :
    llszPolyH p q F s = ∑ i : Fin p, ∑ j : Fin q,
      if i.1 + j.1 = s.1 then MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) else 0 := by
  rfl

/-- Distinguishing monomial `B = x_0 y_1`. -/
def llszPolyB (p q : ℕ) (F : Type*) [CommSemiring F] (hp : 2 ≤ p) (hq : 2 ≤ q) :
    MvPolynomial (Fin p ⊕ Fin q) F :=
  MvPolynomial.X (Sum.inl ⟨0, by omega⟩) * MvPolynomial.X (Sum.inr ⟨1, by omega⟩)

/-- Definitional expansion of `llszPolyB`. -/
theorem llszPolyB_def (p q : ℕ) (F : Type*) [CommSemiring F] (hp : 2 ≤ p) (hq : 2 ≤ q) :
    llszPolyB p q F hp hq =
      MvPolynomial.X (Sum.inl ⟨0, by omega⟩) * MvPolynomial.X (Sum.inr ⟨1, by omega⟩) := by
  rfl

private theorem coeff_prod_one_add_C_mul_X {ι R : Type*} [CommSemiring R]
    (U : Finset ι) (f : ι → R) (d : ℕ) :
    (∏ i ∈ U, ((1 : Polynomial R) + Polynomial.C (f i) * Polynomial.X)).coeff d =
      ∑ T ∈ U.powersetCard d, ∏ i ∈ T, f i := by
  classical
  have hprod :
      ∏ i ∈ U, ((1 : Polynomial R) + Polynomial.C (f i) * Polynomial.X) =
        ∑ T ∈ U.powerset, Polynomial.C (∏ i ∈ T, f i) * Polynomial.X ^ T.card := by
    rw [Finset.prod_congr rfl (fun i _ ↦ add_comm (1 : Polynomial R) _), Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, map_prod, Finset.prod_const]
  rw [hprod, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases h : T.card = d
  · simp [h]
  · simp [h, Ne.symm h]

private theorem natDegree_prod_one_add_C_mul_X_le {ι R : Type*} [CommRing R] [Nontrivial R]
    (U : Finset ι) (f : ι → R) :
    (∏ i ∈ U, ((1 : Polynomial R) + Polynomial.C (f i) * Polynomial.X)).natDegree ≤ U.card := by
  calc
    (∏ i ∈ U, ((1 : Polynomial R) + Polynomial.C (f i) * Polynomial.X)).natDegree
        ≤ ∑ i ∈ U, ((1 : Polynomial R) + Polynomial.C (f i) * Polynomial.X).natDegree :=
      Polynomial.natDegree_prod_le U _
    _ ≤ ∑ _i ∈ U, 1 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      have hdeg1 : ((1 : Polynomial R)).natDegree = 0 := Polynomial.natDegree_one
      have hdeg2 : (Polynomial.C (f i) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_mul_le).trans (by simp)
      omega
    _ = U.card := by simp

private theorem llsz_vieta_eval (F : Type*) [Field F] {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (S : Finset (Fin (p + q - 2)))
    (hS : S ∈ (Finset.univ : Finset (Fin (p + q - 2))).powersetCard (q - 1)) :
    ∃ φ_S : MvPolynomial (Fin p ⊕ Fin q) F →ₐ[F] MvPolynomial (Option (Fin (p + q - 2))) F,
      (∀ s : Fin (p + q - 1),
        φ_S (llszPolyH p q F s) =
          MvPolynomial.X none * (esymmPoly (p + q - 2) s.1 F).rename some) ∧
      φ_S (llszPolyB p q F hp hq) =
        MvPolynomial.X none * ∑ j ∈ S, MvPolynomial.X (some j) := by
  let R := MvPolynomial (Option (Fin (p + q - 2))) F
  let P_S : Polynomial R := Polynomial.C (MvPolynomial.X none) *
    ∏ i ∈ Finset.univ \ S, (1 + Polynomial.C (MvPolynomial.X (some i)) * Polynomial.X)
  let Q_S : Polynomial R :=
    ∏ j ∈ S, (1 + Polynomial.C (MvPolynomial.X (some j)) * Polynomial.X)
  let φ_S : MvPolynomial (Fin p ⊕ Fin q) F →ₐ[F] R :=
    MvPolynomial.aeval (Sum.elim (fun i : Fin p ↦ P_S.coeff i.1)
      (fun j : Fin q ↦ Q_S.coeff j.1))
  rw [Finset.mem_powersetCard] at hS
  have hPdeg : P_S.natDegree ≤ p - 1 := by
    have hcard : (Finset.univ \ S).card = p - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
        hS.2]
      omega
    calc
      P_S.natDegree ≤
          (∏ i ∈ Finset.univ \ S,
            ((1 : Polynomial R) + Polynomial.C (MvPolynomial.X (some i)) * Polynomial.X)).natDegree
          := Polynomial.natDegree_C_mul_le _ _
      _ ≤ (Finset.univ \ S).card := natDegree_prod_one_add_C_mul_X_le _ _
      _ = p - 1 := hcard
  have hQdeg : Q_S.natDegree ≤ q - 1 := by
    calc
      Q_S.natDegree ≤ S.card := natDegree_prod_one_add_C_mul_X_le _ _
      _ = q - 1 := hS.2
  have hprod :
      P_S * Q_S = Polynomial.C (MvPolynomial.X none) *
        ∏ k : Fin (p + q - 2),
          ((1 : Polynomial R) + Polynomial.C (MvPolynomial.X (some k)) * Polynomial.X) := by
    dsimp only [P_S, Q_S]
    rw [mul_assoc, Finset.prod_sdiff (Finset.subset_univ S)]
  refine ⟨φ_S, ⟨?_, ?_⟩⟩
  · intro s
    rw [llszPolyH_def, map_sum]
    simp only [map_sum, apply_ite, map_zero, map_mul]
    have hval :
        (∑ i : Fin p, ∑ j : Fin q,
            if i.1 + j.1 = s.1 then φ_S (MvPolynomial.X (Sum.inl i)) *
              φ_S (MvPolynomial.X (Sum.inr j)) else 0) =
          ∑ i : Fin p, ∑ j : Fin q,
            if i.1 + j.1 = s.1 then P_S.coeff i.1 * Q_S.coeff j.1 else 0 := by
      dsimp only [φ_S]
      simp [MvPolynomial.aeval_X]
    have hsum :
        (∑ i : Fin p, ∑ j : Fin q,
            if i.1 + j.1 = s.1 then P_S.coeff i.1 * Q_S.coeff j.1 else 0) =
          (P_S * Q_S).coeff s.1 := by
      have hprod_sum :
          (∑ i : Fin p, ∑ j : Fin q,
              if i.1 + j.1 = s.1 then P_S.coeff i.1 * Q_S.coeff j.1 else 0) =
            ∑ x ∈ (Finset.univ : Finset (Fin p × Fin q)).filter (fun x ↦ x.1.1 + x.2.1 = s.1),
              P_S.coeff x.1.1 * Q_S.coeff x.2.1 := by
        rw [← Fintype.sum_prod_type (fun x : Fin p × Fin q ↦
          if x.1.1 + x.2.1 = s.1 then P_S.coeff x.1.1 * Q_S.coeff x.2.1 else 0)]
        rw [Finset.sum_filter]
      rw [hprod_sum, Polynomial.coeff_mul]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal s.1)
        (fun x ↦ x.1 < p ∧ x.2 < q)]
      have hzero_out :
          ∑ x ∈ (Finset.antidiagonal s.1).filter (fun x ↦ ¬(x.1 < p ∧ x.2 < q)),
            P_S.coeff x.1 * Q_S.coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_filter] at hx
        by_cases hxp : p ≤ x.1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show P_S.natDegree < x.1 by omega),
            zero_mul]
        · have hxq : q ≤ x.2 := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show Q_S.natDegree < x.2 by omega),
            mul_zero]
      rw [hzero_out, add_zero]
      refine Finset.sum_bij (fun x hx ↦
          (⟨x.1, ((Finset.mem_filter.mp hx).2).1⟩, ⟨x.2, ((Finset.mem_filter.mp hx).2).2⟩))
        ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx.1
      · intro x₁ _ x₂ _ h
        ext <;> simp only [Prod.mk.injEq, Fin.ext_iff] at h <;> tauto
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨(y.1.1, y.2.1), Finset.mem_filter.mpr
          ⟨Finset.mem_antidiagonal.mpr hy, y.1.2, y.2.2⟩, rfl⟩
      · intro _ _
        rfl
    rw [hval, hsum, hprod, Polynomial.coeff_C_mul,
      coeff_prod_one_add_C_mul_X Finset.univ (fun k ↦ MvPolynomial.X (some k)) s.1,
      esymmPoly_def, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun T _ ↦ by rw [map_prod]; simp [MvPolynomial.rename_X]
  · rw [llszPolyB_def, map_mul]
    dsimp only [φ_S]
    simp only [MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
    have hP0 : P_S.coeff 0 = MvPolynomial.X none := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod]
      simp [Polynomial.eval_add, Polynomial.eval_mul]
    have hQ1 : Q_S.coeff 1 = ∑ j ∈ S, MvPolynomial.X (some j) := by
      rw [coeff_prod_one_add_C_mul_X S (fun j ↦ MvPolynomial.X (some j)) 1,
        Finset.powersetCard_one, Finset.sum_map]
      simp
    rw [hP0, hQ1]

private theorem llsz_root_inj (F : Type*) [Field F] (M : ℕ) :
    Function.Injective (fun S : Finset (Fin M) ↦
      (MvPolynomial.X none : MvPolynomial (Option (Fin M)) F) *
        ∑ j ∈ S, MvPolynomial.X (some j)) := by
  intro S T hST
  have hsum : ∑ j ∈ S, (MvPolynomial.X (some j) : MvPolynomial (Option (Fin M)) F) =
      ∑ j ∈ T, MvPolynomial.X (some j) :=
    mul_left_cancel₀ (MvPolynomial.X_ne_zero none) hST
  ext x
  have hcoeff := congrArg (fun q : MvPolynomial (Option (Fin M)) F ↦
    q.coeff (Finsupp.single (some x) 1)) hsum
  have heq : ∀ j : Fin M,
      (Finsupp.single (some j) 1 = Finsupp.single (some x) 1) ↔ j = x := fun j ↦ by
    rw [Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0), Option.some.injEq]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_X, heq, Finset.sum_ite_eq'] at hcoeff
  split_ifs at hcoeff with hxS hxT <;> simp_all

private theorem homog_aeval_cons_one_inj (F : Type*) [CommSemiring F] (M d : ℕ)
    (h : MvPolynomial (Fin (M + 1)) F) (hh : h.IsHomogeneous d)
    (h0 : (MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin M) F) MvPolynomial.X) :
      MvPolynomial (Fin (M + 1)) F →ₐ[F] MvPolynomial (Fin M) F) h = 0) :
    h = 0 := by
  let succEmb : Fin M ↪ Fin (M + 1) := ⟨Fin.succ, fun _ _ h ↦ Fin.succ_inj.mp h⟩
  let evalOne : MvPolynomial (Fin (M + 1)) F →ₐ[F] MvPolynomial (Fin M) F :=
    MvPolynomial.aeval (Fin.cons 1 MvPolynomial.X)
  ext m
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hmdeg : Finsupp.degree m = d
  · let m' : Fin M →₀ ℕ := m.comapDomain succEmb succEmb.injective.injOn
    have hcoeff : (evalOne h).coeff m' = h.coeff m := by
      conv_lhs => rw [MvPolynomial.as_sum h, map_sum, MvPolynomial.coeff_sum]
      have heval_mon (n : Fin (M + 1) →₀ ℕ) (c : F) :
          evalOne (MvPolynomial.monomial n c) =
            MvPolynomial.monomial (n.comapDomain succEmb succEmb.injective.injOn) c := by
        rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
        congr 1
        rw [Fin.prod_univ_succ, Fin.cons_zero, one_pow, one_mul]
        exact Finset.prod_congr rfl fun j _ ↦ rfl
      simp_rw [heval_mon, MvPolynomial.coeff_monomial]
      have huniq : ∀ n ∈ h.support,
          (n.comapDomain succEmb succEmb.injective.injOn = m') ↔ n = m := by
        intro n hn
        refine ⟨fun hnm ↦ ?_, fun hnm ↦ hnm ▸ rfl⟩
        have hndeg : Finsupp.degree n = d := by
          by_contra hne
          exact (MvPolynomial.mem_support_iff.mp hn) (hh.coeff_eq_zero hne)
        have htail : ∀ j : Fin M, n j.succ = m j.succ := fun j ↦ DFunLike.congr_fun hnm j
        have hdeg_eq (f : Fin (M + 1) →₀ ℕ) :
            Finsupp.degree f = f 0 + ∑ j : Fin M, f j.succ := by
          rw [Finsupp.degree, ← Fin.sum_univ_succ (fun i ↦ f i)]
          exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ by
            simpa [Finsupp.mem_support_iff] using hi)
        have h0_eq : n 0 = m 0 := by
          have hsum_tail : ∑ j : Fin M, n j.succ = ∑ j : Fin M, m j.succ :=
            Finset.sum_congr rfl fun j _ ↦ htail j
          have hn' := hdeg_eq n
          have hm' := hdeg_eq m
          omega
        ext x
        obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ x
        · exact h0_eq
        · exact htail j
      have hsum_eq :
          (∑ n ∈ h.support,
              if n.comapDomain succEmb succEmb.injective.injOn = m' then h.coeff n else 0) =
            ∑ n ∈ h.support, if n = m then h.coeff n else 0 :=
        Finset.sum_congr rfl fun n hn ↦ by simp [huniq n hn]
      rw [hsum_eq, Finset.sum_ite_eq']
      by_cases hm_supp : m ∈ h.support
      · simp [hm_supp]
      · simp [hm_supp, MvPolynomial.notMem_support_iff.mp hm_supp]
    have hcoeff0 : (evalOne h).coeff m' = 0 := by simp [evalOne, h0]
    exact hcoeff.symm.trans hcoeff0
  · exact hh.coeff_eq_zero hmdeg

private theorem optionEquivLeft_rename_some (F : Type*) [CommSemiring F] (M : ℕ)
    (q : MvPolynomial (Fin M) F) :
    (MvPolynomial.optionEquivLeft F (Fin M)) (q.rename some) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.rename_C, MvPolynomial.optionEquivLeft_C]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | mul_X a i ha =>
    rw [map_mul, MvPolynomial.rename_X, map_mul, ha, MvPolynomial.optionEquivLeft_X_some, map_mul]

private theorem aeval_hval_eq_zero_imp_zero (F : Type*) [Field F] (M : ℕ)
    (f : MvPolynomial (Fin (M + 1)) F)
    (hf : (MvPolynomial.aeval (fun s : Fin (M + 1) ↦
        (MvPolynomial.X none : MvPolynomial (Option (Fin M)) F) *
          (esymmPoly M s.1 F).rename some) :
        MvPolynomial (Fin (M + 1)) F →ₐ[F] MvPolynomial (Option (Fin M)) F) f = 0) :
    f = 0 := by
  let R := MvPolynomial (Option (Fin M)) F
  let hval : Fin (M + 1) → R := fun s ↦ MvPolynomial.X none * (esymmPoly M s.1 F).rename some
  let g : Fin (M + 1) → MvPolynomial (Fin M) F :=
    Fin.cons 1 (fun j : Fin M ↦ esymmPoly M (j.1 + 1) F)
  let evalH : MvPolynomial (Fin (M + 1)) F →ₐ[F] R := MvPolynomial.aeval hval
  let evalG : MvPolynomial (Fin (M + 1)) F →ₐ[F] MvPolynomial (Fin M) F := MvPolynomial.aeval g
  have hg_val : ∀ s : Fin (M + 1), hval s = MvPolynomial.X none * (g s).rename some := by
    intro s
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ s <;> simp [hval, g]
  have hhom_eval : ∀ d : ℕ, ∀ h : MvPolynomial (Fin (M + 1)) F, h.IsHomogeneous d →
      evalH h = MvPolynomial.X none ^ d * (evalG h).rename some := by
    intro d h hh
    conv_lhs => rw [MvPolynomial.as_sum h, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum h, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmdeg : Finsupp.degree m = d := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp hm) (hh.coeff_eq_zero hne)
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.rename_C,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      map_prod]
    simp_rw [hg_val, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_pow]
    have hsum_m : ∑ i : Fin (M + 1), m i = d := by
      rw [← hmdeg, Finsupp.degree]
      exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ by
        simpa [Finsupp.mem_support_iff] using hi)).symm
    rw [hsum_m]
    ring
  have hpoly :
      ∑ d ∈ Finset.range (f.totalDegree + 1),
          Polynomial.C (evalG (MvPolynomial.homogeneousComponent d f)) * Polynomial.X ^ d = 0 := by
    have hsum_h :
        ∑ d ∈ Finset.range (f.totalDegree + 1),
            MvPolynomial.X none ^ d * (evalG (MvPolynomial.homogeneousComponent d f)).rename some =
          0 := by
      calc
        ∑ d ∈ Finset.range (f.totalDegree + 1),
            MvPolynomial.X none ^ d *
              (evalG (MvPolynomial.homogeneousComponent d f)).rename some
            = ∑ d ∈ Finset.range (f.totalDegree + 1),
                evalH (MvPolynomial.homogeneousComponent d f) :=
          Finset.sum_congr rfl fun d _ ↦ (hhom_eval d _
            (MvPolynomial.homogeneousComponent_isHomogeneous d f)).symm
        _ = evalH (∑ d ∈ Finset.range (f.totalDegree + 1),
              MvPolynomial.homogeneousComponent d f) := (map_sum _ _ _).symm
        _ = evalH f := by rw [MvPolynomial.sum_homogeneousComponent]
        _ = 0 := hf
    have hmp := congrArg (MvPolynomial.optionEquivLeft F (Fin M)) hsum_h
    rw [map_zero, map_sum] at hmp
    refine Eq.trans (Finset.sum_congr rfl fun d _ ↦ ?_) hmp
    rw [map_mul, map_pow, MvPolynomial.optionEquivLeft_X_none,
      optionEquivLeft_rename_some F M _, mul_comm]
  have hcomp_zero : ∀ d ∈ Finset.range (f.totalDegree + 1),
      MvPolynomial.homogeneousComponent d f = 0 := by
    intro d hd
    have hcoeff := congrArg (Polynomial.lcoeff (MvPolynomial (Fin M) F) d) hpoly
    rw [map_zero, map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single d] at hcoeff
    · rw [ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim] at hcoeff
      have hg_comp :
          evalG (MvPolynomial.homogeneousComponent d f) =
            (MvPolynomial.aeval (fun j : Fin M ↦ esymmPoly M (j.1 + 1) F) :
              MvPolynomial (Fin M) F →ₐ[F] MvPolynomial (Fin M) F)
              ((MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin M) F) MvPolynomial.X) :
                MvPolynomial (Fin (M + 1)) F →ₐ[F] MvPolynomial (Fin M) F)
                (MvPolynomial.homogeneousComponent d f)) := by
        dsimp only [evalG]
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        congr 1
        ext s
        obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ s <;> simp [g]
      rw [hg_comp] at hcoeff
      exact homog_aeval_cons_one_inj F M d _
        (MvPolynomial.homogeneousComponent_isHomogeneous d f)
        (esymmPoly_algebraicIndependent F M _ hcoeff)
    · intro k _ hkd
      exact ite_eq_right_iff.mpr fun hdk ↦ (hkd hdk.symm).elim
    · intro hnot
      exact (hnot hd).elim
  rw [← MvPolynomial.sum_homogeneousComponent f]
  exact Finset.sum_eq_zero fun d hd ↦ hcomp_zero d hd

private def llszEquiv (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Fin (p + q) ≃ Option (Fin (p + q - 1)) where
  toFun k := if hk : k.1 < p + q - 1 then some ⟨k.1, hk⟩ else none
  invFun
    | some s => ⟨s.1, by omega⟩
    | none => ⟨p + q - 1, by omega⟩
  left_inv k := by
    by_cases hk : k.1 < p + q - 1
    · simp [hk]
    · have hkN : k.1 = p + q - 1 := by omega
      simp [Fin.ext_iff, hkN]
  right_inv o := by
    cases o with
    | some s =>
      have hs : s.1 < p + q - 1 := s.2
      simp [hs]
    | none =>
      simp

private theorem llsz_eval_compat {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hval : Fin (p + q - 1) → R)
    (φ : MvPolynomial (Fin p ⊕ Fin q) F →ₐ[F] R) (r : R)
    (hH : ∀ s : Fin (p + q - 1), φ (llszPolyH p q F s) = hval s)
    (hB : φ (llszPolyB p q F hp hq) = r)
    (Q : MvPolynomial (Fin (p + q)) F) :
    (((MvPolynomial.optionEquivLeft F (Fin (p + q - 1)))
        (MvPolynomial.rename (llszEquiv p q hp hq) Q)).map
          (MvPolynomial.aeval hval).toRingHom).eval r =
      φ (MvPolynomial.aeval (fun k : Fin (p + q) ↦
        if hk : k.1 < p + q - 1 then llszPolyH p q F ⟨k.1, hk⟩
        else llszPolyB p q F hp hq) Q) := by
  let e := llszEquiv p q hp hq
  let evalH : MvPolynomial (Fin (p + q - 1)) F →+* R := (MvPolynomial.aeval hval).toRingHom
  let Φ : MvPolynomial (Fin (p + q)) F →+* Polynomial (MvPolynomial (Fin (p + q - 1)) F) :=
    (MvPolynomial.optionEquivLeft F (Fin (p + q - 1))).toRingHom.comp
      (MvPolynomial.renameEquiv F e).toRingHom
  let lhs : MvPolynomial (Fin (p + q)) F →+* R :=
    (Polynomial.evalRingHom r).comp ((Polynomial.mapRingHom evalH).comp Φ)
  let rhs : MvPolynomial (Fin (p + q)) F →+* R :=
    (φ.comp (MvPolynomial.aeval (fun k : Fin (p + q) ↦
      if hk : k.1 < p + q - 1 then llszPolyH p q F ⟨k.1, hk⟩
      else llszPolyB p q F hp hq))).toRingHom
  suffices h : lhs = rhs from RingHom.congr_fun h Q
  refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun k ↦ ?_)
  · simp [lhs, rhs, Φ, evalH]
  · change Polynomial.eval r (Polynomial.map evalH
        ((MvPolynomial.optionEquivLeft F (Fin (p + q - 1)))
          (MvPolynomial.rename e (MvPolynomial.X k)))) =
      φ (MvPolynomial.aeval (fun k : Fin (p + q) ↦
        if hk : k.1 < p + q - 1 then llszPolyH p q F ⟨k.1, hk⟩
        else llszPolyB p q F hp hq) (MvPolynomial.X k))
    rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]
    by_cases hk : k.1 < p + q - 1
    · have hek : e k = some ⟨k.1, hk⟩ := by simp [e, llszEquiv, hk]
      rw [hek, MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C, Polynomial.eval_C]
      simp only [hk, ↓reduceDIte]
      rw [hH ⟨k.1, hk⟩]
      exact MvPolynomial.aeval_X hval ⟨k.1, hk⟩
    · have hek : e k = none := by simp [e, llszEquiv, hk]
      rw [hek, MvPolynomial.optionEquivLeft_X_none, Polynomial.map_X, Polynomial.eval_X]
      simp only [hk, ↓reduceDIte]
      exact hB.symm

/-- Any polynomial `G` of degree `< choose (p + q - 2) (q - 1)` in the last variable that
vanishes on `(llszPolyH, llszPolyB)` is identically zero. -/
theorem llsz_poly_linear_indep (F : Type*) [Field F] {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (G : MvPolynomial (Fin (p + q)) F)
    (hdeg : G.degreeOf ⟨p + q - 1, by omega⟩ < Nat.choose (p + q - 2) (q - 1))
    (hzero : MvPolynomial.aeval (fun k : Fin (p + q) ↦
      if hk : k.1 < p + q - 1 then llszPolyH p q F ⟨k.1, hk⟩
      else llszPolyB p q F hp hq) G = 0) :
    G = 0 := by
  classical
  let M := p + q - 2
  let N := p + q - 1
  have hN : N = M + 1 := by omega
  let e := llszEquiv p q hp hq
  let Φ : MvPolynomial (Fin (p + q)) F ≃ₐ[F] Polynomial (MvPolynomial (Fin N) F) :=
    (MvPolynomial.renameEquiv F e).trans (MvPolynomial.optionEquivLeft F (Fin N))
  let P : Polynomial (MvPolynomial (Fin N) F) := Φ G
  have hPdeg : P.natDegree < Nat.choose M (q - 1) := by
    have hNlt : N < p + q := by dsimp [N]; omega
    have henone : e ⟨N, hNlt⟩ = none := by simp [e, llszEquiv, N]
    dsimp only [P, Φ, AlgEquiv.trans_apply]
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.natDegree_optionEquivLeft, ← henone,
      MvPolynomial.degreeOf_rename_of_injective e.injective]
    exact hdeg
  let R := MvPolynomial (Option (Fin M)) F
  let hval : Fin N → R := fun s ↦ MvPolynomial.X none * (esymmPoly M s.1 F).rename some
  let evalH : MvPolynomial (Fin N) F →+* R := (MvPolynomial.aeval hval).toRingHom
  let P_eval : Polynomial R := P.map evalH
  have hPeval_deg : P_eval.natDegree < Nat.choose M (q - 1) :=
    lt_of_le_of_lt Polynomial.natDegree_map_le hPdeg
  let rootOf : Finset (Fin M) → R := fun S ↦
    MvPolynomial.X none * ∑ j ∈ S, MvPolynomial.X (some j)
  have hroots : ∀ S ∈ (Finset.univ : Finset (Fin M)).powersetCard (q - 1),
      P_eval.IsRoot (rootOf S) := by
    intro S hS
    obtain ⟨φ_S, hH, hB⟩ := llsz_vieta_eval F hp hq S hS
    rw [Polynomial.IsRoot.def]
    have hcompat := llsz_eval_compat hp hq hval φ_S (rootOf S) hH hB G
    dsimp only [P_eval, P, Φ, evalH, e, AlgEquiv.trans_apply]
    rw [MvPolynomial.renameEquiv_apply]
    exact hcompat.trans (by rw [hzero, map_zero])
  have hPeval_zero : P_eval = 0 := by
    by_contra hne
    let rootsSet : Finset R :=
      ((Finset.univ : Finset (Fin M)).powersetCard (q - 1)).image rootOf
    have hcard_roots : rootsSet.card = Nat.choose M (q - 1) := by
      rw [Finset.card_image_of_injective _ (llsz_root_inj F M),
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hsub : rootsSet ⊆ P_eval.roots.toFinset := by
      intro r hr
      rw [Finset.mem_image] at hr
      obtain ⟨S, hS, rfl⟩ := hr
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hroots S hS
    have hle : rootsSet.card ≤ P_eval.natDegree :=
      (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P_eval))
    omega
  have hP_zero : P = 0 := by
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff]
    have hcoeff : evalH (P.coeff P.natDegree) = 0 := by
      have := congrArg (fun Q : Polynomial R ↦ Q.coeff P.natDegree) hPeval_zero
      simpa [P_eval] using this
    have hf'0 := aeval_hval_eq_zero_imp_zero F M
      (MvPolynomial.rename (Fin.cast hN) (P.coeff P.natDegree))
      (by rw [MvPolynomial.aeval_rename]; exact hcoeff)
    exact MvPolynomial.rename_injective (f := Fin.cast hN)
      (fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (M + 1) → ℕ) h))
      (hf'0.trans (map_zero _).symm)
  exact Φ.injective (hP_zero.trans (map_zero Φ).symm)

end Papers.arxiv_2611_11550
