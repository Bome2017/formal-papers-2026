module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manon Blanc, Prateek Dwivedi, Magnus Rahbek
   Dalgaard Hansen, Nutan Limaye, Meena Mahajan, "Tight Lower Bounds for Algebraic Communication
   and Applications", arXiv:2609.17082, https://arxiv.org/abs/2609.17082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17082.Framework
public import Papers.arxiv_2609_17082.EqualityAndSparseDiff

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# New Probabilistic Communication Lower Bounds (§1 Theorem 1.1, §6)

This module proves all communication lower bounds and matching tight bounds of Section 6 and
Theorem 1.1 of `arXiv:2609.17082` under standard Lean axioms:

* **$\varepsilon$-Equality (§6.1, `main.tex:1603-1704`)**:
  * **Lemma 6.1 (`lem:epsilon-equality-irreducible`)**: `irreducible_epsEqPoly_complex` and
    `irreducible_epsEqPoly_real`.
  * **Theorem 6.2 (`thm:epsilon-equality`)**: `pccReal_dccReal_epsEqPoly` and
    `pccComplex_dccComplex_epsEqPoly` ($\mathrm{PCC} = \mathrm{DCC} = 2n$ for $n \ge 2,
    \varepsilon > 0$).
* **$\varepsilon$-Hypercube (§6.2, `main.tex:1706-1849`)**:
  * **Lemma 6.3 (`lem:p_epsilon-irreducible`)**: `irreducible_epsHcPoly_complex` and
    `irreducible_epsHcPoly_real` ($n \ge 3$).
  * **Remark 6.4 (`main.tex:1734-1736`)**: `irreducible_epsHcPoly_real_two` ($n = 2,
    \varepsilon \neq 1$ over $\mathbb{R}$).
  * **Lemma 6.5 (`lem:hessian-p`)**: `mixedHessianPoly_epsHcPoly` and
    `det_mixedHessianPoly_epsHcPoly`.
  * **Theorem 6.6 (`thm:epsilon-hypercube`)**: `pccReal_dccReal_epsHcPoly` and
    `pccComplex_dccComplex_epsHcPoly` ($\mathrm{PCC} = \mathrm{DCC} = 2n$ for $n \ge 3,
    \varepsilon > 0$).
* **Inner Product & Bilinear Forms (§1 Theorem 1.1, §6.3, `main.tex:128-131, 1853-1964`)**:
  * **Boundary Claim (`main.tex:1883-1885`)**: `euclideanBoundaryXY_thresholdSetXY_ipPoly`.
  * **Theorem 6.7 (`thm:inner-product-set-recognition`)**: `pccReal_ipPoly_ge`,
    `pccComplex_ipPoly_ge`, `dccReal_ipPoly_ge`, `dccComplex_ipPoly_ge` ($\ge 2(n - 2)$ for
    $n \ge 3$).
  * **Theorem 1.1 (`thm:grigoriev`)**: `grigoriev_ipPoly_bounds` ($\ge 2(n - 3)$).
  * **Corollary 6.8 (`thm:bilinear-form-bounds`)**: `bilinear_form_bounds_real` and
    `bilinear_form_bounds_complex`.
* **$\varepsilon$-Set Intersection (§6.4, `main.tex:1966-2159`)**:
  * **Lemma 6.9 (`lem:epsilon-si-irreducible`)**: `irreducible_epsSiPoly_real` and
    `irreducible_epsSiPoly_complex` ($n \ge 2, \varepsilon \neq 0$).
  * **Proposition 6.10 (`prop:borchardt`)**: `borchardt_identity_and_rank` (recalled 1-to-1 from
    `PaperLib.Matrix`).
  * **Lemma 6.11 (`lem:epsilon-si-hessian`)**: `exists_minor_mixedHessianPoly_epsSiPoly_not_dvd`.
  * **Boundary Claim (`claim:border_inclusion`, `main.tex:2095-2097`)**:
    `euclideanBoundaryXY_thresholdSetXY_epsSiPoly`.
  * **Theorem 6.12 (`thm:epsilon-si-lower-bound`)**: `pccReal_epsSiPoly_ge`,
    `pccComplex_epsSiPoly_ge`, `dccReal_epsSiPoly_ge`, `dccComplex_epsSiPoly_ge` ($\ge 2(n - 3)$ for
    $n \ge 2, \varepsilon > 0$).
-/

public section

namespace Papers.arxiv_2609_17082

open scoped BigOperators _root_.Matrix Topology
open Set Polynomial MvPolynomial PaperLib

/-! ### Shared Algebraic Helpers: Difference Shear, Irreducibility Descent, Bordered Diagonal -/

/-- Invertible linear change of variables $(X, Y) \mapsto (X + Y, Y)$ whose inverse sends
`X (Sum.inl i)` to $d_i = X_i - Y_i$. -/
noncomputable def diffShearEquiv (F : Type*) [CommRing F] (n : ℕ) :
    MvPolynomial (Fin n ⊕ Fin n) F ≃ₐ[F] MvPolynomial (Fin n ⊕ Fin n) F :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (Sum.elim
      (fun i ↦ MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i))
      (fun j ↦ MvPolynomial.X (Sum.inr j))))
    (MvPolynomial.aeval (Sum.elim
      (fun i ↦ MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr i))
      (fun j ↦ MvPolynomial.X (Sum.inr j))))
    (by ext w; rcases w with i | j <;> simp)
    (by ext w; rcases w with i | j <;> simp)

@[simp]
theorem diffShearEquiv_X_inl (F : Type*) [CommRing F] {n : ℕ} (i : Fin n) :
    diffShearEquiv F n (MvPolynomial.X (Sum.inl i)) =
      MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i) := by
  simp [diffShearEquiv]

@[simp]
theorem diffShearEquiv_X_inr (F : Type*) [CommRing F] {n : ℕ} (j : Fin n) :
    diffShearEquiv F n (MvPolynomial.X (Sum.inr j)) = MvPolynomial.X (Sum.inr j) := by
  simp [diffShearEquiv]

/-- Over an integral domain `A`, `Polynomial.C a` is irreducible in `Polynomial A` when `a` is
irreducible in `A`. -/
theorem irreducible_C_poly {A : Type*} [CommRing A] [IsDomain A] {a : A}
    (ha : Irreducible a) : Irreducible (Polynomial.C a) := by
  have hnu : ¬ IsUnit (Polynomial.C a) := by
    rintro ⟨u, hu⟩
    have hc := congrArg (fun P : Polynomial A ↦ P.coeff 0) u.val_inv
    have hv : u.val = Polynomial.C a := hu
    rw [hv, Polynomial.coeff_C_mul, Polynomial.coeff_one] at hc
    simp only [↓reduceIte] at hc
    exact ha.not_isUnit (isUnit_iff_exists_inv.mpr ⟨u.inv.coeff 0, hc⟩)
  refine ⟨hnu, fun p q hpq ↦ ?_⟩
  have hp0 : p ≠ 0 := fun h0 ↦ ha.ne_zero (Polynomial.C_injective (by simpa [h0] using hpq))
  have hq0 : q ≠ 0 := fun h0 ↦ ha.ne_zero (Polynomial.C_injective (by simpa [h0] using hpq))
  have hdeg : (p * q).natDegree = 0 := by rw [← hpq, Polynomial.natDegree_C]
  rw [Polynomial.natDegree_mul hp0 hq0] at hdeg
  have hp_deg : p.natDegree = 0 := by omega
  have hq_deg : q.natDegree = 0 := by omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg,
    Polynomial.eq_C_of_natDegree_eq_zero hq_deg] at hpq ⊢
  rw [← Polynomial.C_mul] at hpq
  rcases ha.isUnit_or_isUnit (Polynomial.C_injective hpq) with hu | hv
  · exact Or.inl (hu.map Polynomial.C)
  · exact Or.inr (hv.map Polynomial.C)

/-- Adding dummy variables preserves irreducibility: if `q ∈ F[X_1, …, X_n]` is irreducible, then
`rename Sum.inl q ∈ F[X_1, …, X_n, Y_1, …, Y_n]` is irreducible. -/
theorem irreducible_rename_inl {F : Type*} [Field F] {n : ℕ}
    {q : MvPolynomial (Fin n) F} (hq : Irreducible q) :
    Irreducible (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin n) q) := by
  let A := MvPolynomial (Fin n) F
  have hC_mv : ∀ m : ℕ, Irreducible (MvPolynomial.C q : MvPolynomial (Fin m) A) := by
    intro m
    induction m with
    | zero =>
      let e0 := MvPolynomial.isEmptyRingEquiv A (Fin 0)
      have h0 : e0.toMulEquiv (MvPolynomial.C q) = q := by simp [e0]
      exact (MulEquiv.irreducible_iff e0.toMulEquiv).mp (by rw [h0]; exact hq)
    | succ m ih =>
      let em := (MvPolynomial.finSuccEquiv A m).toRingEquiv
      have hm : em.toMulEquiv (MvPolynomial.C q) = Polynomial.C (MvPolynomial.C q) := by
        simp [em, MvPolynomial.finSuccEquiv_apply]
      exact (MulEquiv.irreducible_iff em.toMulEquiv).mp (by rw [hm]; exact irreducible_C_poly ih)
  let eSum := (MvPolynomial.sumAlgEquiv F (Fin n) (Fin n)).symm.trans
    (MvPolynomial.renameEquiv F (Equiv.sumComm (Fin n) (Fin n)))
  have himg : ∀ p : MvPolynomial (Fin n) F,
      eSum (MvPolynomial.C p) = MvPolynomial.rename Sum.inl p := by
    intro p
    simp only [eSum, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply]
    induction p using MvPolynomial.induction_on with
    | C c =>
      change MvPolynomial.rename _ ((MvPolynomial.sumAlgEquiv F (Fin n) (Fin n)).symm
        (MvPolynomial.C (MvPolynomial.C c))) = _
      simp
    | add r s hr hs => rw [map_add, map_add, map_add, map_add, hr, hs]
    | mul_X r i hp =>
      rw [MvPolynomial.C_mul, map_mul, map_mul, hp, map_mul,
        MvPolynomial.sumAlgEquiv_symm_C_X, MvPolynomial.rename_X, MvPolynomial.rename_X]
      simp
  rw [← himg q]
  exact (MulEquiv.irreducible_iff eSum.toMulEquiv).mpr (hC_mv n)

/-- Every unit in `MvPolynomial σ K` over a field `K` is a nonzero constant (`totalDegree = 0`). -/
theorem isUnit_mvPoly_iff_eq_C {K σ : Type*} [Field K] {p : MvPolynomial σ K} :
    IsUnit p ↔ p.totalDegree = 0 ∧ p.coeff 0 ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨hdeg, hc0⟩ ↦ ?_⟩
  · subst hu
    -- Embed into `MvPolynomial σ K` and check `totalDegree` by restricting to univariate rays, or
    -- induct on variables? Simpler: pick `s ∈ u.1.support` of max degree `d1` and `t ∈ u.2.support`
    -- of max degree `d2`? Even simpler: homogenize / top homogeneous component!
    by_contra hnot
    have hu1_ne : (u : MvPolynomial σ K) ≠ 0 := u.ne_zero
    have hu2_ne : (↑u⁻¹ : MvPolynomial σ K) ≠ 0 := u⁻¹.ne_zero
    by_cases hd0 : (u : MvPolynomial σ K).totalDegree = 0
    · have heq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
      have hc : (u : MvPolynomial σ K).coeff 0 ≠ 0 := fun h0 ↦ hu1_ne (by rw [heq, h0, map_zero])
      exact hnot ⟨hd0, hc⟩
    · -- Top homogeneous parts of `u` (deg `d1 ≥ 1`) and `u⁻¹` (deg `d2 ≥ 0`) multiply to a nonzero
      -- polynomial of degree `d1 + d2 ≥ 1`, contradicting `u * u⁻¹ = 1`!
      classical
      let d1 := (u : MvPolynomial σ K).totalDegree
      let d2 := (↑u⁻¹ : MvPolynomial σ K).totalDegree
      let top1 : MvPolynomial σ K :=
        ∑ s ∈ (u : MvPolynomial σ K).support.filter (fun s ↦ (s.sum fun _ e ↦ e) = d1),
          MvPolynomial.monomial s ((u : MvPolynomial σ K).coeff s)
      let top2 : MvPolynomial σ K :=
        ∑ t ∈ (↑u⁻¹ : MvPolynomial σ K).support.filter (fun t ↦ (t.sum fun _ e ↦ e) = d2),
          MvPolynomial.monomial t ((↑u⁻¹ : MvPolynomial σ K).coeff t)
      have htop_ne (P : MvPolynomial σ K) (hP : P ≠ 0) :
          (∑ s ∈ P.support.filter (fun s ↦ (s.sum fun _ e ↦ e) = P.totalDegree),
            MvPolynomial.monomial s (P.coeff s)) ≠ 0 := by
        obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_mem_eq_sup P.support
          (MvPolynomial.support_nonempty.mpr hP) (fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e)
        intro h0
        have hc := congrArg (fun Q ↦ Q.coeff s₀) h0
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
        rw [Finset.sum_eq_single s₀] at hc
        · simp only [↓reduceIte] at hc; exact (MvPolynomial.mem_support_iff.mp hs₀) hc
        · intro s _ hne; simp [hne]
        · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨hs₀, hmax.symm⟩) hmem
      have hprod_ne : top1 * top2 ≠ 0 := mul_ne_zero (htop_ne _ hu1_ne) (htop_ne _ hu2_ne)
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
      -- Every `m ∈ (top1 * top2).support` has `m.sum = d1 + d2 ≥ 1`, and `(u * u⁻¹).coeff m`
      -- equals `(top1 * top2).coeff m` because lower terms have sum `< d1 + d2`!
      have hm_deg : (m.sum fun _ e ↦ e) = d1 + d2 := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
        obtain ⟨ab, hab_anti, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
        have ha_mem : ab.1 ∈ top1.support :=
          MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hab_ne)
        have hb_mem : ab.2 ∈ top2.support :=
          MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hab_ne)
        have ha_sum : (ab.1.sum fun _ e ↦ e) = d1 := by
          by_contra hne
          have hc : top1.coeff ab.1 = 0 := by
            simp only [top1, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
            refine Finset.sum_eq_zero fun s hs ↦ ?_
            rw [Finset.mem_filter] at hs
            have hs_ne : s ≠ ab.1 := fun heq ↦ hne (heq ▸ hs.2)
            simp [hs_ne]
          exact (MvPolynomial.mem_support_iff.mp ha_mem) hc
        have hb_sum : (ab.2.sum fun _ e ↦ e) = d2 := by
          by_contra hne
          have hc : top2.coeff ab.2 = 0 := by
            simp only [top2, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
            refine Finset.sum_eq_zero fun s hs ↦ ?_
            rw [Finset.mem_filter] at hs
            have hs_ne : s ≠ ab.2 := fun heq ↦ hne (heq ▸ hs.2)
            simp [hs_ne]
          exact (MvPolynomial.mem_support_iff.mp hb_mem) hc
        rw [← Finset.mem_antidiagonal.mp hab_anti,
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ha_sum, hb_sum]
      have hcoeff_eq : ((u : MvPolynomial σ K) * ↑u⁻¹).coeff m = (top1 * top2).coeff m := by
        rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
        refine Finset.sum_congr rfl fun ab hab ↦ ?_
        have hsum_ab : (ab.1.sum fun _ e ↦ e) + (ab.2.sum fun _ e ↦ e) = d1 + d2 := by
          rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finset.mem_antidiagonal.mp hab, hm_deg]
        by_cases ha_in : ab.1 ∈ (u : MvPolynomial σ K).support ∧
            ab.2 ∈ (↑u⁻¹ : MvPolynomial σ K).support
        · have h1 := MvPolynomial.le_totalDegree ha_in.1
          have h2 := MvPolynomial.le_totalDegree ha_in.2
          have ha_d1 : (ab.1.sum fun _ e ↦ e) = d1 := by dsimp [d1] at h1 hsum_ab ⊢; omega
          have hb_d2 : (ab.2.sum fun _ e ↦ e) = d2 := by dsimp [d2] at h2 hsum_ab ⊢; omega
          have hc1 : top1.coeff ab.1 = (u : MvPolynomial σ K).coeff ab.1 := by
            simp only [top1, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
            rw [Finset.sum_eq_single ab.1]
            · simp
            · intro s _ hs; simp [hs]
            · intro hnot_f; exact absurd (Finset.mem_filter.mpr ⟨ha_in.1, ha_d1⟩) hnot_f
          have hc2 : top2.coeff ab.2 = (↑u⁻¹ : MvPolynomial σ K).coeff ab.2 := by
            simp only [top2, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
            rw [Finset.sum_eq_single ab.2]
            · simp
            · intro s _ hs; simp [hs]
            · intro hnot_f; exact absurd (Finset.mem_filter.mpr ⟨ha_in.2, hb_d2⟩) hnot_f
          rw [hc1, hc2]
        · rw [not_and_or] at ha_in
          rcases ha_in with hna | hnb
          · rw [MvPolynomial.notMem_support_iff] at hna
            have ht1 : top1.coeff ab.1 = 0 := by
              simp only [top1, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
              refine Finset.sum_eq_zero fun s hs ↦ ?_
              by_cases hsa : s = ab.1
              · subst hsa; simp [hna]
              · simp [hsa]
            rw [hna, ht1, zero_mul, zero_mul]
          · rw [MvPolynomial.notMem_support_iff] at hnb
            have ht2 : top2.coeff ab.2 = 0 := by
              simp only [top2, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
              refine Finset.sum_eq_zero fun s hs ↦ ?_
              by_cases hsb : s = ab.2
              · subst hsb; simp [hnb]
              · simp [hsb]
            rw [hnb, ht2, mul_zero, mul_zero]
      rw [Units.mul_inv] at hcoeff_eq
      have hm_ne0 : m ≠ 0 := by
        intro hm0; rw [hm0, Finsupp.sum_zero_index] at hm_deg; omega
      have hone0 : (1 : MvPolynomial σ K).coeff m = 0 := by
        rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
        simp [hm_ne0.symm]
      rw [hone0] at hcoeff_eq
      exact (MvPolynomial.mem_support_iff.mp hm) hcoeff_eq.symm
  · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg]
    exact (IsUnit.mk0 _ hc0).map MvPolynomial.C

/-- Exact additivity `(p * q).totalDegree = p.totalDegree + q.totalDegree` over a field `K`. -/
theorem totalDegree_mul_eq {K σ : Type*} [Field K]
    {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  classical
  refine le_antisymm (MvPolynomial.totalDegree_mul p q) ?_
  let d1 := p.totalDegree
  let d2 := q.totalDegree
  let top1 : MvPolynomial σ K :=
    ∑ s ∈ p.support.filter (fun s ↦ (s.sum fun _ e ↦ e) = d1),
      MvPolynomial.monomial s (p.coeff s)
  let top2 : MvPolynomial σ K :=
    ∑ t ∈ q.support.filter (fun t ↦ (t.sum fun _ e ↦ e) = d2),
      MvPolynomial.monomial t (q.coeff t)
  have htop_ne (P : MvPolynomial σ K) (hP : P ≠ 0) :
      (∑ s ∈ P.support.filter (fun s ↦ (s.sum fun _ e ↦ e) = P.totalDegree),
        MvPolynomial.monomial s (P.coeff s)) ≠ 0 := by
    obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_mem_eq_sup P.support
      (MvPolynomial.support_nonempty.mpr hP) (fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e)
    intro h0
    have hc := congrArg (fun Q ↦ Q.coeff s₀) h0
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    rw [Finset.sum_eq_single s₀] at hc
    · simp only [↓reduceIte] at hc; exact (MvPolynomial.mem_support_iff.mp hs₀) hc
    · intro s _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨hs₀, hmax.symm⟩) hmem
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr (mul_ne_zero (htop_ne p hp) (htop_ne q hq))
  have hm_deg : (m.sum fun _ e ↦ e) = d1 + d2 := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
    obtain ⟨ab, hab_anti, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have ha_ne := left_ne_zero_of_mul hab_ne
    have hb_ne := right_ne_zero_of_mul hab_ne
    have ha_sum : (ab.1.sum fun _ e ↦ e) = d1 := by
      by_contra hne
      apply ha_ne
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Finset.mem_filter] at hs
      have hs_ne : s ≠ ab.1 := fun heq ↦ hne (heq ▸ hs.2)
      simp [hs_ne]
    have hb_sum : (ab.2.sum fun _ e ↦ e) = d2 := by
      by_contra hne
      apply hb_ne
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Finset.mem_filter] at hs
      have hs_ne : s ≠ ab.2 := fun heq ↦ hne (heq ▸ hs.2)
      simp [hs_ne]
    rw [← Finset.mem_antidiagonal.mp hab_anti,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ha_sum, hb_sum]
  have hpq_coeff : (p * q).coeff m = (top1 * top2).coeff m := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hsum_ab : (ab.1.sum fun _ e ↦ e) + (ab.2.sum fun _ e ↦ e) = d1 + d2 := by
      rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finset.mem_antidiagonal.mp hab, hm_deg]
    by_cases hin : ab.1 ∈ p.support ∧ ab.2 ∈ q.support
    · have h1 := MvPolynomial.le_totalDegree hin.1
      have h2 := MvPolynomial.le_totalDegree hin.2
      have ha_d1 : (ab.1.sum fun _ e ↦ e) = d1 := by dsimp [d1] at h1 hsum_ab ⊢; omega
      have hb_d2 : (ab.2.sum fun _ e ↦ e) = d2 := by dsimp [d2] at h2 hsum_ab ⊢; omega
      have hc1 : top1.coeff ab.1 = p.coeff ab.1 := by
        simp only [top1, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single ab.1]
        · simp
        · intro s _ hs; simp [hs]
        · intro hnf; exact absurd (Finset.mem_filter.mpr ⟨hin.1, ha_d1⟩) hnf
      have hc2 : top2.coeff ab.2 = q.coeff ab.2 := by
        simp only [top2, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single ab.2]
        · simp
        · intro s _ hs; simp [hs]
        · intro hnf; exact absurd (Finset.mem_filter.mpr ⟨hin.2, hb_d2⟩) hnf
      rw [hc1, hc2]
    · rw [not_and_or] at hin
      rcases hin with hna | hnb
      · rw [MvPolynomial.notMem_support_iff] at hna
        have ht1 : top1.coeff ab.1 = 0 := by
          simp only [top1, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          by_cases hsa : s = ab.1
          · subst hsa; simp [hna]
          · simp [hsa]
        rw [hna, ht1, zero_mul, zero_mul]
      · rw [MvPolynomial.notMem_support_iff] at hnb
        have ht2 : top2.coeff ab.2 = 0 := by
          simp only [top2, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          by_cases hsb : s = ab.2
          · subst hsb; simp [hnb]
          · simp [hsb]
        rw [hnb, ht2, mul_zero, mul_zero]
  have hm_in : m ∈ (p * q).support := by
    rw [MvPolynomial.mem_support_iff, hpq_coeff]
    exact MvPolynomial.mem_support_iff.mp hm
  rw [← hm_deg]
  exact MvPolynomial.le_totalDegree hm_in

/-- Descent of irreducibility from $\mathbb{C}[Z]$ to $\mathbb{R}[Z]$ (`main.tex:1638, 1745,
2004`). -/
theorem irreducible_real_of_complex {σ : Type*} {p : MvPolynomial σ ℝ}
    (hpC : Irreducible (MvPolynomial.map Complex.ofRealHom p)) : Irreducible p := by
  have hdeg_map (q : MvPolynomial σ ℝ) :
      (MvPolynomial.map Complex.ofRealHom q).totalDegree = q.totalDegree := by
    classical
    have hsupp : (MvPolynomial.map Complex.ofRealHom q).support = q.support := by
      ext s
      simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, Complex.ofReal_eq_zero]
    simp [MvPolynomial.totalDegree, hsupp]
  refine ⟨fun hu ↦ hpC.not_isUnit (hu.map (MvPolynomial.map Complex.ofRealHom)),
    fun a b hab ↦ ?_⟩
  have hmap : MvPolynomial.map Complex.ofRealHom p =
      MvPolynomial.map Complex.ofRealHom a * MvPolynomial.map Complex.ofRealHom b := by
    rw [hab, map_mul]
  rcases hpC.isUnit_or_isUnit hmap with hua | hub
  · left
    rw [isUnit_mvPoly_iff_eq_C] at hua ⊢
    rw [hdeg_map] at hua
    refine ⟨hua.1, fun hc0 ↦ hua.2 ?_⟩
    simp [MvPolynomial.coeff_map, hc0]
  · right
    rw [isUnit_mvPoly_iff_eq_C] at hub ⊢
    rw [hdeg_map] at hub
    refine ⟨hub.1, fun hc0 ↦ hub.2 ?_⟩
    simp [MvPolynomial.coeff_map, hc0]

/-- Bordered determinant of a diagonal matrix when the border vectors vanish outside index `0`:
`det [[diag D, (a, 0, …)^T], [(b, 0, …), 0]] = -a * b * ∏_{i=1}^d D_i` (`main.tex:1688, 1829`). -/
theorem det_bordered_diagonal_single_zero {R : Type*} [CommRing R] {d : ℕ}
    (D : Fin (d + 1) → R) (a b : R) :
    (_root_.Matrix.fromBlocks (_root_.Matrix.diagonal D)
      (_root_.Matrix.of fun i (_ : Unit) ↦ if i = 0 then a else 0)
      (_root_.Matrix.of fun (_ : Unit) j ↦ if j = 0 then b else 0)
      (0 : _root_.Matrix Unit Unit R)).det =
    -a * b * ∏ i : Fin d, D i.succ := by
  let B := _root_.Matrix.fromBlocks (_root_.Matrix.diagonal D)
    (_root_.Matrix.of fun i (_ : Unit) ↦ if i = 0 then a else 0)
    (_root_.Matrix.of fun (_ : Unit) j ↦ if j = 0 then b else 0)
    (0 : _root_.Matrix Unit Unit R)
  change B.det = -a * b * ∏ i : Fin d, D i.succ
  rw [_root_.Matrix.det_apply']
  let τ : Equiv.Perm (Fin (d + 1) ⊕ Unit) := Equiv.swap (Sum.inl 0) (Sum.inr ())
  rw [Finset.sum_eq_single τ]
  · have hsign : (Equiv.Perm.sign τ : R) = -1 := by simp [τ]
    rw [hsign, Fintype.prod_sum_type, Fin.prod_univ_succ]
    simp only [Fintype.univ_punit, Finset.prod_singleton, τ, Equiv.swap_apply_left,
      Equiv.swap_apply_right, B, _root_.Matrix.fromBlocks_apply₁₂, _root_.Matrix.fromBlocks_apply₂₁,
      _root_.Matrix.of_apply, ↓reduceIte]
    have hrest :
        (∏ i : Fin d,
          B (Equiv.swap (Sum.inl 0) (Sum.inr ()) (Sum.inl i.succ)) (Sum.inl i.succ)) =
        ∏ i : Fin d, D i.succ := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have h1 : (Sum.inl i.succ : Fin (d + 1) ⊕ Unit) ≠ Sum.inl 0 := by simp [Fin.succ_ne_zero]
      have h2 : (Sum.inl i.succ : Fin (d + 1) ⊕ Unit) ≠ Sum.inr () := by simp
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp [B]
    rw [hrest]
    ring
  · intro σ _ hne
    suffices ∃ w : Fin (d + 1) ⊕ Unit, B (σ w) w = 0 by
      obtain ⟨w, hw⟩ := this
      rw [Finset.prod_eq_zero (i := w) (f := fun i ↦ B (σ i) i) (Finset.mem_univ w) hw, mul_zero]
    by_cases h_inr : σ (Sum.inr ()) = Sum.inl 0
    · by_cases h_inl0 : σ (Sum.inl 0) = Sum.inr ()
      · -- Some `i : Fin d` must have `σ (Sum.inl i.succ) ≠ Sum.inl i.succ`!
        have hex_i : ∃ i : Fin d, σ (Sum.inl i.succ) ≠ Sum.inl i.succ := by
          by_contra hall_fix
          push Not at hall_fix
          apply hne
          ext w
          rcases w with k | u
          · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
            · simp [τ, h_inl0]
            · have h1 : (Sum.inl i.succ : Fin (d + 1) ⊕ Unit) ≠ Sum.inl 0 := by
                simp [Fin.succ_ne_zero]
              have h2 : (Sum.inl i.succ : Fin (d + 1) ⊕ Unit) ≠ Sum.inr () := by simp
              simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2, hall_fix i]
          · cases u; simp [τ, h_inr]
        obtain ⟨i, hi_ne⟩ := hex_i
        refine ⟨Sum.inl i.succ, ?_⟩
        rcases hs : σ (Sum.inl i.succ) with r | u
        · have hri : r ≠ i.succ := fun heq ↦ hi_ne (heq ▸ hs)
          simp [B, _root_.Matrix.diagonal_apply_ne _ hri]
        · cases u
          simp [B, Fin.succ_ne_zero]
      · refine ⟨σ⁻¹ (Sum.inr ()), ?_⟩
        rcases hpre : σ⁻¹ (Sum.inr ()) with k | u
        · have hk0 : k ≠ 0 := by
            intro hk; subst hk
            exact h_inl0 (by simpa using (congrArg σ hpre).symm)
          have hσ : σ (Sum.inl k) = Sum.inr () := by simpa using (congrArg σ hpre).symm
          simp [B, hσ, hk0]
        · cases u
          have hσ : σ (Sum.inr ()) = Sum.inr () := by simpa using (congrArg σ hpre).symm
          rw [h_inr] at hσ; exact absurd hσ (by simp)
    · refine ⟨Sum.inr (), ?_⟩
      rcases hs : σ (Sum.inr ()) with k | u
      · have hk0 : k ≠ 0 := fun hk ↦ h_inr (hk ▸ hs)
        simp [B, hk0]
      · cases u; simp [B]
  · intro hmem; exact absurd (Finset.mem_univ τ) hmem

/-! ### Section 6.1: The $\varepsilon$-Equality Set (`main.tex:1603-1704`) -/

/-- **Lemma 6.1 over $\mathbb{C}$ (`lem:epsilon-equality-irreducible`, `main.tex:1619-1640`)**: for
every $n \ge 2$ and $\varepsilon \in \mathbb{C} \setminus \{0\}$, $\mathsf{EQ}_{n,\varepsilon}$ is
irreducible over $\mathbb{C}$. -/
theorem irreducible_epsEqPoly_complex {n : ℕ} (hn : 2 ≤ n) {ε : ℂ} (hε : ε ≠ 0) :
    Irreducible (epsEqPoly ℂ n ε) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  let q : MvPolynomial (Fin (m + 1)) ℂ := (∑ i : Fin (m + 1), MvPolynomial.X i ^ 2) -
    MvPolynomial.C ε
  have hC_shear : diffShearEquiv ℂ (m + 1) (MvPolynomial.C ε) = MvPolynomial.C ε := by
    simp [diffShearEquiv]
  have heq : epsEqPoly ℂ (m + 1) ε =
      diffShearEquiv ℂ (m + 1) (MvPolynomial.rename Sum.inl q) := by
    rw [epsEqPoly_eq_sum_sub]
    simp [q, map_sub, map_sum, map_pow, hC_shear]
  rw [heq]
  refine (MulEquiv.irreducible_iff (diffShearEquiv ℂ (m + 1)).toMulEquiv).mpr
    (irreducible_rename_inl ?_)
  -- View `q` as a monic quadratic `T^2 + C (-R)` in `X 0` over `B = MvPolynomial (Fin m) ℂ`.
  let B := MvPolynomial (Fin m) ℂ
  let R_rem : B := MvPolynomial.C ε - ∑ j : Fin m, MvPolynomial.X j ^ 2
  let P_quad : Polynomial B := Polynomial.X ^ 2 - Polynomial.C R_rem
  have hfin_C : MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.C ε) =
      Polynomial.C (MvPolynomial.C ε) := by
    simp [MvPolynomial.finSuccEquiv_apply]
  have hfin : MvPolynomial.finSuccEquiv ℂ m q = P_quad := by
    simp only [q, P_quad, R_rem, Fin.sum_univ_succ, map_sub, map_add, map_sum, map_pow,
      MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ, hfin_C]
    ring
  refine (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℂ m).toRingEquiv.toMulEquiv).mp ?_
  change Irreducible (MvPolynomial.finSuccEquiv ℂ m q)
  rw [hfin]
  have hmonic : P_quad.Monic := Polynomial.monic_X_pow_sub_C R_rem (by omega)
  have hdeg2 : P_quad.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (n := 2) (a := R_rem)
  have hnot_unit : ¬ IsUnit P_quad := by
    intro hu
    have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnot_unit, fun f g hfg ↦ ?_⟩
  have hf0 : f ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hfg
    have hc := congrArg (fun Q : Polynomial B ↦ Q.coeff 2) hfg
    simp [P_quad] at hc
  have hg0 : g ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hfg
    have hc := congrArg (fun Q : Polynomial B ↦ Q.coeff 2) hfg
    simp [P_quad] at hc
  have hlc : f.leadingCoeff * g.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hfg, hmonic.leadingCoeff]
  have hflc_u : IsUnit f.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨_, hlc⟩
  have hglc_u : IsUnit g.leadingCoeff := isUnit_iff_exists_inv'.mpr ⟨_, hlc⟩
  have hsum_deg : f.natDegree + g.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg2]
  by_cases hf_deg0 : f.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hf_deg0]
    rw [Polynomial.leadingCoeff, hf_deg0] at hflc_u
    exact hflc_u.map Polynomial.C
  · by_cases hg_deg0 : g.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0]
      rw [Polynomial.leadingCoeff, hg_deg0] at hglc_u
      exact hglc_u.map Polynomial.C
    · -- Otherwise `f.natDegree = 1` and `g.natDegree = 1`, forcing `R_rem = A^2` in `B`!
      exfalso
      have hf1 : f.natDegree = 1 := by omega
      have hg1 : g.natDegree = 1 := by omega
      obtain ⟨uf, huf⟩ := hflc_u
      let f_mon : Polynomial B := Polynomial.C (↑uf⁻¹ : B) * f
      let g_mon : Polynomial B := Polynomial.C (uf : B) * g
      have hprod_mon : f_mon * g_mon = P_quad := by
        dsimp [f_mon, g_mon]
        calc Polynomial.C (↑uf⁻¹ : B) * f * (Polynomial.C (uf : B) * g)
            = Polynomial.C ((↑uf⁻¹ : B) * (uf : B)) * (f * g) := by
              rw [Polynomial.C_mul]; ring
          _ = P_quad := by rw [Units.inv_mul, Polynomial.C_1, one_mul, ← hfg]
      have hf_form : f_mon = Polynomial.X + Polynomial.C (f_mon.coeff 0) := by
        have hd : f_mon.natDegree = 1 := by
          rw [Polynomial.natDegree_C_mul_of_isUnit (uf⁻¹).isUnit, hf1]
        have hc1 : f_mon.coeff 1 = 1 := by
          dsimp [f_mon]
          rw [Polynomial.coeff_C_mul, ← hf1, ← Polynomial.leadingCoeff, ← huf, Units.inv_mul]
        ext k
        rcases k with _ | _ | k
        · simp
        · simp [hc1]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
          simp
      have hg_form : g_mon = Polynomial.X + Polynomial.C (g_mon.coeff 0) := by
        have hd : g_mon.natDegree = 1 := by
          rw [Polynomial.natDegree_C_mul_of_isUnit uf.isUnit, hg1]
        have hc1 : g_mon.coeff 1 = 1 := by
          have := congrArg Polynomial.leadingCoeff hprod_mon
          rw [Polynomial.leadingCoeff_mul, hmonic.leadingCoeff, Polynomial.leadingCoeff,
            Polynomial.natDegree_C_mul_of_isUnit (uf⁻¹).isUnit, hf1, Polynomial.coeff_C_mul,
            ← hf1, ← Polynomial.leadingCoeff, ← huf, Units.inv_mul, one_mul,
            Polynomial.leadingCoeff, hd] at this
          exact this
        ext k
        rcases k with _ | _ | k
        · simp
        · simp [hc1]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
          simp
      rw [hf_form, hg_form] at hprod_mon
      have hc1 := congrArg (fun Q : Polynomial B ↦ Q.coeff 1) hprod_mon
      have hc0 := congrArg (fun Q : Polynomial B ↦ Q.coeff 0) hprod_mon
      have hP1 : P_quad.coeff 1 = 0 := by
        dsimp [P_quad]
        rw [Polynomial.coeff_X_pow, Polynomial.coeff_C]
        simp
      have hP0 : P_quad.coeff 0 = -R_rem := by
        dsimp [P_quad]
        rw [Polynomial.coeff_X_pow, Polynomial.coeff_C]
        simp
      rw [hP1] at hc1
      rw [hP0] at hc0
      have hlin_sum : f_mon.coeff 0 + g_mon.coeff 0 = 0 := by
        have hexp : ((Polynomial.X + Polynomial.C (f_mon.coeff 0)) *
            (Polynomial.X + Polynomial.C (g_mon.coeff 0))).coeff 1 =
            f_mon.coeff 0 + g_mon.coeff 0 := by
          rw [show (Polynomial.X + Polynomial.C (f_mon.coeff 0)) *
              (Polynomial.X + Polynomial.C (g_mon.coeff 0)) =
            Polynomial.X ^ 2 + Polynomial.C (f_mon.coeff 0 + g_mon.coeff 0) * Polynomial.X +
              Polynomial.C (f_mon.coeff 0 * g_mon.coeff 0) by
            simp only [Polynomial.C_add, Polynomial.C_mul]; ring]
          simp
        rwa [← hexp]
      have hprod0 : f_mon.coeff 0 * g_mon.coeff 0 = -R_rem := by
        have hexp : ((Polynomial.X + Polynomial.C (f_mon.coeff 0)) *
            (Polynomial.X + Polynomial.C (g_mon.coeff 0))).coeff 0 =
            f_mon.coeff 0 * g_mon.coeff 0 := by
          simp [mul_add, add_mul]
        rwa [← hexp]
      have hsq : (f_mon.coeff 0) ^ 2 = R_rem := by
        have hg_eq : g_mon.coeff 0 = -f_mon.coeff 0 := eq_neg_of_add_eq_zero_right hlin_sum
        rw [hg_eq] at hprod0
        linear_combination -hprod0
      -- Specialize `Fin m → Polynomial ℂ` via `j = ⟨0, hm⟩ ↦ X`, others `0`: `(A_1)^2 = C ε - X^2`
      -- in
      -- `Polynomial ℂ`.
      let spec : B →ₐ[ℂ] Polynomial ℂ :=
        MvPolynomial.aeval (fun j : Fin m ↦ if j.1 = 0 then Polynomial.X else 0)
      have hspec := congrArg spec hsq
      rw [map_pow] at hspec
      have hR_spec : spec R_rem = Polynomial.C ε - Polynomial.X ^ 2 := by
        change MvPolynomial.aeval (fun j : Fin m ↦ if j.1 = 0 then Polynomial.X else 0)
            (MvPolynomial.C ε - ∑ j : Fin m, MvPolynomial.X j ^ 2) = _
        rw [map_sub, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, map_sum]
        congr 1
        rw [Finset.sum_eq_single ⟨0, hm⟩]
        · simp
        · intro j _ hj0
          have hne0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          simp [hne0]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hR_spec] at hspec
      set A1 : Polynomial ℂ := spec (f_mon.coeff 0)
      have hA1_ne : A1 ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega)] at hspec
        have := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff 2) hspec
        simp at this
      have hdegA : 2 * A1.natDegree =
        (Polynomial.C ε - Polynomial.X ^ 2 : Polynomial ℂ).natDegree := by
        rw [← Polynomial.natDegree_pow' (by simp [Polynomial.leadingCoeff_eq_zero.not.mpr hA1_ne]),
          hspec]
      have hrhs_deg : (Polynomial.C ε - Polynomial.X ^ 2 : Polynomial ℂ).natDegree = 2 := by
        rw [sub_eq_add_neg, add_comm, ← neg_one_mul]
        have h1 : (-1 * Polynomial.X ^ 2 : Polynomial ℂ).natDegree = 2 := by simp
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact h1
        · rw [h1, Polynomial.natDegree_C]; omega
      have hA1_deg1 : A1.natDegree = 1 := by omega
      have hA1_eq : A1 = Polynomial.C (A1.coeff 1) * Polynomial.X + Polynomial.C (A1.coeff 0) := by
        ext k
        rcases k with _ | _ | k
        · simp
        · simp
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      rw [hA1_eq] at hspec
      have hc2 := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff 2) hspec
      have hc1' := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff 1) hspec
      have hc0' := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff 0) hspec
      have hexpA :
          (Polynomial.C (A1.coeff 1) * Polynomial.X + Polynomial.C (A1.coeff 0)) ^ 2 =
            Polynomial.C (A1.coeff 1 ^ 2) * Polynomial.X ^ 2 +
              Polynomial.C (2 * A1.coeff 1 * A1.coeff 0) * Polynomial.X +
              Polynomial.C (A1.coeff 0 ^ 2) := by
        have hC2 : (Polynomial.C (2 : ℂ) : Polynomial ℂ) = 2 := map_ofNat _ 2
        simp only [Polynomial.C_mul, Polynomial.C_pow, hC2]
        ring
      rw [hexpA] at hc2 hc1' hc0'
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc2 hc1' hc0'
      have ha1_sq : A1.coeff 1 ^ 2 = -1 := by simpa using hc2
      have ha10 : 2 * A1.coeff 1 * A1.coeff 0 = 0 := by simpa using hc1'
      have ha0_sq : A1.coeff 0 ^ 2 = ε := by simpa using hc0'
      have ha1_ne : A1.coeff 1 ≠ 0 := fun h0 ↦ by norm_num [h0] at ha1_sq
      have ha0_eq0 : A1.coeff 0 = 0 :=
        (mul_eq_zero.mp ha10).resolve_left (mul_ne_zero two_ne_zero ha1_ne)
      exact hε (by rw [← ha0_sq, ha0_eq0, zero_pow (by omega)])

/-- **Lemma 6.1 over $\mathbb{R}$ (`lem:epsilon-equality-irreducible`, `main.tex:1619-1623`)**: for
every $n \ge 2$ and $\varepsilon > 0$ (or $\varepsilon \neq 0$), $\mathsf{EQ}_{n,\varepsilon}$ is
irreducible over $\mathbb{R}$. -/
theorem irreducible_epsEqPoly_real {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : ε ≠ 0) :
    Irreducible (epsEqPoly ℝ n ε) := by
  apply irreducible_real_of_complex
  rw [map_epsEqPoly]
  exact irreducible_epsEqPoly_complex hn (Complex.ofReal_ne_zero.mpr hε)

/-- Nonvanishing of the bordered Hessian determinant $R_{\mathsf{EQ}_{d+1,\varepsilon}}$ at
$u = ((\sqrt{\varepsilon}, 0, \dots, 0), 0)$. -/
theorem evalXY_borderedHessianDet_epsEqPoly_ne_zero (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    evalXY (borderedHessianDet (epsEqPoly ℝ (d + 1) ε))
      (fun i ↦ if i = 0 then Real.sqrt ε else 0, fun _ ↦ 0) ≠ 0 := by
  let u : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) :=
    (fun i ↦ if i = 0 then Real.sqrt ε else 0, fun _ ↦ 0)
  rw [evalXY_borderedHessianDet]
  have hmat_eq :
      ((borderedHessianMatrix (epsEqPoly ℝ (d + 1) ε)).map fun q ↦ evalXY q u) =
      _root_.Matrix.fromBlocks (_root_.Matrix.diagonal fun _ : Fin (d + 1) ↦ (-2 : ℝ))
        (_root_.Matrix.of fun i (_ : Unit) ↦ if i = 0 then 2 * Real.sqrt ε else 0)
        (_root_.Matrix.of fun (_ : Unit) j ↦ if j = 0 then -2 * Real.sqrt ε else 0)
        (0 : _root_.Matrix Unit Unit ℝ) := by
    have hev2 : evalXY (2 : MvPolynomial (Fin (d + 1) ⊕ Fin (d + 1)) ℝ) u = 2 := by
      simpa using evalXY_natCast (F := ℝ) 2 u
    ext r s
    rcases r with i | w <;> rcases s with j | v
    · simp only [_root_.Matrix.map_apply, borderedHessianMatrix_inl_inl,
        mixedHessianPoly_epsEqPoly_apply, _root_.Matrix.fromBlocks_apply₁₁,
        _root_.Matrix.diagonal_apply]
      split_ifs <;> simp [hev2]
    · cases v
      simp only [_root_.Matrix.map_apply, borderedHessianMatrix_inl_inr, gradX_epsEqPoly,
        _root_.Matrix.fromBlocks_apply₁₂, _root_.Matrix.of_apply, evalXY_mul, evalXY_sub,
        evalXY_X_inl, evalXY_X_inr, hev2]
      by_cases hi0 : i = 0 <;> simp [u, hi0]
    · cases w
      simp only [_root_.Matrix.map_apply, borderedHessianMatrix_inr_inl, gradY_epsEqPoly,
        _root_.Matrix.fromBlocks_apply₂₁, _root_.Matrix.of_apply, evalXY_mul, evalXY_neg,
        evalXY_sub, evalXY_X_inl, evalXY_X_inr, hev2]
      by_cases hj0 : j = 0 <;> simp [u, hj0]
    · cases w; cases v
      simp only [_root_.Matrix.map_apply, borderedHessianMatrix_inr_inr, evalXY_zero,
        _root_.Matrix.fromBlocks_apply₂₂, _root_.Matrix.zero_apply]
  rw [hmat_eq, det_bordered_diagonal_single_zero]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h4 : -(2 * Real.sqrt ε) * (-2 * Real.sqrt ε) = 4 * ε := by
    nlinarith [Real.sq_sqrt hε.le]
  rw [h4]
  exact mul_ne_zero (by positivity) (pow_ne_zero d (by norm_num))

/-- **Theorem 6.2 (`thm:epsilon-equality`, real case, `main.tex:1644-1661`)**: for every $n \ge 2$
and $\varepsilon > 0$,
$\mathrm{PCC}_{\mathbb{R}}(S(\mathsf{EQ}_{n,\varepsilon})) =
\mathrm{DCC}_{\mathbb{R}}(S(\mathsf{EQ}_{n,\varepsilon})) = 2n$. -/
theorem pccReal_dccReal_epsEqPoly {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    pccReal (thresholdSetXY (epsEqPoly ℝ n ε)) = 2 * n ∧
      dccReal (thresholdSetXY (epsEqPoly ℝ n ε)) = 2 * n := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
  let u : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) :=
    (fun i ↦ if i = 0 then Real.sqrt ε else 0, fun _ ↦ 0)
  have hu_zero : evalXY (epsEqPoly ℝ (d + 1) ε) u = 0 := by
    simp [u, Real.sq_sqrt hε.le]
  have hRF_u := evalXY_borderedHessianDet_epsEqPoly_ne_zero d hε
  have hlb := framework_real_threshold (irreducible_epsEqPoly_real hn hε.ne') hu_zero hRF_u
  have hub := dccReal_thresholdSetXY_le (epsEqPoly ℝ (d + 1) ε)
  have hmid := pccReal_le_dccReal (thresholdSetXY (epsEqPoly ℝ (d + 1) ε))
  exact ⟨le_antisymm (hmid.trans hub) hlb, le_antisymm hub (hlb.trans hmid)⟩

/-- **Theorem 6.2 (`thm:epsilon-equality`, complex case, `main.tex:1663-1668`)**: for every
$n \ge 2$ and $\varepsilon \in \mathbb{C} \setminus \{0\}$ (in particular $\varepsilon > 0$),
$\mathrm{PCC}_{\mathbb{C}}(V(\mathsf{EQ}_{n,\varepsilon})) =
\mathrm{DCC}_{\mathbb{C}}(V(\mathsf{EQ}_{n,\varepsilon})) = 2n$. -/
theorem pccComplex_dccComplex_epsEqPoly {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    pccComplex (zeroSetXY (epsEqPoly ℂ n (ε : ℂ))) = 2 * n ∧
      dccComplex (zeroSetXY (epsEqPoly ℂ n (ε : ℂ))) = 2 * n := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
  let uR : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) :=
    (fun i ↦ if i = 0 then Real.sqrt ε else 0, fun _ ↦ 0)
  let uC : (Fin (d + 1) → ℂ) × (Fin (d + 1) → ℂ) :=
    (Complex.ofReal ∘ uR.1, Complex.ofReal ∘ uR.2)
  have huC_zero : evalXY (epsEqPoly ℂ (d + 1) (ε : ℂ)) uC = 0 := by
    change evalXY (epsEqPoly ℂ (d + 1) (Complex.ofRealHom ε)) uC = 0
    rw [← map_epsEqPoly Complex.ofRealHom (d + 1) ε, evalXY_map_ofReal, Complex.ofReal_eq_zero]
    simp [uR, Real.sq_sqrt hε.le]
  have huC_RF : evalXY (borderedHessianDet (epsEqPoly ℂ (d + 1) (ε : ℂ))) uC ≠ 0 := by
    change evalXY (borderedHessianDet (epsEqPoly ℂ (d + 1) (Complex.ofRealHom ε))) uC ≠ 0
    rw [← map_epsEqPoly Complex.ofRealHom (d + 1) ε, ← mvMap_borderedHessianDet,
      evalXY_map_ofReal, Complex.ofReal_ne_zero]
    exact evalXY_borderedHessianDet_epsEqPoly_ne_zero d hε
  have hlb := framework_complex_hypersurface
    (irreducible_epsEqPoly_complex hn (Complex.ofReal_ne_zero.mpr hε.ne')) huC_zero huC_RF
  have hub := dccField_zeroSetXY_le (epsEqPoly ℂ (d + 1) (ε : ℂ))
  have hmid := pccField_le_dccField (zeroSetXY (epsEqPoly ℂ (d + 1) (ε : ℂ)))
  exact ⟨le_antisymm (hmid.trans hub) hlb, le_antisymm hub (hlb.trans hmid)⟩

/-! ### Section 6.2: The $\varepsilon$-Hypercube Set (`main.tex:1706-1849`) -/

/-- Helper ruling out `Q(X, Y)^2 = c_0 + c_4 * ((X^2 - 1)^2 + (Y^2 - 1)^2)` in `F[X, Y]` for any
field `F` of characteristic zero and `c_4 ≠ 0`. -/
theorem not_sq_eq_bivariate_quartic {F : Type*} [Field F] [CharZero F]
    (c₀ c₄ : F) (hc₄ : c₄ ≠ 0) (Q : MvPolynomial (Fin 2) F) :
    Q ^ 2 ≠ MvPolynomial.C c₀ +
      MvPolynomial.C c₄ * ((MvPolynomial.X 0 ^ 2 - 1) ^ 2 + (MvPolynomial.X 1 ^ 2 - 1) ^ 2) := by
  intro hsq
  let e20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let e11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let e02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  let m40 : Fin 2 →₀ ℕ := Finsupp.single 0 4
  let m04 : Fin 2 →₀ ℕ := Finsupp.single 1 4
  let m31 : Fin 2 →₀ ℕ := Finsupp.single 0 3 + Finsupp.single 1 1
  let m22 : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2
  have hC2 : (MvPolynomial.C (2 : F) : MvPolynomial (Fin 2) F) = 2 := map_ofNat _ 2
  have hexp_rhs :
      MvPolynomial.C c₀ +
        MvPolynomial.C c₄ * ((MvPolynomial.X 0 ^ 2 - 1) ^ 2 + (MvPolynomial.X 1 ^ 2 - 1) ^ 2 :
          MvPolynomial (Fin 2) F) =
      MvPolynomial.C (c₀ + 2 * c₄) + MvPolynomial.monomial e20 (-2 * c₄) +
        MvPolynomial.monomial e02 (-2 * c₄) + MvPolynomial.monomial m40 c₄ +
        MvPolynomial.monomial m04 c₄ := by
    simp only [e20, e02, m40, m04, ← MvPolynomial.C_mul_X_pow_eq_monomial, map_add,
      map_mul, map_neg, hC2]
    ring
  have hcoeff_add (p q : MvPolynomial (Fin 2) F) (s : Fin 2 →₀ ℕ) :
      (p + q).coeff s = p.coeff s + q.coeff s := by
    simp
  have hrhs_deg :
      (MvPolynomial.C c₀ +
        MvPolynomial.C c₄ *
          ((MvPolynomial.X 0 ^ 2 - 1) ^ 2 + (MvPolynomial.X 1 ^ 2 - 1) ^ 2 :
            MvPolynomial (Fin 2) F)).totalDegree = 4 := by
    rw [hexp_rhs]
    refine le_antisymm ?_ ?_
    · have hmon_le (s : Fin 2 →₀ ℕ) (a : F) (k : ℕ) (hs : (s.sum fun _ e ↦ e) ≤ k) :
          (MvPolynomial.monomial s a).totalDegree ≤ k :=
        (MvPolynomial.totalDegree_monomial_le s a).trans hs
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hmon_le m04 _ 4 (by simp [m04])))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hmon_le m40 _ 4 (by simp [m40])))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hmon_le e02 _ 4 (by simp [e02])))
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (by rw [MvPolynomial.totalDegree_C]; omega) (hmon_le e20 _ 4 (by simp [e20])))
    · have hm_in : m40 ∈ (MvPolynomial.C (c₀ + 2 * c₄) + MvPolynomial.monomial e20 (-2 * c₄) +
          MvPolynomial.monomial e02 (-2 * c₄) + MvPolynomial.monomial m40 c₄ +
          MvPolynomial.monomial m04 c₄).support := by
        rw [MvPolynomial.mem_support_iff]
        have r1 : (0 : Fin 2 →₀ ℕ) ≠ m40 := by intro h; have := congrArg (· 0) h; simp [m40] at this
        have r2 : e20 ≠ m40 := by intro h; have := congrArg (· 0) h; simp [e20, m40] at this
        have r3 : e02 ≠ m40 := by intro h; have := congrArg (· 0) h; simp [e02, m40] at this
        have r4 : m04 ≠ m40 := by intro h; have := congrArg (· 0) h; simp [m04, m40] at this
        simp only [hcoeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_monomial,
          r1, r2, r3, r4, ↓reduceIte, zero_add, add_zero]
        exact hc₄
      have hle := MvPolynomial.le_totalDegree hm_in
      simpa [m40] using hle
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hsq
    rw [← hsq, MvPolynomial.totalDegree_zero] at hrhs_deg; omega
  have hQ_deg2 : Q.totalDegree = 2 := by
    have h2 := totalDegree_mul_eq hQ_ne hQ_ne
    rw [← sq, hsq, hrhs_deg] at h2
    omega
  have hsupp_deg2 (s : Fin 2 →₀ ℕ) (hsum : s 0 + s 1 = 2) :
      s = e20 ∨ s = e11 ∨ s = e02 := by
    rcases (show s 0 = 0 ∨ s 0 = 1 ∨ s 0 = 2 by omega) with hs0 | hs0 | hs0
    · right; right; ext i; fin_cases i <;> simp [e02, hs0]; omega
    · right; left; ext i; fin_cases i <;> simp [e11, hs0]; omega
    · left; ext i; fin_cases i <;> simp [e20, hs0]; omega
  have hle_deg2 (s : Fin 2 →₀ ℕ) (hs : s ∈ Q.support) : s 0 + s 1 ≤ 2 := by
    have h1 := MvPolynomial.le_totalDegree hs
    rw [hQ_deg2, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    exact h1
  have hcoeff_deg4 (m : Fin 2 →₀ ℕ) (hm4 : m 0 + m 1 = 4) :
      (Q ^ 2).coeff m =
        ∑ a ∈ ({e20, e11, e02} : Finset (Fin 2 →₀ ℕ)),
          ∑ b ∈ ({e20, e11, e02} : Finset (Fin 2 →₀ ℕ)),
            if a + b = m then Q.coeff a * Q.coeff b else 0 := by
    classical
    rw [sq, MvPolynomial.coeff_mul]
    let S3 : Finset (Fin 2 →₀ ℕ) := {e20, e11, e02}
    have hprod_sum :
        (∑ a ∈ S3, ∑ b ∈ S3, if a + b = m then Q.coeff a * Q.coeff b else 0) =
          ∑ ab ∈ (S3 ×ˢ S3).filter (fun ab ↦ ab.1 + ab.2 = m), Q.coeff ab.1 * Q.coeff ab.2 := by
      rw [Finset.sum_filter, Finset.sum_product]
    rw [hprod_sum]
    symm
    refine Finset.sum_subset_zero_on_sdiff
      (fun ab hab ↦ by
        rw [Finset.mem_filter] at hab
        exact Finset.mem_antidiagonal.mpr hab.2)
      (fun ab hab ↦ ?_)
      (fun _ _ ↦ rfl)
    rw [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_product] at hab
    by_cases h1 : ab.1 ∈ Q.support ∧ ab.2 ∈ Q.support
    · have hl1 := hle_deg2 ab.1 h1.1
      have hl2 := hle_deg2 ab.2 h1.2
      have htot : (ab.1 0 + ab.1 1) + (ab.2 0 + ab.2 1) = 4 := by
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hab.1
        have h1' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hab.1
        simp only [Finsupp.add_apply] at h0 h1'
        omega
      have heq1 : ab.1 ∈ S3 := by
        rcases hsupp_deg2 ab.1 (by linarith [hl1, hl2, htot]) with h | h | h <;> simp [S3, h]
      have heq2 : ab.2 ∈ S3 := by
        rcases hsupp_deg2 ab.2 (by linarith [hl1, hl2, htot]) with h | h | h <;> simp [S3, h]
      exact absurd ⟨⟨heq1, heq2⟩, hab.1⟩ hab.2
    · rw [not_and_or] at h1
      rcases h1 with hn1 | hn2
      · rw [MvPolynomial.notMem_support_iff.mp hn1, zero_mul]
      · rw [MvPolynomial.notMem_support_iff.mp hn2, mul_zero]
  have h_neq_20_11 : e20 ≠ e11 := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [e20, e11] at h0
  have h_neq_20_02 : e20 ≠ e02 := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [e20, e02] at h0
  have h_neq_11_02 : e11 ≠ e02 := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [e11, e02] at h0
  have hmem1 : e20 ∉ ({e11, e02} : Finset (Fin 2 →₀ ℕ)) := by simp [h_neq_20_11, h_neq_20_02]
  have hmem2 : e11 ∉ ({e02} : Finset (Fin 2 →₀ ℕ)) := by simp [h_neq_11_02]
  have hc40 : Q.coeff e20 ^ 2 = c₄ := by
    have hc := congrArg (fun P ↦ P.coeff m40) hsq
    rw [hcoeff_deg4 m40 (by simp [m40]), hexp_rhs] at hc
    simp only [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton] at hc
    have h1 : e20 + e20 = m40 := by ext i; fin_cases i <;> simp [e20, m40]
    have h2 : e20 + e11 ≠ m40 := by intro h; have := congrArg (· 0) h; simp [e20, e11, m40] at this
    have h3 : e20 + e02 ≠ m40 := by intro h; have := congrArg (· 0) h; simp [e20, e02, m40] at this
    have h4 : e11 + e20 ≠ m40 := by intro h; have := congrArg (· 0) h; simp [e11, e20, m40] at this
    have h5 : e11 + e11 ≠ m40 := by intro h; have := congrArg (· 0) h; simp [e11, m40] at this
    have h6 : e11 + e02 ≠ m40 := by intro h; have := congrArg (· 0) h; simp [e11, e02, m40] at this
    have h7 : e02 + e20 ≠ m40 := by intro h; have := congrArg (· 0) h; simp [e02, e20, m40] at this
    have h8 : e02 + e11 ≠ m40 := by intro h; have := congrArg (· 0) h; simp [e02, e11, m40] at this
    have h9 : e02 + e02 ≠ m40 := by intro h; have := congrArg (· 0) h; simp [e02, m40] at this
    have r1 : (0 : Fin 2 →₀ ℕ) ≠ m40 := by intro h; have := congrArg (· 0) h; simp [m40] at this
    have r2 : e20 ≠ m40 := by intro h; have := congrArg (· 0) h; simp [e20, m40] at this
    have r3 : e02 ≠ m40 := by intro h; have := congrArg (· 0) h; simp [e02, m40] at this
    have r4 : m04 ≠ m40 := by intro h; have := congrArg (· 0) h; simp [m04, m40] at this
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hcoeff_add, MvPolynomial.coeff_C,
      MvPolynomial.coeff_monomial, r1, r2, r3, r4, ↓reduceIte] at hc
    linear_combination hc
  have hc04 : Q.coeff e02 ^ 2 = c₄ := by
    have hc := congrArg (fun P ↦ P.coeff m04) hsq
    rw [hcoeff_deg4 m04 (by simp [m04]), hexp_rhs] at hc
    simp only [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton] at hc
    have h1 : e20 + e20 ≠ m04 := by intro h; have := congrArg (· 1) h; simp [e20, m04] at this
    have h2 : e20 + e11 ≠ m04 := by intro h; have := congrArg (· 1) h; simp [e20, e11, m04] at this
    have h3 : e20 + e02 ≠ m04 := by intro h; have := congrArg (· 1) h; simp [e20, e02, m04] at this
    have h4 : e11 + e20 ≠ m04 := by intro h; have := congrArg (· 1) h; simp [e11, e20, m04] at this
    have h5 : e11 + e11 ≠ m04 := by intro h; have := congrArg (· 1) h; simp [e11, m04] at this
    have h6 : e11 + e02 ≠ m04 := by intro h; have := congrArg (· 1) h; simp [e11, e02, m04] at this
    have h7 : e02 + e20 ≠ m04 := by intro h; have := congrArg (· 1) h; simp [e02, e20, m04] at this
    have h8 : e02 + e11 ≠ m04 := by intro h; have := congrArg (· 1) h; simp [e02, e11, m04] at this
    have h9 : e02 + e02 = m04 := by ext i; fin_cases i <;> simp [e02, m04]
    have r1 : (0 : Fin 2 →₀ ℕ) ≠ m04 := by intro h; have := congrArg (· 1) h; simp [m04] at this
    have r2 : e20 ≠ m04 := by intro h; have := congrArg (· 1) h; simp [e20, m04] at this
    have r3 : e02 ≠ m04 := by intro h; have := congrArg (· 1) h; simp [e02, m04] at this
    have r4 : m40 ≠ m04 := by intro h; have := congrArg (· 1) h; simp [m40, m04] at this
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hcoeff_add, MvPolynomial.coeff_C,
      MvPolynomial.coeff_monomial, r1, r2, r3, r4, ↓reduceIte] at hc
    linear_combination hc
  have hc31 : 2 * Q.coeff e20 * Q.coeff e11 = 0 := by
    have hc := congrArg (fun P ↦ P.coeff m31) hsq
    rw [hcoeff_deg4 m31 (by simp [m31]), hexp_rhs] at hc
    simp only [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton] at hc
    have h1 : e20 + e20 ≠ m31 := by intro h; have := congrArg (· 0) h; simp [e20, m31] at this
    have h2 : e20 + e11 = m31 := by ext i; fin_cases i <;> simp [e20, e11, m31]
    have h3 : e20 + e02 ≠ m31 := by intro h; have := congrArg (· 0) h; simp [e20, e02, m31] at this
    have h4 : e11 + e20 = m31 := by ext i; fin_cases i <;> simp [e11, e20, m31]
    have h5 : e11 + e11 ≠ m31 := by intro h; have := congrArg (· 0) h; simp [e11, m31] at this
    have h6 : e11 + e02 ≠ m31 := by intro h; have := congrArg (· 0) h; simp [e11, e02, m31] at this
    have h7 : e02 + e20 ≠ m31 := by intro h; have := congrArg (· 0) h; simp [e02, e20, m31] at this
    have h8 : e02 + e11 ≠ m31 := by intro h; have := congrArg (· 0) h; simp [e02, e11, m31] at this
    have h9 : e02 + e02 ≠ m31 := by intro h; have := congrArg (· 0) h; simp [e02, m31] at this
    have r1 : (0 : Fin 2 →₀ ℕ) ≠ m31 := by intro h; have := congrArg (· 0) h; simp [m31] at this
    have r2 : e20 ≠ m31 := by intro h; have := congrArg (· 0) h; simp [e20, m31] at this
    have r3 : e02 ≠ m31 := by intro h; have := congrArg (· 0) h; simp [e02, m31] at this
    have r4 : m40 ≠ m31 := by intro h; have := congrArg (· 0) h; simp [m40, m31] at this
    have r5 : m04 ≠ m31 := by intro h; have := congrArg (· 0) h; simp [m04, m31] at this
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hcoeff_add, MvPolynomial.coeff_C,
      MvPolynomial.coeff_monomial, r1, r2, r3, r4, r5, ↓reduceIte] at hc
    linear_combination hc
  have hc22 : 2 * Q.coeff e20 * Q.coeff e02 + Q.coeff e11 ^ 2 = 0 := by
    have hc := congrArg (fun P ↦ P.coeff m22) hsq
    rw [hcoeff_deg4 m22 (by simp [m22]), hexp_rhs] at hc
    simp only [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton] at hc
    have h1 : e20 + e20 ≠ m22 := by intro h; have := congrArg (· 0) h; simp [e20, m22] at this
    have h2 : e20 + e11 ≠ m22 := by intro h; have := congrArg (· 0) h; simp [e20, e11, m22] at this
    have h3 : e20 + e02 = m22 := by ext i; fin_cases i <;> simp [e20, e02, m22]
    have h4 : e11 + e20 ≠ m22 := by intro h; have := congrArg (· 0) h; simp [e11, e20, m22] at this
    have h5 : e11 + e11 = m22 := by ext i; fin_cases i <;> simp [e11, m22]
    have h6 : e11 + e02 ≠ m22 := by intro h; have := congrArg (· 0) h; simp [e11, e02, m22] at this
    have h7 : e02 + e20 = m22 := by ext i; fin_cases i <;> simp [e02, e20, m22]
    have h8 : e02 + e11 ≠ m22 := by intro h; have := congrArg (· 0) h; simp [e02, e11, m22] at this
    have h9 : e02 + e02 ≠ m22 := by intro h; have := congrArg (· 0) h; simp [e02, m22] at this
    have r1 : (0 : Fin 2 →₀ ℕ) ≠ m22 := by intro h; have := congrArg (· 0) h; simp [m22] at this
    have r2 : e20 ≠ m22 := by intro h; have := congrArg (· 1) h; simp [e20, m22] at this
    have r3 : e02 ≠ m22 := by intro h; have := congrArg (· 0) h; simp [e02, m22] at this
    have r4 : m40 ≠ m22 := by intro h; have := congrArg (· 0) h; simp [m40, m22] at this
    have r5 : m04 ≠ m22 := by intro h; have := congrArg (· 0) h; simp [m04, m22] at this
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hcoeff_add, MvPolynomial.coeff_C,
      MvPolynomial.coeff_monomial, r1, r2, r3, r4, r5, ↓reduceIte] at hc
    linear_combination hc
  have he20_ne : Q.coeff e20 ≠ 0 := fun h0 ↦ hc₄ (by rw [← hc40, h0, zero_pow (by omega)])
  have he02_ne : Q.coeff e02 ≠ 0 := fun h0 ↦ hc₄ (by rw [← hc04, h0, zero_pow (by omega)])
  have he11_0 : Q.coeff e11 = 0 :=
    (mul_eq_zero.mp hc31).resolve_left (mul_ne_zero two_ne_zero he20_ne)
  rw [he11_0, zero_pow (by omega), add_zero] at hc22
  exact mul_ne_zero (mul_ne_zero two_ne_zero he20_ne) he02_ne hc22

/-- General irreducibility criterion for monic depressed quartics `X^4 - 2 X^2 + C (1 + S)` in
`Polynomial B` over an integral domain `B`: if neither `-S` is of the form `(A^2 - 1)^2`, nor
`-4 S` is a square in `B`, nor `1 + S` is a square in `B`, then `X^4 - 2 X^2 + C (1 + S)` is
irreducible in `Polynomial B`. -/
theorem irreducible_depressed_quartic {B : Type*} [CommRing B] [IsDomain B]
    {S : B}
    (h_no_root : ∀ A : B, (A ^ 2 - 1) ^ 2 ≠ -S)
    (h_no_biquad : ∀ M : B, M ^ 2 ≠ -4 * S)
    (h_no_symm : ∀ Q : B, Q ^ 2 ≠ 1 + S) :
    Irreducible (Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (1 + S) :
      Polynomial B) := by
  let P4 : Polynomial B :=
    Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (1 + S)
  have hP4_deg : P4.natDegree = 4 := by
    dsimp [P4]
    have hd1 : (Polynomial.X ^ 4 - Polynomial.C (2 : B) * Polynomial.X ^ 2).natDegree = 4 := by
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · rw [Polynomial.natDegree_neg]
        exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by simp)
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hd1
    · rw [hd1, Polynomial.natDegree_C]; omega
  have hP4_monic : P4.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP4_deg]
    simp only [P4, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_C, Nat.reduceEqDiff, ↓reduceIte, mul_zero,
      sub_zero, add_zero]
  have hnot_u : ¬ IsUnit P4 := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hnot_u, fun f g hfg ↦ ?_⟩
  have hf0 : f ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hfg
    have hc := congrArg (fun Q : Polynomial B ↦ Q.coeff 4) hfg
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_C, Polynomial.coeff_zero, Nat.reduceEqDiff,
      ↓reduceIte, mul_zero, sub_zero, add_zero] at hc
    exact one_ne_zero hc
  have hg0 : g ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hfg
    have hc := congrArg (fun Q : Polynomial B ↦ Q.coeff 4) hfg
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_C, Polynomial.coeff_zero, Nat.reduceEqDiff,
      ↓reduceIte, mul_zero, sub_zero, add_zero] at hc
    exact one_ne_zero hc
  have hlc : f.leadingCoeff * g.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hfg, hP4_monic.leadingCoeff]
  have hfu : IsUnit f.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨_, hlc⟩
  have hgu : IsUnit g.leadingCoeff := isUnit_iff_exists_inv'.mpr ⟨_, hlc⟩
  have hdeg_sum : f.natDegree + g.natDegree = 4 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hP4_deg]
  by_cases hf0_deg : f.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hf0_deg]
    rw [Polynomial.leadingCoeff, hf0_deg] at hfu
    exact hfu.map Polynomial.C
  · by_cases hg0_deg : g.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg0_deg]
      rw [Polynomial.leadingCoeff, hg0_deg] at hgu
      exact hgu.map Polynomial.C
    · exfalso
      obtain ⟨uf, huf⟩ := hfu
      let fm : Polynomial B := Polynomial.C (↑uf⁻¹ : B) * f
      let gm : Polynomial B := Polynomial.C (uf : B) * g
      have hprod : fm * gm = P4 := by
        dsimp [fm, gm]
        calc Polynomial.C (↑uf⁻¹ : B) * f * (Polynomial.C (uf : B) * g)
            = Polynomial.C ((↑uf⁻¹ : B) * (uf : B)) * (f * g) := by
              rw [Polynomial.C_mul]; ring
          _ = P4 := by rw [Units.inv_mul, Polynomial.C_1, one_mul, ← hfg]
      have hfm_deg : fm.natDegree = f.natDegree :=
        Polynomial.natDegree_C_mul_of_isUnit (uf⁻¹).isUnit f
      have hgm_deg : gm.natDegree = g.natDegree :=
        Polynomial.natDegree_C_mul_of_isUnit uf.isUnit g
      have hfm_lc : fm.leadingCoeff = 1 := by
        rw [Polynomial.leadingCoeff, hfm_deg, Polynomial.coeff_C_mul,
          ← Polynomial.leadingCoeff, ← huf, Units.inv_mul]
      have hgm_lc : gm.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hprod
        rwa [Polynomial.leadingCoeff_mul, hP4_monic.leadingCoeff, hfm_lc, one_mul] at this
      have hdeg_cases : fm.natDegree = 1 ∨ gm.natDegree = 1 ∨
          (fm.natDegree = 2 ∧ gm.natDegree = 2) := by omega
      rcases hdeg_cases with hd1 | hd1 | ⟨hd2f, hd2g⟩
      · -- `fm` is monic of degree 1, so `-fm.coeff 0` is a root of `P4`!
        let r : B := -fm.coeff 0
        have hfm_eq : fm = Polynomial.X - Polynomial.C r := by
          ext k
          rcases k with _ | _ | k
          · simp [r]
          · rw [Polynomial.leadingCoeff, hd1] at hfm_lc
            simpa using hfm_lc
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
            simp
        have hev := congrArg (Polynomial.eval r) hprod
        rw [hfm_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self, zero_mul] at hev
        have hP4_ev : P4.eval r = (r ^ 2 - 1) ^ 2 + S := by
          dsimp [P4]
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
          ring
        rw [hP4_ev] at hev
        exact h_no_root r (by linear_combination -hev)
      · -- `gm` is monic of degree 1, symmetric!
        let r : B := -gm.coeff 0
        have hgm_eq : gm = Polynomial.X - Polynomial.C r := by
          ext k
          rcases k with _ | _ | k
          · simp [r]
          · rw [Polynomial.leadingCoeff, hd1] at hgm_lc
            simpa using hgm_lc
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
            simp
        have hev := congrArg (Polynomial.eval r) hprod
        rw [hgm_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self, mul_zero] at hev
        have hP4_ev : P4.eval r = (r ^ 2 - 1) ^ 2 + S := by
          dsimp [P4]
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
          ring
        rw [hP4_ev] at hev
        exact h_no_root r (by linear_combination -hev)
      · -- Both `fm` and `gm` are monic of degree 2!
        let p1 := fm.coeff 1; let q1 := fm.coeff 0
        let p2 := gm.coeff 1; let q2 := gm.coeff 0
        have hfm_eq : fm = Polynomial.X ^ 2 + Polynomial.C p1 * Polynomial.X + Polynomial.C q1 := by
          ext k
          rcases k with _ | _ | _ | k
          · simp [q1]
          · simp [p1]
          · have : fm.coeff 2 = 1 := by rwa [Polynomial.leadingCoeff, hd2f] at hfm_lc
            simp [this]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            simp
        have hgm_eq : gm = Polynomial.X ^ 2 + Polynomial.C p2 * Polynomial.X + Polynomial.C q2 := by
          ext k
          rcases k with _ | _ | _ | k
          · simp [q2]
          · simp [p2]
          · have : gm.coeff 2 = 1 := by rwa [Polynomial.leadingCoeff, hd2g] at hgm_lc
            simp [this]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            simp
        have hexp :
            fm * gm =
              Polynomial.X ^ 4 + Polynomial.C (p1 + p2) * Polynomial.X ^ 3 +
                Polynomial.C (q1 + q2 + p1 * p2) * Polynomial.X ^ 2 +
                Polynomial.C (p1 * q2 + p2 * q1) * Polynomial.X +
                Polynomial.C (q1 * q2) := by
          rw [hfm_eq, hgm_eq]
          simp only [Polynomial.C_add, Polynomial.C_mul]
          ring
        rw [hexp] at hprod
        have hc3 := congrArg (fun Q : Polynomial B ↦ Q.coeff 3) hprod
        have hc2 := congrArg (fun Q : Polynomial B ↦ Q.coeff 2) hprod
        have hc1 := congrArg (fun Q : Polynomial B ↦ Q.coeff 1) hprod
        have hc0 := congrArg (fun Q : Polynomial B ↦ Q.coeff 0) hprod
        simp only [P4, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc3 hc2 hc1 hc0
        have hp_sum : p1 + p2 = 0 := by simpa using hc3
        have hq_mid : q1 + q2 + p1 * p2 = -2 := by simpa using hc2
        have hpq_lin : p1 * q2 + p2 * q1 = 0 := by simpa using hc1
        have hq_prod : q1 * q2 = 1 + S := by simpa using hc0
        have hp2_eq : p2 = -p1 := eq_neg_of_add_eq_zero_right hp_sum
        have hfac1 : p1 * (q2 - q1) = 0 := by rw [hp2_eq] at hpq_lin; linear_combination hpq_lin
        rcases mul_eq_zero.mp hfac1 with hp1_0 | hq_diff0
        · rw [hp1_0, zero_mul, add_zero] at hq_mid
          exact h_no_biquad (q1 - q2) (by
            linear_combination (q1 + q2 - 2) * hq_mid - 4 * hq_prod)
        · have hq_eq : q2 = q1 := sub_eq_zero.mp hq_diff0
          rw [hq_eq, ← sq] at hq_prod
          exact h_no_symm q1 hq_prod


end Papers.arxiv_2609_17082
