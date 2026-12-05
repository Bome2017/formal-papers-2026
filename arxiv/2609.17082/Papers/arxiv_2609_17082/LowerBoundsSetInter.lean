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

public import Papers.arxiv_2609_17082.LowerBoundsIpBf

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# $\varepsilon$-Set Intersection: Irreducibility, Borchardt's Identity, and Lower Bounds (§6.4)

This module proves Lemma 6.9, Proposition 6.10, Lemma 6.11, the Boundary Claim, and Theorem 6.12
of `arXiv:2609.17082` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_17082

open scoped BigOperators _root_.Matrix Topology
open Set Polynomial MvPolynomial PaperLib

/-! ### Section 6.4: The $\varepsilon$-SI Set (`main.tex:1966-2159`) -/

private theorem totalDegree_neg_eq {σ F : Type*} [CommRing F] (P : MvPolynomial σ F) :
    (-P).totalDegree = P.totalDegree := by
  have hle (Q : MvPolynomial σ F) : (-Q).totalDegree ≤ Q.totalDegree := by
    rw [neg_eq_neg_one_mul, ← MvPolynomial.C_1, ← map_neg]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])
  exact le_antisymm (hle P) (by simpa using hle (-P))

private theorem totalDegree_sub_le {σ F : Type*} [CommRing F] (P Q : MvPolynomial σ F) :
    (P - Q).totalDegree ≤ max P.totalDegree Q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add P (-Q)).trans (by rw [totalDegree_neg_eq])

private theorem X_inl_sub_X_inr_spec {F : Type*} [Field F] {n : ℕ} (i j : Fin n) :
    (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr j) :
      MvPolynomial (Fin n ⊕ Fin n) F) ≠ 0 ∧
    (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr j) :
      MvPolynomial (Fin n ⊕ Fin n) F).totalDegree = 1 := by
  have hne_s : Finsupp.single (Sum.inr j : Fin n ⊕ Fin n) 1 ≠ Finsupp.single (Sum.inl i) 1 := by
    intro h
    have := congrFun (congrArg DFunLike.coe h) (Sum.inl i)
    simp at this
  have hcoeff1 :
      (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr j) :
        MvPolynomial (Fin n ⊕ Fin n) F).coeff (Finsupp.single (Sum.inl i) 1) = 1 := by
    simp [MvPolynomial.coeff_X, hne_s]
  refine ⟨fun h0 ↦ one_ne_zero (hcoeff1.symm.trans (by rw [h0]; simp)),
    le_antisymm ?_ ?_⟩
  · exact (totalDegree_sub_le _ _).trans
      (max_le (MvPolynomial.totalDegree_X _).le (MvPolynomial.totalDegree_X _).le)
  · have hm : Finsupp.single (Sum.inl i) 1 ∈
        (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr j) :
          MvPolynomial (Fin n ⊕ Fin n) F).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff1]
      exact one_ne_zero
    simpa using MvPolynomial.le_totalDegree hm

/-- Total degree of $\mathsf{SI}_n(X, Y)$ over a field $F$ is $n^2$. -/
private theorem siPoly_ne_zero_and_totalDegree {F : Type*} [Field F] (n : ℕ) :
    siPoly F n ≠ 0 ∧ (siPoly F n).totalDegree = n ^ 2 := by
  have hprod_fin :
      ∀ s : Finset (Fin n × Fin n),
        (∏ ab ∈ s, (MvPolynomial.X (Sum.inl ab.1) - MvPolynomial.X (Sum.inr ab.2) :
          MvPolynomial (Fin n ⊕ Fin n) F)) ≠ 0 ∧
        (∏ ab ∈ s, (MvPolynomial.X (Sum.inl ab.1) - MvPolynomial.X (Sum.inr ab.2) :
          MvPolynomial (Fin n ⊕ Fin n) F)).totalDegree = s.card := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert ab s hab ih =>
      rw [Finset.prod_insert hab, Finset.card_insert_of_notMem hab]
      have h1 := X_inl_sub_X_inr_spec (F := F) ab.1 ab.2
      exact ⟨mul_ne_zero h1.1 ih.1, by rw [totalDegree_mul_eq h1.1 ih.1, h1.2, ih.2, add_comm]⟩
  rw [siPoly_eq_prod_univ]
  obtain ⟨hne, hdeg⟩ := hprod_fin Finset.univ
  exact ⟨hne, by rw [hdeg]; simp [sq]⟩

/-- **Lemma 6.9 (`lem:epsilon-si-irreducible`, over any field $F$, `main.tex:1988-2005`)**: for
every $n \ge 1$ (in particular $n \ge 2$) and $\varepsilon \in F \setminus \{0\}$,
$\mathsf{SI}_{n,\varepsilon} = \mathsf{SI}_n - \varepsilon$ is irreducible over $F$. -/
theorem irreducible_epsSiPoly {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n) {ε : F} (hε : ε ≠ 0) :
    Irreducible (epsSiPoly F n ε) := by
  let R := MvPolynomial (Fin n ⊕ Fin n) F
  obtain ⟨hsi_ne, hsi_deg⟩ := siPoly_ne_zero_and_totalDegree (F := F) n
  have hn2_pos : 1 ≤ n ^ 2 := Nat.pow_pos hn
  have heps_sub : epsSiPoly F n ε = siPoly F n - MvPolynomial.C ε := by
    linear_combination epsSiPoly_add_C F n ε
  have heps_deg : (epsSiPoly F n ε).totalDegree = n ^ 2 := by
    have heps_eq : epsSiPoly F n ε = siPoly F n + (-MvPolynomial.C ε) := by
      rw [heps_sub, sub_eq_add_neg]
    rw [heps_eq, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
    · exact hsi_deg
    · rw [totalDegree_neg_eq, MvPolynomial.totalDegree_C, hsi_deg]; exact hn2_pos
  have hnot_u : ¬ IsUnit (epsSiPoly F n ε) := fun hu ↦ by
    have hd0 := (isUnit_mvPoly_iff_eq_C.mp hu).1; omega
  refine ⟨hnot_u, fun G H hGH ↦ ?_⟩
  have heps_ne : epsSiPoly F n ε ≠ 0 := fun h0 ↦ by
    rw [h0, MvPolynomial.totalDegree_zero] at heps_deg; omega
  have hG_ne : G ≠ 0 := fun h0 ↦ heps_ne (by rw [hGH, h0, zero_mul])
  have hH_ne : H ≠ 0 := fun h0 ↦ heps_ne (by rw [hGH, h0, mul_zero])
  -- Modulo each hyperplane `X_i - Y_j`, `G * H ≡ -ε ∈ Fˣ`, so `G ≡ G(0)` and `H ≡ H(0)`!
  let cG : F := MvPolynomial.eval 0 G
  let cH : F := MvPolynomial.eval 0 H
  have hcGH : cG * cH = -ε := by
    have hev0 := congrArg (MvPolynomial.eval (0 : Fin n ⊕ Fin n → F)) hGH
    have hsi0 : MvPolynomial.eval (0 : Fin n ⊕ Fin n → F) (siPoly F n) = 0 := by
      rw [eval_siPoly]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩)
        (Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (by simp))
    rw [heps_sub, map_sub, map_mul, hsi0, MvPolynomial.eval_C, zero_sub] at hev0
    exact hev0.symm
  have hcG_ne : cG ≠ 0 := left_ne_zero_of_mul (hcGH ▸ neg_ne_zero.mpr hε)
  have hcH_ne : cH ≠ 0 := right_ne_zero_of_mul (hcGH ▸ neg_ne_zero.mpr hε)
  have hdvd_factor (i j : Fin n) :
      (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr j) : R) ∣ (G - MvPolynomial.C cG) ∧
        (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr j) : R) ∣ (H -
          MvPolynomial.C cH) := by
    let subIJ : R →ₐ[F] R :=
      MvPolynomial.aeval fun w : Fin n ⊕ Fin n ↦
        if w = Sum.inl i then MvPolynomial.X (Sum.inr j) else MvPolynomial.X w
    have hsi_sub : subIJ (siPoly F n) = 0 := by
      dsimp [subIJ]
      rw [aeval_siPoly]
      refine Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
      simp
    have hsubC (a : F) : subIJ (MvPolynomial.C a) = MvPolynomial.C a :=
      AlgHom.commutes subIJ a
    have hprod_sub : subIJ G * subIJ H = MvPolynomial.C (-ε) := by
      have := congrArg subIJ hGH
      rw [heps_sub, map_sub, map_mul, hsi_sub, hsubC, zero_sub, ← map_neg] at this
      exact this.symm
    have hsubG_ne : subIJ G ≠ 0 :=
      left_ne_zero_of_mul (hprod_sub ▸ MvPolynomial.C_ne_zero.mpr (neg_ne_zero.mpr hε))
    have hsubH_ne : subIJ H ≠ 0 :=
      right_ne_zero_of_mul (hprod_sub ▸ MvPolynomial.C_ne_zero.mpr (neg_ne_zero.mpr hε))
    have hdeg0 : (subIJ G).totalDegree + (subIJ H).totalDegree = 0 := by
      rw [← totalDegree_mul_eq hsubG_ne hsubH_ne, hprod_sub, MvPolynomial.totalDegree_C]
    have hev0_subIJ (P : R) :
        MvPolynomial.eval (0 : Fin n ⊕ Fin n → F) (subIJ P) = MvPolynomial.eval 0 P := by
      change MvPolynomial.eval (0 : Fin n ⊕ Fin n → F)
        (MvPolynomial.aeval (fun w : Fin n ⊕ Fin n ↦
          if w = Sum.inl i then MvPolynomial.X (Sum.inr j) else MvPolynomial.X w) P) = _
      induction P using MvPolynomial.induction_on with
      | C c => simp [MvPolynomial.algebraMap_eq]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a w ha =>
        rw [map_mul, map_mul, map_mul, ha, MvPolynomial.aeval_X]
        by_cases hw : w = Sum.inl i <;> simp [hw]
    have hG_sub_C : subIJ G = MvPolynomial.C cG := by
      have heqC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (show (subIJ G).totalDegree =
        0 by omega)
      have hev0 := congrArg (MvPolynomial.eval (0 : Fin n ⊕ Fin n → F)) heqC
      rw [hev0_subIJ G, MvPolynomial.eval_C] at hev0
      rwa [← hev0] at heqC
    have hH_sub_C : subIJ H = MvPolynomial.C cH := by
      have heqC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (show (subIJ H).totalDegree =
        0 by omega)
      have hev0 := congrArg (MvPolynomial.eval (0 : Fin n ⊕ Fin n → F)) heqC
      rw [hev0_subIJ H, MvPolynomial.eval_C] at hev0
      rwa [← hev0] at heqC
    -- Polynomial division identity: for any `P : R`, `(X (inl i) - X (inr j)) ∣ (P - subIJ P)`!
    have hdvd_diff (P : R) :
        (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr j)) ∣ (P - subIJ P) := by
      induction P using MvPolynomial.induction_on with
      | C c => rw [hsubC, sub_self]; exact dvd_zero _
      | add a b ha hb =>
        rw [map_add, add_sub_add_comm]
        exact dvd_add ha hb
      | mul_X a w ha =>
        rw [map_mul]
        have hdecomp :
            a * MvPolynomial.X w - subIJ a * subIJ (MvPolynomial.X w) =
              (a - subIJ a) * MvPolynomial.X w +
                subIJ a * (MvPolynomial.X w - subIJ (MvPolynomial.X w)) := by ring
        rw [hdecomp]
        refine dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right ?_ _)
        have hsubX : subIJ (MvPolynomial.X w) =
            if w = Sum.inl i then MvPolynomial.X (Sum.inr j) else MvPolynomial.X w :=
          MvPolynomial.aeval_X _ w
        rw [hsubX]
        by_cases hwi : w = Sum.inl i
        · subst hwi; simp
        · simp [hwi]
    refine ⟨?_, ?_⟩
    · have := hdvd_diff G
      rwa [hG_sub_C] at this
    · have := hdvd_diff H
      rwa [hH_sub_C] at this
  -- Pairwise non-associated prime factors `(X_i - Y_j)` give `siPoly F n ∣ (G - C cG)` and
  -- `siPoly F n ∣ (H - C cH)`.
  have hlin_prime (i j : Fin n) :
      Prime (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr j) : R) := by
    refine UniqueFactorizationMonoid.irreducible_iff_prime.mp ?_
    obtain ⟨hne0, hdeg1⟩ := X_inl_sub_X_inr_spec (F := F) i j
    refine ⟨fun hu ↦ by have := (isUnit_mvPoly_iff_eq_C.mp hu).1; omega, fun a b hab ↦ ?_⟩
    have ha0 : a ≠ 0 := fun h0 ↦ hne0 (by rw [hab, h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 ↦ hne0 (by rw [hab, h0, mul_zero])
    have hd := totalDegree_mul_eq ha0 hb0
    rw [← hab, hdeg1] at hd
    by_cases had : a.totalDegree = 0
    · left; refine isUnit_mvPoly_iff_eq_C.mpr ⟨had, fun hc0 ↦ ha0 ?_⟩
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp had, hc0, map_zero]
    · right; have hbd : b.totalDegree = 0 := by omega
      refine isUnit_mvPoly_iff_eq_C.mpr ⟨hbd, fun hc0 ↦ hb0 ?_⟩
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hbd, hc0, map_zero]
  have hnot_dvd_pair (ab cd : Fin n × Fin n) (hne : ab ≠ cd) :
      ¬ ((MvPolynomial.X (Sum.inl ab.1) - MvPolynomial.X (Sum.inr ab.2) : R) ∣
          (MvPolynomial.X (Sum.inl cd.1) - MvPolynomial.X (Sum.inr cd.2))) := by
    rintro ⟨u, hu⟩
    have hne0 : (MvPolynomial.X (Sum.inl cd.1) - MvPolynomial.X (Sum.inr cd.2) : R) ≠ 0 :=
      (hlin_prime cd.1 cd.2).ne_zero
    have hu0 : u ≠ 0 := right_ne_zero_of_mul (hu ▸ hne0)
    have hdeg_cd := (X_inl_sub_X_inr_spec (F := F) cd.1 cd.2).2
    have hdeg_ab := (X_inl_sub_X_inr_spec (F := F) ab.1 ab.2).2
    have hd := totalDegree_mul_eq (hlin_prime ab.1 ab.2).ne_zero hu0
    rw [← hu, hdeg_cd, hdeg_ab] at hd
    have hud0 : u.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hud0, mul_comm _ (MvPolynomial.C _)] at hu
    have hsingle_ne {w₁ w₂ : Fin n ⊕ Fin n} (hw : w₁ ≠ w₂) :
        Finsupp.single w₁ (1 : ℕ) ≠ Finsupp.single w₂ 1 := by
      intro h
      have := congrFun (congrArg DFunLike.coe h) w₁
      simp [hw] at this
    have hcoeff_sub (P Q : MvPolynomial (Fin n ⊕ Fin n) F) (m : Fin n ⊕ Fin n →₀ ℕ) :
        (P - Q).coeff m = P.coeff m - Q.coeff m := by simp
    by_cases h1 : ab.1 ≠ cd.1
    · have hc := congrArg (fun P : R ↦ P.coeff (Finsupp.single (Sum.inl cd.1) 1)) hu
      change (MvPolynomial.X (Sum.inl cd.1) - MvPolynomial.X (Sum.inr cd.2) :
          MvPolynomial (Fin n ⊕ Fin n) F).coeff _ =
        (MvPolynomial.C (u.coeff 0) * (MvPolynomial.X (Sum.inl ab.1) -
          MvPolynomial.X (Sum.inr ab.2) : MvPolynomial (Fin n ⊕ Fin n) F)).coeff _ at hc
      rw [hcoeff_sub, MvPolynomial.coeff_C_mul, hcoeff_sub, MvPolynomial.coeff_X,
        MvPolynomial.coeff_X, MvPolynomial.coeff_X, MvPolynomial.coeff_X] at hc
      have hne1 : Finsupp.single (Sum.inr cd.2 : Fin n ⊕ Fin n) 1 ≠
          Finsupp.single (Sum.inl cd.1) 1 := hsingle_ne (by simp)
      have hne2 : Finsupp.single (Sum.inl ab.1 : Fin n ⊕ Fin n) 1 ≠
          Finsupp.single (Sum.inl cd.1) 1 := hsingle_ne (by simp [h1])
      have hne3 : Finsupp.single (Sum.inr ab.2 : Fin n ⊕ Fin n) 1 ≠
          Finsupp.single (Sum.inl cd.1) 1 := hsingle_ne (by simp)
      simp [hne1, hne2, hne3] at hc
    · push Not at h1
      have h2 : ab.2 ≠ cd.2 := fun h2 ↦ hne (Prod.ext h1 h2)
      have hc := congrArg (fun P : R ↦ P.coeff (Finsupp.single (Sum.inr cd.2) 1)) hu
      change (MvPolynomial.X (Sum.inl cd.1) - MvPolynomial.X (Sum.inr cd.2) :
          MvPolynomial (Fin n ⊕ Fin n) F).coeff _ =
        (MvPolynomial.C (u.coeff 0) * (MvPolynomial.X (Sum.inl ab.1) -
          MvPolynomial.X (Sum.inr ab.2) : MvPolynomial (Fin n ⊕ Fin n) F)).coeff _ at hc
      rw [hcoeff_sub, MvPolynomial.coeff_C_mul, hcoeff_sub, MvPolynomial.coeff_X,
        MvPolynomial.coeff_X, MvPolynomial.coeff_X, MvPolynomial.coeff_X] at hc
      have hne1 : Finsupp.single (Sum.inl cd.1 : Fin n ⊕ Fin n) 1 ≠
          Finsupp.single (Sum.inr cd.2) 1 := hsingle_ne (by simp)
      have hne2 : Finsupp.single (Sum.inl ab.1 : Fin n ⊕ Fin n) 1 ≠
          Finsupp.single (Sum.inr cd.2) 1 := hsingle_ne (by simp)
      have hne3 : Finsupp.single (Sum.inr ab.2 : Fin n ⊕ Fin n) 1 ≠
          Finsupp.single (Sum.inr cd.2) 1 := hsingle_ne (by simp [h2])
      simp [hne1, hne2, hne3] at hc
  have hdvd_prod (Q : R)
      (hall : ∀ ab : Fin n × Fin n,
        (MvPolynomial.X (Sum.inl ab.1) - MvPolynomial.X (Sum.inr ab.2) : R) ∣ Q) :
      siPoly F n ∣ Q := by
    classical
    have hfin : ∀ s : Finset (Fin n × Fin n),
        (∏ ab ∈ s, (MvPolynomial.X (Sum.inl ab.1) - MvPolynomial.X (Sum.inr ab.2) : R)) ∣ Q := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert ab s hab ih =>
        rw [Finset.prod_insert hab]
        obtain ⟨K_quot, hQK⟩ := ih
        have hp_ab := hlin_prime ab.1 ab.2
        have hdvd_ab := hall ab
        rw [hQK] at hdvd_ab
        rcases hp_ab.dvd_or_dvd hdvd_ab with hdvd_s | hdvd_K
        · obtain ⟨cd, hcd_s, hcd_dvd⟩ := (Prime.dvd_finsetProd_iff hp_ab _).mp hdvd_s
          have hne : ab ≠ cd := fun heq ↦ hab (heq ▸ hcd_s)
          exact absurd hcd_dvd (hnot_dvd_pair ab cd hne)
        · rw [hQK, mul_comm (MvPolynomial.X (Sum.inl ab.1) - MvPolynomial.X (Sum.inr ab.2))]
          exact mul_dvd_mul_left _ hdvd_K
    rw [siPoly_eq_prod_univ]
    exact hfin Finset.univ
  have hsi_G : siPoly F n ∣ (G - MvPolynomial.C cG) :=
    hdvd_prod _ (fun ab ↦ (hdvd_factor ab.1 ab.2).1)
  have hsi_H : siPoly F n ∣ (H - MvPolynomial.C cH) :=
    hdvd_prod _ (fun ab ↦ (hdvd_factor ab.1 ab.2).2)
  by_cases hG_const : G - MvPolynomial.C cG = 0
  · left
    rw [sub_eq_zero.mp hG_const]
    exact (IsUnit.mk0 cG hcG_ne).map MvPolynomial.C
  · by_cases hH_const : H - MvPolynomial.C cH = 0
    · right
      rw [sub_eq_zero.mp hH_const]
      exact (IsUnit.mk0 cH hcH_ne).map MvPolynomial.C
    · exfalso
      obtain ⟨qG, hqG⟩ := hsi_G
      obtain ⟨qH, hqH⟩ := hsi_H
      have hqG_ne : qG ≠ 0 := right_ne_zero_of_mul (hqG ▸ hG_const)
      have hqH_ne : qH ≠ 0 := right_ne_zero_of_mul (hqH ▸ hH_const)
      have hG_deg_ge : n ^ 2 ≤ G.totalDegree := by
        have hd1 : (G - MvPolynomial.C cG).totalDegree = n ^ 2 + qG.totalDegree := by
          rw [hqG, totalDegree_mul_eq hsi_ne hqG_ne, hsi_deg]
        have hle : (G - MvPolynomial.C cG).totalDegree ≤ G.totalDegree := by
          refine (totalDegree_sub_le G (MvPolynomial.C cG)).trans ?_
          simp
        omega
      have hH_deg_ge : n ^ 2 ≤ H.totalDegree := by
        have hd1 : (H - MvPolynomial.C cH).totalDegree = n ^ 2 + qH.totalDegree := by
          rw [hqH, totalDegree_mul_eq hsi_ne hqH_ne, hsi_deg]
        have hle : (H - MvPolynomial.C cH).totalDegree ≤ H.totalDegree := by
          refine (totalDegree_sub_le H (MvPolynomial.C cH)).trans ?_
          simp
        omega
      have hGH_deg := totalDegree_mul_eq hG_ne hH_ne
      rw [← hGH, heps_deg] at hGH_deg
      omega

/-- **Lemma 6.9 over $\mathbb{R}$ (`lem:epsilon-si-irreducible`, `main.tex:1988-1991`)**. -/
theorem irreducible_epsSiPoly_real {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : ε ≠ 0) :
    Irreducible (epsSiPoly ℝ n ε) :=
  irreducible_epsSiPoly (by omega) hε

/-- **Lemma 6.9 over $\mathbb{C}$ (`lem:epsilon-si-irreducible`, `main.tex:1988-1991`)**. -/
theorem irreducible_epsSiPoly_complex {n : ℕ} (hn : 2 ≤ n) {ε : ℂ} (hε : ε ≠ 0) :
    Irreducible (epsSiPoly ℂ n ε) :=
  irreducible_epsSiPoly (by omega) hε

/-- **Proposition 6.10 (`prop:borchardt`, Borchardt's identity & generic full rank,
`main.tex:2009-2031`)**: recalled directly from `PaperLib.Matrix`. -/
theorem borchardt_identity_and_rank (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    (∀ x y : Fin n → FractionRing (MvPolynomial (Fin n ⊕ Fin n) F),
      (∀ i j : Fin n, x i ≠ y j) →
      (PaperLib.Matrix.sqCauchyMatrix x y).det =
        (PaperLib.Matrix.cauchyMatrix x y).det * (PaperLib.Matrix.cauchyMatrix x y).permanent) ∧
    (PaperLib.Matrix.genericCauchyMatrix F n).permanent ≠ 0 ∧
    (PaperLib.Matrix.genericSqCauchyMatrix F n).det ≠ 0 ∧
    (PaperLib.Matrix.genericSqCauchyMatrix F n).rank = n :=
  ⟨fun x y hxy ↦ PaperLib.Matrix.det_sqCauchyMatrix_eq_det_mul_permanent x y hxy,
    PaperLib.Matrix.permanent_genericCauchyMatrix_ne_zero F n,
    PaperLib.Matrix.det_genericSqCauchyMatrix_ne_zero F n,
    PaperLib.Matrix.rank_genericSqCauchyMatrix F n⟩

/-- Extracting a nonvanishing `r × r` minor from any matrix `M` over a field `K` of rank `≥ r`. -/
private theorem exists_submatrix_det_ne_zero_of_le_rank {K : Type*} [Field K] {n r : ℕ}
    {M : _root_.Matrix (Fin n) (Fin n) K} (hr : r ≤ M.rank) :
    ∃ rowIdx colIdx : Fin r → Fin n, (M.submatrix rowIdx colIdx).det ≠ 0 := by
  classical
  -- Step 1: Extract `r` linearly independent rows from `Set.range M.row`.
  have hfin_row : r ≤ Module.finrank K (Submodule.span K (Set.range M.row)) := by
    rwa [← _root_.Matrix.rank_eq_finrank_span_row]
  obtain ⟨s_row, hs_row_sub, hs_row_lin⟩ := exists_linearIndependent K (Set.range M.row)
  have hs_row_fin : s_row.Finite := (Set.finite_range M.row).subset hs_row_sub
  let _ : Fintype s_row := hs_row_fin.fintype
  let fs_row := hs_row_fin.toFinset
  have hcard_row : r ≤ fs_row.card := by
    have hfr := linearIndependent_iff_card_eq_finrank_span.mp hs_row_lin.2
    rw [Subtype.range_coe, Set.finrank, hs_row_lin.1] at hfr
    have hfc : Fintype.card s_row = fs_row.card := by simp [fs_row]
    linarith [hfin_row, hfr, hfc]
  obtain ⟨sub_r, hsub_r, hcard_r⟩ := Finset.exists_subset_card_eq hcard_row
  let eRow : Fin r ≃ sub_r := (Fintype.equivOfCardEq (by simp [hcard_r]))
  have hex_r (a : Fin r) : (eRow a).1 ∈ Set.range M.row :=
    hs_row_sub (hs_row_fin.mem_toFinset.mp (hsub_r (eRow a).2))
  choose rowIdx hrowIdx using hex_r
  let M₁ : _root_.Matrix (Fin r) (Fin n) K := M.submatrix rowIdx id
  have hM₁_lin : LinearIndependent K M₁.row := by
    have hfun : M₁.row = fun a : Fin r ↦ (eRow a).1 := funext fun a ↦ hrowIdx a
    rw [hfun]
    exact hs_row_lin.2.comp
      (fun a : Fin r ↦ ⟨(eRow a).1, hs_row_fin.mem_toFinset.mp (hsub_r (eRow a).2)⟩)
      (fun a b hab ↦ eRow.injective (Subtype.ext (congrArg (fun x : s_row ↦ x.1) hab)))
  have hM₁_rank : M₁.rank = r := by simpa using hM₁_lin.rank_matrix
  -- Step 2: Transpose `M₁` and extract `r` linearly independent columns!
  have hM₁T_rank : r ≤ M₁ᵀ.rank := by rw [_root_.Matrix.rank_transpose, hM₁_rank]
  have hfin_col : r ≤ Module.finrank K (Submodule.span K (Set.range M₁ᵀ.row)) := by
    rwa [← _root_.Matrix.rank_eq_finrank_span_row]
  obtain ⟨s_col, hs_col_sub, hs_col_lin⟩ := exists_linearIndependent K (Set.range M₁ᵀ.row)
  have hs_col_fin : s_col.Finite := (Set.finite_range M₁ᵀ.row).subset hs_col_sub
  let _ : Fintype s_col := hs_col_fin.fintype
  let fs_col := hs_col_fin.toFinset
  have hcard_col : r ≤ fs_col.card := by
    have hfr := linearIndependent_iff_card_eq_finrank_span.mp hs_col_lin.2
    rw [Subtype.range_coe, Set.finrank, hs_col_lin.1] at hfr
    have hfc : Fintype.card s_col = fs_col.card := by simp [fs_col]
    linarith [hfin_col, hfr, hfc]
  obtain ⟨sub_c, hsub_c, hcard_c⟩ := Finset.exists_subset_card_eq hcard_col
  let eCol : Fin r ≃ sub_c := (Fintype.equivOfCardEq (by simp [hcard_c]))
  have hex_c (b : Fin r) : (eCol b).1 ∈ Set.range M₁ᵀ.row :=
    hs_col_sub (hs_col_fin.mem_toFinset.mp (hsub_c (eCol b).2))
  choose colIdx hcolIdx using hex_c
  let M₂ : _root_.Matrix (Fin r) (Fin r) K := M₁ᵀ.submatrix colIdx id
  have hM₂_lin : LinearIndependent K M₂.row := by
    have hfun : M₂.row = fun b : Fin r ↦ (eCol b).1 := funext fun b ↦ hcolIdx b
    rw [hfun]
    exact hs_col_lin.2.comp
      (fun b : Fin r ↦ ⟨(eCol b).1, hs_col_fin.mem_toFinset.mp (hsub_c (eCol b).2)⟩)
      (fun a b hab ↦ eCol.injective (Subtype.ext (congrArg (fun x : s_col ↦ x.1) hab)))
  refine ⟨rowIdx, colIdx, ?_⟩
  have hsub_eq : M.submatrix rowIdx colIdx = M₂ᵀ := by
    refine _root_.Matrix.ext fun a b ↦ ?_; simp [M₂, M₁]
  rw [hsub_eq, _root_.Matrix.det_transpose]
  intro hdet0
  have hdetT0 : M₂ᵀ.det = 0 := by rwa [_root_.Matrix.det_transpose]
  obtain ⟨w, hw_ne, hw0⟩ := _root_.Matrix.exists_mulVec_eq_zero_iff.mpr hdetT0
  have hrel : ∑ b : Fin r, w b • M₂.row b = 0 := by
    ext a
    have ha := congrFun hw0 a
    simpa [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.row, mul_comm] using ha
  exact hw_ne (funext fun b ↦ Fintype.linearIndependent_iff.mp hM₂_lin w hrel b)

/-- **Lemma 6.11 (`lem:epsilon-si-hessian`, `main.tex:2033-2077`)**: over any field $F$ of
characteristic zero, for every $n \ge 2$ and $\varepsilon \neq 0$, there exists a nonzero
$(n - 1) \times (n - 1)$ minor $M$ of $\mathsf{H}_{X|Y}(\mathsf{SI}_{n,\varepsilon})$ such that
$\mathsf{SI}_{n,\varepsilon} \nmid M$. -/
theorem exists_minor_mixedHessianPoly_epsSiPoly_not_dvd {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hn : 2 ≤ n) {ε : F} (hε : ε ≠ 0) :
    ∃ rowIdx colIdx : Fin (n - 1) → Fin n,
      ((mixedHessianPoly (epsSiPoly F n ε)).submatrix rowIdx colIdx).det ≠ 0 ∧
      ¬ (epsSiPoly F n ε ∣
          ((mixedHessianPoly (epsSiPoly F n ε)).submatrix rowIdx colIdx).det) := by
  let R := MvPolynomial (Fin n ⊕ Fin n) F
  let K := FractionRing R
  rw [mixedHessianPoly_epsSiPoly]
  -- Logarithmic derivative decomposition in `K`:
  -- `mixedHessianPolyOverRat (siPoly F n) = S • (genericSqCauchyMatrix F n - vecMulVec u v)`.
  let xK : Fin n → K := fun i ↦ algebraMap R K (MvPolynomial.X (Sum.inl i))
  let yK : Fin n → K := fun j ↦ algebraMap R K (MvPolynomial.X (Sum.inr j))
  have hdiff_ne (i j : Fin n) : xK i - yK j ≠ 0 := by
    dsimp [xK, yK]
    rw [← map_sub]
    intro h0
    exact (X_inl_sub_X_inr_spec (F := F) i j).1
      (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  let S_K : K := algebraMap R K (siPoly F n)
  have hS_ne : S_K ≠ 0 :=
    fun h0 ↦ (siPoly_ne_zero_and_totalDegree (F := F) n).1
      (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  -- General product-derivative over a Finset in `K`: if every `f a ≠ 0`, then
  -- `D (∏ a ∈ s, f a) = (∏ a ∈ s, f a) * ∑ a ∈ s, D (f a) / f a`.
  have hlog_der (D : Derivation F K K) {ι : Type} (s : Finset ι) (f : ι → K)
      (hf : ∀ a ∈ s, f a ≠ 0) :
      D (∏ a ∈ s, f a) = (∏ a ∈ s, f a) * ∑ a ∈ s, D (f a) / f a := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, smul_eq_mul,
        smul_eq_mul, ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))]
      have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
      field_simp [hfa]
      ring
  have hS_prod : S_K = ∏ a : Fin n, ∏ b : Fin n, (xK a - yK b) :=
    algebraMap_siPoly
  let uVec : Fin n → K := fun i ↦ ∑ b : Fin n, (xK i - yK b)⁻¹
  let vVec : Fin n → K := fun j ↦ ∑ a : Fin n, (xK a - yK j)⁻¹
  have hgradY_K (j : Fin n) :
      algebraMap R K (MvPolynomial.pderiv (Sum.inr j) (siPoly F n)) = -S_K * vVec j := by
    rw [← ratPderiv_algebraMap]
    change ratPderiv (Sum.inr j) S_K = -S_K * vVec j
    rw [hS_prod, Finset.prod_comm]
    have hcol_ne (b : Fin n) : (∏ a : Fin n, (xK a - yK b)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ ↦ hdiff_ne a b
    rw [hlog_der (ratPderiv (Sum.inr j)) Finset.univ
      (fun b : Fin n ↦ ∏ a : Fin n, (xK a - yK b)) (fun b _ ↦ hcol_ne b)]
    rw [Finset.prod_comm, ← hS_prod, Finset.sum_eq_single j]
    · rw [hlog_der (ratPderiv (Sum.inr j)) Finset.univ
        (fun a : Fin n ↦ xK a - yK j) (fun a _ ↦ hdiff_ne a j)]
      rw [mul_div_cancel_left₀ _ (hcol_ne j)]
      have hder_term (a : Fin n) :
          ratPderiv (Sum.inr j) (xK a - yK j) / (xK a - yK j) = -(xK a - yK j)⁻¹ := by
        dsimp [xK, yK]
        rw [← map_sub, ratPderiv_algebraMap, map_sub, MvPolynomial.pderiv_X,
          MvPolynomial.pderiv_X]
        simp [div_eq_mul_inv]
      simp_rw [hder_term, Finset.sum_neg_distrib]
      dsimp [vVec]; ring
    · intro b _ hbj
      have hder0 : ratPderiv (Sum.inr j) (∏ a : Fin n, (xK a - yK b)) = 0 := by
        rw [hlog_der (ratPderiv (Sum.inr j)) Finset.univ
          (fun a : Fin n ↦ xK a - yK b) (fun a _ ↦ hdiff_ne a b)]
        suffices (∑ a : Fin n, ratPderiv (Sum.inr j) (xK a - yK b) / (xK a - yK b)) = 0 by
          rw [this, mul_zero]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        dsimp [xK, yK]
        rw [← map_sub, ratPderiv_algebraMap, map_sub, MvPolynomial.pderiv_X,
          MvPolynomial.pderiv_X]
        simp [Ne.symm hbj]
      rw [hder0, zero_div]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  have hgradX_K (i : Fin n) :
      ratPderiv (Sum.inl i) S_K = S_K * uVec i := by
    rw [hS_prod]
    have hrow_ne (a : Fin n) : (∏ b : Fin n, (xK a - yK b)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b _ ↦ hdiff_ne a b
    rw [hlog_der (ratPderiv (Sum.inl i)) Finset.univ
      (fun a : Fin n ↦ ∏ b : Fin n, (xK a - yK b)) (fun a _ ↦ hrow_ne a)]
    rw [← hS_prod, Finset.sum_eq_single i]
    · rw [hlog_der (ratPderiv (Sum.inl i)) Finset.univ
        (fun b : Fin n ↦ xK i - yK b) (fun b _ ↦ hdiff_ne i b),
        mul_div_cancel_left₀ _ (hrow_ne i)]
      have hder_term (b : Fin n) :
          ratPderiv (Sum.inl i) (xK i - yK b) / (xK i - yK b) = (xK i - yK b)⁻¹ := by
        dsimp [xK, yK]
        rw [← map_sub, ratPderiv_algebraMap, map_sub, MvPolynomial.pderiv_X,
          MvPolynomial.pderiv_X]
        simp [div_eq_mul_inv]
      simp_rw [hder_term]
      rfl
    · intro a _ hai
      have hder0 : ratPderiv (Sum.inl i) (∏ b : Fin n, (xK a - yK b)) = 0 := by
        rw [hlog_der (ratPderiv (Sum.inl i)) Finset.univ
          (fun b : Fin n ↦ xK a - yK b) (fun b _ ↦ hdiff_ne a b)]
        suffices (∑ b : Fin n, ratPderiv (Sum.inl i) (xK a - yK b) / (xK a - yK b)) = 0 by
          rw [this, mul_zero]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        dsimp [xK, yK]
        rw [← map_sub, ratPderiv_algebraMap, map_sub, MvPolynomial.pderiv_X,
          MvPolynomial.pderiv_X]
        simp [Ne.symm hai]
      rw [hder0, zero_div]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hhess_K :
      mixedHessianPolyOverRat (siPoly F n) =
        S_K • (PaperLib.Matrix.genericSqCauchyMatrix F n - _root_.Matrix.vecMulVec uVec vVec) := by
    refine _root_.Matrix.ext fun i j ↦ ?_
    rw [mixedHessianPolyOverRat_apply, mixedHessianPoly_apply,
      ← ratPderiv_algebraMap (Sum.inl i)]
    change ratPderiv (Sum.inl i) (algebraMap R K (MvPolynomial.pderiv (Sum.inr j) (siPoly F n))) = _
    rw [hgradY_K j, neg_mul, map_neg, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hgradX_K i]
    simp only [_root_.Matrix.smul_apply, smul_eq_mul, _root_.Matrix.sub_apply,
      _root_.Matrix.vecMulVec_apply]
    -- Compute `ratPderiv (Sum.inl i) (vVec j) = -((xK i - yK j) ^ 2)⁻¹`.
    have hv_der : ratPderiv (Sum.inl i) (vVec j) = -((xK i - yK j) ^ 2)⁻¹ := by
      dsimp [vVec]
      rw [map_sum, Finset.sum_eq_single i]
      · have hmul1 : (xK i - yK j) * (xK i - yK j)⁻¹ = 1 := mul_inv_cancel₀ (hdiff_ne i j)
        have hd := congrArg (ratPderiv (Sum.inl i)) hmul1
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at hd
        have hx_der : ratPderiv (Sum.inl i) (xK i - yK j) = 1 := by
          dsimp [xK, yK]
          rw [← map_sub, ratPderiv_algebraMap, map_sub, MvPolynomial.pderiv_X,
            MvPolynomial.pderiv_X]
          simp
        rw [hx_der] at hd
        have hnz := hdiff_ne i j
        field_simp [hnz] at hd ⊢
        linear_combination hd
      · intro a _ hai
        have hmul1 : (xK a - yK j) * (xK a - yK j)⁻¹ = 1 := mul_inv_cancel₀ (hdiff_ne a j)
        have hd := congrArg (ratPderiv (Sum.inl i)) hmul1
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at hd
        have hx_der : ratPderiv (Sum.inl i) (xK a - yK j) = 0 := by
          dsimp [xK, yK]
          rw [← map_sub, ratPderiv_algebraMap, map_sub, MvPolynomial.pderiv_X,
            MvPolynomial.pderiv_X]
          simp [Ne.symm hai]
        rw [hx_der, mul_zero, add_zero] at hd
        exact (mul_eq_zero.mp hd).resolve_left (hdiff_ne a j)
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hv_der]
    have hsqC : PaperLib.Matrix.genericSqCauchyMatrix F n i j = ((xK i - yK j) ^ 2)⁻¹ :=
      PaperLib.Matrix.genericSqCauchyMatrix_apply F n i j
    rw [hsqC]
    ring
  -- By Proposition 6.10, `genericSqCauchyMatrix F n` has rank `n`, so `mixedHessianPolyOverRat`
  -- has rank `≥ n - 1`!
  have hrank_ge : n - 1 ≤ (mixedHessianPolyOverRat (siPoly F n)).rank := by
    let C2 := PaperLib.Matrix.genericSqCauchyMatrix F n
    let UV := _root_.Matrix.vecMulVec uVec vVec
    have hC2_rank : C2.rank = n := PaperLib.Matrix.rank_genericSqCauchyMatrix F n
    have hUV_rank : UV.rank ≤ 1 := _root_.Matrix.rank_vecMulVec_le uVec vVec
    have hdiff_rank : n - 1 ≤ (C2 - UV).rank := by
      have hadd : C2 = (C2 - UV) + UV := by simp
      have hle : ((C2 - UV) + UV).rank ≤ (C2 - UV).rank + UV.rank := by
        rw [_root_.Matrix.rank, _root_.Matrix.rank, _root_.Matrix.rank,
          _root_.Matrix.mulVecLin_add]
        have h1 := Submodule.finrank_mono (LinearMap.range_add_le (C2 - UV).mulVecLin UV.mulVecLin)
        have h2 := Submodule.finrank_sup_add_finrank_inf_eq
          (LinearMap.range (C2 - UV).mulVecLin) (LinearMap.range UV.mulVecLin)
        dsimp only [K, R] at h1 h2 ⊢
        omega
      rw [← hadd, hC2_rank] at hle
      have := hUV_rank; omega
    rw [hhess_K, _root_.Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero hS_ne)]
    exact hdiff_rank
  obtain ⟨rowIdx, colIdx, hminor_K⟩ := exists_submatrix_det_ne_zero_of_le_rank hrank_ge
  let M_poly : R := ((mixedHessianPoly (siPoly F n)).submatrix rowIdx colIdx).det
  have hM_ne : M_poly ≠ 0 := by
    intro h0
    apply hminor_K
    have hmap : (mixedHessianPolyOverRat (siPoly F n)).submatrix rowIdx colIdx =
        (algebraMap R K).mapMatrix ((mixedHessianPoly (siPoly F n)).submatrix rowIdx colIdx) := by
      refine _root_.Matrix.ext fun a b ↦ ?_; simp; rfl
    rw [hmap, ← RingHom.map_det, show ((mixedHessianPoly _).submatrix _ _).det = M_poly from rfl,
      h0, map_zero]
  refine ⟨rowIdx, colIdx, hM_ne, ?_⟩
  -- Homogeneity scaling argument (`main.tex:2073-2076`): scaling all variables by `2` multiplies
  -- `siPoly F n` by `2^(n^2)`, every Hessian entry by `2^(n^2 - 2)`, and `M_poly` by
  -- `2^((n - 1)*(n^2 - 2))`!
  let scalePoly (c : F) : R →ₐ[F] R :=
    MvPolynomial.aeval fun w : Fin n ⊕ Fin n ↦ MvPolynomial.C c * MvPolynomial.X w
  have hscale_C (c a : F) : scalePoly c (MvPolynomial.C a) = MvPolynomial.C a :=
    AlgHom.commutes (scalePoly c) a
  have hscale_X (c : F) (w : Fin n ⊕ Fin n) :
      scalePoly c (MvPolynomial.X w) = MvPolynomial.C c * MvPolynomial.X w :=
    MvPolynomial.aeval_X _ w
  have hscale_pderiv (c : F) (w : Fin n ⊕ Fin n) (P : R) :
      MvPolynomial.C c * scalePoly c (MvPolynomial.pderiv w P) =
        MvPolynomial.pderiv w (scalePoly c P) := by
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.pderiv_C, map_zero, mul_zero, hscale_C, MvPolynomial.pderiv_C]
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
    | mul_X a v ha =>
      rw [Derivation.leibniz (MvPolynomial.pderiv w), map_mul (scalePoly c),
        Derivation.leibniz (MvPolynomial.pderiv w), hscale_X, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hscale_X, Derivation.leibniz,
        MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul, MvPolynomial.pderiv_X]
      by_cases hwv : v = w
      · subst hwv
        rw [Pi.single_eq_same, map_one, mul_one, mul_one, mul_add, ← mul_assoc,
          mul_comm (MvPolynomial.C c) (scalePoly c a), mul_assoc, ← ha]
        ring
      · rw [Pi.single_eq_of_ne hwv, map_zero, mul_zero, mul_zero, mul_zero, zero_add, zero_add,
          ← ha]
        ring
  have hscale_si (c : F) : scalePoly c (siPoly F n) =
    MvPolynomial.C (c ^ (n ^ 2)) * siPoly F n := by
    dsimp [scalePoly]
    rw [aeval_siPoly]
    have hfac (i j : Fin n) :
        MvPolynomial.C c * MvPolynomial.X (Sum.inl i) -
          MvPolynomial.C c * MvPolynomial.X (Sum.inr j : Fin n ⊕ Fin n) =
        MvPolynomial.C c * (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr j)) := by ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← map_pow, ← pow_mul, ← sq]
    rfl
  have hscale_hess (c : F) (hc : c ≠ 0) (i j : Fin n) :
      scalePoly c (mixedHessianPoly (siPoly F n) i j) =
        MvPolynomial.C (c ^ (n ^ 2 - 2)) * mixedHessianPoly (siPoly F n) i j := by
    have h1 := hscale_pderiv c (Sum.inr j) (siPoly F n)
    rw [hscale_si c] at h1
    have hC_der :
        MvPolynomial.pderiv (Sum.inr j) (MvPolynomial.C (c ^ (n ^ 2)) * siPoly F n) =
          MvPolynomial.C (c ^ (n ^ 2)) * MvPolynomial.pderiv (Sum.inr j) (siPoly F n) := by
      rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul]
    rw [hC_der] at h1
    have hstep2 := hscale_pderiv c (Sum.inl i) (MvPolynomial.pderiv (Sum.inr j) (siPoly F n))
    have hmul_c := congrArg (MvPolynomial.pderiv (Sum.inl i)) h1
    have hc_pull (w : Fin n ⊕ Fin n) (a : F) (P : R) :
        MvPolynomial.pderiv w (MvPolynomial.C a * P) =
          MvPolynomial.C a * MvPolynomial.pderiv w P := by
      rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul]
    rw [hc_pull, hc_pull, ← hstep2] at hmul_c
    have hn2_ge2 : 2 ≤ n ^ 2 := by nlinarith
    have hpow_split : c ^ (n ^ 2) = c ^ 2 * c ^ (n ^ 2 - 2) := by
      rw [← pow_add, Nat.add_sub_of_le hn2_ge2]
    have hlhs_eq : MvPolynomial.C c * (MvPolynomial.C c *
        scalePoly c (mixedHessianPoly (siPoly F n) i j)) =
        MvPolynomial.C (c ^ 2) * scalePoly c (mixedHessianPoly (siPoly F n) i j) := by
      simp only [mixedHessianPoly_apply, map_pow]; ring
    have hrhs_eq : MvPolynomial.C (c ^ (n ^ 2)) *
        MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inr j) (siPoly F n)) =
        MvPolynomial.C (c ^ 2) *
          (MvPolynomial.C (c ^ (n ^ 2 - 2)) * mixedHessianPoly (siPoly F n) i j) := by
      rw [hpow_split, map_mul, mul_assoc]; rfl
    change MvPolynomial.C c *
      (MvPolynomial.C c * scalePoly c (mixedHessianPoly (siPoly F n) i j)) = _ at hmul_c
    rw [hlhs_eq, hrhs_eq] at hmul_c
    exact mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (pow_ne_zero 2 hc)) hmul_c
  have hscale_M (c : F) (hc : c ≠ 0) :
      scalePoly c M_poly = MvPolynomial.C (c ^ ((n - 1) * (n ^ 2 - 2))) * M_poly := by
    dsimp [M_poly]
    change (scalePoly c).toRingHom (((mixedHessianPoly (siPoly F n)).submatrix rowIdx colIdx).det)
      = _
    rw [RingHom.map_det]
    have hmat :
        (scalePoly c).toRingHom.mapMatrix
          ((mixedHessianPoly (siPoly F n)).submatrix rowIdx colIdx) =
        (MvPolynomial.C (c ^ (n ^ 2 - 2)) : R) •
          ((mixedHessianPoly (siPoly F n)).submatrix rowIdx colIdx) := by
      refine _root_.Matrix.ext fun a b ↦ ?_
      exact hscale_hess c hc (rowIdx a) (colIdx b)
    rw [hmat, _root_.Matrix.det_smul, Fintype.card_fin, ← map_pow, ← pow_mul, mul_comm (n ^ 2 - 2)]
  -- If `epsSiPoly F n ε ∣ M_poly`, then for every `k ≥ 1`, the distinct irreducibles
  -- `scalePoly ((k + 1 : ℕ) : F) (epsSiPoly F n ε)` ALL divide `M_poly`, contradicting degree!
  intro hdvd_eps
  let K_num : ℕ := M_poly.totalDegree + 2
  let irrFam (r : Fin K_num) : R :=
    scalePoly ((r.1 + 1 : ℕ) : F) (epsSiPoly F n ε)
  have hc_ne (r : Fin K_num) : ((r.1 + 1 : ℕ) : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  let hscale_equiv (r : Fin K_num) : R ≃ₐ[F] R :=
    AlgEquiv.ofAlgHom (scalePoly ((r.1 + 1 : ℕ) : F))
      (scalePoly (((r.1 + 1 : ℕ) : F)⁻¹))
      (MvPolynomial.algHom_ext fun w ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, hscale_X, map_mul, hscale_C, hscale_X,
          ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc_ne r), map_one, one_mul])
      (MvPolynomial.algHom_ext fun w ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, hscale_X, map_mul, hscale_C, hscale_X,
          ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc_ne r), map_one, one_mul])
  have hirr_r (r : Fin K_num) : Irreducible (irrFam r) := by
    change Irreducible ((hscale_equiv r).toMulEquiv (epsSiPoly F n ε))
    exact (MulEquiv.irreducible_iff (hscale_equiv r).toMulEquiv).mpr
      (irreducible_epsSiPoly (by omega) hε)
  have hdvd_r (r : Fin K_num) : irrFam r ∣ M_poly := by
    obtain ⟨Q, hQ⟩ := hdvd_eps
    have hsc := congrArg (scalePoly ((r.1 + 1 : ℕ) : F)) hQ
    rw [hscale_M _ (hc_ne r), map_mul] at hsc
    let d_exp := (n - 1) * (n ^ 2 - 2)
    have hinv : (MvPolynomial.C ((((r.1 + 1 : ℕ) : F) ^ d_exp)⁻¹) : R) *
        (MvPolynomial.C (((r.1 + 1 : ℕ) : F) ^ d_exp) : R) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ (hc_ne r)), map_one]
    refine ⟨MvPolynomial.C ((((r.1 + 1 : ℕ) : F) ^ d_exp)⁻¹) *
      scalePoly ((r.1 + 1 : ℕ) : F) Q, ?_⟩
    calc M_poly = MvPolynomial.C ((((r.1 + 1 : ℕ) : F) ^ d_exp)⁻¹) *
            (MvPolynomial.C (((r.1 + 1 : ℕ) : F) ^ d_exp) * M_poly) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = _ := by rw [hsc]; dsimp [irrFam]; ring
  have hnot_dvd_fam (r s : Fin K_num) (hrs : r ≠ s) : ¬ (irrFam r ∣ irrFam s) := by
    intro hdvd_rs
    let cr : F := ((r.1 + 1 : ℕ) : F)
    let cs : F := ((s.1 + 1 : ℕ) : F)
    have hform (t : Fin K_num) :
        irrFam t = MvPolynomial.C (((t.1 + 1 : ℕ) : F) ^ (n ^ 2)) * siPoly F n -
          MvPolynomial.C ε := by
      dsimp [irrFam]
      have heps : epsSiPoly F n ε = siPoly F n - MvPolynomial.C ε := by
        linear_combination epsSiPoly_add_C F n ε
      rw [heps, map_sub, hscale_si, hscale_C]
    have hcomb :
        irrFam r ∣
          (MvPolynomial.C (cr ^ (n ^ 2)) * irrFam s -
            MvPolynomial.C (cs ^ (n ^ 2)) * irrFam r) :=
      dvd_sub (dvd_mul_of_dvd_right hdvd_rs _) (dvd_mul_left _ _)
    have hconst_eq :
        MvPolynomial.C (cr ^ (n ^ 2)) * irrFam s - MvPolynomial.C (cs ^ (n ^ 2)) * irrFam r =
          MvPolynomial.C ((cs ^ (n ^ 2) - cr ^ (n ^ 2)) * ε) := by
      rw [hform r, hform s]
      simp only [map_sub, map_mul]
      dsimp only [cr, cs]
      ring
    rw [hconst_eq] at hcomb
    have hpow_ne : cs ^ (n ^ 2) - cr ^ (n ^ 2) ≠ 0 := by
      rw [sub_ne_zero]
      have hne_nat : s.1 + 1 ≠ r.1 + 1 := fun h ↦ hrs (Fin.ext (by omega)).symm
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · have hlt_p : (s.1 + 1) ^ (n ^ 2) < (r.1 + 1) ^ (n ^ 2) :=
          Nat.pow_lt_pow_left hlt (by positivity)
        intro heq
        have hcast : (((s.1 + 1) ^ (n ^ 2) : ℕ) : F) = (((r.1 + 1) ^ (n ^ 2) : ℕ) : F) := by
          simpa [cr, cs] using heq
        exact hlt_p.ne (Nat.cast_injective hcast)
      · have hgt_p : (r.1 + 1) ^ (n ^ 2) < (s.1 + 1) ^ (n ^ 2) :=
          Nat.pow_lt_pow_left hgt (by positivity)
        intro heq
        have hcast : (((s.1 + 1) ^ (n ^ 2) : ℕ) : F) = (((r.1 + 1) ^ (n ^ 2) : ℕ) : F) := by
          simpa [cr, cs] using heq
        exact hgt_p.ne' (Nat.cast_injective hcast)
    have hunit_c : IsUnit (MvPolynomial.C ((cs ^ (n ^ 2) - cr ^ (n ^ 2)) * ε) : R) :=
      (IsUnit.mk0 _ (mul_ne_zero hpow_ne hε)).map MvPolynomial.C
    exact (hirr_r r).not_isUnit (isUnit_of_dvd_unit hcomb hunit_c)
  -- Product of all `K_num` distinct irreducibles divides `M_poly`, so `K_num ≤ M_poly.totalDegree`!
  have hprod_dvd :
      ∀ S_idx : Finset (Fin K_num), (∏ r ∈ S_idx, irrFam r) ∣ M_poly ∧
        S_idx.card ≤ (∏ r ∈ S_idx, irrFam r).totalDegree := by
    classical
    intro S_idx
    induction S_idx using Finset.induction_on with
    | empty => simp
    | insert r S_idx hr ih =>
      rw [Finset.prod_insert hr, Finset.card_insert_of_notMem hr]
      obtain ⟨Q_s, hMQ⟩ := ih.1
      have hp_r : Prime (irrFam r) := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hirr_r r)
      have hdr := hdvd_r r
      rw [hMQ] at hdr
      have hdvd_Qs : irrFam r ∣ Q_s := by
        rcases hp_r.dvd_or_dvd hdr with hd_prod | hd_q
        · obtain ⟨s, hs_mem, hrs_dvd⟩ := (Prime.dvd_finsetProd_iff hp_r _).mp hd_prod
          exact absurd hrs_dvd (hnot_dvd_fam r s (fun heq ↦ hr (heq ▸ hs_mem)))
        · exact hd_q
      have hprod_s_ne : (∏ s ∈ S_idx, irrFam s) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun s _ ↦ (hirr_r s).ne_zero
      have hdeg_r : 1 ≤ (irrFam r).totalDegree := by
        by_contra h0
        have hd0 : (irrFam r).totalDegree = 0 := by omega
        have hc0_ne : (irrFam r).coeff 0 ≠ 0 := fun hz ↦ (hirr_r r).ne_zero
          (by rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0, hz, map_zero])
        exact (hirr_r r).not_isUnit (isUnit_mvPoly_iff_eq_C.mpr ⟨hd0, hc0_ne⟩)
      refine ⟨mul_comm (irrFam r) (∏ s ∈ S_idx, irrFam s) ▸
        (hMQ ▸ mul_dvd_mul_left _ hdvd_Qs), ?_⟩
      rw [totalDegree_mul_eq (hirr_r r).ne_zero hprod_s_ne]
      linarith [ih.2, hdeg_r]
  obtain ⟨⟨Q_all, hM_all⟩, hdeg_all⟩ := hprod_dvd Finset.univ
  have hQ_ne : Q_all ≠ 0 := right_ne_zero_of_mul (hM_all ▸ hM_ne)
  have hprod_ne : (∏ r : Fin K_num, irrFam r) ≠ 0 := left_ne_zero_of_mul (hM_all ▸ hM_ne)
  have hM_deg := totalDegree_mul_eq hprod_ne hQ_ne
  rw [← hM_all] at hM_deg
  simp only [Finset.card_univ, Fintype.card_fin] at hdeg_all
  dsimp [K_num] at hdeg_all
  linarith [hM_deg, hdeg_all]

/-- Euler's homogeneous polynomial identity for $\mathsf{SI}_n$:
$\sum_v Z_v \frac{\partial \mathsf{SI}_n}{\partial Z_v} = n^2 \mathsf{SI}_n$
(`main.tex:2103-2108`). -/
private theorem euler_identity_siPoly {F : Type*} [CommRing F] (n : ℕ) :
    ∑ w : Fin n ⊕ Fin n,
      MvPolynomial.X w * MvPolynomial.pderiv w (siPoly F n) =
    ((n ^ 2 : ℕ) : MvPolynomial (Fin n ⊕ Fin n) F) * siPoly F n := by
  let R := MvPolynomial (Fin n ⊕ Fin n) F
  let E : Derivation F R R :=
    ∑ w : Fin n ⊕ Fin n, (MvPolynomial.X w : R) • MvPolynomial.pderiv (R := F) w
  have hE_apply (P : R) :
      E P = ∑ w : Fin n ⊕ Fin n, MvPolynomial.X w * MvPolynomial.pderiv w P := by
    simp [E]
  rw [← hE_apply]
  have hlin (i j : Fin n) :
      E (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr j)) =
        MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr j) := by
    rw [hE_apply]
    simp only [map_sub, MvPolynomial.pderiv_X, Pi.single_apply, mul_sub, mul_ite, mul_one,
      mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hprod :
      ∀ s : Finset (Fin n × Fin n),
        E (∏ ab ∈ s, (MvPolynomial.X (Sum.inl ab.1) - MvPolynomial.X (Sum.inr ab.2))) =
          (s.card : R) *
            ∏ ab ∈ s, (MvPolynomial.X (Sum.inl ab.1) - MvPolynomial.X (Sum.inr ab.2)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert ab s hab ih =>
      rw [Finset.prod_insert hab, Finset.card_insert_of_notMem hab, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, hlin ab.1 ab.2, ih, Nat.cast_add, Nat.cast_one]
      ring
  rw [siPoly_eq_prod_univ, hprod Finset.univ]
  simp [sq]

/-- Nonvanishing gradient $\nabla \mathsf{SI}_{n,\varepsilon}(z) \neq 0$ at every point
$z \in V(\mathsf{SI}_{n,\varepsilon})$ for $n \ge 1$ and $\varepsilon \neq 0$
(`main.tex:2109-2110`). -/
private theorem exists_pderiv_epsSiPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : ε ≠ 0)
    {z : (Fin n → ℝ) × (Fin n → ℝ)} (hz : z ∈ zeroSetXY (epsSiPoly ℝ n ε)) :
    ∃ w : Fin n ⊕ Fin n, evalXY (MvPolynomial.pderiv w (epsSiPoly ℝ n ε)) z ≠ 0 := by
  by_contra hall0
  push Not at hall0
  have hsi_z : evalXY (siPoly ℝ n) z = ε := by
    have hz0 : evalXY (epsSiPoly ℝ n ε) z = 0 := hz
    have heps : epsSiPoly ℝ n ε = siPoly ℝ n - MvPolynomial.C ε := by
      linear_combination epsSiPoly_add_C ℝ n ε
    rw [heps, evalXY_sub, evalXY_C, sub_eq_zero] at hz0
    exact hz0
  have heul := congrArg (fun P ↦ evalXY P z) (euler_identity_siPoly (F := ℝ) n)
  simp only [evalXY_sum, evalXY_mul, evalXY_natCast, hsi_z] at heul
  have hlhs0 :
      (∑ w : Fin n ⊕ Fin n,
        evalXY (MvPolynomial.X w) z * evalXY (MvPolynomial.pderiv w (siPoly ℝ n)) z) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hw0 := hall0 w
    rw [pderiv_epsSiPoly] at hw0
    rw [hw0, mul_zero]
  rw [hlhs0] at heul
  have hn2_ne : ((n ^ 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  exact mul_ne_zero hn2_ne hε heul.symm

/-- **Boundary Claim in Theorem 6.12 (`claim:border_inclusion`, `main.tex:2095-2116`)**: for
$n \ge 1$ and $\varepsilon > 0$,
$\partial S(\mathsf{SI}_{n,\varepsilon}) = V(\mathsf{SI}_{n,\varepsilon})$. -/
theorem euclideanBoundaryXY_thresholdSetXY_epsSiPoly {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    euclideanBoundaryXY (thresholdSetXY (epsSiPoly ℝ n ε)) =
      zeroSetXY (epsSiPoly ℝ n ε) := by
  ext z
  rw [euclideanBoundaryXY_eq_frontier, frontier, Set.mem_sdiff, Metric.mem_closure_iff,
    mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  have hcont : Continuous (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦
      evalXY (epsSiPoly ℝ n ε) w) :=
    continuous_evalXY (epsSiPoly ℝ n ε)
  refine ⟨fun ⟨hcl, hint⟩ ↦ ?_, fun hz0 ↦ ⟨fun r hr ↦ ?_, fun ⟨r, hr, hball⟩ ↦ ?_⟩⟩
  · change evalXY (epsSiPoly ℝ n ε) z = 0
    rcases lt_trichotomy (evalXY (epsSiPoly ℝ n ε) z) 0 with hlt | heq | hgt
    · obtain ⟨δ, hδ, hb⟩ :=
        Metric.mem_nhds_iff.mp ((isOpen_lt hcont continuous_const).mem_nhds hlt)
      exact absurd ⟨δ, hδ, fun w hw ↦ (hb hw).le⟩ hint
    · exact heq
    · obtain ⟨δ, hδ, hb⟩ :=
        Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const hcont).mem_nhds hgt)
      obtain ⟨w, hwS, hwu⟩ := hcl δ hδ
      have hwpos : 0 < evalXY (epsSiPoly ℝ n ε) w := hb (Metric.mem_ball'.mpr hwu)
      have hwle : evalXY (epsSiPoly ℝ n ε) w ≤ 0 := hwS
      linarith
  · exact ⟨z, show evalXY (epsSiPoly ℝ n ε) z ≤ 0 by
      rw [show evalXY (epsSiPoly ℝ n ε) z = 0 from hz0], by simp [hr]⟩
  · -- By Euler's identity, some partial derivative `w₀` is nonzero at `z`, so directional MVT
    -- along `w₀` yields `zPos ∈ ball z r` with `0 < evalXY (epsSiPoly ℝ n ε) zPos`!
    obtain ⟨w₀, hw₀⟩ := exists_pderiv_epsSiPoly_ne_zero hn hε.ne' hz0
    let γ (s : ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
      match w₀ with
      | Sum.inl i₀ => (Function.update z.1 i₀ (z.1 i₀ + s), z.2)
      | Sum.inr j₀ => (z.1, Function.update z.2 j₀ (z.2 j₀ + s))
    have hhasDeriv (s : ℝ) :
        HasDerivAt (fun s' ↦ evalXY (epsSiPoly ℝ n ε) (γ s'))
          (evalXY (MvPolynomial.pderiv w₀ (epsSiPoly ℝ n ε)) (γ s)) s := by
      rcases w₀ with i₀ | j₀
      · exact hasDerivAt_evalXY_update_fst (epsSiPoly ℝ n ε) z i₀ s
      · exact hasDerivAt_evalXY_update_snd (epsSiPoly ℝ n ε) z j₀ s
    have hcont_γ : Continuous γ := by
      rcases w₀ with i₀ | j₀
      · refine Continuous.prodMk (continuous_pi fun i ↦ ?_) continuous_const
        by_cases hi : i = i₀
        · subst hi
          have hfn : (fun s : ℝ ↦ Function.update z.1 i (z.1 i + s) i) =
              fun s ↦ z.1 i + s := by funext s; simp
          rw [hfn]; exact continuous_const.add continuous_id
        · have hfn : (fun s : ℝ ↦ Function.update z.1 i₀ (z.1 i₀ + s) i) =
              fun _ ↦ z.1 i := by funext s; simp [hi]
          rw [hfn]; exact continuous_const
      · refine Continuous.prodMk continuous_const (continuous_pi fun j ↦ ?_)
        by_cases hj : j = j₀
        · subst hj
          have hfn : (fun s : ℝ ↦ Function.update z.2 j (z.2 j + s) j) =
              fun s ↦ z.2 j + s := by funext s; simp
          rw [hfn]; exact continuous_const.add continuous_id
        · have hfn : (fun s : ℝ ↦ Function.update z.2 j₀ (z.2 j₀ + s) j) =
              fun _ ↦ z.2 j := by funext s; simp [hj]
          rw [hfn]; exact continuous_const
    have hcont_der : Continuous (fun s ↦
        evalXY (MvPolynomial.pderiv w₀ (epsSiPoly ℝ n ε)) (γ s)) :=
      (continuous_evalXY (MvPolynomial.pderiv w₀ (epsSiPoly ℝ n ε))).comp hcont_γ
    have hγ0_eq : γ 0 = z := by
      rcases w₀ with i₀ | j₀ <;> ext k <;> simp [γ]
    have hder0 : evalXY (MvPolynomial.pderiv w₀ (epsSiPoly ℝ n ε)) (γ 0) ≠ 0 := by
      rwa [hγ0_eq]
    obtain ⟨δ, hδ, hsign⟩ :
        ∃ δ : ℝ, 0 < δ ∧
          ((∀ s ∈ Metric.ball (0 : ℝ) δ,
              0 < evalXY (MvPolynomial.pderiv w₀ (epsSiPoly ℝ n ε)) (γ s)) ∨
           (∀ s ∈ Metric.ball (0 : ℝ) δ,
              evalXY (MvPolynomial.pderiv w₀ (epsSiPoly ℝ n ε)) (γ s) < 0)) := by
      rcases lt_or_gt_of_ne hder0 with hlt | hgt
      · obtain ⟨δ, hδ, hb⟩ :=
          Metric.mem_nhds_iff.mp ((isOpen_lt hcont_der continuous_const).mem_nhds hlt)
        exact ⟨δ, hδ, Or.inr hb⟩
      · obtain ⟨δ, hδ, hb⟩ :=
          Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const hcont_der).mem_nhds hgt)
        exact ⟨δ, hδ, Or.inl hb⟩
    let t : ℝ := min r δ / 2
    have ht_pos : 0 < t := half_pos (lt_min hr hδ)
    have ht_lt_r : t < r := (half_lt_self (lt_min hr hδ)).trans_le (min_le_left _ _)
    have ht_lt_δ : t < δ := (half_lt_self (lt_min hr hδ)).trans_le (min_le_right _ _)
    have hγ_in_ball {s : ℝ} (hs : |s| ≤ t) : γ s ∈ Metric.ball z r := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      rcases w₀ with i₀ | j₀
      · refine ⟨(dist_pi_lt_iff hr).mpr fun i ↦ ?_, by simp [γ, hr]⟩
        by_cases hi : i = i₀
        · subst hi
          simp only [γ, Function.update_self, Real.dist_eq, add_sub_cancel_left]
          linarith [ht_lt_r, hs]
        · simp [γ, hi, hr]
      · refine ⟨by simp [γ, hr], (dist_pi_lt_iff hr).mpr fun j ↦ ?_⟩
        by_cases hj : j = j₀
        · subst hj
          simp only [γ, Function.update_self, Real.dist_eq, add_sub_cancel_left]
          linarith [ht_lt_r, hs]
        · simp [γ, hj, hr]
    have hγ0_val : evalXY (epsSiPoly ℝ n ε) (γ 0) = 0 := by rw [hγ0_eq]; exact hz0
    rcases hsign with hpos_d | hneg_d
    · obtain ⟨c, hc_in, hmvt⟩ := exists_hasDerivAt_eq_slope
        (fun s ↦ evalXY (epsSiPoly ℝ n ε) (γ s))
        (fun s ↦ evalXY (MvPolynomial.pderiv w₀ (epsSiPoly ℝ n ε)) (γ s))
        ht_pos (fun s _ ↦ (hhasDeriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ hhasDeriv s)
      rw [hγ0_val, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hmvt
      have hc_ball : c ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc_in.1]
        exact hc_in.2.trans ht_lt_δ
      have hd_pos := hpos_d c hc_ball
      have hle0 : evalXY (epsSiPoly ℝ n ε) (γ t) ≤ 0 :=
        hball (hγ_in_ball (by rw [abs_of_pos ht_pos]))
      nlinarith
    · obtain ⟨c, hc_in, hmvt⟩ := exists_hasDerivAt_eq_slope
        (fun s ↦ evalXY (epsSiPoly ℝ n ε) (γ s))
        (fun s ↦ evalXY (MvPolynomial.pderiv w₀ (epsSiPoly ℝ n ε)) (γ s))
        (neg_lt_zero.mpr ht_pos) (fun s _ ↦ (hhasDeriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ hhasDeriv s)
      rw [hγ0_val, zero_sub, sub_neg_eq_add, zero_add, eq_div_iff ht_pos.ne'] at hmvt
      have hc_ball : c ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hc_in.2]
        linarith [hc_in.1]
      have hd_neg := hneg_d c hc_ball
      have hle0 : evalXY (epsSiPoly ℝ n ε) (γ (-t)) ≤ 0 :=
        hball (hγ_in_ball (by rw [abs_neg, abs_of_pos ht_pos]))
      nlinarith

/-- **Theorem 6.12 over $\mathbb{R}$ (`thm:epsilon-si-lower-bound`, `main.tex:2081-2090`)**: for
every $n \ge 2$ and $\varepsilon > 0$,
$\mathrm{PCC}_{\mathbb{R}}(S(\mathsf{SI}_{n,\varepsilon})) \ge 2(n - 3)$. -/
theorem pccReal_epsSiPoly_ge {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (2 * (n - 3) : ℕ∞) ≤ pccReal (thresholdSetXY (epsSiPoly ℝ n ε)) := by
  have hirr := irreducible_epsSiPoly_real hn hε.ne'
  obtain ⟨rowIdx, colIdx, _, hndvd⟩ :=
    exists_minor_mixedHessianPoly_epsSiPoly_not_dvd hn hε.ne'
  -- Construct `a ∈ [0, ε + 1]` with `a ^ (n ^ 2) = ε` by IVT (`main.tex:2118-2125`).
  have hex_root : ∃ a : ℝ, evalXY (epsSiPoly ℝ n ε) (fun _ ↦ a, fun _ ↦ 0) = 0 := by
    have hcont_pow : ContinuousOn (fun a : ℝ ↦ a ^ (n ^ 2)) (Set.Icc 0 (ε + 1)) :=
      (continuous_pow (n ^ 2)).continuousOn
    have h1_le : ε + 1 ≤ (ε + 1) ^ (n ^ 2) := by
      have hn2 : 1 ≤ n ^ 2 := Nat.pow_pos (by omega)
      calc ε + 1 = (ε + 1) ^ 1 := (pow_one _).symm
        _ ≤ (ε + 1) ^ (n ^ 2) := pow_le_pow_right₀ (by linarith) hn2
    have hmem_Icc : ε ∈ Set.Icc ((0 : ℝ) ^ (n ^ 2)) ((ε + 1) ^ (n ^ 2)) := by
      rw [zero_pow (by positivity)]
      exact ⟨hε.le, by linarith⟩
    obtain ⟨a, _, ha_pow⟩ := intermediate_value_Icc (by linarith) hcont_pow hmem_Icc
    refine ⟨a, ?_⟩
    simp only [evalXY_epsSiPoly, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, ← sq, ha_pow, sub_self]
  obtain ⟨a₀, ha₀⟩ := hex_root
  let u₀ : (Fin n → ℝ) × (Fin n → ℝ) := (fun _ ↦ a₀, fun _ ↦ 0)
  obtain ⟨w₀, hw₀⟩ := exists_pderiv_epsSiPoly_ne_zero (by omega) hε.ne' ha₀
  have hdim_V : semialgebraicDimXY (zeroSetXY (epsSiPoly ℝ n ε)) =
      ((2 * n - 1 : ℕ) : WithBot ℕ∞) := by
    let eIdx := sumFinEquivFin2n n
    let p : MvPolynomial (Fin (2 * n)) ℝ := MvPolynomial.renameEquiv ℝ eIdx (epsSiPoly ℝ n ε)
    have hp0 : p ≠ 0 := fun h0 ↦ hirr.ne_zero ((MvPolynomial.renameEquiv ℝ eIdx).injective
      (h0.trans (map_zero _).symm))
    have himg : xyEquivFin2n ℝ n '' zeroSetXY (epsSiPoly ℝ n ε) = zeroSet p :=
      image_xyEquivFin2n_zeroSetXY (epsSiPoly ℝ n ε)
    rw [semialgebraicDimXY_eq_of_image_eq himg]
    let x₀ : Fin (2 * n) → ℝ := xyEquivFin2n ℝ n u₀
    have hx₀_p : x₀ ∈ zeroSet p := by
      rw [← himg]; exact mem_image_of_mem _ ha₀
    have hgrad_ne : MvPolynomial.eval x₀ (gradPoly p (eIdx w₀)) ≠ 0 := by
      rw [eval_gradPoly]
      dsimp [p, x₀, eIdx]
      rw [pderiv_renameEquiv, eval_renameEquiv_sumFinEquivFin2n]
      exact hw₀
    exact semialgebraicDim_zeroSet_of_exists_grad_ne_zero hp0 hx₀_p hgrad_ne
  have hbnd := euclideanBoundaryXY_thresholdSetXY_epsSiPoly (n := n) (by omega) hε
  have hsub : (2 * ((n : ℕ∞) - 3) : ℕ∞) = 2 * (((n - 1 : ℕ) : ℕ∞) - 2) := by
    exact_mod_cast (show 2 * (n - 3) = 2 * (n - 1 - 2) by omega)
  rw [hsub]
  exact framework_real_mixed_hessian (r := n - 1) hirr
    (by rw [hbnd, inter_self, hdim_V]) rowIdx colIdx hndvd

/-- **Theorem 6.12 over $\mathbb{C}$ (`thm:epsilon-si-lower-bound`, `main.tex:2081-2090`)**: for
every $n \ge 2$ and $\varepsilon \in \mathbb{C} \setminus \{0\}$ (in particular $\varepsilon > 0$),
$\mathrm{PCC}_{\mathbb{C}}(V(\mathsf{SI}_{n,\varepsilon})) \ge 2(n - 3)$. -/
theorem pccComplex_epsSiPoly_ge {n : ℕ} (hn : 2 ≤ n) {ε : ℂ} (hε : ε ≠ 0) :
    (2 * (n - 3) : ℕ∞) ≤ pccComplex (zeroSetXY (epsSiPoly ℂ n ε)) := by
  have hirr := irreducible_epsSiPoly_complex hn hε
  obtain ⟨rowIdx, colIdx, _, hndvd⟩ :=
    exists_minor_mixedHessianPoly_epsSiPoly_not_dvd hn hε
  have hsub : (2 * ((n : ℕ∞) - 3) : ℕ∞) = 2 * (((n - 1 : ℕ) : ℕ∞) - 2) := by
    exact_mod_cast (show 2 * (n - 3) = 2 * (n - 1 - 2) by omega)
  rw [hsub]
  exact framework_complex_mixed_hessian (r := n - 1)
    (isConstructibleSetXY_zeroSetXY _) (complexAlgDimXY_zeroSetXY_of_irreducible hirr) hirr
    (subset_zariskiClosureXY _) rowIdx colIdx hndvd

/-- Deterministic corollaries of Theorem 6.12 (`main.tex:2089`). -/
theorem dccReal_epsSiPoly_ge {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (2 * (n - 3) : ℕ∞) ≤ dccReal (thresholdSetXY (epsSiPoly ℝ n ε)) :=
  (pccReal_epsSiPoly_ge hn hε).trans (pccReal_le_dccReal _)

theorem dccComplex_epsSiPoly_ge {n : ℕ} (hn : 2 ≤ n) {ε : ℂ} (hε : ε ≠ 0) :
    (2 * (n - 3) : ℕ∞) ≤ dccComplex (zeroSetXY (epsSiPoly ℂ n ε)) :=
  (pccComplex_epsSiPoly_ge hn hε).trans (pccField_le_dccField _)

end Papers.arxiv_2609_17082
