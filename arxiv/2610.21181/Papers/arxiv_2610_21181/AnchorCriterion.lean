module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thi Thuy Van, Kieu Phuong Chi,
   "Oka-Weil approximation theorem for polynomials with exponents in compact convex sets in
   $\mathbb R^n$", arXiv:2610.21181, https://arxiv.org/abs/2610.21181. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21181.Defs
public import Papers.arxiv_2610_21181.GoodLocus
public import Papers.arxiv_2610_21181.MonomialCharts
public import Papers.arxiv_2610_21181.ReinhardtAndExamples

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2610_21181.FiniteStages

/-!
# Torus Finite Stages and Anchor Coordinate Criterion

This module formalizes Corollary 5.3, Theorem 5.4,
and the anchor-criterion analysis of Example 4.4 from Section 5 of Duong Thi Thuy Van and Kieu
Phuong Chi, *Oka-Weil approximation theorem
for polynomials with exponents in compact convex sets in $\mathbb{R}^n$* (`arXiv:2610.21181`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_21181.adjoinFinset`,
  `Papers.arxiv_2610_21181.exists_pos_goodExponent_of_nonempty_interior`,
  `Papers.arxiv_2610_21181.isCompact_of_isClosed_coord_le`: finite-stage monomial algebras and
  corona coordinate bounds.
* `torus_corona_certificate_and_finite_stage`: Corollary 5.3, deriving a strictly positive good
  exponent corona certificate and
  finite-stage compactness on compact $S$-convex sets in $(\mathbb{C}^*)^n$ from
  `SigurdardottirTorusOkaWeilProp`.
* `Papers.arxiv_2610_21181.HasAnchorConditionA1`,
  `Papers.arxiv_2610_21181.HasAnchorConditionA2`,
  `Papers.arxiv_2610_21181.anchorAlgebra`,
  `Papers.arxiv_2610_21181.anchor_theorem_part_a`,
  `Papers.arxiv_2610_21181.anchor_theorem_part_a_of_hasAnchorConditionA1`,
  `Papers.arxiv_2610_21181.anchor_theorem_part_b`,
  `Papers.arxiv_2610_21181.hasOkaWeilProperty_of_anchor_part_a`,
  `Papers.arxiv_2610_21181.hasOkaWeilProperty_of_anchor_part_a_of_hasAnchorConditionA1`,
  `Papers.arxiv_2610_21181.hasOkaWeilProperty_of_anchor_part_b`: Theorem 5.4.
* `Papers.arxiv_2610_21181.not_hasAnchorConditionA2_certificateCone`,
  `Papers.arxiv_2610_21181.hasAnchorConditionA1_certificateCone`,
  `Papers.arxiv_2610_21181.notMem_zero_polynomialHull_proj_certificateK`,
  `Papers.arxiv_2610_21181.hasOkaWeilProperty_certificateK_via_anchor`: failure of `(A2)` on
  $\Gamma_0$ for $I = \{1, 2\}$ and alternative proof of Oka--Weil on $K_{r,s}$ via Theorem 5.4(a).

## Source correspondence

* Section 5: `torus_corona_certificate_and_finite_stage`.
* Section 5: `HasAnchorConditionA1`, `HasAnchorConditionA2`, `anchorAlgebra`,
  `anchor_theorem_part_a`, `anchor_theorem_part_a_of_hasAnchorConditionA1`,
  `anchor_theorem_part_b`, `hasOkaWeilProperty_of_anchor_part_a`,
  `hasOkaWeilProperty_of_anchor_part_a_of_hasAnchorConditionA1`,
  `hasOkaWeilProperty_of_anchor_part_b`.
* Section 5 post-`ex:pi` note (`Chi-Van_Oka-Weiltheorem.tex:1277-1283`):
  `not_hasAnchorConditionA2_certificateCone`, `hasAnchorConditionA1_certificateCone`,
  `notMem_zero_polynomialHull_proj_certificateK`, `hasOkaWeilProperty_certificateK_via_anchor`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Metric MvPolynomial Real Set Topology
open scoped Pointwise

namespace Papers.arxiv_2610_21181

/-! ### Finite-Stage Compactness Helpers and Corollary 5.3 -/

section TorusCorollary

variable {n : ℕ}

private lemma differentiable_eval (p : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ ↦ eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const c
  | add p q ihp ihq => simp only [map_add]; exact ihp.add ihq
  | mul_X p j ih =>
    simp only [map_mul, eval_X]; exact ih.mul (differentiable_pi.1 differentiable_id j)

/-- A closed set in `ℂᵐ` with uniform coordinate bound `‖z j‖ ≤ R` is compact. -/
lemma isCompact_of_isClosed_coord_le {m : ℕ} {S : Set (Fin m → ℂ)} (hcl : IsClosed S)
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ z ∈ S, ∀ j : Fin m, ‖z j‖ ≤ R) : IsCompact S :=
  Metric.isCompact_of_isClosed_isBounded hcl <|
    (Metric.isBounded_iff_subset_closedBall (0 : Fin m → ℂ)).2 ⟨R, fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]; exact hb z hz⟩

/-- Strict upper integer bound `x < ⌈x⌉₊ + 1`. -/
lemma ceil_add_one_gt (x : ℝ) : x < ((Nat.ceil x + 1 : ℕ) : ℝ) := by
  push_cast; linarith [Nat.le_ceil x]

/-- Monomial subalgebra generated by a finite set of exponent vectors `G`. -/
noncomputable def adjoinFinset (G : Finset (Fin n →₀ ℕ)) :
    Subalgebra ℂ (MvPolynomial (Fin n) ℂ) :=
  Algebra.adjoin ℂ (Set.range fun k : Fin G.card ↦ monomial (G.equivFin.symm k).1 (1 : ℂ))

/-- `adjoinFinset G` is a finitely generated monomial algebra. -/
lemma fgMonomialAlgebra_of_finset (G : Finset (Fin n →₀ ℕ)) :
    IsFGMonomialAlgebra (adjoinFinset G) := ⟨G.card, fun k ↦ (G.equivFin.symm k).1, rfl⟩

/-- Any monomial with exponent in `G` belongs to `adjoinFinset G`. -/
lemma monomial_mem_adjoin_finset {G : Finset (Fin n →₀ ℕ)} {α : Fin n →₀ ℕ}
    (hα : α ∈ G) : monomial α (1 : ℂ) ∈ adjoinFinset G := by
  rw [← show (G.equivFin.symm (G.equivFin ⟨α, hα⟩)).1 = α by simp]
  exact Algebra.subset_adjoin ⟨G.equivFin ⟨α, hα⟩, rfl⟩

private lemma adjoinFinset_mono {G₁ G₂ : Finset (Fin n →₀ ℕ)} (h : G₁ ⊆ G₂) :
    adjoinFinset G₁ ≤ adjoinFinset G₂ :=
  Algebra.adjoin_le fun _ ⟨k, hk⟩ ↦ hk ▸ monomial_mem_adjoin_finset (h (G₁.equivFin.symm k).2)

/-- Any polynomial whose support lies in `G` belongs to `adjoinFinset G`. -/
lemma poly_mem_adjoin_finset {G : Finset (Fin n →₀ ℕ)} {p : MvPolynomial (Fin n) ℂ}
    (hp : p.support ⊆ G) : p ∈ adjoinFinset G := by
  rw [p.as_sum]; refine Subalgebra.sum_mem _ fun α hα ↦ ?_
  rw [← mul_one (p.coeff α), ← C_mul_monomial]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (monomial_mem_adjoin_finset (hp hα))

/-- If every `α ∈ G` lies in `Γ`, then `adjoinFinset G ≤ polyCone Γ h0`. -/
lemma adjoin_finset_le_polyCone {Γ : ConvexCone ℝ (Fin n → ℝ)}
    {h0 : (0 : Fin n → ℝ) ∈ Γ} {G : Finset (Fin n →₀ ℕ)} (hG : ∀ α ∈ G, toRealVec α ∈ Γ) :
    adjoinFinset G ≤ polyCone Γ h0 :=
  Algebra.adjoin_le fun _ ⟨k, hk⟩ ↦ hk ▸ monomial_mem_polyCone (hG _ (G.equivFin.symm k).2) 1

/-- The `B`-hull of the empty set is compact. -/
lemma isCompact_algHull_empty (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) :
    IsCompact (algHull B (∅ : Set (Fin n → ℂ))) := by
  convert isCompact_empty (X := Fin n → ℂ); ext z
  simp only [mem_algHull_iff, mem_empty_iff_false, forall_false, implies_true,
    forall_true_left, iff_false, not_forall, not_le]; exact ⟨1, B.one_mem, 0, by simp⟩

/-- A `B`-hull with uniform coordinate bound `‖z j‖ ≤ R` is compact. -/
lemma isCompact_algHull_of_coord_le {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    {K : Set (Fin n → ℂ)} {R : ℝ} (hR : 0 ≤ R)
    (hbnd : ∀ z ∈ algHull B K, ∀ j : Fin n, ‖z j‖ ≤ R) : IsCompact (algHull B K) :=
  isCompact_of_isClosed_coord_le (isClosed_algHull B K) hR hbnd

/-- A continuous real function on a nonempty compact set `K` has a positive upper bound. -/
lemma exists_sup_bound_on_compact {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKne : K.Nonempty) (f : (Fin n → ℂ) → ℝ) (hf : Continuous f) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ K, f z ≤ M := by
  obtain ⟨z₀, _, hmax⟩ := hK.exists_isMaxOn hKne hf.continuousOn
  exact ⟨max 1 (f z₀ + 1), by positivity, fun _ hz ↦
    (hmax hz).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))⟩

/-- The preimage of a polynomially convex set under a `Γ`-admissible monomial map is
`𝒫^Γ`-convex. -/
lemma isAlgConvex_of_monomialMap_preimage {Γ : ConvexCone ℝ (Fin n → ℝ)}
    {h0 : (0 : Fin n → ℝ) ∈ Γ} {m : ℕ} {g : Fin m → (Fin n →₀ ℕ)}
    (hg : ∀ i : Fin m, toRealVec (g i) ∈ Γ) {P : Set (Fin m → ℂ)}
    (hP : TauCeti.IsPolynomiallyConvex P) {K : Set (Fin n → ℂ)}
    (hK : K = monomialMap g ⁻¹' P) : IsAlgConvex (polyCone Γ h0) K := by
  let B := Algebra.adjoin ℂ (Set.range fun i : Fin m ↦ monomial (g i) (1 : ℂ))
  have hB_le : B ≤ polyCone Γ h0 :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact monomial_mem_polyCone (hg i) 1)
  refine (subset_algHull _ _).antisymm' fun z hz ↦ ?_
  have hzB : z ∈ algHull B K := algHull_anti hB_le _ hz
  rw [algHull_eq_preimage_polynomialHull rfl, hK] at hzB; rw [hK]
  exact ((TauCeti.polynomialHull_mono (image_preimage_subset _ _)).trans
    (TauCeti.isPolynomiallyConvex_iff.mp hP)) hzB

private lemma corona_coord_bounds {m : ℕ} {β : Fin m →₀ ℕ} (hβ_pos : ∀ j, 0 < β j)
    {q : MvPolynomial (Fin m) ℂ} {ϑ Cq : ℝ} (hϑ : ϑ < 1) (hCq : 0 < Cq)
    {Cj : Fin m → ℝ} (hCj_pos : ∀ j, 0 < Cj j) :
    ∃ c_low M_up : ℝ, 0 < c_low ∧ 0 < M_up ∧
      ∀ w : Fin m → ℂ, ‖1 - eval w (monomial β (1 : ℂ)) * eval w q‖ ≤ ϑ →
        ‖eval w q‖ ≤ Cq →
        (∀ j, ‖eval w (monomial (β + Finsupp.single j 1) (1 : ℂ))‖ ≤ Cj j) →
        ∀ j, c_low ≤ ‖w j‖ ∧ ‖w j‖ ≤ M_up := by
  let δ : ℝ := (1 - ϑ) / Cq; have hδ : 0 < δ := div_pos (sub_pos.2 hϑ) hCq
  let M_up : ℝ := max 1 (∑ j : Fin m, Cj j / δ); have hM1 : 1 ≤ M_up := le_max_left _ _
  let P_prod (j : Fin m) : ℝ := ∏ l ∈ Finset.univ.erase j, M_up ^ (β l)
  have hP1 (j : Fin m) : 1 ≤ P_prod j := Finset.one_le_prod₀ fun _ _ ↦ one_le_pow₀ hM1
  let c_coord (j : Fin m) : ℝ := (δ / P_prod j) ^ ((1 : ℝ) / (β j : ℝ))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, M_up, zero_lt_one, by linarith, fun _ _ _ _ j ↦ j.elim0⟩
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne c_coord, M_up, (Finset.lt_inf'_iff hne).2 fun j _ ↦
      Real.rpow_pos_of_pos (div_pos hδ (by linarith [hP1 j])) _, by linarith,
      fun w h1F hqw hβjw ↦ ?_⟩
    have hβw : δ ≤ ‖eval w (monomial β (1 : ℂ))‖ := (div_le_iff₀ hCq).2 <| by
      have htri : (1 : ℝ) ≤ ‖1 - eval w (monomial β (1 : ℂ)) * eval w q‖ +
          ‖eval w (monomial β (1 : ℂ))‖ * ‖eval w q‖ := by
        simpa [sub_add_cancel, norm_one, norm_mul] using norm_add_le
          (1 - eval w (monomial β (1 : ℂ)) * eval w q) (eval w (monomial β (1 : ℂ)) * eval w q)
      nlinarith [norm_nonneg (eval w (monomial β (1 : ℂ)))]
    have hw_up (j : Fin m) : ‖w j‖ ≤ M_up := by
      have hbj := hβjw j
      rw [show monomial (β + Finsupp.single j 1) (1 : ℂ) = monomial β (1 : ℂ) * X j by
        rw [X, monomial_mul_monomial, mul_one], map_mul, eval_X, norm_mul] at hbj
      exact ((le_div_iff₀ hδ).2 (by nlinarith [norm_nonneg (w j)])).trans
        ((Finset.single_le_sum (fun l _ ↦ div_nonneg (hCj_pos l).le hδ.le)
          (Finset.mem_univ j)).trans (le_max_right 1 _))
    refine fun j ↦ ⟨(Finset.inf'_le c_coord (Finset.mem_univ j)).trans ?_, hw_up j⟩
    have hprod_eq : ‖eval w (monomial β (1 : ℂ))‖ =
        ‖w j‖ ^ (β j) * ∏ l ∈ Finset.univ.erase j, ‖w l‖ ^ (β l) := by
      rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; simp [norm_pow]
    have herase := Finset.prod_le_prod₀ (s := Finset.univ.erase j)
      (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
      fun l _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw_up l) (β l)
    have hpow_ge : δ / P_prod j ≤ ‖w j‖ ^ (β j) :=
      (div_le_iff₀ (by linarith [hP1 j])).2 (by nlinarith [pow_nonneg (norm_nonneg (w j)) (β j)])
    refine le_of_pow_le_pow_left₀ (hβ_pos j).ne' (norm_nonneg _) (hpow_ge.trans_eq' ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hδ.le (by linarith [hP1 j])),
      one_div_mul_cancel (Nat.cast_ne_zero.2 (hβ_pos j).ne'), Real.rpow_one]

/-- Positive lower and finite upper coordinate bounds along a pullback map `φ` derived from a
corona certificate `‖1 - z^β q‖ < 1` on `L`. -/
lemma corona_algHull_bounds {m : ℕ} {K : Set (Fin n → ℂ)} (hKne : K.Nonempty)
    {L : Set (Fin m → ℂ)} (hL : IsCompact L)
    {φ : (Fin n → ℂ) → (Fin m → ℂ)} (hφK : φ '' K ⊆ L)
    {β : Fin m →₀ ℕ} (hβ_pos : ∀ j, 0 < β j) {q : MvPolynomial (Fin m) ℂ}
    (hcert : ∀ w ∈ L, ‖1 - eval w (monomial β (1 : ℂ)) * eval w q‖ < 1)
    {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    {F_poly q_poly : MvPolynomial (Fin n) ℂ} (hF_mem : F_poly ∈ B) (hq_mem : q_poly ∈ B)
    (hF_eval : ∀ u, eval u F_poly = 1 - eval (φ u) (monomial β (1 : ℂ)) * eval (φ u) q)
    (hq_eval : ∀ u, eval u q_poly = eval (φ u) q)
    {p_step : Fin m → MvPolynomial (Fin n) ℂ} (hp_mem : ∀ j, p_step j ∈ B)
    (hp_eval : ∀ j u, eval u (p_step j) = eval (φ u) (monomial (β + Finsupp.single j 1) (1 : ℂ))) :
    ∃ c_low M_up : ℝ, 0 < c_low ∧ 0 < M_up ∧
      ∀ z ∈ algHull B K, ∀ j, c_low ≤ ‖φ z j‖ ∧ ‖φ z j‖ ≤ M_up := by
  obtain ⟨z₀, hz₀⟩ := hKne
  have hLne : L.Nonempty := ⟨φ z₀, hφK ⟨z₀, hz₀, rfl⟩⟩
  obtain ⟨w₀, hw₀, hmax⟩ := hL.exists_isMaxOn hLne
    (continuous_const.sub ((continuous_eval _).mul (continuous_eval _))).norm.continuousOn
  obtain ⟨Cq, hCq_pos, hCq⟩ :=
    exists_sup_bound_on_compact hL hLne (fun w ↦ ‖eval w q‖) (continuous_eval q).norm
  choose Cj hCj_pos hCj using fun j : Fin m ↦ exists_sup_bound_on_compact hL hLne
    (fun w ↦ ‖eval w (monomial (β + Finsupp.single j 1) (1 : ℂ))‖) (continuous_eval _).norm
  obtain ⟨c_low, M_up, hc_pos, hM_pos, hbnd⟩ :=
    corona_coord_bounds hβ_pos (hcert w₀ hw₀) hCq_pos hCj_pos
  refine ⟨c_low, M_up, hc_pos, hM_pos, fun z hz ↦ hbnd (φ z) ?_ ?_ fun j ↦ ?_⟩
  · have hb := (mem_algHull_iff.1 hz) F_poly hF_mem _ fun u hu ↦ by
      rw [hF_eval u]; exact hmax (hφK ⟨u, hu, rfl⟩)
    rwa [hF_eval z] at hb
  · have hb := (mem_algHull_iff.1 hz) q_poly hq_mem Cq fun u hu ↦ by
      rw [hq_eval u]; exact hCq (φ u) (hφK ⟨u, hu, rfl⟩)
    rwa [hq_eval z] at hb
  · have hb := (mem_algHull_iff.1 hz) (p_step j) (hp_mem j) (Cj j) fun u hu ↦ by
      rw [hp_eval j u]; exact hCj j (φ u) (hφK ⟨u, hu, rfl⟩)
    rwa [hp_eval j z] at hb

private lemma isCompact_algHull_of_corona_certificate {Γ : ConvexCone ℝ (Fin n → ℝ)}
    {h0 : (0 : Fin n → ℝ) ∈ Γ} {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    {β : Fin n →₀ ℕ} (hβ : β ∈ goodExponentsCone Γ h0) (hβ_pos : ∀ j, 0 < β j)
    {q : MvPolynomial (Fin n) ℂ} (hq : q ∈ polyCone Γ h0)
    (hcert : ∀ z ∈ K, ‖1 - eval z (monomial β (1 : ℂ)) * eval z q‖ < 1) :
    ∃ B₀ ≤ polyCone Γ h0, IsFGMonomialAlgebra B₀ ∧ IsCompact (algHull B₀ K) := by
  classical
  let G : Finset (Fin n →₀ ℕ) :=
    insert β (q.support ∪ Finset.univ.image fun j : Fin n ↦ β + Finsupp.single j 1)
  let B₀ := adjoinFinset G
  refine ⟨B₀, adjoin_finset_le_polyCone fun α hα ↦ ?_, fgMonomialAlgebra_of_finset G, ?_⟩
  · simp only [G, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hα
    rcases hα with rfl | hαq | ⟨j, rfl⟩
    · exact (mem_goodExponentsCone_iff.1 hβ).1
    · exact (mem_polyCone_iff.1 hq) α hαq
    · exact (mem_goodExponentsCone_iff.1 hβ).2 j
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact isCompact_algHull_empty _
    · have hq_mem : q ∈ B₀ := poly_mem_adjoin_finset fun α hα ↦ by simp [G, hα]
      obtain ⟨_, M_up, _, hM_pos, hbnd⟩ := corona_algHull_bounds hKne hK (Set.image_id K).subset
        hβ_pos hcert (B₀.sub_mem B₀.one_mem
          (B₀.mul_mem (monomial_mem_adjoin_finset (Finset.mem_insert_self _ _)) hq_mem))
        hq_mem (fun _ ↦ by simp [map_sub, map_mul]) (fun _ ↦ rfl)
        (fun _ ↦ monomial_mem_adjoin_finset (by simp [G])) (fun _ _ ↦ rfl)
      exact isCompact_algHull_of_coord_le hM_pos.le fun z hz j ↦ (hbnd z hz j).2

/-- An exponent cone with nonempty interior admits a strictly positive good exponent `β ∈ G_Γ`. -/
lemma exists_pos_goodExponent_of_nonempty_interior {Γ : ConvexCone ℝ (Fin n → ℝ)}
    (hΓ : IsExponentCone Γ) (hint : (interior (Γ : Set (Fin n → ℝ))).Nonempty) :
    ∃ β ∈ goodExponentsCone Γ hΓ.zero_mem, ∀ j : Fin n, 0 < β j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, mem_goodExponentsCone_iff.2 ⟨by simpa using hΓ.zero_mem, fun j ↦ j.elim0⟩,
      fun j ↦ j.elim0⟩
  · obtain ⟨x₀, hx₀⟩ := hint
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx₀)
    have hsnorm (j : Fin n) : ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l ↦ by by_cases hlj : l = j <;> simp [hlj]
    have hx₀_ge (j : Fin n) : ε / 2 ≤ x₀ j := by
      have hsub : x₀ - (ε / 2) • Pi.single j (1 : ℝ) ∈ (Γ : Set (Fin n → ℝ)) := hball <| by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (by positivity)]; nlinarith [hsnorm j]
      simpa using hΓ.subset_positiveOrthant hsub j
    let M : ℕ := Nat.ceil (2 / ε) + 1; have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    let γ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ Nat.floor ((M : ℝ) * x₀ j)
    have hγ_pos (j : Fin n) : 0 < γ j := by
      simp only [γ, Finsupp.equivFunOnFinite_symm_apply_apply, Nat.floor_pos]
      have h1 : (1 : ℝ) = (2 / ε) * (ε / 2) := by field_simp [hε.ne']
      nlinarith [hx₀_ge j, half_pos hε, ceil_add_one_gt (2 / ε)]
    have hγ_scale : (M : ℝ)⁻¹ • toRealVec γ ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro j; rw [Real.dist_eq, abs_sub_lt_iff]
      simp only [Pi.smul_apply, smul_eq_mul, toRealVec_apply, γ,
        Finsupp.equivFunOnFinite_symm_apply_apply]
      have hfl1 : (Nat.floor ((M : ℝ) * x₀ j) : ℝ) ≤ (M : ℝ) * x₀ j :=
        Nat.floor_le (mul_nonneg hM_pos.le (by linarith [hx₀_ge j]))
      have hfl2 := Nat.sub_one_lt_floor ((M : ℝ) * x₀ j)
      have hinv_lt : (M : ℝ)⁻¹ < ε / 2 := by
        rw [inv_lt_comm₀ hM_pos (half_pos hε), show (ε / 2)⁻¹ = 2 / ε by field_simp [hε.ne']]
        exact ceil_add_one_gt (2 / ε)
      refine ⟨?_, ?_⟩
      · have hmul : (M : ℝ)⁻¹ * (Nat.floor ((M : ℝ) * x₀ j) : ℝ) ≤ x₀ j := by
          nlinarith [inv_nonneg.2 hM_pos.le, inv_mul_cancel₀ hM_pos.ne']
        linarith
      · have hmul := mul_lt_mul_of_pos_left hfl2 (inv_pos.2 hM_pos)
        rw [mul_sub, inv_mul_cancel_left₀ hM_pos.ne', mul_one] at hmul
        linarith
    have hγ_mem : toRealVec γ ∈ Γ := by
      have h := Γ.smul_mem hM_pos (hball hγ_scale)
      rwa [smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul] at h
    let f : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := Homeomorph.smulOfNeZero (M : ℝ) hM_pos.ne'
    have hγ_int : toRealVec γ ∈ interior (Γ : Set (Fin n → ℝ)) :=
      mem_interior.2 ⟨f '' Metric.ball x₀ ε,
        by rintro _ ⟨y, hy, rfl⟩; exact Γ.smul_mem hM_pos (hball hy),
        f.isOpenMap _ Metric.isOpen_ball,
        ⟨(M : ℝ)⁻¹ • toRealVec γ, hγ_scale, by simp [f, Homeomorph.smulOfNeZero_apply, smul_smul]⟩⟩
    obtain ⟨η, hη, hγball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hγ_int)
    let K₀ : ℕ := Nat.ceil (2 / η) + 1; have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by positivity
    refine ⟨K₀ • γ, mem_goodExponentsCone_iff.2 ⟨?_, fun j ↦ ?_⟩,
      fun j ↦ Nat.mul_pos (Nat.succ_pos _) (hγ_pos j)⟩
    · rw [toRealVec_nsmul]; exact Γ.smul_mem hK₀_pos hγ_mem
    · have hinv : (K₀ : ℝ)⁻¹ < η / 2 := by
        rw [inv_lt_comm₀ hK₀_pos (half_pos hη), show (η / 2)⁻¹ = 2 / η by field_simp [hη.ne']]
        exact ceil_add_one_gt (2 / η)
      have hpt : toRealVec γ + (K₀ : ℝ)⁻¹ • Pi.single j (1 : ℝ) ∈ (Γ : Set (Fin n → ℝ)) :=
        hγball <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by positivity)]
          nlinarith [hsnorm j, inv_pos.2 hK₀_pos]
      have hs := Γ.smul_mem hK₀_pos hpt
      rwa [smul_add, smul_smul, mul_inv_cancel₀ hK₀_pos.ne', one_smul, ← toRealVec_nsmul,
        ← toRealVec_single_one, ← toRealVec_add] at hs

/-- **Corollary 5.3**: If `S ⊆ ℝ₊ⁿ` is compact convex with `0 ∈ S` and
`Γ_S = ℝ₊ S` has nonempty interior, and `K ⊆ (ℂ*)ⁿ` is compact and `S`-convex, then there exist
`β ∈ G_S` with all coordinates strictly positive and `q ∈ 𝒫^S` with `‖1 - z^β q‖_K < 1`, and
consequently `K̂^{ℬ₀}` is compact for some finitely generated monomial algebra `ℬ₀ ⊆ 𝒫^S`. -/
theorem torus_corona_certificate_and_finite_stage (hSig : SigurdardottirTorusOkaWeilProp)
    {S : Set (Fin n → ℝ)} (hScmp : IsCompact S) (hSconv : Convex ℝ S)
    (hS0 : (0 : Fin n → ℝ) ∈ S) (hSpos : S ⊆ positiveOrthant n)
    (hint : (interior (coneOfSet S : Set (Fin n → ℝ))).Nonempty)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hKtorus : K ⊆ {z : Fin n → ℂ | ∀ j, z j ≠ 0})
    (hKconv : IsAlgConvex (polyCone (coneOfSet S) (ConvexCone.subset_hull hS0)) K) :
    (∃ β ∈ goodExponentsCone (coneOfSet S) (ConvexCone.subset_hull hS0),
      (∀ j, 0 < β j) ∧
      ∃ q ∈ polyCone (coneOfSet S) (ConvexCone.subset_hull hS0),
        ∀ z ∈ K, ‖1 - eval z (monomial β (1 : ℂ)) * eval z q‖ < 1) ∧
    (∃ B₀ ≤ polyCone (coneOfSet S) (ConvexCone.subset_hull hS0),
      IsFGMonomialAlgebra B₀ ∧ IsCompact (algHull B₀ K)) := by
  let Γ := coneOfSet S; have h0 : (0 : Fin n → ℝ) ∈ Γ := ConvexCone.subset_hull hS0
  obtain ⟨β, hβ_good, hβ_pos⟩ :=
    exists_pos_goodExponent_of_nonempty_interior (isExponentCone_coneOfSet hS0 hSpos) hint
  obtain ⟨q, hq_mem, hcert⟩ : ∃ q ∈ polyCone Γ h0,
      ∀ z ∈ K, ‖1 - eval z (monomial β (1 : ℂ)) * eval z q‖ < 1 := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, (polyCone Γ h0).zero_mem, by simp⟩
    · let Ω : Set (Fin n → ℂ) := {z : Fin n → ℂ | ∀ j : Fin n, z j ≠ 0}
      have hΩ_open : IsOpen Ω := by
        rw [show Ω = ⋂ j : Fin n, {z : Fin n → ℂ | z j ≠ 0} by ext z; simp [Ω]]
        exact isOpen_iInter_of_finite fun j ↦ isOpen_ne_fun (continuous_apply j) continuous_const
      have hβ_ne (z : Fin n → ℂ) (hz : z ∈ Ω) : eval z (monomial β (1 : ℂ)) ≠ 0 := by
        rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        exact Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero _ (hz j)
      obtain ⟨Mβ, hMβ_pos, hMβ⟩ := exists_sup_bound_on_compact hK hKne
        (fun z ↦ ‖eval z (monomial β (1 : ℂ))‖) (continuous_eval _).norm
      obtain ⟨q, hq_mem, hq_app⟩ := hSig n S hScmp hSconv hS0 hSpos K hK hKtorus hKconv Ω
        (fun z ↦ (eval z (monomial β (1 : ℂ)))⁻¹) hΩ_open hKtorus
        (fun z hz ↦ ((differentiable_eval _).differentiableOn z hz).inv (hβ_ne z hz))
        (1 / (2 * Mβ)) (by positivity)
      refine ⟨q, hq_mem, fun z hzK ↦ ?_⟩
      calc ‖1 - eval z (monomial β (1 : ℂ)) * eval z q‖
          = ‖eval z (monomial β (1 : ℂ))‖ * ‖eval z q - (eval z (monomial β (1 : ℂ)))⁻¹‖ := by
              rw [← norm_mul, norm_sub_rev, mul_sub, mul_inv_cancel₀ (hβ_ne z (hKtorus hzK))]
        _ ≤ Mβ * (1 / (2 * Mβ)) :=
              mul_le_mul (hMβ z hzK) (hq_app z hzK).le (norm_nonneg _) hMβ_pos.le
        _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  exact ⟨⟨β, hβ_good, hβ_pos, q, hq_mem, hcert⟩,
    isCompact_algHull_of_corona_certificate hK hβ_good hβ_pos hq_mem hcert⟩

end TorusCorollary

/-! ### Anchor Conditions `(A1)`--`(A2)` and Theorem 5.4 -/

section AnchorTheorem

variable {n : ℕ}

/-- **Condition `(A1)` (`Section 5`)**: For a nonempty proper subset `I ⊂ {1, …, n}`, `e_i ∈ Γ`
for every `i ∈ I`, and for all `i ∈ I` and `k ∉ I` there exists an integer `m_{ik} ≥ 1` such
that `m_{ik} e_i + e_k ∈ Γ`. -/
def HasAnchorConditionA1 (Γ : ConvexCone ℝ (Fin n → ℝ)) (I : Set (Fin n)) : Prop :=
  (∀ i ∈ I, Pi.single i (1 : ℝ) ∈ Γ) ∧
  ∀ i ∈ I, ∀ k ∉ I, ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) • Pi.single i (1 : ℝ) + Pi.single k (1 : ℝ) ∈ Γ

/-- **Condition `(A2)` (`Section 5`)**: Every nonzero lattice point `α ∈ M_Γ \ {0}` satisfies
`α - δ e_i ∈ Γ` for some `i ∈ I` and some `δ > 0`. -/
def HasAnchorConditionA2 (Γ : ConvexCone ℝ (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ Γ)
    (I : Set (Fin n)) : Prop :=
  ∀ α ∈ coneMonoid Γ h0, α ≠ 0 →
    ∃ i ∈ I, ∃ δ : ℝ, 0 < δ ∧ toRealVec α - δ • Pi.single i (1 : ℝ) ∈ Γ

/-- The finitely generated monomial subalgebra `ℂ[z_i, z_i^{m_{ik}} z_k : i ∈ I, k ∉ I]`. -/
noncomputable def anchorAlgebra (I : Set (Fin n)) (m : Fin n → Fin n → ℕ) :
    Subalgebra ℂ (MvPolynomial (Fin n) ℂ) :=
  Algebra.adjoin ℂ
    ({p : MvPolynomial (Fin n) ℂ | ∃ i ∈ I, p = X i} ∪
     {p : MvPolynomial (Fin n) ℂ | ∃ i ∈ I, ∃ k ∉ I, p = X i ^ m i k * X k})

private lemma monomial_anchor_mix (i k : Fin n) (r : ℕ) :
    monomial (r • Finsupp.single i 1 + Finsupp.single k 1) (1 : ℂ) = X i ^ r * X k := by
  rw [X, X, monomial_pow, one_pow, monomial_mul_monomial, mul_one]

/-- `anchorAlgebra I m` is contained in `𝒫^Γ` whenever `(A1)` holds with exponents `m`. -/
theorem anchorAlgebra_le_polyCone {Γ : ConvexCone ℝ (Fin n → ℝ)} {h0 : (0 : Fin n → ℝ) ∈ Γ}
    {I : Set (Fin n)} (hI : ∀ i ∈ I, Pi.single i (1 : ℝ) ∈ Γ) {m : Fin n → Fin n → ℕ}
    (hm : ∀ i ∈ I, ∀ k ∉ I,
      1 ≤ m i k ∧ (m i k : ℝ) • Pi.single i (1 : ℝ) + Pi.single k (1 : ℝ) ∈ Γ) :
    anchorAlgebra I m ≤ polyCone Γ h0 := by
  refine Algebra.adjoin_le ?_
  rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, k, hk, rfl⟩)
  · rw [X]; exact monomial_mem_polyCone (by simpa using hI i hi) 1
  · rw [← monomial_anchor_mix]
    refine monomial_mem_polyCone ?_ 1
    rw [toRealVec_add, toRealVec_nsmul, toRealVec_single_one, toRealVec_single_one]
    exact (hm i hi k hk).2

private noncomputable def anchorGeneratorFinset (I : Set (Fin n)) (m : Fin n → Fin n → ℕ) :
    Finset (Fin n →₀ ℕ) := by
  classical
  exact (Finset.univ.filter (· ∈ I)).image (fun i ↦ Finsupp.single i 1) ∪
    ((Finset.univ.filter (· ∈ I)) ×ˢ (Finset.univ.filter (· ∉ I))).image
      fun p ↦ m p.1 p.2 • Finsupp.single p.1 1 + Finsupp.single p.2 1

private lemma anchorAlgebra_eq_adjoinFinset (I : Set (Fin n)) (m : Fin n → Fin n → ℕ) :
    anchorAlgebra I m = adjoinFinset (anchorGeneratorFinset I m) := by
  classical
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, k, hk, rfl⟩)
    · rw [X]; refine monomial_mem_adjoin_finset ?_
      simp only [anchorGeneratorFinset, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact Or.inl ⟨i, hi, rfl⟩
    · rw [← monomial_anchor_mix]; refine monomial_mem_adjoin_finset ?_
      simp only [anchorGeneratorFinset, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_product]
      exact Or.inr ⟨(i, k), ⟨hi, hk⟩, rfl⟩
  · rintro _ ⟨idx, rfl⟩
    have hmem := ((anchorGeneratorFinset I m).equivFin.symm idx).2
    simp only [anchorGeneratorFinset, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_product] at hmem
    rcases hmem with ⟨i, hi, heq⟩ | ⟨⟨i, k⟩, ⟨hi, hk⟩, heq⟩
    · have h_eq : ((anchorGeneratorFinset I m).equivFin.symm idx).1 = Finsupp.single i 1 :=
        heq.symm
      dsimp only
      rw [h_eq, ← X]
      exact Algebra.subset_adjoin (Or.inl ⟨i, hi, rfl⟩)
    · have h_eq : ((anchorGeneratorFinset I m).equivFin.symm idx).1 =
          m i k • Finsupp.single i 1 + Finsupp.single k 1 := heq.symm
      dsimp only
      rw [h_eq, monomial_anchor_mix]
      exact Algebra.subset_adjoin (Or.inr ⟨i, hi, k, hk, rfl⟩)

/-- `anchorAlgebra I m` is a finitely generated monomial algebra. -/
theorem isFGMonomialAlgebra_anchorAlgebra (I : Set (Fin n)) (m : Fin n → Fin n → ℕ) :
    IsFGMonomialAlgebra (anchorAlgebra I m) := by
  rw [anchorAlgebra_eq_adjoinFinset]; exact fgMonomialAlgebra_of_finset _

private lemma isCompact_algHull_of_anchor_lower_bound
    {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} {I : Set (Fin n)} {m : Fin n → Fin n → ℕ}
    (hBX : ∀ i ∈ I, X i ∈ B) (hBmix : ∀ i ∈ I, ∀ k ∉ I, X i ^ m i k * X k ∈ B)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hlow : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ algHull B K, ∃ i ∈ I, ε ≤ ‖z i‖) :
    IsCompact (algHull B K) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact isCompact_algHull_empty B
  · obtain ⟨ε, hε, hlow⟩ := hlow
    choose C₁ hC₁p hC₁ using fun i : Fin n ↦
      exists_sup_bound_on_compact hK hKne (fun w ↦ ‖w i‖) (by fun_prop)
    choose C₂ hC₂p hC₂ using fun p : Fin n × Fin n ↦
      exists_sup_bound_on_compact hK hKne (fun w ↦ ‖w p.1 ^ m p.1 p.2 * w p.2‖) (by fun_prop)
    have hnn (l : Fin n) : 0 ≤ ∑ i : Fin n, C₂ (i, l) / ε ^ m i l :=
      Finset.sum_nonneg fun i _ ↦ div_nonneg (hC₂p (i, l)).le (pow_nonneg hε.le _)
    let R : ℝ := ∑ l : Fin n, (C₁ l + ∑ i : Fin n, C₂ (i, l) / ε ^ m i l)
    have hR : 0 ≤ R := Finset.sum_nonneg fun l _ ↦ by linarith [hC₁p l, hnn l]
    refine isCompact_algHull_of_coord_le hR fun z hz j ↦
      (?_ : ‖z j‖ ≤ C₁ j + ∑ i : Fin n, C₂ (i, j) / ε ^ m i j).trans
        (Finset.single_le_sum (f := fun l ↦ C₁ l + ∑ i : Fin n, C₂ (i, l) / ε ^ m i l)
          (fun l _ ↦ by linarith [hC₁p l, hnn l]) (Finset.mem_univ j))
    by_cases hjI : j ∈ I
    · have hb := (mem_algHull_iff.1 hz) (X j) (hBX j hjI) (C₁ j) fun w hw ↦ by
        simpa using hC₁ j w hw
      simp only [eval_X] at hb; linarith [hnn j]
    · obtain ⟨i, hiI, hzi⟩ := hlow z hz
      have hb := (mem_algHull_iff.1 hz) (X i ^ m i j * X j) (hBmix i hiI j hjI)
        (C₂ (i, j)) fun w hw ↦ by simpa using hC₂ (i, j) w hw
      simp only [map_mul, map_pow, eval_X, norm_mul, norm_pow] at hb
      have hdiv : ‖z j‖ ≤ C₂ (i, j) / ε ^ m i j := (le_div_iff₀ (pow_pos hε _)).2 <| by
        nlinarith [pow_le_pow_left₀ hε.le hzi (m i j), norm_nonneg (z j)]
      linarith [hC₁p j, Finset.single_le_sum (f := fun l ↦ C₂ (l, j) / ε ^ m l j)
        (fun l _ ↦ div_nonneg (hC₂p (l, j)).le (pow_nonneg hε.le _)) (Finset.mem_univ i)]

/-- **Theorem 5.4(a)**: Under `(A1)` (generalized by dropping
`I.Nonempty`), if `0 ∉ \widehat{\pr_I(K)}`, then `K̂^ℬ` is compact for
`ℬ = ℂ[z_i, z_i^{m_{ik}} z_k : i ∈ I, k ∉ I]`. -/
theorem anchor_theorem_part_a {Γ : ConvexCone ℝ (Fin n → ℝ)} {h0 : (0 : Fin n → ℝ) ∈ Γ}
    {I : Set (Fin n)} (hI : ∀ i ∈ I, Pi.single i (1 : ℝ) ∈ Γ)
    {m : Fin n → Fin n → ℕ}
    (hm : ∀ i ∈ I, ∀ k ∉ I,
      1 ≤ m i k ∧ (m i k : ℝ) • Pi.single i (1 : ℝ) + Pi.single k (1 : ℝ) ∈ Γ)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hnot0 :
      (0 : I → ℂ) ∉ TauCeti.polynomialHull ((fun z : Fin n → ℂ ↦ fun i : I ↦ z i.1) '' K)) :
    anchorAlgebra I m ≤ polyCone Γ h0 ∧
      IsFGMonomialAlgebra (anchorAlgebra I m) ∧
      IsCompact (algHull (anchorAlgebra I m) K) := by
  classical
  let B := anchorAlgebra I m
  refine ⟨anchorAlgebra_le_polyCone hI hm, isFGMonomialAlgebra_anchorAlgebra I m, ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact isCompact_algHull_empty B
  · let prI : (Fin n → ℂ) → (I → ℂ) := fun z i ↦ z i.1
    obtain ⟨R, hR⟩ := (hK.image (by fun_prop : Continuous prI)).isBounded.subset_closedBall 0
    obtain ⟨z₀, hz₀⟩ := hKne
    obtain ⟨w₀, hw₀, hmin⟩ := ((isCompact_closedBall (0 : I → ℂ) R).of_isClosed_subset
      (TauCeti.isClosed_polynomialHull _) ((TauCeti.polynomialHull_mono hR).trans
        (TauCeti.isPolynomiallyConvex_iff.mp
          (TauCeti.isPolynomiallyConvex_closedBall 0 R)))).exists_isMinOn
      ⟨prI z₀, TauCeti.subset_polynomialHull _ ⟨z₀, hz₀, rfl⟩⟩ continuous_norm.continuousOn
    have hε : 0 < ‖w₀‖ := norm_pos_iff.2 fun h ↦ hnot0 (h ▸ hw₀)
    have hPB_all (Q : MvPolynomial I ℂ) : MvPolynomial.rename Subtype.val Q ∈ B := by
      induction Q using MvPolynomial.induction_on with
      | C a => simpa using B.algebraMap_mem a
      | add p q ihp ihq => simpa [map_add] using B.add_mem ihp ihq
      | mul_X p i ih =>
        simpa [map_mul, rename_X] using
          B.mul_mem ih (Algebra.subset_adjoin (Or.inl ⟨i.1, i.2, rfl⟩))
    refine isCompact_algHull_of_anchor_lower_bound
      (fun i hi ↦ Algebra.subset_adjoin (Or.inl ⟨i, hi, rfl⟩))
      (fun i hi k hk ↦ Algebra.subset_adjoin (Or.inr ⟨i, hi, k, hk, rfl⟩)) hK
      ⟨‖w₀‖, hε, fun z hz ↦ ?_⟩
    by_contra hno; push Not at hno
    refine absurd (hmin (TauCeti.mem_polynomialHull_iff.2 fun Q c hc ↦ ?_))
      (not_le_of_gt ((pi_norm_lt_iff hε).2 fun i ↦ hno i.1 i.2))
    rw [show eval (prI z) Q = eval z (MvPolynomial.rename Subtype.val Q) by
      simp [prI, eval_rename, Function.comp_def]]
    exact (mem_algHull_iff.1 hz) _ (hPB_all Q) c fun w hw ↦ by
      simpa [prI, eval_rename, Function.comp_def] using hc (prI w) ⟨w, hw, rfl⟩

/-- Existential formulation of **Theorem 5.4(a)** directly from `HasAnchorConditionA1 Γ I`
(generalized by dropping `I.Nonempty`). -/
theorem anchor_theorem_part_a_of_hasAnchorConditionA1 {Γ : ConvexCone ℝ (Fin n → ℝ)}
    {h0 : (0 : Fin n → ℝ) ∈ Γ} {I : Set (Fin n)}
    (hA1 : HasAnchorConditionA1 Γ I) {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hnot0 :
      (0 : I → ℂ) ∉ TauCeti.polynomialHull ((fun z : Fin n → ℂ ↦ fun i : I ↦ z i.1) '' K)) :
    ∃ B ≤ polyCone Γ h0, IsFGMonomialAlgebra B ∧ IsCompact (algHull B K) := by
  classical
  let m : Fin n → Fin n → ℕ := fun i k ↦
    if h : i ∈ I ∧ k ∉ I then Classical.choose (hA1.2 i h.1 k h.2) else 1
  exact ⟨anchorAlgebra I m, anchor_theorem_part_a hA1.1 (fun i hi k hk ↦ by
    rw [show m i k = Classical.choose (hA1.2 i hi k hk) from dite_eq_left ⟨hi, hk⟩]
    exact Classical.choose_spec (hA1.2 i hi k hk)) hK hnot0⟩

private lemma pos_coord_of_sub_smul_single {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {α : Fin n →₀ ℕ} {i : Fin n} {δ : ℝ} (hδ : 0 < δ)
    (hsub : toRealVec α - δ • Pi.single i (1 : ℝ) ∈ Γ) : 0 < α i := by
  have hpos := hΓ.subset_positiveOrthant hsub i
  simp only [Pi.sub_apply, toRealVec_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_eq_same, mul_one] at hpos
  exact Nat.cast_pos.1 (hδ.trans_le (sub_nonneg.1 hpos))

private lemma exists_nat_sub_single_of_sub_smul_single {Γ : ConvexCone ℝ (Fin n → ℝ)}
    (hΓ : IsExponentCone Γ) {α : Fin n →₀ ℕ} (hα : α ∈ coneMonoid Γ hΓ.zero_mem)
    {i : Fin n} {δ : ℝ} (hδ : 0 < δ) (hsub : toRealVec α - δ • Pi.single i (1 : ℝ) ∈ Γ) :
    ∃ (N : ℕ) (γ : Fin n →₀ ℕ),
      1 ≤ N ∧ γ ∈ coneMonoid Γ hΓ.zero_mem ∧ N • α = Finsupp.single i 1 + γ := by
  let N : ℕ := Nat.ceil (1 / δ) + 1; have hN_pos : 0 < N := Nat.succ_pos _
  have hinv_lt : (N : ℝ)⁻¹ < δ := by
    rw [inv_lt_comm₀ (Nat.cast_pos.2 hN_pos) hδ, ← one_div]; exact ceil_add_one_gt (1 / δ)
  let t : ℝ := (N : ℝ)⁻¹ / δ
  have hseg : toRealVec α - (N : ℝ)⁻¹ • Pi.single i (1 : ℝ) ∈ Γ := by
    rw [show toRealVec α - (N : ℝ)⁻¹ • Pi.single i (1 : ℝ) =
        (1 - t) • toRealVec α + t • (toRealVec α - δ • Pi.single i (1 : ℝ)) by
      ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
      field_simp [hδ.ne']; ring]
    exact Γ.add_mem (Γ.smul_mem (sub_pos.2 ((div_lt_one hδ).2 hinv_lt)) hα)
      (Γ.smul_mem (div_pos (inv_pos.2 (Nat.cast_pos.2 hN_pos)) hδ) hsub)
  have hN_sub : toRealVec (N • α) - Pi.single i (1 : ℝ) ∈ Γ := by
    have hs := Γ.smul_mem (Nat.cast_pos.2 hN_pos) hseg
    rwa [smul_sub, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN_pos.ne'),
      one_smul, ← toRealVec_nsmul] at hs
  have hαi_pos : 0 < α i := pos_coord_of_sub_smul_single hΓ hδ hsub
  let γ : Fin n →₀ ℕ := N • α - Finsupp.single i 1
  have hdecomp : N • α = Finsupp.single i 1 + γ := by
    ext j; by_cases hji : j = i
    · subst hji; have hge := Nat.mul_pos hN_pos hαi_pos; simp only [γ, Finsupp.add_apply,
        Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.smul_apply, smul_eq_mul] at *; omega
    · simp [γ, Finsupp.single_eq_of_ne hji]
  refine ⟨N, γ, hN_pos, ?_, hdecomp⟩
  rw [mem_coneMonoid_iff]
  rwa [eq_sub_of_add_eq' (by rw [hdecomp, toRealVec_add, toRealVec_single_one] :
    toRealVec (N • α) = Pi.single i (1 : ℝ) + toRealVec γ).symm]

private lemma zero_notMem_of_hasAnchorConditionA2 {Γ : ConvexCone ℝ (Fin n → ℝ)}
    (hΓ : IsExponentCone Γ) {I : Set (Fin n)} (hIuniv : I ≠ Set.univ)
    (hA2 : HasAnchorConditionA2 Γ hΓ.zero_mem I) {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K) : (0 : Fin n → ℂ) ∉ K := by
  intro h0K
  obtain ⟨k₀, _, hk₀I⟩ := Set.not_subset.1 fun hsub ↦
    hIuniv (Set.Subset.antisymm (Set.subset_univ I) hsub)
  have hline (t : ℝ) : Pi.single k₀ (t : ℂ) ∈ K := by
    rw [← hKconv, mem_algHull_iff]; intro p hp c hc
    have heval_eq : eval (Pi.single k₀ (t : ℂ)) p = eval (0 : Fin n → ℂ) p := by
      rw [p.as_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun α hα ↦ ?_
      by_cases hα0 : α = 0
      · subst hα0; simp
      · obtain ⟨i, hiI, δ, hδ, hsub⟩ := hA2 α ((mem_polyCone_iff.1 hp) α hα) hα0
        have hαi : 0 < α i := pos_coord_of_sub_smul_single hΓ hδ hsub
        rw [eval_monomial, eval_monomial,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
          Finset.prod_eq_zero (Finset.mem_univ i)
            (by rw [Pi.single_eq_of_ne (fun h ↦ hk₀I (by subst h; exact hiI)), zero_pow hαi.ne']),
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hαi.ne']), mul_zero]
    rw [heval_eq]; exact hc 0 h0K
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Fin n → ℂ)
  have hmem := hR (hline (|R| + 1)); rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hcoord := norm_le_pi_norm (Pi.single k₀ (((|R| + 1 : ℝ) : ℂ)) : Fin n → ℂ) k₀
  simp only [Pi.single_eq_same, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < |R| + 1)] at hcoord
  linarith [le_abs_self R]

/-- **Theorem 5.4(b)**: Under `(A1)` and `(A2)` (generalized by dropping
`I.Nonempty`), for every compact `Γ`-convex set `K ⊆ ℂⁿ`, there exists a finitely generated
monomial subalgebra `ℬ ⊆ 𝒫^Γ` such that `K̂^ℬ` is compact. -/
theorem anchor_theorem_part_b {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {I : Set (Fin n)} (hIuniv : I ≠ Set.univ)
    (hA1 : HasAnchorConditionA1 Γ I) (hA2 : HasAnchorConditionA2 Γ hΓ.zero_mem I)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K) :
    ∃ B ≤ polyCone Γ hΓ.zero_mem, IsFGMonomialAlgebra B ∧ IsCompact (algHull B K) := by
  classical
  let m : Fin n → Fin n → ℕ := fun i k ↦
    if h : i ∈ I ∧ k ∉ I then Classical.choose (hA1.2 i h.1 k h.2) else 1
  have hm (i : Fin n) (hi : i ∈ I) (k : Fin n) (hk : k ∉ I) :
      1 ≤ m i k ∧ (m i k : ℝ) • Pi.single i (1 : ℝ) + Pi.single k (1 : ℝ) ∈ Γ := by
    rw [show m i k = Classical.choose (hA1.2 i hi k hk) from dite_eq_left ⟨hi, hk⟩]
    exact Classical.choose_spec (hA1.2 i hi k hk)
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨anchorAlgebra I m, anchorAlgebra_le_polyCone hA1.1 hm,
      isFGMonomialAlgebra_anchorAlgebra I m, isCompact_algHull_empty _⟩
  · have hnot0H : (0 : Fin n → ℂ) ∉ algHull (polyCone Γ hΓ.zero_mem) K := by
      rw [hKconv]; exact zero_notMem_of_hasAnchorConditionA2 hΓ hIuniv hA2 hK hKconv
    simp only [mem_algHull_iff, not_forall, not_le] at hnot0H
    obtain ⟨p, hpΓ, c₀, hc₀_K, hc₀_lt⟩ := hnot0H
    let F : Finset (Fin n →₀ ℕ) := p.support.erase 0
    have h_ex : ∀ α ∈ F, ∃ iα Nα γα, iα ∈ I ∧ 1 ≤ Nα ∧
        γα ∈ coneMonoid Γ hΓ.zero_mem ∧ Nα • α = Finsupp.single iα 1 + γα := by
      intro α hα
      have hαm := (mem_polyCone_iff.1 hpΓ) α (Finset.mem_of_mem_erase hα)
      obtain ⟨iα, hiαI, _, hδα, hsub⟩ := hA2 α hαm (Finset.ne_of_mem_erase hα)
      obtain ⟨Nα, γα, hNα, hγα, hdec⟩ := exists_nat_sub_single_of_sub_smul_single hΓ hαm hδα hsub
      exact ⟨iα, Nα, γα, hiαI, hNα, hγα, hdec⟩
    choose iα Nα γα hiαI hNα_ge hγα_mem hdecomp using h_ex
    let G : Finset (Fin n →₀ ℕ) :=
      insert 0 (anchorGeneratorFinset I m ∪ (F ∪ F.attach.image fun α ↦ γα α.1 α.2))
    let B := adjoinFinset G
    have hanc_le : anchorAlgebra I m ≤ B := by
      rw [anchorAlgebra_eq_adjoinFinset]
      exact adjoinFinset_mono fun _ hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
    choose Mγ hMγ_pos hMγ using fun α : F ↦ exists_sup_bound_on_compact hK hKne
      (fun w ↦ ‖eval w (monomial (γα α.1 α.2) (1 : ℂ))‖) (continuous_eval _).norm
    let c : ℂ := eval (0 : Fin n → ℂ) p
    let S_den : ℝ := ∑ α : F, ‖p.coeff α.1‖ * (Mγ α) ^ ((1 : ℝ) / (Nα α.1 α.2 : ℝ))
    have hS_den : 0 ≤ S_den :=
      Finset.sum_nonneg fun α _ ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hMγ_pos α).le _)
    let η : ℝ := (‖c‖ - c₀) / (S_den + 1)
    have hη_pos : 0 < η := div_pos (sub_pos.2 hc₀_lt) (by linarith)
    let Nmax : ℕ := Finset.univ.sup (fun α : F ↦ Nα α.1 α.2) + 1
    let ε : ℝ := min 1 (η ^ Nmax)
    refine ⟨B, adjoin_finset_le_polyCone fun β hβ ↦ ?_, fgMonomialAlgebra_of_finset G,
      isCompact_algHull_of_anchor_lower_bound
        (fun i hi ↦ hanc_le (Algebra.subset_adjoin (Or.inl ⟨i, hi, rfl⟩)))
        (fun i hi k hk ↦ hanc_le (Algebra.subset_adjoin (Or.inr ⟨i, hi, k, hk, rfl⟩))) hK
        ⟨ε, lt_min zero_lt_one (pow_pos hη_pos Nmax), fun z hz ↦ ?_⟩⟩
    · simp only [G, anchorGeneratorFinset, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hβ
      rcases hβ with rfl | (⟨i, hi, rfl⟩ | ⟨⟨i, k⟩, ⟨hi, hk⟩, rfl⟩) | hβF | ⟨α, _, rfl⟩
      · simpa using hΓ.zero_mem
      · simpa using hA1.1 i hi
      · rw [toRealVec_add, toRealVec_nsmul, toRealVec_single_one, toRealVec_single_one]
        exact (hm i hi k hk).2
      · exact (mem_polyCone_iff.1 hpΓ) β (Finset.mem_of_mem_erase hβF)
      · exact hγα_mem α.1 α.2
    · by_contra hno; push Not at hno
      have hbound_α (α : F) :
          ‖eval z (monomial α.1 (1 : ℂ))‖ ≤ η * (Mγ α) ^ ((1 : ℝ) / (Nα α.1 α.2 : ℝ)) := by
        have hN_pos : 0 < Nα α.1 α.2 := Nat.lt_of_lt_of_le zero_lt_one (hNα_ge α.1 α.2)
        have hε_pow : ε ≤ η ^ (Nα α.1 α.2) := by
          by_cases hη1 : η ≤ 1
          · exact (min_le_right _ _).trans (pow_le_pow_of_le_one hη_pos.le hη1
              ((Finset.le_sup (f := fun β : F ↦ Nα β.1 β.2) (Finset.mem_univ α)).trans
                (Nat.le_succ _)))
          · exact (min_le_left _ _).trans (one_le_pow₀ (by linarith))
        refine le_of_pow_le_pow_left₀ hN_pos.ne'
          (mul_nonneg hη_pos.le (Real.rpow_nonneg (hMγ_pos α).le _)) ?_
        rw [mul_pow, ← Real.rpow_natCast ((Mγ α) ^ _), ← Real.rpow_mul (hMγ_pos α).le,
          one_div_mul_cancel (Nat.cast_ne_zero.2 hN_pos.ne'), Real.rpow_one, ← norm_pow, ← map_pow,
          show (monomial α.1 (1 : ℂ)) ^ (Nα α.1 α.2) =
            X (iα α.1 α.2) * monomial (γα α.1 α.2) (1 : ℂ) by
            rw [monomial_pow, one_pow, X, monomial_mul_monomial, one_mul, ← hdecomp α.1 α.2],
          map_mul, eval_X, norm_mul]
        have h1 : ‖z (iα α.1 α.2)‖ ≤ ε := (hno _ (hiαI α.1 α.2)).le
        have h2 : ‖eval z (monomial (γα α.1 α.2) (1 : ℂ))‖ ≤ Mγ α :=
          (mem_algHull_iff.1 hz) _ (monomial_mem_adjoin_finset (by simp [G])) (Mγ α) (hMγ α)
        nlinarith [hε_pow, hMγ_pos α, norm_nonneg (z (iα α.1 α.2)),
          norm_nonneg (eval z (monomial (γα α.1 α.2) (1 : ℂ)))]
      have hpz_le : ‖eval z p‖ ≤ c₀ := (mem_algHull_iff.1 hz) p
        (poly_mem_adjoin_finset fun α hα ↦ by
          by_cases hα0 : α = 0
          · subst hα0; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hα0, hα⟩)))) c₀ hc₀_K
      have hterm (α : Fin n →₀ ℕ) :
          eval z (monomial α (p.coeff α)) = p.coeff α * eval z (monomial α (1 : ℂ)) := by
        conv_lhs => rw [← mul_one (p.coeff α), ← C_mul_monomial]
        rw [map_mul, eval_C]
      have hp_decomp : eval z p - c = ∑ α ∈ F, p.coeff α * eval z (monomial α (1 : ℂ)) := by
        conv_lhs => rw [p.as_sum, map_sum]
        by_cases h0s : (0 : Fin n →₀ ℕ) ∈ p.support
        · rw [← Finset.add_sum_erase p.support _ h0s, show c = p.coeff 0 *
            eval z (monomial 0 (1 : ℂ)) by
              simp [c, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq],
            hterm 0, add_sub_cancel_left]; exact Finset.sum_congr rfl fun α _ ↦ hterm α
        · rw [show c = 0 by simp [c, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
            Finsupp.notMem_support_iff.1 h0s], sub_zero]
          change ∑ x ∈ p.support, _ = ∑ α ∈ p.support.erase 0, _
          rw [Finset.erase_eq_of_notMem h0s]; exact Finset.sum_congr rfl fun α _ ↦ hterm α
      have hdiff_lt : ‖eval z p - c‖ < ‖c‖ - c₀ := by
        rw [hp_decomp]
        calc ‖∑ α ∈ F, p.coeff α * eval z (monomial α (1 : ℂ))‖
            ≤ ∑ α ∈ F, ‖p.coeff α * eval z (monomial α (1 : ℂ))‖ := norm_sum_le _ _
          _ = ∑ α : F, ‖p.coeff α.1‖ * ‖eval z (monomial α.1 (1 : ℂ))‖ := by
                rw [← Finset.sum_attach F]; exact Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
          _ ≤ ∑ α : F, ‖p.coeff α.1‖ * (η * (Mγ α) ^ ((1 : ℝ) / (Nα α.1 α.2 : ℝ))) :=
                Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left (hbound_α α) (norm_nonneg _)
          _ = η * S_den := by
                dsimp only [S_den]; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ < η * (S_den + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hη_pos
          _ = ‖c‖ - c₀ := div_mul_cancel₀ _ (by linarith)
      have htri : ‖c‖ ≤ ‖eval z p - c‖ + ‖eval z p‖ := by
        simpa [sub_add_cancel, norm_sub_rev] using norm_add_le (c - eval z p) (eval z p)
      linarith

/-- **Theorem 5.4(a) (`\label{thm:anchor}`, Oka--Weil conclusion)**: If `K` is compact and
`Γ`-convex and satisfies `(A1)` with `0 ∉ \widehat{\pr_I(K)}`, then the Oka--Weil property for
`𝒫^Γ` holds on `K`. -/
theorem hasOkaWeilProperty_of_anchor_part_a {Γ : ConvexCone ℝ (Fin n → ℝ)}
    (hΓ : IsExponentCone Γ) {I : Set (Fin n)} (hI : ∀ i ∈ I, Pi.single i (1 : ℝ) ∈ Γ)
    {m : Fin n → Fin n → ℕ}
    (hm : ∀ i ∈ I, ∀ k ∉ I,
      1 ≤ m i k ∧ (m i k : ℝ) • Pi.single i (1 : ℝ) + Pi.single k (1 : ℝ) ∈ Γ)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K)
    (hnot0 :
      (0 : I → ℂ) ∉ TauCeti.polynomialHull ((fun z : Fin n → ℂ ↦ fun i : I ↦ z i.1) '' K)) :
    HasOkaWeilProperty Γ hΓ.zero_mem K := by
  obtain ⟨hle, hfg, hcpt⟩ := anchor_theorem_part_a hI hm hK hnot0
  exact hasOkaWeilProperty_of_exists_fg_compact_algHull hΓ hK hKconv ⟨_, hfg, hle, hcpt⟩

/-- **Theorem 5.4(a) (`\label{thm:anchor}`, existential Oka--Weil conclusion)**: Under `(A1)`
(dropping `I.Nonempty`), if `K` is compact and `Γ`-convex with `0 ∉ \widehat{\pr_I(K)}`, then
`HasOkaWeilProperty Γ hΓ.zero_mem K` holds. -/
theorem hasOkaWeilProperty_of_anchor_part_a_of_hasAnchorConditionA1
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ) {I : Set (Fin n)}
    (hA1 : HasAnchorConditionA1 Γ I) {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K)
    (hnot0 :
      (0 : I → ℂ) ∉ TauCeti.polynomialHull ((fun z : Fin n → ℂ ↦ fun i : I ↦ z i.1) '' K)) :
    HasOkaWeilProperty Γ hΓ.zero_mem K := by
  obtain ⟨B, hle, hfg, hcpt⟩ := anchor_theorem_part_a_of_hasAnchorConditionA1 hA1 hK hnot0
  exact hasOkaWeilProperty_of_exists_fg_compact_algHull hΓ hK hKconv ⟨B, hfg, hle, hcpt⟩

/-- **Theorem 5.4(b) (`\label{thm:anchor}`, Oka--Weil conclusion)**: Under `(A1)` and `(A2)`
for a proper subset `I ⊊ {1, …, n}`, the Oka--Weil property for `𝒫^Γ` holds on every compact
`Γ`-convex set `K ⊆ ℂⁿ`. -/
theorem hasOkaWeilProperty_of_anchor_part_b {Γ : ConvexCone ℝ (Fin n → ℝ)}
    (hΓ : IsExponentCone Γ) {I : Set (Fin n)} (hIuniv : I ≠ Set.univ)
    (hA1 : HasAnchorConditionA1 Γ I) (hA2 : HasAnchorConditionA2 Γ hΓ.zero_mem I)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K) :
    HasOkaWeilProperty Γ hΓ.zero_mem K := by
  obtain ⟨B, hle, hfg, hcpt⟩ := anchor_theorem_part_b hΓ hIuniv hA1 hA2 hK hKconv
  exact hasOkaWeilProperty_of_exists_fg_compact_algHull hΓ hK hKconv ⟨B, hfg, hle, hcpt⟩

/-- Condition `(A2)` fails for `Γ₀` and `I = {0, 1}` because the boundary lattice point
`(1, 0, 1) ∈ M_{Γ₀}` cannot be shifted into `Γ₀` along `-e₀` or `-e₁`. -/
theorem not_hasAnchorConditionA2_certificateCone :
    ¬ HasAnchorConditionA2 certificateCone zero_mem_certificateCone ({0, 1} : Set (Fin 3)) := by
  intro hA2
  let α : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 0, 1]
  have hα_mem : α ∈ coneMonoid certificateCone zero_mem_certificateCone :=
    ⟨by simp [α], by simp [α], by simp [α], by simp [α]⟩
  have hα_ne : α ≠ 0 := fun h ↦ by
    have := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
    simp [α] at this
  obtain ⟨i, hi, δ, hδ, hsub⟩ := hA2 α hα_mem hα_ne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl
  · have h1 := hsub.2.2.2
    have hx0 : (toRealVec α - δ • (Pi.single 0 1 : Fin 3 → ℝ)) 0 = 1 - δ := by simp [α]
    have hx1 : (toRealVec α - δ • (Pi.single 0 1 : Fin 3 → ℝ)) 1 = 0 := by simp [α]
    have hx2 : (toRealVec α - δ • (Pi.single 0 1 : Fin 3 → ℝ)) 2 = 1 := by simp [α]
    rw [hx0, hx1, hx2, mul_zero, Real.sqrt_zero, add_zero, add_zero] at h1
    linarith
  · have h1 := hsub.2.1
    simp [α] at h1
    linarith

/-- Condition `(A1)` holds for `Γ₀` with `I = {0, 1}` and `m_{i,2} = 1`. -/
theorem hasAnchorConditionA1_certificateCone :
    HasAnchorConditionA1 certificateCone ({0, 1} : Set (Fin 3)) := by
  refine ⟨fun i hi ↦ ?_, fun i hi k hk ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl
    · exact ⟨by simp, by simp, by simp, by simp⟩
    · exact ⟨by simp, by simp, by simp, by simp⟩
  · have hk2 : k = 2 := by fin_cases k <;> simp_all
    subst hk2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    refine ⟨1, le_rfl, ?_⟩
    rcases hi with rfl | rfl
    · refine ⟨by simp, by simp, by simp, ?_⟩
      simp
    · refine ⟨by simp, by simp, by simp, ?_⟩
      simp

/-- For `0 ≤ r < √2` and `s : ℝ`, the origin lies outside `\widehat{\pr_{\{0,1\}}(K_{r,s})}`. -/
theorem notMem_zero_polynomialHull_proj_certificateK
    {r s : ℝ} (hr0 : 0 ≤ r) (hr2 : r < Real.sqrt 2) :
    (0 : ({0, 1} : Set (Fin 3)) → ℂ) ∉
      TauCeti.polynomialHull
        ((fun z : Fin 3 → ℂ ↦ fun i : ({0, 1} : Set (Fin 3)) ↦ z i.1) '' certificateK r s) := by
  intro h0
  let i0 : ({0, 1} : Set (Fin 3)) := ⟨0, by simp⟩
  let i1 : ({0, 1} : Set (Fin 3)) := ⟨1, by simp⟩
  let Q : MvPolynomial ({0, 1} : Set (Fin 3)) ℂ := 1 - C (1 / 2 : ℂ) * (X i0 + X i1)
  have hQ_bound := (TauCeti.mem_polynomialHull_iff.1 h0) Q (r / Real.sqrt 2) <| by
    rintro _ ⟨z, hz, rfl⟩
    have hev : eval (fun i : ({0, 1} : Set (Fin 3)) ↦ z i.1) Q = 1 - (z 0 + z 1) / 2 := by
      simp [Q, i0, i1]; ring
    rw [hev]
    exact (certificateK_norm_bound hr0 hr2 hz).1
  have hQ0 : eval (0 : ({0, 1} : Set (Fin 3)) → ℂ) Q = 1 := by simp [Q]
  rw [hQ0, norm_one] at hQ_bound
  linarith [(div_lt_one (Real.sqrt_pos.2 zero_lt_two)).2 hr2]

/-- Second proof of the Oka--Weil property on `K_{r,s}` via Theorem 5.4(a),
even though `(A2)` fails for `Γ₀` and `I = {0, 1}` (`Chi-Van_Oka-Weiltheorem.tex:1277-1283`). -/
theorem hasOkaWeilProperty_certificateK_via_anchor {r s : ℝ}
    (hr0 : 0 ≤ r) (hr2 : r < Real.sqrt 2) (hs : 0 < s) :
    HasOkaWeilProperty certificateCone zero_mem_certificateCone (certificateK r s) :=
  hasOkaWeilProperty_of_anchor_part_a_of_hasAnchorConditionA1 isExponentCone_certificateCone
    hasAnchorConditionA1_certificateCone (isCompact_certificateK hr0 hr2 hs)
    (isAlgConvex_certificateK hr0) (notMem_zero_polynomialHull_proj_certificateK hr0 hr2)

end AnchorTheorem

end Papers.arxiv_2610_21181
