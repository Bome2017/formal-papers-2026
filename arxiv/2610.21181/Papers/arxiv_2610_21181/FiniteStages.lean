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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2610_21181.Defs
public import Papers.arxiv_2610_21181.GoodLocus
public import Papers.arxiv_2610_21181.MonomialCharts
public import Papers.arxiv_2610_21181.ReinhardtAndExamples

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.Countable.Defs
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Arbitrary Exponent Cones: Reduction to Finite Stages

Formalization of Section 4 of Duong Thi Thuy Van and Kieu Phuong Chi,
*Oka-Weil approximation theorem for polynomials with exponents in compact convex sets in
$\mathbb{R}^n$* (`arXiv:2610.21181`):

* Theorem 4.1: for a nonempty compact $\Gamma$-convex set
  $K \subset \mathbb{C}^n$, equivalence of (i) the Oka--Weil approximation property for
  $\mathcal{P}^\Gamma$ on $K$, (ii) naturality of the uniform closure $A_\Gamma(K)$ (every
  character is point evaluation on $K$), (iii) existence of a finite corona certificate
  $\sum_{k=1}^r z^{\beta^k} q_k$ close to $1$ on $K$ with $\beta^k \in G_\Gamma$ and
  $q_k \in \mathcal{P}^\Gamma$, (iv) containment of $K$ in a bounded sparse polyhedron, and
  (v) existence of a finitely generated monomial subalgebra
  $\mathcal{B}_0 \subset \mathcal{P}^\Gamma$ with compact $\mathcal{B}_0$-hull
  $\widehat{K}^{\mathcal{B}_0}$, together with shrinking bounded sparse polyhedra into any open
  neighbourhood of $K$;
* Remark 4.2: norm preservation $\|p\|_{\widehat{K}^\Gamma} = \|p\|_K$
  on $\mathcal{P}^\Gamma$, equivalence of conditions (iii)--(v) between $K$ and
  $H = \widehat{K}^\Gamma$, and compactness and Oka--Weil approximation on $H$ whenever (v) holds;
* Remark 4.3: characterization of characters of $A_\Gamma(K)$ that do not
  vanish on every good monomial $z^\beta$ ($\beta \in G_\Gamma$);
* Example 4.4: synthesis of the Oka--Weil property on the compact
  $\Gamma_0$-convex set $K_{r,s}$ ($1 < r < \sqrt{2}$, $s > 0$) over the non-polyhedral cone
  $\Gamma_0 = \{x \in \mathbb{R}_+^3 : x_3 \le x_1 + x_2 + \sqrt{x_1 x_2}\}$.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_21181.finite_stage_tfae`: five-way equivalence of Theorem 4.1.
* `Papers.arxiv_2610_21181.hasOkaWeilProperty_of_exists_fg_compact_algHull`,
  `Papers.arxiv_2610_21181.hasOkaWeilProperty_iff_exists_fg_compact_algHull`,
  `Papers.arxiv_2610_21181.hasOkaWeilProperty_iff_exists_corona_certificate`,
  `Papers.arxiv_2610_21181.hasOkaWeilProperty_iff_exists_bounded_sparsePolyhedron`: pairwise
  equivalences and finite-stage reduction.
* `Papers.arxiv_2610_21181.exists_bounded_sparsePolyhedron_subset`: neighbourhood basis of
  bounded sparse polyhedra around $K$.
* `Papers.arxiv_2610_21181.algHull_sup_bound_iff`,
  `Papers.arxiv_2610_21181.algHull_finite_stage_conditions_iff`,
  `Papers.arxiv_2610_21181.isCompact_algHull_and_okaWeil_of_exists_fg_compact_algHull`:
  Remark 4.2 for non-$\Gamma$-convex compact sets.
* `Papers.arxiv_2610_21181.characterSpace_eq_eval_of_exists_goodExponents_ne_zero`,
  `Papers.arxiv_2610_21181.not_hasOkaWeilProperty_iff_exists_characterSpace_annihilating`
  (Remark 4.3): characters and good monomials.
* `Papers.arxiv_2610_21181.certificateBaseAlgebra`,
  `Papers.arxiv_2610_21181.algHull_certificateBaseAlgebra_eq`,
  `Papers.arxiv_2610_21181.isAlgConvex_certificateK`,
  `Papers.arxiv_2610_21181.exists_corona_certificate_certificateK`,
  `Papers.arxiv_2610_21181.hasOkaWeilProperty_certificateK`: Example 4.4.

## Source correspondence

* Section 4 (`\label{sec:finite}`, Theorem `\label{thm:B}`, Remark `\label{rem:nonconvex}`,
  Remark `\label{rem:open}`, Example `\label{ex:certificate}`): `finite_stage_tfae`,
  `hasOkaWeilProperty_of_exists_fg_compact_algHull`,
  `hasOkaWeilProperty_iff_exists_fg_compact_algHull`,
  `hasOkaWeilProperty_iff_exists_corona_certificate`,
  `hasOkaWeilProperty_iff_exists_bounded_sparsePolyhedron`,
  `exists_bounded_sparsePolyhedron_subset`, `algHull_sup_bound_iff`,
  `algHull_finite_stage_conditions_iff`,
  `isCompact_algHull_and_okaWeil_of_exists_fg_compact_algHull`,
  `characterSpace_eq_eval_of_exists_goodExponents_ne_zero`,
  `not_hasOkaWeilProperty_iff_exists_characterSpace_annihilating`,
  `certificateBaseAlgebra`, `algHull_certificateBaseAlgebra_eq`, `isAlgConvex_certificateK`,
  `exists_corona_certificate_certificateK`, `hasOkaWeilProperty_certificateK`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Finset Metric MvPolynomial Set Topology

namespace Papers.arxiv_2610_21181

/-! ### Auxiliary Lemmas for Theorem 4.1 -/

section FiniteStageHelpers

variable {n : ℕ}

private lemma differentiable_eval (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ ↦ eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [eval_C]
  | add p q ihp ihq =>
    simp only [map_add]
    exact ihp.add ihq
  | mul_X p i ih =>
    simp only [map_mul, eval_X]
    intro z
    exact (ih z).mul (differentiableAt_apply i z)

private lemma norm_restrictPoly_lt_of_forall_lt {K : Set (Fin n → ℂ)} (hne : K.Nonempty)
    (hK : IsCompact K) [CompactSpace K] (p : MvPolynomial (Fin n) ℂ) {c : ℝ}
    (hc : ∀ z ∈ K, ‖eval z p‖ < c) :
    ‖restrictPoly K p‖ < c := by
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne (continuous_eval p).norm.continuousOn
  have hle : ‖restrictPoly K p‖ ≤ ‖eval z₀ p‖ := by
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    rintro ⟨z, hz⟩
    exact hmax hz
  exact hle.trans_lt (hc z₀ hz₀)

private lemma restrictPoly_mem_uniformClosureAlg_of_hasOkaWeilProperty
    {Γ : ConvexCone ℝ (Fin n → ℝ)} {h0 : (0 : Fin n → ℝ) ∈ Γ}
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (how : HasOkaWeilProperty Γ h0 K) (P : MvPolynomial (Fin n) ℂ) :
    restrictPoly K P ∈ uniformClosureAlg (polyCone Γ h0) hK := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨p, hp, happ⟩ := how Set.univ (fun z ↦ eval z P) isOpen_univ (Set.subset_univ K)
    (differentiable_eval P).differentiableOn (ε / 2) (half_pos hε)
  refine ⟨restrictPoly K p, Subalgebra.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hle : ‖restrictPoly K P - restrictPoly K p‖ ≤ ε / 2 := by
    rw [ContinuousMap.norm_le _ (half_pos hε).le]
    rintro ⟨z, hz⟩
    simpa [norm_sub_rev] using (happ z hz).le
  exact hle.trans_lt (half_lt_self hε)

private lemma characterSpace_uniformClosureAlg_eq_eval_of_point
    {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (ψ : WeakDual.characterSpace ℂ (uniformClosureAlg B hK))
    {z : Fin n → ℂ} (hzK : z ∈ K)
    (hB_eval : ∀ b (hb : b ∈ B),
      WeakDual.CharacterSpace.toAlgHom ψ
        ⟨restrictPoly K b, subset_closure (Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩)⟩ = eval z b)
    (f : uniformClosureAlg B hK) :
    ψ f = f.1 ⟨z, hzK⟩ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompleteSpace (uniformClosureAlg B hK) :=
    (isClosed_closure :
      IsClosed (uniformClosureAlg B hK : Set C(K, ℂ))).completeSpace_coe
  have hu_mem :
      f.1 ∈ closure ((B.map (restrictPolyAlgHom K) : Subalgebra ℂ C(K, ℂ)) : Set C(K, ℂ)) :=
    f.2
  rw [Metric.mem_closure_iff] at hu_mem
  by_contra hne
  set δ := dist (ψ f) (f.1 ⟨z, hzK⟩)
  have hδ : 0 < δ := dist_pos.mpr hne
  obtain ⟨v, hvB, hvf⟩ := hu_mem (δ / 2) (half_pos hδ)
  obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.mp hvB
  let vb : uniformClosureAlg B hK :=
    ⟨restrictPoly K b, subset_closure (Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩)⟩
  have h1 : dist (ψ f) (ψ vb) < δ / 2 := by
    rw [dist_eq_norm, ← map_sub]
    exact (characterSpace_norm_apply_le ψ (f - vb)).trans_lt
      (by change ‖f.1 - restrictPoly K b‖ < δ / 2; rwa [← dist_eq_norm])
  have h2 : dist (ψ vb) (f.1 ⟨z, hzK⟩) ≤ δ / 2 := by
    have hvb : ψ vb = restrictPoly K b ⟨z, hzK⟩ := hB_eval b hb
    rw [hvb, dist_eq_norm, ← ContinuousMap.sub_apply]
    exact (ContinuousMap.norm_coe_le_norm (restrictPoly K b - f.1) ⟨z, hzK⟩).trans
      (by rw [← dist_eq_norm, dist_comm]; exact hvf.le)
  exact lt_irrefl δ ((dist_triangle (ψ f) (ψ vb) (f.1 ⟨z, hzK⟩)).trans_lt (by linarith))

private lemma characterSpace_uniformClosureAlg_eq_eval_of_hasOkaWeilProperty
    {Γ : ConvexCone ℝ (Fin n → ℝ)} {h0 : (0 : Fin n → ℝ) ∈ Γ}
    {K : Set (Fin n → ℂ)} (hne : K.Nonempty) (hK : IsCompact K)
    (hconv : IsAlgConvex (polyCone Γ h0) K) (how : HasOkaWeilProperty Γ h0 K)
    (ψ : WeakDual.characterSpace ℂ (uniformClosureAlg (polyCone Γ h0) hK)) :
    ∃ z, ∃ hz : z ∈ K,
      ∀ f : uniformClosureAlg (polyCone Γ h0) hK, ψ f = f.1 ⟨z, hz⟩ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompleteSpace (uniformClosureAlg (polyCone Γ h0) hK) :=
    (isClosed_closure :
      IsClosed (uniformClosureAlg (polyCone Γ h0) hK : Set C(K, ℂ))).completeSpace_coe
  let A := uniformClosureAlg (polyCone Γ h0) hK
  let ψ_hom : A →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.toAlgHom ψ
  have hpoly_mem : ∀ P : MvPolynomial (Fin n) ℂ, restrictPoly K P ∈ A :=
    restrictPoly_mem_uniformClosureAlg_of_hasOkaWeilProperty hK how
  let w : Fin n → ℂ := fun i ↦ ψ_hom ⟨restrictPoly K (X i), hpoly_mem (X i)⟩
  have heval_poly : ∀ P : MvPolynomial (Fin n) ℂ,
      ψ_hom ⟨restrictPoly K P, hpoly_mem P⟩ = eval w P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [show (⟨restrictPoly K (C c), hpoly_mem (C c)⟩ : A) = algebraMap ℂ A c by ext; simp,
        AlgHom.commutes, eval_C]
      rfl
    | add p q ihp ihq =>
      rw [show (⟨restrictPoly K (p + q), hpoly_mem (p + q)⟩ : A) =
          ⟨restrictPoly K p, hpoly_mem p⟩ + ⟨restrictPoly K q, hpoly_mem q⟩ by ext; simp [map_add],
        map_add, map_add, ihp, ihq]
    | mul_X p i ih =>
      rw [show (⟨restrictPoly K (p * X i), hpoly_mem (p * X i)⟩ : A) =
          ⟨restrictPoly K p, hpoly_mem p⟩ * ⟨restrictPoly K (X i), hpoly_mem (X i)⟩ by
            ext; simp [map_mul],
        map_mul, map_mul, eval_X, ih]
  have hwK : w ∈ K := by
    rw [← hconv, mem_algHull_iff]
    intro b hb c hc
    obtain ⟨z₀, hz₀⟩ := hne
    have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc z₀ hz₀)
    have h1 : ‖eval w b‖ ≤ ‖(⟨restrictPoly K b, hpoly_mem b⟩ : A)‖ := by
      rw [← heval_poly b]
      exact characterSpace_norm_apply_le ψ ⟨restrictPoly K b, hpoly_mem b⟩
    have h2 : ‖(⟨restrictPoly K b, hpoly_mem b⟩ : A)‖ ≤ c := by
      change ‖restrictPoly K b‖ ≤ c
      rw [ContinuousMap.norm_le _ hc0]
      rintro ⟨z, hz⟩
      exact hc z hz
    exact h1.trans h2
  exact ⟨w, hwK, characterSpace_uniformClosureAlg_eq_eval_of_point hK ψ hwK
    fun b _ ↦ heval_poly b⟩

private lemma exists_corona_of_characterSpace_eq_eval
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K)
    (hchar : ∀ ψ : WeakDual.characterSpace ℂ (uniformClosureAlg (polyCone Γ hΓ.zero_mem) hK),
      ∃ z, ∃ hz : z ∈ K,
        ∀ f : uniformClosureAlg (polyCone Γ hΓ.zero_mem) hK, ψ f = f.1 ⟨z, hz⟩) :
    ∃ (r : ℕ) (β : Fin r → (Fin n →₀ ℕ)) (q : Fin r → MvPolynomial (Fin n) ℂ),
      (∀ k, β k ∈ goodExponentsCone Γ hΓ.zero_mem) ∧
      (∀ k, q k ∈ polyCone Γ hΓ.zero_mem) ∧
      ∀ z ∈ K, ‖1 - ∑ k, eval z (monomial (β k) (1 : ℂ)) * eval z (q k)‖ < 1 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let B := polyCone Γ hΓ.zero_mem
  let A := uniformClosureAlg B hK
  have : CompleteSpace A :=
    (isClosed_closure : IsClosed (A : Set C(K, ℂ))).completeSpace_coe
  have hB_sub : ∀ b ∈ B, restrictPoly K b ∈ A :=
    fun b hb ↦ subset_closure (Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩)
  have hsub : K ⊆ goodLocus B := subset_goodLocus_of_isAlgConvex hΓ hK hconv
  obtain ⟨r, β, hβ_mem, h, hβ_good, hh, _⟩ :=
    exists_good_sum_and_poly_mem hK hB_sub hsub hchar
  let f_alg : Fin r → A := fun k ↦ ⟨restrictPoly K (monomial (β k) (1 : ℂ)), hB_sub _ (hβ_mem k)⟩
  let M_sum : ℝ := ∑ k : Fin r, (‖f_alg k‖ + 1)
  have hM_nonneg : 0 ≤ M_sum := Finset.sum_nonneg fun k _ ↦ by positivity
  let η : ℝ := 1 / (2 * (M_sum + 1))
  have hη_pos : 0 < η := by positivity
  have hq_ex (k : Fin r) : ∃ qk ∈ B, dist (h k).1 (restrictPoly K qk) < η := by
    obtain ⟨v, hvB, hvk⟩ := Metric.mem_closure_iff.mp (h k).2 η hη_pos
    obtain ⟨qk, hqk, rfl⟩ := Subalgebra.mem_map.mp hvB
    exact ⟨qk, hqk, hvk⟩
  choose q hqB hq_dist using hq_ex
  refine ⟨r, β, q, hβ_good, hqB, fun z hzK ↦ ?_⟩
  have h1_eq : (1 : ℂ) = ∑ k : Fin r, eval z (monomial (β k) (1 : ℂ)) * (h k).1 ⟨z, hzK⟩ := by
    have h1 := congr_arg (fun u : A ↦ u.1 ⟨z, hzK⟩) hh
    have hsum : (∑ k : Fin r, f_alg k * h k : A).1 ⟨z, hzK⟩ =
        ∑ k : Fin r, (f_alg k * h k : A).1 ⟨z, hzK⟩ := by
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Subalgebra.coe_add, ContinuousMap.add_apply, ih,
          Finset.sum_insert ha]
    rw [hsum] at h1
    simpa [f_alg] using h1.symm
  have hdiff : (1 : ℂ) - ∑ k : Fin r, eval z (monomial (β k) (1 : ℂ)) * eval z (q k) =
      ∑ k : Fin r, eval z (monomial (β k) (1 : ℂ)) * ((h k).1 ⟨z, hzK⟩ - eval z (q k)) := by
    rw [congr_arg (· - _) h1_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiff]
  calc ‖∑ k : Fin r, eval z (monomial (β k) (1 : ℂ)) * ((h k).1 ⟨z, hzK⟩ - eval z (q k))‖
      ≤ ∑ k : Fin r, ‖eval z (monomial (β k) (1 : ℂ)) * ((h k).1 ⟨z, hzK⟩ - eval z (q k))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k : Fin r, (‖f_alg k‖ + 1) * η := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul]
        have h1 : ‖eval z (monomial (β k) (1 : ℂ))‖ ≤ ‖f_alg k‖ + 1 := by
          have hle : ‖eval z (monomial (β k) (1 : ℂ))‖ ≤ ‖f_alg k‖ :=
            ContinuousMap.norm_coe_le_norm (f_alg k).1 ⟨z, hzK⟩
          linarith
        have h2 : ‖(h k).1 ⟨z, hzK⟩ - eval z (q k)‖ ≤ η := by
          have hle := ContinuousMap.norm_coe_le_norm ((h k).1 - restrictPoly K (q k)) ⟨z, hzK⟩
          rw [← dist_eq_norm] at hle
          exact hle.trans (hq_dist k).le
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = M_sum / (2 * (M_sum + 1)) := by
        dsimp only [η]
        rw [← Finset.sum_mul]
        ring
    _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)

private lemma exists_bounded_sparsePolyhedron_of_corona
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hne : K.Nonempty) (hK : IsCompact K)
    {r : ℕ} {β : Fin r → (Fin n →₀ ℕ)} {q : Fin r → MvPolynomial (Fin n) ℂ}
    (hβ : ∀ k, β k ∈ goodExponentsCone Γ hΓ.zero_mem)
    (hq : ∀ k, q k ∈ polyCone Γ hΓ.zero_mem)
    (hcert : ∀ z ∈ K, ‖1 - ∑ k, eval z (monomial (β k) (1 : ℂ)) * eval z (q k)‖ < 1) :
    ∃ D : Set (Fin n → ℂ),
      IsSparsePolyhedronAround Γ hΓ.zero_mem K D ∧ Bornology.IsBounded D := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let B := polyCone Γ hΓ.zero_mem
  let F : MvPolynomial (Fin n) ℂ := ∑ k : Fin r, monomial (β k) (1 : ℂ) * q k
  have hF_mem : F ∈ B := Subalgebra.sum_mem _ fun k _ ↦
    Subalgebra.mul_mem _ (mem_goodExponents_iff.mp (hβ k)).1 (hq k)
  let ϑ : ℝ := ‖restrictPoly K (1 - F)‖
  have hϑ_nonneg : 0 ≤ ϑ := norm_nonneg _
  have hϑ_lt : ϑ < 1 := by
    refine norm_restrictPoly_lt_of_forall_lt hne hK (1 - F) fun z hz ↦ ?_
    simpa [F, map_sub, map_one, eval_sum, map_mul] using hcert z hz
  let ι := Unit ⊕ Fin r ⊕ (Fin r × Fin n)
  let p₀ : ι → MvPolynomial (Fin n) ℂ
    | Sum.inl () => 1 - F
    | Sum.inr (Sum.inl k) => q k
    | Sum.inr (Sum.inr (k, j)) => monomial (β k + Finsupp.single j 1) (1 : ℂ)
  let c₀ : ι → ℝ
    | Sum.inl () => (1 + ϑ) / 2
    | Sum.inr (Sum.inl k) => ‖restrictPoly K (q k)‖ + 1
    | Sum.inr (Sum.inr (k, j)) =>
        ‖restrictPoly K (monomial (β k + Finsupp.single j 1) (1 : ℂ))‖ + 1
  have hp₀_mem : ∀ x : ι, p₀ x ∈ B := by
    rintro (_ | k | ⟨k, j⟩)
    · exact Subalgebra.sub_mem _ (B.one_mem) hF_mem
    · exact hq k
    · exact (mem_goodExponents_iff.mp (hβ k)).2 j
  have hc₀_pos : ∀ x : ι, 0 < c₀ x := by
    rintro (_ | k | ⟨k, j⟩)
    · dsimp [c₀]; linarith
    · dsimp [c₀]; positivity
    · dsimp [c₀]; positivity
  have hK₀_lt : ∀ x : ι, ∀ w ∈ K, ‖eval w (p₀ x)‖ < c₀ x := by
    rintro (_ | k | ⟨k, j⟩) w hw
    · have hle : ‖eval w (1 - F)‖ ≤ ϑ :=
        ContinuousMap.norm_coe_le_norm (restrictPoly K (1 - F)) ⟨w, hw⟩
      dsimp [p₀, c₀]; linarith
    · have hle : ‖eval w (q k)‖ ≤ ‖restrictPoly K (q k)‖ :=
        ContinuousMap.norm_coe_le_norm (restrictPoly K (q k)) ⟨w, hw⟩
      dsimp [p₀, c₀]; linarith
    · have hle : ‖eval w (monomial (β k + Finsupp.single j 1) (1 : ℂ))‖ ≤
          ‖restrictPoly K (monomial (β k + Finsupp.single j 1) (1 : ℂ))‖ :=
        ContinuousMap.norm_coe_le_norm
          (restrictPoly K (monomial (β k + Finsupp.single j 1) (1 : ℂ))) ⟨w, hw⟩
      dsimp [p₀, c₀]; linarith
  let e := Fintype.equivFin ι
  let D : Set (Fin n → ℂ) := {z | ∀ idx : Fin (Fintype.card ι), ‖eval z (p₀ (e.symm idx))‖ <
    c₀ (e.symm idx)}
  refine ⟨D, ⟨Fintype.card ι, fun idx ↦ p₀ (e.symm idx), fun idx ↦ c₀ (e.symm idx),
    fun idx ↦ hp₀_mem _, fun idx ↦ hc₀_pos _, fun idx w hw ↦ hK₀_lt _ w hw, rfl⟩, ?_⟩
  let δ : ℝ := (1 - ϑ) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let C : ℝ := ∑ k : Fin r, (‖restrictPoly K (q k)‖ + 1)
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ by positivity
  let M : Fin n → ℝ := fun j ↦
    ∑ l : Fin r, (‖restrictPoly K (monomial (β l + Finsupp.single j 1) (1 : ℂ))‖ + 1)
  have hM_nonneg : ∀ j : Fin n, 0 ≤ M j := fun j ↦ Finset.sum_nonneg fun l _ ↦ by positivity
  let R : ℝ := ∑ j : Fin n, M j * C / δ
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ by positivity
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℂ)]
  refine ⟨R, fun z hzD ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nonneg]
  have hz_ineq : ∀ x : ι, ‖eval z (p₀ x)‖ < c₀ x := by
    intro x
    simpa using hzD (e x)
  have hF_lower : δ < ‖eval z F‖ := by
    have h1 := hz_ineq (Sum.inl ())
    dsimp [p₀, c₀] at h1
    rw [map_sub, map_one] at h1
    have htri := norm_sub_norm_le (1 : ℂ) (eval z F)
    rw [norm_one] at htri
    dsimp [δ]; linarith
  have hC_pos : 0 < C := by
    by_contra hle
    have hC0 : C = 0 := le_antisymm (not_lt.mp hle) hC_nonneg
    have hF0 : ‖eval z F‖ ≤ 0 := by
      calc ‖eval z F‖
          ≤ ∑ k : Fin r, ‖eval z (monomial (β k) (1 : ℂ))‖ * ‖eval z (q k)‖ := by
            simpa [F, eval_sum, map_mul, norm_mul] using
              norm_sum_le Finset.univ fun k : Fin r ↦ eval z (monomial (β k) (1 : ℂ) * q k)
        _ ≤ ∑ k : Fin r, ‖eval z (monomial (β k) (1 : ℂ))‖ * (‖restrictPoly K (q k)‖ + 1) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hz_ineq (Sum.inr (Sum.inl k))).le (norm_nonneg _)
        _ ≤ ∑ k : Fin r, ‖eval z (monomial (β k) (1 : ℂ))‖ * C :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun l : Fin r ↦ ‖restrictPoly K (q l)‖ + 1)
                (fun l _ ↦ by positivity) (Finset.mem_univ k))
              (norm_nonneg _)
        _ = 0 := by simp [hC0]
    linarith
  have hex_k : ∃ k : Fin r, δ / C ≤ ‖eval z (monomial (β k) (1 : ℂ))‖ := by
    by_contra hall
    push Not at hall
    have hsum_le : ‖eval z F‖ ≤ δ := by
      calc ‖eval z F‖
          ≤ ∑ k : Fin r, ‖eval z (monomial (β k) (1 : ℂ))‖ * ‖eval z (q k)‖ := by
            simpa [F, eval_sum, map_mul, norm_mul] using
              norm_sum_le Finset.univ fun k : Fin r ↦ eval z (monomial (β k) (1 : ℂ) * q k)
        _ ≤ ∑ k : Fin r, ‖eval z (monomial (β k) (1 : ℂ))‖ * (‖restrictPoly K (q k)‖ + 1) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hz_ineq (Sum.inr (Sum.inl k))).le (norm_nonneg _)
        _ ≤ ∑ k : Fin r, (δ / C) * (‖restrictPoly K (q k)‖ + 1) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (hall k).le (by positivity)
        _ = (δ / C) * C := by rw [← Finset.mul_sum]
        _ = δ := div_mul_cancel₀ δ hC_pos.ne'
    linarith
  obtain ⟨k, hk⟩ := hex_k
  intro j
  have hstep : ‖eval z (monomial (β k) (1 : ℂ))‖ * ‖z j‖ ≤ M j := by
    have hmul : monomial (β k + Finsupp.single j 1) (1 : ℂ) =
        monomial (β k) (1 : ℂ) * X j := by
      rw [X, monomial_mul_monomial, one_mul]
    have hnorm : ‖eval z (monomial (β k + Finsupp.single j 1) (1 : ℂ))‖ =
        ‖eval z (monomial (β k) (1 : ℂ))‖ * ‖z j‖ := by
      rw [hmul, map_mul, eval_X, norm_mul]
    rw [← hnorm]
    exact (hz_ineq (Sum.inr (Sum.inr (k, j)))).le.trans
      (Finset.single_le_sum
        (f := fun l : Fin r ↦ ‖restrictPoly K (monomial (β l + Finsupp.single j 1) (1 : ℂ))‖ + 1)
        (fun l _ ↦ by positivity) (Finset.mem_univ k))
  have hzj : ‖z j‖ ≤ M j * C / δ := by
    have h1 : (δ / C) * ‖z j‖ ≤ M j :=
      (mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans hstep
    rw [le_div_iff₀ hδ_pos]
    have h2 := mul_le_mul_of_nonneg_left h1 hC_pos.le
    have hcancel : C * ((δ / C) * ‖z j‖) = ‖z j‖ * δ := by
      calc C * ((δ / C) * ‖z j‖) = (C * (δ / C)) * ‖z j‖ := by ring
        _ = δ * ‖z j‖ := by rw [mul_div_cancel₀ δ hC_pos.ne']
        _ = ‖z j‖ * δ := mul_comm _ _
    linarith
  exact hzj.trans
    (Finset.single_le_sum (f := fun i : Fin n ↦ M i * C / δ)
      (fun i _ ↦ by positivity) (Finset.mem_univ j))

private lemma algHull_empty_eq_empty (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) :
    algHull B (∅ : Set (Fin n → ℂ)) = ∅ := by
  ext z
  simp only [mem_algHull_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  have h1 := h 1 B.one_mem (-1) fun _ hw ↦ False.elim hw
  simp only [map_one, norm_one] at h1
  linarith

private lemma exists_fg_compact_algHull_of_bounded_sparsePolyhedron
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    {D : Set (Fin n → ℂ)} (hD : IsSparsePolyhedronAround Γ hΓ.zero_mem K D)
    (hD_bdd : Bornology.IsBounded D) :
    ∃ B₀ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ),
      IsFGMonomialAlgebra B₀ ∧ B₀ ≤ polyCone Γ hΓ.zero_mem ∧ IsCompact (algHull B₀ K) := by
  classical
  obtain ⟨N, p, c, hp, _, hK_lt, hD_eq⟩ := hD
  let G : Finset (Fin n →₀ ℕ) := Finset.univ.biUnion fun j : Fin N ↦ (p j).support
  let B₀ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ) :=
    Algebra.adjoin ℂ ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : ℂ)) '' (G : Set (Fin n →₀ ℕ)))
  have hB₀_fg : IsFGMonomialAlgebra B₀ := by
    refine ⟨G.card, fun i ↦ (G.equivFin.symm i).1, ?_⟩
    dsimp [B₀]
    congr 1
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_range]
    constructor
    · rintro ⟨α, hα, rfl⟩
      exact ⟨G.equivFin ⟨α, hα⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(G.equivFin.symm i).1, (G.equivFin.symm i).2, rfl⟩
  have hB₀_le : B₀ ≤ polyCone Γ hΓ.zero_mem := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨j, _, hαj⟩ := Finset.mem_biUnion.mp hα
    exact monomial_mem_polyCone ((mem_polyCone_iff.mp (hp j)) α hαj) 1
  have hp_mem : ∀ j : Fin N, p j ∈ B₀ := by
    intro j
    rw [(p j).as_sum]
    refine Subalgebra.sum_mem _ fun α hα ↦ ?_
    have h1 : monomial α ((p j).coeff α) = (p j).coeff α • monomial α (1 : ℂ) := by
      simp [smul_monomial]
    rw [h1]
    refine Subalgebra.smul_mem B₀ (Algebra.subset_adjoin (Set.mem_image_of_mem _ ?_)) _
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hα⟩
  refine ⟨B₀, hB₀_fg, hB₀_le, ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · rw [algHull_empty_eq_empty]
    exact isCompact_empty
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hsub_D : algHull B₀ K ⊆ D := by
      intro z hz
      rw [hD_eq]
      intro j
      have hmj_lt : ‖restrictPoly K (p j)‖ < c j :=
        norm_restrictPoly_lt_of_forall_lt hne hK (p j) (hK_lt j)
      have hle : ‖eval z (p j)‖ ≤ ‖restrictPoly K (p j)‖ :=
        (mem_algHull_iff.mp hz) (p j) (hp_mem j) ‖restrictPoly K (p j)‖
          fun w hw ↦ ContinuousMap.norm_coe_le_norm (restrictPoly K (p j)) ⟨w, hw⟩
      exact hle.trans_lt hmj_lt
    exact Metric.isCompact_of_isClosed_isBounded (isClosed_algHull B₀ K) (hD_bdd.subset hsub_D)

private lemma exists_fin_goodExponents_cover {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hsub : K ⊆ goodLocus B) :
    ∃ (r : ℕ) (β : Fin r → (Fin n →₀ ℕ)),
      (∀ k, β k ∈ goodExponents B) ∧
      K ⊆ ⋃ k : Fin r, {z | eval z (monomial (β k) (1 : ℂ)) ≠ 0} := by
  have hfin := exists_finset_goodExponents_cover hK hsub
  obtain ⟨F, hF_good, hF_cov⟩ := hfin
  refine ⟨F.card, fun k ↦ (F.equivFin.symm k).1, fun k ↦ hF_good _ (F.equivFin.symm k).2, ?_⟩
  intro z hz
  have hcov' := hF_cov hz
  rw [Set.mem_iUnion] at hcov'
  obtain ⟨α, hα⟩ := hcov'
  rw [Set.mem_iUnion] at hα
  obtain ⟨hαF, hαz⟩ := hα
  exact Set.mem_iUnion.mpr ⟨F.equivFin ⟨α, hαF⟩, by simpa using hαz⟩

/-- **Theorem 4.1 (`\label{thm:B}`, implication `(v) ⇒ (i)`)**: If $K \subset \mathbb{C}^n$ is
compact and $\Gamma$-convex and there exists a finitely generated monomial subalgebra
$\mathcal{B}_0 \subset \mathcal{P}^\Gamma$ whose hull $\widehat{K}^{\mathcal{B}_0}$ is compact,
then the Oka--Weil property for $\mathcal{P}^\Gamma$ holds on $K$. -/
theorem hasOkaWeilProperty_of_exists_fg_compact_algHull
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K)
    (hB₀ : ∃ B₀ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ),
      IsFGMonomialAlgebra B₀ ∧ B₀ ≤ polyCone Γ hΓ.zero_mem ∧ IsCompact (algHull B₀ K)) :
    HasOkaWeilProperty Γ hΓ.zero_mem K := by
  classical
  obtain ⟨B₀, hB₀_fg, hB₀_le, hB₀_cpt⟩ := hB₀
  obtain ⟨N₀, g₀, hg₀⟩ := hB₀_fg
  intro Ω f hΩ hKΩ hf ε hε
  obtain ⟨r, β, hβ_good, hcov⟩ :=
    exists_fin_goodExponents_cover hK (subset_goodLocus_of_isAlgConvex hΓ hK hconv)
  let V : Set (Fin n → ℂ) := ⋃ k : Fin r, {z | eval z (monomial (β k) (1 : ℂ)) ≠ 0}
  have hV_open : IsOpen V :=
    isOpen_iUnion fun k ↦ isOpen_ne_fun (continuous_eval _) continuous_const
  let Ω' : Set (Fin n → ℂ) := Ω ∩ V
  have hΩ'_open : IsOpen Ω' := hΩ.inter hV_open
  have hKΩ' : K ⊆ Ω' := Set.subset_inter hKΩ hcov
  have hf' : DifferentiableOn ℂ f Ω' := hf.mono Set.inter_subset_left
  have : Countable (Fin n →₀ ℕ) :=
    Countable.of_equiv (Fin n → ℕ) Finsupp.equivFunOnFinite.symm
  obtain ⟨a, ha_surj⟩ := exists_surjective_nat (Fin n →₀ ℕ)
  let α : ℕ → (Fin n →₀ ℕ) := fun m ↦ if toRealVec (a m) ∈ Γ then a m else 0
  have hα_cone : ∀ m : ℕ, toRealVec (α m) ∈ Γ := by
    intro m
    dsimp [α]
    split_ifs with hm
    · exact hm
    · simpa using hΓ.zero_mem
  have hα_surj : ∀ γ : Fin n →₀ ℕ, toRealVec γ ∈ Γ → ∃ m : ℕ, α m = γ := by
    intro γ hγ
    obtain ⟨m, rfl⟩ := ha_surj γ
    exact ⟨m, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hγ)⟩
  let S_gen : ℕ → Finset (Fin n →₀ ℕ) := fun j ↦
    Finset.univ.image g₀ ∪ Finset.univ.image β ∪
      (Finset.univ : Finset (Fin r × Fin n)).image (fun p ↦ β p.1 + Finsupp.single p.2 1) ∪
      (Finset.range j).image α
  let B : ℕ → Subalgebra ℂ (MvPolynomial (Fin n) ℂ) := fun j ↦
    Algebra.adjoin ℂ ((fun γ : Fin n →₀ ℕ ↦ monomial γ (1 : ℂ)) '' (S_gen j : Set (Fin n →₀ ℕ)))
  have hB_fg : ∀ j : ℕ, IsFGMonomialAlgebra (B j) := by
    intro j
    refine ⟨(S_gen j).card, fun i ↦ ((S_gen j).equivFin.symm i).1, ?_⟩
    dsimp [B]
    congr 1
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_range]
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨(S_gen j).equivFin ⟨γ, hγ⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨((S_gen j).equivFin.symm i).1, ((S_gen j).equivFin.symm i).2, rfl⟩
  have hB₀_le_B : ∀ j : ℕ, B₀ ≤ B j := by
    intro j
    rw [hg₀]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine Algebra.subset_adjoin (Set.mem_image_of_mem _ ?_)
    simp [S_gen]
  have hB_le_poly : ∀ j : ℕ, B j ≤ polyCone Γ hΓ.zero_mem := by
    intro j
    refine Algebra.adjoin_le ?_
    rintro _ ⟨γ, hγ, rfl⟩
    refine monomial_mem_polyCone ?_ 1
    simp only [Finset.mem_coe, S_gen, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_range] at hγ
    rcases hγ with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨⟨k, i⟩, rfl⟩) | ⟨m, _, rfl⟩
    · have hgi : monomial (g₀ i) (1 : ℂ) ∈ polyCone Γ hΓ.zero_mem :=
        hB₀_le (by rw [hg₀]; exact Algebra.subset_adjoin ⟨i, rfl⟩)
      exact (mem_polyCone_iff.mp hgi) (g₀ i) (by simp)
    · exact (mem_goodExponentsCone_iff.mp (hβ_good k)).1
    · exact (mem_goodExponentsCone_iff.mp (hβ_good k)).2 i
    · exact hα_cone m
  have hB_mono : Monotone B := by
    intro j₁ j₂ hj
    refine Algebra.adjoin_le ?_
    rintro _ ⟨γ, hγ, rfl⟩
    refine Algebra.subset_adjoin (Set.mem_image_of_mem _ ?_)
    simp only [Finset.mem_coe, S_gen, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_range] at hγ ⊢
    rcases hγ with ((h | h) | h) | ⟨m, hm, rfl⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨m, lt_of_lt_of_le hm hj, rfl⟩
  have hV_sub_good : ∀ j : ℕ, V ⊆ goodLocus (B j) := by
    intro j z hz
    rcases Set.mem_iUnion.mp hz with ⟨k, hk⟩
    refine mem_goodLocus_iff.mpr ⟨β k, mem_goodExponents_iff.mpr ⟨?_, fun i ↦ ?_⟩, hk⟩
    · refine Algebra.subset_adjoin (Set.mem_image_of_mem _ ?_)
      simp [S_gen]
    · refine Algebra.subset_adjoin (Set.mem_image_of_mem _ ?_)
      simp [S_gen]
  let Kj : ℕ → Set (Fin n → ℂ) := fun j ↦ algHull (B j) K
  have hKj_cpt : ∀ j : ℕ, IsCompact (Kj j) := fun j ↦
    hB₀_cpt.of_isClosed_subset (isClosed_algHull (B j) K) (algHull_anti (hB₀_le_B j) K)
  have hKj_anti : Antitone Kj := fun _ _ hj ↦ algHull_anti (hB_mono hj) K
  have hKj_inter : (⋂ j : ℕ, Kj j) ⊆ Ω' := by
    intro z hz
    have hzK : z ∈ K := by
      rw [← hconv, mem_algHull_iff]
      intro b hb c hc
      have hsub_supp : ∀ γ ∈ b.support, ∃ m : ℕ, α m = γ :=
        fun γ hγ ↦ hα_surj γ ((mem_polyCone_iff.mp hb) γ hγ)
      choose m_of hm_of using hsub_supp
      let J₀ : ℕ := b.support.attach.sup (fun x ↦ m_of x.1 x.2) + 1
      have hb_BJ : b ∈ B J₀ := by
        rw [b.as_sum]
        refine Subalgebra.sum_mem _ fun γ hγ ↦ ?_
        have h1 : monomial γ (b.coeff γ) = b.coeff γ • monomial γ (1 : ℂ) := by
          simp [smul_monomial]
        rw [h1]
        refine Subalgebra.smul_mem (B J₀) (Algebra.subset_adjoin (Set.mem_image_of_mem _ ?_)) _
        have hlt : m_of γ hγ < J₀ := Nat.lt_succ_of_le
          (Finset.le_sup (f := fun x : {x // x ∈ b.support} ↦ m_of x.1 x.2)
            (Finset.mem_attach _ ⟨γ, hγ⟩))
        simp only [Finset.mem_coe, S_gen, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        exact Or.inr ⟨m_of γ hγ, hlt, hm_of γ hγ⟩
      exact (mem_algHull_iff.mp (Set.mem_iInter.mp hz J₀)) b hb_BJ c hc
    exact hKΩ' hzK
  have hdiff_cov : Kj 0 \ Ω' ⊆ ⋃ j : ℕ, (Kj j)ᶜ := by
    intro z hz
    have hnot : z ∉ ⋂ j : ℕ, Kj j := fun hmem ↦ hz.2 (hKj_inter hmem)
    simpa [Set.mem_iInter] using hnot
  obtain ⟨F_idx, hF_cov⟩ := ((hKj_cpt 0).diff hΩ'_open).elim_finite_subcover
    (fun j : ℕ ↦ (Kj j)ᶜ) (fun j ↦ (isClosed_algHull (B j) K).isOpen_compl) hdiff_cov
  let J : ℕ := F_idx.sup id
  have hKJ_sub_Ω' : Kj J ⊆ Ω' := by
    intro z hzJ
    by_contra hz_not
    have hz0 : z ∈ Kj 0 := hKj_anti (Nat.zero_le J) hzJ
    have hcov' := hF_cov ⟨hz0, hz_not⟩
    rw [Set.mem_iUnion] at hcov'
    obtain ⟨j, hj⟩ := hcov'
    rw [Set.mem_iUnion] at hj
    obtain ⟨hjF, hzj⟩ := hj
    exact hzj (hKj_anti (Finset.le_sup (f := id) hjF) hzJ)
  have hKJ_sub_good : Kj J ⊆ goodLocus (B J) :=
    hKJ_sub_Ω'.trans (Set.inter_subset_right.trans (hV_sub_good J))
  have hKJ_conv : IsAlgConvex (B J) (Kj J) := algHull_algHull (B J) K
  have hchart_app :=
    ((chart_theorem_poly (hB_fg J) (hKj_cpt J) hKJ_sub_good hKJ_conv).2.2.2
      Ω' f hΩ'_open hKJ_sub_Ω' hf').1 ε hε
  obtain ⟨p, hp_BJ, hp_app⟩ := hchart_app
  exact ⟨p, hB_le_poly J hp_BJ, fun z hzK ↦ hp_app z (subset_algHull (B J) K hzK)⟩

end FiniteStageHelpers

/-! ### Theorem 4.1: Five-Way Equivalence and Neighbourhood Basis -/

section TheoremB

variable {n : ℕ}

/-- **Theorem 4.1**: For a convex exponent cone $\Gamma \subset \mathbb{R}_+^n$
and a nonempty compact $\Gamma$-convex set $K \subset \mathbb{C}^n$, the following five finite-stage
characterizations of the Oka--Weil property are equivalent:
(i) the Oka--Weil property holds on $K$;
(ii) every character of $A_\Gamma(K)$ is evaluation at a point of $K$;
(iii) there exist $\beta^1,\dots,\beta^r \in G_\Gamma$ and $q_1,\dots,q_r \in \mathcal{P}^\Gamma$
with $\|1 - \sum_{k=1}^r z^{\beta^k} q_k\|_K < 1$;
(iv) $K$ is contained in a bounded sparse polyhedron;
(v) there exists a finitely generated monomial subalgebra $\mathcal{B}_0 \subset \mathcal{P}^\Gamma$
such that $\widehat{K}^{\mathcal{B}_0}$ is compact. -/
theorem finite_stage_tfae {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hne : K.Nonempty) (hK : IsCompact K)
    (hconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K) :
    List.TFAE [
      HasOkaWeilProperty Γ hΓ.zero_mem K,
      ∀ ψ : WeakDual.characterSpace ℂ (uniformClosureAlg (polyCone Γ hΓ.zero_mem) hK),
        ∃ z, ∃ hz : z ∈ K,
          ∀ f : uniformClosureAlg (polyCone Γ hΓ.zero_mem) hK, ψ f = f.1 ⟨z, hz⟩,
      ∃ (r : ℕ) (β : Fin r → (Fin n →₀ ℕ)) (q : Fin r → MvPolynomial (Fin n) ℂ),
        (∀ k, β k ∈ goodExponentsCone Γ hΓ.zero_mem) ∧
        (∀ k, q k ∈ polyCone Γ hΓ.zero_mem) ∧
        ∀ z ∈ K, ‖1 - ∑ k, eval z (monomial (β k) (1 : ℂ)) * eval z (q k)‖ < 1,
      ∃ D : Set (Fin n → ℂ),
        IsSparsePolyhedronAround Γ hΓ.zero_mem K D ∧ Bornology.IsBounded D,
      ∃ B₀ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ),
        IsFGMonomialAlgebra B₀ ∧ B₀ ≤ polyCone Γ hΓ.zero_mem ∧ IsCompact (algHull B₀ K)
    ] := by
  tfae_have 1 → 2 := characterSpace_uniformClosureAlg_eq_eval_of_hasOkaWeilProperty hne hK hconv
  tfae_have 2 → 3 := exists_corona_of_characterSpace_eq_eval hΓ hK hconv
  tfae_have 3 → 4 := by
    rintro ⟨r, β, q, hβ, hq, hcert⟩
    exact exists_bounded_sparsePolyhedron_of_corona hΓ hne hK hβ hq hcert
  tfae_have 4 → 5 := by
    rintro ⟨D, hD, hD_bdd⟩
    exact exists_fg_compact_algHull_of_bounded_sparsePolyhedron hΓ hK hD hD_bdd
  tfae_have 5 → 1 := hasOkaWeilProperty_of_exists_fg_compact_algHull hΓ hK hconv
  tfae_finish

/-- Equivalence `(i) ↔ (v)` of Theorem 4.1. -/
theorem hasOkaWeilProperty_iff_exists_fg_compact_algHull
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hne : K.Nonempty) (hK : IsCompact K)
    (hconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K) :
    HasOkaWeilProperty Γ hΓ.zero_mem K ↔
      ∃ B₀ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ),
        IsFGMonomialAlgebra B₀ ∧ B₀ ≤ polyCone Γ hΓ.zero_mem ∧ IsCompact (algHull B₀ K) :=
  (finite_stage_tfae hΓ hne hK hconv).out 1 5

/-- Equivalence `(i) ↔ (iii)` of Theorem 4.1. -/
theorem hasOkaWeilProperty_iff_exists_corona_certificate
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hne : K.Nonempty) (hK : IsCompact K)
    (hconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K) :
    HasOkaWeilProperty Γ hΓ.zero_mem K ↔
      ∃ (r : ℕ) (β : Fin r → (Fin n →₀ ℕ)) (q : Fin r → MvPolynomial (Fin n) ℂ),
        (∀ k, β k ∈ goodExponentsCone Γ hΓ.zero_mem) ∧
        (∀ k, q k ∈ polyCone Γ hΓ.zero_mem) ∧
        ∀ z ∈ K, ‖1 - ∑ k, eval z (monomial (β k) (1 : ℂ)) * eval z (q k)‖ < 1 :=
  (finite_stage_tfae hΓ hne hK hconv).out 1 3

/-- Equivalence `(i) ↔ (iv)` of Theorem 4.1. -/
theorem hasOkaWeilProperty_iff_exists_bounded_sparsePolyhedron
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hne : K.Nonempty) (hK : IsCompact K)
    (hconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K) :
    HasOkaWeilProperty Γ hΓ.zero_mem K ↔
      ∃ D : Set (Fin n → ℂ),
        IsSparsePolyhedronAround Γ hΓ.zero_mem K D ∧ Bornology.IsBounded D :=
  (finite_stage_tfae hΓ hne hK hconv).out 1 4

/-- **Theorem 4.1 (`\label{thm:B}`, final assertion)**: If the equivalent finite-stage conditions
hold on a nonempty compact $\Gamma$-convex set $K \subset \mathbb{C}^n$, then every open
neighbourhood $\Omega \supset K$ contains a bounded sparse polyhedron $D'$ around $K$ with
$\overline{D'} \subset \Omega$. -/
theorem exists_bounded_sparsePolyhedron_subset
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hne : K.Nonempty) (hK : IsCompact K)
    (hconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K)
    (how : HasOkaWeilProperty Γ hΓ.zero_mem K)
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ D' : Set (Fin n → ℂ),
      IsSparsePolyhedronAround Γ hΓ.zero_mem K D' ∧ Bornology.IsBounded D' ∧ closure D' ⊆ Ω := by
  classical
  obtain ⟨D, hD, hD_bdd⟩ :=
    (hasOkaWeilProperty_iff_exists_bounded_sparsePolyhedron hΓ hne hK hconv).mp how
  obtain ⟨N₀, p₀, c₀, hp₀, hc₀_pos, hK₀_lt, hD_eq⟩ := hD
  let C_rem : Set (Fin n → ℂ) := closure D \ Ω
  have hC_cpt : IsCompact C_rem := hD_bdd.isCompact_closure.diff hΩ
  have hex_sep : ∀ w ∈ C_rem, ∃ (pw : MvPolynomial (Fin n) ℂ) (tw : ℝ),
      pw ∈ polyCone Γ hΓ.zero_mem ∧ 0 < tw ∧
      (∀ z ∈ K, ‖eval z pw‖ < tw) ∧ tw < ‖eval w pw‖ := by
    intro w hw
    have hwK : w ∉ K := fun hwK ↦ hw.2 (hKΩ hwK)
    rw [← hconv, mem_algHull_iff] at hwK
    push Not at hwK
    obtain ⟨pw, hpw, cw, hcw_le, hcw_lt⟩ := hwK
    obtain ⟨z₀, hz₀⟩ := hne
    have hcw0 : 0 ≤ cw := (norm_nonneg _).trans (hcw_le z₀ hz₀)
    refine ⟨pw, (cw + ‖eval w pw‖) / 2, hpw, by linarith,
      fun z hz ↦ (hcw_le z hz).trans_lt (by linarith), by linarith⟩
  choose pw tw hpw_mem htw_pos htw_K htw_w using fun w : C_rem ↦ hex_sep w.1 w.2
  have hC_cov : C_rem ⊆ ⋃ w : C_rem, {z : Fin n → ℂ | tw w < ‖eval z (pw w)‖} := by
    intro w hw
    exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, htw_w ⟨w, hw⟩⟩
  obtain ⟨F, hF_cov⟩ := hC_cpt.elim_finite_subcover
    (fun w : C_rem ↦ {z : Fin n → ℂ | tw w < ‖eval z (pw w)‖})
    (fun w ↦ isOpen_lt continuous_const (continuous_eval (pw w)).norm) hC_cov
  let m : ℕ := F.card
  let p₁ : Fin m → MvPolynomial (Fin n) ℂ := fun i ↦ pw (F.equivFin.symm i).1
  let t₁ : Fin m → ℝ := fun i ↦ tw (F.equivFin.symm i).1
  let p' : Fin (N₀ + m) → MvPolynomial (Fin n) ℂ := Fin.addCases p₀ p₁
  let c' : Fin (N₀ + m) → ℝ := Fin.addCases c₀ t₁
  let D' : Set (Fin n → ℂ) := {z | ∀ idx : Fin (N₀ + m), ‖eval z (p' idx)‖ < c' idx}
  have hD'_sparse : IsSparsePolyhedronAround Γ hΓ.zero_mem K D' := by
    refine ⟨N₀ + m, p', c', fun idx ↦ ?_, fun idx ↦ ?_, fun idx w hw ↦ ?_, rfl⟩
    · induction idx using Fin.addCases with
      | left j => simpa [p'] using hp₀ j
      | right i => simpa [p', p₁] using hpw_mem _
    · induction idx using Fin.addCases with
      | left j => simpa [c'] using hc₀_pos j
      | right i => simpa [c', t₁] using htw_pos _
    · induction idx using Fin.addCases with
      | left j => simpa [p', c'] using hK₀_lt j w hw
      | right i => simpa [p', c', p₁, t₁] using htw_K _ w hw
  have hD'_sub_D : D' ⊆ D := by
    intro z hz
    rw [hD_eq]
    intro j
    simpa [p', c', Fin.addCases_left] using hz (Fin.castAdd m j)
  have hD'_cl_sub : closure D' ⊆ Ω := by
    intro w hw
    have hw_clD : w ∈ closure D := closure_mono hD'_sub_D hw
    by_contra hw_not
    obtain ⟨u, huF, hwu⟩ := mem_iUnion₂.1 (hF_cov ⟨hw_clD, hw_not⟩)
    let i : Fin m := F.equivFin ⟨u, huF⟩
    have hD'_le_i : D' ⊆ {z | ‖eval z (p₁ i)‖ ≤ t₁ i} := by
      intro z hz
      have hlt := hz (Fin.natAdd N₀ i)
      simp only [p', c', Fin.addCases_right] at hlt
      exact hlt.le
    have hcl_le : closure D' ⊆ {z | ‖eval z (p₁ i)‖ ≤ t₁ i} :=
      (isClosed_le (continuous_eval (p₁ i)).norm continuous_const).closure_subset_iff.mpr hD'_le_i
    have hw_le : ‖eval w (p₁ i)‖ ≤ t₁ i := hcl_le hw
    have hwu' : t₁ i < ‖eval w (p₁ i)‖ := by
      simpa [p₁, t₁, i] using hwu
    linarith
  exact ⟨D', hD'_sparse, hD_bdd.subset hD'_sub_D, hD'_cl_sub⟩

end TheoremB

/-! ### Remarks 4.2 and 4.3 -/

section NonconvexAndOpenRemarks

variable {n : ℕ}

/-- **Remark 4.2 (`\label{rem:nonconvex}`, supremum norm identity)**: For any set
$K \subset \mathbb{C}^n$, $H = \widehat{K}^\Gamma$, and $p \in \mathcal{P}^\Gamma$,
$\|p\|_H = \|p\|_K$. -/
theorem algHull_sup_bound_iff {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    (K : Set (Fin n → ℂ)) {p : MvPolynomial (Fin n) ℂ}
    (hp : p ∈ polyCone Γ hΓ.zero_mem) (c : ℝ) :
    (∀ z ∈ algHull (polyCone Γ hΓ.zero_mem) K, ‖eval z p‖ ≤ c) ↔ (∀ z ∈ K, ‖eval z p‖ ≤ c) :=
  ⟨fun h z hz ↦ h z (subset_algHull (polyCone Γ hΓ.zero_mem) K hz),
   fun h _z hz ↦ (mem_algHull_iff.mp hz) p hp c h⟩

/-- **Remark 4.2 (`\label{rem:nonconvex}`, equivalence of conditions (iii)--(v))**: For any
compact set $K \subset \mathbb{C}^n$ and $H = \widehat{K}^\Gamma$, conditions (iii), (iv), and (v)
of Theorem 4.1 hold for $K$ if and only if they hold for $H$. -/
theorem algHull_finite_stage_conditions_iff
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) :
    let H := algHull (polyCone Γ hΓ.zero_mem) K
    ((∃ (r : ℕ) (β : Fin r → (Fin n →₀ ℕ)) (q : Fin r → MvPolynomial (Fin n) ℂ),
        (∀ k, β k ∈ goodExponentsCone Γ hΓ.zero_mem) ∧
        (∀ k, q k ∈ polyCone Γ hΓ.zero_mem) ∧
        ∀ z ∈ K, ‖1 - ∑ k, eval z (monomial (β k) (1 : ℂ)) * eval z (q k)‖ < 1) ↔
      (∃ (r : ℕ) (β : Fin r → (Fin n →₀ ℕ)) (q : Fin r → MvPolynomial (Fin n) ℂ),
        (∀ k, β k ∈ goodExponentsCone Γ hΓ.zero_mem) ∧
        (∀ k, q k ∈ polyCone Γ hΓ.zero_mem) ∧
        ∀ z ∈ H, ‖1 - ∑ k, eval z (monomial (β k) (1 : ℂ)) * eval z (q k)‖ < 1)) ∧
    ((∃ D : Set (Fin n → ℂ),
        IsSparsePolyhedronAround Γ hΓ.zero_mem K D ∧ Bornology.IsBounded D) ↔
      (∃ D : Set (Fin n → ℂ),
        IsSparsePolyhedronAround Γ hΓ.zero_mem H D ∧ Bornology.IsBounded D)) ∧
    ((∃ B₀ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ),
        IsFGMonomialAlgebra B₀ ∧ B₀ ≤ polyCone Γ hΓ.zero_mem ∧ IsCompact (algHull B₀ K)) ↔
      (∃ B₀ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ),
        IsFGMonomialAlgebra B₀ ∧ B₀ ≤ polyCone Γ hΓ.zero_mem ∧ IsCompact (algHull B₀ H))) := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let B := polyCone Γ hΓ.zero_mem
  let H := algHull B K
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨r, β, q, hβ, hq, hcert⟩
      refine ⟨r, β, q, hβ, hq, ?_⟩
      rcases K.eq_empty_or_nonempty with rfl | hne
      · intro _ hw
        rw [algHull_empty_eq_empty] at hw
        exact False.elim hw
      · let P : MvPolynomial (Fin n) ℂ := 1 - ∑ k : Fin r, monomial (β k) (1 : ℂ) * q k
        have hP_mem : P ∈ B := Subalgebra.sub_mem _ B.one_mem
          (Subalgebra.sum_mem _ fun k _ ↦
            Subalgebra.mul_mem _ (mem_goodExponents_iff.mp (hβ k)).1 (hq k))
        have hP_lt : ‖restrictPoly K P‖ < 1 := by
          refine norm_restrictPoly_lt_of_forall_lt hne hK P fun z hz ↦ ?_
          simpa [P, map_sub, map_one, eval_sum, map_mul] using hcert z hz
        have hH_le : ∀ z ∈ H, ‖eval z P‖ ≤ ‖restrictPoly K P‖ :=
          (algHull_sup_bound_iff hΓ K hP_mem ‖restrictPoly K P‖).mpr
            fun w hw ↦ ContinuousMap.norm_coe_le_norm (restrictPoly K P) ⟨w, hw⟩
        intro z hzH
        have hlt := (hH_le z hzH).trans_lt hP_lt
        simpa [P, map_sub, map_one, eval_sum, map_mul] using hlt
    · rintro ⟨r, β, q, hβ, hq, hcert⟩
      exact ⟨r, β, q, hβ, hq, fun z hzK ↦ hcert z (subset_algHull B K hzK)⟩
  · constructor
    · rintro ⟨D, ⟨N, p, c, hp, hc_pos, hK_lt, hD_eq⟩, hD_bdd⟩
      refine ⟨D, ⟨N, p, c, hp, hc_pos, fun j w hwH ↦ ?_, hD_eq⟩, hD_bdd⟩
      rcases K.eq_empty_or_nonempty with rfl | hne
      · rw [algHull_empty_eq_empty] at hwH
        exact False.elim hwH
      · have hmj_lt : ‖restrictPoly K (p j)‖ < c j :=
          norm_restrictPoly_lt_of_forall_lt hne hK (p j) (hK_lt j)
        have hle := ((algHull_sup_bound_iff hΓ K (hp j) ‖restrictPoly K (p j)‖).mpr
          fun u hu ↦ ContinuousMap.norm_coe_le_norm (restrictPoly K (p j)) ⟨u, hu⟩) w hwH
        exact hle.trans_lt hmj_lt
    · rintro ⟨D, ⟨N, p, c, hp, hc_pos, hH_lt, hD_eq⟩, hD_bdd⟩
      exact ⟨D, ⟨N, p, c, hp, hc_pos, fun j w hwK ↦ hH_lt j w (subset_algHull B K hwK), hD_eq⟩,
        hD_bdd⟩
  · have hhull_eq : ∀ B₀ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ),
        B₀ ≤ B → algHull B₀ H = algHull B₀ K := by
      intro B₀ hB₀_le
      refine le_antisymm ?_ (algHull_mono (subset_algHull B K))
      calc algHull B₀ (algHull B K)
          ⊆ algHull B₀ (algHull B₀ K) := algHull_mono (algHull_anti hB₀_le K)
        _ = algHull B₀ K := algHull_algHull B₀ K
    exact ⟨fun ⟨B₀, hfg, hle, hcpt⟩ ↦ ⟨B₀, hfg, hle, by rwa [hhull_eq B₀ hle]⟩,
      fun ⟨B₀, hfg, hle, hcpt⟩ ↦ ⟨B₀, hfg, hle, by rwa [← hhull_eq B₀ hle]⟩⟩

/-- **Remark 4.2 (`\label{rem:nonconvex}`, compactness and Oka--Weil on the hull)**: For any
compact set $K \subset \mathbb{C}^n$, if condition (v) holds for $K$ (namely there is a finitely
generated monomial subalgebra $\mathcal{B}_0 \subset \mathcal{P}^\Gamma$ with
$\widehat{K}^{\mathcal{B}_0}$ compact), then $H = \widehat{K}^\Gamma$ is compact and the
Oka--Weil property holds on $H$. -/
theorem isCompact_algHull_and_okaWeil_of_exists_fg_compact_algHull
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hB₀ : ∃ B₀ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ),
      IsFGMonomialAlgebra B₀ ∧ B₀ ≤ polyCone Γ hΓ.zero_mem ∧ IsCompact (algHull B₀ K)) :
    IsCompact (algHull (polyCone Γ hΓ.zero_mem) K) ∧
      HasOkaWeilProperty Γ hΓ.zero_mem (algHull (polyCone Γ hΓ.zero_mem) K) := by
  let B := polyCone Γ hΓ.zero_mem
  let H := algHull B K
  obtain ⟨B₀, hB₀_fg, hB₀_le, hB₀_cpt⟩ := hB₀
  have hH_cpt : IsCompact H :=
    hB₀_cpt.of_isClosed_subset (isClosed_algHull B K) (algHull_anti hB₀_le K)
  have hB₀_H : ∃ B₀' : Subalgebra ℂ (MvPolynomial (Fin n) ℂ),
      IsFGMonomialAlgebra B₀' ∧ B₀' ≤ B ∧ IsCompact (algHull B₀' H) :=
    ((algHull_finite_stage_conditions_iff hΓ hK).2.2).mp ⟨B₀, hB₀_fg, hB₀_le, hB₀_cpt⟩
  exact ⟨hH_cpt,
    hasOkaWeilProperty_of_exists_fg_compact_algHull hΓ hH_cpt (algHull_algHull B K) hB₀_H⟩

/-- **Remark 4.3 (`\label{rem:open}`, character localization on good monomials)**: Let
$K \subset \mathbb{C}^n$ be compact and $\Gamma$-convex. Any character $\psi$ of $A_\Gamma(K)$
that does not vanish on $z^\beta|_K$ for some good exponent $\beta \in G_\Gamma$ is evaluation
at a point of $K$. -/
theorem characterSpace_eq_eval_of_exists_goodExponents_ne_zero
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K)
    (ψ : WeakDual.characterSpace ℂ (uniformClosureAlg (polyCone Γ hΓ.zero_mem) hK))
    {β : Fin n →₀ ℕ} (hβ : β ∈ goodExponentsCone Γ hΓ.zero_mem)
    (hψβ : ψ ⟨restrictPoly K (monomial β (1 : ℂ)),
      subset_closure (Subalgebra.mem_map.mpr
        ⟨monomial β (1 : ℂ), (mem_goodExponents_iff.mp hβ).1, rfl⟩)⟩ ≠ 0) :
    ∃ z, ∃ hz : z ∈ K,
      ∀ f : uniformClosureAlg (polyCone Γ hΓ.zero_mem) hK, ψ f = f.1 ⟨z, hz⟩ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let B := polyCone Γ hΓ.zero_mem
  let A := uniformClosureAlg B hK
  have : CompleteSpace A :=
    (isClosed_closure : IsClosed (A : Set C(K, ℂ))).completeSpace_coe
  have hB_sub : ∀ b ∈ B, restrictPoly K b ∈ A :=
    fun b hb ↦ subset_closure (Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩)
  let ψ_hom : A →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.toAlgHom ψ
  let φ : B →ₐ[ℂ] ℂ :=
    { toFun := fun b ↦ ψ_hom ⟨restrictPoly K b.1, hB_sub b.1 b.2⟩
      map_one' := by
        have h1 : (⟨restrictPoly K (1 : B).1, hB_sub _ (1 : B).2⟩ : A) = 1 := by
          ext; simp
        rw [h1, map_one]
      map_mul' := fun b₁ b₂ ↦ by
        have hm : (⟨restrictPoly K (b₁ * b₂).1, hB_sub _ (b₁ * b₂).2⟩ : A) =
            ⟨restrictPoly K b₁.1, hB_sub b₁.1 b₁.2⟩ *
              ⟨restrictPoly K b₂.1, hB_sub b₂.1 b₂.2⟩ := by
          ext; simp [map_mul]
        rw [hm, map_mul]
      map_zero' := by
        have h0 : (⟨restrictPoly K (0 : B).1, hB_sub _ (0 : B).2⟩ : A) = 0 := by
          ext; simp
        rw [h0, map_zero]
      map_add' := fun b₁ b₂ ↦ by
        have ha : (⟨restrictPoly K (b₁ + b₂).1, hB_sub _ (b₁ + b₂).2⟩ : A) =
            ⟨restrictPoly K b₁.1, hB_sub b₁.1 b₁.2⟩ +
              ⟨restrictPoly K b₂.1, hB_sub b₂.1 b₂.2⟩ := by
          ext; simp [map_add]
        rw [ha, map_add]
      commutes' := fun c ↦ by
        have hc : (⟨restrictPoly K (algebraMap ℂ B c).1, hB_sub _ (algebraMap ℂ B c).2⟩ : A) =
            algebraMap ℂ A c := by
          ext; simp
        rw [hc, AlgHom.commutes] }
  obtain ⟨_, hφ_eval⟩ := exists_point_eval_eq_of_algHom_monomial_ne_zero
    (isMonomialAlgebra_polyCone Γ hΓ.zero_mem) φ hβ hψβ
  set z : Fin n → ℂ := fun j ↦
    φ ⟨monomial (β + Finsupp.single j 1) (1 : ℂ), (mem_goodExponents_iff.mp hβ).2 j⟩ /
      φ ⟨monomial β (1 : ℂ), (mem_goodExponents_iff.mp hβ).1⟩
  have hneK : K.Nonempty := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · have h10 : (1 : A) = 0 := by ext ⟨_, hz⟩; exact False.elim hz
      have h1 := map_one ψ_hom
      rw [h10, map_zero] at h1
      exact absurd h1 zero_ne_one
    · exact hne
  have hzK : z ∈ K := by
    rw [← hconv, mem_algHull_iff]
    intro b hb c hc
    obtain ⟨w₀, hw₀⟩ := hneK
    have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc w₀ hw₀)
    have h1 : ‖eval z b‖ ≤ ‖(⟨restrictPoly K b, hB_sub b hb⟩ : A)‖ := by
      rw [← hφ_eval b hb]
      exact characterSpace_norm_apply_le ψ ⟨restrictPoly K b, hB_sub b hb⟩
    have h2 : ‖(⟨restrictPoly K b, hB_sub b hb⟩ : A)‖ ≤ c := by
      change ‖restrictPoly K b‖ ≤ c
      rw [ContinuousMap.norm_le _ hc0]
      rintro ⟨w, hw⟩
      exact hc w hw
    exact h1.trans h2
  exact ⟨z, hzK, characterSpace_uniformClosureAlg_eq_eval_of_point hK ψ hzK hφ_eval⟩

/-- **Remark 4.3 (`\label{rem:open}`, failure criterion)**: For a nonempty compact
$\Gamma$-convex set $K \subset \mathbb{C}^n$, the Oka--Weil property fails on $K$ if and only if
$A_\Gamma(K)$ admits a character that annihilates every good monomial $z^\beta$
($\beta \in G_\Gamma$). -/
theorem not_hasOkaWeilProperty_iff_exists_characterSpace_annihilating
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hne : K.Nonempty) (hK : IsCompact K)
    (hconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K) :
    ¬ HasOkaWeilProperty Γ hΓ.zero_mem K ↔
      ∃ ψ : WeakDual.characterSpace ℂ (uniformClosureAlg (polyCone Γ hΓ.zero_mem) hK),
        ∀ β (hβ : β ∈ goodExponentsCone Γ hΓ.zero_mem),
          ψ ⟨restrictPoly K (monomial β (1 : ℂ)),
            subset_closure (Subalgebra.mem_map.mpr
              ⟨monomial β (1 : ℂ), (mem_goodExponents_iff.mp hβ).1, rfl⟩)⟩ = 0 := by
  have h12 := (finite_stage_tfae hΓ hne hK hconv).out 1 2
  rw [h12]
  push Not
  constructor
  · rintro ⟨ψ, hψ_not⟩
    refine ⟨ψ, fun β hβ ↦ ?_⟩
    by_contra hne_β
    obtain ⟨z, hzK, hψz⟩ :=
      characterSpace_eq_eval_of_exists_goodExponents_ne_zero hΓ hK hconv ψ hβ hne_β
    obtain ⟨f, hf_ne⟩ := hψ_not z hzK
    exact hf_ne (hψz f)
  · rintro ⟨ψ, hψ_zero⟩
    refine ⟨ψ, fun z hzK ↦ ?_⟩
    obtain ⟨β, hβ, hβz⟩ :=
      mem_goodLocusCone_iff.mp (subset_goodLocus_of_isAlgConvex hΓ hK hconv hzK)
    refine ⟨⟨restrictPoly K (monomial β (1 : ℂ)), subset_closure (Subalgebra.mem_map.mpr
      ⟨monomial β (1 : ℂ), (mem_goodExponents_iff.mp hβ).1, rfl⟩)⟩, ?_⟩
    rw [hψ_zero β hβ]
    exact Ne.symm hβz

end NonconvexAndOpenRemarks

/-! ### Example 4.4: Synthesis on the Non-Polyhedral Cone `Γ₀` -/

section CertificateExampleSynthesis

/-- The four generating exponents `(1,0,0)`, `(0,1,0)`, `(1,0,1)`, `(0,1,1)` of
$\mathcal{B} = \mathbb{C}[z_1, z_2, z_1 z_3, z_2 z_3]$ in Example 4.4. -/
noncomputable def certificateBaseExponents : Fin 4 → (Fin 3 →₀ ℕ) :=
  ![Finsupp.single 0 1, Finsupp.single 1 1,
    Finsupp.single 0 1 + Finsupp.single 2 1,
    Finsupp.single 1 1 + Finsupp.single 2 1]

/-- The finitely generated monomial subalgebra
$\mathcal{B} = \mathbb{C}[z_1, z_2, z_1 z_3, z_2 z_3] \subset \mathcal{P}^{\Gamma_0}$
of Example 4.4. -/
noncomputable def certificateBaseAlgebra : Subalgebra ℂ (MvPolynomial (Fin 3) ℂ) :=
  Algebra.adjoin ℂ (Set.range fun i : Fin 4 ↦ monomial (certificateBaseExponents i) (1 : ℂ))

/-- `certificateBaseAlgebra` is a finitely generated monomial algebra. -/
theorem isFGMonomialAlgebra_certificateBaseAlgebra :
    IsFGMonomialAlgebra certificateBaseAlgebra :=
  ⟨4, certificateBaseExponents, rfl⟩

/-- `certificateBaseAlgebra` is contained in `𝒫^{Γ₀}`. -/
theorem certificateBaseAlgebra_le_polyCone :
    certificateBaseAlgebra ≤ polyCone certificateCone zero_mem_certificateCone := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  refine monomial_mem_polyCone ?_ 1
  fin_cases i <;>
    exact ⟨by simp [certificateBaseExponents], by simp [certificateBaseExponents],
      by simp [certificateBaseExponents], by simp [certificateBaseExponents]⟩

private lemma exp_tail_bound_certificate {M : ℝ} (u : ℂ) (hu : ‖u‖ ≤ M) (N : ℕ) :
    ‖NormedSpace.exp u - ∑ k ∈ Finset.range N, u ^ k / (k.factorial : ℂ)‖ ≤
      NormedSpace.exp M - ∑ k ∈ Finset.range N, M ^ k / (k.factorial : ℝ) := by
  have hu_sum := NormedSpace.expSeries_div_hasSum_exp u
  have hM_sum := NormedSpace.expSeries_div_hasSum_exp M
  have hu_eq : NormedSpace.exp u - ∑ k ∈ Finset.range N, u ^ k / (k.factorial : ℂ) =
      ∑' k : ℕ, u ^ (k + N) / ((k + N).factorial : ℂ) := by
    rw [← hu_sum.tsum_eq, ← hu_sum.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hM_eq : NormedSpace.exp M - ∑ k ∈ Finset.range N, M ^ k / (k.factorial : ℝ) =
      ∑' k : ℕ, M ^ (k + N) / ((k + N).factorial : ℝ) := by
    rw [← hM_sum.tsum_eq, ← hM_sum.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
  rw [hu_eq, hM_eq]
  have hterm_le (k : ℕ) :
      ‖u ^ (k + N) / ((k + N).factorial : ℂ)‖ ≤ M ^ (k + N) / ((k + N).factorial : ℝ) := by
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu _) (Nat.cast_nonneg _)
  have hsum_M : Summable fun k : ℕ ↦ M ^ (k + N) / ((k + N).factorial : ℝ) :=
    (summable_nat_add_iff N).2 hM_sum.summable
  have hsum_norm : Summable fun k : ℕ ↦ ‖u ^ (k + N) / ((k + N).factorial : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_M
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_le hsum_M)

/-- **Example 4.4 (`\label{ex:certificate}`, $\mathcal{B}$-convexity)**: For $r \ge 0$ and
$s \in \mathbb{R}$ (generalizing the standing $s > 0$ parameter), $K_{r,s}$ is $\mathcal{B}$-convex
for $\mathcal{B} = \mathbb{C}[z_1, z_2, z_1 z_3, z_2 z_3]$, verifying condition (v) of Theorem 4.1.
-/
theorem algHull_certificateBaseAlgebra_eq {r s : ℝ} (hr0 : 0 ≤ r) :
    algHull certificateBaseAlgebra (certificateK r s) = certificateK r s := by
  refine (subset_algHull _ _).antisymm' fun z hz ↦ ?_
  have hprod_bound (idx : Fin 2) (hmem_j : ∀ w ∈ certificateK r s, ‖w idx.castSucc * w 2‖ ≤ s) :
      ‖z idx.castSucc * z 2‖ ≤ s := by
    let α := Finsupp.single idx.castSucc 1 + Finsupp.single (2 : Fin 3) 1
    have hα_mem : monomial α (1 : ℂ) ∈ certificateBaseAlgebra := by
      fin_cases idx
      · exact Algebra.subset_adjoin ⟨2, rfl⟩
      · exact Algebra.subset_adjoin ⟨3, rfl⟩
    have hev (w : Fin 3 → ℂ) : eval w (monomial α (1 : ℂ)) = w idx.castSucc * w 2 := by
      rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three]
      fin_cases idx <;> simp [α]
    have hb := (mem_algHull_iff.mp hz) _ hα_mem s fun w hw ↦ by rw [hev]; exact hmem_j w hw
    rwa [hev] at hb
  refine ⟨?_, hprod_bound 0 fun _ hw ↦ hw.2.1, hprod_bound 1 fun _ hw ↦ hw.2.2⟩
  by_contra hgt
  push Not at hgt
  set D : ℝ := ‖z 0 - 1‖ ^ 2 + ‖z 1 - 1‖ ^ 2
  have hDpos : 0 < D := lt_of_le_of_lt (sq_nonneg r) hgt
  let Lpoly : MvPolynomial (Fin 3) ℂ :=
    C (star (z 0 - 1)) * (X 0 - 1) + C (star (z 1 - 1)) * (X 1 - 1)
  have hLpoly_mem : Lpoly ∈ certificateBaseAlgebra := by
    have hX0 : X (0 : Fin 3) ∈ certificateBaseAlgebra := by
      rw [X]; exact Algebra.subset_adjoin ⟨0, rfl⟩
    have hX1 : X (1 : Fin 3) ∈ certificateBaseAlgebra := by
      rw [X]; exact Algebra.subset_adjoin ⟨1, rfl⟩
    exact Subalgebra.add_mem _
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.sub_mem _ hX0 (Subalgebra.one_mem _)))
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.sub_mem _ hX1 (Subalgebra.one_mem _)))
  have hLz : eval z Lpoly = (D : ℂ) := by
    have hstar (u : ℂ) : star u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    simp only [Lpoly, map_add, map_mul, map_sub, map_one, eval_C, eval_X, hstar, D,
      Complex.ofReal_add]
  have hLw_norm : ∀ w ∈ certificateK r s, ‖eval w Lpoly‖ ≤ Real.sqrt D * r := by
    intro w hw
    have htri : ‖eval w Lpoly‖ ≤ ‖z 0 - 1‖ * ‖w 0 - 1‖ + ‖z 1 - 1‖ * ‖w 1 - 1‖ := by
      rw [show eval w Lpoly = star (z 0 - 1) * (w 0 - 1) + star (z 1 - 1) * (w 1 - 1) by
        simp [Lpoly]]
      exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, norm_star, norm_star])
    have hcs : (‖z 0 - 1‖ * ‖w 0 - 1‖ + ‖z 1 - 1‖ * ‖w 1 - 1‖) ^ 2 ≤ (Real.sqrt D * r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hDpos.le]
      exact (by nlinarith [sq_nonneg (‖z 0 - 1‖ * ‖w 1 - 1‖ - ‖z 1 - 1‖ * ‖w 0 - 1‖)] :
        _ ≤ (‖z 0 - 1‖ ^ 2 + ‖z 1 - 1‖ ^ 2) * (‖w 0 - 1‖ ^ 2 + ‖w 1 - 1‖ ^ 2)).trans
        (mul_le_mul_of_nonneg_left hw.1 hDpos.le)
    have hle : ‖z 0 - 1‖ * ‖w 0 - 1‖ + ‖z 1 - 1‖ * ‖w 1 - 1‖ ≤ Real.sqrt D * r := by
      nlinarith [mul_nonneg (norm_nonneg (z 0 - 1)) (norm_nonneg (w 0 - 1)),
        mul_nonneg (norm_nonneg (z 1 - 1)) (norm_nonneg (w 1 - 1)),
        mul_nonneg (Real.sqrt_nonneg D) hr0]
    exact htri.trans hle
  have hstrict : Real.sqrt D * r < D := by
    have hlt_sqrt : r < Real.sqrt D := by
      rw [← Real.sqrt_sq hr0]
      exact Real.sqrt_lt_sqrt (sq_nonneg r) hgt
    have h1 := mul_lt_mul_of_pos_left hlt_sqrt (Real.sqrt_pos.2 hDpos)
    rwa [Real.mul_self_sqrt hDpos.le] at h1
  let M : ℝ := max D (Real.sqrt D * r) + 1
  let gap : ℝ := Real.exp D - Real.exp (Real.sqrt D * r)
  have hgap : 0 < gap := sub_pos.2 (Real.exp_lt_exp.2 hstrict)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ((tendsto_const_nhds (x := NormedSpace.exp M)).sub
    (NormedSpace.expSeries_div_hasSum_exp M).tendsto_sum_nat)) (gap / 3) (by positivity)
  have hN_le : NormedSpace.exp M - ∑ k ∈ Finset.range N, M ^ k / (k.factorial : ℝ) < gap / 3 := by
    have h0 := hN N le_rfl
    rw [Real.dist_eq, sub_self, sub_zero, abs_of_nonneg] at h0
    · exact h0
    · exact (norm_nonneg _).trans
        (exp_tail_bound_certificate 0 (by simpa [M] using (by positivity : 0 ≤ M)) N)
  let PN : MvPolynomial (Fin 3) ℂ := ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • Lpoly ^ k
  have hexp_approx (w : Fin 3 → ℂ) (hwM : ‖eval w Lpoly‖ ≤ M) :
      ‖Complex.exp (eval w Lpoly) - eval w PN‖ ≤ gap / 3 := by
    have hev : eval w PN = ∑ k ∈ Finset.range N, (eval w Lpoly) ^ k / (k.factorial : ℂ) := by
      simp only [PN, eval_sum, MvPolynomial.smul_eq_C_mul, map_mul, eval_C, map_pow,
        div_eq_mul_inv, mul_comm]
    rw [hev, Complex.exp_eq_exp_ℂ]
    exact (exp_tail_bound_certificate (eval w Lpoly) hwM N).trans hN_le.le
  have hz_lower : Real.exp D - gap / 3 ≤ ‖eval z PN‖ := by
    have hzM : ‖eval z Lpoly‖ ≤ M := by
      rw [hLz, Complex.norm_real, Real.norm_of_nonneg hDpos.le]
      dsimp [M]
      linarith [le_max_left D (Real.sqrt D * r)]
    have hdiff := hexp_approx z hzM
    rw [hLz, ← Complex.ofReal_exp] at hdiff
    have htri := norm_sub_norm_le ((Real.exp D : ℂ)) (eval z PN)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos D).le] at htri
    linarith
  have hw_upper : ∀ w ∈ certificateK r s, ‖eval w PN‖ ≤ Real.exp (Real.sqrt D * r) + gap / 3 := by
    intro w hw
    have hwM : ‖eval w Lpoly‖ ≤ M := by
      have := hLw_norm w hw
      dsimp [M]
      linarith [le_max_right D (Real.sqrt D * r)]
    have hdiff := hexp_approx w hwM
    have htri := norm_sub_norm_le (eval w PN) (Complex.exp (eval w Lpoly))
    rw [norm_sub_rev] at htri
    have hexp_le : ‖Complex.exp (eval w Lpoly)‖ ≤ Real.exp (Real.sqrt D * r) := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      exact (Complex.re_le_norm _).trans (hLw_norm w hw)
    linarith
  have hz_le_c := (mem_algHull_iff.mp hz) PN
    (Subalgebra.sum_mem _ fun k _ ↦ Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hLpoly_mem k) _)
    (Real.exp (Real.sqrt D * r) + gap / 3) hw_upper
  dsimp [gap] at hz_lower hz_le_c
  linarith

/-- **Example 4.4 (`\label{ex:certificate}`, $\Gamma_0$-convexity)**: For $r \ge 0$ and
$s \in \mathbb{R}$ (generalizing the standing $s > 0$ parameter), $K_{r,s}$ is $\Gamma_0$-convex. -/
theorem isAlgConvex_certificateK {r s : ℝ} (hr0 : 0 ≤ r) :
    IsAlgConvex (polyCone certificateCone zero_mem_certificateCone) (certificateK r s) :=
  le_antisymm
    ((algHull_anti certificateBaseAlgebra_le_polyCone (certificateK r s)).trans
      (algHull_certificateBaseAlgebra_eq hr0).le)
    (subset_algHull _ _)

/-- **Example 4.4 (`\label{ex:certificate}`, explicit corona certificate)**: For
$0 \le r < \sqrt{2}$ and $s > 0$, $\beta^1 = e_1$, $\beta^2 = e_2 \in G_{\Gamma_0}$ and
$q_1 = q_2 = \tfrac{1}{2}$ satisfy $\|1 - \sum_{k=1}^2 z^{\beta^k} q_k\|_{K_{r,s}} < 1$,
verifying condition (iii) of Theorem 4.1. -/
theorem exists_corona_certificate_certificateK {r s : ℝ} (hr0 : 0 ≤ r) (hr2 : r < Real.sqrt 2) :
    ∃ (m : ℕ) (β : Fin m → (Fin 3 →₀ ℕ)) (q : Fin m → MvPolynomial (Fin 3) ℂ),
      (∀ k, β k ∈ goodExponentsCone certificateCone zero_mem_certificateCone) ∧
      (∀ k, q k ∈ polyCone certificateCone zero_mem_certificateCone) ∧
      ∀ z ∈ certificateK r s, ‖1 - ∑ k, eval z (monomial (β k) (1 : ℂ)) * eval z (q k)‖ < 1 := by
  refine ⟨2, ![Finsupp.single (0 : Fin 3) 1, Finsupp.single (1 : Fin 3) 1],
    ![C (1 / 2 : ℂ), C (1 / 2 : ℂ)], fun k ↦ ?_, fun k ↦ ?_, fun z hz ↦ ?_⟩
  · fin_cases k
    · exact e0_mem_goodExponentsCone_certificateCone
    · exact e1_mem_goodExponentsCone_certificateCone
  · fin_cases k <;> exact (polyCone certificateCone zero_mem_certificateCone).algebraMap_mem _
  · have hsum : (∑ k : Fin 2, eval z (monomial (![Finsupp.single (0 : Fin 3) 1,
        Finsupp.single (1 : Fin 3) 1] k) (1 : ℂ)) *
        eval z (![C (1 / 2 : ℂ), C (1 / 2 : ℂ)] k)) = (z 0 + z 1) / 2 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eval_C]
      rw [← X, ← X, eval_X, eval_X]
      ring
    rw [hsum]
    have hbd := certificateK_norm_bound hr0 hr2 hz
    exact hbd.1.trans_lt hbd.2

/-- **Example 4.4 (`\label{ex:certificate}`, main synthesis)**: For $1 < r < \sqrt{2}$ and $s > 0$,
the Oka--Weil approximation property for $\mathcal{P}^{\Gamma_0}$ holds on the compact
$\Gamma_0$-convex set $K_{r,s}$. -/
theorem hasOkaWeilProperty_certificateK {r s : ℝ}
    (hr1 : 1 < r) (hr2 : r < Real.sqrt 2) (hs : 0 < s) :
    HasOkaWeilProperty certificateCone zero_mem_certificateCone (certificateK r s) := by
  have hr0 : 0 ≤ r := (zero_lt_one.trans hr1).le
  have hne : (certificateK r s).Nonempty :=
    ⟨![0, 1, 0], (certificateK_meets_hyperplanes_and_avoids_axis hr1 hr2 hs).1⟩
  have hK : IsCompact (certificateK r s) := isCompact_certificateK hr0 hr2 hs
  have hconv : IsAlgConvex (polyCone certificateCone zero_mem_certificateCone) (certificateK r s) :=
    isAlgConvex_certificateK hr0
  exact (hasOkaWeilProperty_iff_exists_corona_certificate
    isExponentCone_certificateCone hne hK hconv).mpr
    (exists_corona_certificate_certificateK hr0 hr2)

end CertificateExampleSynthesis

end Papers.arxiv_2610_21181
