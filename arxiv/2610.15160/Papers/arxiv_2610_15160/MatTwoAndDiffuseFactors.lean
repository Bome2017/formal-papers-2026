module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Taghavi, "Zero-divisor graphs and
   zero-divisor real rank of $C^*$-algebras", arXiv:2610.15160,
   https://arxiv.org/abs/2610.15160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
public import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Papers.arxiv_2610_15160.CalkinAndBounded

import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import PaperLib.Analysis.OperatorSpace.OperatorSystem
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Positive Zero-Divisor Graphs of $M_2(\mathbb{C})$ and Diffuse Von Neumann Algebras

This module formalizes Proposition 2.1 and the non-Type-I (diffuse) branch of Corollary 2.1
from Section 2 of Ali Taghavi, *"Zero-divisor graphs and zero-divisor real rank of
$C^*$-algebras"* (`arXiv:2610.15160`, `Positive_Graph-ZDRR.tex`, lines 597--698), proved
entirely under standard Lean axioms:

1. **Proposition 2.1 (`exists_pos_smul_starProjection_of_posZeroDivisor_fin_two`,
   `posZeroDivisorGraph_clm_fin_two_adj_iff`,
   `posZeroDivisorGraph_clm_fin_two_reachable_iff`,
   `infinite_connectedComponent_posZeroDivisorGraph_clm_fin_two`,
   `not_connected_posZeroDivisorGraph_clm_fin_two`,
   `infinite_connectedComponent_posZeroDivisorGraph_cstarMatrix_two`,
   `not_connected_posZeroDivisorGraph_cstarMatrix_two`)**:
   Every positive zero divisor in $M_2(\mathbb{C}) \cong \mathcal{B}(\mathbb{C}^2)$ is a positive
   scalar multiple of a rank-one orthogonal projection, two vertices are adjacent iff their kernels
   are mutually orthogonal, and $\Gamma_+(M_2(\mathbb{C}))$ has infinitely many connected
   components and is therefore disconnected.
2. **Spectral dichotomy and von Neumann projection helpers**
   (`spectral_dichotomy_of_nonneg`, `clmStarAlgEquivCStarMatrixOfFinrankEq`):
   Every positive element of a von Neumann algebra on a nontrivial Hilbert space is either a real
   scalar multiple of the identity or commutes with a nontrivial projection in the algebra.
3. **Non-Type-I (diffuse) von Neumann algebras (`connected_posZeroDivisorGraph_of_isDiffuse`,
   `ediam_posZeroDivisorGraph_le_three_of_isDiffuse`,
   `diam_posZeroDivisorGraph_le_three_of_isDiffuse`)**:
   If $M \subseteq \mathcal{B}(H)$ is a von Neumann algebra with no minimal projections
   (`StarProjection.IsDiffuse M`), then $\Gamma_+(M)$ is connected with diameter at most $3$.
-/

public section

namespace Papers.arxiv_2610_15160

open scoped CStarAlgebra InnerProductSpace Cardinal ComplexOrder Papers.arxiv_2610_15160

/-! ### Section 1: Proposition 2.1 — Disconnectedness of $\Gamma_+(M_2(\mathbb{C}))$ -/

section Proposition2_1

private abbrev E2 : Type := EuclideanSpace ℂ (Fin 2)

private lemma finrank_fin_two : Module.finrank ℂ E2 = 2 := by simp [E2]

private lemma finrank_ker_eq_one_of_posZeroDivisor (a : PositiveZeroDivisor (E2 →L[ℂ] E2)) :
    Module.finrank ℂ (LinearMap.ker (a.1 : E2 →ₗ[ℂ] E2)) = 1 := by
  have hK_ne_bot : LinearMap.ker (a.1 : E2 →ₗ[ℂ] E2) ≠ ⊥ :=
    (isPositiveZeroDivisor_clm_iff_ker_ne_bot a.coe_nonneg a.coe_ne_zero).mp a.2
  have hK_ne_top : LinearMap.ker (a.1 : E2 →ₗ[ℂ] E2) ≠ ⊤ := fun htop ↦ a.coe_ne_zero <| by
    ext x
    have hx : a.1 x = 0 := by
      have : x ∈ LinearMap.ker (a.1 : E2 →ₗ[ℂ] E2) := by rw [htop]; trivial
      exact this
    simp [hx]
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker (a.1 : E2 →ₗ[ℂ] E2)) := by
    obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne_bot
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hvK⟩, by simpa using hv0⟩
  have hlt : Module.finrank ℂ (LinearMap.ker (a.1 : E2 →ₗ[ℂ] E2)) < Module.finrank ℂ E2 :=
    Submodule.finrank_lt hK_ne_top
  rw [finrank_fin_two] at hlt
  omega

private lemma finrank_ker_orthogonal_eq_one (a : PositiveZeroDivisor (E2 →L[ℂ] E2)) :
    Module.finrank ℂ (LinearMap.ker (a.1 : E2 →ₗ[ℂ] E2))ᗮ = 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker (a.1 : E2 →ₗ[ℂ] E2))
  rw [finrank_ker_eq_one_of_posZeroDivisor a, finrank_fin_two] at hsum; omega

/-- Every positive zero divisor in $\mathcal{B}(\mathbb{C}^2)$ is a positive scalar multiple of
the orthogonal projection onto the one-dimensional subspace $(\ker a)^\perp$
(`Positive_Graph-ZDRR.tex`, lines 664--670). -/
theorem exists_pos_smul_starProjection_of_posZeroDivisor_fin_two
    (a : PositiveZeroDivisor (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :
    Module.finrank ℂ (LinearMap.ker (a.1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin 2))) = 1 ∧
      ∃ r : ℝ, 0 < r ∧
        a.1 = (r : ℂ) • (LinearMap.ker (a.1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin 2)))ᗮ.starProjection := by
  refine ⟨finrank_ker_eq_one_of_posZeroDivisor a, ?_⟩
  let K : Submodule ℂ E2 := LinearMap.ker (a.1 : E2 →ₗ[ℂ] E2)
  let L : Submodule ℂ E2 := Kᗮ
  have hL_dim : Module.finrank ℂ L = 1 := finrank_ker_orthogonal_eq_one a
  have hL_ne : L ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hL_dim; omega
  obtain ⟨w, hwL, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL_ne
  let u : E2 := (‖w‖⁻¹ : ℂ) • w
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have hL_eq : ℂ ∙ u = L := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (L.smul_mem _ hwL)))
    (by rw [finrank_span_singleton hu0, hL_dim])
  have hauL : a.1 u ∈ L := fun v hvK ↦ by
    have hinner : ⟪a.1 u, v⟫_ℂ = ⟪u, a.1 v⟫_ℂ := by
      have h := ContinuousLinearMap.adjoint_inner_right a.1 u v
      change ⟪u, (star a.1) v⟫_ℂ = ⟪a.1 u, v⟫_ℂ at h
      rw [a.isSelfAdjoint_coe.star_eq] at h; exact h.symm
    have hv : a.1 v = 0 := hvK
    rw [← inner_conj_symm, hinner, hv, inner_zero_right, map_zero]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show a.1 u ∈ ℂ ∙ u by rwa [hL_eq])
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp a.coe_nonneg
  let r : ℝ := ‖b u‖ ^ 2
  have hc_eq : c = (r : ℂ) := by
    have h1 : ⟪u, a.1 u⟫_ℂ = c := by
      rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]; simp
    have h2 : ⟪u, a.1 u⟫_ℂ = (r : ℂ) := by
      rw [hb]; change ⟪u, (ContinuousLinearMap.adjoint b) (b u)⟫_ℂ = (r : ℂ)
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; simp [r]
    exact h1.symm.trans h2
  have ha_eq : a.1 = (r : ℂ) • L.starProjection := by
    ext x
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (show L.starProjection x ∈ ℂ ∙ u by rw [hL_eq]; exact Submodule.starProjection_apply_mem L x)
    have hax : a.1 x = a.1 (L.starProjection x) := by
      have hmemK : x - L.starProjection x ∈ K := by
        simpa only [L, Submodule.orthogonal_orthogonal] using
          Submodule.sub_starProjection_mem_orthogonal (K := L) x
      have h0 : a.1 (x - L.starProjection x) = 0 := hmemK
      rwa [map_sub, sub_eq_zero] at h0
    have hstep : a.1 x = ((r : ℂ) • L.starProjection) x := by
      rw [hax, ← ht, map_smul, ← hc, hc_eq, smul_apply, smul_comm, ht]
    exact congrFun (congrArg WithLp.ofLp hstep) _
  exact ⟨r, lt_of_le_of_ne (sq_nonneg _) fun h0 ↦ a.coe_ne_zero (by rw [ha_eq, ← h0]; simp), ha_eq⟩

/-- Adjacency in $\Gamma_+(\mathcal{B}(\mathbb{C}^2))$: two positive zero divisors are adjacent if
and only if their kernels are orthogonal complements of each other
(`Positive_Graph-ZDRR.tex`, lines 672--685). -/
theorem posZeroDivisorGraph_clm_fin_two_adj_iff
    (a b : PositiveZeroDivisor (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :
    (posZeroDivisorGraph (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).Adj a b ↔
      LinearMap.ker (a.1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) =
        (LinearMap.ker (b.1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))ᗮ := by
  obtain ⟨_, ra, hra, ha_eq⟩ := exists_pos_smul_starProjection_of_posZeroDivisor_fin_two a
  obtain ⟨_, rb, hrb, hb_eq⟩ := exists_pos_smul_starProjection_of_posZeroDivisor_fin_two b
  let Ka : Submodule ℂ E2 := LinearMap.ker (a.1 : E2 →ₗ[ℂ] E2)
  let Kb : Submodule ℂ E2 := LinearMap.ker (b.1 : E2 →ₗ[ℂ] E2)
  have hprod : a.1 * b.1 = ((ra : ℂ) * (rb : ℂ)) • (Kaᗮ.starProjection * Kbᗮ.starProjection) := by
    calc a.1 * b.1 = ((ra : ℂ) • Kaᗮ.starProjection) * ((rb : ℂ) • Kbᗮ.starProjection) :=
          congrArg₂ (· * ·) ha_eq hb_eq
      _ = ((ra : ℂ) * (rb : ℂ)) • (Kaᗮ.starProjection * Kbᗮ.starProjection) :=
          smul_mul_smul_comm _ _ _ _
  have hmul : a.1 * b.1 = 0 ↔ Kaᗮ ≤ Kb := by
    have hrc : ((ra : ℂ) * (rb : ℂ)) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hra.ne') (Complex.ofReal_ne_zero.mpr hrb.ne')
    rw [hprod, smul_eq_zero_iff_right hrc, Submodule.starProjection_mul_starProjection_eq_zero_iff,
      Submodule.orthogonal_orthogonal]
  rw [posZeroDivisorGraph_adj, hmul]
  refine ⟨fun hle ↦ ?_, fun heq ↦ by rw [show Ka = Kbᗮ from heq, Submodule.orthogonal_orthogonal]⟩
  have heq : Kaᗮ = Kb := Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_ker_orthogonal_eq_one a).trans (finrank_ker_eq_one_of_posZeroDivisor b).symm)
  change Ka = Kbᗮ; rw [← heq, Submodule.orthogonal_orthogonal]

private lemma isPositiveZeroDivisor_starProjection_fin_two {U : Submodule ℂ E2}
    (hdim : Module.finrank ℂ U = 1) :
    IsPositiveZeroDivisor (U.starProjection : E2 →L[ℂ] E2) := by
  have hne_bot : U ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hne_top : U ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top, finrank_fin_two] at hdim; omega
  have hpos : ∀ V : Submodule ℂ E2, 0 ≤ (V.starProjection : E2 →L[ℂ] E2) := fun V ↦ by
    have hsp : IsStarProjection V.starProjection := isStarProjection_starProjection
    rw [← show star V.starProjection * V.starProjection = V.starProjection by
      rw [hsp.isSelfAdjoint.star_eq, hsp.isIdempotentElem.eq]]
    exact star_mul_self_nonneg _
  have hne0 : ∀ V : Submodule ℂ E2, V ≠ ⊥ → (V.starProjection : E2 →L[ℂ] E2) ≠ 0 :=
    fun V hV h0 ↦ hV ((Submodule.eq_bot_iff V).mpr fun x hx ↦ by
      have hpx := ContinuousLinearMap.ext_iff.mp h0 x
      rwa [Submodule.starProjection_eq_self_iff.mpr hx] at hpx)
  rw [isPositiveZeroDivisor_iff]
  refine ⟨hpos U, hne0 U hne_bot, Uᗮ.starProjection, hpos Uᗮ,
    hne0 Uᗮ (fun h ↦ hne_top (Submodule.orthogonal_eq_bot_iff.mp h)), ?_⟩
  rw [Submodule.starProjection_mul_starProjection_eq_zero_iff, Submodule.orthogonal_orthogonal]

/-- Reachability in $\Gamma_+(\mathcal{B}(\mathbb{C}^2))$: two vertices lie in the same connected
component if and only if their kernels are equal or orthogonal complements
(`Positive_Graph-ZDRR.tex`, lines 684--691). -/
theorem posZeroDivisorGraph_clm_fin_two_reachable_iff
    (a b : PositiveZeroDivisor (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :
    (posZeroDivisorGraph
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).Reachable a b ↔
      LinearMap.ker (a.1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) =
        LinearMap.ker (b.1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ∨
        LinearMap.ker (a.1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) =
          (LinearMap.ker (b.1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))ᗮ := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl rfl
    | @cons u v w huv _ ih =>
      have huv' := (posZeroDivisorGraph_clm_fin_two_adj_iff u v).mp huv
      rcases ih with hvw | hvw
      · exact Or.inr (huv'.trans (congrArg Submodule.orthogonal hvw))
      · exact Or.inl (by rw [huv', hvw, Submodule.orthogonal_orthogonal])
  · rintro (heq | horth)
    · let K : Submodule ℂ E2 := LinearMap.ker (a.1 : E2 →ₗ[ℂ] E2)
      let c : PositiveZeroDivisor (E2 →L[ℂ] E2) :=
        ⟨K.starProjection,
          isPositiveZeroDivisor_starProjection_fin_two (finrank_ker_eq_one_of_posZeroDivisor a)⟩
      have hkc : LinearMap.ker (c.1 : E2 →ₗ[ℂ] E2) = Kᗮ := Submodule.ker_starProjection K
      have hac : (posZeroDivisorGraph (E2 →L[ℂ] E2)).Adj a c := by
        rw [posZeroDivisorGraph_clm_fin_two_adj_iff, hkc, Submodule.orthogonal_orthogonal]
      have hcb : (posZeroDivisorGraph (E2 →L[ℂ] E2)).Adj c b := by
        rw [posZeroDivisorGraph_clm_fin_two_adj_iff, hkc]; exact congrArg Submodule.orthogonal heq
      exact ⟨SimpleGraph.Walk.cons hac (SimpleGraph.Walk.cons hcb .nil)⟩
    · exact SimpleGraph.Adj.reachable ((posZeroDivisorGraph_clm_fin_two_adj_iff a b).mpr horth)

private noncomputable def finTwoLineVertex (n : ℕ) : PositiveZeroDivisor (E2 →L[ℂ] E2) :=
  let v : E2 := WithLp.toLp 2 ![1, (n : ℂ)]
  have hv0 : v ≠ 0 := fun h0 ↦ by have h := congrFun (congrArg WithLp.ofLp h0) 0; simp [v] at h
  have hdim_perp : Module.finrank ℂ (ℂ ∙ v)ᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℂ ∙ v)
    rw [finrank_span_singleton hv0, finrank_fin_two] at hsum; omega
  ⟨(ℂ ∙ v)ᗮ.starProjection, isPositiveZeroDivisor_starProjection_fin_two hdim_perp⟩

private lemma not_reachable_finTwoLineVertex_of_ne {m n : ℕ} (hmn : m ≠ n) :
    ¬ (posZeroDivisorGraph (E2 →L[ℂ] E2)).Reachable (finTwoLineVertex m) (finTwoLineVertex n) := by
  let vm : E2 := WithLp.toLp 2 ![1, (m : ℂ)]
  let vn : E2 := WithLp.toLp 2 ![1, (n : ℂ)]
  have hker : ∀ k : ℕ, LinearMap.ker ((finTwoLineVertex k).1 : E2 →ₗ[ℂ] E2) =
      ℂ ∙ (WithLp.toLp 2 ![1, (k : ℂ)] : E2) := fun k ↦ by
    change LinearMap.ker ((ℂ ∙ (WithLp.toLp 2 ![1, (k : ℂ)] : E2))ᗮ.starProjection :
      E2 →ₗ[ℂ] E2) = _
    rw [Submodule.ker_starProjection, Submodule.orthogonal_orthogonal]
  rw [posZeroDivisorGraph_clm_fin_two_reachable_iff, hker m, hker n]
  rintro (heq | horth)
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (show vm ∈ ℂ ∙ vn by rw [← heq]; exact Submodule.mem_span_singleton_self vm)
    have h0 := congrFun (congrArg WithLp.ofLp hc) 0
    have h1 := congrFun (congrArg WithLp.ofLp hc) 1
    simp only [vm, vn, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one] at h0 h1
    rw [h0, one_mul] at h1
    exact hmn (Nat.cast_injective (R := ℂ) h1.symm)
  · have hinner : ⟪vn, vm⟫_ℂ = 0 :=
      (show vm ∈ (ℂ ∙ vn)ᗮ by rw [← horth]; exact Submodule.mem_span_singleton_self vm)
        vn (Submodule.mem_span_singleton_self vn)
    have hcalc : ⟪vn, vm⟫_ℂ = 1 + (n : ℂ) * (m : ℂ) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [vm, vn, mul_comm]
    rw [hcalc] at hinner
    have hre := congrArg Complex.re hinner
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, mul_zero, sub_zero, Complex.zero_re] at hre
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) m)]

/-- The graph $\Gamma_+(\mathcal{B}(\mathbb{C}^2))$ has infinitely many connected components
(`Positive_Graph-ZDRR.tex`, lines 692--693). -/
theorem infinite_connectedComponent_posZeroDivisorGraph_clm_fin_two :
    Infinite (posZeroDivisorGraph
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).ConnectedComponent := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (posZeroDivisorGraph (E2 →L[ℂ] E2)).connectedComponentMk (finTwoLineVertex n)) ?_
  intro m n hmn; by_contra hne
  exact not_reachable_finTwoLineVertex_of_ne hne (SimpleGraph.ConnectedComponent.exact hmn)

/-- **Proposition 2.1 ($\mathcal{B}(\mathbb{C}^2)$ form)** (`Positive_Graph-ZDRR.tex`, lines
659--698): The positive zero-divisor graph $\Gamma_+(\mathcal{B}(\mathbb{C}^2))$ is disconnected. -/
theorem not_connected_posZeroDivisorGraph_clm_fin_two :
    ¬ (posZeroDivisorGraph
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).Connected := fun hconn ↦
  not_reachable_finTwoLineVertex_of_ne (by decide : (0 : ℕ) ≠ 1)
    (hconn (finTwoLineVertex 0) (finTwoLineVertex 1))

private noncomputable def cstarMatrixReindexStarAlgEquiv {m n : ℕ} (h : m = n) :
    CStarMatrix (Fin m) (Fin m) ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ := by
  subst h; exact StarAlgEquiv.refl ℂ (CStarMatrix (Fin m) (Fin m) ℂ)

/-- A finite-dimensional complex Hilbert space $K$ of dimension $n$ satisfies
$\mathcal{B}(K) \simeq^* M_n(\mathbb{C})$. -/
noncomputable def clmStarAlgEquivCStarMatrixOfFinrankEq {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {n : ℕ} (hn : Module.finrank ℂ K = n) :
    (K →L[ℂ] K) ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
  (OperatorSubsystem.continuousLinearMapStarAlgEquivCStarMatrix K).trans
    (cstarMatrixReindexStarAlgEquiv hn)

/-- The graph $\Gamma_+(M_2(\mathbb{C}))$ has infinitely many connected components
(`Positive_Graph-ZDRR.tex`, lines 692--693). -/
theorem infinite_connectedComponent_posZeroDivisorGraph_cstarMatrix_two :
    Infinite (posZeroDivisorGraph (CStarMatrix (Fin 2) (Fin 2) ℂ)).ConnectedComponent := by
  let gIso := posZeroDivisorGraphIso (clmStarAlgEquivCStarMatrixOfFinrankEq finrank_fin_two)
  let G₁ := posZeroDivisorGraph (E2 →L[ℂ] E2)
  let G₂ := posZeroDivisorGraph (CStarMatrix (Fin 2) (Fin 2) ℂ)
  let e : G₁.ConnectedComponent ≃ G₂.ConnectedComponent :=
    { toFun := SimpleGraph.ConnectedComponent.lift (fun v ↦ G₂.connectedComponentMk (gIso v))
        (fun _ _ h _ ↦ SimpleGraph.ConnectedComponent.sound ⟨h.map gIso.toHom⟩)
      invFun := SimpleGraph.ConnectedComponent.lift (fun v ↦ G₁.connectedComponentMk (gIso.symm v))
        (fun _ _ h _ ↦ SimpleGraph.ConnectedComponent.sound ⟨h.map gIso.symm.toHom⟩)
      left_inv := fun c ↦ c.ind fun v ↦ by simp
      right_inv := fun c ↦ c.ind fun v ↦ by simp }
  have _ : Infinite G₁.ConnectedComponent :=
    infinite_connectedComponent_posZeroDivisorGraph_clm_fin_two
  exact e.infinite_iff.mp ‹_›

/-- **Proposition 2.1** (`Positive_Graph-ZDRR.tex`, lines 659--698): The positive zero-divisor
graph $\Gamma_+(M_2(\mathbb{C}))$ is disconnected. -/
theorem not_connected_posZeroDivisorGraph_cstarMatrix_two :
    ¬ (posZeroDivisorGraph (CStarMatrix (Fin 2) (Fin 2) ℂ)).Connected := by
  rw [← connected_posZeroDivisorGraph_iff_of_starAlgEquiv
    (clmStarAlgEquivCStarMatrixOfFinrankEq finrank_fin_two)]
  exact not_connected_posZeroDivisorGraph_clm_fin_two

end Proposition2_1

/-! ### Section 2: Spectral Dichotomy and Von Neumann Projection Helpers -/

section SpectralAndProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isStarProjection_nonneg {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) : 0 ≤ p := by
  rw [← show star p * p = p by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]]
  exact star_mul_self_nonneg p

private lemma isPositiveZeroDivisor_of_isStarProjection {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    IsPositiveZeroDivisor p := by
  rw [isPositiveZeroDivisor_iff]
  refine ⟨isStarProjection_nonneg hp, hp0, 1 - p, isStarProjection_nonneg hp.one_sub,
    sub_ne_zero.mpr hp1.symm, by rw [mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self]⟩

/-- A non-unital $*$-algebra homomorphism preserves star projections. -/
theorem isStarProjection_map_nonUnital {A B : Type*} [NonUnitalRing A] [StarRing A]
    [NonUnitalRing B] [StarRing B] [Module ℂ A] [Module ℂ B]
    (f : A →⋆ₙₐ[ℂ] B) {p : A} (hp : IsStarProjection p) : IsStarProjection (f p) :=
  ⟨by change f p * f p = f p; rw [← map_mul, hp.isIdempotentElem.eq],
   by change star (f p) = f p; rw [← map_star, hp.isSelfAdjoint.star_eq]⟩

omit [CompleteSpace H] in
private lemma reApplyInnerSelf_real_smul_one (r : ℝ) (x : H) :
    (((r : ℂ) • (1 : H →L[ℂ] H))).reApplyInnerSelf x = r * ‖x‖ ^ 2 := by
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply, one_apply_eq_self, inner_smul_left,
    Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
  have h : (r : ℂ) * ((‖x‖ : ℂ) ^ 2) = ((r * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  change Complex.re ((r : ℂ) * ((‖x‖ : ℂ) ^ 2)) = r * ‖x‖ ^ 2
  rw [h, Complex.ofReal_re]

omit [CompleteSpace H] in
private lemma reApplyInnerSelf_sub (S T : H →L[ℂ] H) (x : H) :
    (S - T).reApplyInnerSelf x = S.reApplyInnerSelf x - T.reApplyInnerSelf x := by
  simp [ContinuousLinearMap.reApplyInnerSelf_apply]

private lemma clm_le_norm_smul_one_of_isSelfAdjoint {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    T ≤ (‖T‖ : ℂ) • (1 : H →L[ℂ] H) := by
  rw [ContinuousLinearMap.le_def]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (IsSelfAdjoint.sub (by simp [IsSelfAdjoint]) hT), fun x ↦ ?_⟩
  rw [reApplyInnerSelf_sub, reApplyInnerSelf_real_smul_one, sub_nonneg,
    ContinuousLinearMap.reApplyInnerSelf_apply]
  calc Complex.re ⟪T x, x⟫_ℂ ≤ ‖⟪T x, x⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := by gcongr; exact T.le_opNorm x
    _ = ‖T‖ * ‖x‖ ^ 2 := by ring

/-- Lower operator bound $-\|T\| \cdot 1 \le T$ for a self-adjoint bounded operator $T$. -/
theorem clm_neg_norm_smul_one_le_of_isSelfAdjoint {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ((-(‖T‖) : ℝ) : ℂ) • (1 : H →L[ℂ] H) ≤ T := by
  have h := clm_le_norm_smul_one_of_isSelfAdjoint hT.neg
  rw [norm_neg] at h
  simpa using neg_le.mp h

private lemma clm_real_smul_le_of_le {r s : ℝ} (hrs : r ≤ s) :
    (r : ℂ) • (1 : H →L[ℂ] H) ≤ (s : ℂ) • (1 : H →L[ℂ] H) := by
  rw [ContinuousLinearMap.le_def]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (IsSelfAdjoint.sub (by simp [IsSelfAdjoint]) (by simp [IsSelfAdjoint])), fun x ↦ ?_⟩
  rw [reApplyInnerSelf_sub, reApplyInnerSelf_real_smul_one, reApplyInnerSelf_real_smul_one,
    sub_nonneg]
  gcongr

private lemma eq_real_smul_one_of_approx_bounds {M : VonNeumannAlgebra H} {a : M}
    (ha : IsSelfAdjoint a) {lam : ℝ}
    (hlo : ∀ ε : ℝ, 0 < ε → ((lam - ε : ℝ) : ℂ) • (1 : M) ≤ a)
    (hhi : ∀ ε : ℝ, 0 < ε → a ≤ ((lam + ε : ℝ) : ℂ) • (1 : M)) :
    a = (lam : ℂ) • (1 : M) := by
  have ha_clm : IsSelfAdjoint (a : H →L[ℂ] H) :=
    by simpa [IsSelfAdjoint] using congrArg Subtype.val ha.star_eq
  have hfrac : ∀ (ε : ℝ) (x : H), 0 < ε → ε / (‖x‖ ^ 2 + 1) * ‖x‖ ^ 2 ≤ ε := fun ε x hε ↦ by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ‖x‖]
  apply le_antisymm
  · change (a : H →L[ℂ] H) ≤ (lam : ℂ) • (1 : H →L[ℂ] H)
    rw [ContinuousLinearMap.le_def]
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (IsSelfAdjoint.sub (by simp [IsSelfAdjoint]) ha_clm), fun x ↦ ?_⟩
    apply le_of_forall_pos_le_add; intro ε hε
    have hb : (a : H →L[ℂ] H) ≤ ((lam + ε / (‖x‖ ^ 2 + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) :=
      hhi (ε / (‖x‖ ^ 2 + 1)) (div_pos hε (by positivity))
    rw [ContinuousLinearMap.le_def] at hb
    have hre := hb.2 x
    rw [reApplyInnerSelf_sub, reApplyInnerSelf_real_smul_one] at hre ⊢
    linarith [hfrac ε x hε]
  · change (lam : ℂ) • (1 : H →L[ℂ] H) ≤ (a : H →L[ℂ] H)
    rw [ContinuousLinearMap.le_def]
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (IsSelfAdjoint.sub ha_clm (by simp [IsSelfAdjoint])), fun x ↦ ?_⟩
    apply le_of_forall_pos_le_add; intro ε hε
    have hb : ((lam - ε / (‖x‖ ^ 2 + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) ≤ (a : H →L[ℂ] H) :=
      hlo (ε / (‖x‖ ^ 2 + 1)) (div_pos hε (by positivity))
    rw [ContinuousLinearMap.le_def] at hb
    have hre := hb.2 x
    rw [reApplyInnerSelf_sub, reApplyInnerSelf_real_smul_one] at hre ⊢
    linarith [hfrac ε x hε]

/-- Spectral dichotomy for a positive element $a \in M$ of a von Neumann algebra on a nontrivial
Hilbert space: either $a$ is a real scalar multiple of $1$, or $a$ commutes with a nontrivial
projection $e \in M$. -/
theorem spectral_dichotomy_of_nonneg [Nontrivial H] {M : VonNeumannAlgebra H} {a : M}
    (ha : 0 ≤ a) :
    (∃ c : ℝ, a = (c : ℂ) • (1 : M)) ∨
      (∃ e : M, IsStarProjection e ∧ e ≠ 0 ∧ e ≠ 1 ∧ Commute a e) := by
  by_cases hnt : ∃ lam : ℝ, VonNeumannAlgebra.spectralProjLe a ha lam ≠ 0 ∧
      VonNeumannAlgebra.spectralProjLe a ha lam ≠ 1
  · obtain ⟨lam, h0, h1⟩ := hnt
    exact Or.inr ⟨VonNeumannAlgebra.spectralProjLe a ha lam,
      VonNeumannAlgebra.isStarProjection_spectralProjLe a ha lam, h0, h1,
      VonNeumannAlgebra.commute_spectralProjLe a ha lam⟩
  · push Not at hnt
    have hbin : ∀ lam : ℝ, VonNeumannAlgebra.spectralProjLe a ha lam = 0 ∨
        VonNeumannAlgebra.spectralProjLe a ha lam = 1 := fun lam ↦
      by by_cases h0 : VonNeumannAlgebra.spectralProjLe a ha lam = 0
         · exact Or.inl h0
         · exact Or.inr (hnt lam h0)
    let S : Set ℝ := {lam : ℝ | VonNeumannAlgebra.spectralProjLe a ha lam = 1}
    have hS_ne : S.Nonempty := ⟨‖(a : H →L[ℂ] H)‖, VonNeumannAlgebra.spectralProjLe_eq_one_of_le ha
      (clm_le_norm_smul_one_of_isSelfAdjoint
        (IsSelfAdjoint.of_nonneg (Subtype.coe_le_coe.mpr ha)))⟩
    have hS_bdd : BddBelow S := ⟨0, fun lam hlam ↦ by
      by_contra! hneg
      have hle : a ≤ (lam : ℂ) • (1 : M) := by
        have h := VonNeumannAlgebra.spectralProjLe_mul_le a ha lam
        rwa [hlam, one_mul, mul_one] at h
      have h0le : (0 : H →L[ℂ] H) ≤ (lam : ℂ) • (1 : H →L[ℂ] H) :=
        Subtype.coe_le_coe.mpr (ha.trans hle)
      rw [ContinuousLinearMap.le_def, sub_zero] at h0le
      obtain ⟨x, hx0⟩ := exists_ne (0 : H)
      have hre := h0le.2 x
      rw [reApplyInnerSelf_real_smul_one] at hre
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hx0)]⟩
    refine Or.inl ⟨sInf S, eq_real_smul_one_of_approx_bounds (IsSelfAdjoint.of_nonneg ha) ?_ ?_⟩
    · intro ε hε
      have hzero : VonNeumannAlgebra.spectralProjLe a ha (sInf S - ε) = 0 :=
        (hbin (sInf S - ε)).resolve_right fun hmem ↦ by linarith [csInf_le hS_bdd hmem]
      have hgt : VonNeumannAlgebra.spectralProjGt a ha (sInf S - ε) = 1 := by
        rw [VonNeumannAlgebra.spectralProjGt_def, hzero, sub_zero]
      have h := VonNeumannAlgebra.le_spectralProjGt_mul a ha (sInf S - ε)
      rwa [hgt, one_mul, mul_one] at h
    · intro ε hε
      obtain ⟨μ, hμS, hμlt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : sInf S < sInf S + ε)
      have h1 : a ≤ (μ : ℂ) • (1 : M) := by
        have h := VonNeumannAlgebra.spectralProjLe_mul_le a ha μ
        rwa [hμS, one_mul, mul_one] at h
      exact h1.trans (Subtype.coe_le_coe.mp (clm_real_smul_le_of_le hμlt.le))

/-- The closure of the range of an orthogonal projection $p$ coincides with its corner subspace. -/
theorem cornerSubspace_eq_range_topologicalClosure {p : H →L[ℂ] H}
    (hp : IsStarProjection p) :
    (LinearMap.range p.toLinearMap).topologicalClosure = VonNeumannAlgebra.cornerSubspace p := by
  have hrange : LinearMap.range p.toLinearMap = VonNeumannAlgebra.cornerSubspace p := by
    ext x; rw [LinearMap.mem_range, VonNeumannAlgebra.mem_cornerSubspace_iff]
    exact ⟨fun ⟨y, hy⟩ ↦ by rw [← hy]; change (p * p) y = p y; rw [hp.isIdempotentElem.eq],
      fun hx ↦ ⟨x, hx⟩⟩
  rw [hrange]; exact (VonNeumannAlgebra.isClosed_cornerSubspace p).submodule_topologicalClosure_eq

private lemma projLe_iff_cornerSubspace_le {M : VonNeumannAlgebra H} {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    StarProjection.ProjLe p q ↔
      VonNeumannAlgebra.cornerSubspace p.1 ≤ VonNeumannAlgebra.cornerSubspace q.1 := by
  have hp1 := VonNeumannAlgebra.isStarProjection_coe hp
  have hq1 := VonNeumannAlgebra.isStarProjection_coe hq
  have hcoe : StarProjection.ProjLe p q ↔ StarProjection.ProjLe p.1 q.1 := by
    rw [StarProjection.projLe_iff, StarProjection.projLe_iff]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  rw [hcoe]
  conv_lhs =>
    rw [← VonNeumannAlgebra.starProjection_cornerSubspace_eq hp1,
      ← VonNeumannAlgebra.starProjection_cornerSubspace_eq hq1]
  exact Submodule.projLe_starProjection_iff
    (U := VonNeumannAlgebra.cornerSubspace p.1) (V := VonNeumannAlgebra.cornerSubspace q.1)

private lemma projMeet_projLe_iff {M : VonNeumannAlgebra H} {e p q : M}
    (he : IsStarProjection e) (hp : IsStarProjection p) (hq : IsStarProjection q) :
    StarProjection.ProjLe e (VonNeumannAlgebra.projMeet p q) ↔
      StarProjection.ProjLe e p ∧ StarProjection.ProjLe e q := by
  have hpm := VonNeumannAlgebra.isStarProjection_projMeet p q
  have hdef := VonNeumannAlgebra.projMeet_def p q
  dsimp only at hdef
  have _ := VonNeumannAlgebra.hasOrthogonalProjection_inf
    (p.1.range.topologicalClosure) (q.1.range.topologicalClosure)
  have hU : (p.1.range.topologicalClosure ⊓ q.1.range.topologicalClosure) =
      VonNeumannAlgebra.cornerSubspace p.1 ⊓ VonNeumannAlgebra.cornerSubspace q.1 := by
    rw [cornerSubspace_eq_range_topologicalClosure (VonNeumannAlgebra.isStarProjection_coe hp),
      cornerSubspace_eq_range_topologicalClosure (VonNeumannAlgebra.isStarProjection_coe hq)]
  rw [projLe_iff_cornerSubspace_le he hpm, projLe_iff_cornerSubspace_le he hp,
    projLe_iff_cornerSubspace_le he hq]
  have hcm : VonNeumannAlgebra.cornerSubspace (VonNeumannAlgebra.projMeet p q).1 =
      VonNeumannAlgebra.cornerSubspace p.1 ⊓ VonNeumannAlgebra.cornerSubspace q.1 := by
    ext x
    rw [VonNeumannAlgebra.mem_cornerSubspace_iff, hdef, Submodule.starProjection_eq_self_iff, hU]
  rw [hcm, le_inf_iff]

private lemma projLe_one_sub_iff_mul_eq_zero {M : VonNeumannAlgebra H} {e q : M} :
    StarProjection.ProjLe e (1 - q) ↔ e * q = 0 := by
  rw [StarProjection.projLe_iff, mul_sub, mul_one, sub_eq_self]

private noncomputable def kerProj {M : VonNeumannAlgebra H} (S : M) : M :=
  1 - ⟨(LinearMap.ker (S.1 : H →ₗ[ℂ] H))ᗮ.starProjection,
    VonNeumannAlgebra.starProjection_ker_orthogonal_mem S.2⟩

private lemma coe_kerProj {M : VonNeumannAlgebra H} (S : M) :
    let _ : CompleteSpace (LinearMap.ker (S.1 : H →ₗ[ℂ] H)) := S.1.isClosed_ker.completeSpace_coe
    (kerProj S : H →L[ℂ] H) = (LinearMap.ker (S.1 : H →ₗ[ℂ] H)).starProjection := by
  have _ : CompleteSpace (LinearMap.ker (S.1 : H →ₗ[ℂ] H)) := S.1.isClosed_ker.completeSpace_coe
  change (1 : H →L[ℂ] H) - (LinearMap.ker (S.1 : H →ₗ[ℂ] H))ᗮ.starProjection = _
  rw [Submodule.starProjection_orthogonal', sub_sub_cancel]

private lemma isStarProjection_kerProj {M : VonNeumannAlgebra H} (S : M) :
    IsStarProjection (kerProj S) := by
  have _ : CompleteSpace (LinearMap.ker (S.1 : H →ₗ[ℂ] H)) := S.1.isClosed_ker.completeSpace_coe
  have h1 : IsStarProjection (kerProj S : H →L[ℂ] H) := by
    rw [coe_kerProj S]; exact isStarProjection_starProjection
  exact ⟨Subtype.ext h1.isIdempotentElem.eq, Subtype.ext h1.isSelfAdjoint.star_eq⟩

private lemma mul_kerProj_eq_zero {M : VonNeumannAlgebra H} (S : M) : S * kerProj S = 0 := by
  have _ : CompleteSpace (LinearMap.ker (S.1 : H →ₗ[ℂ] H)) := S.1.isClosed_ker.completeSpace_coe
  apply Subtype.ext; ext x; change S.1 ((kerProj S : H →L[ℂ] H) x) = 0; rw [coe_kerProj S]
  exact Submodule.starProjection_apply_mem (LinearMap.ker (S.1 : H →ₗ[ℂ] H)) x

private lemma mul_eq_zero_of_projLe_kerProj {M : VonNeumannAlgebra H} {S e : M}
    (he : IsStarProjection e) (hep : StarProjection.ProjLe e (kerProj S)) : S * e = 0 := by
  rw [← hep.mul_eq_right he (isStarProjection_kerProj S), ← mul_assoc, mul_kerProj_eq_zero,
    zero_mul]

private lemma kerProj_ne_zero {M : VonNeumannAlgebra H} (S : PositiveZeroDivisor M) :
    kerProj S.1 ≠ 0 := by
  have _ : CompleteSpace (LinearMap.ker (S.1.1 : H →ₗ[ℂ] H)) :=
    S.1.1.isClosed_ker.completeSpace_coe
  obtain ⟨_, _, z, _, hz0, hSz⟩ := isPositiveZeroDivisor_iff.mp S.2
  intro h0; apply hz0; apply Subtype.ext; ext x
  have hmem : z.1 x ∈ LinearMap.ker (S.1.1 : H →ₗ[ℂ] H) :=
    congrArg (fun a : M ↦ (a : H →L[ℂ] H) x) hSz
  have hp : (kerProj S.1 : H →L[ℂ] H) (z.1 x) = 0 := by rw [h0]; rfl
  rwa [coe_kerProj S.1, Submodule.starProjection_eq_self_iff.mpr hmem] at hp

private lemma kerProj_ne_one {M : VonNeumannAlgebra H} (S : PositiveZeroDivisor M) :
    kerProj S.1 ≠ 1 := fun h1 ↦
  S.coe_ne_zero (by have h := mul_kerProj_eq_zero S.1; rwa [h1, mul_one] at h)

/-- The corner subspace of a nonzero orthogonal projection is nontrivial. -/
theorem cornerSubspace_nontrivial {p : H →L[ℂ] H} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    Nontrivial (VonNeumannAlgebra.cornerSubspace p) := by
  have hne : ∃ x : H, p x ≠ 0 := by by_contra! hall; exact hp0 (ContinuousLinearMap.ext hall)
  obtain ⟨x, hx⟩ := hne
  refine ⟨⟨p x, ?_⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩
  rw [VonNeumannAlgebra.mem_cornerSubspace_iff]
  change (p * p) x = p x; rw [hp.isIdempotentElem.eq]

end SpectralAndProjections

/-! ### Section 3: Non-Type-I (Diffuse) Von Neumann Algebras (Corollary 2.1, second half) -/

section NonTypeIFactors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma compressOp_nonneg_of_isStarProjection {p q : H →L[ℂ] H}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    0 ≤ VonNeumannAlgebra.compressOp p q := by
  rw [ContinuousLinearMap.le_def, sub_zero]
  have hsa : IsSelfAdjoint (VonNeumannAlgebra.compressOp p q) := by
    have hlift : VonNeumannAlgebra.liftCornerOp p (star (VonNeumannAlgebra.compressOp p q)) =
        VonNeumannAlgebra.liftCornerOp p (VonNeumannAlgebra.compressOp p q) := by
      rw [VonNeumannAlgebra.liftCornerOp_star, VonNeumannAlgebra.liftCornerOp_compressOp hp q,
        star_mul, star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, mul_assoc]
    have hcomp := congrArg (VonNeumannAlgebra.compressOp p) hlift
    rwa [VonNeumannAlgebra.compressOp_liftCornerOp,
      VonNeumannAlgebra.compressOp_liftCornerOp] at hcomp
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  have hpx : p x.1 = x.1 := VonNeumannAlgebra.mem_cornerSubspace_iff.mp x.2
  have hval : (VonNeumannAlgebra.compressOp p q x : H) = p (q x.1) := by
    have h1 := VonNeumannAlgebra.liftCornerOp_apply p (VonNeumannAlgebra.compressOp p q) x.1
    rw [VonNeumannAlgebra.liftCornerOp_compressOp hp q] at h1
    have horth : (VonNeumannAlgebra.cornerSubspace p).orthogonalProjectionOnto x.1 = x := by
      apply Subtype.ext
      change (VonNeumannAlgebra.cornerSubspace p).starProjection x.1 = x.1
      rw [VonNeumannAlgebra.starProjection_cornerSubspace_eq hp, hpx]
    rw [horth] at h1
    simpa [hpx] using h1.symm
  have hinner : ⟪VonNeumannAlgebra.compressOp p q x, x⟫_ℂ = ⟪q x.1, q x.1⟫_ℂ := by
    change ⟪(VonNeumannAlgebra.compressOp p q x : H), x.1⟫_ℂ = ⟪q x.1, q x.1⟫_ℂ
    rw [hval]
    calc ⟪p (q x.1), x.1⟫_ℂ = ⟪q x.1, (star p) x.1⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right p (q x.1) x.1).symm
      _ = ⟪q x.1, x.1⟫_ℂ := by rw [hp.isSelfAdjoint.star_eq, hpx]
      _ = ⟪q (q x.1), x.1⟫_ℂ := by
          have hqq : q (q x.1) = q x.1 := by
            change (q * q) x.1 = q x.1; rw [hq.isIdempotentElem.eq]
          rw [hqq]
      _ = ⟪q x.1, (star q) x.1⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right q (q x.1) x.1).symm
      _ = ⟪q x.1, q x.1⟫_ℂ := by rw [hq.isSelfAdjoint.star_eq]
  rw [hinner, inner_self_eq_norm_sq]; exact sq_nonneg _

private lemma exists_split_proj_mul_zero_of_isDiffuse {M : VonNeumannAlgebra H}
    (hdiff : StarProjection.IsDiffuse M) {p q : M} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hp0 : p ≠ 0) :
    ∃ e e' : M, IsStarProjection e ∧ IsStarProjection e' ∧ e ≠ 0 ∧ e' ≠ 0 ∧
      StarProjection.ProjLe e p ∧ StarProjection.ProjLe e' p ∧ e * q * e' = 0 := by
  have hp_clm : IsStarProjection p.1 := VonNeumannAlgebra.isStarProjection_coe hp
  have hq_clm : IsStarProjection q.1 := VonNeumannAlgebra.isStarProjection_coe hq
  have _ := cornerSubspace_nontrivial hp_clm (fun h ↦ hp0 (Subtype.ext h))
  let N := VonNeumannAlgebra.cornerVonNeumannAlgebra M p.2 hp_clm
  let emb := VonNeumannAlgebra.cornerEmbed M p.2 hp_clm
  let a₀ : N :=
    ⟨VonNeumannAlgebra.compressOp p.1 q.1,
      VonNeumannAlgebra.compressOp_mem_cornerVonNeumannAlgebra p.2 hp_clm q.2⟩
  have ha₀_nonneg : 0 ≤ a₀ := compressOp_nonneg_of_isStarProjection hp_clm hq_clm
  have hemb_a₀ : emb a₀ = p * q * p :=
    Subtype.ext (VonNeumannAlgebra.liftCornerOp_compressOp hp_clm q.1)
  have hemb_one : emb 1 = p := Subtype.ext (VonNeumannAlgebra.liftCornerOp_one hp_clm)
  rcases spectral_dichotomy_of_nonneg ha₀_nonneg with ⟨c, hc⟩ | ⟨e₀, he₀, he₀0, he₀1, hcomm⟩
  · have hnotmin := (StarProjection.isDiffuse_iff.mp hdiff) p
    rw [StarProjection.isMinimalProjection_iff] at hnotmin; push Not at hnotmin
    obtain ⟨e, he, hep, he0, hep_ne⟩ := hnotmin hp0 hp
    let e' : M := p - e
    have he' : IsStarProjection e' := hep.isStarProjection_sub he hp
    have he'p : StarProjection.ProjLe e' p := by
      rw [StarProjection.projLe_iff, sub_mul, hp.isIdempotentElem.eq, hep.mul_eq]
    have hpqp : p * q * p = (c : ℂ) • p := by rw [← hemb_a₀, hc, map_smul, hemb_one]
    refine ⟨e, e', he, he', he0, sub_ne_zero.mpr hep_ne.symm, hep, he'p, ?_⟩
    calc e * q * e' = (e * p) * q * (p * e') := by rw [hep.mul_eq, he'p.mul_eq_right he' hp]
      _ = e * (p * q * p) * e' := by simp only [mul_assoc]
      _ = e * ((c : ℂ) • p) * e' := by rw [hpqp]
      _ = (c : ℂ) • ((e * p) * e') := by rw [mul_smul_comm, smul_mul_assoc]
      _ = 0 := by rw [hep.mul_eq, hep.mul_sub he, smul_zero]
  · let e : M := emb e₀
    let e' : M := emb (1 - e₀)
    have he := isStarProjection_map_nonUnital emb he₀
    have he' := isStarProjection_map_nonUnital emb he₀.one_sub
    have he0 : e ≠ 0 := fun h0 ↦ he₀0 (VonNeumannAlgebra.cornerEmbed_injective M p.2 hp_clm
      (h0.trans (map_zero emb).symm))
    have he'0 : e' ≠ 0 := fun h0 ↦ (sub_ne_zero.mpr he₀1.symm)
      (VonNeumannAlgebra.cornerEmbed_injective M p.2 hp_clm (h0.trans (map_zero emb).symm))
    have hep : StarProjection.ProjLe e p := by
      rw [StarProjection.projLe_iff]
      exact Subtype.ext (VonNeumannAlgebra.mul_liftCornerOp_eq hp_clm e₀.1).2
    have he'p : StarProjection.ProjLe e' p := by
      rw [StarProjection.projLe_iff]
      exact Subtype.ext (VonNeumannAlgebra.mul_liftCornerOp_eq hp_clm (1 - e₀).1).2
    refine ⟨e, e', he, he', he0, he'0, hep, he'p, ?_⟩
    have hzero : e₀ * (1 - e₀) = 0 := by
      rw [mul_sub, mul_one, he₀.isIdempotentElem.eq, sub_self]
    have hprod0 : e₀ * a₀ * (1 - e₀) = 0 := by
      rw [hcomm.symm.eq, mul_assoc, hzero, mul_zero]
    calc e * q * e' = (e * p) * q * (p * e') := by rw [hep.mul_eq, he'p.mul_eq_right he' hp]
      _ = emb e₀ * emb a₀ * emb (1 - e₀) := by
          dsimp only [e, e']; rw [hemb_a₀]; simp only [mul_assoc]
      _ = emb (e₀ * a₀ * (1 - e₀)) := by rw [← map_mul emb, ← map_mul emb]
      _ = 0 := by rw [hprod0]; exact map_zero emb

private lemma edist_le_three_of_isDiffuse {M : VonNeumannAlgebra H}
    (hdiff : StarProjection.IsDiffuse M) (S T : PositiveZeroDivisor M) :
    (posZeroDivisorGraph M).edist S T ≤ 3 := by
  let p : M := kerProj S.1
  let q : M := kerProj T.1
  have hp : IsStarProjection p := isStarProjection_kerProj S.1
  have hq : IsStarProjection q := isStarProjection_kerProj T.1
  have hp0 : p ≠ 0 := kerProj_ne_zero S
  have hp1 : p ≠ 1 := kerProj_ne_one S
  have hq0 : q ≠ 0 := kerProj_ne_zero T
  have hq1 : q ≠ 1 := kerProj_ne_one T
  by_cases hmeet : VonNeumannAlgebra.projMeet p (1 - q) ≠ 0
  · let e : M := VonNeumannAlgebra.projMeet p (1 - q)
    have he : IsStarProjection e := VonNeumannAlgebra.isStarProjection_projMeet p (1 - q)
    have ⟨hep, heq⟩ := (projMeet_projLe_iff he hp hq.one_sub).mp (StarProjection.projLe_refl he)
    have he1 : e ≠ 1 := fun h1 ↦ hp1 (by have := hep.mul_eq; rwa [h1, one_mul] at this)
    let ve : PositiveZeroDivisor M := ⟨e, isPositiveZeroDivisor_of_isStarProjection he hmeet he1⟩
    let vq : PositiveZeroDivisor M := ⟨q, isPositiveZeroDivisor_of_isStarProjection hq hq0 hq1⟩
    have h1 : (posZeroDivisorGraph M).Adj S ve := by
      rw [posZeroDivisorGraph_adj]; exact mul_eq_zero_of_projLe_kerProj he hep
    have h2 : (posZeroDivisorGraph M).Adj ve vq := by
      rw [posZeroDivisorGraph_adj]; exact projLe_one_sub_iff_mul_eq_zero.mp heq
    have h3 : (posZeroDivisorGraph M).Adj vq T := by
      rw [posZeroDivisorGraph_adj]
      exact (mul_eq_zero_comm_of_nonneg T.coe_nonneg vq.coe_nonneg).mp (mul_kerProj_eq_zero T.1)
    let w : (posZeroDivisorGraph M).Walk S T := .cons h1 (.cons h2 (.cons h3 .nil))
    exact (SimpleGraph.edist_le w).trans (by simp [w])
  · push Not at hmeet
    have hq_clm : IsStarProjection q.1 := VonNeumannAlgebra.isStarProjection_coe hq
    obtain ⟨e, e', he, he', he0, he'0, hep, he'p, heqe'⟩ :=
      exists_split_proj_mul_zero_of_isDiffuse hdiff hp hq hp0
    have he1 : e ≠ 1 := fun h1 ↦ hp1 (by have := hep.mul_eq; rwa [h1, one_mul] at this)
    let U : Submodule ℂ H := (LinearMap.range (q.1 * e'.1).toLinearMap).topologicalClosure
    let f : M := ⟨U.starProjection, VonNeumannAlgebra.starProjection_topologicalClosure_range_mem
      (q * e').2⟩
    have hf : IsStarProjection f := by
      have hf1 : IsStarProjection (f : H →L[ℂ] H) := isStarProjection_starProjection
      exact ⟨Subtype.ext hf1.isIdempotentElem.eq, Subtype.ext hf1.isSelfAdjoint.star_eq⟩
    have hfq : StarProjection.ProjLe f q := by
      rw [projLe_iff_cornerSubspace_le hf hq]
      intro y hy
      have hyU : y ∈ U := Submodule.starProjection_eq_self_iff.mp
        (VonNeumannAlgebra.mem_cornerSubspace_iff.mp hy)
      have hU_le : U ≤ VonNeumannAlgebra.cornerSubspace q.1 := by
        apply Submodule.topologicalClosure_minimal
        · rintro _ ⟨x, rfl⟩
          rw [VonNeumannAlgebra.mem_cornerSubspace_iff]
          change (q.1 * (q.1 * e'.1)) x = (q.1 * e'.1) x
          rw [← mul_assoc, hq_clm.isIdempotentElem.eq]
        · exact VonNeumannAlgebra.isClosed_cornerSubspace q.1
      exact hU_le hyU
    have hf1 : f ≠ 1 := fun h1 ↦ hq1 (by have := hfq.mul_eq; rwa [h1, one_mul] at this)
    have hf0 : f ≠ 0 := fun h0 ↦ by
      have hqe' : q * e' = 0 := Subtype.ext (ContinuousLinearMap.ext fun x ↦ by
        have hmem : (q.1 * e'.1) x ∈ U := Submodule.le_topologicalClosure _ ⟨x, rfl⟩
        have hfx : U.starProjection ((q.1 * e'.1) x) = 0 :=
          congrArg (fun a : M ↦ (a : H →L[ℂ] H) ((q.1 * e'.1) x)) h0
        rwa [Submodule.starProjection_eq_self_iff.mpr hmem] at hfx)
      have hle_meet : StarProjection.ProjLe e' (VonNeumannAlgebra.projMeet p (1 - q)) :=
        (projMeet_projLe_iff he' hp hq.one_sub).mpr ⟨he'p, projLe_one_sub_iff_mul_eq_zero.mpr
          (StarProjection.mul_eq_zero_symm_of_isStarProjection hq he' hqe')⟩
      have h0' := hle_meet.mul_eq
      rw [hmeet, mul_zero] at h0'
      exact he'0 h0'.symm
    have hef : e * f = 0 := by
      apply StarProjection.mul_eq_zero_symm_of_isStarProjection hf he
      apply Subtype.ext; change U.starProjection * e.1 = 0
      rw [← VonNeumannAlgebra.starProjection_cornerSubspace_eq
        (VonNeumannAlgebra.isStarProjection_coe he),
        Submodule.starProjection_mul_starProjection_eq_zero_iff]
      apply Submodule.topologicalClosure_minimal
      · rintro _ ⟨x, rfl⟩ v hv
        have he_clm := VonNeumannAlgebra.isStarProjection_coe he
        calc ⟪v, (q.1 * e'.1) x⟫_ℂ = ⟪e.1 v, (q.1 * e'.1) x⟫_ℂ := by
              rw [VonNeumannAlgebra.mem_cornerSubspace_iff.mp hv]
          _ = ⟪v, (star e.1) ((q.1 * e'.1) x)⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right e.1 v _).symm
          _ = ⟪v, ((e * q * e' : M) : H →L[ℂ] H) x⟫_ℂ := by
              rw [he_clm.isSelfAdjoint.star_eq]; simp [mul_assoc]
          _ = 0 := by rw [heqe']; simp
      · exact (VonNeumannAlgebra.cornerSubspace e.1).isClosed_orthogonal
    let ve : PositiveZeroDivisor M := ⟨e, isPositiveZeroDivisor_of_isStarProjection he he0 he1⟩
    let vf : PositiveZeroDivisor M := ⟨f, isPositiveZeroDivisor_of_isStarProjection hf hf0 hf1⟩
    have h1 : (posZeroDivisorGraph M).Adj S ve := by
      rw [posZeroDivisorGraph_adj]; exact mul_eq_zero_of_projLe_kerProj he hep
    have h2 : (posZeroDivisorGraph M).Adj ve vf := by
      rw [posZeroDivisorGraph_adj]; exact hef
    have h3 : (posZeroDivisorGraph M).Adj vf T := by
      rw [posZeroDivisorGraph_adj]
      exact (mul_eq_zero_comm_of_nonneg T.coe_nonneg vf.coe_nonneg).mp
        (mul_eq_zero_of_projLe_kerProj hf hfq)
    let w : (posZeroDivisorGraph M).Walk S T := .cons h1 (.cons h2 (.cons h3 .nil))
    exact (SimpleGraph.edist_le w).trans (by simp [w])

/-- **Corollary 2.1 (non-Type-I extended diameter)** (,
`Positive_Graph-ZDRR.tex`, lines 616--657): For any diffuse von Neumann algebra $M$ on a
complex Hilbert space $H$, $\mathrm{ediam}\,\Gamma_+(M) \le 3$. -/
theorem ediam_posZeroDivisorGraph_le_three_of_isDiffuse
    {M : VonNeumannAlgebra H} (hdiff : StarProjection.IsDiffuse M) :
    (posZeroDivisorGraph M).ediam ≤ 3 :=
  SimpleGraph.ediam_le_of_edist_le (edist_le_three_of_isDiffuse hdiff)

/-- **Corollary 2.1 (non-Type-I connectedness)** (,
`Positive_Graph-ZDRR.tex`, lines 616--657): For any diffuse von Neumann algebra $M$ on a
nontrivial complex Hilbert space $H$, $\Gamma_+(M)$ is connected. -/
theorem connected_posZeroDivisorGraph_of_isDiffuse [Nontrivial H]
    {M : VonNeumannAlgebra H} (hdiff : StarProjection.IsDiffuse M) :
    (posZeroDivisorGraph M).Connected := by
  have h1ne : (1 : M) ≠ 0 := fun h0 ↦ by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact hx (congrArg (fun a : M ↦ (a : H →L[ℂ] H) x) h0)
  have hnotmin := (StarProjection.isDiffuse_iff.mp hdiff) 1
  rw [StarProjection.isMinimalProjection_iff] at hnotmin; push Not at hnotmin
  obtain ⟨e, he, _, he0, he1⟩ := hnotmin h1ne (IsStarProjection.one M)
  have _ : Nonempty (PositiveZeroDivisor M) :=
    ⟨⟨e, isPositiveZeroDivisor_of_isStarProjection he he0 he1⟩⟩
  exact SimpleGraph.connected_of_ediam_ne_top
    (ne_top_of_le_ne_top (by decide) (ediam_posZeroDivisorGraph_le_three_of_isDiffuse hdiff))

/-- **Corollary 2.1 (non-Type-I diameter)** (,
`Positive_Graph-ZDRR.tex`, lines 616--657): For any diffuse von Neumann algebra $M$ on a
complex Hilbert space $H$, $\mathrm{diam}\,\Gamma_+(M) \le 3$. -/
theorem diam_posZeroDivisorGraph_le_three_of_isDiffuse
    {M : VonNeumannAlgebra H} (hdiff : StarProjection.IsDiffuse M) :
    (posZeroDivisorGraph M).diam ≤ 3 := by
  rw [SimpleGraph.diam]
  exact ENat.toNat_le_of_le_natCast (ediam_posZeroDivisorGraph_le_three_of_isDiffuse hdiff)

end NonTypeIFactors


end Papers.arxiv_2610_15160
