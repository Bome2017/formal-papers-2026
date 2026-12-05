module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, "Towards A
   Goldfarb-Idnani Variant for Strongly Monotone Linear-Quadratic Games", arXiv:2605.16002v1,
   https://arxiv.org/abs/2605.16002v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2605_16002.EquilibriumKKT

/-!
# Pseudogradient Strong Monotonicity, Equilibrium Uniqueness, and LCP Reformulations

This module formalizes Section 3 of Alberto Bemporad, *Towards A Goldfarb-Idnani Variant for
Strongly Monotone Linear-Quadratic Games* (`arXiv:2605.16002v1`):

1. **Properties of the pseudogradient matrix (Section 3.2)**:
   - Potential game characterization (`isSymm_G_iff_symPartG_eq`,
     `isJointKKT_iff_isQPKKT_of_isSymm_G`): when $G = G_s$, the joint KKT system coincides with
     the KKT conditions of a single convex quadratic program.
   - Positive definiteness of the inverse pseudogradient (`Lemma \ref{lem:Ginv_pd}`):
     `isUnit_G_of_symPartG_posDef` ($G^{-1}$ exists under $G_s \succ 0$),
     `dotProduct_G_inv_mulVec_pos` ($x^\top G^{-1} x > 0$ for all $x \neq 0$), and
     `symPartMatrix_G_inv_posDef` ($\mathrm{symPartMatrix}(G^{-1}) \succ 0$).
   - Strong monotonicity of $F(x) = Gx + g$ and existence and uniqueness of a variational GNE
     (`exists_pos_isStronglyMonotoneOperatorOn_pseudogradientEuclidean`,
     `existsUnique_isVariationalInequalityGNE_of_symPartG_posDef`,
     `existsUnique_isJointKKT_x_of_symPartG_posDef`).
   - Full row-rank reduction (`exists_fullRowRank_submatrix_eq_setOf`): any consistent system
     $Ex = f$ is equivalent to a full-row-rank subsystem $E_S x = f_S$.
2. **Linear complementarity problem reformulations (Section 3.1)**:
   - **Primal Lemke LCP** (`primalLemkeMatrix`, `primalLemkeVec`,
     `primalLemke_lcp_iff_lowerBoundedJointKKT`): equivalence between the lower-bounded
     equality-free joint KKT conditions and `Complementarity.IsLCPSolution`.
   - **Dual Lemke LCP (equality-free)** (`dualLemkeNoEqMatrix`, `dualLemkeNoEqVec`,
     `dualLemkeNoEq_lcp_iff_exists_isJointKKT`): equivalence with `Complementarity.IsLCPSolution`
     for $(A G^{-1} A^\top, b + A G^{-1} g)$.
   - **Dual Lemke LCP with equalities `\eqref{eq:dual_lemke_LCP}`** (`kktSaddleMatrix`,
     `isUnit_kktSaddleMatrix`, `dualLemkeEq_saddle_elim_iff`,
     `dualLemkeEq_lcp_iff_exists_isJointKKT`): block elimination of $(x, \nu)$ and equivalence with
     a reduced LCP in $\lambda$ alone.

## Main declarations

- `LinearQuadraticGame.isSymm_G_iff_symPartG_eq`,
  `LinearQuadraticGame.isJointKKT_iff_isQPKKT_of_isSymm_G`.
- `LinearQuadraticGame.isUnit_G_of_symPartG_posDef`,
  `LinearQuadraticGame.dotProduct_G_inv_mulVec_pos`,
  `LinearQuadraticGame.symPartMatrix_G_inv_posDef`.
- `LinearQuadraticGame.exists_pos_isStronglyMonotoneOperatorOn_pseudogradientEuclidean`,
  `LinearQuadraticGame.existsUnique_isVariationalInequalityGNE_of_symPartG_posDef`,
  `LinearQuadraticGame.existsUnique_isJointKKT_x_of_symPartG_posDef`,
  `Papers.arxiv_2605_16002.exists_fullRowRank_submatrix_eq_setOf`.
- `LinearQuadraticGame.primalLemkeMatrix`, `LinearQuadraticGame.primalLemkeVec`,
  `LinearQuadraticGame.IsLowerBoundedJointKKT`,
  `LinearQuadraticGame.primalLemke_lcp_iff_lowerBoundedJointKKT`,
  `LinearQuadraticGame.dualLemkeNoEqMatrix`, `LinearQuadraticGame.dualLemkeNoEqVec`,
  `LinearQuadraticGame.dualLemkeNoEq_lcp_iff_isJointKKT`,
  `LinearQuadraticGame.dualLemkeNoEq_lcp_iff_exists_isJointKKT`,
  `LinearQuadraticGame.kktSaddleMatrix`, `LinearQuadraticGame.isUnit_kktSaddleMatrix`,
  `LinearQuadraticGame.dualLemkeEq_saddle_elim_iff`,
  `LinearQuadraticGame.dualLemkeEqMatrix`, `LinearQuadraticGame.dualLemkeEqVec`,
  `LinearQuadraticGame.dualLemkeEq_lcp_iff_isJointKKT`,
  `LinearQuadraticGame.dualLemkeEq_lcp_iff_exists_isJointKKT`,
  `Papers.arxiv_2605_16002.twoPlayerCoupledExample_dualLemkeEq_sign_counterexample`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2605.16002v1`), Section 3
(`\label{sec:prelim}`):
- Section 3.1.1 (lines 196–210): `primalLemkeMatrix`, `primalLemkeVec`,
  `IsLowerBoundedJointKKT`, `primalLemke_lcp_iff_lowerBoundedJointKKT`.
- Section 3.1.2 `\eqref{eq:dual_lemke_LCP}` (lines 211–225): `dualLemkeNoEqMatrix`,
  `dualLemkeNoEqVec`, `dualLemkeNoEq_lcp_iff_exists_isJointKKT`, `kktSaddleMatrix`,
  `isUnit_kktSaddleMatrix`, `dualLemkeEq_saddle_elim_iff`, `dualLemkeEqMatrix`, `dualLemkeEqVec`,
  `dualLemkeEq_lcp_iff_exists_isJointKKT`.
- Section 3.2 (lines 235–264): `isSymm_G_iff_symPartG_eq`, `isJointKKT_iff_isQPKKT_of_isSymm_G`,
  `existsUnique_isVariationalInequalityGNE_of_symPartG_posDef`,
  `exists_fullRowRank_submatrix_eq_setOf`, and Lemma `\ref{lem:Ginv_pd}`
  (`isUnit_G_of_symPartG_posDef`, `dotProduct_G_inv_mulVec_pos`, `symPartMatrix_G_inv_posDef`).

## Formalization notes

In `main.tex` line 222 (`\eqref{eq:dual_lemke_LCP}`), the right-hand side vector inside
`-[[G, Eᵀ], [E, 0]]⁻¹ [g + Aᵀ λ; f]` carries `+f` instead of `-f` (whereas `E x = f` requires
`[G, Eᵀ; E, 0] [x; ν] = -[g + Aᵀ λ; -f]`). `dualLemkeEq_saddle_elim_iff` formalizes the exact
repaired identity with `-f`, and `twoPlayerCoupledExample_dualLemkeEq_sign_counterexample`
exhibits the failure of the un-negated `+f` formula when `f ≠ 0`.
-/

@[expose] public section

namespace Papers.arxiv_2605_16002

open Matrix Set
open scoped BigOperators InnerProductSpace Matrix NNReal

/-! ### Full Row-Rank Reduction for Consistent Linear Systems -/

section FullRowRankReduction

/-- Any consistent system of linear equations `E *ᵥ x = f` admits a subset of rows `S : Finset ρ`
such that `E_S` has full row rank `Fintype.card S` and defines the exact same solution set
`{x | E *ᵥ x = f} = {x | E_S *ᵥ x = f_S}`. -/
theorem exists_fullRowRank_submatrix_eq_setOf {ρ γ : Type*} [Fintype γ]
    (E : Matrix ρ γ ℝ) (f : ρ → ℝ) (hcons : ∃ x₀ : γ → ℝ, E *ᵥ x₀ = f) :
    ∃ S : Finset ρ,
      (E.submatrix (Subtype.val : S → ρ) id).rank = Fintype.card S ∧
      ∀ x : γ → ℝ, E *ᵥ x = f ↔
        (E.submatrix (Subtype.val : S → ρ) id) *ᵥ x = fun r : S ↦ f r.1 := by
  classical
  obtain ⟨x₀, hx₀⟩ := hcons
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent ℝ (Set.range fun r : ρ ↦ E r)
  let e : Fin (Nat.card s) ≃ s := (@Finite.equivFin s hs_ind.finite).symm
  let pick : Fin (Nat.card s) → ρ := fun k ↦ (hs_sub (e k).2).choose
  have hpick_spec : ∀ k, E (pick k) = (e k).1 := fun k ↦ (hs_sub (e k).2).choose_spec
  have hpick_inj : Function.Injective pick := fun k₁ k₂ h ↦ e.injective <| Subtype.ext <| by
    rw [← hpick_spec k₁, ← hpick_spec k₂, h]
  let S : Finset ρ := Finset.univ.image pick
  have hS_ind : LinearIndependent ℝ (fun r : S ↦ E r.1) := by
    let g : Fin (Nat.card s) ≃ S :=
      Equiv.ofBijective (fun k ↦ ⟨pick k, Finset.mem_image_of_mem pick (Finset.mem_univ k)⟩)
        ⟨fun k₁ k₂ h ↦ hpick_inj (congrArg Subtype.val h), fun ⟨r, hr⟩ ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
          exact ⟨k, rfl⟩⟩
    have heq : (fun r : S ↦ E r.1) = (Subtype.val : s → γ → ℝ) ∘ e ∘ g.symm := by
      ext r a
      have hg : pick (g.symm r) = r.1 := congrArg Subtype.val (g.apply_symm_apply r)
      have hp := congrFun (hpick_spec (g.symm r)) a
      rw [hg] at hp
      exact hp
    rw [heq]
    exact (hs_ind.comp e e.injective).comp g.symm g.symm.injective
  have hrank : (E.submatrix (Subtype.val : S → ρ) id).rank = Fintype.card S := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hrange : Set.range (E.submatrix (Subtype.val : S → ρ) id).row =
        Set.range (fun r : S ↦ E r.1) := rfl
    rw [hrange]
    exact finrank_span_eq_card hS_ind
  refine ⟨S, hrank, fun x ↦ ⟨fun hx ↦ funext fun r ↦ congrFun hx r.1, fun hxS ↦ ?_⟩⟩
  ext i
  have hs_sub_span : s ⊆ Set.range (fun r : S ↦ E r.1) := by
    intro v hv
    let k := e.symm ⟨v, hv⟩
    refine ⟨⟨pick k, Finset.mem_image_of_mem pick (Finset.mem_univ k)⟩, ?_⟩
    dsimp only
    rw [hpick_spec k]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
  have hi_mem : E i ∈ Submodule.span ℝ (Set.range fun r : S ↦ E r.1) := by
    have h1 : E i ∈ Submodule.span ℝ s := by
      rw [hs_span]
      exact Submodule.subset_span ⟨i, rfl⟩
    exact Submodule.span_mono hs_sub_span h1
  have hdiff : ∀ v ∈ Submodule.span ℝ (Set.range fun r : S ↦ E r.1),
      v ⬝ᵥ (x - x₀) = 0 := by
    intro v hv
    refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
      (fun u w _ _ hu hw ↦ by rw [add_dotProduct, hu, hw, add_zero])
      (fun a u _ hu ↦ by rw [smul_dotProduct, hu, smul_zero]) hv
    rcases hu with ⟨r, rfl⟩
    have hr1 : E r.1 ⬝ᵥ x = f r.1 := congrFun hxS r
    have hr0 : E r.1 ⬝ᵥ x₀ = f r.1 := congrFun hx₀ r.1
    rw [dotProduct_sub, hr1, hr0, sub_self]
  have hEi := hdiff (E i) hi_mem
  have hEi0 : E i ⬝ᵥ x₀ = f i := congrFun hx₀ i
  rw [dotProduct_sub] at hEi
  change E i ⬝ᵥ x = f i
  linarith

end FullRowRankReduction

namespace LinearQuadraticGame

section PotentialCharacterization

variable {ι : Type*} {act : ι → Type*} {κ ρ : Type*}

/-- A game is a potential game (`G = G_s`) if and only if its pseudogradient matrix `G` is
symmetric. -/
theorem isSymm_G_iff_symPartG_eq (game : LinearQuadraticGame ι act κ ρ) :
    game.G.IsSymm ↔ game.symPartG = game.G := by
  refine ⟨symPartMatrix_eq_self_of_isSymm, fun h ↦ ?_⟩
  rw [← h]
  exact isSymm_symPartMatrix game.G

/-- When `G` is symmetric and no equalities are present, the joint KKT conditions `\eqref{eq:KKT}`
coincide with the KKT conditions of the potential QP `(1/2) xᵀ G x + gᵀ x` subject to `A x ≤ b`. -/
theorem isJointKKT_iff_isQPKKT_of_isSymm_G [Fintype ι] [∀ i, Fintype (act i)]
    [Fintype κ] [Fintype ρ] [IsEmpty ρ]
    (game : LinearQuadraticGame ι act κ ρ) (x : (Σ i, act i) → ℝ)
    (lam : κ → ℝ) (nu : ρ → ℝ) :
    game.IsJointKKT x lam nu ↔ Optimization.IsQPKKT game.G game.g game.A game.b x lam := by
  rw [isJointKKT_iff_coord_comp, Optimization.isQPKKT_iff, Optimization.isQPFeasible_iff]
  have hE : game.E *ᵥ x = game.f := funext fun r ↦ isEmptyElim r
  have hET : game.Eᵀ *ᵥ nu = 0 := funext fun p ↦ by simp [mulVec, dotProduct]
  simp only [hE, hET, add_zero, true_and]
  constructor
  · rintro ⟨hstat, hfeas, hnonneg, hcomp⟩
    refine ⟨hfeas, hnonneg, hcomp, ?_⟩
    simpa [add_assoc, add_left_comm, add_comm] using hstat
  · rintro ⟨hfeas, hnonneg, hcomp, hstat⟩
    refine ⟨?_, hfeas, hnonneg, hcomp⟩
    simpa [add_assoc, add_left_comm, add_comm] using hstat

end PotentialCharacterization

section PropertiesOfPseudogradient

variable {ι : Type*} {act : ι → Type*} {κ ρ : Type*}
variable [Fintype ι] [∀ i, Fintype (act i)]

section StrongMonotonicity

variable [DecidableEq ι] [∀ i, DecidableEq (act i)]

/-- **Lemma (`\ref{lem:Ginv_pd}`, invertibility)**: under Assumption `\ref{ass:strong_mono}`
(`G_s ≻ 0`), the pseudogradient matrix `G` is nonsingular (`IsUnit G`). -/
theorem isUnit_G_of_symPartG_posDef {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) : IsUnit game.G := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx0, hGx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos : 0 < x ⬝ᵥ (game.symPartG *ᵥ x) := by
    simpa using hG.dotProduct_mulVec_pos hx0
  rw [symPartG_def, dotProduct_symPartMatrix_mulVec, hGx, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Lemma (`\ref{lem:Ginv_pd}`, positive definiteness of quadratic form)**: under
Assumption `\ref{ass:strong_mono}` (`G_s ≻ 0`), `xᵀ G⁻¹ x > 0` for every nonzero vector `x`. -/
theorem dotProduct_G_inv_mulVec_pos {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) {x : (Σ i, act i) → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (game.G⁻¹ *ᵥ x) := by
  have hdet : IsUnit game.G.det :=
    (Matrix.isUnit_iff_isUnit_det game.G).mp (isUnit_G_of_symPartG_posDef hG)
  let y : (Σ i, act i) → ℝ := game.G⁻¹ *ᵥ x
  have hGy : game.G *ᵥ y = x := by
    dsimp only [y]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv game.G hdet, one_mulVec]
  have hy : y ≠ 0 := by
    intro hy0
    apply hx
    rw [← hGy, hy0, mulVec_zero]
  have hpos : 0 < y ⬝ᵥ (game.symPartG *ᵥ y) := by
    simpa using hG.dotProduct_mulVec_pos hy
  rw [symPartG_def, dotProduct_symPartMatrix_mulVec] at hpos
  have heq : x ⬝ᵥ (game.G⁻¹ *ᵥ x) = y ⬝ᵥ (game.G *ᵥ y) := by
    calc x ⬝ᵥ (game.G⁻¹ *ᵥ x)
        = (game.G *ᵥ y) ⬝ᵥ y := by rw [hGy]
      _ = y ⬝ᵥ (game.G *ᵥ y) := dotProduct_comm _ _
  rwa [heq]

/-- Under Assumption `\ref{ass:strong_mono}`, the symmetric part of `G⁻¹` is positive definite. -/
theorem symPartMatrix_G_inv_posDef {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) : (symPartMatrix game.G⁻¹).PosDef :=
  (symPartMatrix_posDef_iff game.G⁻¹).mpr fun _ hx ↦ dotProduct_G_inv_mulVec_pos hG hx

end StrongMonotonicity

private lemma euclidean_inner_eq_dot (u v : EuclideanSpace ℝ (Σ i, act i)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma norm_sq_eq_dotProduct_self (u : EuclideanSpace ℝ (Σ i, act i)) :
    ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
  rw [← real_inner_self_eq_norm_sq, euclidean_inner_eq_dot]

/-- Under Assumption `\ref{ass:strong_mono}` (`G_s ≻ 0`), the affine pseudogradient
`F(x) = G x + g` is `α`-strongly monotone on `Set.univ` for some `α > 0`. -/
theorem exists_pos_isStronglyMonotoneOperatorOn_pseudogradientEuclidean
    {game : LinearQuadraticGame ι act κ ρ} (hG : game.symPartG.PosDef) :
    ∃ α > 0, GameTheory.IsStronglyMonotoneOperatorOn Set.univ α game.pseudogradientEuclidean := by
  obtain ⟨α, hα, hray⟩ := Optimization.exists_pos_le_dotProduct_mulVec_of_posDef hG
  refine ⟨α, hα, fun u _ v _ ↦ ?_⟩
  let d : (Σ i, act i) → ℝ := (u - v).ofLp
  have hdiff : (game.pseudogradientEuclidean u - game.pseudogradientEuclidean v).ofLp =
      game.G *ᵥ d := by
    ext p
    simp only [WithLp.ofLp_sub, ofLp_pseudogradientEuclidean, Pi.add_apply, Pi.sub_apply, d,
      mulVec_sub]
    ring
  rw [euclidean_inner_eq_dot, hdiff, norm_sq_eq_dotProduct_self]
  have hsym := hray d
  rw [symPartG_def, dotProduct_symPartMatrix_mulVec] at hsym
  dsimp only [d] at hsym ⊢
  rw [dotProduct_comm (game.G *ᵥ (u - v).ofLp)]
  exact hsym

/-- The affine pseudogradient `F(x) = G x + g` is globally Lipschitz on
`EuclideanSpace ℝ (Σ i, act i)`. -/
theorem exists_lipschitzWith_pseudogradientEuclidean
    (game : LinearQuadraticGame ι act κ ρ) :
    ∃ L : ℝ≥0, LipschitzWith L game.pseudogradientEuclidean := by
  let Lmap : EuclideanSpace ℝ (Σ i, act i) →ₗ[ℝ] EuclideanSpace ℝ (Σ i, act i) :=
    { toFun := fun u ↦ WithLp.toLp 2 (game.G *ᵥ u.ofLp)
      map_add' := fun u v ↦ by ext p; simp [mulVec_add]
      map_smul' := fun a u ↦ by ext p; simp [mulVec_smul] }
  let Llin : EuclideanSpace ℝ (Σ i, act i) →L[ℝ] EuclideanSpace ℝ (Σ i, act i) :=
    Lmap.toContinuousLinearMap
  refine ⟨‖Llin‖₊, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  have hdiff : game.pseudogradientEuclidean u - game.pseudogradientEuclidean v = Llin (u - v) := by
    ext p
    change (game.G *ᵥ u.ofLp + game.g) p - (game.G *ᵥ v.ofLp + game.g) p =
      (game.G *ᵥ (u - v).ofLp) p
    rw [WithLp.ofLp_sub, mulVec_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [dist_eq_norm, dist_eq_norm, hdiff]
  exact Llin.le_opNorm (u - v)

/-- **Existence and uniqueness of v-GNE** (Section 3.2, citing Facchinei–Pang Thm. 2.3.3):
under Assumptions `\ref{ass:strong_mono}` (`G_s ≻ 0`) and `\ref{ass:calX}` (`X ≠ ∅`), there
exists a unique variational generalized Nash equilibrium `xStar`. -/
theorem existsUnique_isVariationalInequalityGNE_of_symPartG_posDef [Finite κ] [Finite ρ]
    {game : LinearQuadraticGame ι act κ ρ} (hG : game.symPartG.PosDef)
    (hfeas : game.feasibleSet.Nonempty) :
    ∃! x, game.IsVariationalInequalityGNE x := by
  obtain ⟨α, hα, hstrong⟩ :=
    game.exists_pos_isStronglyMonotoneOperatorOn_pseudogradientEuclidean hG
  obtain ⟨L₀, hlip₀⟩ := game.exists_lipschitzWith_pseudogradientEuclidean
  let L : ℝ := max α (L₀ : ℝ)
  have hL : α ≤ L := le_max_left _ _
  have hlip : ∀ u ∈ game.feasibleSetEuclidean, ∀ v ∈ game.feasibleSetEuclidean,
      ‖game.pseudogradientEuclidean u - game.pseudogradientEuclidean v‖ ≤ L * ‖u - v‖ := by
    intro u _ v _
    have h0 := hlip₀.dist_le_mul u v
    rw [dist_eq_norm, dist_eq_norm] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hneE : game.feasibleSetEuclidean.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hfeas
    exact ⟨WithLp.toLp 2 x₀, hx₀⟩
  obtain ⟨uStar, huStar, huniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      hneE game.isClosed_feasibleSetEuclidean.isComplete game.convex_feasibleSetEuclidean
      hα hL (fun u _ v _ ↦ hstrong u (mem_univ _) v (mem_univ _)) hlip
  refine ⟨uStar.ofLp, huStar, fun y hy ↦ ?_⟩
  have heq := huniq (WithLp.toLp 2 y) hy
  exact congrArg WithLp.ofLp heq

/-- Under Assumptions `\ref{ass:strong_mono}` and `\ref{ass:calX}`, there exists a unique primal
profile `xStar` admitting joint KKT multipliers `(lam, nu)`. -/
theorem existsUnique_isJointKKT_x_of_symPartG_posDef [Fintype κ] [Fintype ρ]
    {game : LinearQuadraticGame ι act κ ρ} (hG : game.symPartG.PosDef)
    (hfeas : game.feasibleSet.Nonempty) :
    ∃! x, ∃ lam nu, game.IsJointKKT x lam nu := by
  obtain ⟨xStar, hxStar, huniq⟩ :=
    game.existsUnique_isVariationalInequalityGNE_of_symPartG_posDef hG hfeas
  refine ⟨xStar, game.isVariationalInequalityGNE_iff_exists_isJointKKT.mp hxStar, fun y hy ↦ ?_⟩
  exact huniq y (game.isVariationalInequalityGNE_iff_exists_isJointKKT.mpr hy)

end PropertiesOfPseudogradient

/-! ### Linear Complementarity Problem (LCP) Reformulations -/

section LCPReformulations

variable {ι : Type*} {act : ι → Type*} {κ ρ : Type*}
variable [Fintype ι] [∀ i, Fintype (act i)]

section PrimalLemke

variable [Fintype κ]

/-- Primal Lemke LCP matrix `M = [[G, Aᵀ], [-A, 0]]` from Section 3.1.1. -/
def primalLemkeMatrix (game : LinearQuadraticGame ι act κ ρ) :
    Matrix ((Σ i, act i) ⊕ κ) ((Σ i, act i) ⊕ κ) ℝ :=
  Matrix.fromBlocks game.G game.Aᵀ (-game.A) 0

/-- Primal Lemke LCP constant vector `q = [G ℓ + g; b - A ℓ]` from Section 3.1.1. -/
def primalLemkeVec (game : LinearQuadraticGame ι act κ ρ) (ell : (Σ i, act i) → ℝ) :
    (Σ i, act i) ⊕ κ → ℝ :=
  Sum.elim (game.G *ᵥ ell + game.g) (game.b - game.A *ᵥ ell)

/-- Equality-free joint KKT conditions with explicit finite lower bounds `ell ≤ x` and
lower-bound multipliers `mu ≥ 0` (Section 3.1.1). -/
def IsLowerBoundedJointKKT (game : LinearQuadraticGame ι act κ ρ)
    (ell x : (Σ i, act i) → ℝ) (lam : κ → ℝ) (mu : (Σ i, act i) → ℝ) : Prop :=
  game.G *ᵥ x + game.g + game.Aᵀ *ᵥ lam - mu = 0 ∧
    (∀ k, (game.A *ᵥ x) k ≤ game.b k) ∧
    (∀ p, ell p ≤ x p) ∧
    (∀ k, 0 ≤ lam k) ∧
    (∀ p, 0 ≤ mu p) ∧
    lam ⬝ᵥ (game.A *ᵥ x - game.b) = 0 ∧
    mu ⬝ᵥ (x - ell) = 0

/-- **Primal Lemke LCP equivalence (Section 3.1.1)**: setting `y = x - ell` and
`mu = G y + Aᵀ lam + (G ell + g)`, `(Sum.elim y lam)` solves `LCP(M, q)` if and only if
`(x, lam, mu)` satisfies the lower-bounded joint KKT system. -/
theorem primalLemke_lcp_iff_lowerBoundedJointKKT (game : LinearQuadraticGame ι act κ ρ)
    (ell y : (Σ i, act i) → ℝ) (lam : κ → ℝ) :
    Complementarity.IsLCPSolution (game.primalLemkeMatrix) (game.primalLemkeVec ell)
        (Sum.elim y lam) ↔
      game.IsLowerBoundedJointKKT ell (y + ell) lam
        (game.G *ᵥ y + game.Aᵀ *ᵥ lam + (game.G *ᵥ ell + game.g)) := by
  rw [Complementarity.isLCPSolution_iff_dotProduct_eq_zero, IsLowerBoundedJointKKT]
  let mu : (Σ i, act i) → ℝ := game.G *ᵥ y + game.Aᵀ *ᵥ lam + (game.G *ᵥ ell + game.g)
  let s : κ → ℝ := game.b - game.A *ᵥ (y + ell)
  have hMv : game.primalLemkeMatrix *ᵥ (Sum.elim y lam) + game.primalLemkeVec ell =
      Sum.elim mu s := by
    ext idx
    rcases idx with p | k
    · simp [primalLemkeMatrix, primalLemkeVec, Matrix.fromBlocks_mulVec, mu]
    · simp only [primalLemkeMatrix, primalLemkeVec, Matrix.fromBlocks_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, neg_mulVec,
        Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Sum.elim_inr, mulVec_add, s]
      ring
  rw [hMv]
  have hnonneg1 : (∀ idx, 0 ≤ (Sum.elim y lam) idx) ↔
      (∀ p, ell p ≤ (y + ell) p) ∧ (∀ k, 0 ≤ lam k) := by
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
    exact and_congr (forall_congr' fun p ↦ ⟨fun hy ↦ by linarith, fun h ↦ by linarith⟩) Iff.rfl
  have hnonneg2 : (∀ idx, 0 ≤ (Sum.elim mu s) idx) ↔
      (∀ p, 0 ≤ mu p) ∧ (∀ k, (game.A *ᵥ (y + ell)) k ≤ game.b k) := by
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, s, Pi.sub_apply, sub_nonneg]
  have hstat : game.G *ᵥ (y + ell) + game.g + game.Aᵀ *ᵥ lam - mu = 0 := by
    ext p
    simp only [mu, mulVec_add, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
    ring
  have hdot : (Sum.elim y lam) ⬝ᵥ (Sum.elim mu s) =
      mu ⬝ᵥ ((y + ell) - ell) - lam ⬝ᵥ (game.A *ᵥ (y + ell) - game.b) := by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, s, Pi.sub_apply]
    have h1 : ∑ p : Σ i, act i, y p * mu p =
        ∑ p : Σ i, act i, mu p * ((y + ell) p - ell p) :=
      Finset.sum_congr rfl fun p _ ↦ by simp only [Pi.add_apply]; ring
    have h2 : ∑ k : κ, lam k * (game.b k - (game.A *ᵥ (y + ell)) k) =
        -(∑ k : κ, lam k * ((game.A *ᵥ (y + ell)) k - game.b k)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2, sub_eq_add_neg]
  rw [hnonneg1, hnonneg2, hdot]
  constructor
  · rintro ⟨⟨hy, hlam⟩, ⟨hmu, hs⟩, hcomp⟩
    have hterm1 : 0 ≤ mu ⬝ᵥ ((y + ell) - ell) :=
      Finset.sum_nonneg fun p _ ↦ by
        have hp := hy p
        simp only [Pi.sub_apply, Pi.add_apply] at hp ⊢
        exact mul_nonneg (hmu p) (by linarith)
    have hterm2 : 0 ≤ -(lam ⬝ᵥ (game.A *ᵥ (y + ell) - game.b)) := by
      rw [← dotProduct_neg]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (hlam k) (by simp only [Pi.neg_apply, Pi.sub_apply]; linarith [hs k])
    refine ⟨hstat, hs, hy, hlam, hmu, ?_, ?_⟩ <;> linarith
  · rintro ⟨_, hs, hy, hlam, hmu, hc1, hc2⟩
    refine ⟨⟨hy, hlam⟩, ⟨hmu, hs⟩, ?_⟩
    rw [hc1, hc2, sub_zero]

end PrimalLemke

section DualLemkeNoEq

variable [Fintype κ] [Fintype ρ] [IsEmpty ρ] [DecidableEq ι] [∀ i, DecidableEq (act i)]

/-- Equality-free Dual Lemke LCP matrix `M = A G⁻¹ Aᵀ` from Section 3.1.2. -/
noncomputable def dualLemkeNoEqMatrix (game : LinearQuadraticGame ι act κ ρ) : Matrix κ κ ℝ :=
  game.A * game.G⁻¹ * game.Aᵀ

/-- Equality-free Dual Lemke LCP constant vector `q = b + A G⁻¹ g` from Section 3.1.2. -/
noncomputable def dualLemkeNoEqVec (game : LinearQuadraticGame ι act κ ρ) : κ → ℝ :=
  game.b + game.A *ᵥ (game.G⁻¹ *ᵥ game.g)

/-- **Dual Lemke LCP equivalence without equalities (Section 3.1.2)**: under
Assumption `\ref{ass:strong_mono}`, `(x, lam, 0)` satisfies `IsJointKKT` if and only if
`x = -G⁻¹(g + Aᵀ lam)` and `lam` solves `LCP(A G⁻¹ Aᵀ, b + A G⁻¹ g)`. -/
theorem dualLemkeNoEq_lcp_iff_isJointKKT {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) (x : (Σ i, act i) → ℝ) (lam : κ → ℝ) :
    game.IsJointKKT x lam 0 ↔
      x = -(game.G⁻¹ *ᵥ (game.g + game.Aᵀ *ᵥ lam)) ∧
        Complementarity.IsLCPSolution game.dualLemkeNoEqMatrix game.dualLemkeNoEqVec lam := by
  have hdet : IsUnit game.G.det :=
    (Matrix.isUnit_iff_isUnit_det game.G).mp (isUnit_G_of_symPartG_posDef hG)
  rw [isJointKKT_iff_coord_comp, Complementarity.isLCPSolution_iff]
  have hE : game.E *ᵥ x = game.f := funext fun r ↦ isEmptyElim r
  have hET : game.Eᵀ *ᵥ (0 : ρ → ℝ) = 0 := by simp
  simp only [hE, hET, add_zero, true_and]
  have hstat_iff : game.G *ᵥ x + game.g + game.Aᵀ *ᵥ lam = 0 ↔
      x = -(game.G⁻¹ *ᵥ (game.g + game.Aᵀ *ᵥ lam)) := by
    constructor
    · intro hstat
      have hGx : game.G *ᵥ x = -(game.g + game.Aᵀ *ᵥ lam) := by
        ext p; have hp := congrFun hstat p; simp only [Pi.add_apply, Pi.zero_apply] at hp
        simp only [Pi.neg_apply, Pi.add_apply]; linarith
      have hmul := congrArg (game.G⁻¹ *ᵥ ·) hGx
      rwa [mulVec_mulVec, Matrix.nonsing_inv_mul game.G hdet, one_mulVec, mulVec_neg] at hmul
    · intro hx
      rw [hx, mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv game.G hdet, one_mulVec]
      ext p; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]; ring
  have hres_eq : ∀ (hx : x = -(game.G⁻¹ *ᵥ (game.g + game.Aᵀ *ᵥ lam))) (k : κ),
      (game.dualLemkeNoEqMatrix *ᵥ lam + game.dualLemkeNoEqVec) k =
        -((game.A *ᵥ x) k - game.b k) := by
    intro hx k
    rw [hx]
    simp only [dualLemkeNoEqMatrix, dualLemkeNoEqVec, mulVec_neg, mulVec_add, mulVec_mulVec,
      Matrix.mul_assoc, Pi.add_apply, Pi.neg_apply]
    ring
  rw [hstat_iff]
  refine ⟨fun ⟨hx, hprim, hdual, hcomp⟩ ↦ ⟨hx, hdual, fun k ↦ ?_, fun k ↦ ?_⟩,
    fun ⟨hx, hdual, hprim, hcomp⟩ ↦ ⟨hx, fun k ↦ ?_, hdual, fun k ↦ ?_⟩⟩
  · rw [hres_eq hx k]; linarith [hprim k]
  · rw [hres_eq hx k, mul_neg, neg_eq_zero]; exact hcomp k
  · have h1 := hprim k; rw [hres_eq hx k] at h1; linarith
  · have h1 := hcomp k; rw [hres_eq hx k, mul_neg, neg_eq_zero] at h1; exact h1

/-- Existential Dual Lemke LCP equivalence without equalities (Section 3.1.2). -/
theorem dualLemkeNoEq_lcp_iff_exists_isJointKKT {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) (lam : κ → ℝ) :
    (∃ x, game.IsJointKKT x lam 0) ↔
      Complementarity.IsLCPSolution game.dualLemkeNoEqMatrix game.dualLemkeNoEqVec lam := by
  constructor
  · rintro ⟨x, hx⟩
    exact ((dualLemkeNoEq_lcp_iff_isJointKKT hG x lam).mp hx).2
  · intro hlcp
    exact ⟨-(game.G⁻¹ *ᵥ (game.g + game.Aᵀ *ᵥ lam)),
      (dualLemkeNoEq_lcp_iff_isJointKKT hG _ lam).mpr ⟨rfl, hlcp⟩⟩

end DualLemkeNoEq

section DualLemkeWithEq

variable [Fintype ρ] [DecidableEq ι] [∀ i, DecidableEq (act i)] [DecidableEq ρ]

/-- Joint KKT saddle-point matrix `K = [[G, Eᵀ], [E, 0]]` in `\eqref{eq:dual_lemke_LCP}`. -/
def kktSaddleMatrix (game : LinearQuadraticGame ι act κ ρ) :
    Matrix ((Σ i, act i) ⊕ ρ) ((Σ i, act i) ⊕ ρ) ℝ :=
  Matrix.fromBlocks game.G game.Eᵀ game.E 0

/-- Under Assumption `\ref{ass:strong_mono}` and full row rank of `E`, the equality Schur
complement `E G⁻¹ Eᵀ` is nonsingular. -/
theorem isUnit_eqSchurComplement {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) (hE : game.E.rank = Fintype.card ρ) :
    IsUnit (game.E * game.G⁻¹ * game.Eᵀ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hSv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hE_ind : LinearIndependent ℝ game.E.row := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    have hrk := hE
    rw [Matrix.rank_eq_finrank_span_row] at hrk
    exact hrk.symm
  have hETv : game.Eᵀ *ᵥ v ≠ 0 := by
    intro h0
    apply hv0
    ext r
    have hsum : ∑ i : ρ, v i • game.E.row i = 0 := by
      ext p
      have hp := congrFun h0 p
      simpa [mulVec, dotProduct, mul_comm] using hp
    exact Fintype.linearIndependent_iff.mp hE_ind v hsum r
  have hpos := dotProduct_G_inv_mulVec_pos hG hETv
  have heq : (game.Eᵀ *ᵥ v) ⬝ᵥ (game.G⁻¹ *ᵥ (game.Eᵀ *ᵥ v)) =
      v ⬝ᵥ ((game.E * game.G⁻¹ * game.Eᵀ) *ᵥ v) := by
    calc (game.Eᵀ *ᵥ v) ⬝ᵥ (game.G⁻¹ *ᵥ (game.Eᵀ *ᵥ v))
        = ((game.Eᵀ *ᵥ v) ᵥ* game.G⁻¹) ⬝ᵥ (game.Eᵀ *ᵥ v) :=
          dotProduct_mulVec _ _ _
      _ = ((v ᵥ* game.E) ᵥ* game.G⁻¹) ⬝ᵥ (game.Eᵀ *ᵥ v) := by
          rw [← vecMul_transpose, transpose_transpose]
      _ = (v ᵥ* (game.E * game.G⁻¹)) ⬝ᵥ (game.Eᵀ *ᵥ v) := by
          rw [vecMul_vecMul]
      _ = v ⬝ᵥ ((game.E * game.G⁻¹) *ᵥ (game.Eᵀ *ᵥ v)) := by
          rw [← dotProduct_mulVec]
      _ = v ⬝ᵥ ((game.E * game.G⁻¹ * game.Eᵀ) *ᵥ v) := by
          rw [mulVec_mulVec]
  rw [heq, hSv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Invertibility of the KKT saddle-point matrix `[[G, Eᵀ], [E, 0]]` in
`\eqref{eq:dual_lemke_LCP}`. -/
theorem isUnit_kktSaddleMatrix {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) (hE : game.E.rank = Fintype.card ρ) :
    IsUnit (game.kktSaddleMatrix) := by
  let _ : Invertible game.G := (isUnit_G_of_symPartG_posDef hG).invertible
  have hSchur : IsUnit (0 - game.E * ⅟game.G * game.Eᵀ) := by
    rw [zero_sub]
    have hinv : ⅟game.G = game.G⁻¹ := Matrix.invOf_eq_nonsing_inv game.G
    rw [hinv]
    exact (isUnit_eqSchurComplement hG hE).neg
  let _ : Invertible (0 - game.E * ⅟game.G * game.Eᵀ) := hSchur.invertible
  let _ : Invertible game.kktSaddleMatrix :=
    Matrix.fromBlocks₁₁Invertible game.G game.Eᵀ game.E 0
  exact isUnit_of_invertible game.kktSaddleMatrix

/-- **Saddle-point elimination `\eqref{eq:dual_lemke_LCP}` (repaired sign on `f`)**: under
Assumption `\ref{ass:strong_mono}` and full row rank of `E`, `(x, nu)` satisfies stationarity and
equality feasibility `E x = f` for multiplier `lam` if and only if
`[x; nu] = -[[G, Eᵀ], [E, 0]]⁻¹ [g + Aᵀ lam; -f]`. -/
theorem dualLemkeEq_saddle_elim_iff [Fintype κ] {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) (hE : game.E.rank = Fintype.card ρ)
    (x : (Σ i, act i) → ℝ) (lam : κ → ℝ) (nu : ρ → ℝ) :
    (game.G *ᵥ x + game.g + game.Aᵀ *ᵥ lam + game.Eᵀ *ᵥ nu = 0 ∧ game.E *ᵥ x = game.f) ↔
      Sum.elim x nu =
        -(game.kktSaddleMatrix⁻¹ *ᵥ Sum.elim (game.g + game.Aᵀ *ᵥ lam) (-game.f)) := by
  have hdet : IsUnit game.kktSaddleMatrix.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_kktSaddleMatrix hG hE)
  have hsys_iff :
      (game.G *ᵥ x + game.g + game.Aᵀ *ᵥ lam + game.Eᵀ *ᵥ nu = 0 ∧ game.E *ᵥ x = game.f) ↔
        game.kktSaddleMatrix *ᵥ Sum.elim x nu = -Sum.elim (game.g + game.Aᵀ *ᵥ lam) (-game.f) := by
    constructor
    · rintro ⟨h1, h2⟩
      ext idx
      rcases idx with p | r
      · simp only [kktSaddleMatrix, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
          Sum.elim_comp_inr, Sum.elim_inl, Pi.neg_apply, Pi.add_apply]
        have hp := congrFun h1 p
        simp only [Pi.add_apply, Pi.zero_apply] at hp
        linarith
      · simp only [kktSaddleMatrix, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
          Sum.elim_comp_inr, zero_mulVec, add_zero, Sum.elim_inr, Pi.neg_apply, neg_neg]
        exact congrFun h2 r
    · intro hsys
      refine ⟨?_, ?_⟩
      · ext p
        have hp := congrFun hsys (Sum.inl p)
        simp only [kktSaddleMatrix, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
          Sum.elim_comp_inr, Sum.elim_inl, Pi.neg_apply, Pi.add_apply] at hp
        simp only [Pi.add_apply, Pi.zero_apply]
        linarith
      · ext r
        have hr := congrFun hsys (Sum.inr r)
        simp only [kktSaddleMatrix, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
          Sum.elim_comp_inr, zero_mulVec, add_zero, Sum.elim_inr, Pi.neg_apply, neg_neg] at hr
        exact hr
  rw [hsys_iff]
  constructor
  · intro hsys
    have hmul := congrArg (game.kktSaddleMatrix⁻¹ *ᵥ ·) hsys
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul game.kktSaddleMatrix hdet, one_mulVec,
      mulVec_neg] at hmul
  · intro hsol
    rw [hsol, mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv game.kktSaddleMatrix hdet,
      one_mulVec]

/-- Top-left block `P = [K⁻¹]₁₁` of the inverse KKT saddle-point matrix. -/
noncomputable def dualLemkeEqPrimalBlock (game : LinearQuadraticGame ι act κ ρ) :
    Matrix (Σ i, act i) (Σ i, act i) ℝ :=
  game.kktSaddleMatrix⁻¹.submatrix Sum.inl Sum.inl

/-- Equality-constrained baseline primal vector `x₀ = -[K⁻¹ [g; -f]]₁`. -/
noncomputable def dualLemkeEqBaselineX (game : LinearQuadraticGame ι act κ ρ) :
    (Σ i, act i) → ℝ :=
  fun p ↦ -(game.kktSaddleMatrix⁻¹ *ᵥ Sum.elim game.g (-game.f)) (Sum.inl p)

/-- Reduced Dual Lemke LCP matrix `M_eq = A P Aᵀ` with equality constraints (Section 3.1.2). -/
noncomputable def dualLemkeEqMatrix (game : LinearQuadraticGame ι act κ ρ) : Matrix κ κ ℝ :=
  game.A * game.dualLemkeEqPrimalBlock * game.Aᵀ

/-- Reduced Dual Lemke LCP vector `q_eq = b - A x₀` with equality constraints (Section 3.1.2). -/
noncomputable def dualLemkeEqVec (game : LinearQuadraticGame ι act κ ρ) : κ → ℝ :=
  game.b - game.A *ᵥ game.dualLemkeEqBaselineX

private lemma dualLemkeEq_primal_formula [Fintype κ] (game : LinearQuadraticGame ι act κ ρ)
    (lam : κ → ℝ) :
    (fun p ↦ -(game.kktSaddleMatrix⁻¹ *ᵥ Sum.elim (game.g + game.Aᵀ *ᵥ lam) (-game.f))
        (Sum.inl p)) =
      game.dualLemkeEqBaselineX - (game.dualLemkeEqPrimalBlock * game.Aᵀ) *ᵥ lam := by
  ext p
  have hsplit : Sum.elim (game.g + game.Aᵀ *ᵥ lam) (-game.f) =
      Sum.elim game.g (-game.f) + Sum.elim (game.Aᵀ *ᵥ lam) (0 : ρ → ℝ) := by
    ext idx; rcases idx with q | r <;> simp
  rw [hsplit, mulVec_add]
  simp only [Pi.add_apply, Pi.sub_apply, dualLemkeEqBaselineX, dualLemkeEqPrimalBlock]
  have hblock : (game.kktSaddleMatrix⁻¹ *ᵥ Sum.elim (game.Aᵀ *ᵥ lam) (0 : ρ → ℝ)) (Sum.inl p) =
      ((game.kktSaddleMatrix⁻¹.submatrix Sum.inl Sum.inl * game.Aᵀ) *ᵥ lam) p := by
    rw [← mulVec_mulVec]
    simp [mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hblock]
  ring

/-- **Dual Lemke LCP equivalence with equalities (Section 3.1.2)**: under
Assumption `\ref{ass:strong_mono}` and full row rank of `E`, `(x, lam, nu)` solves the joint
KKT system `\eqref{eq:KKT}` if and only if `(x, nu)` is given by `\eqref{eq:dual_lemke_LCP}`
(with `-f`) and `lam` solves `LCP(A P Aᵀ, b - A x₀)`. -/
theorem dualLemkeEq_lcp_iff_isJointKKT [Fintype κ] {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) (hE : game.E.rank = Fintype.card ρ)
    (x : (Σ i, act i) → ℝ) (lam : κ → ℝ) (nu : ρ → ℝ) :
    game.IsJointKKT x lam nu ↔
      Sum.elim x nu = -(game.kktSaddleMatrix⁻¹ *ᵥ Sum.elim (game.g + game.Aᵀ *ᵥ lam) (-game.f)) ∧
        Complementarity.IsLCPSolution game.dualLemkeEqMatrix game.dualLemkeEqVec lam := by
  rw [isJointKKT_iff_coord_comp, Complementarity.isLCPSolution_iff]
  have helim := dualLemkeEq_saddle_elim_iff hG hE x lam nu
  have hres : ∀ (hs : Sum.elim x nu =
        -(game.kktSaddleMatrix⁻¹ *ᵥ Sum.elim (game.g + game.Aᵀ *ᵥ lam) (-game.f))) (k : κ),
      (game.dualLemkeEqMatrix *ᵥ lam + game.dualLemkeEqVec) k =
        -((game.A *ᵥ x) k - game.b k) := by
    intro hs k
    have hx : x = game.dualLemkeEqBaselineX - (game.dualLemkeEqPrimalBlock * game.Aᵀ) *ᵥ lam := by
      rw [← dualLemkeEq_primal_formula]
      ext p
      exact congrFun hs (Sum.inl p)
    rw [hx]
    simp only [dualLemkeEqMatrix, dualLemkeEqVec, mulVec_sub, mulVec_mulVec, Matrix.mul_assoc,
      Pi.add_apply, Pi.sub_apply]
    ring
  constructor
  · rintro ⟨hstat, heq, hprim, hdual, hcomp⟩
    have hs := helim.mp ⟨hstat, heq⟩
    refine ⟨hs, hdual, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [hres hs k]; linarith [hprim k]
    · rw [hres hs k, mul_neg, neg_eq_zero]; exact hcomp k
  · rintro ⟨hs, hdual, hprim, hcomp⟩
    obtain ⟨hstat, heq⟩ := helim.mpr hs
    refine ⟨hstat, heq, fun k ↦ ?_, hdual, fun k ↦ ?_⟩
    · have h1 := hprim k; rw [hres hs k] at h1; linarith
    · have h1 := hcomp k; rw [hres hs k, mul_neg, neg_eq_zero] at h1; exact h1

/-- Existential Dual Lemke LCP equivalence with equalities (Section 3.1.2). -/
theorem dualLemkeEq_lcp_iff_exists_isJointKKT [Fintype κ] {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) (hE : game.E.rank = Fintype.card ρ) (lam : κ → ℝ) :
    (∃ x nu, game.IsJointKKT x lam nu) ↔
      Complementarity.IsLCPSolution game.dualLemkeEqMatrix game.dualLemkeEqVec lam := by
  constructor
  · rintro ⟨x, nu, hkkt⟩
    exact ((dualLemkeEq_lcp_iff_isJointKKT hG hE x lam nu).mp hkkt).2
  · intro hlcp
    let sol := -(game.kktSaddleMatrix⁻¹ *ᵥ Sum.elim (game.g + game.Aᵀ *ᵥ lam) (-game.f))
    refine ⟨fun p ↦ sol (Sum.inl p), fun r ↦ sol (Sum.inr r),
      (dualLemkeEq_lcp_iff_isJointKKT hG hE _ lam _).mpr ⟨?_, hlcp⟩⟩
    ext idx; rcases idx with p | r <;> rfl

end DualLemkeWithEq

end LCPReformulations

end LinearQuadraticGame

/-! ### Sign Discrepancy Counterexample for `\eqref{eq:dual_lemke_LCP}` -/

section DualLemkeSignCounterexample

/-- Counterexample to the literal `+f` sign in `main.tex` line 222 (`\eqref{eq:dual_lemke_LCP}`):
at the unique v-GNE `(xStar, lamStar, nuStar)` of `twoPlayerCoupledExample` (which satisfies all
standing hypotheses of the paper), `Sum.elim xStar nuStar` differs from
`-(kktSaddleMatrix⁻¹ *ᵥ Sum.elim (g + Aᵀ *ᵥ lamStar) f)` because `E xStar = f = ![2] ≠ -![2]`. -/
theorem twoPlayerCoupledExample_dualLemkeEq_sign_counterexample :
    let xStar : (Σ _ : Fin 2, Fin 1) → ℝ := fun p ↦ if p.1 = 0 then 1 / 2 else 3 / 2
    let lamStar : Fin 2 → ℝ := ![0, 3 / 2]
    let nuStar : Fin 1 → ℝ := ![-5 / 2]
    twoPlayerCoupledExample.IsJointKKT xStar lamStar nuStar ∧
      Sum.elim xStar nuStar ≠
        -(twoPlayerCoupledExample.kktSaddleMatrix⁻¹ *ᵥ
          Sum.elim (twoPlayerCoupledExample.g + twoPlayerCoupledExample.Aᵀ *ᵥ lamStar)
            twoPlayerCoupledExample.f) := by
  intro xStar lamStar nuStar
  have hvgne := twoPlayerCoupledExample_unique_vgne
  refine ⟨hvgne.1, fun heq ↦ ?_⟩
  have hass := twoPlayerCoupledExample_satisfies_assumptions
  have hdet : IsUnit twoPlayerCoupledExample.kktSaddleMatrix.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (twoPlayerCoupledExample.isUnit_kktSaddleMatrix hass.2.2.1 hass.2.2.2.2)
  have hmul := congrArg (twoPlayerCoupledExample.kktSaddleMatrix *ᵥ ·) heq
  rw [mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec] at hmul
  have hrow := congrFun hmul (Sum.inr 0)
  rw [twoPlayerCoupledExample_def] at hrow
  simp only [LinearQuadraticGame.kktSaddleMatrix, Sum.elim_inr, Pi.neg_apply,
    mulVec, dotProduct, Matrix.cons_val_zero, xStar] at hrow
  simp [Fintype.sum_sigma] at hrow
  norm_num at hrow

end DualLemkeSignCounterexample

end Papers.arxiv_2605_16002
