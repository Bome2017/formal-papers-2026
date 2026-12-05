module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Ingrosso,
   "A Note on Additive Diameter", arXiv:2609.06023 (v1), https://arxiv.org/abs/2609.06023v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2609_06023.Basic
public import Papers.arxiv_2609_06023.PolyFrame
public import Papers.arxiv_2609_06023.UpperRightBlock
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Reduction of Additive Diameter Bounds to Borel-Stable Subspaces

This module formalizes Section 2.4 (`grassmannBadLocus` $X_{d,k}$ and Proposition 2.1) of
Ernesto Ingrosso, "A Note on Additive Diameter"
(`arXiv:2609.06023v1`), together with its unconditional instantiation to the standard
upper-triangular Borel subgroup `upperBorelSL n` of $\mathrm{SL}_n(\mathbb{C})$ acting by
conjugation on $\mathfrak{sl}_n(\mathbb{C})$.

## Main declarations

* `IsConnectedSolvableAlgSubgroup`: connected solvable complex linear algebraic subgroups $B \le G$
  with respect to $\rho : G \to \mathrm{GL}(V)$.
* `grassmannBadLocus`, `mem_grassmannBadLocus_groupTranslate_iff`,
  `exists_borelStable_mem_grassmannBadLocus`: the Grassmannian bad locus
  $X_{d,k} = \{U \in \mathrm{Gr}(V, d) : \mathrm{diam}^G_+(V, U) > k\}$, its
  $G$-invariance, and existence of a $B$-stable point when nonempty.
* `borel_additive_diameter_reduction`: **Proposition 2.1**,
  reducing upper bounds on $\mathrm{diam}^G_+(V, U)$ for $U \in \mathrm{Gr}(V, d)$ to
  $B$-stable subspaces.
* `upperBorelSLOp`, `isConnectedSolvableAlgSubgroup_upperBorelSLOp`,
  `borel_additive_diameter_reduction_slConj`,
  `upperRightBlockClosed_additive_diameter_reduction_slConj`: instantiation to `upperBorelSL n`
  acting by conjugation on $\mathfrak{sl}_n(\mathbb{C})$.

## Source correspondence

* Section 2.4: `grassmannBadLocus`, `mem_grassmannBadLocus_groupTranslate_iff`,
  `exists_borelStable_mem_grassmannBadLocus`, `borel_additive_diameter_reduction`,
  `isConnectedSolvableAlgSubgroup_upperBorelSLOp`,
  `borel_additive_diameter_reduction_slConj`,
  `upperRightBlockClosed_additive_diameter_reduction_slConj`.
-/

@[expose] public section

namespace Papers.arxiv_2609_06023

open LieAlgebra.SpecialLinear Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

section BorelFixedPointAndReduction

variable {G : Type*} [Group G]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Inductive characterization of connected solvable complex linear algebraic subgroups `B ≤ G`
with respect to a representation `ρ : Representation ℂ G V`: built from `⊥` by normal extensions
along polynomial additive one-parameter subgroups `ℂ → G` and Laurent-polynomial multiplicative
one-parameter subgroups `ℂˣ →* G`. -/
inductive IsConnectedSolvableAlgSubgroup (ρ : Representation ℂ G V) : Subgroup G → Prop where
  | bot : IsConnectedSolvableAlgSubgroup ρ ⊥
  | eq_of_eq {H B : Subgroup G} (hH : IsConnectedSolvableAlgSubgroup ρ H) (heq : H = B) :
      IsConnectedSolvableAlgSubgroup ρ B
  | adjoin_poly_add {H B : Subgroup G}
      (hH : IsConnectedSolvableAlgSubgroup ρ H)
      (φ : ℂ → G)
      (hφ_zero : φ 0 = 1)
      (hφ_add : ∀ a b : ℂ, φ (a + b) = φ a * φ b)
      (hpoly : IsPolyEndCurve fun s ↦ ρ (φ s))
      (hnorm : ∀ c : ℂ, ∀ h ∈ H, φ c * h * (φ c)⁻¹ ∈ H)
      (hdecomp : ∀ b ∈ B, ∃ c : ℂ, (φ c)⁻¹ * b ∈ H) :
      IsConnectedSolvableAlgSubgroup ρ B
  | adjoin_laurent_mul {H B : Subgroup G}
      (hH : IsConnectedSolvableAlgSubgroup ρ H)
      (γ : ℂˣ →* G)
      (M : ℕ)
      (A : ℂ → Module.End ℂ V)
      (hA : IsPolyEndCurve A)
      (hγ_poly : ∀ t : ℂˣ, A (t : ℂ) = ((t : ℂ) ^ M) • ρ (γ t))
      (hnorm : ∀ t : ℂˣ, ∀ h ∈ H, γ t * h * (γ t)⁻¹ ∈ H)
      (hdecomp : ∀ b ∈ B, ∃ t : ℂˣ, (γ t)⁻¹ * b ∈ H) :
      IsConnectedSolvableAlgSubgroup ρ B

/-- **Section 2.4 (`X_{d, k}`)**: the Grassmannian locus of `d`-dimensional subspaces `U ≤ V`
whose `G`-additive diameter strictly exceeds `k`. -/
def grassmannBadLocus (ρ : Representation ℂ G V) (d k : ℕ) : Set (Submodule ℂ V) :=
  { U | Module.finrank ℂ U = d ∧ (k : ℕ∞) < groupAddDiam ρ U }

/-- `groupAddDiam` is invariant under `G`-translation `U ↦ U^g`. -/
theorem groupAddDiam_groupTranslate (ρ : Representation ℂ G V) (U : Submodule ℂ V) (g₀ : G) :
    groupAddDiam ρ (groupTranslate ρ U g₀) = groupAddDiam ρ U := by
  have hle : ∀ (W : Submodule ℂ V) (x : G),
      groupAddDiam ρ W ≤ groupAddDiam ρ (groupTranslate ρ W x) := by
    intro W x
    refine sInf_le_sInf ?_
    rintro m ⟨k, hk1, rfl, g, hspan⟩
    refine ⟨k, hk1, rfl, fun i ↦ g i * x, ?_⟩
    simpa [groupTranslate_mul] using hspan
  apply le_antisymm
  · have h := hle (groupTranslate ρ U g₀) g₀⁻¹
    rwa [← groupTranslate_mul, inv_mul_cancel, groupTranslate_one] at h
  · exact hle U g₀

/-- `grassmannBadLocus ρ d k` (`X_{d, k}`) is `G`-invariant. -/
theorem mem_grassmannBadLocus_groupTranslate_iff
    (ρ : Representation ℂ G V) (d k : ℕ) (U : Submodule ℂ V) (g : G) :
    groupTranslate ρ U g ∈ grassmannBadLocus ρ d k ↔ U ∈ grassmannBadLocus ρ d k := by
  simp [grassmannBadLocus, finrank_groupTranslate, groupAddDiam_groupTranslate]

private lemma span_smul_range_eq {d : ℕ} {c : ℂ} (hc : c ≠ 0) (v : Fin d → V) :
    Submodule.span ℂ (Set.range fun j : Fin d ↦ c • v j) =
      Submodule.span ℂ (Set.range v) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hv : v j = c⁻¹ • (c • v j) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hv]
    exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span ⟨j, rfl⟩)

private lemma groupTranslate_basis_span_eq {d : ℕ} (ρ : Representation ℂ G V)
    {U : Submodule ℂ V} (bU : Module.Basis (Fin d) ℂ U) (g : G) :
    Submodule.span ℂ (Set.range fun j : Fin d ↦ ρ g (bU j : V)) = groupTranslate ρ U g := by
  have hU : Submodule.span ℂ (Set.range fun j : Fin d ↦ (bU j : V)) = U := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact (bU j).2
    · intro u hu
      have hmem : (⟨u, hu⟩ : U) ∈ Submodule.span ℂ (Set.range bU) := by
        rw [bU.span_eq]
        trivial
      have hmap : U.subtype ⟨u, hu⟩ ∈ (Submodule.span ℂ (Set.range bU)).map U.subtype :=
        Submodule.mem_map_of_mem hmem
      rw [Submodule.map_span, ← Set.range_comp] at hmap
      exact hmap
  calc
    Submodule.span ℂ (Set.range fun j : Fin d ↦ ρ g (bU j : V))
      = (Submodule.span ℂ (Set.range fun j : Fin d ↦ (bU j : V))).map (ρ g) := by
          rw [Submodule.map_span, ← Set.range_comp]
          rfl
    _ = U.map (ρ g) := congrArg (Submodule.map (ρ g)) hU
    _ = groupTranslate ρ U g := rfl

/-- **Borel fixed-point theorem on `grassmannBadLocus ρ d k`**: if `X_{d, k}` is nonempty and
`B ≤ G` satisfies `IsConnectedSolvableAlgSubgroup ρ B`, then `X_{d, k}` contains a `B`-stable
subspace. -/
theorem exists_borelStable_mem_grassmannBadLocus [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} {B : Subgroup G}
    (hB : IsConnectedSolvableAlgSubgroup ρ B) {d k : ℕ}
    {U : Submodule ℂ V} (hU : U ∈ grassmannBadLocus ρ d k) :
    ∃ W ∈ grassmannBadLocus ρ d k, ∀ b ∈ B, groupTranslate ρ W b ≤ W := by
  induction hB with
  | bot =>
    refine ⟨U, hU, ?_⟩
    intro b hb
    rw [Subgroup.mem_bot.mp hb, groupTranslate_one]
  | eq_of_eq _ heq ih =>
    subst heq
    exact ih
  | @adjoin_laurent_mul H B _ γ M A hA hγ_poly hnorm hdecomp ih =>
    obtain ⟨U₁, hU₁_bad, hU₁_H⟩ := ih
    rcases hU₁_bad with ⟨hU₁_dim, hU₁_diam⟩
    let bU₁ : Module.Basis (Fin d) ℂ U₁ := Module.finBasisOfFinrankEq ℂ U₁ hU₁_dim
    let P (j : Fin d) (t : ℂ) : V := A t (bU₁ j : V)
    have hP_poly : ∀ j : Fin d, IsPolyVecCurve (P j) := fun j ↦
      isPolyVecCurve_end_apply hA (bU₁ j : V)
    have hP1_eq : (fun j : Fin d ↦ P j 1) = fun j : Fin d ↦ (bU₁ j : V) := by
      ext j
      have h1 := DFunLike.congr_fun (hγ_poly 1) (bU₁ j : V)
      simpa [P, map_one] using h1
    have hP1_li : LinearIndependent ℂ (fun j : Fin d ↦ P j 1) := by
      rw [hP1_eq]
      exact bU₁.linearIndependent.map' U₁.subtype (Submodule.ker_subtype U₁)
    obtain ⟨Q, hQ_poly, hQ0_li, hQ_span⟩ := exists_polyFrame_li_zero hP_poly hP1_li
    have hPt_span : ∀ (t : ℂ) (ht : t ≠ 0),
        Submodule.span ℂ (Set.range fun j : Fin d ↦ Q j t) =
          groupTranslate ρ U₁ (γ (Units.mk0 t ht)) := by
      intro t ht
      rw [hQ_span t ht]
      let u_t : ℂˣ := Units.mk0 t ht
      have hfun : (fun j : Fin d ↦ P j t) =
          fun j : Fin d ↦ (t ^ M) • ρ (γ u_t) (bU₁ j : V) := by
        ext j
        have h := DFunLike.congr_fun (hγ_poly u_t) (bU₁ j : V)
        simpa [P, u_t] using h
      rw [hfun, span_smul_range_eq (pow_ne_zero M ht), groupTranslate_basis_span_eq ρ bU₁]
    let W : Submodule ℂ V := Submodule.span ℂ (Set.range fun j : Fin d ↦ Q j 0)
    have hW_dim : Module.finrank ℂ W = d := by
      rw [finrank_span_eq_card hQ0_li, Fintype.card_fin]
    have hW_diam : (k : ℕ∞) < groupAddDiam ρ W := by
      by_contra hle
      push Not at hle
      obtain ⟨m, _, hmk, g, hspan⟩ := exists_of_groupAddDiam_le_nat hle
      obtain ⟨t, ht0, hspan_t⟩ := exists_ne_zero_iSup_groupTranslate_eq_top ρ hQ_poly g hspan
      rw [hPt_span t ht0] at hspan_t
      have hdiam_le : groupAddDiam ρ (groupTranslate ρ U₁ (γ (Units.mk0 t ht0))) ≤ m :=
        groupAddDiam_le_of_iSup_eq_top (by omega) hspan_t
      rw [groupAddDiam_groupTranslate] at hdiam_le
      have hle_k : groupAddDiam ρ U₁ ≤ k := le_trans hdiam_le (Nat.cast_le.mpr hmk)
      exact not_lt_of_ge hle_k hU₁_diam
    have hW_H : ∀ h ∈ H, groupTranslate ρ W h ≤ W := by
      intro h hh
      rw [groupTranslate_def, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine mem_span_zero_of_cofinite hQ_poly (isPolyVecCurve_map (ρ h) (hQ_poly i))
        hQ0_li ({0} : Finset ℂ) ?_
      intro t ht0
      simp only [Finset.mem_singleton] at ht0
      let u_t : ℂˣ := Units.mk0 t ht0
      rw [hPt_span t ht0]
      have hQi_mem : Q i t ∈ groupTranslate ρ U₁ (γ u_t) := by
        rw [← hPt_span t ht0]
        exact Submodule.subset_span ⟨i, rfl⟩
      have hmap_mem : ρ h (Q i t) ∈ groupTranslate ρ U₁ (h * γ u_t) := by
        rw [groupTranslate_mul]
        exact Submodule.mem_map_of_mem hQi_mem
      let h' : G := γ u_t⁻¹ * h * (γ u_t⁻¹)⁻¹
      have hh' : h' ∈ H := hnorm u_t⁻¹ h hh
      have hconj : h * γ u_t = γ u_t * h' := by
        dsimp only [h']
        rw [map_inv, inv_inv, ← mul_assoc (γ u_t) ((γ u_t)⁻¹ * h),
          ← mul_assoc (γ u_t) (γ u_t)⁻¹, mul_inv_cancel, one_mul]
      rw [hconj, groupTranslate_mul] at hmap_mem
      exact groupTranslate_mono ρ (hU₁_H h' hh') (γ u_t) hmap_mem
    have hW_γ : ∀ a : ℂˣ, groupTranslate ρ W (γ a) ≤ W := by
      intro a
      rw [groupTranslate_def, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain ⟨_, R, hR_poly, hR_ev⟩ :=
        exists_homogVecCurve hQ_poly (Polynomial.C (a : ℂ) * Polynomial.X) 1
      have hR_eq : ∀ (j : Fin d) (t : ℂ), R j t = Q j ((a : ℂ) * t) := by
        intro j t
        have hev := hR_ev j t (by simp)
        simpa using hev
      have hR0_eq : (fun j : Fin d ↦ R j 0) = fun j : Fin d ↦ Q j 0 := by
        ext j
        simp [hR_eq]
      have hR0_li : LinearIndependent ℂ (fun j : Fin d ↦ R j 0) := by
        rwa [hR0_eq]
      have hmem0 := mem_span_zero_of_cofinite hR_poly
        (isPolyVecCurve_map (ρ (γ a)) (hQ_poly i)) hR0_li ({0} : Finset ℂ) (by
          intro t ht0
          simp only [Finset.mem_singleton] at ht0
          let u_t : ℂˣ := Units.mk0 t ht0
          have hat_ne : (a : ℂ) * t ≠ 0 := mul_ne_zero a.ne_zero ht0
          have hR_span : Submodule.span ℂ (Set.range fun j : Fin d ↦ R j t) =
              groupTranslate ρ U₁ (γ (a * u_t)) := by
            have hfun : (fun j : Fin d ↦ R j t) = fun j : Fin d ↦ Q j ((a : ℂ) * t) :=
              funext fun j ↦ hR_eq j t
            rw [hfun, hPt_span ((a : ℂ) * t) hat_ne]
            have hu_eq : Units.mk0 ((a : ℂ) * t) hat_ne = a * u_t := by
              ext
              rfl
            rw [hu_eq]
          rw [hR_span]
          have hQi_mem : Q i t ∈ groupTranslate ρ U₁ (γ u_t) := by
            rw [← hPt_span t ht0]
            exact Submodule.subset_span ⟨i, rfl⟩
          have hmap_mem : ρ (γ a) (Q i t) ∈ groupTranslate ρ U₁ (γ a * γ u_t) := by
            rw [groupTranslate_mul]
            exact Submodule.mem_map_of_mem hQi_mem
          rwa [← map_mul] at hmap_mem)
      rwa [hR0_eq] at hmem0
    refine ⟨W, ⟨hW_dim, hW_diam⟩, ?_⟩
    intro b hb
    obtain ⟨a, ha⟩ := hdecomp b hb
    have hb_eq : b = γ a * ((γ a)⁻¹ * b) := by simp
    rw [hb_eq, groupTranslate_mul]
    exact (groupTranslate_mono ρ (hW_H _ ha) (γ a)).trans (hW_γ a)
  | @adjoin_poly_add H B _ φ hφ_zero hφ_add hpoly hnorm hdecomp ih =>
    obtain ⟨U₁, hU₁_bad, hU₁_H⟩ := ih
    rcases hU₁_bad with ⟨hU₁_dim, hU₁_diam⟩
    have hφ_neg : ∀ c : ℂ, (φ c)⁻¹ = φ (-c) := by
      intro c
      apply inv_eq_of_mul_eq_one_right
      rw [← hφ_add, add_neg_cancel, hφ_zero]
    obtain ⟨rA, pA, TA, hpTA⟩ := hpoly
    let M : ℕ := Finset.univ.sup fun l : Fin rA ↦ (pA l).natDegree
    let A (t : ℂ) : Module.End ℂ V :=
      ∑ l : Fin rA, (homogSubst M 1 Polynomial.X (pA l)).eval t • TA l
    have hA_poly : IsPolyEndCurve A :=
      ⟨rA, fun l ↦ homogSubst M 1 Polynomial.X (pA l), TA, fun _ ↦ rfl⟩
    have hA_inv : ∀ (t : ℂ), t ≠ 0 → A t = (t ^ M) • ρ (φ t⁻¹) := by
      intro t ht
      dsimp only [A]
      have hp_inv : ρ (φ t⁻¹) = ∑ l : Fin rA, (pA l).eval t⁻¹ • TA l := hpTA t⁻¹
      rw [hp_inv, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hdeg : (pA l).natDegree ≤ M :=
        Finset.le_sup (f := fun i : Fin rA ↦ (pA i).natDegree) (Finset.mem_univ l)
      have hev := eval_homogSubst (u := 1) (w := Polynomial.X) hdeg (t := t) (by simpa using ht)
      simp only [Polynomial.eval_one, Polynomial.eval_X, one_div] at hev
      rw [hev, mul_smul]
    let bU₁ : Module.Basis (Fin d) ℂ U₁ := Module.finBasisOfFinrankEq ℂ U₁ hU₁_dim
    let P (j : Fin d) (t : ℂ) : V := A t (bU₁ j : V)
    have hP_poly : ∀ j : Fin d, IsPolyVecCurve (P j) := fun j ↦
      isPolyVecCurve_end_apply hA_poly (bU₁ j : V)
    have hP1_li : LinearIndependent ℂ (fun j : Fin d ↦ P j 1) := by
      have hP1_eq : (fun j : Fin d ↦ P j 1) = fun j : Fin d ↦ ρ (φ 1) (bU₁ j : V) := by
        ext j
        have h1 := DFunLike.congr_fun (hA_inv 1 one_ne_zero) (bU₁ j : V)
        simpa [P] using h1
      rw [hP1_eq]
      have hker : LinearMap.ker (ρ (φ 1)) = ⊥ := by
        rw [LinearMap.ker_eq_bot]
        intro x y hxy
        have hinv := congrArg (ρ (φ (-1))) hxy
        have hmul : ρ (φ (-1)) * ρ (φ 1) = 1 := by
          rw [← map_mul, ← hφ_add, neg_add_cancel, hφ_zero, map_one]
        have hx : (ρ (φ (-1)) * ρ (φ 1)) x = x := by
          rw [hmul]
          rfl
        have hy : (ρ (φ (-1)) * ρ (φ 1)) y = y := by
          rw [hmul]
          rfl
        exact hx.symm.trans (hinv.trans hy)
      exact (bU₁.linearIndependent.map' U₁.subtype (Submodule.ker_subtype U₁)).map' (ρ (φ 1)) hker
    obtain ⟨Q, hQ_poly, hQ0_li, hQ_span⟩ := exists_polyFrame_li_zero hP_poly hP1_li
    have hPt_span : ∀ (t : ℂ), t ≠ 0 →
        Submodule.span ℂ (Set.range fun j : Fin d ↦ Q j t) =
          groupTranslate ρ U₁ (φ t⁻¹) := by
      intro t ht
      rw [hQ_span t ht]
      have hfun : (fun j : Fin d ↦ P j t) =
          fun j : Fin d ↦ (t ^ M) • ρ (φ t⁻¹) (bU₁ j : V) := by
        ext j
        have h := DFunLike.congr_fun (hA_inv t ht) (bU₁ j : V)
        simpa [P] using h
      rw [hfun, span_smul_range_eq (pow_ne_zero M ht), groupTranslate_basis_span_eq ρ bU₁]
    let W : Submodule ℂ V := Submodule.span ℂ (Set.range fun j : Fin d ↦ Q j 0)
    have hW_dim : Module.finrank ℂ W = d := by
      rw [finrank_span_eq_card hQ0_li, Fintype.card_fin]
    have hW_diam : (k : ℕ∞) < groupAddDiam ρ W := by
      by_contra hle
      push Not at hle
      obtain ⟨m, _, hmk, g, hspan⟩ := exists_of_groupAddDiam_le_nat hle
      obtain ⟨t, ht0, hspan_t⟩ := exists_ne_zero_iSup_groupTranslate_eq_top ρ hQ_poly g hspan
      rw [hPt_span t ht0] at hspan_t
      have hdiam_le : groupAddDiam ρ (groupTranslate ρ U₁ (φ t⁻¹)) ≤ m :=
        groupAddDiam_le_of_iSup_eq_top (by omega) hspan_t
      rw [groupAddDiam_groupTranslate] at hdiam_le
      have hle_k : groupAddDiam ρ U₁ ≤ k := le_trans hdiam_le (Nat.cast_le.mpr hmk)
      exact not_lt_of_ge hle_k hU₁_diam
    have hW_H : ∀ h ∈ H, groupTranslate ρ W h ≤ W := by
      intro h hh
      rw [groupTranslate_def, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine mem_span_zero_of_cofinite hQ_poly (isPolyVecCurve_map (ρ h) (hQ_poly i))
        hQ0_li ({0} : Finset ℂ) ?_
      intro t ht0
      simp only [Finset.mem_singleton] at ht0
      rw [hPt_span t ht0]
      have hQi_mem : Q i t ∈ groupTranslate ρ U₁ (φ t⁻¹) := by
        rw [← hPt_span t ht0]
        exact Submodule.subset_span ⟨i, rfl⟩
      have hmap_mem : ρ h (Q i t) ∈ groupTranslate ρ U₁ (h * φ t⁻¹) := by
        rw [groupTranslate_mul]
        exact Submodule.mem_map_of_mem hQi_mem
      let h' : G := φ (-t⁻¹) * h * (φ (-t⁻¹))⁻¹
      have hh' : h' ∈ H := hnorm (-t⁻¹) h hh
      have hconj : h * φ t⁻¹ = φ t⁻¹ * h' := by
        dsimp only [h']
        rw [hφ_neg (-t⁻¹), neg_neg, ← hφ_neg t⁻¹,
          ← mul_assoc (φ t⁻¹) ((φ t⁻¹)⁻¹ * h),
          ← mul_assoc (φ t⁻¹) (φ t⁻¹)⁻¹, mul_inv_cancel, one_mul]
      rw [hconj, groupTranslate_mul] at hmap_mem
      exact groupTranslate_mono ρ (hU₁_H h' hh') (φ t⁻¹) hmap_mem
    have hW_φ : ∀ a : ℂ, groupTranslate ρ W (φ a) ≤ W := by
      intro a
      by_cases ha0 : a = 0
      · rw [ha0, hφ_zero, groupTranslate_one]
      · rw [groupTranslate_def, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        let w_den : Polynomial ℂ := 1 + Polynomial.C a * Polynomial.X
        obtain ⟨D, R, hR_poly, hR_ev⟩ := exists_homogVecCurve hQ_poly Polynomial.X w_den
        have hw0 : w_den.eval 0 = 1 := by simp [w_den]
        have hR0_eq : (fun j : Fin d ↦ R j 0) = fun j : Fin d ↦ Q j 0 := by
          ext j
          have hw0_ne : w_den.eval 0 ≠ 0 := by
            rw [hw0]
            exact one_ne_zero
          have hev := hR_ev j 0 hw0_ne
          simpa [hw0] using hev
        have hR0_li : LinearIndependent ℂ (fun j : Fin d ↦ R j 0) := by
          rwa [hR0_eq]
        have hmem0 := mem_span_zero_of_cofinite hR_poly
          (isPolyVecCurve_map (ρ (φ a)) (hQ_poly i)) hR0_li ({0, -a⁻¹} : Finset ℂ) (by
            intro t htS
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htS
            rcases htS with ⟨ht0, ht_pole⟩
            have hw_eval : w_den.eval t = 1 + a * t := by
              simp [w_den]
            have hw_val : 1 + a * t ≠ 0 := by
              intro hsum0
              apply ht_pole
              have hat : a * t = -1 := eq_neg_of_add_eq_zero_right hsum0
              calc
                t = a⁻¹ * (a * t) := by rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
                _ = -a⁻¹ := by rw [hat, mul_neg_one]
            have hw_ne : w_den.eval t ≠ 0 := hw_eval ▸ hw_val
            let s : ℂ := t / (1 + a * t)
            have hs_ne : s ≠ 0 := div_ne_zero ht0 hw_val
            have hs_inv : s⁻¹ = a + t⁻¹ := by
              dsimp only [s]
              rw [inv_div, add_div, one_div, mul_div_cancel_right₀ a ht0, add_comm]
            have hR_span : Submodule.span ℂ (Set.range fun j : Fin d ↦ R j t) =
                groupTranslate ρ U₁ (φ (a + t⁻¹)) := by
              have hfun : (fun j : Fin d ↦ R j t) =
                  fun j : Fin d ↦ ((1 + a * t) ^ D) • Q j s := by
                ext j
                have hev := hR_ev j t hw_ne
                have hu_eval : (Polynomial.X : Polynomial ℂ).eval t = t := Polynomial.eval_X
                rw [hev, hw_eval, hu_eval]
              rw [hfun, span_smul_range_eq (pow_ne_zero D hw_val), hPt_span s hs_ne, hs_inv]
            rw [hR_span]
            have hQi_mem : Q i t ∈ groupTranslate ρ U₁ (φ t⁻¹) := by
              rw [← hPt_span t ht0]
              exact Submodule.subset_span ⟨i, rfl⟩
            have hmap_mem : ρ (φ a) (Q i t) ∈ groupTranslate ρ U₁ (φ a * φ t⁻¹) := by
              rw [groupTranslate_mul]
              exact Submodule.mem_map_of_mem hQi_mem
            rwa [← hφ_add] at hmap_mem)
        rwa [hR0_eq] at hmem0
    refine ⟨W, ⟨hW_dim, hW_diam⟩, ?_⟩
    intro b hb
    obtain ⟨c, hc⟩ := hdecomp b hb
    have hb_eq : b = φ c * ((φ c)⁻¹ * b) := by simp
    rw [hb_eq, groupTranslate_mul]
    exact (groupTranslate_mono ρ (hW_H _ hc) (φ c)).trans (hW_φ c)

/-- **Proposition 2.1 (`\label{prop:borelreduction}`, `[JezernikSpenko, Proposition 2.3]`)**:
Let `G` act on a finite-dimensional complex vector space `V` via `ρ`, and let `B ≤ G` satisfy
`IsConnectedSolvableAlgSubgroup ρ B` (for example, a Borel subgroup of a complex linear algebraic
group). If `diam^G_+(V, U) ≤ k` holds for every `B`-stable subspace `U ∈ Gr(V, d)`, then
`diam^G_+(V, U) ≤ k` holds for every `U ∈ Gr(V, d)`. -/
theorem borel_additive_diameter_reduction [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} {B : Subgroup G}
    (hB : IsConnectedSolvableAlgSubgroup ρ B) (d k : ℕ)
    (hstable : ∀ U : Submodule ℂ V,
      Module.finrank ℂ U = d → (∀ b ∈ B, groupTranslate ρ U b ≤ U) → groupAddDiam ρ U ≤ k)
    (U : Submodule ℂ V) (hU : Module.finrank ℂ U = d) :
    groupAddDiam ρ U ≤ k := by
  by_contra hgt
  push Not at hgt
  obtain ⟨W, ⟨hW_dim, hW_gt⟩, hW_B⟩ :=
    exists_borelStable_mem_grassmannBadLocus hB (U := U) ⟨hU, hgt⟩
  exact not_le_of_gt hW_gt (hstable W hW_dim hW_B)

end BorelFixedPointAndReduction

section UpperBorelInstantiation

/-- The standard upper-triangular Borel subgroup of `SL_n(ℂ)` viewed inside `(SL_n(ℂ))ᵐᵒᵖ`,
matching the convention `A^g = g⁻¹ A g` of `slConjRep n`. -/
def upperBorelSLOp (n : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℂ)ᵐᵒᵖ where
  carrier := { g | g.unop ∈ upperBorelSL n }
  one_mem' := (upperBorelSL n).one_mem
  mul_mem' ha hb := (upperBorelSL n).mul_mem hb ha
  inv_mem' ha := (upperBorelSL n).inv_mem ha

private def gapKey {n : ℕ} (i j : Fin n) : ℕ :=
  n * (j.val - i.val) + i.val

private lemma gapKey_inj_of_lt {n : ℕ} {i j p q : Fin n}
    (hij : i < j) (hpq : p < q) (heq : gapKey i j = gapKey p q) :
    i = p ∧ j = q := by
  dsimp only [gapKey] at heq
  have hi_lt : i.val < n := i.2
  have hp_lt : p.val < n := p.2
  have hij_val : i.val < j.val := hij
  have hpq_val : p.val < q.val := hpq
  have hdiff_eq : j.val - i.val = q.val - p.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : j.val - i.val + 1 ≤ q.val - p.val := hlt
      nlinarith
    · have hle : q.val - p.val + 1 ≤ j.val - i.val := hgt
      nlinarith
  have hip_val : i.val = p.val := by nlinarith
  have hjq_val : j.val = q.val := by omega
  exact ⟨Fin.ext hip_val, Fin.ext hjq_val⟩

private lemma gapKey_lt_left {n : ℕ} {p r q : Fin n} (hpr : p < r) (hrq : r < q) :
    gapKey p r < gapKey p q := by
  dsimp only [gapKey]
  have hp_lt : p.val < n := p.2
  have h1 : r.val - p.val + 1 ≤ q.val - p.val := by omega
  nlinarith

private lemma gapKey_lt_right {n : ℕ} {p r q : Fin n} (hpr : p < r) (hrq : r < q) :
    gapKey r q < gapKey p q := by
  dsimp only [gapKey]
  have hr_lt : r.val < n := r.2
  have h1 : q.val - r.val + 1 ≤ q.val - p.val := by omega
  nlinarith

private def unitriangularGapSubgroup (n K : ℕ) :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) ℂ)ᵐᵒᵖ where
  carrier :=
    { g | g.unop ∈ upperBorelSL n ∧
      (∀ k : Fin n, (g.unop : Matrix (Fin n) (Fin n) ℂ) k k = 1) ∧
      (∀ i j : Fin n, i < j → gapKey i j < K →
        (g.unop : Matrix (Fin n) (Fin n) ℂ) i j = 0) }
  one_mem' := by
    refine ⟨(upperBorelSL n).one_mem, fun k ↦ by simp, fun i j hij _ ↦ ?_⟩
    exact Matrix.one_apply_ne (ne_of_lt hij)
  mul_mem' := by
    rintro a b ⟨ha_bor, ha_diag, ha_gap⟩ ⟨hb_bor, hb_diag, hb_gap⟩
    refine ⟨(upperBorelSL n).mul_mem hb_bor ha_bor, ?_, ?_⟩
    · intro k
      change ((b.unop * a.unop : Matrix.SpecialLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) k k = 1
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Finset.sum_eq_single k]
      · rw [hb_diag k, ha_diag k, mul_one]
      · intro r _ hrk
        rcases lt_or_gt_of_ne hrk with hlt | hgt
        · rw [hb_bor k r hlt, zero_mul]
        · rw [ha_bor r k hgt, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    · intro i j hij hK
      change ((b.unop * a.unop : Matrix.SpecialLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) i j = 0
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hri : r < i
      · rw [hb_bor i r hri, zero_mul]
      · by_cases hjr : j < r
        · rw [ha_bor r j hjr, mul_zero]
        · have hir : i ≤ r := not_lt.mp hri
          have hrj : r ≤ j := not_lt.mp hjr
          rcases eq_or_lt_of_le hir with rfl | hlt1
          · rw [hb_diag i, ha_gap i j hij hK, mul_zero]
          · rcases eq_or_lt_of_le hrj with rfl | hlt2
            · rw [hb_gap i r hlt1 hK, zero_mul]
            · rw [hb_gap i r hlt1 (lt_trans (gapKey_lt_left hlt1 hlt2) hK), zero_mul]
  inv_mem' := by
    rintro a ⟨ha_bor, ha_diag, ha_gap⟩
    let A : Matrix.SpecialLinearGroup (Fin n) ℂ := a.unop
    let B : Matrix.SpecialLinearGroup (Fin n) ℂ := (a⁻¹).unop
    have hAB : A * B = 1 := mul_inv_cancel A
    have hinv_bor : B ∈ upperBorelSL n := (upperBorelSL n).inv_mem ha_bor
    have hinv_diag : ∀ k : Fin n, (B : Matrix (Fin n) (Fin n) ℂ) k k = 1 := by
      intro k
      have hmul1 : ((A : Matrix (Fin n) (Fin n) ℂ) * (B : Matrix (Fin n) (Fin n) ℂ)) k k = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, hAB,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq]
      rw [Matrix.mul_apply, Finset.sum_eq_single k] at hmul1
      · rwa [ha_diag k, one_mul] at hmul1
      · intro r _ hrk
        rcases lt_or_gt_of_ne hrk with hlt | hgt
        · rw [ha_bor k r hlt, zero_mul]
        · rw [hinv_bor r k hgt, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    have hinv_gap_aux : ∀ (s : ℕ) (i j : Fin n),
        j.val - i.val ≤ s → i < j → gapKey i j < K →
          (B : Matrix (Fin n) (Fin n) ℂ) i j = 0 := by
      intro s
      induction s with
      | zero =>
        intro i j hs hij _
        have hij_val : i.val < j.val := hij
        omega
      | succ s ih =>
        intro i j hs hij hK
        have hmul0 :
            ((A : Matrix (Fin n) (Fin n) ℂ) * (B : Matrix (Fin n) (Fin n) ℂ)) i j = 0 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, hAB,
            Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne (ne_of_lt hij)]
        rw [Matrix.mul_apply, Finset.sum_eq_single i] at hmul0
        · rwa [ha_diag i, one_mul] at hmul0
        · intro r _ hri
          rcases lt_or_gt_of_ne hri with hlt | hgt
          · rw [ha_bor i r hlt, zero_mul]
          · by_cases hjr : j < r
            · rw [hinv_bor r j hjr, mul_zero]
            · have hrj : r ≤ j := not_lt.mp hjr
              rcases eq_or_lt_of_le hrj with rfl | hrj_lt
              · rw [ha_gap i r hgt hK, zero_mul]
              · have hstep := ih r j (by omega) hrj_lt (lt_trans (gapKey_lt_right hgt hrj_lt) hK)
                rw [hstep, mul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
    exact ⟨hinv_bor, hinv_diag, fun i j hij hK ↦ hinv_gap_aux (j.val - i.val) i j le_rfl hij hK⟩

private lemma mem_sl_trace_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} :
    M ∈ sl (Fin n) ℂ ↔ M.trace = 0 :=
  LinearMap.mem_ker.trans (by rw [Matrix.traceLinearMap_apply])

private lemma coe_upperTransvectionSL {n : ℕ} (a b : Fin n) (hab : a < b) (c : ℂ) :
    (upperTransvectionSL a b hab c : Matrix (Fin n) (Fin n) ℂ) = Matrix.transvection a b c :=
  rfl

private lemma coe_diagSL {n : ℕ} (t : Fin n → ℂ) (ht : ∏ k : Fin n, t k = 1) :
    (diagSL t ht : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal t :=
  rfl

private lemma isPolyEndCurve_slConj_upperTransvection {n : ℕ} (a b : Fin n) (hab : a < b) :
    IsPolyEndCurve (fun s : ℂ ↦ slConjRep n (MulOpposite.op (upperTransvectionSL a b hab s))) := by
  let Eab : Matrix (Fin n) (Fin n) ℂ := Matrix.single a b 1
  let T₀ : Module.End ℂ (sl (Fin n) ℂ) := LinearMap.id
  let T₁ : Module.End ℂ (sl (Fin n) ℂ) :=
    { toFun := fun X ↦
        ⟨X.1 * Eab - Eab * X.1, by
          rw [mem_sl_trace_iff, trace_sub, Matrix.trace_mul_comm, sub_self]⟩
      map_add' := fun X Y ↦ Subtype.ext <| by
        simp [Matrix.add_mul, Matrix.mul_add, add_sub_add_comm]
      map_smul' := fun c X ↦ Subtype.ext <| by simp [smul_sub] }
  let T₂ : Module.End ℂ (sl (Fin n) ℂ) :=
    { toFun := fun X ↦
        ⟨-(Eab * X.1 * Eab), by
          have hE2 : Eab * Eab = 0 := by
            ext p q
            rw [Matrix.mul_apply, Matrix.zero_apply]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            by_cases hrb : r = b
            · have h0 : Eab r q = 0 := by simp [Eab, hrb, ne_of_lt hab]
              rw [h0, mul_zero]
            · have h0 : Eab p r = 0 := by simp [Eab, Ne.symm hrb]
              rw [h0, zero_mul]
          have h0 : (Eab * X.1 * Eab).trace = 0 := by
            rw [Matrix.trace_mul_cycle, hE2, zero_mul, Matrix.trace_zero]
          rw [mem_sl_trace_iff, trace_neg, h0, neg_zero]⟩
      map_add' := fun X Y ↦ Subtype.ext <| by
        change -(Eab * (X.1 + Y.1) * Eab) = -(Eab * X.1 * Eab) + -(Eab * Y.1 * Eab)
        rw [Matrix.mul_add, Matrix.add_mul, neg_add_rev, add_comm]
      map_smul' := fun c X ↦ Subtype.ext <| by simp }
  refine ⟨3, ![1, Polynomial.X, Polynomial.X ^ 2], ![T₀, T₁, T₂], fun s ↦ ?_⟩
  refine LinearMap.ext fun X ↦ Subtype.ext ?_
  rw [Fin.sum_univ_three]
  change (((upperTransvectionSL a b hab s)⁻¹ : Matrix (Fin n) (Fin n) ℂ) * X.1 *
    (upperTransvectionSL a b hab s : Matrix (Fin n) (Fin n) ℂ)) =
    (1 : Polynomial ℂ).eval s • X.1 +
      Polynomial.X.eval s • (X.1 * Eab - Eab * X.1) +
      (Polynomial.X ^ 2).eval s • (-(Eab * X.1 * Eab))
  rw [upperTransvectionSL_inv_coe, coe_upperTransvectionSL]
  dsimp only [Matrix.transvection]
  have hs_neg : Matrix.single a b (-s) = (-s) • Eab := by
    ext i j
    by_cases h : a = i ∧ b = j
    · rcases h with ⟨rfl, rfl⟩
      simp [Eab]
    · simp [Eab, h]
  have hs_pos : Matrix.single a b s = s • Eab := by
    ext i j
    by_cases h : a = i ∧ b = j
    · rcases h with ⟨rfl, rfl⟩
      simp [Eab]
    · simp [Eab, h]
  rw [hs_neg, hs_pos]
  calc
    ((1 + (-s) • Eab) * X.1) * (1 + s • Eab)
        = (X.1 + (-s) • (Eab * X.1)) * (1 + s • Eab) := by
          rw [add_mul, one_mul, smul_mul_assoc]
    _ = (X.1 + (-s) • (Eab * X.1)) +
          (s • (X.1 * Eab) + (s * (-s)) • (Eab * X.1 * Eab)) := by
          rw [mul_add, mul_one, add_mul, mul_smul_comm, mul_smul_comm,
            smul_mul_assoc, smul_smul]
    _ = (1 : ℂ) • X.1 + s • (X.1 * Eab - Eab * X.1) + (s ^ 2) • (-(Eab * X.1 * Eab)) := by
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
            Matrix.smul_apply, smul_eq_mul]
          ring
    _ = (1 : Polynomial ℂ).eval s • X.1 +
          Polynomial.X.eval s • (X.1 * Eab - Eab * X.1) +
          (Polynomial.X ^ 2).eval s • (-(Eab * X.1 * Eab)) := by
          simp only [Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow]

private lemma isConnectedSolvableAlgSubgroup_unitriangularGap (n : ℕ) :
    ∀ m : ℕ, m ≤ n * n →
      IsConnectedSolvableAlgSubgroup (slConjRep n) (unitriangularGapSubgroup n (n * n - m))
  | 0, _ => by
    have hbot : unitriangularGapSubgroup n (n * n - 0) = ⊥ := by
      ext g
      simp only [Nat.sub_zero, Subgroup.mem_bot]
      constructor
      · rintro ⟨hg_bor, hg_diag, hg_gap⟩
        apply MulOpposite.unop_injective
        ext i j
        rcases lt_trichotomy i j with hij | rfl | hji
        · have hK : gapKey i j < n * n := by
            dsimp only [gapKey]
            have hi : i.val < n := i.2
            have hdiff1 : j.val - i.val + 1 ≤ n := by omega
            nlinarith
          simpa [Matrix.one_apply_ne (ne_of_lt hij)] using hg_gap i j hij hK
        · simpa using hg_diag i
        · simpa [Matrix.one_apply_ne (ne_of_gt hji)] using hg_bor i j hji
      · rintro rfl
        exact (unitriangularGapSubgroup n (n * n)).one_mem
    exact IsConnectedSolvableAlgSubgroup.eq_of_eq IsConnectedSolvableAlgSubgroup.bot hbot.symm
  | m + 1, hm => by
    classical
    let K : ℕ := n * n - (m + 1)
    have hK_succ : n * n - m = K + 1 := by omega
    have hH :
        IsConnectedSolvableAlgSubgroup (slConjRep n) (unitriangularGapSubgroup n (K + 1)) := by
      rw [← hK_succ]
      exact isConnectedSolvableAlgSubgroup_unitriangularGap n m (by omega)
    by_cases hex : ∃ p : Fin n × Fin n, p.1 < p.2 ∧ gapKey p.1 p.2 = K
    · obtain ⟨⟨a, b⟩, hab, hab_key⟩ := hex
      dsimp only at hab hab_key
      let φ (s : ℂ) : (Matrix.SpecialLinearGroup (Fin n) ℂ)ᵐᵒᵖ :=
        MulOpposite.op (upperTransvectionSL a b hab s)
      have hφ_zero : φ 0 = 1 := by
        apply MulOpposite.unop_injective
        ext i j
        change (Matrix.transvection a b (0 : ℂ)) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j
        rw [Matrix.transvection_zero]
      have hφ_add : ∀ s₁ s₂ : ℂ, φ (s₁ + s₂) = φ s₁ * φ s₂ := by
        intro s₁ s₂
        apply MulOpposite.unop_injective
        ext i j
        change (Matrix.transvection a b (s₁ + s₂)) i j =
          (Matrix.transvection a b s₂ * Matrix.transvection a b s₁) i j
        rw [Matrix.transvection_mul_transvection_same a b (ne_of_lt hab), add_comm]
      have hφ_inv : ∀ s : ℂ, (φ s)⁻¹ = φ (-s) := fun s ↦
        inv_eq_of_mul_eq_one_right (by rw [← hφ_add, add_neg_cancel, hφ_zero])
      have hφ_mem_K : ∀ s : ℂ, φ s ∈ unitriangularGapSubgroup n K := by
        intro s
        refine ⟨upperTransvectionSL_mem_upperBorelSL a b hab s, ?_, ?_⟩
        · intro k
          change (1 + Matrix.single a b s) k k = 1
          have hne : ¬ (a = k ∧ b = k) := by
            rintro ⟨rfl, hbk⟩
            exact ne_of_lt hab hbk.symm
          simp [Matrix.add_apply, hne]
        · intro i j hij hlt
          change (1 + Matrix.single a b s) i j = 0
          rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hij), zero_add,
            Matrix.single_apply, ite_eq_right_iff]
          rintro ⟨rfl, rfl⟩
          omega
      refine IsConnectedSolvableAlgSubgroup.adjoin_poly_add hH φ hφ_zero hφ_add
        (isPolyEndCurve_slConj_upperTransvection a b hab)
        (fun c h hh ↦ ?_)
        (fun g hg ↦ ?_)
      · have hprod_K : φ c * h * (φ c)⁻¹ ∈ unitriangularGapSubgroup n K :=
          (unitriangularGapSubgroup n K).mul_mem
            ((unitriangularGapSubgroup n K).mul_mem (hφ_mem_K c)
              ⟨hh.1, hh.2.1, fun i j hij hlt ↦ hh.2.2 i j hij (Nat.lt_succ_of_lt hlt)⟩)
            ((unitriangularGapSubgroup n K).inv_mem (hφ_mem_K c))
        refine ⟨hprod_K.1, hprod_K.2.1, fun i j hij hlt ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt_K | heq_K
        · exact hprod_K.2.2 i j hij hlt_K
        · obtain ⟨rfl, rfl⟩ := gapKey_inj_of_lt hij hab (heq_K.trans hab_key.symm)
          have hunop :
              ((φ c * h * (φ c)⁻¹).unop : Matrix (Fin n) (Fin n) ℂ) =
                Matrix.transvection i j (-c) *
                  (h.unop : Matrix (Fin n) (Fin n) ℂ) *
                  Matrix.transvection i j c := by
            rw [hφ_inv]
            dsimp only [φ]
            rw [MulOpposite.unop_mul, MulOpposite.unop_mul,
              MulOpposite.unop_op, MulOpposite.unop_op,
              Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
              coe_upperTransvectionSL, coe_upperTransvectionSL, Matrix.mul_assoc]
          rw [hunop]
          dsimp only [Matrix.transvection]
          have hhi : (h.unop : Matrix (Fin n) (Fin n) ℂ) i i = 1 := hh.2.1 i
          have hhj : (h.unop : Matrix (Fin n) (Fin n) ℂ) j j = 1 := hh.2.1 j
          have hhij : (h.unop : Matrix (Fin n) (Fin n) ℂ) i j = 0 :=
            hh.2.2 i j hij (hab_key ▸ Nat.lt_succ_self K)
          have hhji : (h.unop : Matrix (Fin n) (Fin n) ℂ) j i = 0 := hh.1 j i hij
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
            Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, hhij]
          have h1 : ((h.unop : Matrix (Fin n) (Fin n) ℂ) * Matrix.single i j c) i j = c := by
            rw [Matrix.mul_apply, Finset.sum_eq_single i]
            · simp [hhi]
            · intro r _ hri
              simp [hri.symm]
            · intro hi
              exact absurd (Finset.mem_univ i) hi
          have h2 : (Matrix.single i j (-c) * (h.unop : Matrix (Fin n) (Fin n) ℂ)) i j = -c := by
            rw [Matrix.mul_apply, Finset.sum_eq_single j]
            · simp [hhj]
            · intro r _ hrj
              simp [hrj.symm]
            · intro hj
              exact absurd (Finset.mem_univ j) hj
          have h3 : (Matrix.single i j (-c) * (h.unop : Matrix (Fin n) (Fin n) ℂ) *
              Matrix.single i j c) i j = 0 := by
            rw [Matrix.mul_apply, Finset.sum_eq_single i]
            · rw [Matrix.mul_apply, Finset.sum_eq_single j]
              · simp [hhji]
              · intro r _ hrj
                simp [hrj.symm]
              · intro hj
                exact absurd (Finset.mem_univ j) hj
            · intro r _ hri
              simp [hri.symm]
            · intro hi
              exact absurd (Finset.mem_univ i) hi
          rw [h1, h2, h3]
          ring
      · let c : ℂ := (g.unop : Matrix (Fin n) (Fin n) ℂ) a b
        refine ⟨c, ?_⟩
        have hprod_K : (φ c)⁻¹ * g ∈ unitriangularGapSubgroup n K :=
          (unitriangularGapSubgroup n K).mul_mem
            ((unitriangularGapSubgroup n K).inv_mem (hφ_mem_K c)) hg
        refine ⟨hprod_K.1, hprod_K.2.1, fun i j hij hlt ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt_K | heq_K
        · exact hprod_K.2.2 i j hij hlt_K
        · obtain ⟨rfl, rfl⟩ := gapKey_inj_of_lt hij hab (heq_K.trans hab_key.symm)
          have hunop :
              (((φ c)⁻¹ * g).unop : Matrix (Fin n) (Fin n) ℂ) =
                (g.unop : Matrix (Fin n) (Fin n) ℂ) * Matrix.transvection i j (-c) := by
            rw [hφ_inv]
            dsimp only [φ]
            rw [MulOpposite.unop_mul, MulOpposite.unop_op,
              Matrix.SpecialLinearGroup.coe_mul, coe_upperTransvectionSL]
          rw [hunop]
          dsimp only [Matrix.transvection]
          rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
          have hmul : ((g.unop : Matrix (Fin n) (Fin n) ℂ) * Matrix.single i j (-c)) i j = -c := by
            rw [Matrix.mul_apply, Finset.sum_eq_single i]
            · simp [hg.2.1 i]
            · intro r _ hri
              simp [hri.symm]
            · intro hi
              exact absurd (Finset.mem_univ i) hi
          rw [hmul]
          dsimp only [c]
          ring
    · have heq : unitriangularGapSubgroup n (K + 1) = unitriangularGapSubgroup n K := by
        ext g
        refine ⟨fun hg ↦ ⟨hg.1, hg.2.1, fun i j hij hlt ↦ hg.2.2 i j hij (Nat.lt_succ_of_lt hlt)⟩,
          fun hg ↦ ⟨hg.1, hg.2.1, fun i j hij hlt ↦ ?_⟩⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt_K | heq_K
        · exact hg.2.2 i j hij hlt_K
        · exact absurd ⟨(i, j), hij, heq_K⟩ hex
      exact IsConnectedSolvableAlgSubgroup.eq_of_eq hH heq

private def borelDiagPrefixSubgroup (n m : ℕ) :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) ℂ)ᵐᵒᵖ where
  carrier :=
    { g | g.unop ∈ upperBorelSL n ∧
      ∀ k : Fin n, m < k.val → (g.unop : Matrix (Fin n) (Fin n) ℂ) k k = 1 }
  one_mem' := ⟨(upperBorelSL n).one_mem, fun _ _ ↦ by simp⟩
  mul_mem' := by
    rintro a b ⟨ha_bor, ha_diag⟩ ⟨hb_bor, hb_diag⟩
    refine ⟨(upperBorelSL n).mul_mem hb_bor ha_bor, fun k hk ↦ ?_⟩
    change ((b.unop * a.unop : Matrix.SpecialLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) k k = 1
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [hb_diag k hk, ha_diag k hk, mul_one]
    · intro r _ hrk
      rcases lt_or_gt_of_ne hrk with hlt | hgt
      · rw [hb_bor k r hlt, zero_mul]
      · rw [ha_bor r k hgt, mul_zero]
    · intro hk'
      exact absurd (Finset.mem_univ k) hk'
  inv_mem' := by
    rintro a ⟨ha_bor, ha_diag⟩
    let A : Matrix.SpecialLinearGroup (Fin n) ℂ := a.unop
    let B : Matrix.SpecialLinearGroup (Fin n) ℂ := (a⁻¹).unop
    have hAB : A * B = 1 := mul_inv_cancel A
    have hinv_bor : B ∈ upperBorelSL n := (upperBorelSL n).inv_mem ha_bor
    refine ⟨hinv_bor, fun k hk ↦ ?_⟩
    have hmul1 : ((A : Matrix (Fin n) (Fin n) ℂ) * (B : Matrix (Fin n) (Fin n) ℂ)) k k = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, hAB,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single k] at hmul1
    · rwa [ha_diag k hk, one_mul] at hmul1
    · intro r _ hrk
      rcases lt_or_gt_of_ne hrk with hlt | hgt
      · rw [ha_bor k r hlt, zero_mul]
      · rw [hinv_bor r k hgt, mul_zero]
    · intro hk'
      exact absurd (Finset.mem_univ k) hk'

private noncomputable def simpleCorootWeights {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : m + 1 < n)
    (t : ℂˣ) (k : Fin n) : ℂ :=
  if k = ⟨0, hn⟩ then (t : ℂ)⁻¹ else if k = ⟨m + 1, hm⟩ then (t : ℂ) else 1

private lemma simpleCorootWeights_zero {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : m + 1 < n) (t : ℂˣ) :
    simpleCorootWeights hn hm t ⟨0, hn⟩ = (t : ℂ)⁻¹ := by
  simp [simpleCorootWeights]

private lemma simpleCorootWeights_succ {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : m + 1 < n) (t : ℂˣ) :
    simpleCorootWeights hn hm t ⟨m + 1, hm⟩ = (t : ℂ) := by
  have hne : (⟨m + 1, hm⟩ : Fin n) ≠ ⟨0, hn⟩ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  simp [simpleCorootWeights, hne]

private lemma simpleCorootWeights_of_ne {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : m + 1 < n) (t : ℂˣ)
    {k : Fin n} (hk0 : k ≠ ⟨0, hn⟩) (hk1 : k ≠ ⟨m + 1, hm⟩) :
    simpleCorootWeights hn hm t k = 1 := by
  simp [simpleCorootWeights, hk0, hk1]

private lemma simpleCorootWeights_ne_zero {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : m + 1 < n)
    (t : ℂˣ) (k : Fin n) :
    simpleCorootWeights hn hm t k ≠ 0 := by
  dsimp only [simpleCorootWeights]
  split_ifs
  · exact inv_ne_zero t.ne_zero
  · exact t.ne_zero
  · exact one_ne_zero

private lemma prod_simpleCorootWeights {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : m + 1 < n) (t : ℂˣ) :
    ∏ k : Fin n, simpleCorootWeights hn hm t k = 1 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let i₁ : Fin n := ⟨m + 1, hm⟩
  have hne : i₁ ≠ i₀ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [i₀, i₁] at hv
    omega
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase (Finset.univ.erase i₀) _
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)]
  have hrest : ∏ k ∈ (Finset.univ.erase i₀).erase i₁, simpleCorootWeights hn hm t k = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    simp only [Finset.mem_erase] at hk
    exact simpleCorootWeights_of_ne hn hm t hk.2.1 hk.1
  rw [hrest, mul_one, simpleCorootWeights_zero, simpleCorootWeights_succ,
    inv_mul_cancel₀ t.ne_zero]

private noncomputable def simpleCorootHom {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : m + 1 < n) :
    ℂˣ →* (Matrix.SpecialLinearGroup (Fin n) ℂ)ᵐᵒᵖ where
  toFun t :=
    MulOpposite.op (diagSL (simpleCorootWeights hn hm t) (prod_simpleCorootWeights hn hm t))
  map_one' := by
    apply MulOpposite.unop_injective
    ext i j
    rw [MulOpposite.unop_op, MulOpposite.unop_one, coe_diagSL, Matrix.SpecialLinearGroup.coe_one]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      dsimp only [simpleCorootWeights]
      split_ifs
      · simp
      · simp
      · rfl
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  map_mul' s t := by
    apply MulOpposite.unop_injective
    ext i j
    rw [MulOpposite.unop_op, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op,
      Matrix.SpecialLinearGroup.coe_mul, coe_diagSL, coe_diagSL, coe_diagSL,
      Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      dsimp only [simpleCorootWeights]
      split_ifs
      · simp [_root_.mul_inv_rev, mul_comm]
      · simp [mul_comm]
      · simp
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]

private lemma val_sum_sl {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → sl (Fin n) ℂ) :
    ((∑ i ∈ s, f i : sl (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      ∑ i ∈ s, (f i : Matrix (Fin n) (Fin n) ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

private lemma exists_polyEndCurve_simpleCoroot {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : m + 1 < n) :
    ∃ A : ℂ → Module.End ℂ (sl (Fin n) ℂ),
      IsPolyEndCurve A ∧
      ∀ t : ℂˣ, A (t : ℂ) = ((t : ℂ) ^ 2) • slConjRep n (simpleCorootHom hn hm t) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let i₁ : Fin n := ⟨m + 1, hm⟩
  let expOf (p q : Fin n) : ℕ :=
    (if p = i₀ then 2 else if p = i₁ then 0 else 1) +
      (if q = i₀ then 0 else if q = i₁ then 2 else 1)
  let T_deg (d : ℕ) : Module.End ℂ (sl (Fin n) ℂ) :=
    { toFun := fun X ↦
        ⟨Matrix.of fun p q ↦ if expOf p q = d then X.1 p q else 0, by
          rw [mem_sl_trace_iff, Matrix.trace]
          have hdiag_d : ∀ k : Fin n, expOf k k = 2 := by
            intro k
            dsimp only [expOf]
            split_ifs
            · rfl
            · rfl
            · rfl
          by_cases hd2 : d = 2
          · subst hd2
            simp only [Matrix.diag_apply, Matrix.of_apply, hdiag_d, ↓reduceIte]
            exact mem_sl_trace_iff.mp X.2
          · refine Finset.sum_eq_zero fun k _ ↦ ?_
            simp [hdiag_d k, Ne.symm hd2]⟩
      map_add' := fun X Y ↦ Subtype.ext <| by
        ext p q
        by_cases h : expOf p q = d
        · simp [h]
        · simp [h]
      map_smul' := fun c X ↦ Subtype.ext <| by
        ext p q
        by_cases h : expOf p q = d
        · simp [h]
        · simp [h] }
  let A (z : ℂ) : Module.End ℂ (sl (Fin n) ℂ) :=
    ∑ d : Fin 5, (Polynomial.X ^ d.val : Polynomial ℂ).eval z • T_deg d.val
  refine ⟨A, ⟨5, fun d ↦ Polynomial.X ^ d.val, fun d ↦ T_deg d.val, fun _ ↦ rfl⟩, fun t ↦ ?_⟩
  refine LinearMap.ext fun X ↦ Subtype.ext ?_
  have hA_mat :
      (A (t : ℂ) X).1 =
        ∑ d : Fin 5,
          ((Polynomial.X ^ d.val : Polynomial ℂ).eval (t : ℂ) • T_deg d.val X).1 := by
    have happ :
        A (t : ℂ) X =
          ∑ d : Fin 5, (Polynomial.X ^ d.val : Polynomial ℂ).eval (t : ℂ) • T_deg d.val X := by
      dsimp only [A]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    exact (congrArg Subtype.val happ).trans
      (val_sum_sl Finset.univ
        (fun d : Fin 5 ↦ (Polynomial.X ^ d.val : Polynomial ℂ).eval (t : ℂ) • T_deg d.val X))
  rw [hA_mat]
  ext p q
  have hp_le : (if p = i₀ then 2 else if p = i₁ then 0 else 1) ≤ 2 := by
    split_ifs
    · omega
    · omega
    · omega
  have hq_le : (if q = i₀ then 0 else if q = i₁ then 2 else 1) ≤ 2 := by
    split_ifs
    · omega
    · omega
    · omega
  have hexp_lt : expOf p q < 5 := by
    dsimp only [expOf]
    omega
  let d₀ : Fin 5 := ⟨expOf p q, hexp_lt⟩
  have hlhs :
      (∑ d : Fin 5, ((Polynomial.X ^ d.val : Polynomial ℂ).eval (t : ℂ) • T_deg d.val X).1) p q =
        (t : ℂ) ^ expOf p q * X.1 p q := by
    rw [Matrix.sum_apply, Finset.sum_eq_single d₀]
    · simp [T_deg, d₀]
    · intro d _ hd
      have hne : expOf p q ≠ d.val := fun h ↦ hd (Fin.ext h.symm)
      simp [T_deg, hne]
    · intro hd₀
      exact absurd (Finset.mem_univ d₀) hd₀
  rw [hlhs]
  change (t : ℂ) ^ expOf p q * X.1 p q =
    (t : ℂ) ^ 2 * (slConjRep n (simpleCorootHom hn hm t) X).1 p q
  dsimp only [simpleCorootHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [conj_diagSL_apply]
  have hp_fac :
      (t : ℂ) * (simpleCorootWeights hn hm t p)⁻¹ =
        (t : ℂ) ^ (if p = i₀ then 2 else if p = i₁ then 0 else 1) := by
    split_ifs with hp0 hp1
    · rw [hp0]
      dsimp only [i₀]
      rw [simpleCorootWeights_zero, inv_inv, sq]
    · rw [hp1]
      dsimp only [i₁]
      rw [simpleCorootWeights_succ, mul_inv_cancel₀ t.ne_zero, pow_zero]
    · rw [simpleCorootWeights_of_ne hn hm t hp0 hp1, inv_one, mul_one, pow_one]
  have hq_fac :
      (t : ℂ) * simpleCorootWeights hn hm t q =
        (t : ℂ) ^ (if q = i₀ then 0 else if q = i₁ then 2 else 1) := by
    split_ifs with hq0 hq1
    · rw [hq0]
      dsimp only [i₀]
      rw [simpleCorootWeights_zero, mul_inv_cancel₀ t.ne_zero, pow_zero]
    · rw [hq1]
      dsimp only [i₁]
      rw [simpleCorootWeights_succ, sq]
    · rw [simpleCorootWeights_of_ne hn hm t hq0 hq1, mul_one, pow_one]
  have hprod_fac :
      (t : ℂ) ^ 2 * ((simpleCorootWeights hn hm t p)⁻¹ * simpleCorootWeights hn hm t q * X.1 p q) =
        ((t : ℂ) * (simpleCorootWeights hn hm t p)⁻¹) *
          ((t : ℂ) * simpleCorootWeights hn hm t q) * X.1 p q := by
    ring
  rw [hprod_fac, hp_fac, hq_fac, ← pow_add]

private lemma borelDiagPrefix_zero_eq_unitriangular {n : ℕ} (hn : 1 ≤ n) :
    unitriangularGapSubgroup n 0 = borelDiagPrefixSubgroup n 0 := by
  ext g
  constructor
  · rintro ⟨hg_bor, hg_diag, _⟩
    exact ⟨hg_bor, fun k _ ↦ hg_diag k⟩
  · rintro ⟨hg_bor, hg_diag⟩
    refine ⟨hg_bor, ?_, fun _ _ _ hlt ↦ absurd hlt (Nat.not_lt_zero _)⟩
    have htri : (g.unop : Matrix (Fin n) (Fin n) ℂ).BlockTriangular id :=
      fun i j hji ↦ hg_bor i j hji
    have hdet : (g.unop : Matrix (Fin n) (Fin n) ℂ).det = 1 := g.unop.2
    rw [Matrix.det_of_isUpperTriangular htri] at hdet
    let i₀ : Fin n := ⟨0, hn⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)] at hdet
    have hrest :
        (∏ k ∈ Finset.univ.erase i₀, (g.unop : Matrix (Fin n) (Fin n) ℂ) k k) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hk_ne : k ≠ i₀ := (Finset.mem_erase.mp hk).1
      have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦ hk_ne (Fin.ext h0)
      exact hg_diag k hk_pos
    rw [hrest, mul_one] at hdet
    intro k
    rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
    · have hk_eq : k = i₀ := Fin.ext hk0
      rwa [hk_eq]
    · exact hg_diag k hk_pos

private lemma isConnectedSolvableAlgSubgroup_borelDiagPrefix {n : ℕ} (hn : 1 ≤ n) :
    ∀ m : ℕ, m < n →
      IsConnectedSolvableAlgSubgroup (slConjRep n) (borelDiagPrefixSubgroup n m)
  | 0, _ => by
    have hunit : IsConnectedSolvableAlgSubgroup (slConjRep n) (unitriangularGapSubgroup n 0) := by
      simpa using isConnectedSolvableAlgSubgroup_unitriangularGap n (n * n) le_rfl
    exact IsConnectedSolvableAlgSubgroup.eq_of_eq hunit (borelDiagPrefix_zero_eq_unitriangular hn)
  | m + 1, hm => by
    have hH := isConnectedSolvableAlgSubgroup_borelDiagPrefix hn m (by omega)
    obtain ⟨A, hA_poly, hA_eq⟩ := exists_polyEndCurve_simpleCoroot hn hm
    refine IsConnectedSolvableAlgSubgroup.adjoin_laurent_mul hH (simpleCorootHom hn hm) 2 A
      hA_poly hA_eq
      (fun t h ⟨hh_bor, hh_diag⟩ ↦ ?_)
      (fun g ⟨hg_bor, hg_diag⟩ ↦ ?_)
    · have hinv_eq : (simpleCorootHom hn hm t)⁻¹ = simpleCorootHom hn hm t⁻¹ :=
        (map_inv (simpleCorootHom hn hm) t).symm
      rw [hinv_eq]
      let d_t := diagSL (simpleCorootWeights hn hm t) (prod_simpleCorootWeights hn hm t)
      let d_inv := diagSL (simpleCorootWeights hn hm t⁻¹) (prod_simpleCorootWeights hn hm t⁻¹)
      have hunop_eq :
          (simpleCorootHom hn hm t * h * simpleCorootHom hn hm t⁻¹).unop =
            d_inv * (h.unop * d_t) := by
        simp [simpleCorootHom, d_t, d_inv, MulOpposite.unop_mul]
      have hd_bor : d_t ∈ upperBorelSL n :=
        diagSL_mem_upperBorelSL _ (prod_simpleCorootWeights hn hm t)
      have hd_inv_bor : d_inv ∈ upperBorelSL n :=
        diagSL_mem_upperBorelSL _ (prod_simpleCorootWeights hn hm t⁻¹)
      refine ⟨?_, fun k hk ↦ ?_⟩
      · change (simpleCorootHom hn hm t * h * simpleCorootHom hn hm t⁻¹).unop ∈ upperBorelSL n
        rw [hunop_eq]
        exact (upperBorelSL n).mul_mem hd_inv_bor ((upperBorelSL n).mul_mem hh_bor hd_bor)
      · change ((simpleCorootHom hn hm t * h * simpleCorootHom hn hm t⁻¹).unop :
          Matrix (Fin n) (Fin n) ℂ) k k = 1
        rw [hunop_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        dsimp only [d_t, d_inv]
        rw [coe_diagSL, coe_diagSL, Matrix.diagonal_mul, Matrix.mul_diagonal,
          hh_diag k hk, one_mul]
        dsimp only [simpleCorootWeights]
        split_ifs
        · rw [Units.val_inv_eq_inv_val, inv_inv, mul_inv_cancel₀ t.ne_zero]
        · rw [Units.val_inv_eq_inv_val, inv_mul_cancel₀ t.ne_zero]
        · rw [mul_one]
    · let i₁ : Fin n := ⟨m + 1, hm⟩
      have htri : (g.unop : Matrix (Fin n) (Fin n) ℂ).BlockTriangular id :=
        fun i j hji ↦ hg_bor i j hji
      have hdet : (g.unop : Matrix (Fin n) (Fin n) ℂ).det = 1 := g.unop.2
      rw [Matrix.det_of_isUpperTriangular htri] at hdet
      have hgi₁_ne : (g.unop : Matrix (Fin n) (Fin n) ℂ) i₁ i₁ ≠ 0 := by
        intro h0
        have hp : (∏ k : Fin n, (g.unop : Matrix (Fin n) (Fin n) ℂ) k k) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₁) h0
        rw [hp] at hdet
        exact zero_ne_one hdet
      let t : ℂˣ := Units.mk0 ((g.unop : Matrix (Fin n) (Fin n) ℂ) i₁ i₁) hgi₁_ne
      refine ⟨t, ?_⟩
      have hinv_eq : (simpleCorootHom hn hm t)⁻¹ = simpleCorootHom hn hm t⁻¹ :=
        (map_inv (simpleCorootHom hn hm) t).symm
      rw [hinv_eq]
      let d_inv := diagSL (simpleCorootWeights hn hm t⁻¹) (prod_simpleCorootWeights hn hm t⁻¹)
      have hd_bor : d_inv ∈ upperBorelSL n :=
        diagSL_mem_upperBorelSL _ (prod_simpleCorootWeights hn hm t⁻¹)
      refine ⟨(upperBorelSL n).mul_mem hg_bor hd_bor, fun k hk ↦ ?_⟩
      change ((g.unop : Matrix (Fin n) (Fin n) ℂ) * (d_inv : Matrix (Fin n) (Fin n) ℂ)) k k = 1
      dsimp only [d_inv]
      rw [coe_diagSL, Matrix.mul_diagonal]
      have hk_ne0 : k ≠ ⟨0, hn⟩ := fun h ↦ by
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hkeq | hk_gt
      · have hki₁ : k = i₁ := Fin.ext hkeq.symm
        rw [hki₁]
        dsimp only [i₁]
        rw [simpleCorootWeights_succ, Units.val_inv_eq_inv_val]
        exact mul_inv_cancel₀ hgi₁_ne
      · have hk_nei₁ : k ≠ ⟨m + 1, hm⟩ := fun h ↦ by
          have hv := congrArg Fin.val h
          dsimp at hv
          omega
        rw [simpleCorootWeights_of_ne hn hm t⁻¹ hk_ne0 hk_nei₁, mul_one]
        exact hg_diag k hk_gt

/-- The standard upper-triangular Borel subgroup of `SL_n(ℂ)` satisfies
`IsConnectedSolvableAlgSubgroup (slConjRep n)`. -/
theorem isConnectedSolvableAlgSubgroup_upperBorelSLOp (n : ℕ) :
    IsConnectedSolvableAlgSubgroup (slConjRep n) (upperBorelSLOp n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hbot : upperBorelSLOp 0 = ⊥ := by
      ext g
      simp only [Subgroup.mem_bot]
      refine ⟨fun _ ↦ ?_, fun h ↦ h ▸ (upperBorelSLOp 0).one_mem⟩
      apply MulOpposite.unop_injective
      ext i
      exact Fin.elim0 i
    exact IsConnectedSolvableAlgSubgroup.eq_of_eq IsConnectedSolvableAlgSubgroup.bot hbot.symm
  · have htop_pref : borelDiagPrefixSubgroup n (n - 1) = upperBorelSLOp n := by
      ext g
      refine ⟨fun hg ↦ hg.1, fun hg ↦ ⟨hg, fun k hk ↦ ?_⟩⟩
      have hk_lt : k.val < n := k.2
      omega
    exact IsConnectedSolvableAlgSubgroup.eq_of_eq
      (isConnectedSolvableAlgSubgroup_borelDiagPrefix hn (n - 1) (by omega)) htop_pref

/-- **Proposition 2.1 specialized to `SL_n(ℂ)` acting by conjugation on `sl_n(ℂ)`**:
if `slConjAddDiam U ≤ k` holds for every `upperBorelSL n`-stable subspace `U ≤ sl_n(ℂ)` of
dimension `d`, then `slConjAddDiam U ≤ k` holds for every subspace `U ≤ sl_n(ℂ)` of
dimension `d`. -/
theorem borel_additive_diameter_reduction_slConj {n : ℕ} (d k : ℕ)
    (hstable : ∀ U : Submodule ℂ (sl (Fin n) ℂ),
      Module.finrank ℂ U = d →
      (∀ b ∈ upperBorelSL n, slConjSubspace U b ≤ U) →
      slConjAddDiam U ≤ k)
    (U : Submodule ℂ (sl (Fin n) ℂ)) (hU : Module.finrank ℂ U = d) :
    slConjAddDiam U ≤ k := by
  refine borel_additive_diameter_reduction
    (isConnectedSolvableAlgSubgroup_upperBorelSLOp n) d k ?_ U hU
  intro W hW_dim hW_op
  refine hstable W hW_dim fun b hb ↦ ?_
  exact hW_op (MulOpposite.op b) hb

/-- **Section 2.4 reduction to upper-right-block-closed subspaces**:
if `slConjAddDiam U ≤ k` holds for every upper-right-block-closed subspace `U ≤ sl_n(ℂ)` of
dimension `d`, then `slConjAddDiam U ≤ k` holds for every subspace `U ≤ sl_n(ℂ)` of
dimension `d`. -/
theorem upperRightBlockClosed_additive_diameter_reduction_slConj {n : ℕ} (d k : ℕ)
    (hclosed : ∀ U : Submodule ℂ (sl (Fin n) ℂ),
      Module.finrank ℂ U = d → IsUpperRightBlockClosed U → slConjAddDiam U ≤ k)
    (U : Submodule ℂ (sl (Fin n) ℂ)) (hU : Module.finrank ℂ U = d) :
    slConjAddDiam U ≤ k := by
  refine borel_additive_diameter_reduction_slConj d k ?_ U hU
  intro W hW_dim hW_bor
  exact hclosed W hW_dim (isUpperRightBlockClosed_of_borelStable hW_bor)

end UpperBorelInstantiation

end Papers.arxiv_2609_06023
