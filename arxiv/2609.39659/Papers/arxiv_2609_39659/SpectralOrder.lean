module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Aouichaoui, Eun-Young Lee, "A
   Grassmann formula for the spectral order of matrices", arXiv:2609.39659,
   https://arxiv.org/abs/2609.39659. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39659.Defs

/-!
# Discrete Step-Filtration Reconstruction and Olson's Spectral Order

This module formalizes Olson's spectral order $\preceq$, the spectral lattice operations
$A \vee B$ (`spectralJoin`) and $A \wedge B$ (`spectralMeet`), Olson's spectral projection
formulas `(2.1)`, and the positive semidefinite range formulas `(2.2)` from Section 2 of
Aouichaoui and Lee, *A Grassmann formula for the spectral order of matrices* (`arXiv:2609.39659`):

- **Discrete Stieltjes step-filtration reconstruction (`spectralStepFunSum`)**: reconstructs any
  Hermitian matrix from its right-continuous step filtration of spectral projections.
- **Olson's spectral order (`SpectralLE`, `spectralJoin`, `spectralMeet`)**:
  $A \preceq B \iff \forall t \in \mathbb{R},\, E_A(t) \le E_B(t)$, together with Olson's lattice
  formulas $E_{A \vee B}(t) = E_A(t) \vee E_B(t)$ and $E_{A \wedge B}(t) = E_A(t) \wedge E_B(t)$
  (equation `(2.1)`) and the positive semidefinite range formulas
  $\mathrm{Ran}(A \vee B) = \mathrm{Ran}\,A + \mathrm{Ran}\,B$ and
  $\mathrm{Ran}(A \wedge B) = \mathrm{Ran}\,A \cap \mathrm{Ran}\,B$ (equation `(2.2)`).
-/

public section

noncomputable section

open Matrix Filter Set Topology
open scoped Finset InnerProductSpace MatrixOrder ComplexOrder Polynomial

namespace Papers.arxiv_2609_39659

variable {𝕜 n : Type*} [RCLike 𝕜]

/-! ### 1. Step-Filtration Algebra -/

section StepSumAlgebra

/-- Discrete Stieltjes step-function sum $\sum_{i} f(\mu_i) (P_{\mathrm{prev},i} - P(\mu_i))$
associated to an antitone projection family $P : \mathbb{R} \to \mathbb{M}_n(\mathbb{K})$ along a
sorted threshold list $L \subset \mathbb{R}$. -/
def spectralStepFunSum (f : ℝ → ℝ) (P : ℝ → Matrix n n 𝕜) :
    Matrix n n 𝕜 → List ℝ → Matrix n n 𝕜
  | _, [] => 0
  | P_prev, μ :: L => (f μ : 𝕜) • (P_prev - P μ) + spectralStepFunSum f P (P μ) L

@[simp]
theorem spectralStepFunSum_nil (f : ℝ → ℝ) (P : ℝ → Matrix n n 𝕜) (P_prev : Matrix n n 𝕜) :
    spectralStepFunSum f P P_prev [] = 0 := by
  rfl

@[simp]
theorem spectralStepFunSum_cons (f : ℝ → ℝ) (P : ℝ → Matrix n n 𝕜)
    (P_prev : Matrix n n 𝕜) (μ : ℝ) (L : List ℝ) :
    spectralStepFunSum f P P_prev (μ :: L) =
      (f μ : 𝕜) • (P_prev - P μ) + spectralStepFunSum f P (P μ) L := by
  rfl

private lemma spectralStepFunSum_congr {f g : ℝ → ℝ} (P : ℝ → Matrix n n 𝕜) :
    ∀ (L : List ℝ) (P_prev : Matrix n n 𝕜) (_ : ∀ μ ∈ L, f μ = g μ),
      spectralStepFunSum f P P_prev L = spectralStepFunSum g P P_prev L
  | [], _, _ => rfl
  | μ :: L, P_prev, hfg => by
    rw [spectralStepFunSum_cons, spectralStepFunSum_cons, hfg μ List.mem_cons_self,
      spectralStepFunSum_congr P L (P μ) fun ν hν ↦ hfg ν (List.mem_cons_of_mem μ hν)]

private lemma spectralStepFunSum_congr_proj (f : ℝ → ℝ) {P Q : ℝ → Matrix n n 𝕜}
    (hPQ : ∀ t, P t = Q t) :
    ∀ (L : List ℝ) (P_prev : Matrix n n 𝕜),
      spectralStepFunSum f P P_prev L = spectralStepFunSum f Q P_prev L
  | [], _ => rfl
  | μ :: L, P_prev => by
    rw [spectralStepFunSum_cons, spectralStepFunSum_cons, hPQ μ,
      spectralStepFunSum_congr_proj f hPQ L (Q μ)]

private lemma spectralStepFunSum_zero (P : ℝ → Matrix n n 𝕜) :
    ∀ (L : List ℝ) (P_prev : Matrix n n 𝕜),
      spectralStepFunSum (0 : ℝ → ℝ) P P_prev L = 0
  | [], _ => rfl
  | μ :: L, P_prev => by
    simp [spectralStepFunSum_cons, spectralStepFunSum_zero P L (P μ)]

private lemma spectralStepFunSum_add (f g : ℝ → ℝ) (P : ℝ → Matrix n n 𝕜) :
    ∀ (L : List ℝ) (P_prev : Matrix n n 𝕜),
      spectralStepFunSum (f + g) P P_prev L =
        spectralStepFunSum f P P_prev L + spectralStepFunSum g P P_prev L
  | [], _ => by simp
  | μ :: L, P_prev => by
    simp only [spectralStepFunSum_cons, Pi.add_apply, RCLike.ofReal_add, add_smul,
      spectralStepFunSum_add f g P L (P μ)]
    abel

private lemma spectralStepFunSum_smul (c : ℝ) (f : ℝ → ℝ) (P : ℝ → Matrix n n 𝕜) :
    ∀ (L : List ℝ) (P_prev : Matrix n n 𝕜),
      spectralStepFunSum (c • f) P P_prev L =
        (c : 𝕜) • spectralStepFunSum f P P_prev L
  | [], _ => by simp
  | μ :: L, P_prev => by
    simp only [spectralStepFunSum_cons, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_mul,
      mul_smul, smul_add, spectralStepFunSum_smul c f P L (P μ)]

private lemma exists_last_of_cons {P : ℝ → Matrix n n 𝕜} {μ : ℝ} {ν : ℝ} {L : List ℝ}
    (hsort : (μ :: ν :: L).Pairwise (· < ·))
    (hlast : ∃ ω ∈ μ :: ν :: L, ∀ τ ∈ μ :: ν :: L, τ ≤ ω ∧ P ω = 0) :
    ∃ ω ∈ ν :: L, ∀ τ ∈ ν :: L, τ ≤ ω ∧ P ω = 0 := by
  rw [List.pairwise_cons] at hsort
  rcases hlast with ⟨ω, hω, hω_last⟩
  have hω_in : ω ∈ ν :: L := by
    rcases List.mem_cons.mp hω with rfl | hω'
    · exfalso
      exact not_lt_of_ge (hω_last ν (List.mem_cons_of_mem ω List.mem_cons_self)).1
        (hsort.1 ν List.mem_cons_self)
    · exact hω'
  exact ⟨ω, hω_in, fun τ hτ ↦ hω_last τ (List.mem_cons_of_mem μ hτ)⟩

private lemma spectralStepFunSum_one (P : ℝ → Matrix n n 𝕜) :
    ∀ (L : List ℝ) (_ : L.Pairwise (· < ·)) (P_prev : Matrix n n 𝕜)
      (_ : ∃ μ ∈ L, ∀ ν ∈ L, ν ≤ μ ∧ P μ = 0),
      spectralStepFunSum (1 : ℝ → ℝ) P P_prev L = P_prev
  | [], _, _, ⟨_, hmem, _⟩ => False.elim (List.not_mem_nil hmem)
  | [μ], _, P_prev, ⟨ν, hν, hlast⟩ => by
    simp only [List.mem_singleton] at hν
    subst hν
    have h0 : P ν = 0 := (hlast ν (List.mem_singleton.mpr rfl)).2
    simp [h0]
  | μ :: ν :: L, hsort, P_prev, hlast => by
    have hsort' := (List.pairwise_cons.mp hsort).2
    have hrec := spectralStepFunSum_one P (ν :: L) hsort' (P μ)
      (exists_last_of_cons hsort hlast)
    rw [spectralStepFunSum_cons, Pi.one_apply, RCLike.ofReal_one, one_smul, hrec, sub_add_cancel]

private lemma spectralStepFunSum_indicator_Ioi (P : ℝ → Matrix n n 𝕜) (t : ℝ) :
    ∀ (L : List ℝ) (_ : L.Pairwise (· < ·)) (P_prev : Matrix n n 𝕜)
      (_ : L ≠ [] → ∃ ω ∈ L, ∀ ν ∈ L, ν ≤ ω ∧ P ω = 0)
      (_ : (∀ μ ∈ L, t < μ) → P t = P_prev)
      (_ : ∀ μ ∈ L, μ ≤ t → (∀ ν ∈ L, μ < ν → t < ν) → P t = P μ)
      (_ : (∀ μ ∈ L, μ ≤ t) → P t = 0),
      spectralStepFunSum ((Set.Ioi t).indicator (1 : ℝ → ℝ)) P P_prev L = P t
  | [], _, _, _, _, _, hge => by
    rw [spectralStepFunSum_nil, hge fun _ h ↦ False.elim (List.not_mem_nil h)]
  | [μ], hsort, P_prev, hlast, hlt, _, hge => by
    by_cases htμ : t < μ
    · have hall : ∀ ν ∈ [μ], t < ν := by
        intro ν hν
        simp only [List.mem_singleton] at hν
        rwa [hν]
      rw [spectralStepFunSum_congr P [μ] P_prev fun ν hν ↦ Set.indicator_of_mem (hall ν hν) 1,
        spectralStepFunSum_one P [μ] hsort P_prev (hlast (List.cons_ne_nil μ [])), hlt hall]
    · have hμt : μ ≤ t := not_lt.mp htμ
      rw [spectralStepFunSum_cons, spectralStepFunSum_nil, Set.indicator_of_notMem htμ,
        RCLike.ofReal_zero, zero_smul, add_zero,
        hge fun ν hν ↦ by
          simp only [List.mem_singleton] at hν
          rwa [hν]]
  | μ :: ν :: L, hsort, P_prev, hlast, hlt, hmid, hge => by
    have hsort_cons := List.pairwise_cons.mp hsort
    by_cases htμ : t < μ
    · have hall : ∀ τ ∈ μ :: ν :: L, t < τ := by
        intro τ hτ
        rcases List.mem_cons.mp hτ with rfl | hτ'
        · exact htμ
        · exact htμ.trans (hsort_cons.1 τ hτ')
      rw [spectralStepFunSum_congr P (μ :: ν :: L) P_prev
          fun τ hτ ↦ Set.indicator_of_mem (hall τ hτ) 1,
        spectralStepFunSum_one P (μ :: ν :: L) hsort P_prev
          (hlast (List.cons_ne_nil μ (ν :: L))),
        hlt hall]
    · have hμt : μ ≤ t := not_lt.mp htμ
      have hlast' : ν :: L ≠ [] → ∃ ω ∈ ν :: L, ∀ τ ∈ ν :: L, τ ≤ ω ∧ P ω = 0 :=
        fun _ ↦ exists_last_of_cons hsort (hlast (List.cons_ne_nil μ (ν :: L)))
      have hlt' : (∀ τ ∈ ν :: L, t < τ) → P t = P μ := fun hall ↦
        hmid μ List.mem_cons_self hμt fun τ hτ hμτ ↦ by
          rcases List.mem_cons.mp hτ with rfl | hτ'
          · exact False.elim (lt_irrefl _ hμτ)
          · exact hall τ hτ'
      have hmid' : ∀ τ ∈ ν :: L, τ ≤ t → (∀ ρ ∈ ν :: L, τ < ρ → t < ρ) → P t = P τ :=
        fun τ hτ hτt hρ ↦ hmid τ (List.mem_cons_of_mem μ hτ) hτt fun ρ hρ_mem hτρ ↦ by
          rcases List.mem_cons.mp hρ_mem with rfl | hρ'
          · exact False.elim (not_lt_of_ge (le_of_lt (hsort_cons.1 τ hτ)) hτρ)
          · exact hρ ρ hρ' hτρ
      have hge' : (∀ τ ∈ ν :: L, τ ≤ t) → P t = 0 := fun hall ↦
        hge fun τ hτ ↦ by
          rcases List.mem_cons.mp hτ with rfl | hτ'
          · exact hμt
          · exact hall τ hτ'
      rw [spectralStepFunSum_cons, Set.indicator_of_notMem htμ, RCLike.ofReal_zero,
        zero_smul, zero_add,
        spectralStepFunSum_indicator_Ioi P t (ν :: L) hsort_cons.2 (P μ) hlast' hlt' hmid' hge']

end StepSumAlgebra

/-! ### 2. Olson's Spectral Order and Lattice Formulas `(2.1)` -/

section SpectralOrder

variable [Fintype n]

private lemma isHermitian_spectralStepFunSum (f : ℝ → ℝ) (P : ℝ → Matrix n n 𝕜)
    (hP : ∀ t, IsStarProjection (P t)) :
    ∀ (L : List ℝ) (P_prev : Matrix n n 𝕜) (_ : IsStarProjection P_prev),
      (spectralStepFunSum f P P_prev L).IsHermitian
  | [], _, _ => isHermitian_zero
  | μ :: L, P_prev, hprev => by
    rw [spectralStepFunSum_cons]
    refine Matrix.IsHermitian.add ?_ (isHermitian_spectralStepFunSum f P hP L (P μ) (hP μ))
    have hsub := hprev.isHermitian.sub (hP μ).isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hsub.eq, RCLike.star_def,
      RCLike.conj_ofReal]

/-- If $R, P, Q$ are orthogonal projections with $R \le P \le Q$, then
$(Q - P) R = 0$ and $R (Q - P) = 0$. -/
private lemma sub_mul_eq_zero_of_le {R P Q : Matrix n n 𝕜}
    (hR : IsStarProjection R) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hRP : R ≤ P) (hPQ : P ≤ Q) :
    (Q - P) * R = 0 ∧ R * (Q - P) = 0 := by
  classical
  rw [← subspaceProj_matRange_of_isStarProjection hR,
    ← subspaceProj_matRange_of_isStarProjection hP,
    ← subspaceProj_matRange_of_isStarProjection hQ]
  have h1 : matRange R ≤ matRange P := (le_iff_matRange_le_of_isStarProjection hR hP).mp hRP
  have h2 : matRange P ≤ matRange Q := (le_iff_matRange_le_of_isStarProjection hP hQ).mp hPQ
  have h3 : matRange R ≤ matRange Q := h1.trans h2
  refine ⟨?_, ?_⟩
  · rw [Matrix.sub_mul, mul_subspaceProj_of_le h3, mul_subspaceProj_of_le h1, sub_self]
  · rw [Matrix.mul_sub, subspaceProj_mul_of_le h3, subspaceProj_mul_of_le h1, sub_self]

/-- Every step-sum along a sorted list $L$ is annihilated on both sides by a projection difference
$B - A$ with $P_{\mathrm{prev}} \le A \le B$. -/
private lemma mul_spectralStepFunSum_eq_zero_of_le (f : ℝ → ℝ) (P : ℝ → Matrix n n 𝕜)
    (hP : ∀ t, IsStarProjection (P t)) (hanti : ∀ ⦃s t⦄, s ≤ t → P t ≤ P s) :
    ∀ (L : List ℝ) (_ : L.Pairwise (· < ·)) (P_prev : Matrix n n 𝕜) (_ : IsStarProjection P_prev)
      (_ : ∀ ν ∈ L, P ν ≤ P_prev) {A B : Matrix n n 𝕜}
      (_ : IsStarProjection A) (_ : IsStarProjection B) (_ : P_prev ≤ A) (_ : A ≤ B),
      (B - A) * spectralStepFunSum f P P_prev L = 0 ∧
        spectralStepFunSum f P P_prev L * (B - A) = 0
  | [], _, _, _, _, _, _, _, _, _, _ => by simp
  | μ :: L, hsort, P_prev, hprev, hL, A, B, hA, hB, hprevA, hAB => by
    rw [List.pairwise_cons] at hsort
    have hμ_prev : P μ ≤ P_prev := hL μ List.mem_cons_self
    have hμA : P μ ≤ A := hμ_prev.trans hprevA
    have h1 := sub_mul_eq_zero_of_le hprev hA hB hprevA hAB
    have h2 := sub_mul_eq_zero_of_le (hP μ) hA hB hμA hAB
    have hL' : ∀ ν ∈ L, P ν ≤ P μ := fun ν hν ↦ hanti (le_of_lt (hsort.1 ν hν))
    have hrec := mul_spectralStepFunSum_eq_zero_of_le f P hP hanti L hsort.2 (P μ) (hP μ) hL'
      hA hB hμA hAB
    rw [spectralStepFunSum_cons]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, h1.1, h2.1, sub_self, smul_zero,
        zero_add, hrec.1]
    · rw [Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, h1.2, h2.2, sub_self, smul_zero,
        zero_add, hrec.2]

private lemma spectralStepFunSum_mul (f g : ℝ → ℝ) (P : ℝ → Matrix n n 𝕜)
    (hP : ∀ t, IsStarProjection (P t)) (hanti : ∀ ⦃s t⦄, s ≤ t → P t ≤ P s) :
    ∀ (L : List ℝ) (_ : L.Pairwise (· < ·)) (P_prev : Matrix n n 𝕜) (_ : IsStarProjection P_prev)
      (_ : ∀ ν ∈ L, P ν ≤ P_prev),
      spectralStepFunSum (f * g) P P_prev L =
        spectralStepFunSum f P P_prev L * spectralStepFunSum g P P_prev L
  | [], _, _, _, _ => by simp
  | μ :: L, hsort, P_prev, hprev, hL => by
    classical
    rw [List.pairwise_cons] at hsort
    have hμ_prev : P μ ≤ P_prev := hL μ List.mem_cons_self
    have hL' : ∀ ν ∈ L, P ν ≤ P μ := fun ν hν ↦ hanti (le_of_lt (hsort.1 ν hν))
    have hQ : IsStarProjection (P_prev - P μ) := by
      rw [← subspaceProj_matRange_of_isStarProjection hprev,
        ← subspaceProj_matRange_of_isStarProjection (hP μ)]
      exact (isStarProjection_subspaceProj _).sub_of_mul_eq_left
        (isStarProjection_subspaceProj _)
        (subspaceProj_mul_of_le
          ((le_iff_matRange_le_of_isStarProjection (hP μ) hprev).mp hμ_prev))
    have hfg := mul_spectralStepFunSum_eq_zero_of_le g P hP hanti L hsort.2 (P μ) (hP μ) hL'
      (hP μ) hprev (le_refl _) hμ_prev
    have hgf := mul_spectralStepFunSum_eq_zero_of_le f P hP hanti L hsort.2 (P μ) (hP μ) hL'
      (hP μ) hprev (le_refl _) hμ_prev
    rw [spectralStepFunSum_cons, spectralStepFunSum_cons, spectralStepFunSum_cons,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, hfg.1, hgf.2, smul_zero, smul_zero, add_zero, zero_add,
      smul_smul, hQ.isIdempotentElem.eq, Pi.mul_apply, RCLike.ofReal_mul,
      spectralStepFunSum_mul f g P hP hanti L hsort.2 (P μ) (hP μ) hL']

variable [DecidableEq n]

private lemma aeval_spectralStepFunSum (P : ℝ → Matrix n n 𝕜)
    (hP : ∀ t, IsStarProjection (P t)) (hanti : ∀ ⦃s t⦄, s ≤ t → P t ≤ P s)
    (L : List ℝ) (hsort : L.Pairwise (· < ·))
    (hL1 : ∀ ν ∈ L, P ν ≤ 1) (hlast : ∃ μ ∈ L, ∀ ν ∈ L, ν ≤ μ ∧ P μ = 0) (q : ℝ[X]) :
    Polynomial.aeval (spectralStepFunSum id P 1 L) q =
      spectralStepFunSum (fun t ↦ q.eval t) P 1 L := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add]
    rw [hp, hq, ← spectralStepFunSum_add]
    rfl
  | monomial k c =>
    have halg : (algebraMap ℝ (Matrix n n 𝕜)) c = (c : 𝕜) • (1 : Matrix n n 𝕜) := by
      ext i j
      simp [Algebra.algebraMap_eq_smul_one]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      halg, Matrix.smul_mul, Matrix.one_mul]
    have hpow : ∀ m : ℕ,
        (spectralStepFunSum id P 1 L) ^ m = spectralStepFunSum (fun t : ℝ ↦ t ^ m) P 1 L := by
      intro m
      induction m with
      | zero =>
        simp only [pow_zero]
        exact (spectralStepFunSum_one P L hsort 1 hlast).symm
      | succ m ihm =>
        rw [pow_succ, ihm,
          ← spectralStepFunSum_mul _ _ P hP hanti L hsort 1
              (IsStarProjection.one (Matrix n n 𝕜)) hL1]
        rfl
    rw [hpow k, ← spectralStepFunSum_smul]
    refine spectralStepFunSum_congr P L 1 fun μ _ ↦ ?_
    simp [Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]

private lemma cfc_spectralStepFunSum (f : ℝ → ℝ) (P : ℝ → Matrix n n 𝕜)
    (hP : ∀ t, IsStarProjection (P t)) (hanti : ∀ ⦃s t⦄, s ≤ t → P t ≤ P s)
    (L : List ℝ) (hsort : L.Pairwise (· < ·))
    (hL1 : ∀ ν ∈ L, P ν ≤ 1) (hlast : ∃ μ ∈ L, ∀ ν ∈ L, ν ≤ μ ∧ P μ = 0) :
    cfc f (spectralStepFunSum id P 1 L) = spectralStepFunSum f P 1 L := by
  classical
  set X := spectralStepFunSum id P 1 L
  have hX : X.IsHermitian :=
    isHermitian_spectralStepFunSum id P hP L 1 (IsStarProjection.one (Matrix n n 𝕜))
  set s : Finset ℝ := X.finite_real_spectrum.toFinset ∪ L.toFinset
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id (s := (s : Set ℝ))) ht
  calc cfc f X
      = cfc (fun t ↦ q.eval t) X :=
        cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
    _ = Polynomial.aeval X q := cfc_polynomial q X hX.isSelfAdjoint
    _ = spectralStepFunSum (fun t ↦ q.eval t) P 1 L :=
        aeval_spectralStepFunSum P hP hanti L hsort hL1 hlast q
    _ = spectralStepFunSum f P 1 L :=
        spectralStepFunSum_congr P L 1 fun μ hμ ↦ hq μ (by simp [s, hμ])

private def spectralStepRealFun (f : ℝ → ℝ) : (ℝ → ℝ) → List ℝ → ℝ → ℝ
  | _, [] => 0
  | g_prev, μ :: L =>
      f μ • (g_prev - (Set.Ioi μ).indicator (1 : ℝ → ℝ)) +
        spectralStepRealFun f ((Set.Ioi μ).indicator (1 : ℝ → ℝ)) L

private lemma spectralStepRealFun_eq_zero (f : ℝ → ℝ) (x : ℝ) :
    ∀ (L : List ℝ) (g_prev : ℝ → ℝ) (_ : g_prev x = 0) (_ : ∀ ν ∈ L, x ≤ ν),
      spectralStepRealFun f g_prev L x = 0
  | [], _, _, _ => rfl
  | μ :: L, g_prev, hg, hle => by
    have hxμ : x ≤ μ := hle μ List.mem_cons_self
    have hind : (Set.Ioi μ).indicator (1 : ℝ → ℝ) x = 0 :=
      Set.indicator_of_notMem (not_lt.mpr hxμ) 1
    simp only [spectralStepRealFun, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hg, hind,
      sub_self, smul_zero, zero_add]
    exact spectralStepRealFun_eq_zero f x L _ hind fun ν hν ↦ hle ν (List.mem_cons_of_mem μ hν)

private lemma spectralStepRealFun_apply_of_mem (f : ℝ → ℝ) (x : ℝ) :
    ∀ (L : List ℝ) (_ : L.Pairwise (· < ·)) (g_prev : ℝ → ℝ) (_ : g_prev x = 1) (_ : x ∈ L),
      spectralStepRealFun f g_prev L x = f x
  | [], _, _, _, hmem => False.elim (List.not_mem_nil hmem)
  | μ :: L, hsort, g_prev, hg, hmem => by
    rw [List.pairwise_cons] at hsort
    rcases List.mem_cons.mp hmem with rfl | hxL
    · have hind : (Set.Ioi x).indicator (1 : ℝ → ℝ) x = 0 :=
        Set.indicator_of_notMem (lt_irrefl x) 1
      have htail := spectralStepRealFun_eq_zero f x L _ hind
        fun ν hν ↦ le_of_lt (hsort.1 ν hν)
      simp [spectralStepRealFun, hg, htail]
    · have hμx : μ < x := hsort.1 x hxL
      have hind : (Set.Ioi μ).indicator (1 : ℝ → ℝ) x = 1 :=
        Set.indicator_of_mem hμx 1
      have htail := spectralStepRealFun_apply_of_mem f x L hsort.2 _ hind hxL
      simp [spectralStepRealFun, hg, hind, htail]

private lemma spectralStepFunSum_spectralProj_eq_cfc (A : Matrix n n 𝕜) (f : ℝ → ℝ) :
    ∀ (L : List ℝ) (g_prev : ℝ → ℝ),
      spectralStepFunSum f (spectralProj A) (cfc g_prev A) L =
        cfc (spectralStepRealFun f g_prev L) A
  | [], _ => (cfc_zero ℝ A).symm
  | μ :: L, g_prev => by
    rw [spectralStepFunSum_cons, spectralProj_def,
      spectralStepFunSum_spectralProj_eq_cfc A f L,
      spectralStepRealFun]
    have hsmul : ((f μ : 𝕜) • (cfc g_prev A - cfc ((Set.Ioi μ).indicator (1 : ℝ → ℝ)) A)) =
        f μ • (cfc g_prev A - cfc ((Set.Ioi μ).indicator (1 : ℝ → ℝ)) A) :=
      (RCLike.real_smul_eq_coe_smul (f μ) _).symm
    have hsub : cfc (fun x ↦ g_prev x - (Set.Ioi μ).indicator (1 : ℝ → ℝ) x) A =
        cfc g_prev A - cfc ((Set.Ioi μ).indicator (1 : ℝ → ℝ)) A :=
      cfc_sub (hf := A.finite_real_spectrum.continuousOn _)
        (hg := A.finite_real_spectrum.continuousOn _)
    have hsm : cfc (fun x ↦ f μ • (g_prev x - (Set.Ioi μ).indicator (1 : ℝ → ℝ) x)) A =
        f μ • cfc (fun x ↦ g_prev x - (Set.Ioi μ).indicator (1 : ℝ → ℝ) x) A :=
      cfc_smul (f μ) _ A (hf := A.finite_real_spectrum.continuousOn _)
    have hadd :
        cfc (fun x ↦ f μ • (g_prev x - (Set.Ioi μ).indicator (1 : ℝ → ℝ) x) +
          spectralStepRealFun f ((Set.Ioi μ).indicator (1 : ℝ → ℝ)) L x) A =
        cfc (fun x ↦ f μ • (g_prev x - (Set.Ioi μ).indicator (1 : ℝ → ℝ) x)) A +
          cfc (spectralStepRealFun f ((Set.Ioi μ).indicator (1 : ℝ → ℝ)) L) A :=
      cfc_add (hf := A.finite_real_spectrum.continuousOn _)
        (hg := A.finite_real_spectrum.continuousOn _)
    rw [hsmul, ← hsub, ← hsm, ← hadd]
    rfl

/-- Every Hermitian matrix $A$ is reconstructed from its spectral projections along any sorted
threshold list $L$ containing `spectrum ℝ A`. -/
private lemma eq_spectralStepFunSum_of_subset {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {L : List ℝ} (hsort : L.Pairwise (· < ·))
    (hsub : ∀ μ ∈ spectrum ℝ A, μ ∈ L) :
    A = spectralStepFunSum id (spectralProj A) 1 L := by
  have h1 : (1 : Matrix n n 𝕜) = cfc (1 : ℝ → ℝ) A := (cfc_one ℝ A hA.isSelfAdjoint).symm
  rw [h1, spectralStepFunSum_spectralProj_eq_cfc]
  conv_lhs => rw [← cfc_id ℝ A hA.isSelfAdjoint]
  refine cfc_congr fun x hx ↦ ?_
  exact (spectralStepRealFun_apply_of_mem id x L hsort 1 rfl (hsub x hx)).symm

/-- The joint threshold finset $\sigma_{\mathbb{R}}(A) \cup \sigma_{\mathbb{R}}(B) \cup \{0\}$
of two matrices $A, B \in \mathbb{M}_n(\mathbb{K})$. -/
def jointSpectrumFinset (A B : Matrix n n 𝕜) : Finset ℝ :=
  A.finite_real_spectrum.toFinset ∪ B.finite_real_spectrum.toFinset ∪ {0}

/-- The strictly increasing sorted list of thresholds in `jointSpectrumFinset A B`. -/
def jointSpectrumList (A B : Matrix n n 𝕜) : List ℝ :=
  (jointSpectrumFinset A B).sort (· ≤ ·)

private lemma mem_jointSpectrumList_iff {A B : Matrix n n 𝕜} {μ : ℝ} :
    μ ∈ jointSpectrumList A B ↔
      (μ ∈ spectrum ℝ A ∨ μ ∈ spectrum ℝ B) ∨ μ = 0 := by
  simp only [jointSpectrumList, Finset.mem_sort, jointSpectrumFinset, Finset.mem_union,
    Set.Finite.mem_toFinset, Finset.mem_singleton]

private lemma pairwise_lt_jointSpectrumList (A B : Matrix n n 𝕜) :
    (jointSpectrumList A B).Pairwise (· < ·) :=
  (Finset.sortedLT_sort (jointSpectrumFinset A B)).pairwise

private lemma exists_max_jointSpectrumList (A B : Matrix n n 𝕜) :
    ∃ ω ∈ jointSpectrumList A B, ∀ ν ∈ jointSpectrumList A B, ν ≤ ω := by
  have hne : (jointSpectrumFinset A B).Nonempty := ⟨0, by simp [jointSpectrumFinset]⟩
  refine ⟨(jointSpectrumFinset A B).max' hne, ?_, fun ν hν ↦ ?_⟩
  · rw [jointSpectrumList, Finset.mem_sort]
    exact Finset.max'_mem _ hne
  · rw [jointSpectrumList, Finset.mem_sort] at hν
    exact Finset.le_max' _ ν hν

/-- **Olson's spectral order** $A \preceq B$ on Hermitian matrices (Section 2, first display):
$$A \preceq B \iff \forall t \in \mathbb{R},\, E_A(t) \le E_B(t).$$ -/
def SpectralLE (A B : Matrix n n 𝕜) : Prop :=
  ∀ t : ℝ, spectralProj A t ≤ spectralProj B t

theorem spectralLE_def (A B : Matrix n n 𝕜) :
    SpectralLE A B ↔ ∀ t : ℝ, spectralProj A t ≤ spectralProj B t := by
  rfl

@[simp]
theorem spectralLE_iff (A B : Matrix n n 𝕜) :
    SpectralLE A B ↔ ∀ t : ℝ, spectralProj A t ≤ spectralProj B t := by
  rfl

/-- For Hermitian matrices $A, B$, $A \preceq B$ iff $W_A(t) \le W_B(t)$ for all
$t \in \mathbb{R}$. -/
theorem spectralLE_iff_spectralSubspace_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    SpectralLE A B ↔ ∀ t : ℝ, spectralSubspace A t ≤ spectralSubspace B t := by
  refine forall_congr' fun t ↦ ?_
  rw [spectralProj_eq_subspaceProj hA t, spectralProj_eq_subspaceProj hB t, subspaceProj_le_iff]

@[refl]
theorem SpectralLE.refl (A : Matrix n n 𝕜) : SpectralLE A A :=
  fun _ ↦ le_rfl

@[trans]
theorem SpectralLE.trans {A B C : Matrix n n 𝕜}
    (hAB : SpectralLE A B) (hBC : SpectralLE B C) : SpectralLE A C :=
  fun t ↦ (hAB t).trans (hBC t)

/-- Antisymmetry of Olson's spectral order on Hermitian matrices:
if $A \preceq B$ and $B \preceq A$, then $A = B$. -/
theorem spectralLE_antisymm {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : SpectralLE A B) (hBA : SpectralLE B A) : A = B := by
  have hproj : ∀ t, spectralProj A t = spectralProj B t :=
    fun t ↦ le_antisymm (hAB t) (hBA t)
  have hA_eq := eq_spectralStepFunSum_of_subset hA (pairwise_lt_jointSpectrumList A B)
    (fun _ hμ ↦ mem_jointSpectrumList_iff.mpr (Or.inl (Or.inl hμ)))
  have hB_eq := eq_spectralStepFunSum_of_subset hB (pairwise_lt_jointSpectrumList A B)
    (fun _ hμ ↦ mem_jointSpectrumList_iff.mpr (Or.inl (Or.inr hμ)))
  exact hA_eq.trans ((spectralStepFunSum_congr_proj id hproj _ _).trans hB_eq.symm)

/-- Two Hermitian matrices are equal iff their spectral projections agree at every real
threshold. -/
theorem eq_iff_forall_spectralProj_eq {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A = B ↔ ∀ t : ℝ, spectralProj A t = spectralProj B t :=
  ⟨fun h _ ↦ h ▸ rfl,
   fun h ↦ spectralLE_antisymm hA hB (fun t ↦ (h t).le) (fun t ↦ (h t).ge)⟩

/-- The **join** (supremum) $A \vee B$ of two Hermitian matrices in Olson's spectral order. -/
def spectralJoin (A B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  spectralStepFunSum id (fun t ↦ projJoin (spectralProj A t) (spectralProj B t)) 1
    (jointSpectrumList A B)

/-- The **meet** (infimum) $A \wedge B$ of two Hermitian matrices in Olson's spectral order. -/
def spectralMeet (A B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  spectralStepFunSum id (fun t ↦ projMeet (spectralProj A t) (spectralProj B t)) 1
    (jointSpectrumList A B)

theorem spectralJoin_def (A B : Matrix n n 𝕜) :
    spectralJoin A B =
      spectralStepFunSum id (fun t ↦ projJoin (spectralProj A t) (spectralProj B t)) 1
        (jointSpectrumList A B) := by
  rfl

theorem spectralMeet_def (A B : Matrix n n 𝕜) :
    spectralMeet A B =
      spectralStepFunSum id (fun t ↦ projMeet (spectralProj A t) (spectralProj B t)) 1
        (jointSpectrumList A B) := by
  rfl

/-- The spectral join $A \vee B$ is always Hermitian. -/
theorem isHermitian_spectralJoin (A B : Matrix n n 𝕜) :
    (spectralJoin A B).IsHermitian :=
  isHermitian_spectralStepFunSum id _
    (fun _ ↦ isStarProjection_projJoin _ _) _ 1 (IsStarProjection.one (Matrix n n 𝕜))

/-- The spectral meet $A \wedge B$ is always Hermitian. -/
theorem isHermitian_spectralMeet (A B : Matrix n n 𝕜) :
    (spectralMeet A B).IsHermitian :=
  isHermitian_spectralStepFunSum id _
    (fun _ ↦ isStarProjection_projMeet _ _) _ 1 (IsStarProjection.one (Matrix n n 𝕜))

private lemma spectralProj_spectralStepFunSum_op {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (op : Matrix n n 𝕜 → Matrix n n 𝕜 → Matrix n n 𝕜)
    (hop : ∀ P Q, IsStarProjection (op P Q))
    (hmono : ∀ {P₁ P₂ Q₁ Q₂}, IsStarProjection P₁ → IsStarProjection P₂ →
      IsStarProjection Q₁ → IsStarProjection Q₂ → P₁ ≤ P₂ → Q₁ ≤ Q₂ → op P₁ Q₁ ≤ op P₂ Q₂)
    (h0 : op 0 0 = 0) (h1 : op 1 1 = 1) (hle1 : ∀ P Q, op P Q ≤ 1) (t : ℝ) :
    spectralProj (spectralStepFunSum id (fun s ↦ op (spectralProj A s) (spectralProj B s)) 1
      (jointSpectrumList A B)) t = op (spectralProj A t) (spectralProj B t) := by
  let P : ℝ → Matrix n n 𝕜 := fun s ↦ op (spectralProj A s) (spectralProj B s)
  let L := jointSpectrumList A B
  have hP : ∀ s, IsStarProjection (P s) := fun _ ↦ hop _ _
  have hanti : ∀ ⦃s r⦄, s ≤ r → P r ≤ P s := fun _ _ hsr ↦
    hmono (isStarProjection_spectralProj A _) (isStarProjection_spectralProj A _)
      (isStarProjection_spectralProj B _) (isStarProjection_spectralProj B _)
      (spectralProj_antitone hA hsr) (spectralProj_antitone hB hsr)
  have hL1 : ∀ ν ∈ L, P ν ≤ 1 := fun _ _ ↦ hle1 _ _
  have hA_sub : ∀ μ ∈ spectrum ℝ A, μ ∈ L :=
    fun _ hμ ↦ mem_jointSpectrumList_iff.mpr (Or.inl (Or.inl hμ))
  have hB_sub : ∀ μ ∈ spectrum ℝ B, μ ∈ L :=
    fun _ hμ ↦ mem_jointSpectrumList_iff.mpr (Or.inl (Or.inr hμ))
  have hge_zero : ∀ s : ℝ, (∀ μ ∈ L, μ ≤ s) → P s = 0 := fun s hs ↦ by
    dsimp only [P]
    rw [spectralProj_eq_zero_of_forall_le fun μ hμ ↦ hs μ (hA_sub μ hμ),
      spectralProj_eq_zero_of_forall_le fun μ hμ ↦ hs μ (hB_sub μ hμ), h0]
  obtain ⟨ω, hω, hω_max⟩ := exists_max_jointSpectrumList A B
  have hlast : ∃ μ ∈ L, ∀ ν ∈ L, ν ≤ μ ∧ P μ = 0 :=
    ⟨ω, hω, fun ν hν ↦ ⟨hω_max ν hν, hge_zero ω hω_max⟩⟩
  rw [spectralProj_def,
    cfc_spectralStepFunSum _ P hP hanti L (pairwise_lt_jointSpectrumList A B) hL1 hlast]
  refine spectralStepFunSum_indicator_Ioi P t L (pairwise_lt_jointSpectrumList A B) 1
    (fun _ ↦ hlast) (fun hall ↦ ?_) (fun μ _ hμt hmid ↦ ?_) (hge_zero t)
  · dsimp only [P]
    rw [spectralProj_eq_one_of_forall_lt hA fun ν hν ↦ hall ν (hA_sub ν hν),
      spectralProj_eq_one_of_forall_lt hB fun ν hν ↦ hall ν (hB_sub ν hν), h1]
  · dsimp only [P]
    have hiff : ∀ ν ∈ L, t < ν ↔ μ < ν := fun ν hν ↦
      ⟨fun h ↦ lt_of_le_of_lt hμt h, fun h ↦ hmid ν hν h⟩
    rw [spectralProj_eq_of_forall_iff fun ν hν ↦ hiff ν (hA_sub ν hν),
      spectralProj_eq_of_forall_iff fun ν hν ↦ hiff ν (hB_sub ν hν)]

/-- **Olson's spectral projection formula for the join** (Section 2, equation `(2.1)`):
for every $A, B \in \mathbb{M}_n^{\mathrm{h}}$ and $t \in \mathbb{R}$,
$E_{A \vee B}(t) = E_A(t) \vee E_B(t)$. -/
theorem spectralProj_spectralJoin {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    spectralProj (spectralJoin A B) t = projJoin (spectralProj A t) (spectralProj B t) :=
  spectralProj_spectralStepFunSum_op hA hB projJoin isStarProjection_projJoin projJoin_mono
    projJoin_zero_zero projJoin_one_one
    (fun _ _ ↦ by rw [projJoin_def, ← subspaceProj_top]; exact subspaceProj_le_iff.mpr le_top) t

/-- **Olson's spectral projection formula for the meet** (Section 2, equation `(2.1)`):
for every $A, B \in \mathbb{M}_n^{\mathrm{h}}$ and $t \in \mathbb{R}$,
$E_{A \wedge B}(t) = E_A(t) \wedge E_B(t)$. -/
theorem spectralProj_spectralMeet {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    spectralProj (spectralMeet A B) t = projMeet (spectralProj A t) (spectralProj B t) :=
  spectralProj_spectralStepFunSum_op hA hB projMeet isStarProjection_projMeet projMeet_mono
    projMeet_zero_zero projMeet_one_one
    (fun _ _ ↦ by rw [projMeet_def, ← subspaceProj_top]; exact subspaceProj_le_iff.mpr le_top) t

/-- Subspace form of Olson's join formula: $W_{A \vee B}(t) = W_A(t) \sqcup W_B(t)$. -/
theorem spectralSubspace_spectralJoin {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    spectralSubspace (spectralJoin A B) t = spectralSubspace A t ⊔ spectralSubspace B t := by
  rw [← matRange_spectralProj (isHermitian_spectralJoin A B), spectralProj_spectralJoin hA hB,
    matRange_projJoin, matRange_spectralProj hA, matRange_spectralProj hB]

/-- Subspace form of Olson's meet formula: $W_{A \wedge B}(t) = W_A(t) \sqcap W_B(t)$. -/
theorem spectralSubspace_spectralMeet {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    spectralSubspace (spectralMeet A B) t = spectralSubspace A t ⊓ spectralSubspace B t := by
  rw [← matRange_spectralProj (isHermitian_spectralMeet A B), spectralProj_spectralMeet hA hB,
    matRange_projMeet, matRange_spectralProj hA, matRange_spectralProj hB]

/-- `spectralJoin A B` is the least upper bound of $A$ and $B$ in Olson's spectral order. -/
theorem spectralJoin_spectralLE_iff {A B C : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    SpectralLE (spectralJoin A B) C ↔ SpectralLE A C ∧ SpectralLE B C := by
  rw [spectralLE_iff_spectralSubspace_le (isHermitian_spectralJoin A B) hC,
    spectralLE_iff_spectralSubspace_le hA hC, spectralLE_iff_spectralSubspace_le hB hC,
    ← forall_and]
  refine forall_congr' fun t ↦ ?_
  rw [spectralSubspace_spectralJoin hA hB t, sup_le_iff]

/-- `spectralMeet A B` is the greatest lower bound of $A$ and $B$ in Olson's spectral order. -/
theorem spectralLE_spectralMeet_iff {A B C : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    SpectralLE C (spectralMeet A B) ↔ SpectralLE C A ∧ SpectralLE C B := by
  rw [spectralLE_iff_spectralSubspace_le hC (isHermitian_spectralMeet A B),
    spectralLE_iff_spectralSubspace_le hC hA, spectralLE_iff_spectralSubspace_le hC hB,
    ← forall_and]
  refine forall_congr' fun t ↦ ?_
  rw [spectralSubspace_spectralMeet hA hB t, le_inf_iff]

theorem spectralLE_spectralJoin_left {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    SpectralLE A (spectralJoin A B) :=
  ((spectralJoin_spectralLE_iff hA hB (isHermitian_spectralJoin A B)).mp
    (SpectralLE.refl _)).1

theorem spectralLE_spectralJoin_right {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    SpectralLE B (spectralJoin A B) :=
  ((spectralJoin_spectralLE_iff hA hB (isHermitian_spectralJoin A B)).mp
    (SpectralLE.refl _)).2

theorem spectralMeet_spectralLE_left {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    SpectralLE (spectralMeet A B) A :=
  ((spectralLE_spectralMeet_iff hA hB (isHermitian_spectralMeet A B)).mp
    (SpectralLE.refl _)).1

theorem spectralMeet_spectralLE_right {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    SpectralLE (spectralMeet A B) B :=
  ((spectralLE_spectralMeet_iff hA hB (isHermitian_spectralMeet A B)).mp
    (SpectralLE.refl _)).2

theorem spectralJoin_comm {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    spectralJoin A B = spectralJoin B A := by
  rw [eq_iff_forall_spectralProj_eq (isHermitian_spectralJoin A B) (isHermitian_spectralJoin B A)]
  intro t
  rw [spectralProj_spectralJoin hA hB, spectralProj_spectralJoin hB hA, projJoin_comm]

theorem spectralMeet_comm {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    spectralMeet A B = spectralMeet B A := by
  rw [eq_iff_forall_spectralProj_eq (isHermitian_spectralMeet A B) (isHermitian_spectralMeet B A)]
  intro t
  rw [spectralProj_spectralMeet hA hB, spectralProj_spectralMeet hB hA, projMeet_comm]

theorem spectralJoin_eq_left_iff {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    spectralJoin A B = A ↔ SpectralLE B A :=
  ⟨fun h ↦ h ▸ spectralLE_spectralJoin_right hA hB,
   fun hBA ↦ spectralLE_antisymm (isHermitian_spectralJoin A B) hA
     ((spectralJoin_spectralLE_iff hA hB hA).mpr ⟨SpectralLE.refl A, hBA⟩)
     (spectralLE_spectralJoin_left hA hB)⟩

theorem spectralJoin_eq_right_iff {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    spectralJoin A B = B ↔ SpectralLE A B := by
  rw [spectralJoin_comm hA hB, spectralJoin_eq_left_iff hB hA]

/-! ### 3. Positive Semidefinite Matrices and Range Formulas `(2.2)` -/

/-- A Hermitian matrix $A$ is positive semidefinite iff $E_A(t) = 1$ for all $t < 0$. -/
theorem posSemidef_iff_forall_lt_zero_spectralProj_eq_one {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ t < (0 : ℝ), spectralProj A t = 1 := by
  refine ⟨fun hpsd t ht ↦ ?_, fun h1 ↦ ?_⟩
  · refine spectralProj_eq_one_of_forall_lt hA fun μ hμ ↦ ?_
    rw [hA.spectrum_real_eq_range_eigenvalues] at hμ
    rcases hμ with ⟨i, rfl⟩
    exact lt_of_lt_of_le ht (hpsd.eigenvalues_nonneg i)
  · rw [hA.posSemidef_iff_eigenvalues_nonneg]
    intro i
    by_contra hlt
    push Not at hlt
    set t := hA.eigenvalues i
    have hrank : (spectralProj A t).rank = Fintype.card n := by
      rw [h1 t hlt, Matrix.rank_one]
    rw [rank_spectralProj hA t] at hrank
    have hmem : i ∈ Finset.filter (fun j : n ↦ t < hA.eigenvalues j) Finset.univ := by
      have huniv :
          Finset.filter (fun j : n ↦ t < hA.eigenvalues j) Finset.univ = Finset.univ :=
        Finset.eq_univ_of_card _ hrank
      rw [huniv]
      exact Finset.mem_univ i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact lt_irrefl t hmem

/-- The spectral join $A \vee B$ of two positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_spectralJoin {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (spectralJoin A B).PosSemidef := by
  rw [posSemidef_iff_forall_lt_zero_spectralProj_eq_one (isHermitian_spectralJoin A B)]
  intro t ht
  rw [spectralProj_spectralJoin hA.isHermitian hB.isHermitian t,
    (posSemidef_iff_forall_lt_zero_spectralProj_eq_one hA.isHermitian).mp hA t ht,
    (posSemidef_iff_forall_lt_zero_spectralProj_eq_one hB.isHermitian).mp hB t ht,
    projJoin_one_one]

/-- The spectral meet $A \wedge B$ of two positive semidefinite matrices is positive
semidefinite. -/
theorem posSemidef_spectralMeet {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (spectralMeet A B).PosSemidef := by
  rw [posSemidef_iff_forall_lt_zero_spectralProj_eq_one (isHermitian_spectralMeet A B)]
  intro t ht
  rw [spectralProj_spectralMeet hA.isHermitian hB.isHermitian t,
    (posSemidef_iff_forall_lt_zero_spectralProj_eq_one hA.isHermitian).mp hA t ht,
    (posSemidef_iff_forall_lt_zero_spectralProj_eq_one hB.isHermitian).mp hB t ht,
    projMeet_one_one]

/-- For a positive semidefinite matrix $A$, its Euclidean range $\mathrm{Ran}\,A$ coincides with
its spectral subspace $W_A(0)$ corresponding to eigenvalues $> 0$. -/
theorem matRange_eq_spectralSubspace_zero_of_posSemidef {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) :
    matRange A = spectralSubspace A 0 := by
  rw [matRange_def, spectralSubspace_def]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [← hA.isHermitian.eigenvectorBasis.sum_repr' x, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [LinearMap.map_smul]
    refine Submodule.smul_mem _ _ ?_
    have heig : A.toEuclideanLin (hA.isHermitian.eigenvectorBasis i) =
        (hA.isHermitian.eigenvalues i : 𝕜) • (hA.isHermitian.eigenvectorBasis i) := by
      apply WithLp.ofLp_injective 2
      simpa [Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
        hA.isHermitian.mulVec_eigenvectorBasis i
    rcases eq_or_lt_of_le (hA.eigenvalues_nonneg i) with h0 | hpos
    · rw [heig, ← h0, RCLike.ofReal_zero, zero_smul]
      exact Submodule.zero_mem _
    · rw [heig]
      refine Submodule.smul_mem _ _ ?_
      exact Module.End.eigenspace_le_pointSpectralSubspace hpos
        (Module.End.mem_eigenspace_iff.mpr heig)
  · rw [Module.End.pointSpectralSubspace_le_iff]
    intro μ hμ y hy
    rw [Set.mem_Ioi] at hμ
    rw [Module.End.mem_eigenspace_iff] at hy
    refine ⟨((μ⁻¹ : ℝ) : 𝕜) • y, ?_⟩
    rw [LinearMap.map_smul, hy, smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hμ.ne',
      RCLike.ofReal_one, one_smul]

/-- **Olson's range formula for the spectral join of positive matrices**
(Section 2, equation `(2.2)`):
for $A, B \in \mathbb{M}_n^+$,
$$\mathrm{Ran}(A \vee B) = \mathrm{Ran}\,A + \mathrm{Ran}\,B.$$ -/
theorem matRange_spectralJoin {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    matRange (spectralJoin A B) = matRange A ⊔ matRange B := by
  rw [matRange_eq_spectralSubspace_zero_of_posSemidef (posSemidef_spectralJoin hA hB),
    matRange_eq_spectralSubspace_zero_of_posSemidef hA,
    matRange_eq_spectralSubspace_zero_of_posSemidef hB,
    spectralSubspace_spectralJoin hA.isHermitian hB.isHermitian 0]

/-- **Olson's range formula for the spectral meet of positive matrices**
(Section 2, equation `(2.2)`):
for $A, B \in \mathbb{M}_n^+$,
$$\mathrm{Ran}(A \wedge B) = \mathrm{Ran}\,A \cap \mathrm{Ran}\,B.$$ -/
theorem matRange_spectralMeet {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    matRange (spectralMeet A B) = matRange A ⊓ matRange B := by
  rw [matRange_eq_spectralSubspace_zero_of_posSemidef (posSemidef_spectralMeet hA hB),
    matRange_eq_spectralSubspace_zero_of_posSemidef hA,
    matRange_eq_spectralSubspace_zero_of_posSemidef hB,
    spectralSubspace_spectralMeet hA.isHermitian hB.isHermitian 0]

end SpectralOrder

end Papers.arxiv_2609_39659

end
