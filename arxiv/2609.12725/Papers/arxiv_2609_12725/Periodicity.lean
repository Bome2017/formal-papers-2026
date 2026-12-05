module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarojini Mohapatra, Hiranmoy Pal,
   "Fractional revival in complementary prisms of graphs", arXiv:2609.12725,
   https://arxiv.org/abs/2609.12725v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12725.StrongCospectrality
public import Mathlib.Data.Nat.Squarefree

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Periodicity Characterization and the Ratio Condition

Section 2 periodicity theorem (`\label{6t3}`, citing Godsil–Kirkland–Monterde) of Mohapatra and
Pal (*Fractional revival in complementary prisms of graphs*, `arXiv:2609.12725v1`):
1. A nonzero real state `u` is periodic relative to real symmetric `M` iff its eigenvalue support
   `σ_u(M)` satisfies the ratio condition.
2. When `|σ_u(M)| ≥ 3`, every eigenvalue in `σ_u(M)` is an algebraic integer (automatic for
   integer-entry graph matrices `A`, `L`, `Q`), and `σ_u(M)` is closed under algebraic conjugates,
   `u` is periodic iff either `σ_u(M) ⊆ ℤ` or every `λ_j ∈ σ_u(M)` has the form
   `(a + b_j √Δ) / 2` with `a, b_j, Δ ∈ ℤ`, `Δ > 1` square-free.

## Main declarations

- `RatioCondition`, `ClosedUnderAlgebraicConjugates`: ratio condition and conjugate closure on
  `Finset ℝ`.
- `isPeriodicReal_iff_ratio_condition`: Theorem `\label{6t3}`, part 1.
- `isIntegral_of_matrix_eq_map_int`, `graphMatrix_activeEigenvalues_isIntegral`: integrality of
  eigenvalues of integer symmetric matrices.
- `isPeriodicReal_iff_int_or_quadratic_of_isIntegral`: Theorem `\label{6t3}`, part 2 (general).
- `graphMatrix_isPeriodicReal_iff_int_or_quadratic`: Theorem `\label{6t3}`, part 2 for `A, L, Q`.
- `not_isPeriodicReal_of_ratio_irrational`: convenient non-periodicity criterion via irrational
  eigenvalue-difference ratios.

## Source correspondence

Corresponds to Theorem `\label{6t3}` (Section 2, lines 163–166) of
`ComplementaryPrism2026.tex` (`arXiv:2609.12725v1`).

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2609_12725

section Periodicity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite set `S : Finset ℝ` satisfies the *ratio condition* if for all `μ, ν, ρ, σ ∈ S` with
`ρ ≠ σ`, `(μ - ν) / (ρ - σ) ∈ ℚ`. -/
def RatioCondition (S : Finset ℝ) : Prop :=
  ∀ μ ∈ S, ∀ ν ∈ S, ∀ ρ ∈ S, ∀ σ ∈ S, ρ ≠ σ → ∃ q : ℚ, (μ - ν) / (ρ - σ) = (q : ℝ)

theorem ratioCondition_def (S : Finset ℝ) :
    RatioCondition S ↔
      ∀ μ ∈ S, ∀ ν ∈ S, ∀ ρ ∈ S, ∀ σ ∈ S, ρ ≠ σ → ∃ q : ℚ, (μ - ν) / (ρ - σ) = (q : ℝ) :=
  by rfl

/-- `S : Finset ℝ` is *closed under algebraic conjugates* if every complex root of `minpoly ℚ θ`
for `θ ∈ S` is a real number belonging to `S`. -/
def ClosedUnderAlgebraicConjugates (S : Finset ℝ) : Prop :=
  ∀ θ ∈ S, ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ θ) = 0 → ∃ θ' ∈ S, (θ' : ℂ) = z

theorem closedUnderAlgebraicConjugates_def (S : Finset ℝ) :
    ClosedUnderAlgebraicConjugates S ↔
      ∀ θ ∈ S, ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ θ) = 0 → ∃ θ' ∈ S, (θ' : ℂ) = z :=
  by rfl

private lemma isPeriodicRealAt_iff_exp_eq {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u : V → ℝ} (hu : u ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    IsPeriodicRealAt M u τ ↔
      ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ θ ∈ hM.activeEigenvalues (WithLp.toLp 2 u),
        Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) = γ := by
  rw [isPeriodicRealAt_def]
  constructor
  · rintro ⟨_, _, γ, hγ, hwalk⟩
    refine ⟨γ, hγ, fun θ hθ ↦ ?_⟩
    have hpe := exp_smul_eigenProjection_eq_of_walk hM hwalk θ
    have hneμ := (hM.mem_activeEigenvalues_iff _ _).mp hθ
    obtain ⟨x, hx⟩ : ∃ x : V, (hM.eigenProjection θ (WithLp.toLp 2 u)) x ≠ 0 := by
      by_contra hall; push Not at hall; exact hneμ (WithLp.ofLp_injective 2 (funext hall))
    have hpx := congrFun hpe x
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at hpx
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hx) hpx
  · rintro ⟨γ, hγ, hexp⟩
    refine ⟨hu, hτ, γ, hγ, ?_⟩
    rw [matrixWalk_mulVec_eq_sum_eigenProjection hM τ u]
    have hsum_proj : (∑ θ ∈ hM.spectrumFinset,
        Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) •
          (Complex.ofReal ∘ ⇑(hM.eigenProjection θ (WithLp.toLp 2 u)))) =
        ∑ θ ∈ hM.spectrumFinset,
          γ • (Complex.ofReal ∘ ⇑(hM.eigenProjection θ (WithLp.toLp 2 u))) := by
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      by_cases hθ : θ ∈ hM.activeEigenvalues (WithLp.toLp 2 u)
      · rw [hexp θ hθ]
      · rw [hM.mem_activeEigenvalues_iff] at hθ; push Not at hθ
        ext x; simp [hθ]
    rw [hsum_proj, ← Finset.smul_sum]
    congr 1
    ext x
    have hs := congrFun (sum_eigenProjection_ofLp hM u) x
    simp only [Finset.sum_apply, Function.comp_apply] at hs ⊢
    rw [← hs, Complex.ofReal_sum]

/-- **Theorem `\label{6t3}` (Ratio-condition characterization)**:
A nonzero real state `u` is periodic relative to real symmetric `M` iff `σ_u(M)` satisfies the
ratio condition. -/
theorem isPeriodicReal_iff_ratio_condition {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u : V → ℝ} (hu : u ≠ 0) :
    IsPeriodicReal M u ↔ RatioCondition (hM.activeEigenvalues (WithLp.toLp 2 u)) := by
  rw [isPeriodicReal_def, ratioCondition_def]
  set S := hM.activeEigenvalues (WithLp.toLp 2 u)
  constructor
  · rintro ⟨τ, hτ_at⟩ μ hμ ν hν ρ hρ σ hσ hne
    have hτ : 0 < τ := ((isPeriodicRealAt_def M u τ).mp hτ_at).2.1
    obtain ⟨γ, _, hexp⟩ := (isPeriodicRealAt_iff_exp_eq hM hu hτ).mp hτ_at
    have h1 : Complex.exp (Complex.I * (τ : ℂ) * ((μ - ν : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (τ : ℂ) * ((μ - ν : ℝ) : ℂ) =
          Complex.I * (τ : ℂ) * (μ : ℂ) - Complex.I * (τ : ℂ) * (ν : ℂ) by push_cast; ring,
        Complex.exp_sub, hexp μ hμ, hexp ν hν,
        div_self (hexp μ hμ ▸ Complex.exp_ne_zero _)]
    have h2 : Complex.exp (Complex.I * (τ : ℂ) * ((ρ - σ : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (τ : ℂ) * ((ρ - σ : ℝ) : ℂ) =
          Complex.I * (τ : ℂ) * (ρ : ℂ) - Complex.I * (τ : ℂ) * (σ : ℂ) by push_cast; ring,
        Complex.exp_sub, hexp ρ hρ, hexp σ hσ,
        div_self (hexp ρ hρ ▸ Complex.exp_ne_zero _)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h2
    have hmR : τ * (μ - ν) = (m : ℝ) * (2 * Real.pi) := by
      push_cast at hm
      have hmC : ((τ * (μ - ν) : ℝ) : ℂ) * Complex.I =
          (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; linear_combination hm
      simpa using congrArg Complex.im hmC
    have hnR : τ * (ρ - σ) = (n : ℝ) * (2 * Real.pi) := by
      push_cast at hn
      have hnC : ((τ * (ρ - σ) : ℝ) : ℂ) * Complex.I =
          (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; linear_combination hn
      simpa using congrArg Complex.im hnC
    have hn0 : (n : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hnR
      rcases mul_eq_zero.mp hnR with hτ0 | hdiff
      · linarith
      · exact hne (sub_eq_zero.mp hdiff)
    refine ⟨(m : ℚ) / (n : ℚ), ?_⟩
    push_cast
    have hτ0 : τ ≠ 0 := hτ.ne'
    have hmul_eq : τ * ((μ - ν) * (n : ℝ)) = τ * ((ρ - σ) * (m : ℝ)) := by
      linear_combination (n : ℝ) * hmR - (m : ℝ) * hnR
    have hcross := mul_left_cancel₀ hτ0 hmul_eq
    field_simp [sub_ne_zero.mpr hne, hn0]
    linarith
  · intro hratio
    obtain ⟨θ₀, hθ₀⟩ := activeEigenvalues_nonempty_of_ne_zero hM hu
    by_cases hsing : ∀ θ ∈ S, θ = θ₀
    · refine ⟨1, (isPeriodicRealAt_iff_exp_eq hM hu one_pos).mpr
        ⟨Complex.exp (Complex.I * (1 : ℂ) * (θ₀ : ℂ)), ?_, fun θ hθ ↦ by simp [hsing θ hθ]⟩⟩
      rw [show Complex.I * (1 : ℂ) * (θ₀ : ℂ) = (θ₀ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    · push Not at hsing
      obtain ⟨θ₁, hθ₁, hne⟩ := hsing
      choose q hq using fun θ (hθ : θ ∈ S) ↦ hratio θ hθ θ₀ hθ₀ θ₁ hθ₁ θ₀ hθ₀ hne
      let D : ℕ := ∏ θ ∈ S.attach, (q θ.1 θ.2).den
      have hD_pos : 0 < D := Finset.prod_pos fun θ _ ↦ (q θ.1 θ.2).den_pos
      let τ : ℝ := 2 * Real.pi * (D : ℝ) / |θ₁ - θ₀|
      have hdiff_pos : 0 < |θ₁ - θ₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hτ_pos : 0 < τ := by dsimp [τ]; positivity
      refine ⟨τ, (isPeriodicRealAt_iff_exp_eq hM hu hτ_pos).mpr
        ⟨Complex.exp (Complex.I * (τ : ℂ) * (θ₀ : ℂ)), ?_, fun θ hθ ↦ ?_⟩⟩
      · rw [show Complex.I * (τ : ℂ) * (θ₀ : ℂ) = ((τ * θ₀ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      · let d := (q θ hθ).den
        have hd_dvd : d ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_attach S ⟨θ, hθ⟩)
        obtain ⟨k, hk⟩ := hd_dvd
        let eps : ℤ := if 0 ≤ θ₁ - θ₀ then 1 else -1
        have heps : |θ₁ - θ₀| = (eps : ℝ) * (θ₁ - θ₀) := by
          dsimp [eps]
          split_ifs with h0
          · rw [abs_of_nonneg h0]; push_cast; ring
          · rw [abs_of_neg (lt_of_not_ge h0)]; push_cast; ring
        let m : ℤ := eps * (q θ hθ).num * (k : ℤ)
        have hmul : τ * (θ - θ₀) = (m : ℝ) * (2 * Real.pi) := by
          have hqθ := hq θ hθ
          have hnum : (q θ hθ : ℝ) * (d : ℝ) = ((q θ hθ).num : ℝ) := by
            exact_mod_cast Rat.mul_den_eq_num (q θ hθ)
          have hDq : (q θ hθ : ℝ) * (D : ℝ) = ((q θ hθ).num : ℝ) * (k : ℝ) := by
            have hkR : (D : ℝ) = (d : ℝ) * (k : ℝ) := by exact_mod_cast hk
            rw [hkR, ← mul_assoc, hnum]
          have hθ_eq : θ - θ₀ = (q θ hθ : ℝ) * (θ₁ - θ₀) :=
            (div_eq_iff (sub_ne_zero.mpr hne)).mp hqθ
          dsimp [τ, m]
          rw [hθ_eq, heps]
          push_cast
          have hne_d : ((eps : ℝ) * (θ₁ - θ₀)) ≠ 0 := by rw [← heps]; exact hdiff_pos.ne'
          have hne_abs : (θ₁ - θ₀) ≠ 0 := sub_ne_zero.mpr hne
          calc (2 * Real.pi * (D : ℝ) / ((eps : ℝ) * (θ₁ - θ₀))) *
                ((q θ hθ : ℝ) * (θ₁ - θ₀))
              = 2 * Real.pi * ((q θ hθ : ℝ) * (D : ℝ)) * (eps : ℝ)⁻¹ := by
                field_simp [hne_d, hne_abs]
            _ = 2 * Real.pi * (((q θ hθ).num : ℝ) * (k : ℝ)) * (eps : ℝ) := by
                rw [hDq, show (eps : ℝ)⁻¹ = (eps : ℝ) by dsimp [eps]; split_ifs <;> norm_num]
            _ = ((eps : ℝ) * ((q θ hθ).num : ℝ) * (k : ℝ)) * (2 * Real.pi) := by ring
        have hexp_diff : Complex.exp (Complex.I * (τ : ℂ) * ((θ - θ₀ : ℝ) : ℂ)) = 1 := by
          rw [show Complex.I * (τ : ℂ) * ((θ - θ₀ : ℝ) : ℂ) =
              ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) by
                have hmulC := congrArg (Complex.ofReal : ℝ → ℂ) hmul
                push_cast at hmulC ⊢
                linear_combination Complex.I * hmulC,
            Complex.exp_int_mul_two_pi_mul_I]
        rw [show Complex.I * (τ : ℂ) * (θ : ℂ) =
            Complex.I * (τ : ℂ) * (θ₀ : ℂ) + Complex.I * (τ : ℂ) * ((θ - θ₀ : ℝ) : ℂ) by
              push_cast; ring,
          Complex.exp_add, hexp_diff, mul_one]

omit [DecidableEq V] in
/-- Every eigenvalue of an integer-entry matrix is an algebraic integer over `ℤ`. -/
theorem isIntegral_of_matrix_eq_map_int {M : Matrix V V ℝ} (M_int : Matrix V V ℤ)
    (hmap : M = M_int.map (Int.castRingHom ℝ)) {θ : ℝ} {v : V → ℝ}
    (hv0 : v ≠ 0) (hv : M *ᵥ v = θ • v) : IsIntegral ℤ θ := by
  classical
  refine ⟨M_int.charpoly, Matrix.charpoly_monic M_int, ?_⟩
  have hchar : M.charpoly = M_int.charpoly.map (Int.castRingHom ℝ) := by
    rw [hmap, Matrix.charpoly_map]
  rw [Polynomial.eval₂_eq_eval_map, show (algebraMap ℤ ℝ) = Int.castRingHom ℝ from rfl,
    ← hchar, Matrix.eval_charpoly]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, hv0, ?_⟩
  have hsmul : (Matrix.scalar V θ) *ᵥ v = θ • v := by
    ext j; simp [Matrix.scalar_apply]
  rw [Matrix.sub_mulVec, hsmul, hv, sub_self]

theorem graphMatrix_activeEigenvalues_isIntegral {G : SimpleGraph V} [DecidableRel G.Adj]
    (kind : GraphMatrixKind) (u : V → ℝ) :
    ∀ θ ∈ (graphMatrix_isHermitian G kind).activeEigenvalues (WithLp.toLp 2 u),
      IsIntegral ℤ θ := by
  intro θ hθ
  obtain ⟨v, hv, hdot⟩ := (mem_activeEigenvalues_iff_exists_eigenvector
    (graphMatrix_isHermitian G kind) u θ).mp hθ
  have hv0 : v ≠ 0 := fun h0 ↦ hdot (by rw [h0, zero_dotProduct])
  exact isIntegral_of_matrix_eq_map_int (graphMatrixInt G kind)
    (graphMatrix_eq_map_int G kind) hv0 hv

private lemma isInt_of_rat_isIntegral {q : ℚ} (hq : IsIntegral ℤ (q : ℝ)) :
    ∃ n : ℤ, (n : ℝ) = (q : ℝ) := by
  have hmin : minpoly ℚ (q : ℝ) = Polynomial.X - Polynomial.C q := by
    have hqQ : IsIntegral ℚ (q : ℝ) := hq.tower_top
    have haev : Polynomial.aeval (q : ℝ) (Polynomial.X - Polynomial.C q) = 0 := by
      simp [show algebraMap ℚ ℝ q = (q : ℝ) from rfl]
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hqQ)
      (Polynomial.monic_X_sub_C q) (minpoly.dvd ℚ (q : ℝ) haev)
      (by rw [Polynomial.natDegree_X_sub_C]; exact minpoly.natDegree_pos hqQ)).symm
  have hint_eq := minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (K := ℚ) hq
  rw [hmin] at hint_eq
  have hc0 := congrArg (fun f : ℚ[X] ↦ f.coeff 0) hint_eq
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
    zero_sub, Polynomial.coeff_map] at hc0
  refine ⟨-(minpoly ℤ (q : ℝ)).coeff 0, ?_⟩
  have hq_eq : q = ((-(minpoly ℤ (q : ℝ)).coeff 0 : ℤ) : ℚ) := by
    rw [show algebraMap ℤ ℚ ((minpoly ℤ (q : ℝ)).coeff 0) =
      (((minpoly ℤ (q : ℝ)).coeff 0 : ℤ) : ℚ) from rfl] at hc0
    push_cast; linarith
  exact_mod_cast hq_eq.symm

private lemma multiset_prod_const_map {α R : Type*} [CommMonoid R] (s : Multiset α) (c : R) :
    (s.map (fun _ ↦ c)).prod = c ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ']

private lemma quadratic_structure_of_ratio_conj {S : Finset ℝ}
    (hcard : 2 ≤ S.card) (hint : ∀ θ ∈ S, IsIntegral ℤ θ)
    (hconj : ClosedUnderAlgebraicConjugates S) (hratio : RatioCondition S) :
    (∀ θ ∈ S, ∃ n : ℤ, θ = (n : ℝ)) ∨
    (∃ (a : ℤ) (Δ : ℕ), 1 < Δ ∧ Squarefree Δ ∧
      ∀ θ ∈ S, ∃ b : ℤ, θ = ((a : ℝ) + (b : ℝ) * Real.sqrt (Δ : ℝ)) / 2) := by
  classical
  have hrat_map (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := rfl
  by_cases hrat : ∀ θ ∈ S, ∃ q : ℚ, θ = (q : ℝ)
  · left
    intro θ hθ
    obtain ⟨q, hq⟩ := hrat θ hθ
    obtain ⟨n, hn⟩ := isInt_of_rat_isIntegral (hq ▸ hint θ hθ)
    exact ⟨n, hq.trans hn.symm⟩
  · right
    obtain ⟨x₀, hx₀, x₁, hx₁, hx01⟩ := Finset.one_lt_card.mp hcard
    choose r hr using fun y (hy : y ∈ S) ↦ hratio y hy x₀ hx₀ x₁ hx₁ x₀ hx₀ hx01.symm
    let c : ℝ := x₁ - x₀
    have hc0 : c ≠ 0 := sub_ne_zero.mpr hx01.symm
    have hS_pos : (0 : ℚ) < (S.card : ℚ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hcard)
    let rbar : ℚ := (∑ y ∈ S.attach, r y.1 y.2) / (S.card : ℚ)
    let q : ∀ y, y ∈ S → ℚ := fun y hy ↦ r y hy - rbar
    have hsum_x : ∃ Ssum : ℚ, (∑ y ∈ S, y) = (Ssum : ℝ) := by
      let Ps : Finset ℚ[X] := S.image (fun θ ↦ minpoly ℚ θ)
      have hpart (p : ℚ[X]) (hp : p ∈ Ps) :
          ∃ sp : ℚ, (∑ y ∈ S with minpoly ℚ y = p, y) = (sp : ℝ) := by
        obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hp
        have hθQ : IsIntegral ℚ θ := (hint θ hθ).tower_top
        have hirr : Irreducible (minpoly ℚ θ) := minpoly.irreducible hθQ
        have hmon : (minpoly ℚ θ).Monic := minpoly.monic hθQ
        let pC : ℂ[X] := (minpoly ℚ θ).map (algebraMap ℚ ℂ)
        have hspl : pC.Splits := IsAlgClosed.splits pC
        have hmonC : pC.Monic := hmon.map _
        have hsep : pC.Separable := hirr.separable.map
        have hnodup : pC.roots.Nodup := Polynomial.nodup_roots hsep
        have heq_set : (S.filter (fun y ↦ minpoly ℚ y = minpoly ℚ θ)).image (Complex.ofReal) =
            pC.roots.toFinset := by
          ext z
          simp only [Finset.mem_image, Finset.mem_filter, Multiset.mem_toFinset,
            Polynomial.mem_roots', ne_eq, pC]
          constructor
          · rintro ⟨y, ⟨hyS, hymin⟩, rfl⟩
            refine ⟨hmonC.ne_zero, ?_⟩
            rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, ← hymin]
            exact (Polynomial.aeval_algebraMap_eq_zero_iff ℂ y (minpoly ℚ y)).mpr
              (minpoly.aeval ℚ y)
          · rintro ⟨_, hroot⟩
            have haev : Polynomial.aeval z (minpoly ℚ θ) = 0 := by
              simpa [Polynomial.aeval_def, Polynomial.eval_map] using hroot
            obtain ⟨y, hyS, rfl⟩ := hconj θ hθ z haev
            refine ⟨y, ⟨hyS, ?_⟩, rfl⟩
            have hyQ : IsIntegral ℚ y := (hint y hyS).tower_top
            have hy_root : Polynomial.aeval y (minpoly ℚ θ) = 0 :=
              (Polynomial.aeval_algebraMap_eq_zero_iff ℂ y (minpoly ℚ θ)).mp haev
            have hdvd : minpoly ℚ y ∣ minpoly ℚ θ := minpoly.dvd ℚ y hy_root
            rcases hirr.dvd_iff.mp hdvd with hu | hass
            · exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu)
                (Nat.ne_of_gt (minpoly.natDegree_pos hyQ))
            · exact Polynomial.eq_of_monic_of_associated (minpoly.monic hyQ) hmon hass.symm
        have hsumC : ((∑ y ∈ S with minpoly ℚ y = minpoly ℚ θ, y : ℝ) : ℂ) = pC.roots.sum := by
          rw [Complex.ofReal_sum]
          have hfin : (∑ z ∈ pC.roots.toFinset, z) = pC.roots.sum := by
            rw [Finset.sum_eq_multiset_sum,
              show pC.roots.toFinset.val.map (fun z ↦ z) = pC.roots.toFinset.val from
                Multiset.map_id' _,
              Multiset.toFinset_val, hnodup.dedup]
          rw [← hfin, ← heq_set, Finset.sum_image (fun a _ b _ h ↦ Complex.ofReal_inj.mp h)]
        have hnext := hspl.nextCoeff_eq_neg_sum_roots_of_monic hmonC
        refine ⟨-(minpoly ℚ θ).nextCoeff, ?_⟩
        apply Complex.ofReal_inj.mp
        rw [hsumC]
        have h' : pC.roots.sum = -pC.nextCoeff := by rw [hnext]; ring
        rw [h', Polynomial.nextCoeff_map (algebraMap ℚ ℂ).injective]
        push_cast; rfl
      choose sp hsp using hpart
      refine ⟨∑ p ∈ Ps.attach, sp p.1 p.2, ?_⟩
      have hfib : (∑ y ∈ S, y) =
          ∑ p ∈ Ps, ∑ y ∈ S with minpoly ℚ y = p, y :=
        (Finset.sum_fiberwise_of_maps_to (s := S) (t := Ps)
          (g := fun y : ℝ ↦ minpoly ℚ y) (fun y hy ↦ Finset.mem_image_of_mem _ hy)
          (fun y : ℝ ↦ y)).symm
      rw [hfib]
      conv_lhs => rw [← Finset.sum_attach Ps (fun p ↦ ∑ y ∈ S with minpoly ℚ y = p, y)]
      rw [show (∑ p ∈ Ps.attach, sp p.1 p.2 : ℚ) = ∑ p ∈ Ps.attach, sp p.1 p.2 from rfl]
      push_cast
      refine Finset.sum_congr rfl fun p _ ↦ hsp p.1 p.2
    obtain ⟨Ssum, hSsum⟩ := hsum_x
    let μ : ℚ := Ssum / (S.card : ℚ)
    have hy_eq (y : ℝ) (hy : y ∈ S) : y = (μ : ℝ) + (q y hy : ℝ) * c := by
      have hyx0 : y - x₀ = (r y hy : ℝ) * c := (div_eq_iff hc0).mp (hr y hy)
      have havg : (μ : ℝ) - x₀ = (rbar : ℝ) * c := by
        have hsum_eq : (∑ y ∈ S, (y - x₀)) = (∑ y ∈ S.attach, (r y.1 y.2 : ℝ) * c) := by
          rw [← Finset.sum_attach (f := fun y ↦ y - x₀)]
          refine Finset.sum_congr rfl fun y _ ↦ (div_eq_iff hc0).mp (hr y.1 y.2)
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, hSsum]
          at hsum_eq
        have hcardR : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS_pos.ne'
        have hdiv := congrArg (· / (S.card : ℝ)) hsum_eq
        simp only [sub_div, mul_div_cancel_left₀ _ hcardR] at hdiv
        dsimp [μ, rbar]
        push_cast
        rw [hdiv]
        ring
      have hdiff := congrArg (· - ((μ : ℝ) - x₀)) hyx0
      dsimp [q]
      push_cast
      linarith
    have hc_not_rat : ¬ ∃ qc : ℚ, c = (qc : ℝ) := by
      rintro ⟨qc, hqc⟩
      apply hrat
      intro y hy
      refine ⟨μ + q y hy * qc, ?_⟩
      have hy' := hy_eq y hy
      rw [hqc] at hy'
      push_cast at hy' ⊢
      exact hy'
    obtain ⟨α, hαS, hqα⟩ : ∃ α : ℝ, ∃ hα : α ∈ S, q α hα ≠ 0 := by
      by_contra hall
      push Not at hall
      have hx0_eq := hy_eq x₀ hx₀
      have hx1_eq := hy_eq x₁ hx₁
      rw [hall x₀ hx₀, Rat.cast_zero, zero_mul, add_zero] at hx0_eq
      rw [hall x₁ hx₁, Rat.cast_zero, zero_mul, add_zero] at hx1_eq
      exact hc0 (sub_eq_zero.mpr (hx1_eq.trans hx0_eq.symm))
    have hcZ : IsIntegral ℤ c := (hint x₁ hx₁).sub (hint x₀ hx₀)
    have hcQ : IsIntegral ℚ c := hcZ.tower_top
    let p : ℚ[X] := minpoly ℚ c
    have hirr : Irreducible p := minpoly.irreducible hcQ
    have hmon : p.Monic := minpoly.monic hcQ
    have hp_deg2 : 2 ≤ p.natDegree := by
      by_contra hlt
      have hd1 : p.natDegree = 1 := by
        have hpos : 0 < p.natDegree := minpoly.natDegree_pos hcQ
        omega
      have haev : Polynomial.aeval c p = 0 := minpoly.aeval ℚ c
      conv_lhs at haev =>
        rw [Polynomial.eq_X_add_C_of_degree_eq_one (p := p)
          (by rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hd1, Nat.cast_one]),
          hmon.leadingCoeff, Polynomial.C_1, one_mul]
      simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, hrat_map] at haev
      exact hc_not_rat ⟨-(p.coeff 0), by push_cast; linarith⟩
    let pC : ℂ[X] := p.map (algebraMap ℚ ℂ)
    have hsplC : pC.Splits := IsAlgClosed.splits pC
    have hmonC : pC.Monic := hmon.map _
    have hsepC : pC.Separable := hirr.separable.map
    have hnodupC : pC.roots.Nodup := Polynomial.nodup_roots hsepC
    have hcardC : pC.roots.card = p.natDegree := by
      rw [Polynomial.splits_iff_card_roots.mp hsplC, p.natDegree_map_eq_of_injective
        (algebraMap ℚ ℂ).injective]
    have hroot_rat_mul : ∀ z ∈ pC.roots, ∃ rz : ℚ, rz ≠ 0 ∧ z = (rz : ℂ) * (c : ℂ) := by
      intro z hz
      have hz0 : pC.eval z = 0 := Polynomial.isRoot_of_mem_roots hz
      have hz_aev : Polynomial.aeval z p = 0 := by
        simpa [pC, Polynomial.aeval_def, Polynomial.eval_map] using hz0
      let hpoly : ℚ[X] :=
        (minpoly ℚ α).comp (Polynomial.C μ + Polynomial.C (q α hαS) * Polynomial.X)
      have haev_c : Polynomial.aeval c hpoly = 0 := by
        simp only [hpoly, Polynomial.aeval_comp, map_add, map_mul, Polynomial.aeval_C,
          Polynomial.aeval_X, hrat_map, ← hy_eq α hαS]
        exact minpoly.aeval ℚ α
      have hdvd : p ∣ hpoly := minpoly.dvd ℚ c haev_c
      have hz_h : Polynomial.aeval z hpoly = 0 := by
        obtain ⟨k, hk⟩ := hdvd
        rw [hk, map_mul, hz_aev, zero_mul]
      have hz_α : Polynomial.aeval ((μ : ℂ) + (q α hαS : ℂ) * z) (minpoly ℚ α) = 0 := by
        simpa [hpoly, Polynomial.aeval_comp, map_add, map_mul, Polynomial.aeval_C,
          Polynomial.aeval_X] using hz_h
      obtain ⟨x, hxS, hx_eq⟩ := hconj α hαS _ hz_α
      have hx_real : (x : ℂ) = (μ : ℂ) + (q x hxS : ℂ) * (c : ℂ) := by
        exact_mod_cast hy_eq x hxS
      have hx_eq' : ((μ : ℂ) + (q x hxS : ℂ) * (c : ℂ)) = (μ : ℂ) + (q α hαS : ℂ) * z :=
        hx_real.symm.trans hx_eq
      have hqαC : (q α hαS : ℂ) ≠ 0 := by exact_mod_cast hqα
      have hz_val : z = ((q x hxS / q α hαS : ℚ) : ℂ) * (c : ℂ) := by
        push_cast
        apply mul_left_cancel₀ hqαC
        calc (q α hαS : ℂ) * z
            = (q x hxS : ℂ) * (c : ℂ) := by linear_combination -hx_eq'
          _ = (q α hαS : ℂ) * ((q x hxS : ℂ) / (q α hαS : ℂ) * (c : ℂ)) := by
              field_simp [hqαC]
      have hr0 : q x hxS / q α hαS ≠ 0 := by
        intro hdiv0
        rw [hdiv0, Rat.cast_zero, zero_mul] at hz_val
        rw [hz_val] at hz0
        have hp0 : p.eval 0 = 0 := by
          rw [← Polynomial.coeff_zero_eq_eval_zero]
          apply (algebraMap ℚ ℂ).injective
          rw [← Polynomial.eval₂_at_zero, ← Polynomial.eval_map, map_zero]
          exact hz0
        have hXdvd : Polynomial.X ∣ p := by
          simpa using Polynomial.dvd_iff_isRoot.mpr hp0
        rcases hirr.dvd_iff.mp hXdvd with hu | hass
        · have hdegX := Polynomial.natDegree_eq_zero_of_isUnit hu
          simp at hdegX
        · have hle := Polynomial.natDegree_le_of_dvd hass.dvd Polynomial.X_ne_zero
          simp only [Polynomial.natDegree_X] at hle
          omega
      exact ⟨q x hxS / q α hαS, hr0, hz_val⟩
    choose rroot hrroot_ne hrroot_eq using hroot_rat_mul
    let prodRat : ℚ := (pC.roots.attach.map (fun z ↦ rroot z.1 z.2)).prod
    have hprod_ne : prodRat ≠ 0 := Multiset.prod_ne_zero (by
      intro ht
      obtain ⟨z, _, hz_eq⟩ := Multiset.mem_map.mp ht
      exact hrroot_ne z.1 z.2 hz_eq)
    have hc_pow : c ^ p.natDegree =
        (((-1 : ℚ) ^ p.natDegree * p.eval 0 / prodRat : ℚ) : ℝ) := by
      have heval0 := hsplC.eval_eq_prod_roots_of_monic hmonC 0
      have hroots_prod : pC.roots.prod = (prodRat : ℂ) * (c : ℂ) ^ p.natDegree := by
        have hmap : pC.roots =
            pC.roots.attach.map (fun z ↦ ((rroot z.1 z.2 : ℂ) * (c : ℂ))) := by
          conv_lhs => rw [← Multiset.attach_map_val pC.roots]
          refine Multiset.map_congr rfl fun z _ ↦ hrroot_eq z.1 z.2
        have hprod_eq : pC.roots.prod =
            (pC.roots.attach.map (fun z ↦ (rroot z.1 z.2 : ℂ))).prod *
              (pC.roots.attach.map (fun _ ↦ (c : ℂ))).prod := by
          conv_lhs => rw [hmap]
          exact Multiset.prod_map_mul
        rw [hprod_eq, multiset_prod_const_map, Multiset.card_attach, hcardC]
        congr 1
        dsimp [prodRat]
        simp [Rat.cast_multiset_prod]
      have heval_zero_eq : (pC.roots.map (0 - ·)).prod =
          (-1 : ℂ) ^ p.natDegree * pC.roots.prod := by
        rw [show (pC.roots.map (0 - ·)) = pC.roots.map (fun z ↦ (-1 : ℂ) * id z) by
          refine Multiset.map_congr rfl fun z _ ↦ by simp only [id_eq, neg_one_mul, zero_sub],
          Multiset.prod_map_mul, multiset_prod_const_map, hcardC, Multiset.map_id]
      rw [heval_zero_eq, hroots_prod] at heval0
      have heval_rat : pC.eval 0 = ((p.eval 0 : ℚ) : ℂ) := by
        rw [show pC = p.map (algebraMap ℚ ℂ) from rfl, Polynomial.eval_map,
          Polynomial.eval₂_at_zero, ← Polynomial.coeff_zero_eq_eval_zero]
        rfl
      rw [heval_rat] at heval0
      apply Complex.ofReal_inj.mp
      push_cast
      have hprodC : (prodRat : ℂ) ≠ 0 := by exact_mod_cast hprod_ne
      apply mul_left_cancel₀ hprodC
      calc (prodRat : ℂ) * (c : ℂ) ^ p.natDegree
          = (-1 : ℂ) ^ p.natDegree * ((-1 : ℂ) ^ p.natDegree *
              ((prodRat : ℂ) * (c : ℂ) ^ p.natDegree)) := by
            rw [← mul_assoc, ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_mul]
        _ = (-1 : ℂ) ^ p.natDegree * ((p.eval 0 : ℚ) : ℂ) := by rw [← heval0]
        _ = (prodRat : ℂ) * ((-1 : ℂ) ^ p.natDegree * ((p.eval 0 : ℚ) : ℂ) / (prodRat : ℂ)) := by
            field_simp [hprodC]
    let A : ℚ := (-1 : ℚ) ^ p.natDegree * p.eval 0 / prodRat
    have hc_powA : c ^ p.natDegree = (A : ℝ) := hc_pow
    have hdeg_le_two : p.natDegree ≤ 2 := by
      have hdvd_A : p ∣ Polynomial.X ^ p.natDegree - Polynomial.C A := by
        refine minpoly.dvd ℚ c ?_
        simp [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hrat_map,
          hc_powA]
      let R_real : Finset ℝ :=
        pC.roots.toFinset.attach.image (fun z ↦ rroot z.1 (Multiset.mem_toFinset.mp z.2) * c)
      have hR_card : R_real.card = p.natDegree := by
        rw [← hcardC, ← Multiset.toFinset_card_of_nodup hnodupC,
          ← Finset.card_attach (s := pC.roots.toFinset)]
        refine Finset.card_image_of_injOn fun z₁ _ z₂ _ h_eq ↦ ?_
        apply Subtype.ext
        have hC : ((rroot z₁.1 (Multiset.mem_toFinset.mp z₁.2) * c : ℝ) : ℂ) =
            ((rroot z₂.1 (Multiset.mem_toFinset.mp z₂.2) * c : ℝ) : ℂ) :=
          congrArg Complex.ofReal h_eq
        push_cast at hC
        have hz1 := hrroot_eq z₁.1 (Multiset.mem_toFinset.mp z₁.2)
        have hz2 := hrroot_eq z₂.1 (Multiset.mem_toFinset.mp z₂.2)
        exact hz1.trans (hC.trans hz2.symm)
      have hR_pow : ∀ t ∈ R_real, t ^ p.natDegree = (A : ℝ) := by
        intro t ht
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ht
        have hzC : z.1 ∈ pC.roots := Multiset.mem_toFinset.mp z.2
        have hz0 : pC.eval z.1 = 0 := Polynomial.isRoot_of_mem_roots hzC
        have hz_real : (rroot z.1 (Multiset.mem_toFinset.mp z.2) * c : ℂ) = z.1 :=
          (hrroot_eq z.1 (Multiset.mem_toFinset.mp z.2)).symm
        have hp_evalC : Polynomial.aeval
            ((rroot z.1 (Multiset.mem_toFinset.mp z.2) * c : ℝ) : ℂ) p = 0 := by
          simpa [pC, Polynomial.aeval_def, Polynomial.eval_map, hz_real] using hz0
        have hp_eval : Polynomial.aeval (rroot z.1 (Multiset.mem_toFinset.mp z.2) * c) p = 0 :=
          (Polynomial.aeval_algebraMap_eq_zero_iff ℂ _ p).mp hp_evalC
        obtain ⟨k, hk⟩ := hdvd_A
        have hpow_eval : Polynomial.aeval (rroot z.1 (Multiset.mem_toFinset.mp z.2) * c)
            (Polynomial.X ^ p.natDegree - Polynomial.C A) = 0 := by
          rw [hk, map_mul, hp_eval, zero_mul]
        simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
          hrat_map] at hpow_eval
        exact sub_eq_zero.mp hpow_eval
      rcases Nat.even_or_odd p.natDegree with heven | hodd
      · have hsub : R_real ⊆ ({c, -c} : Finset ℝ) := by
          intro t ht
          have ht_pow := hR_pow t ht
          rw [← hc_powA] at ht_pow
          rcases heven with ⟨k, hk⟩
          rw [hk, ← two_mul, pow_mul, pow_mul] at ht_pow
          have habs : |t| ^ p.natDegree = |c| ^ p.natDegree := by
            rw [hk, ← two_mul, pow_mul, pow_mul, sq_abs, sq_abs, ht_pow]
          have habs_eq : |t| = |c| :=
            (pow_left_inj₀ (abs_nonneg t) (abs_nonneg c) (by omega)).mp habs
          rcases abs_eq_abs.mp habs_eq with h | h <;> simp [h]
        have hle2 := Finset.card_le_card hsub
        have hpair : ({c, -c} : Finset ℝ).card ≤ 2 := Finset.card_le_two
        omega
      · exfalso
        have hle1 : R_real.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ ↦ ?_
          have h12 : t₁ ^ p.natDegree = t₂ ^ p.natDegree :=
            (hR_pow t₁ ht₁).trans (hR_pow t₂ ht₂).symm
          exact hodd.strictMono_pow.injective h12
        omega
    have hp_deg : p.natDegree = 2 := by omega
    rw [hp_deg] at hc_powA
    have hA_pos : 0 < A := by
      have : (0 : ℝ) < (A : ℝ) := by rw [← hc_powA]; exact sq_pos_of_ne_zero hc0
      exact_mod_cast this
    have hmin_eq (x : ℝ) (hx : x ∈ S) (hqx : q x hx ≠ 0) :
        minpoly ℚ x = (Polynomial.X - Polynomial.C μ) ^ 2 - Polynomial.C ((q x hx) ^ 2 * A) := by
      let g : ℚ[X] := (Polynomial.X - Polynomial.C μ) ^ 2 - Polynomial.C ((q x hx) ^ 2 * A)
      have hg_mon : g.Monic := by
        dsimp [g]
        have hm1 : (Polynomial.X - Polynomial.C μ).Monic := Polynomial.monic_X_sub_C μ
        have hd2 : (Polynomial.C ((q x hx) ^ 2 * A)).degree <
            ((Polynomial.X - Polynomial.C μ) ^ 2).degree := by
          rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]
          exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
        exact (hm1.pow 2).sub_of_left hd2
      have hg_deg : g.natDegree ≤ 2 := by
        dsimp [g]
        have hd_sub : ((Polynomial.X - Polynomial.C μ) ^ 2).natDegree ≤ 2 := by
          simp [Polynomial.natDegree_pow]
        have hd_C : (Polynomial.C ((q x hx) ^ 2 * A)).natDegree = 0 := Polynomial.natDegree_C _
        exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hd_sub (by omega))
      have hx_not_rat : ¬ ∃ q' : ℚ, x = (q' : ℝ) := by
        rintro ⟨q', hq'⟩
        apply hc_not_rat
        refine ⟨(q' - μ) / q x hx, ?_⟩
        have hyx := hy_eq x hx
        have hdiff : (q' : ℝ) - (μ : ℝ) = (q x hx : ℝ) * c := by linarith [hq', hyx]
        have hqxR : (q x hx : ℝ) ≠ 0 := by exact_mod_cast hqx
        push_cast
        apply mul_left_cancel₀ hqxR
        calc (q x hx : ℝ) * c = (q' : ℝ) - (μ : ℝ) := hdiff.symm
          _ = (q x hx : ℝ) * (((q' : ℝ) - (μ : ℝ)) / (q x hx : ℝ)) := by field_simp [hqxR]
      have hxQ : IsIntegral ℚ x := (hint x hx).tower_top
      have hx_deg : 2 ≤ (minpoly ℚ x).natDegree := by
        by_contra hlt
        have hd1 : (minpoly ℚ x).natDegree = 1 := by
          have := minpoly.natDegree_pos hxQ; omega
        have haev := minpoly.aeval ℚ x
        conv_lhs at haev =>
          rw [Polynomial.eq_X_add_C_of_degree_eq_one (p := minpoly ℚ x)
            (by rw [Polynomial.degree_eq_natDegree (minpoly.monic hxQ).ne_zero, hd1, Nat.cast_one]),
            (minpoly.monic hxQ).leadingCoeff, Polynomial.C_1, one_mul]
        simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, hrat_map] at haev
        exact hx_not_rat ⟨-((minpoly ℚ x).coeff 0), by push_cast; linarith⟩
      have hg_eval : Polynomial.aeval x g = 0 := by
        simp only [g, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
          hrat_map]
        have hx_eq : x - (μ : ℝ) = (q x hx : ℝ) * c := by linarith [hy_eq x hx]
        rw [hx_eq, mul_pow, hc_powA]
        push_cast; ring
      exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxQ) hg_mon
        (minpoly.dvd ℚ x hg_eval) (le_trans hg_deg hx_deg)).symm
    have ha_ex : ∃ a : ℤ, (a : ℚ) = 2 * μ := by
      have heq := hmin_eq α hαS hqα
      have hint_eq := minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (K := ℚ) (hint α hαS)
      rw [hint_eq] at heq
      have hc1 := congrArg (fun f : ℚ[X] ↦ f.coeff 1) heq
      have hcoef_g : ((Polynomial.X - Polynomial.C μ) ^ 2 -
          Polynomial.C ((q α hαS) ^ 2 * A)).coeff 1 = -2 * μ := by
        have hexp : (Polynomial.X - Polynomial.C μ) ^ 2 - Polynomial.C ((q α hαS) ^ 2 * A) =
            Polynomial.X ^ 2 - Polynomial.C (2 * μ) * Polynomial.X +
              Polynomial.C (μ ^ 2 - (q α hαS) ^ 2 * A) := by
          simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_sub, Polynomial.C_ofNat]
          ring
        rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
        norm_num
      rw [Polynomial.coeff_map, hcoef_g] at hc1
      change (((minpoly ℤ α).coeff 1 : ℤ) : ℚ) = -2 * μ at hc1
      refine ⟨-(minpoly ℤ α).coeff 1, ?_⟩
      push_cast; linarith
    obtain ⟨a, ha⟩ := ha_ex
    have hq_sq_A_int : ∀ x (hx : x ∈ S), ∃ k : ℤ, (k : ℚ) = 4 * (q x hx) ^ 2 * A := by
      intro x hx
      by_cases hqx : q x hx = 0
      · exact ⟨0, by simp [hqx]⟩
      · have heq := hmin_eq x hx hqx
        have hint_eq := minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (K := ℚ) (hint x hx)
        rw [hint_eq] at heq
        have hc0' := congrArg (fun f : ℚ[X] ↦ f.coeff 0) heq
        have hcoef_g : ((Polynomial.X - Polynomial.C μ) ^ 2 -
            Polynomial.C ((q x hx) ^ 2 * A)).coeff 0 = μ ^ 2 - (q x hx) ^ 2 * A := by
          have hexp : (Polynomial.X - Polynomial.C μ) ^ 2 - Polynomial.C ((q x hx) ^ 2 * A) =
              Polynomial.X ^ 2 - Polynomial.C (2 * μ) * Polynomial.X +
                Polynomial.C (μ ^ 2 - (q x hx) ^ 2 * A) := by
            simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_sub, Polynomial.C_ofNat]
            ring
          rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
          norm_num
        rw [Polynomial.coeff_map, hcoef_g] at hc0'
        refine ⟨a ^ 2 - 4 * (minpoly ℤ x).coeff 0, ?_⟩
        push_cast
        have h4 : 4 * (q x hx) ^ 2 * A = (2 * μ) ^ 2 - 4 * (μ ^ 2 - (q x hx) ^ 2 * A) := by ring
        rw [h4, ← ha, ← hc0']
        simp
    let n_A : ℕ := A.num.natAbs * A.den
    have hn_A_pos : 0 < n_A :=
      mul_pos (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hA_pos.ne')) A.den_pos
    obtain ⟨Δ, s, hΔ_pos, hs_pos, hsΔ, hΔ_sq⟩ := Nat.sq_mul_squarefree_of_pos hn_A_pos
    have hA_eq : (A : ℚ) = ((s : ℚ) / (A.den : ℚ)) ^ 2 * (Δ : ℚ) := by
      have hnum : (A.num : ℚ) = (A.num.natAbs : ℚ) := by
        have : 0 ≤ A.num := Rat.num_nonneg.mpr hA_pos.le
        exact congrArg (Int.cast (R := ℚ)) (Int.natAbs_of_nonneg this).symm
      have hnA_eq : (n_A : ℚ) = (s : ℚ) ^ 2 * (Δ : ℚ) := by exact_mod_cast hsΔ.symm
      have hden0 : (A.den : ℚ) ≠ 0 := by exact_mod_cast A.den_ne_zero
      calc (A : ℚ) = (A.num : ℚ) / (A.den : ℚ) := (Rat.num_div_den A).symm
        _ = (A.num.natAbs : ℚ) / (A.den : ℚ) := by rw [hnum]
        _ = (n_A : ℚ) / (A.den : ℚ) ^ 2 := by dsimp [n_A]; push_cast; field_simp [hden0]
        _ = ((s : ℚ) / (A.den : ℚ)) ^ 2 * (Δ : ℚ) := by rw [hnA_eq]; ring
    have hΔ_gt1 : 1 < Δ := by
      by_contra hle
      have hΔ1 : Δ = 1 := by omega
      have hA_rat : (A : ℚ) = ((s : ℚ) / (A.den : ℚ)) ^ 2 := by
        simpa [hΔ1] using hA_eq
      have hc_sq : c ^ 2 = (((s : ℚ) / (A.den : ℚ) : ℚ) : ℝ) ^ 2 := by
        calc c ^ 2 = (A : ℝ) := hc_powA
          _ = (((s : ℚ) / (A.den : ℚ) : ℚ) : ℝ) ^ 2 := by exact_mod_cast hA_rat
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with hc1 | hc1
      · exact hc_not_rat ⟨(s : ℚ) / (A.den : ℚ), hc1⟩
      · exact hc_not_rat ⟨-((s : ℚ) / (A.den : ℚ)), by rw [hc1]; push_cast; ring⟩
    let eps : ℤ := if 0 ≤ c then 1 else -1
    have hc_sqrt : c = (eps : ℝ) * ((s : ℝ) / (A.den : ℝ)) * Real.sqrt (Δ : ℝ) := by
      have hc_sq : c ^ 2 = (((s : ℝ) / (A.den : ℝ)) * Real.sqrt (Δ : ℝ)) ^ 2 := by
        calc c ^ 2 = (A : ℝ) := hc_powA
          _ = (((s : ℚ) / (A.den : ℚ)) ^ 2 * (Δ : ℚ) : ℝ) := by exact_mod_cast hA_eq
          _ = (((s : ℝ) / (A.den : ℝ)) * Real.sqrt (Δ : ℝ)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
      have hrhs_nonneg : 0 ≤ ((s : ℝ) / (A.den : ℝ)) * Real.sqrt (Δ : ℝ) := by positivity
      dsimp [eps]
      split_ifs with h0
      · rw [Int.cast_one, one_mul]
        exact (sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq).resolve_right (fun heq ↦ by
          have hneg := heq ▸ h0
          have hc_eq0 : c = 0 := by linarith
          exact hc0 hc_eq0)
      · rw [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with heq | heq
        · exfalso; exact h0 (heq ▸ hrhs_nonneg)
        · rw [heq]; ring
    refine ⟨a, Δ, hΔ_gt1, hΔ_sq, fun x hx ↦ ?_⟩
    let rx : ℚ := 2 * q x hx * (eps : ℚ) * (s : ℚ) / (A.den : ℚ)
    obtain ⟨kx, hkx⟩ := hq_sq_A_int x hx
    have hrx_sq : rx ^ 2 * (Δ : ℚ) = (kx : ℚ) := by
      have heps2 : (eps : ℚ) ^ 2 = 1 := by dsimp [eps]; split_ifs <;> norm_num
      dsimp [rx]
      calc (2 * q x hx * (eps : ℚ) * (s : ℚ) / (A.den : ℚ)) ^ 2 * (Δ : ℚ)
          = 4 * (q x hx) ^ 2 * (eps : ℚ) ^ 2 * (((s : ℚ) / (A.den : ℚ)) ^ 2 * (Δ : ℚ)) := by ring
        _ = 4 * (q x hx) ^ 2 * A := by rw [heps2, mul_one, ← hA_eq]
        _ = (kx : ℚ) := hkx.symm
    have hden_eq_one : rx.den = 1 := by
      have hq_int : (rx.num : ℤ) ^ 2 * (Δ : ℤ) = kx * (rx.den : ℤ) ^ 2 := by
        have hden0 : (rx.den : ℚ) ≠ 0 := by exact_mod_cast rx.den_ne_zero
        have h1 : ((rx.num : ℚ) / (rx.den : ℚ)) ^ 2 * (Δ : ℚ) = (kx : ℚ) := by
          rwa [Rat.num_div_den]
        have h2 : ((rx.num : ℚ) ^ 2 * (Δ : ℚ)) = (kx : ℚ) * (rx.den : ℚ) ^ 2 := by
          field_simp [hden0] at h1; linarith
        exact_mod_cast h2
      have hdvdN : rx.den ^ 2 ∣ rx.num.natAbs ^ 2 * Δ := by
        have hnat : rx.num.natAbs ^ 2 * Δ = kx.natAbs * rx.den ^ 2 := by
          have := congrArg Int.natAbs hq_int
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
          exact this
        exact ⟨kx.natAbs, by linarith⟩
      have hcop : Nat.Coprime (rx.den ^ 2) (rx.num.natAbs ^ 2) :=
        rx.reduced.symm.pow 2 2
      have hdvd_Δ : rx.den ^ 2 ∣ Δ := hcop.dvd_of_dvd_mul_left hdvdN
      have hunit : IsUnit rx.den := hΔ_sq rx.den (by simpa [sq] using hdvd_Δ)
      exact Nat.eq_one_of_dvd_one hunit.dvd
    have hrx_int : (rx.num : ℚ) = rx := by
      rw [← Rat.num_div_den rx, hden_eq_one]; simp
    refine ⟨rx.num, ?_⟩
    have hμ : (μ : ℝ) = (a : ℝ) / 2 := by
      have haR : (a : ℝ) = 2 * (μ : ℝ) := by exact_mod_cast ha
      linarith
    have hqrx : (q x hx : ℝ) * c = ((rx.num : ℝ) * Real.sqrt (Δ : ℝ)) / 2 := by
      rw [show (rx.num : ℝ) = (rx : ℝ) by exact_mod_cast hrx_int, hc_sqrt]
      dsimp [rx]
      push_cast
      ring
    rw [hy_eq x hx, hμ, hqrx]
    ring

/-- **Theorem `\label{6t3}` (Integer / quadratic characterization)**:
If `|σ_u(M)| ≥ 3`, every eigenvalue in `σ_u(M)` is an algebraic integer, and `σ_u(M)` is closed
under algebraic conjugates, then `u` is periodic iff either `σ_u(M) ⊆ ℤ` or every
`λ_j ∈ σ_u(M)` has the form `(a + b_j √Δ) / 2` for integers `a, b_j, Δ` with `Δ > 1`
square-free. -/
theorem isPeriodicReal_iff_int_or_quadratic_of_isIntegral
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {u : V → ℝ}
    (hcard : 3 ≤ (hM.activeEigenvalues (WithLp.toLp 2 u)).card)
    (hint : ∀ θ ∈ hM.activeEigenvalues (WithLp.toLp 2 u), IsIntegral ℤ θ)
    (hconj : ClosedUnderAlgebraicConjugates (hM.activeEigenvalues (WithLp.toLp 2 u))) :
    IsPeriodicReal M u ↔
      (∀ θ ∈ hM.activeEigenvalues (WithLp.toLp 2 u), ∃ n : ℤ, θ = (n : ℝ)) ∨
      (∃ (a : ℤ) (Δ : ℕ), 1 < Δ ∧ Squarefree Δ ∧
        ∀ θ ∈ hM.activeEigenvalues (WithLp.toLp 2 u), ∃ b : ℤ,
          θ = ((a : ℝ) + (b : ℝ) * Real.sqrt (Δ : ℝ)) / 2) := by
  have hu : u ≠ 0 := fun h0 ↦ by
    rw [h0, WithLp.toLp_zero, hM.activeEigenvalues_zero, Finset.card_empty] at hcard
    omega
  rw [isPeriodicReal_iff_ratio_condition hM hu]
  constructor
  · intro hratio
    exact quadratic_structure_of_ratio_conj (by omega : 2 ≤ _) hint hconj hratio
  · rintro (hZ | ⟨a, Δ, hΔ, _, hform⟩) μ hμ ν hν ρ hρ σ hσ hne
    · obtain ⟨m, rfl⟩ := hZ μ hμ
      obtain ⟨n, rfl⟩ := hZ ν hν
      obtain ⟨p, rfl⟩ := hZ ρ hρ
      obtain ⟨q, rfl⟩ := hZ σ hσ
      refine ⟨((m - n : ℤ) : ℚ) / ((p - q : ℤ) : ℚ), ?_⟩
      push_cast; rfl
    · obtain ⟨b₁, rfl⟩ := hform μ hμ
      obtain ⟨b₂, rfl⟩ := hform ν hν
      obtain ⟨b₃, rfl⟩ := hform ρ hρ
      obtain ⟨b₄, rfl⟩ := hform σ hσ
      have hsq : Real.sqrt (Δ : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      have hb34 : (b₃ : ℝ) - (b₄ : ℝ) ≠ 0 := fun h0 ↦ hne (by
        have h0' : (b₃ : ℝ) = (b₄ : ℝ) := sub_eq_zero.mp h0
        rw [h0'])
      refine ⟨((b₁ - b₂ : ℤ) : ℚ) / ((b₃ - b₄ : ℤ) : ℚ), ?_⟩
      have hnum : ((a : ℝ) + (b₁ : ℝ) * Real.sqrt (Δ : ℝ)) / 2 -
          ((a : ℝ) + (b₂ : ℝ) * Real.sqrt (Δ : ℝ)) / 2 =
          ((b₁ : ℝ) - (b₂ : ℝ)) * Real.sqrt (Δ : ℝ) / 2 := by ring
      have hden : ((a : ℝ) + (b₃ : ℝ) * Real.sqrt (Δ : ℝ)) / 2 -
          ((a : ℝ) + (b₄ : ℝ) * Real.sqrt (Δ : ℝ)) / 2 =
          ((b₃ : ℝ) - (b₄ : ℝ)) * Real.sqrt (Δ : ℝ) / 2 := by ring
      rw [hnum, hden]
      push_cast
      field_simp [hsq, hb34]

/-- **Theorem `\label{6t3}` for canonical graph matrices `A, L, Q`**:
if `|σ_u(M(G))| ≥ 3` and `σ_u(M(G))` is closed under algebraic conjugates, then `u` is periodic
iff `σ_u(M(G)) ⊆ ℤ` or every `λ_j ∈ σ_u(M(G))` equals `(a + b_j √Δ) / 2` (`Δ > 1` square-free).
-/
theorem graphMatrix_isPeriodicReal_iff_int_or_quadratic
    (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind) {u : V → ℝ}
    (hcard : 3 ≤ ((graphMatrix_isHermitian G kind).activeEigenvalues (WithLp.toLp 2 u)).card)
    (hconj : ClosedUnderAlgebraicConjugates
      ((graphMatrix_isHermitian G kind).activeEigenvalues (WithLp.toLp 2 u))) :
    IsPeriodicReal (graphMatrix G kind) u ↔
      (∀ θ ∈ (graphMatrix_isHermitian G kind).activeEigenvalues (WithLp.toLp 2 u),
        ∃ n : ℤ, θ = (n : ℝ)) ∨
      (∃ (a : ℤ) (Δ : ℕ), 1 < Δ ∧ Squarefree Δ ∧
        ∀ θ ∈ (graphMatrix_isHermitian G kind).activeEigenvalues (WithLp.toLp 2 u),
          ∃ b : ℤ, θ = ((a : ℝ) + (b : ℝ) * Real.sqrt (Δ : ℝ)) / 2) :=
  isPeriodicReal_iff_int_or_quadratic_of_isIntegral (graphMatrix_isHermitian G kind) hcard
    (graphMatrix_activeEigenvalues_isIntegral kind u) hconj

/-- If four active eigenvalues of `u` have an irrational difference ratio `(μ - ν) / (ρ - σ)`,
then `u` is not periodic (and hence admits no PST to any state). -/
theorem not_isPeriodicReal_of_ratio_irrational {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u : V → ℝ} (hu : u ≠ 0)
    {μ ν ρ σ : ℝ} (hμ : μ ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    (hν : ν ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    (hρ : ρ ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    (hσ : σ ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    (hne : ρ ≠ σ) (hirr : ∀ q : ℚ, (μ - ν) / (ρ - σ) ≠ (q : ℝ)) :
    ¬ IsPeriodicReal M u := by
  intro hper
  obtain ⟨q, hq⟩ := (isPeriodicReal_iff_ratio_condition hM hu).mp hper μ hμ ν hν ρ hρ σ hσ hne
  exact hirr q hq

end Periodicity

end Papers.arxiv_2609_12725
