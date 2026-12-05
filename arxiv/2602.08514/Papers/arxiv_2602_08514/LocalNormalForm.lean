module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Karaliolios, "A note on cocycles
   in $\mathbb{T}\times SO(3)$", arXiv:2602.08514, https://arxiv.org/abs/2602.08514. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2602_08514.LocalKamTameBounds
public import Papers.arxiv_2602_08514.LocalKamStep
import PaperLib.Dynamics.Hamiltonian.TameBounds
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Data.Nat.Fib.Basic

/-!
# Local Normal Form via Fibonacci-Exponent KAM Iteration in `SU(2)`

Formalizes the local KAM convergence theory around the anti-commuting geodesic model
`su2Model x = su2AntiDiag * su2Geodesic (1 / 2) x` under `Dynamics.IsDualDC γ τ α`:

1. Zero-loss tame `C^r` bounds for `fourierTruncCoord`, `homologicalSolveTrunc`,
   `kamUpdatedPerturbation`, and `(su2Exp (B ·).1 (B ·).2 : Matrix (Fin 2) (Fin 2) ℂ) - 1`.
2. Fibonacci-exponent KAM sequence `kamSeq`, conjugation product `kamConjSeq`, and
   `contDiff_top_of_tendstoUniformly_iteratedDeriv`.
3. `localKam_exact_reducibility` and `localKam_normalForm_arbitrarily_small`: convergence of the
   KAM conjugation sequence to a smooth `1`-periodic `SU(2)` conjugacy reducing `su2Model * exp U₀`
   to `su2Model`, yielding the arbitrarily small normal form of Proposition 1.
-/

public section

namespace Papers.arxiv_2602_08514

open PaperLib
open scoped ContDiff Topology

/-! ### Section 2: Uniform Derivative Limits and Fibonacci-Exponent KAM Sequence -/

section UniformLimitsAndFib

/-- If a sequence of smooth maps `f k : ℝ → F` has uniformly convergent `j`-th iterated
derivatives for every `j : ℕ`, then its pointwise limit `x ↦ limUnder atTop (fun k ↦ f k x)` is
`C^∞`. -/
theorem contDiff_top_of_tendstoUniformly_iteratedDeriv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℕ → ℝ → F) (hf : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k))
    (hunif : ∀ j : ℕ, ∃ g : ℝ → F,
      TendstoUniformly (fun k ↦ iteratedDeriv j (f k)) g Filter.atTop) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Filter.limUnder Filter.atTop (fun k ↦ f k x)) := by
  have hfin (n : ℕ) : ∀ (h : ℕ → ℝ → F),
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (h k)) →
      (∀ j ≤ n, ∃ g : ℝ → F, TendstoUniformly (fun k ↦ iteratedDeriv j (h k)) g Filter.atTop) →
      ContDiff ℝ (n : ℕ∞) (fun x : ℝ ↦ Filter.limUnder Filter.atTop (fun k ↦ h k x)) := by
    induction n with
    | zero =>
      intro h hh hju
      obtain ⟨g₀, hg₀⟩ := hju 0 le_rfl
      have hlim : (fun x : ℝ ↦ Filter.limUnder Filter.atTop (fun k ↦ h k x)) = g₀ := by
        ext x
        exact (hg₀.tendsto_at x).limUnder_eq
      rw [hlim, Nat.cast_zero, WithTop.coe_zero, contDiff_zero]
      exact hg₀.continuous (Filter.Eventually.of_forall fun k ↦ by
        simpa only [iteratedDeriv_zero] using (hh k).continuous).frequently
    | succ n ih =>
      intro h hh hju
      let h' : ℕ → ℝ → F := fun k ↦ deriv (h k)
      have hh' : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (h' k) := fun k ↦
        (contDiff_infty_iff_deriv.mp (hh k)).2
      have hju' : ∀ j ≤ n, ∃ g : ℝ → F,
          TendstoUniformly (fun k ↦ iteratedDeriv j (h' k)) g Filter.atTop := by
        intro j hj
        obtain ⟨g, hg⟩ := hju (j + 1) (by omega)
        refine ⟨g, (tendstoUniformly_congr (Filter.Eventually.of_forall fun k ↦
          funext fun x ↦ ?_)).mp hg⟩
        simp only [h', ← iteratedDeriv_succ']
      have h_ih := ih h' hh' hju'
      obtain ⟨g₀, hg₀⟩ := hju 0 (Nat.zero_le _)
      obtain ⟨g₁, hg₁⟩ := hju 1 (by omega)
      have hg₀_eq : (fun x : ℝ ↦ Filter.limUnder Filter.atTop (fun k ↦ h k x)) = g₀ := by
        ext x; exact (hg₀.tendsto_at x).limUnder_eq
      have hg₁_eq : (fun x : ℝ ↦ Filter.limUnder Filter.atTop (fun k ↦ h' k x)) = g₁ := by
        ext x
        have ht : Filter.Tendsto (fun k ↦ h' k x) Filter.atTop (𝓝 (g₁ x)) := by
          simpa [h', iteratedDeriv_one] using hg₁.tendsto_at x
        exact ht.limUnder_eq
      have hder : ∀ x : ℝ, HasDerivAt g₀ (g₁ x) x := by
        refine hasDerivAt_of_tendstoUniformly (by simpa [iteratedDeriv_one] using hg₁)
          (Filter.Eventually.of_forall fun k x ↦
            ((hh k).differentiable (by simp) x).hasDerivAt)
          (fun x ↦ by simpa [iteratedDeriv_zero] using hg₀.tendsto_at x)
      rw [hg₀_eq]
      rw [hg₁_eq] at h_ih
      have hderiv_eq : deriv g₀ = g₁ := funext fun x ↦ (hder x).deriv
      have hdiff : Differentiable ℝ g₀ := fun x ↦ (hder x).differentiableAt
      have hc : ContDiff ℝ ((n : ℕ∞ω) + 1) g₀ :=
        contDiff_succ_iff_deriv.mpr ⟨hdiff, fun hn ↦ absurd hn (WithTop.coe_ne_top),
          hderiv_eq ▸ h_ih⟩
      simpa using hc
  exact contDiff_infty.mpr fun n ↦ hfin n f hf (fun j _ ↦ hunif j)

/-- Fibonacci exponent sequence `2 * Nat.fib (k + 3)` (`4, 6, 10, 16, 26, ...`). -/
def kamFibExp (k : ℕ) : ℕ := 2 * Nat.fib (k + 3)

theorem kamFibExp_zero : kamFibExp 0 = 4 := by
  simp only [kamFibExp]; decide

theorem kamFibExp_one : kamFibExp 1 = 6 := by
  simp only [kamFibExp]; decide

theorem kamFibExp_add_two (k : ℕ) : kamFibExp (k + 2) = kamFibExp k + kamFibExp (k + 1) := by
  simp only [kamFibExp, Nat.add_right_comm k 2 3, Nat.fib_add_two]; ring

theorem four_le_kamFibExp (k : ℕ) : 4 ≤ kamFibExp k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [kamFibExp_zero]
  | one => simp [kamFibExp_one]
  | more k ih0 _ => rw [kamFibExp_add_two]; omega

theorem kamFibExp_mono {a b : ℕ} (h : a ≤ b) : kamFibExp a ≤ kamFibExp b := by
  simpa only [kamFibExp] using Nat.mul_le_mul_left 2 (Nat.fib_mono (by omega))

theorem two_le_two_mul_kamFibExp_sub (k : ℕ) : 2 ≤ 2 * kamFibExp k - kamFibExp (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [kamFibExp_zero, kamFibExp_one]
  | one => rw [kamFibExp_add_two 0]; simp [kamFibExp_zero, kamFibExp_one]
  | more k _ _ =>
    rw [show k + 2 + 1 = (k + 1) + 2 by omega, kamFibExp_add_two (k + 1), kamFibExp_add_two k]
    have h0 := four_le_kamFibExp k
    omega

theorem kamFibExp_le_three_mul_gap (k : ℕ) :
    kamFibExp k ≤ 3 * (2 * kamFibExp k - kamFibExp (k + 1)) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [kamFibExp_zero, kamFibExp_one]
  | one => rw [kamFibExp_add_two 0]; simp [kamFibExp_zero, kamFibExp_one]
  | more k _ _ =>
    rw [show k + 2 + 1 = (k + 1) + 2 by omega, kamFibExp_add_two (k + 1), kamFibExp_add_two k]
    have hgap := two_le_two_mul_kamFibExp_sub k
    omega

theorem kamFibExp_succ_le_five_mul_diff {k : ℕ} (hk : 1 ≤ k) :
    kamFibExp (k + 1) ≤ 5 * (kamFibExp k - kamFibExp (k - 1)) := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · rw [kamFibExp_add_two 0]; simp [kamFibExp_zero, kamFibExp_one]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [show m + 2 + 1 = (m + 1) + 2 by omega, show m + 2 - 1 = m + 1 by omega,
      kamFibExp_add_two (m + 1), kamFibExp_add_two m, Nat.add_sub_cancel]
    have h2 := two_le_two_mul_kamFibExp_sub m
    omega

theorem sum_range_kamFibExp_add_six (k : ℕ) :
    (∑ j ∈ Finset.range k, kamFibExp j) + 6 = kamFibExp (k + 1) := by
  induction k with
  | zero => simp [kamFibExp_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, add_comm (kamFibExp (k + 1)) (kamFibExp k),
      ← kamFibExp_add_two]

theorem sum_range_kamFibExp_le (k : ℕ) :
    ∑ j ∈ Finset.range k, kamFibExp j ≤ 2 * kamFibExp k := by
  have h1 := sum_range_kamFibExp_add_six k
  have h2 := two_le_two_mul_kamFibExp_sub k
  omega

theorem two_mul_succ_le_kamFibExp_succ (k : ℕ) : 2 * (k + 1) ≤ kamFibExp (k + 1) := by
  induction k with
  | zero => simp [kamFibExp_one]
  | succ k ih =>
    rw [kamFibExp_add_two]
    have h4 := four_le_kamFibExp k
    omega

theorem two_pow_half_le_kamFibExp (k : ℕ) : 2 ^ (k / 2) ≤ kamFibExp k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [kamFibExp_zero]
  | one => simp [kamFibExp_one]
  | more k ih0 _ =>
    rw [kamFibExp_add_two, show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ]
    have hle : kamFibExp k ≤ kamFibExp (k + 1) := kamFibExp_mono (by omega)
    omega

theorem exists_mul_le_kamFibExp (M : ℕ) : ∃ K₀ : ℕ, ∀ k ≥ K₀, M * k ≤ kamFibExp k := by
  have hsq : ∀ n : ℕ, 4 ≤ n → n * n ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ, mul_two]
      nlinarith
  refine ⟨2 * max 4 (2 * M + 1), fun k hk ↦ ?_⟩
  have hdiv : max 4 (2 * M + 1) ≤ k / 2 := by omega
  have h4 : 4 ≤ k / 2 := (le_max_left _ _).trans hdiv
  have h2M : 2 * M + 1 ≤ k / 2 := (le_max_right _ _).trans hdiv
  have hk_le : k ≤ 2 * (k / 2) + 1 := by omega
  calc M * k ≤ M * (2 * (k / 2) + 1) := Nat.mul_le_mul_left M hk_le
    _ = 2 * M * (k / 2) + M := by ring
    _ ≤ (2 * M + 1) * (k / 2) := by nlinarith
    _ ≤ (k / 2) * (k / 2) := Nat.mul_le_mul_right _ h2M
    _ ≤ 2 ^ (k / 2) := hsq (k / 2) h4
    _ ≤ kamFibExp k := two_pow_half_le_kamFibExp k

/-- Iterated KAM perturbation sequence `U_{k+1} = kamUpdatedPerturbation α (N k) U_k`. -/
noncomputable def kamSeq (α : ℝ) (N : ℕ → ℕ) (U₀ : ℝ → ℝ × ℂ) : ℕ → (ℝ → ℝ × ℂ)
  | 0 => U₀
  | k + 1 => kamUpdatedPerturbation α (N k) (kamSeq α N U₀ k)

theorem kamSeq_zero (α : ℝ) (N : ℕ → ℕ) (U₀ : ℝ → ℝ × ℂ) : kamSeq α N U₀ 0 = U₀ := by
  simp [kamSeq]

@[simp, grind =]
theorem kamSeq_succ (α : ℝ) (N : ℕ → ℕ) (U₀ : ℝ → ℝ × ℂ) (k : ℕ) :
    kamSeq α N U₀ (k + 1) = kamUpdatedPerturbation α (N k) (kamSeq α N U₀ k) := by
  simp [kamSeq]

/-- Cumulative `SU(2)` conjugation product along the KAM iteration. -/
noncomputable def kamConjSeq (α : ℝ) (N : ℕ → ℕ) (U₀ : ℝ → ℝ × ℂ) : ℕ → (ℝ → TauCeti.SU2)
  | 0 => fun _ ↦ 1
  | k + 1 => fun x ↦
      let B := homologicalSolveTrunc α (N k) (kamSeq α N U₀ k)
      Dynamics.su2Exp (B x).1 (B x).2 * kamConjSeq α N U₀ k x

theorem kamConjSeq_zero (α : ℝ) (N : ℕ → ℕ) (U₀ : ℝ → ℝ × ℂ) :
    kamConjSeq α N U₀ 0 = fun _ ↦ 1 := by
  simp [kamConjSeq]

@[simp, grind =]
theorem kamConjSeq_succ (α : ℝ) (N : ℕ → ℕ) (U₀ : ℝ → ℝ × ℂ) (k : ℕ) (x : ℝ) :
    kamConjSeq α N U₀ (k + 1) x =
      Dynamics.su2Exp (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k) x).1
        (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k) x).2 *
      kamConjSeq α N U₀ k x := by
  simp [kamConjSeq]

/-- Regularity and `1`-periodicity propagation along `kamSeq` and `kamConjSeq`. -/
theorem kamSeq_regularity (α : ℝ) (N : ℕ → ℕ) {U₀ : ℝ → ℝ × ℂ}
    (hU₀_sb : Dynamics.IsSmoothBounded U₀) (hU₀_per : Function.Periodic U₀ 1)
    {k : ℕ}
    (hU0 : ∀ j < k, Dynamics.cNorm 0 (kamSeq α N U₀ j) ≤ 1 / 16)
    (hB0 : ∀ j < k, Dynamics.cNorm 0 (homologicalSolveTrunc α (N j) (kamSeq α N U₀ j)) ≤ 1 / 16) :
    Dynamics.IsSmoothBounded (kamSeq α N U₀ k) ∧
      Function.Periodic (kamSeq α N U₀ k) 1 ∧
      Dynamics.IsSmoothPeriodicSU2 1 (kamConjSeq α N U₀ k) := by
  induction k with
  | zero =>
    simpa only [kamSeq_zero, kamConjSeq_zero] using
      ⟨hU₀_sb, hU₀_per, Dynamics.isSmoothPeriodicSU2_one 1⟩
  | succ k ih =>
    obtain ⟨hUk_sb, hUk_per, hΦk⟩ := ih
      (fun j hj ↦ hU0 j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hB0 j (Nat.lt_succ_of_lt hj))
    have hUk0 : Dynamics.cNorm 0 (kamSeq α N U₀ k) ≤ 1 / 16 := hU0 k (Nat.lt_succ_self k)
    have hBk0 : Dynamics.cNorm 0 (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k)) ≤ 1 / 16 :=
      hB0 k (Nat.lt_succ_self k)
    have hBk_sb := isSmoothBounded_homologicalSolveTrunc α (N k) (kamSeq α N U₀ k)
    have hBk_per := periodic_homologicalSolveTrunc α (N k) (kamSeq α N U₀ k)
    have hStep_sm : Dynamics.IsSmoothPeriodicSU2 1 (fun x ↦
        Dynamics.su2Exp (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k) x).1
          (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k) x).2) := by
      open scoped Matrix.Norms.L2Operator in
      rw [Dynamics.isSmoothPeriodicSU2_iff]
      refine ⟨?_, fun x ↦ by dsimp only; rw [hBk_per x]⟩
      let _instAlg : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
        Matrix.l2OpNormedAlgebraReal (n := Fin 2) (𝕜 := ℂ)
      exact Dynamics.contDiff_coe_su2Exp.comp hBk_sb.1
    rw [kamSeq_succ]
    refine ⟨isSmoothBounded_kamUpdatedPerturbation hUk_sb hUk0 hBk0,
      periodic_kamUpdatedPerturbation α (N k) hUk_per, ?_⟩
    have hfun : kamConjSeq α N U₀ (k + 1) = fun x ↦
        Dynamics.su2Exp (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k) x).1
          (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k) x).2 *
        kamConjSeq α N U₀ k x := funext (kamConjSeq_succ α N U₀ k)
    rw [hfun]
    exact hStep_sm.mul hΦk

/-- Exact conjugation identity for `kamConjSeq` and `kamSeq`. -/
theorem conjugateCocycle_kamConjSeq {γ τ α : ℝ} (hdual : Dynamics.IsDualDC γ τ α)
    (N : ℕ → ℕ) {U₀ : ℝ → ℝ × ℂ}
    (hU₀_sb : Dynamics.IsSmoothBounded U₀) (hU₀_per : Function.Periodic U₀ 1)
    {k : ℕ}
    (hU0 : ∀ j < k, Dynamics.cNorm 0 (kamSeq α N U₀ j) ≤ 1 / 16)
    (hB0 : ∀ j < k, Dynamics.cNorm 0 (homologicalSolveTrunc α (N j) (kamSeq α N U₀ j)) ≤ 1 / 16)
    (x : ℝ) :
    Dynamics.conjugateCocycle α (kamConjSeq α N U₀ k)
        (fun y ↦ su2Model y * Dynamics.su2Exp (U₀ y).1 (U₀ y).2) x =
      su2Model x * Dynamics.su2Exp (kamSeq α N U₀ k x).1 (kamSeq α N U₀ k x).2 := by
  induction k generalizing x with
  | zero => simp [kamConjSeq_zero, kamSeq_zero]
  | succ k ih =>
    have hU0' : ∀ j < k, Dynamics.cNorm 0 (kamSeq α N U₀ j) ≤ 1 / 16 :=
      fun j hj ↦ hU0 j (Nat.lt_succ_of_lt hj)
    have hB0' : ∀ j < k,
        Dynamics.cNorm 0 (homologicalSolveTrunc α (N j) (kamSeq α N U₀ j)) ≤ 1 / 16 :=
      fun j hj ↦ hB0 j (Nat.lt_succ_of_lt hj)
    obtain ⟨hUk_sb, _, _⟩ := kamSeq_regularity α N hU₀_sb hU₀_per hU0' hB0'
    have hcon : Dynamics.conjugateCocycle α (kamConjSeq α N U₀ k)
        (fun z ↦ su2Model z * Dynamics.su2Exp (U₀ z).1 (U₀ z).2) =
        fun y ↦ su2Model y * Dynamics.su2Exp (kamSeq α N U₀ k y).1 (kamSeq α N U₀ k y).2 :=
      funext fun y ↦ ih hU0' hB0' y
    have hstep := localKamStep_conjugate_eq hdual (N := N k) hUk_sb
      (hU0 k (Nat.lt_succ_self k)) (hB0 k (Nat.lt_succ_self k)) x
    have hcomp := congrFun (Dynamics.conjugateCocycle_comp α
      (fun y ↦ Dynamics.su2Exp (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k) y).1
        (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k) y).2)
      (kamConjSeq α N U₀ k) (fun z ↦ su2Model z * Dynamics.su2Exp (U₀ z).1 (U₀ z).2)) x
    have hfun : kamConjSeq α N U₀ (k + 1) = fun y ↦
        Dynamics.su2Exp (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k) y).1
          (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k) y).2 *
        kamConjSeq α N U₀ k y := funext (kamConjSeq_succ α N U₀ k)
    rw [hfun, ← hcomp, hcon, kamSeq_succ]
    exact hstep

end UniformLimitsAndFib

/-! ### Section 3: KAM Convergence and Local Normal Form (Proposition 1) -/

section KAMConvergence

private lemma isSmoothBounded_of_contDiff_periodic_one
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hsm : ContDiff ℝ (⊤ : ℕ∞) f) (hper : Function.Periodic f 1) :
    Dynamics.IsSmoothBounded f := by
  refine ⟨hsm, fun j ↦ ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hsm.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  have hper_j : Function.Periodic (iteratedDeriv j f) 1 := hper.iteratedDeriv j
  have hx : x = Int.fract x + (⌊x⌋ : ℤ) • (1 : ℝ) := by
    rw [zsmul_eq_mul, mul_one, Int.fract]; ring
  have hnorm : ‖iteratedFDeriv ℝ j f x‖ = ‖iteratedFDeriv ℝ j f (Int.fract x)‖ := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    congr 1; rw [hx]
    simpa [zsmul_eq_mul] using hper_j.zsmul ⌊x⌋ (Int.fract x)
  rw [hnorm]
  exact hM (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

private lemma tendstoUniformly_of_summable_cNorm_diff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (M : ℕ → ℝ → F) (hM_sb : ∀ k, Dynamics.IsSmoothBounded (M k))
    (hDiff_summ : ∀ j : ℕ, Summable (fun k ↦ Dynamics.cNorm j (fun x ↦ M (k + 1) x - M k x))) :
    ∀ j : ℕ, ∃ g : ℝ → F,
      TendstoUniformly (fun k ↦ iteratedDeriv j (M k)) g Filter.atTop := by
  intro j
  let d : ℕ → ℝ → F := fun k x ↦ iteratedDeriv j (fun y ↦ M (k + 1) y - M k y) x
  have hbd (k : ℕ) (x : ℝ) : ‖d k x‖ ≤ Dynamics.cNorm j (fun y ↦ M (k + 1) y - M k y) := by
    rw [show d k x = iteratedDeriv j (fun y ↦ M (k + 1) y - M k y) x from rfl,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact Dynamics.norm_iteratedFDeriv_le_cNorm le_rfl ((hM_sb (k + 1)).sub (hM_sb k) |>.2 j) x
  have htsum := tendstoUniformly_tsum_nat (hDiff_summ j) hbd
  have hd_eq (k : ℕ) (x : ℝ) :
      d k x = iteratedDeriv j (M (k + 1)) x - iteratedDeriv j (M k) x := by
    change iteratedDeriv j (M (k + 1) - M k) x = _
    exact iteratedDeriv_sub ((hM_sb (k + 1)).1.contDiffAt.of_le (by simp))
      ((hM_sb k).1.contDiffAt.of_le (by simp))
  have hpart (n : ℕ) (x : ℝ) :
      iteratedDeriv j (M n) x = iteratedDeriv j (M 0) x + ∑ k ∈ Finset.range n, d k x := by
    have hsum : ∑ k ∈ Finset.range n, d k x =
        iteratedDeriv j (M n) x - iteratedDeriv j (M 0) x := by
      rw [Finset.sum_congr rfl fun k _ ↦ hd_eq k x,
        Finset.sum_range_sub (fun k ↦ iteratedDeriv j (M k) x) n]
    rw [hsum]; abel
  refine ⟨fun x ↦ iteratedDeriv j (M 0) x + ∑' k : ℕ, d k x, ?_⟩
  rw [Metric.tendstoUniformly_iff] at htsum ⊢
  intro ε hε
  filter_upwards [htsum ε hε] with n hn x
  rw [hpart n x, dist_add_left]
  exact hn x

private lemma inv_nat_le_one_div_sixteen {K : ℕ} (hK : 16 ≤ K) : (K : ℝ)⁻¹ ≤ 1 / 16 :=
  (inv_anti₀ (by norm_num : (0 : ℝ) < 16) (by exact_mod_cast hK)).trans_eq (by norm_num)

private lemma three_le_natPow_fib {K : ℕ} (hK : 16 ≤ K) (k : ℕ) : 3 ≤ K ^ kamFibExp k := by
  have h4 := four_le_kamFibExp k
  exact (by omega : 3 ≤ 16 ^ 1).trans
    ((Nat.pow_le_pow_left hK 1).trans (Nat.pow_le_pow_right (by omega) (by omega)))

private lemma two_mul_pow_fib_add_three_pow_le {K : ℕ} (hK : 16 ≤ K) (k e : ℕ) :
    (2 * ((K ^ kamFibExp k : ℕ) : ℝ) + 3) ^ e ≤ 3 ^ e * (K : ℝ) ^ (e * kamFibExp k) := by
  have h3 : (3 : ℝ) ≤ ((K ^ kamFibExp k : ℕ) : ℝ) := by exact_mod_cast three_le_natPow_fib hK k
  calc (2 * ((K ^ kamFibExp k : ℕ) : ℝ) + 3) ^ e
      ≤ (3 * ((K ^ kamFibExp k : ℕ) : ℝ)) ^ e := pow_le_pow_left₀ (by positivity) (by linarith) e
    _ = 3 ^ e * (K : ℝ) ^ (e * kamFibExp k) := by
        rw [mul_pow, Nat.cast_pow, ← pow_mul, mul_comm (kamFibExp k) e]

private lemma inv_pow_mul_natCast_pow_eq {K : ℕ} (hK : 0 < K) {a b : ℕ} (hba : b ≤ a) :
    ((K : ℝ)⁻¹) ^ a * (K : ℝ) ^ b = ((K : ℝ)⁻¹) ^ (a - b) := by
  have hKr : (K : ℝ)⁻¹ * (K : ℝ) = 1 := inv_mul_cancel₀ (by exact_mod_cast hK.ne')
  conv_lhs =>
    rw [show a = b + (a - b) by omega, pow_add, mul_assoc, mul_comm ((K : ℝ)⁻¹ ^ (a - b)),
      ← mul_assoc, ← mul_pow, hKr, one_pow, one_mul]

private lemma natCast_mul_inv_pow_eq {K : ℕ} (hK : 0 < K) {a b : ℕ} (hab : a + 1 ≤ b) :
    (K : ℝ) * (K : ℝ) ^ a * ((K : ℝ)⁻¹) ^ b = ((K : ℝ)⁻¹) ^ (b - a - 1) := by
  have hKr : (K : ℝ) * (K : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hK.ne')
  conv_lhs => rw [show b = 1 + a + (b - a - 1) by omega, pow_add, pow_add, pow_one]
  calc (K : ℝ) * (K : ℝ) ^ a * ((K : ℝ)⁻¹ * (K : ℝ)⁻¹ ^ a * (K : ℝ)⁻¹ ^ (b - a - 1))
      = ((K : ℝ) * (K : ℝ)⁻¹) * ((K : ℝ) * (K : ℝ)⁻¹) ^ a * (K : ℝ)⁻¹ ^ (b - a - 1) := by
          rw [mul_pow]; ring
    _ = (K : ℝ)⁻¹ ^ (b - a - 1) := by rw [hKr, one_pow, one_mul, one_mul]

private lemma natCast_mul_inv_pow_zero_eq {K : ℕ} (hK : 0 < K) {b : ℕ} (hb : 1 ≤ b) :
    (K : ℝ) * ((K : ℝ)⁻¹) ^ b = ((K : ℝ)⁻¹) ^ (b - 1) := by
  have hKr : (K : ℝ) * (K : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hK.ne')
  conv_lhs => rw [show b = 1 + (b - 1) by omega, pow_add, pow_one, ← mul_assoc, hKr, one_mul]

private lemma kamSeq_phase1_b0_exp {m g : ℕ} (hm : 3 ≤ m) (hg : 4 ≤ g) :
    m * g + 1 ≤ 9 * m * g ∧ 9 * m * g - m * g - 1 = 8 * m * g - 1 := by
  set A := m * g
  have hA : 1 ≤ A := Nat.mul_pos (by omega) (by omega)
  have h9 : 9 * m * g = 9 * A := by ring
  have h8 : 8 * m * g = 8 * A := by ring
  rw [h9, h8]; exact ⟨by omega, by omega⟩

private lemma kamSeq_phase1_tail_exp {m d g0 g1 : ℕ} (hm : 3 ≤ m) (hd : d = 108 * m)
    (hg0 : 4 ≤ g0) (h9g : 9 * m * g1 ≤ 15 * m * g0) :
    4 * m * g0 ≤ (d - 1) * g0 ∧ 1 ≤ (104 * m - 1) * g0 ∧
      9 * m * g1 ≤ (104 * m - 1) * g0 - 1 ∧
      (d - 1) * g0 - 4 * m * g0 = (104 * m - 1) * g0 := by
  have h1 : 4 * m ≤ d - 1 := by omega
  have h2 : 1 ≤ 104 * m - 1 := by omega
  have h3 : 16 * m ≤ 104 * m - 1 := by omega
  have h15 : 15 * m * g0 + 1 ≤ (104 * m - 1) * g0 := by nlinarith
  exact ⟨Nat.mul_le_mul_right _ h1, Nat.mul_pos h2 (by omega), by omega, by
    rw [← Nat.sub_mul, show d - 1 - 4 * m = 104 * m - 1 by omega]⟩

private lemma kamSeq_phase1_quad_exp {m g0 g1 : ℕ} (hm : 3 ≤ m) (hg0 : 4 ≤ g0)
    (h9g : 9 * m * g1 ≤ 15 * m * g0) :
    1 ≤ 16 * m * g0 ∧ 9 * m * g1 ≤ 16 * m * g0 - 1 := by
  have h1 : 1 ≤ 16 * m * g0 := by nlinarith
  have h15 : 15 * m * g0 + 1 ≤ 16 * m * g0 := by nlinarith
  exact ⟨h1, by omega⟩

private lemma kamSeq_phase1_bounds
    {γ τ α C_B0 C_tail C_quad C_tame : ℝ} {K m d : ℕ}
    (hdual : Dynamics.IsDualDC γ τ α) (hm : 3 ≤ m) (hd : d = 108 * m)
    (hB0_bd : ∀ (N : ℕ) (U : ℝ → ℝ × ℂ), Dynamics.IsDualDC γ τ α →
      Dynamics.IsSmoothBounded U → Function.Periodic U 1 →
      Dynamics.cNorm 0 (homologicalSolveTrunc α N U) ≤
        C_B0 * (1 + γ) * (2 * (N : ℝ) + 3) ^ m * Dynamics.cNorm 0 U)
    (hquad_bd : ∀ (N : ℕ) (U : ℝ → ℝ × ℂ), Dynamics.IsDualDC γ τ α →
      Dynamics.IsSmoothBounded U → Function.Periodic U 1 → 1 ≤ N →
      Dynamics.cNorm 0 U ≤ 1 / 16 → Dynamics.cNorm 0 (homologicalSolveTrunc α N U) ≤ 1 / 16 →
      Dynamics.cNorm 0 (kamUpdatedPerturbation α N U) ≤
        C_tail * ((N : ℝ) ^ (-((d : ℝ) - 1))) * Dynamics.cNorm d U +
        C_quad * ((1 + γ) * (2 * (N : ℝ) + 3) ^ m * Dynamics.cNorm 0 U) ^ 2)
    (htame_bd : ∀ (N : ℕ) (U : ℝ → ℝ × ℂ), Dynamics.IsDualDC γ τ α →
      Dynamics.IsSmoothBounded U → Function.Periodic U 1 →
      Dynamics.cNorm 0 U ≤ 1 / 16 → Dynamics.cNorm 0 (homologicalSolveTrunc α N U) ≤ 1 / 16 →
      Dynamics.cNorm d (kamUpdatedPerturbation α N U) ≤
        C_tame * (1 + γ) * (2 * (N : ℝ) + 3) ^ (m + 1) * Dynamics.cNorm d U)
    (hK16 : 16 ≤ K)
    (hK_B0 : C_B0 * (1 + γ) * 3 ^ m ≤ (K : ℝ))
    (hK_tame : C_tame * (1 + γ) * 3 ^ (m + 1) ≤ (K : ℝ))
    (hK_tail : 2 * C_tail ≤ (K : ℝ))
    (hK_quad : 2 * C_quad * (1 + γ) ^ 2 * 3 ^ (2 * m) ≤ (K : ℝ))
    (hC_B0 : 0 < C_B0) (hC_quad : 0 < C_quad) (hC_tame : 0 < C_tame)
    {U₀ : ℝ → ℝ × ℂ} (hU₀_sb : Dynamics.IsSmoothBounded U₀) (hU₀_per : Function.Periodic U₀ 1)
    (hU₀_small : Dynamics.cNorm d U₀ < ((K : ℝ)⁻¹) ^ (9 * m * kamFibExp 0)) :
    let r : ℝ := (K : ℝ)⁻¹
    let N : ℕ → ℕ := fun k ↦ K ^ kamFibExp k
    ∀ k : ℕ, Dynamics.IsSmoothBounded (kamSeq α N U₀ k) ∧
      Function.Periodic (kamSeq α N U₀ k) 1 ∧
      Dynamics.cNorm 0 (kamSeq α N U₀ k) ≤ r ^ (9 * m * kamFibExp k) ∧
      Dynamics.cNorm 0 (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k)) ≤
        r ^ (8 * m * kamFibExp k - 1) ∧
      Dynamics.cNorm d (kamSeq α N U₀ k) ≤
        (K : ℝ) ^ (2 * m * ∑ j ∈ Finset.range k, kamFibExp j) := by
  intro r N
  obtain ⟨hγ, _, _⟩ := Dynamics.isDiophantineDC_iff.mp (Dynamics.isDualDC_iff.mp hdual).1
  have hK_pos : 0 < K := by omega
  have hr_pos : 0 < r := inv_pos.mpr (by exact_mod_cast hK_pos)
  have hr_le : r ≤ 1 / 16 := inv_nat_le_one_div_sixteen hK16
  have hr_le1 : r ≤ 1 := hr_le.trans (by norm_num)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hB0_step (k : ℕ) {U : ℝ → ℝ × ℂ} (hUsb : Dynamics.IsSmoothBounded U)
      (hUper : Function.Periodic U 1) (hU0 : Dynamics.cNorm 0 U ≤ r ^ (9 * m * kamFibExp k)) :
      Dynamics.cNorm 0 (homologicalSolveTrunc α (N k) U) ≤ r ^ (8 * m * kamFibExp k - 1) := by
    obtain ⟨hab, hsub⟩ := kamSeq_phase1_b0_exp hm (four_le_kamFibExp k)
    have hnonneg : 0 ≤ C_B0 * (1 + γ) := mul_nonneg hC_B0.le (by linarith)
    calc Dynamics.cNorm 0 (homologicalSolveTrunc α (N k) U)
        ≤ C_B0 * (1 + γ) * (2 * (N k : ℝ) + 3) ^ m * Dynamics.cNorm 0 U :=
          hB0_bd (N k) U hdual hUsb hUper
      _ ≤ C_B0 * (1 + γ) * (3 ^ m * (K : ℝ) ^ (m * kamFibExp k)) * r ^ (9 * m * kamFibExp k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (two_mul_pow_fib_add_three_pow_le hK16 k m) hnonneg)
            hU0 (Dynamics.cNorm_nonneg 0 U) (mul_nonneg hnonneg (by positivity))
      _ = (C_B0 * (1 + γ) * 3 ^ m) * (K : ℝ) ^ (m * kamFibExp k) * r ^ (9 * m * kamFibExp k) := by
          ring
      _ ≤ (K : ℝ) * (K : ℝ) ^ (m * kamFibExp k) * r ^ (9 * m * kamFibExp k) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK_B0 (by positivity)) (by positivity)
      _ = r ^ (8 * m * kamFibExp k - 1) := by rw [natCast_mul_inv_pow_eq hK_pos hab, hsub]
  have hmain : ∀ k : ℕ, Dynamics.IsSmoothBounded (kamSeq α N U₀ k) ∧
      Function.Periodic (kamSeq α N U₀ k) 1 ∧
      Dynamics.cNorm 0 (kamSeq α N U₀ k) ≤ r ^ (9 * m * kamFibExp k) ∧
      Dynamics.cNorm d (kamSeq α N U₀ k) ≤
        (K : ℝ) ^ (2 * m * ∑ j ∈ Finset.range k, kamFibExp j) := by
    intro k
    induction k with
    | zero =>
      simpa only [kamSeq_zero, Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero] using
        ⟨hU₀_sb, hU₀_per, (Dynamics.cNorm_mono (Nat.zero_le d) U₀).trans hU₀_small.le,
          hU₀_small.le.trans (pow_le_one₀ hr_pos.le hr_le1)⟩
    | succ k ih =>
      obtain ⟨hUk_sb, hUk_per, hUk0, hUkd⟩ := ih
      have h4 := four_le_kamFibExp k
      have h9ge1 : 1 ≤ 9 * m * kamFibExp k := Nat.mul_pos (by omega) (by omega)
      have h8ge2 : 2 ≤ 8 * m * kamFibExp k := by nlinarith
      have hUk0_16 : Dynamics.cNorm 0 (kamSeq α N U₀ k) ≤ 1 / 16 :=
        hUk0.trans ((pow_le_pow_of_le_one (m := 1) hr_pos.le hr_le1 h9ge1).trans
          (by simpa using hr_le))
      have hBk0 := hB0_step k hUk_sb hUk_per hUk0
      have hBk0_16 : Dynamics.cNorm 0 (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k)) ≤ 1 / 16 :=
        hBk0.trans ((pow_le_pow_of_le_one (m := 1) hr_pos.le hr_le1 (by omega)).trans
          (by simpa using hr_le))
      have hUk1_sb : Dynamics.IsSmoothBounded (kamSeq α N U₀ (k + 1)) := by
        rw [kamSeq_succ]; exact isSmoothBounded_kamUpdatedPerturbation hUk_sb hUk0_16 hBk0_16
      have hUk1_per : Function.Periodic (kamSeq α N U₀ (k + 1)) 1 := by
        rw [kamSeq_succ]; exact periodic_kamUpdatedPerturbation α (N k) hUk_per
      have hN1 : 1 ≤ N k := (by omega : 1 ≤ 3).trans (three_le_natPow_fib hK16 k)
      have hd_bd : Dynamics.cNorm d (kamSeq α N U₀ (k + 1)) ≤
          (K : ℝ) ^ (2 * m * ∑ j ∈ Finset.range (k + 1), kamFibExp j) := by
        have htame := htame_bd (N k) (kamSeq α N U₀ k) hdual hUk_sb hUk_per hUk0_16 hBk0_16
        have hexp : 1 + (m + 1) * kamFibExp k + 2 * m * ∑ j ∈ Finset.range k, kamFibExp j ≤
            2 * m * ∑ j ∈ Finset.range (k + 1), kamFibExp j := by
          rw [Finset.sum_range_succ, Nat.mul_add (2 * m)]; nlinarith
        have hnonneg : 0 ≤ C_tame * (1 + γ) := mul_nonneg hC_tame.le (by linarith)
        rw [kamSeq_succ]
        calc Dynamics.cNorm d (kamUpdatedPerturbation α (N k) (kamSeq α N U₀ k))
            ≤ C_tame * (1 + γ) * (2 * (N k : ℝ) + 3) ^ (m + 1) *
                Dynamics.cNorm d (kamSeq α N U₀ k) := htame
          _ ≤ (C_tame * (1 + γ) * 3 ^ (m + 1)) * (K : ℝ) ^ ((m + 1) * kamFibExp k) *
                (K : ℝ) ^ (2 * m * ∑ j ∈ Finset.range k, kamFibExp j) := by
              have h1 := mul_le_mul_of_nonneg_left
                (two_mul_pow_fib_add_three_pow_le hK16 k (m + 1)) hnonneg
              exact (mul_le_mul h1 hUkd (Dynamics.cNorm_nonneg d _)
                (mul_nonneg hnonneg (by positivity))).trans_eq (by ring)
          _ ≤ (K : ℝ) * (K : ℝ) ^ ((m + 1) * kamFibExp k) *
                (K : ℝ) ^ (2 * m * ∑ j ∈ Finset.range k, kamFibExp j) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_tame (by positivity))
                (by positivity)
          _ = (K : ℝ) ^
                (1 + (m + 1) * kamFibExp k + 2 * m * ∑ j ∈ Finset.range k, kamFibExp j) := by
              rw [pow_add, pow_add, pow_one]
          _ ≤ (K : ℝ) ^ (2 * m * ∑ j ∈ Finset.range (k + 1), kamFibExp j) :=
              pow_le_pow_right₀ hK_ge1 hexp
      have h0_bd : Dynamics.cNorm 0 (kamSeq α N U₀ (k + 1)) ≤ r ^ (9 * m * kamFibExp (k + 1)) := by
        have hq := hquad_bd (N k) (kamSeq α N U₀ k) hdual hUk_sb hUk_per hN1 hUk0_16 hBk0_16
        have hsum_g := sum_range_kamFibExp_le k
        have hgap := kamFibExp_le_three_mul_gap k
        have h2g := two_le_two_mul_kamFibExp_sub k
        have h9g : 9 * m * kamFibExp (k + 1) ≤ 15 * m * kamFibExp k := by
          have : 3 * kamFibExp (k + 1) ≤ 5 * kamFibExp k := by omega
          nlinarith
        have hUkd' : Dynamics.cNorm d (kamSeq α N U₀ k) ≤ (K : ℝ) ^ (4 * m * kamFibExp k) :=
          hUkd.trans (pow_le_pow_right₀ hK_ge1 (by nlinarith))
        have hrpow_eq : (N k : ℝ) ^ (-((d : ℝ) - 1)) = r ^ ((d - 1) * kamFibExp k) := by
          have heq : -((d : ℝ) - 1) = -(((d - 1 : ℕ) : ℝ)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          rw [heq, Real.rpow_neg (by positivity), Real.rpow_natCast]
          simp only [N, r, Nat.cast_pow, ← pow_mul, inv_pow, mul_comm (kamFibExp k) (d - 1)]
        have htail : C_tail * ((N k : ℝ) ^ (-((d : ℝ) - 1))) * Dynamics.cNorm d (kamSeq α N U₀ k) ≤
            (1 / 2 : ℝ) * r ^ (9 * m * kamFibExp (k + 1)) := by
          obtain ⟨hba, h104ge, hexp, hsub⟩ := kamSeq_phase1_tail_exp hm hd h4 h9g
          have hK_cancel := (inv_pow_mul_natCast_pow_eq hK_pos hba).trans (congrArg (r ^ ·) hsub)
          calc C_tail * ((N k : ℝ) ^ (-((d : ℝ) - 1))) * Dynamics.cNorm d (kamSeq α N U₀ k)
              ≤ ((1 / 2 : ℝ) * (K : ℝ)) * r ^ ((d - 1) * kamFibExp k) *
                  (K : ℝ) ^ (4 * m * kamFibExp k) := by
                rw [hrpow_eq]
                exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hUkd'
                  (Dynamics.cNorm_nonneg d _) (by positivity)
            _ = (1 / 2 : ℝ) * ((K : ℝ) * r ^ ((104 * m - 1) * kamFibExp k)) := by
                rw [mul_assoc ((1 / 2 : ℝ) * (K : ℝ)), hK_cancel]; ring
            _ = (1 / 2 : ℝ) * r ^ ((104 * m - 1) * kamFibExp k - 1) := by
                rw [natCast_mul_inv_pow_zero_eq hK_pos h104ge]
            _ ≤ (1 / 2 : ℝ) * r ^ (9 * m * kamFibExp (k + 1)) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr_pos.le hr_le1 hexp) (by norm_num)
        have hquad_term : C_quad * ((1 + γ) * (2 * (N k : ℝ) + 3) ^ m *
              Dynamics.cNorm 0 (kamSeq α N U₀ k)) ^ 2 ≤
            (1 / 2 : ℝ) * r ^ (9 * m * kamFibExp (k + 1)) := by
          have hKr : (K : ℝ) * r = 1 := mul_inv_cancel₀ (by exact_mod_cast hK_pos.ne')
          have hKr_pow : (K : ℝ) ^ (m * kamFibExp k) * r ^ (m * kamFibExp k) = 1 := by
            rw [← mul_pow, hKr, one_pow]
          have hnonneg : 0 ≤ 1 + γ := by linarith
          have hbase : (1 + γ) * (2 * (N k : ℝ) + 3) ^ m * Dynamics.cNorm 0 (kamSeq α N U₀ k) ≤
              (1 + γ) * 3 ^ m * r ^ (8 * m * kamFibExp k) := by
            calc (1 + γ) * (2 * (N k : ℝ) + 3) ^ m * Dynamics.cNorm 0 (kamSeq α N U₀ k)
                ≤ (1 + γ) * (3 ^ m * (K : ℝ) ^ (m * kamFibExp k)) *
                    r ^ (9 * m * kamFibExp k) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left
                    (two_mul_pow_fib_add_three_pow_le hK16 k m) hnonneg) hUk0
                    (Dynamics.cNorm_nonneg 0 _) (mul_nonneg hnonneg (by positivity))
              _ = (1 + γ) * 3 ^ m * ((K : ℝ) ^ (m * kamFibExp k) * r ^ (m * kamFibExp k)) *
                    r ^ (8 * m * kamFibExp k) := by
                  rw [show 9 * m * kamFibExp k = m * kamFibExp k + 8 * m * kamFibExp k by ring,
                    pow_add]; ring
              _ = (1 + γ) * 3 ^ m * r ^ (8 * m * kamFibExp k) := by rw [hKr_pow, mul_one]
          have hsq : ((1 + γ) * (2 * (N k : ℝ) + 3) ^ m *
                Dynamics.cNorm 0 (kamSeq α N U₀ k)) ^ 2 ≤
              ((1 + γ) ^ 2 * 3 ^ (2 * m)) * r ^ (16 * m * kamFibExp k) := by
            refine (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hnonneg (by positivity))
              (Dynamics.cNorm_nonneg 0 _)) hbase 2).trans_eq ?_
            rw [mul_pow, mul_pow, ← pow_mul (3 : ℝ), ← pow_mul r, mul_comm m 2,
              show 8 * m * kamFibExp k * 2 = 16 * m * kamFibExp k by ring]
          obtain ⟨h16ge, hexp⟩ := kamSeq_phase1_quad_exp hm h4 h9g
          calc C_quad * ((1 + γ) * (2 * (N k : ℝ) + 3) ^ m *
                Dynamics.cNorm 0 (kamSeq α N U₀ k)) ^ 2
              ≤ (C_quad * (1 + γ) ^ 2 * 3 ^ (2 * m)) * r ^ (16 * m * kamFibExp k) :=
                (mul_le_mul_of_nonneg_left hsq hC_quad.le).trans_eq (by ring)
            _ ≤ ((1 / 2 : ℝ) * (K : ℝ)) * r ^ (16 * m * kamFibExp k) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (1 / 2 : ℝ) * r ^ (16 * m * kamFibExp k - 1) := by
                rw [mul_assoc, natCast_mul_inv_pow_zero_eq hK_pos h16ge]
            _ ≤ (1 / 2 : ℝ) * r ^ (9 * m * kamFibExp (k + 1)) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr_pos.le hr_le1 hexp) (by norm_num)
        rw [kamSeq_succ]
        exact hq.trans ((add_le_add htail hquad_term).trans_eq (by ring))
      exact ⟨hUk1_sb, hUk1_per, h0_bd, hd_bd⟩
  intro k
  obtain ⟨hUk_sb, hUk_per, hUk0, hUkd⟩ := hmain k
  exact ⟨hUk_sb, hUk_per, hUk0, hB0_step k hUk_sb hUk_per hUk0, hUkd⟩

private lemma kamSeq_higher_cNorm_summable
    {γ τ α : ℝ} {K m : ℕ} (hdual : Dynamics.IsDualDC γ τ α) (hK16 : 16 ≤ K)
    (hm : 3 ≤ m) (hm_eq : m = Nat.ceil τ + 2) {U₀ : ℝ → ℝ × ℂ}
    (hphase1 : let r : ℝ := (K : ℝ)⁻¹
      let N : ℕ → ℕ := fun k ↦ K ^ kamFibExp k
      ∀ k : ℕ, Dynamics.IsSmoothBounded (kamSeq α N U₀ k) ∧
        Function.Periodic (kamSeq α N U₀ k) 1 ∧
        Dynamics.cNorm 0 (kamSeq α N U₀ k) ≤ r ^ (9 * m * kamFibExp k) ∧
        Dynamics.cNorm 0 (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k)) ≤
          r ^ (8 * m * kamFibExp k - 1))
    (s : ℕ) :
    let N : ℕ → ℕ := fun k ↦ K ^ kamFibExp k
    Summable (fun k ↦ Dynamics.cNorm s (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k))) := by
  intro N
  let r : ℝ := (K : ℝ)⁻¹
  let B : ℕ → ℝ → ℝ × ℂ := fun k ↦ homologicalSolveTrunc α (N k) (kamSeq α N U₀ k)
  obtain ⟨hγ, _, _⟩ := Dynamics.isDiophantineDC_iff.mp (Dynamics.isDualDC_iff.mp hdual).1
  have hK_pos : 0 < K := by omega
  have hr_pos : 0 < r := inv_pos.mpr (by exact_mod_cast hK_pos)
  have hr_le : r ≤ 1 / 16 := inv_nat_le_one_div_sixteen hK16
  have hr_le1 : r ≤ 1 := hr_le.trans (by norm_num)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hγ_nn : 0 ≤ 1 + γ := by linarith
  obtain ⟨C₂s, hC₂s, htame₂s⟩ := cNorm_kamUpdatedPerturbation_tame_le (2 * s)
  obtain ⟨CB₂s, hCB₂s, hBbd₂s⟩ := cNorm_homologicalSolveTrunc_tame_le (2 * s)
  have hpow4 : ∀ n : ℕ, n ≤ 4 ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih => have := Nat.one_le_pow n 4 (by norm_num); rw [pow_succ]; omega
  obtain ⟨MA, hMA⟩ := exists_nat_ge (C₂s * (1 + γ) * 3 ^ (m + 1))
  have hMA_bd : C₂s * (1 + γ) * 3 ^ (m + 1) ≤ (4 : ℝ) ^ MA :=
    hMA.trans (by exact_mod_cast hpow4 MA)
  have hUk_2s (k : ℕ) : Dynamics.cNorm (2 * s) (kamSeq α N U₀ k) ≤
      (4 : ℝ) ^ (MA * k) * (K : ℝ) ^ ((m + 1) * ∑ j ∈ Finset.range k, kamFibExp j) *
        Dynamics.cNorm (2 * s) U₀ := by
    induction k with
    | zero => simp [kamSeq_zero]
    | succ k ih =>
      obtain ⟨hUk_sb, hUk_per, hUk0, hBk0⟩ := hphase1 k
      have h4 := four_le_kamFibExp k
      have h9ge1 : 1 ≤ 9 * m * kamFibExp k := Nat.mul_pos (by omega) (by omega)
      have h8ge2 : 2 ≤ 8 * m * kamFibExp k := by nlinarith
      have hUk0_16 : Dynamics.cNorm 0 (kamSeq α N U₀ k) ≤ 1 / 16 :=
        hUk0.trans ((pow_le_pow_of_le_one (m := 1) hr_pos.le hr_le1 h9ge1).trans
          (by simpa using hr_le))
      have hBk0_16 : Dynamics.cNorm 0 (B k) ≤ 1 / 16 :=
        hBk0.trans ((pow_le_pow_of_le_one (m := 1) hr_pos.le hr_le1 (by omega)).trans
          (by simpa using hr_le))
      have ht := htame₂s γ τ α (N k) (kamSeq α N U₀ k) hdual hUk_sb hUk_per hUk0_16 hBk0_16
      have hCγ : 0 ≤ C₂s * (1 + γ) := mul_nonneg hC₂s.le hγ_nn
      rw [kamSeq_succ]
      calc Dynamics.cNorm (2 * s) (kamUpdatedPerturbation α (N k) (kamSeq α N U₀ k))
          ≤ C₂s * (1 + γ) * (2 * (N k : ℝ) + 3) ^ (m + 1) *
              Dynamics.cNorm (2 * s) (kamSeq α N U₀ k) := by
            simpa only [← hm_eq, show Nat.ceil τ + 3 = m + 1 by omega] using ht
        _ ≤ (C₂s * (1 + γ) * 3 ^ (m + 1)) * (K : ℝ) ^ ((m + 1) * kamFibExp k) *
              ((4 : ℝ) ^ (MA * k) * (K : ℝ) ^ ((m + 1) * ∑ j ∈ Finset.range k, kamFibExp j) *
                Dynamics.cNorm (2 * s) U₀) := by
            have h1 := mul_le_mul_of_nonneg_left
              (two_mul_pow_fib_add_three_pow_le hK16 k (m + 1)) hCγ
            exact (mul_le_mul h1 ih (Dynamics.cNorm_nonneg _ _)
              (mul_nonneg hCγ (by positivity))).trans_eq (by ring)
        _ ≤ (4 : ℝ) ^ MA * (K : ℝ) ^ ((m + 1) * kamFibExp k) *
              ((4 : ℝ) ^ (MA * k) * (K : ℝ) ^ ((m + 1) * ∑ j ∈ Finset.range k, kamFibExp j) *
                Dynamics.cNorm (2 * s) U₀) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMA_bd (by positivity))
              (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Dynamics.cNorm_nonneg _ _))
        _ = (4 : ℝ) ^ (MA * (k + 1)) *
              (K : ℝ) ^ ((m + 1) * ∑ j ∈ Finset.range (k + 1), kamFibExp j) *
              Dynamics.cNorm (2 * s) U₀ := by
            rw [Finset.sum_range_succ, Nat.mul_add (m + 1), pow_add (K : ℝ),
              show MA * (k + 1) = MA + MA * k by ring, pow_add (4 : ℝ)]; ring
  have hBk_2s (k : ℕ) : Dynamics.cNorm (2 * s) (B k) ≤
      (CB₂s * (1 + γ) * 3 ^ (m + 1) * Dynamics.cNorm (2 * s) U₀) *
        (4 : ℝ) ^ (MA * k) * (K : ℝ) ^ (4 * m * kamFibExp k) := by
    obtain ⟨hUk_sb, hUk_per, _, _⟩ := hphase1 k
    have hbd := hBbd₂s γ τ α (N k) (kamSeq α N U₀ k) hdual hUk_sb hUk_per
    have hsum_g := sum_range_kamFibExp_le k
    have hexp : (m + 1) * kamFibExp k + (m + 1) * ∑ j ∈ Finset.range k, kamFibExp j ≤
        4 * m * kamFibExp k := by nlinarith
    have hCBγ : 0 ≤ CB₂s * (1 + γ) := mul_nonneg hCB₂s.le hγ_nn
    have hpref_nn : 0 ≤ CB₂s * (1 + γ) * 3 ^ (m + 1) * Dynamics.cNorm (2 * s) U₀ :=
      mul_nonneg (mul_nonneg hCBγ (by positivity)) (Dynamics.cNorm_nonneg _ _)
    calc Dynamics.cNorm (2 * s) (B k)
        ≤ CB₂s * (1 + γ) * (2 * (N k : ℝ) + 3) ^ (m + 1) *
            Dynamics.cNorm (2 * s) (kamSeq α N U₀ k) := by
          simpa only [← hm_eq, show Nat.ceil τ + 3 = m + 1 by omega] using hbd
      _ ≤ (CB₂s * (1 + γ) * 3 ^ (m + 1)) * (K : ℝ) ^ ((m + 1) * kamFibExp k) *
            ((4 : ℝ) ^ (MA * k) * (K : ℝ) ^ ((m + 1) * ∑ j ∈ Finset.range k, kamFibExp j) *
              Dynamics.cNorm (2 * s) U₀) := by
          have h1 := mul_le_mul_of_nonneg_left
            (two_mul_pow_fib_add_three_pow_le hK16 k (m + 1)) hCBγ
          exact (mul_le_mul h1 (hUk_2s k) (Dynamics.cNorm_nonneg _ _)
            (mul_nonneg hCBγ (by positivity))).trans_eq (by ring)
      _ = (CB₂s * (1 + γ) * 3 ^ (m + 1) * Dynamics.cNorm (2 * s) U₀) * (4 : ℝ) ^ (MA * k) *
            (K : ℝ) ^ ((m + 1) * kamFibExp k + (m + 1) * ∑ j ∈ Finset.range k, kamFibExp j) := by
          rw [pow_add]; ring
      _ ≤ (CB₂s * (1 + γ) * 3 ^ (m + 1) * Dynamics.cNorm (2 * s) U₀) *
            (4 : ℝ) ^ (MA * k) * (K : ℝ) ^ (4 * m * kamFibExp k) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK_ge1 hexp)
            (mul_nonneg hpref_nn (by positivity))
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge
    (max 1 (CB₂s * (1 + γ) * 3 ^ (m + 1) * Dynamics.cNorm (2 * s) U₀))
  have hM₀_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) := (le_max_left _ _).trans hM₀
  have hM₀_sq : CB₂s * (1 + γ) * 3 ^ (m + 1) * Dynamics.cNorm (2 * s) U₀ ≤ (M₀ : ℝ) ^ 2 :=
    ((le_max_right _ _).trans hM₀).trans (by nlinarith)
  have hderiv_bd (k j : ℕ) (hjs : j ≤ s) :
      Dynamics.derivSup j (B k) ≤
        (3 : ℝ) ^ (s ^ 2) * (M₀ : ℝ) * (2 : ℝ) ^ (MA * k) * (1 / 4 : ℝ) ^ (kamFibExp k) := by
    have h4 := four_le_kamFibExp k
    obtain ⟨_, _, _, hBk0⟩ := hphase1 k
    have h0_le : Dynamics.derivSup 0 (B k) ≤ r ^ (8 * m * kamFibExp k - 1) := by
      simpa only [Dynamics.cNorm_zero_eq] using hBk0
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have hexp : kamFibExp k ≤ 8 * m * kamFibExp k - 1 := by
        have : 2 * kamFibExp k ≤ 8 * m * kamFibExp k := by nlinarith
        omega
      have h1 : r ^ (8 * m * kamFibExp k - 1) ≤ (1 / 4 : ℝ) ^ (kamFibExp k) :=
        (pow_le_pow_of_le_one hr_pos.le hr_le1 hexp).trans
          (pow_le_pow_left₀ hr_pos.le (hr_le.trans (by norm_num)) _)
      have h2 : (1 : ℝ) ≤ (3 : ℝ) ^ (s ^ 2) * (M₀ : ℝ) * (2 : ℝ) ^ (MA * k) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hM₀_ge1)
          (one_le_pow₀ (by norm_num))
      exact h0_le.trans (h1.trans (le_mul_of_one_le_left (by positivity) h2))
    · have hB_sb := isSmoothBounded_homologicalSolveTrunc α (N k) (kamSeq α N U₀ k)
      have hlk := Dynamics.landau_kolmogorov_multistep hB_sb.1 (fun l _ _ ↦ hB_sb.2 l)
        (Nat.zero_le j) (show j ≤ 2 * j by omega)
      simp only [Nat.sub_zero, show 2 * j - j = j by omega] at hlk
      have h3pow : (3 : ℝ) ^ (j * j * (2 * j)) ≤ ((3 : ℝ) ^ (2 * s ^ 2)) ^ j := by
        rw [← pow_mul]
        refine pow_le_pow_right₀ (by norm_num) ?_
        calc j * j * (2 * j) = 2 * j ^ 2 * j := by ring
          _ ≤ 2 * s ^ 2 * j := by gcongr
      have h2j_le : Dynamics.derivSup (2 * j) (B k) ≤
          (M₀ : ℝ) ^ 2 * (4 : ℝ) ^ (MA * k) * (K : ℝ) ^ (4 * m * kamFibExp k) :=
        (Dynamics.derivSup_le_cNorm (by omega : 2 * j ≤ 2 * s) (B k)).trans
          ((hBk_2s k).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hM₀_sq (by positivity)) (by positivity)))
      have hsq_j : (Dynamics.derivSup j (B k) ^ 2) ^ j ≤
          ((3 : ℝ) ^ (2 * s ^ 2) * Dynamics.derivSup 0 (B k) *
            Dynamics.derivSup (2 * j) (B k)) ^ j := by
        calc (Dynamics.derivSup j (B k) ^ 2) ^ j
            = Dynamics.derivSup j (B k) ^ (2 * j) := by rw [← pow_mul, mul_comm 2 j]
          _ ≤ (3 : ℝ) ^ (j * j * (2 * j)) * Dynamics.derivSup 0 (B k) ^ j *
                Dynamics.derivSup (2 * j) (B k) ^ j := hlk
          _ ≤ ((3 : ℝ) ^ (2 * s ^ 2)) ^ j * Dynamics.derivSup 0 (B k) ^ j *
                Dynamics.derivSup (2 * j) (B k) ^ j :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3pow
                (pow_nonneg (Dynamics.derivSup_nonneg _ _) _))
                (pow_nonneg (Dynamics.derivSup_nonneg _ _) _)
          _ = ((3 : ℝ) ^ (2 * s ^ 2) * Dynamics.derivSup 0 (B k) *
                Dynamics.derivSup (2 * j) (B k)) ^ j := by rw [mul_pow, mul_pow]
      have hsq_bd : Dynamics.derivSup j (B k) ^ 2 ≤
          (3 : ℝ) ^ (2 * s ^ 2) * Dynamics.derivSup 0 (B k) * Dynamics.derivSup (2 * j) (B k) :=
        le_of_pow_le_pow_left₀ hj1.ne' (mul_nonneg (mul_nonneg (by positivity)
          (Dynamics.derivSup_nonneg _ _)) (Dynamics.derivSup_nonneg _ _)) hsq_j
      have h4le : 4 * m * kamFibExp k ≤ 8 * m * kamFibExp k - 1 := by
        have : 2 * (4 * m * kamFibExp k) = 8 * m * kamFibExp k := by ring
        have : 1 ≤ 4 * m * kamFibExp k := by nlinarith
        omega
      have hsub : 8 * m * kamFibExp k - 1 - 4 * m * kamFibExp k = 4 * m * kamFibExp k - 1 := by
        have : 8 * m * kamFibExp k = 4 * m * kamFibExp k + 4 * m * kamFibExp k := by ring
        have : 1 ≤ 4 * m * kamFibExp k := by nlinarith
        omega
      have hprod := (inv_pow_mul_natCast_pow_eq hK_pos h4le).trans (congrArg (r ^ ·) hsub)
      have hr_half : r ^ (4 * m * kamFibExp k - 1) ≤ ((1 / 4 : ℝ) ^ (kamFibExp k)) ^ 2 := by
        have hexp : kamFibExp k ≤ 4 * m * kamFibExp k - 1 := by
          have : 2 * kamFibExp k ≤ 4 * m * kamFibExp k := by nlinarith
          omega
        calc r ^ (4 * m * kamFibExp k - 1)
            ≤ r ^ (kamFibExp k) := pow_le_pow_of_le_one hr_pos.le hr_le1 hexp
          _ ≤ (1 / 16 : ℝ) ^ (kamFibExp k) := pow_le_pow_left₀ hr_pos.le hr_le _
          _ = ((1 / 4 : ℝ) ^ (kamFibExp k)) ^ 2 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hsq_fin : Dynamics.derivSup j (B k) ^ 2 ≤ ((3 : ℝ) ^ (s ^ 2) * (M₀ : ℝ) *
            (2 : ℝ) ^ (MA * k) * (1 / 4 : ℝ) ^ (kamFibExp k)) ^ 2 := by
        calc Dynamics.derivSup j (B k) ^ 2
            ≤ (3 : ℝ) ^ (2 * s ^ 2) * r ^ (8 * m * kamFibExp k - 1) *
                ((M₀ : ℝ) ^ 2 * (4 : ℝ) ^ (MA * k) * (K : ℝ) ^ (4 * m * kamFibExp k)) :=
              hsq_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left h0_le (by positivity)) h2j_le
                (Dynamics.derivSup_nonneg _ _) (by positivity))
          _ = (3 : ℝ) ^ (2 * s ^ 2) * (M₀ : ℝ) ^ 2 * (4 : ℝ) ^ (MA * k) *
                (r ^ (8 * m * kamFibExp k - 1) * (K : ℝ) ^ (4 * m * kamFibExp k)) := by ring
          _ ≤ (3 : ℝ) ^ (2 * s ^ 2) * (M₀ : ℝ) ^ 2 * (4 : ℝ) ^ (MA * k) *
                ((1 / 4 : ℝ) ^ (kamFibExp k)) ^ 2 := by
              rw [hprod]
              exact mul_le_mul_of_nonneg_left hr_half (by positivity)
          _ = ((3 : ℝ) ^ (s ^ 2) * (M₀ : ℝ) * (2 : ℝ) ^ (MA * k) *
                (1 / 4 : ℝ) ^ (kamFibExp k)) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul (3 : ℝ), mul_comm (s ^ 2) 2,
                ← pow_mul (2 : ℝ), mul_comm (MA * k) 2, pow_mul (2 : ℝ) 2]
              norm_num
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_fin
  have hc_bd (k : ℕ) : Dynamics.cNorm s (B k) ≤
      ((s + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (s ^ 2) * (M₀ : ℝ) *
        ((2 : ℝ) ^ (MA * k) * (1 / 4 : ℝ) ^ (kamFibExp k)) := by
    calc Dynamics.cNorm s (B k)
        = ∑ j ∈ Finset.range (s + 1), Dynamics.derivSup j (B k) := rfl
      _ ≤ ∑ _j ∈ Finset.range (s + 1),
            (3 : ℝ) ^ (s ^ 2) * (M₀ : ℝ) * (2 : ℝ) ^ (MA * k) * (1 / 4 : ℝ) ^ (kamFibExp k) :=
          Finset.sum_le_sum fun j hj ↦ hderiv_bd k j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((s + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (s ^ 2) * (M₀ : ℝ) *
            ((2 : ℝ) ^ (MA * k) * (1 / 4 : ℝ) ^ (kamFibExp k)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  obtain ⟨K₀, hK₀⟩ := exists_mul_le_kamFibExp (MA + 1)
  let Ctot : ℝ := ((s + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (s ^ 2) * (M₀ : ℝ)
  have htail_summ : Summable (fun k ↦ Dynamics.cNorm s (B (k + K₀))) := by
    refine Summable.of_nonneg_of_le (fun k ↦ Dynamics.cNorm_nonneg s _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
        (Ctot * (1 / 4 : ℝ) ^ K₀))
    have hfib : (MA + 1) * (k + K₀) ≤ kamFibExp (k + K₀) := hK₀ (k + K₀) (by omega)
    have h14 : (1 / 4 : ℝ) ^ (kamFibExp (k + K₀)) ≤
        (1 / 4 : ℝ) ^ (MA * (k + K₀)) * (1 / 4 : ℝ) ^ (k + K₀) := by
      rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by linarith)
    have hcancel : (2 : ℝ) ^ (MA * (k + K₀)) * (1 / 4 : ℝ) ^ (MA * (k + K₀)) ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)
    calc Dynamics.cNorm s (B (k + K₀))
        ≤ Ctot * ((2 : ℝ) ^ (MA * (k + K₀)) * (1 / 4 : ℝ) ^ (kamFibExp (k + K₀))) := hc_bd (k + K₀)
      _ ≤ Ctot * ((2 : ℝ) ^ (MA * (k + K₀)) *
            ((1 / 4 : ℝ) ^ (MA * (k + K₀)) * (1 / 4 : ℝ) ^ (k + K₀))) := by gcongr
      _ = Ctot * ((2 : ℝ) ^ (MA * (k + K₀)) * (1 / 4 : ℝ) ^ (MA * (k + K₀))) *
            (1 / 4 : ℝ) ^ (k + K₀) := by ring
      _ ≤ Ctot * 1 * (1 / 4 : ℝ) ^ (k + K₀) := by gcongr
      _ = Ctot * (1 / 4 : ℝ) ^ K₀ * (1 / 4 : ℝ) ^ k := by rw [add_comm k K₀, pow_add]; ring
  exact (summable_nat_add_iff K₀).mp htail_summ

section MatrixConvergence
open scoped Matrix Matrix.Norms.L2Operator

private lemma norm_coe_su2_eq_one (g : TauCeti.SU2) :
    ‖(g : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
  have hu : (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  have hsq : ‖(g : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖(g : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hu, ← Matrix.diagonal_one,
      Matrix.l2_opNorm_diagonal]
    simp
  nlinarith [norm_nonneg (g : Matrix (Fin 2) (Fin 2) ℂ)]

private lemma normedRing_prod_cNorm_diff_summable
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (M Δ : ℕ → ℝ → A) (s : ℕ)
    (hM_sb : ∀ k, Dynamics.IsSmoothBounded (M k))
    (hM_c0 : ∀ k, Dynamics.cNorm 0 (M k) ≤ 1)
    (hΔ_sb : ∀ k, Dynamics.IsSmoothBounded (Δ k))
    (hStep : ∀ k x, M (k + 1) x - M k x = Δ k x * M k x)
    (hΔ_summ₀ : Summable (fun k ↦ Dynamics.cNorm 0 (Δ k)))
    (hΔ_summs : Summable (fun k ↦ Dynamics.cNorm s (Δ k))) :
    Summable (fun k ↦ Dynamics.cNorm s (fun x ↦ M (k + 1) x - M k x)) := by
  let mulA := ContinuousLinearMap.mul ℝ A
  let Kmul : ℝ := ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s * (9 : ℝ) ^ (s ^ 2) * ‖mulA‖
  let a : ℕ → ℝ := fun k ↦ Kmul * Dynamics.cNorm 0 (Δ k)
  let b : ℕ → ℝ := fun k ↦ Kmul * Dynamics.cNorm s (Δ k)
  have hKmul : 0 ≤ Kmul := by dsimp only [Kmul]; positivity
  have ha_nn (k : ℕ) : 0 ≤ a k := mul_nonneg hKmul (Dynamics.cNorm_nonneg 0 _)
  have hb_nn (k : ℕ) : 0 ≤ b k := mul_nonneg hKmul (Dynamics.cNorm_nonneg s _)
  have ha_summ : Summable a := hΔ_summ₀.mul_left Kmul
  have hb_summ : Summable b := hΔ_summs.mul_left Kmul
  have hdiff_eq (k : ℕ) : (fun x ↦ M (k + 1) x - M k x) = fun x ↦ mulA (Δ k x) (M k x) :=
    funext fun x ↦ by rw [hStep k x, ContinuousLinearMap.mul_apply']
  have hdiff_le (k : ℕ) :
      Dynamics.cNorm s (fun x ↦ M (k + 1) x - M k x) ≤ a k * Dynamics.cNorm s (M k) + b k := by
    rw [hdiff_eq k]
    have hbil := Dynamics.tame_bilinear_cNorm mulA s (hΔ_sb k) (hM_sb k)
    have h2 : Dynamics.cNorm s (Δ k) * Dynamics.cNorm 0 (M k) ≤ Dynamics.cNorm s (Δ k) :=
      (mul_le_mul_of_nonneg_left (hM_c0 k) (Dynamics.cNorm_nonneg s _)).trans_eq (mul_one _)
    calc Dynamics.cNorm s (fun x ↦ mulA (Δ k x) (M k x))
        ≤ Kmul * (Dynamics.cNorm 0 (Δ k) * Dynamics.cNorm s (M k) +
            Dynamics.cNorm s (Δ k) * Dynamics.cNorm 0 (M k)) := hbil
      _ ≤ Kmul * (Dynamics.cNorm 0 (Δ k) * Dynamics.cNorm s (M k) + Dynamics.cNorm s (Δ k)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hKmul
      _ = a k * Dynamics.cNorm s (M k) + b k := by simp only [a, b]; ring
  have hM_exp (k : ℕ) : Dynamics.cNorm s (M k) ≤ Real.exp (∑ j ∈ Finset.range k, a j) *
      (Dynamics.cNorm s (M 0) + ∑ j ∈ Finset.range k, b j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsucc : Dynamics.cNorm s (M (k + 1)) ≤
          Dynamics.cNorm s (M k) + Dynamics.cNorm s (fun x ↦ M (k + 1) x - M k x) := by
        have hfun : M (k + 1) = M k + (M (k + 1) - M k) := by ext x; simp
        conv_lhs => rw [hfun]
        exact Dynamics.cNorm_add_le s (hM_sb k) ((hM_sb (k + 1)).sub (hM_sb k))
      have hstep : Dynamics.cNorm s (M (k + 1)) ≤ (1 + a k) * Dynamics.cNorm s (M k) + b k :=
        hsucc.trans ((add_le_add le_rfl (hdiff_le k)).trans_eq (by ring))
      have h1a : 1 + a k ≤ Real.exp (a k) := (add_comm (a k) 1).symm ▸ Real.add_one_le_exp (a k)
      have hexp_ge1 : 1 ≤ Real.exp (∑ j ∈ Finset.range (k + 1), a j) :=
        Real.one_le_exp (Finset.sum_nonneg fun j _ ↦ ha_nn j)
      calc Dynamics.cNorm s (M (k + 1))
          ≤ Real.exp (a k) * Dynamics.cNorm s (M k) + b k :=
            hstep.trans (add_le_add
              (mul_le_mul_of_nonneg_right h1a (Dynamics.cNorm_nonneg s _)) le_rfl)
        _ ≤ Real.exp (a k) * (Real.exp (∑ j ∈ Finset.range k, a j) *
              (Dynamics.cNorm s (M 0) + ∑ j ∈ Finset.range k, b j)) + b k :=
            add_le_add (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le) le_rfl
        _ = Real.exp (∑ j ∈ Finset.range (k + 1), a j) *
              (Dynamics.cNorm s (M 0) + ∑ j ∈ Finset.range k, b j) + b k := by
            rw [Finset.sum_range_succ, Real.exp_add]; ring
        _ ≤ Real.exp (∑ j ∈ Finset.range (k + 1), a j) *
              (Dynamics.cNorm s (M 0) + ∑ j ∈ Finset.range k, b j) +
            Real.exp (∑ j ∈ Finset.range (k + 1), a j) * b k :=
            add_le_add le_rfl (le_mul_of_one_le_left (hb_nn k) hexp_ge1)
        _ = Real.exp (∑ j ∈ Finset.range (k + 1), a j) *
              (Dynamics.cNorm s (M 0) + ∑ j ∈ Finset.range (k + 1), b j) := by
            rw [Finset.sum_range_succ (fun j ↦ b j) k]; ring
  let L : ℝ := Real.exp (∑' j : ℕ, a j) * (Dynamics.cNorm s (M 0) + ∑' j : ℕ, b j)
  have hM_unif (k : ℕ) : Dynamics.cNorm s (M k) ≤ L :=
    (hM_exp k).trans (mul_le_mul (Real.exp_le_exp.mpr (ha_summ.sum_le_tsum _ fun j _ ↦ ha_nn j))
      (add_le_add le_rfl (hb_summ.sum_le_tsum _ fun j _ ↦ hb_nn j))
      (add_nonneg (Dynamics.cNorm_nonneg s _) (Finset.sum_nonneg fun j _ ↦ hb_nn j))
      (Real.exp_pos _).le)
  refine Summable.of_nonneg_of_le (fun k ↦ Dynamics.cNorm_nonneg s _) (fun k ↦ ?_)
    ((ha_summ.mul_left L).add hb_summ)
  calc Dynamics.cNorm s (fun x ↦ M (k + 1) x - M k x)
      ≤ a k * Dynamics.cNorm s (M k) + b k := hdiff_le k
    _ ≤ L * a k + b k := add_le_add
        ((mul_le_mul_of_nonneg_left (hM_unif k) (ha_nn k)).trans_eq (mul_comm _ _)) le_rfl

private lemma kamConjSeq_summable_cNorm_diff
    {α : ℝ} (N : ℕ → ℕ) {U₀ : ℝ → ℝ × ℂ}
    (hU₀_sb : Dynamics.IsSmoothBounded U₀) (hU₀_per : Function.Periodic U₀ 1)
    (hU0 : ∀ k, Dynamics.cNorm 0 (kamSeq α N U₀ k) ≤ 1 / 16)
    (hB0 : ∀ k, Dynamics.cNorm 0 (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k)) ≤ 1 / 16)
    (hB_summ₀ : Summable (fun k ↦
      Dynamics.cNorm 0 (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k))))
    (s : ℕ)
    (hB_summs : Summable (fun k ↦
      Dynamics.cNorm s (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k)))) :
    let M : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun k x ↦
      (kamConjSeq α N U₀ k x : Matrix (Fin 2) (Fin 2) ℂ)
    (∀ k, Dynamics.IsSmoothBounded (M k)) ∧
      Summable (fun k ↦ Dynamics.cNorm s (fun x ↦ M (k + 1) x - M k x)) := by
  intro M
  let B : ℕ → ℝ → ℝ × ℂ := fun k ↦ homologicalSolveTrunc α (N k) (kamSeq α N U₀ k)
  let Δ : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun k x ↦
    (Dynamics.su2Exp (B k x).1 (B k x).2 : Matrix (Fin 2) (Fin 2) ℂ) - 1
  have hMk_reg (k : ℕ) : Dynamics.IsSmoothPeriodicSU2 1 (kamConjSeq α N U₀ k) :=
    (kamSeq_regularity α N hU₀_sb hU₀_per (fun j _ ↦ hU0 j) (fun j _ ↦ hB0 j)).2.2
  have hMk_sb (k : ℕ) : Dynamics.IsSmoothBounded (M k) :=
    isSmoothBounded_of_contDiff_periodic_one (hMk_reg k).contDiff
      (fun x ↦ congrArg Subtype.val ((hMk_reg k).periodic x))
  have hMk_c0 (k : ℕ) : Dynamics.cNorm 0 (M k) ≤ 1 :=
    Dynamics.cNorm_zero_le fun x ↦ (norm_coe_su2_eq_one (kamConjSeq α N U₀ k x)).le
  obtain ⟨Ce₀, hCe₀, hExp₀⟩ := cNorm_coe_su2Exp_sub_one_le 0
  obtain ⟨Ces, hCes, hExps⟩ := cNorm_coe_su2Exp_sub_one_le s
  have hΔ_sb (k : ℕ) : Dynamics.IsSmoothBounded (Δ k) :=
    (hExps (B k) (isSmoothBounded_homologicalSolveTrunc α (N k) _) (hB0 k)).1
  have hΔ_summ₀ : Summable (fun k ↦ Dynamics.cNorm 0 (Δ k)) :=
    Summable.of_nonneg_of_le (fun k ↦ Dynamics.cNorm_nonneg 0 _)
      (fun k ↦ (hExp₀ (B k) (isSmoothBounded_homologicalSolveTrunc α (N k) _) (hB0 k)).2)
      (hB_summ₀.mul_left Ce₀)
  have hΔ_summs : Summable (fun k ↦ Dynamics.cNorm s (Δ k)) :=
    Summable.of_nonneg_of_le (fun k ↦ Dynamics.cNorm_nonneg s _)
      (fun k ↦ (hExps (B k) (isSmoothBounded_homologicalSolveTrunc α (N k) _) (hB0 k)).2)
      (hB_summs.mul_left Ces)
  have hStep (k : ℕ) (x : ℝ) : M (k + 1) x - M k x = Δ k x * M k x := by
    simp only [M, Δ, B, kamConjSeq_succ, Submonoid.coe_mul, sub_mul, one_mul]
  exact ⟨hMk_sb, @normedRing_prod_cNorm_diff_summable (Matrix (Fin 2) (Fin 2) ℂ) _
    Matrix.l2OpNormedAlgebraReal M Δ s hMk_sb hMk_c0 hΔ_sb hStep hΔ_summ₀ hΔ_summs⟩

/-- **Main local KAM reducibility theorem**: around `su2Model`, under `Dynamics.IsDualDC γ τ α`,
every sufficiently small `C^{r₀}` smooth `1`-periodic perturbation `su2Model * su2Exp U₀` is
conjugated to `su2Model` by a smooth `1`-periodic `SU(2)` map `Φ`. -/
theorem localKam_exact_reducibility (γ τ : ℝ) :
    ∃ ε > 0, ∃ r₀ : ℕ, ∀ (α : ℝ) (U₀ : ℝ → ℝ × ℂ),
      Dynamics.IsDualDC γ τ α → Dynamics.IsSmoothBounded U₀ → Function.Periodic U₀ 1 →
      Dynamics.cNorm r₀ U₀ < ε →
      ∃ Φ : ℝ → TauCeti.SU2, Dynamics.IsSmoothPeriodicSU2 1 Φ ∧
        ∀ x : ℝ, Dynamics.conjugateCocycle α Φ
          (fun y ↦ su2Model y * Dynamics.su2Exp (U₀ y).1 (U₀ y).2) x = su2Model x := by
  let m : ℕ := Nat.ceil τ + 2
  let d : ℕ := 108 * m
  obtain ⟨C_B0, hC_B0, hB0_bd⟩ := cNorm_zero_homologicalSolveTrunc_le
  obtain ⟨C_tail, C_quad, hC_tail, hC_quad, hquad_bd⟩ :=
    cNorm_zero_kamUpdatedPerturbation_le d (by omega)
  obtain ⟨C_tame, hC_tame, htame_bd⟩ := cNorm_kamUpdatedPerturbation_tame_le d
  let T : ℝ := max 16 (max (C_B0 * (1 + |γ|) * 3 ^ m)
    (max (C_tame * (1 + |γ|) * 3 ^ (m + 1))
      (max (2 * C_tail) (2 * C_quad * (1 + |γ|) ^ 2 * 3 ^ (2 * m)))))
  obtain ⟨K, hK⟩ := exists_nat_gt T
  have hK16 : 16 ≤ K := by exact_mod_cast (le_max_left _ _).trans hK.le
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let r : ℝ := (K : ℝ)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hK_pos
  refine ⟨r ^ (9 * m * kamFibExp 0), pow_pos hr_pos _, d,
    fun α U₀ hdual hU₀_sb hU₀_per hU₀_small ↦ ?_⟩
  obtain ⟨hγ, hτ1, _⟩ := Dynamics.isDiophantineDC_iff.mp (Dynamics.isDualDC_iff.mp hdual).1
  have hm_ge : 3 ≤ m := by have : 1 ≤ Nat.ceil τ := Nat.one_le_ceil_iff.mpr (by linarith); omega
  have hγ_abs : 1 + γ ≤ 1 + |γ| := by linarith [le_abs_self γ]
  have hK_B0 : C_B0 * (1 + γ) * 3 ^ m ≤ (K : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_abs hC_B0.le) (by positivity)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans hK.le))
  have hK_tame : C_tame * (1 + γ) * 3 ^ (m + 1) ≤ (K : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_abs hC_tame.le)
      (by positivity)).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hK.le)))
  have hK_tail : 2 * C_tail ≤ (K : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hK.le)))
  have hK_quad : 2 * C_quad * (1 + γ) ^ 2 * 3 ^ (2 * m) ≤ (K : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hγ_abs 2) (by positivity)) (by positivity)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hK.le))))
  let N : ℕ → ℕ := fun k ↦ K ^ kamFibExp k
  have hphase1 := kamSeq_phase1_bounds hdual hm_ge rfl
    (fun N' U h1 h2 h3 ↦ hB0_bd γ τ α N' U h1 h2 h3)
    (fun N' U h1 h2 h3 h4 h5 h6 ↦ hquad_bd γ τ α N' U h1 h2 h3 h4 h5 h6)
    (fun N' U h1 h2 h3 h4 h5 ↦ htame_bd γ τ α N' U h1 h2 h3 h4 h5)
    hK16 hK_B0 hK_tame hK_tail hK_quad hC_B0 hC_quad hC_tame
    hU₀_sb hU₀_per hU₀_small
  have hr_le : r ≤ 1 / 16 := inv_nat_le_one_div_sixteen hK16
  have hr_le1 : r ≤ 1 := hr_le.trans (by norm_num)
  have hU0_16 (k : ℕ) : Dynamics.cNorm 0 (kamSeq α N U₀ k) ≤ 1 / 16 := by
    have h4 := four_le_kamFibExp k
    have h9 : 1 ≤ 9 * m * kamFibExp k := Nat.mul_pos (by omega) (by omega)
    exact (hphase1 k).2.2.1.trans ((pow_le_pow_of_le_one (m := 1) hr_pos.le hr_le1 h9).trans
      (by simpa using hr_le))
  have hB0_16 (k : ℕ) :
      Dynamics.cNorm 0 (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k)) ≤ 1 / 16 := by
    have h4 := four_le_kamFibExp k
    have h8 : 2 ≤ 8 * m * kamFibExp k := by nlinarith
    exact (hphase1 k).2.2.2.1.trans ((pow_le_pow_of_le_one (m := 1) hr_pos.le hr_le1
      (by omega)).trans (by simpa using hr_le))
  have hB_summ (s : ℕ) : Summable (fun k ↦
      Dynamics.cNorm s (homologicalSolveTrunc α (N k) (kamSeq α N U₀ k))) :=
    kamSeq_higher_cNorm_summable hdual hK16 hm_ge rfl
      (fun k ↦ ⟨(hphase1 k).1, (hphase1 k).2.1, (hphase1 k).2.2.1, (hphase1 k).2.2.2.1⟩) s
  let M : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun k x ↦
    (kamConjSeq α N U₀ k x : Matrix (Fin 2) (Fin 2) ℂ)
  have hM_diff (s : ℕ) := kamConjSeq_summable_cNorm_diff N hU₀_sb hU₀_per hU0_16 hB0_16
    (hB_summ 0) s (hB_summ s)
  have hunif := tendstoUniformly_of_summable_cNorm_diff M (hM_diff 0).1 fun j ↦ (hM_diff j).2
  let M_inf : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦
    Filter.limUnder Filter.atTop (fun k ↦ M k x)
  have hM_inf_sm : ContDiff ℝ (⊤ : ℕ∞) M_inf :=
    contDiff_top_of_tendstoUniformly_iteratedDeriv M (fun k ↦ ((hM_diff 0).1 k).1) hunif
  have hM_tendsto (x : ℝ) : Filter.Tendsto (fun k ↦ M k x) Filter.atTop (𝓝 (M_inf x)) := by
    obtain ⟨g₀, hg₀⟩ := hunif 0
    have ht : Filter.Tendsto (fun k ↦ M k x) Filter.atTop (𝓝 (g₀ x)) := by
      simpa only [iteratedDeriv_zero] using hg₀.tendsto_at x
    have hlim : g₀ x = M_inf x := ht.limUnder_eq.symm
    rw [← hlim]
    exact ht
  let entryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1
      fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm A i j
  let conjTransCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ Aᴴ
        map_add' := fun _ _ ↦ Matrix.conjTranspose_add _ _
        map_smul' := fun c A ↦ by ext i j; simp [Complex.real_smul] } 1
      fun A ↦ by rw [one_mul]; exact (Matrix.l2_opNorm_conjTranspose A).le
  have hM_inf_mem (x : ℝ) : M_inf x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
    · have ht_mul : Filter.Tendsto (fun k ↦ (M k x)ᴴ * M k x) Filter.atTop
          (𝓝 ((M_inf x)ᴴ * M_inf x)) :=
        ((conjTransCLM.continuous.tendsto _).comp (hM_tendsto x)).mul (hM_tendsto x)
      have hconst : (fun k ↦ (M k x)ᴴ * M k x) = fun _ ↦ 1 := funext fun k ↦
        Matrix.mem_unitaryGroup_iff'.mp
          (Matrix.specialUnitaryGroup_le_unitaryGroup (kamConjSeq α N U₀ k x).2)
      exact tendsto_nhds_unique ht_mul (hconst ▸ tendsto_const_nhds)
    · have hcont_det : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A.det) := by
        have : (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A.det) = fun A ↦
            entryCLM 0 0 A * entryCLM 1 1 A - entryCLM 0 1 A * entryCLM 1 0 A :=
          funext fun A ↦ Matrix.det_fin_two A
        rw [this]
        exact ((entryCLM 0 0).continuous.mul (entryCLM 1 1).continuous).sub
          ((entryCLM 0 1).continuous.mul (entryCLM 1 0).continuous)
      have ht_det : Filter.Tendsto (fun k ↦ (M k x).det) Filter.atTop (𝓝 (M_inf x).det) :=
        (hcont_det.tendsto _).comp (hM_tendsto x)
      have hconst : (fun k ↦ (M k x).det) = fun _ ↦ 1 := funext fun k ↦
        (Matrix.mem_specialUnitaryGroup_iff.mp (kamConjSeq α N U₀ k x).2).2
      exact tendsto_nhds_unique ht_det (hconst ▸ tendsto_const_nhds)
  let Φ : ℝ → TauCeti.SU2 := fun x ↦ ⟨M_inf x, hM_inf_mem x⟩
  have hΦ_per : Function.Periodic Φ 1 := fun x ↦ by
    apply Subtype.ext
    have heq : (fun k ↦ M k (x + 1)) = fun k ↦ M k x := funext fun k ↦
      congrArg Subtype.val ((kamSeq_regularity α N hU₀_sb hU₀_per (fun j _ ↦ hU0_16 j)
        (fun j _ ↦ hB0_16 j)).2.2.periodic x)
    exact tendsto_nhds_unique (heq ▸ hM_tendsto (x + 1)) (hM_tendsto x)
  refine ⟨Φ, (Dynamics.isSmoothPeriodicSU2_iff 1 Φ).mpr ⟨hM_inf_sm, hΦ_per⟩, fun x ↦ ?_⟩
  apply Subtype.ext
  let A₀ : ℝ → TauCeti.SU2 := fun y ↦ su2Model y * Dynamics.su2Exp (U₀ y).1 (U₀ y).2
  have hconj_coe (k : ℕ) :
      ((Dynamics.conjugateCocycle α (kamConjSeq α N U₀ k) A₀ x : TauCeti.SU2) :
        Matrix (Fin 2) (Fin 2) ℂ) =
      M k (x + α) * (A₀ x : Matrix (Fin 2) (Fin 2) ℂ) * (M k x)ᴴ := by
    rw [Dynamics.conjugateCocycle_apply, Submonoid.coe_mul, Submonoid.coe_mul]; rfl
  have hΦ_coe :
      ((Dynamics.conjugateCocycle α Φ A₀ x : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      M_inf (x + α) * (A₀ x : Matrix (Fin 2) (Fin 2) ℂ) * (M_inf x)ᴴ := by
    rw [Dynamics.conjugateCocycle_apply, Submonoid.coe_mul, Submonoid.coe_mul]; rfl
  have ht_lhs : Filter.Tendsto
      (fun k ↦ ((Dynamics.conjugateCocycle α (kamConjSeq α N U₀ k) A₀ x : TauCeti.SU2) :
        Matrix (Fin 2) (Fin 2) ℂ))
      Filter.atTop (𝓝 ((Dynamics.conjugateCocycle α Φ A₀ x : TauCeti.SU2) :
        Matrix (Fin 2) (Fin 2) ℂ)) := by
    simp_rw [hconj_coe, hΦ_coe]
    exact (((hM_tendsto (x + α)).mul tendsto_const_nhds).mul
      ((conjTransCLM.continuous.tendsto _).comp (hM_tendsto x)))
  have hUk_zero : Filter.Tendsto (fun k ↦ kamSeq α N U₀ k x) Filter.atTop (𝓝 (0 : ℝ × ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le (hr_le.trans_lt (by norm_num)))
    have hk_fib : k ≤ kamFibExp k := by
      cases k with
      | zero => simp [kamFibExp_zero]
      | succ n => have := two_mul_succ_le_kamFibExp_succ n; omega
    have hk_bd : k ≤ 9 * m * kamFibExp k :=
      hk_fib.trans (Nat.le_mul_of_pos_left _ (by have := hm_ge; omega))
    exact (Dynamics.norm_apply_le_cNorm_zero (hphase1 k).1 x).trans
      ((hphase1 k).2.2.1.trans (pow_le_pow_of_le_one hr_pos.le hr_le1 hk_bd))
  have ht_exp : Filter.Tendsto
      (fun k ↦ (Dynamics.su2Exp (kamSeq α N U₀ k x).1 (kamSeq α N U₀ k x).2 :
        Matrix (Fin 2) (Fin 2) ℂ))
      Filter.atTop (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    let f : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun p ↦
      (Dynamics.su2Exp p.1 p.2 : Matrix (Fin 2) (Fin 2) ℂ)
    have hf0 : f 0 = 1 := by simp [f]
    exact hf0 ▸ (Dynamics.contDiff_coe_su2Exp.continuous.tendsto 0).comp hUk_zero
  have ht_rhs : Filter.Tendsto
      (fun k ↦ (su2Model x : Matrix (Fin 2) (Fin 2) ℂ) *
        (Dynamics.su2Exp (kamSeq α N U₀ k x).1 (kamSeq α N U₀ k x).2 :
          Matrix (Fin 2) (Fin 2) ℂ))
      Filter.atTop (𝓝 (su2Model x : Matrix (Fin 2) (Fin 2) ℂ)) := by
    simpa only [mul_one] using tendsto_const_nhds.mul ht_exp
  have heq_step : (fun k ↦ ((Dynamics.conjugateCocycle α (kamConjSeq α N U₀ k) A₀ x : TauCeti.SU2) :
      Matrix (Fin 2) (Fin 2) ℂ)) =
      fun k ↦ (su2Model x : Matrix (Fin 2) (Fin 2) ℂ) *
        (Dynamics.su2Exp (kamSeq α N U₀ k x).1 (kamSeq α N U₀ k x).2 :
          Matrix (Fin 2) (Fin 2) ℂ) := funext fun k ↦ by
    dsimp only [A₀]
    have hc := conjugateCocycle_kamConjSeq hdual N hU₀_sb hU₀_per (k := k)
      (fun j _ ↦ hU0_16 j) (fun j _ ↦ hB0_16 j) x
    rw [hc, Submonoid.coe_mul]
  exact tendsto_nhds_unique (heq_step ▸ ht_lhs) ht_rhs

end MatrixConvergence

/-- **Local normal form (Proposition 1)**: under `Dynamics.IsDualDC γ τ α`, every sufficiently small
`C^{r₀}` perturbation of `su2Model` can be smoothly conjugated to `su2Model * su2Exp 0 z` with
`‖z‖ < δ` for arbitrary `δ > 0`, together with the anti-commutation and complex-conjugation laws
of `Dynamics.su2AntiDiag`. -/
theorem localKam_normalForm_arbitrarily_small (γ τ : ℝ) :
    ∃ ε > 0, ∃ r₀ : ℕ, ∀ (α : ℝ) (U₀ : ℝ → ℝ × ℂ) (δ : ℝ),
      0 < δ → Dynamics.IsDualDC γ τ α → Dynamics.IsSmoothBounded U₀ →
      Function.Periodic U₀ 1 → Dynamics.cNorm r₀ U₀ < ε →
      ∃ (Φ : ℝ → TauCeti.SU2) (z : ℂ),
        Dynamics.IsSmoothPeriodicSU2 1 Φ ∧ ‖z‖ < δ ∧
        (∀ x : ℝ, Dynamics.conjugateCocycle α Φ
          (fun y ↦ su2Model y * Dynamics.su2Exp (U₀ y).1 (U₀ y).2) x =
          su2Model x * Dynamics.su2Exp 0 z) ∧
        (∀ x : ℝ, Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) x *
          Dynamics.su2AntiDiag⁻¹ = Dynamics.su2Geodesic (1 / 2) (-x)) ∧
        ((Dynamics.su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ) * Dynamics.su2Bracket 0 z *
          ((Dynamics.su2AntiDiag⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
          Dynamics.su2Bracket 0 (starRingEnd ℂ z)) := by
  obtain ⟨ε, hε, r₀, hred⟩ := localKam_exact_reducibility γ τ
  refine ⟨ε, hε, r₀, fun α U₀ δ hδ hdual hU₀_sb hU₀_per hsmall ↦ ?_⟩
  obtain ⟨Φ, hΦ, hconj⟩ := hred α U₀ hdual hU₀_sb hU₀_per hsmall
  exact ⟨Φ, 0, hΦ, by simpa using hδ, fun x ↦ by simpa using hconj x,
    fun x ↦ Dynamics.su2AntiDiag_conj_su2Geodesic (1 / 2) x, by simp⟩

end KAMConvergence

end Papers.arxiv_2602_08514
