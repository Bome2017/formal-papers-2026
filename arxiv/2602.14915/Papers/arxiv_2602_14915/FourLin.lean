module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Jerrum, "The antiferromagnetic Ising
   model beyond line graphs", arXiv:2602.14915, https://arxiv.org/abs/2602.14915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.Approximation.Hastad.Reduction
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
import Papers.arxiv_2602_14915.BoundedLabelCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.List.Filter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-occurrence MAX-E4LIN-2 hardness via constant-degree Label Cover

To formalize Lemma 1 (`lem:BK`, Berman–Karpinski 1999) unconditionally under standard Lean axioms,
we prove NP-hardness of `GapBoundedFourLin B (1 - δ) (1 / 2 + ε)`: systems of 4-variable parity
equations on distinct variables in which every variable appears in at most a fixed constant `B`
equations. Because 4-LIN equations are invariant under global spin flip, reducing to cubic MaxCut
via constant-size amplifiers yields a strictly polynomial-time reduction with gap `285 / 286`.

The proof has three self-contained stages:
1. **Constant-degree Label Cover**: Dinur's executable degree reduction (`Graph.degreeReduce` with
   `RotationMap.arithmeticExpanderRotate`) followed by `deloop`, `LabelCoverIncidence.reduce`, and
   `k`-fold parallel repetition (`LabelCoverRepetition.pow k`) produces Label Cover instances of
   uniformly bounded left/right degree (`≤ D_k`) and arbitrarily small soundness `η`.
2. **4-bit flip-invariant Håstad test (`linearCorr4`, `linearProb4`)**: testing
   `B f₁ ⊕ B (f₁ + f) ⊕ A g ⊕ A ((f ∘ π) + g + μ) = 0` on folded right tables `B` has completeness
   `1 - δ` and exact nonnegative Walsh–Fourier expansion
   `∑ T, (1 - 2δ)^#T * F̂_A(T)^2 * F̂_B(projectSet π T)^2`.
3. **Folded Long Code reduction (`reduce4`)**: emits 4-variable distinct parity equations with
   every variable occurring at most `B` times, proving `exists_GapBoundedFourLin_npHard`.
-/

public section

open Finset Cslib.BitString Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Cslib.PCP.Hastad
  Cslib.PCP.Hastad.Reduction Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

namespace Papers.arxiv_2602_14915

/-! ### Bounded-occurrence MAX-E4LIN-2 promise problem -/

/-- Number of equations in `F` in which variable `v` occurs. -/
@[expose] def varOcc (F : CSP Bool ℕ) (v : ℕ) : ℕ :=
  F.countP fun c => decide (v ∈ c.scope)

/-- Explicit formula for `varOcc`. -/
theorem varOcc_eq (F : CSP Bool ℕ) (v : ℕ) :
    varOcc F v = F.countP fun c => decide (v ∈ c.scope) := rfl

/-- A `CSP Bool ℕ` instance is a **`B`-bounded 4-LIN instance** if it is nonempty, every equation
has four distinct variables, and every variable occurs in at most `B` equations. -/
@[expose] def IsBoundedFourLin (B : ℕ) (F : CSP Bool ℕ) : Prop :=
  F ≠ [] ∧ (∀ c ∈ F, c.scope.length = 4 ∧ c.scope.Nodup) ∧ ∀ v : ℕ, varOcc F v ≤ B

/-- The gap problem **MAX-E4LIN-2 with bounded variable occurrences (`≤ B`)**: distinguishing
nonempty systems of 4-variable parity equations on distinct variables with every variable appearing
at most `B` times, of value `1 - unsatVal ≥ c` from those of value `≤ s`. -/
@[expose] noncomputable def GapBoundedFourLin (B : ℕ) (c s : ℝ) :
    PromiseProblem (CSP Bool ℕ) :=
  (PromiseProblem.gapMax (fun F => 1 - F.unsatVal CSP.paritySem) (fun _ => c) (fun _ => s)).restrict
    {F | IsBoundedFourLin B F}

theorem mem_yes_GapBoundedFourLin {B : ℕ} {c s : ℝ} {F : CSP Bool ℕ} :
    F ∈ (GapBoundedFourLin B c s).yes ↔
      IsBoundedFourLin B F ∧ c ≤ 1 - F.unsatVal CSP.paritySem := by
  simp only [GapBoundedFourLin, PromiseProblem.yes_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_yes_gapMax, Set.mem_ofPred_eq, and_comm]

theorem mem_no_GapBoundedFourLin {B : ℕ} {c s : ℝ} (hsc : s < c) {F : CSP Bool ℕ} :
    F ∈ (GapBoundedFourLin B c s).no ↔
      IsBoundedFourLin B F ∧ 1 - F.unsatVal CSP.paritySem ≤ s := by
  simp only [GapBoundedFourLin, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMax_of_lt (c := fun _ => c) (s := fun _ => s) hsc,
    Set.mem_ofPred_eq, and_comm]

/-! ### Stage 1: 4-bit flip-invariant Håstad linear test -/

section FourBitTest

variable {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- Correlation of the 4-bit flip-invariant Håstad test on projection `π : β → γ` at noise rate
`δ`: expected product of `±1` signs of `B f₁`, `B (f₁ + f)`, `A g`, and `A ((f ∘ π) + g + μ)`. -/
private noncomputable def linearCorr4 (π : β → γ) (δ : ℝ)
    (B : (γ → Bool) → Bool) (A : (β → Bool) → Bool) : ℝ :=
  𝔼 f₁ : γ → Bool, 𝔼 f : γ → Bool, 𝔼 g : β → Bool,
    bernoulliAverage δ fun μ =>
      signVal (B f₁) * signVal (B (f₁ + f)) *
        signVal (A g) * signVal (A ((f ∘ π) + g + μ))

/-- Acceptance probability of the 4-bit flip-invariant Håstad test. -/
private noncomputable def linearProb4 (π : β → γ) (δ : ℝ)
    (B : (γ → Bool) → Bool) (A : (β → Bool) → Bool) : ℝ :=
  𝔼 f₁ : γ → Bool, 𝔼 f : γ → Bool, 𝔼 g : β → Bool,
    bernoulliAverage δ fun μ =>
      if (B f₁ ^^ B (f₁ + f) ^^ A g ^^ A ((f ∘ π) + g + μ)) = false then 1 else 0

private theorem linearProb4_eq_add_linearCorr4 (π : β → γ) (δ : ℝ)
    (B : (γ → Bool) → Bool) (A : (β → Bool) → Bool) :
    linearProb4 π δ B A = 1 / 2 + 1 / 2 * linearCorr4 π δ B A := by
  have h (b₁ b₂ b₃ b₄ : Bool) :
      (if (b₁ ^^ b₂ ^^ b₃ ^^ b₄) = false then (1 : ℝ) else 0) =
        1 / 2 + 1 / 2 * (signVal b₁ * signVal b₂ * signVal b₃ * signVal b₄) := by
    cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> simp only [signVal] <;> norm_num
  simp only [linearProb4, linearCorr4, h, bernoulliAverage_add, bernoulliAverage_const,
    bernoulliAverage_const_mul, expect_add_distrib, Fintype.expect_const, mul_expect]

private theorem linearCorr4_longCode (π : β → γ) (δ : ℝ) (x : β) :
    linearCorr4 π δ (longCode (π x)) (longCode x) = 1 - 2 * δ := by
  have hsign (f₁ f : γ → Bool) (g μ : β → Bool) :
      signVal (longCode (π x) f₁) * signVal (longCode (π x) (f₁ + f)) *
        signVal (longCode x g) * signVal (longCode x ((f ∘ π) + g + μ)) = chi ℝ {x} μ := by
    rw [chi_singleton]
    change signVal (f₁ (π x)) * signVal (f₁ (π x) + f (π x)) *
      signVal (g x) * signVal (f (π x) + g x + μ x) = signVal (μ x)
    cases f₁ (π x) <;> cases f (π x) <;> cases g x <;> cases μ x <;>
      simp [signVal, Bool.add_eq_xor]
  simp only [linearCorr4, hsign, bernoulliAverage_chi, card_singleton, pow_one,
    Fintype.expect_const]

private theorem linearProb4_longCode (π : β → γ) (δ : ℝ) (x : β) :
    linearProb4 π δ (longCode (π x)) (longCode x) = 1 - δ := by
  rw [linearProb4_eq_add_linearCorr4, linearCorr4_longCode]
  ring

/-- Exact nonnegative Walsh–Fourier expansion of the 4-bit Håstad test correlation. -/
private theorem linearCorr4_eq_sum (π : β → γ) (δ : ℝ)
    (B : (γ → Bool) → Bool) (A : (β → Bool) → Bool) :
    linearCorr4 π δ B A =
      ∑ T : Finset β,
        (1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (A g)) T ^ 2 *
          fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2 := by
  have hδ : (1 - (1 - 2 * δ)) / 2 = δ := by ring
  have hinner (f₁ f : γ → Bool) (g : β → Bool) :
      (bernoulliAverage δ fun μ =>
          signVal (B f₁) * signVal (B (f₁ + f)) *
            signVal (A g) * signVal (A ((f ∘ π) + g + μ))) =
        (signVal (B f₁) * signVal (B (f₁ + f))) *
          (signVal (A g) * noiseOp (1 - 2 * δ) (fun h => signVal (A h)) ((f ∘ π) + g)) := by
    simp only [mul_assoc, bernoulliAverage_const_mul, noiseOp, hδ]
  have hconvA (f : γ → Bool) :
      (𝔼 g : β → Bool,
          signVal (A g) * noiseOp (1 - 2 * δ) (fun h => signVal (A h)) ((f ∘ π) + g)) =
        ∑ T : Finset β,
          (1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (A g)) T ^ 2 *
            chi ℝ (projectSet π T) f := by
    change convolution (fun g => signVal (A g))
      (noiseOp (1 - 2 * δ) (fun h => signVal (A h))) (f ∘ π) = _
    rw [← sum_fourierCoeff_mul_chi
      (convolution (fun g => signVal (A g)) (noiseOp (1 - 2 * δ) (fun h => signVal (A h))))
      (f ∘ π)]
    refine sum_congr rfl fun T _ => ?_
    rw [fourierCoeff_convolution, fourierCoeff_noiseOp, chi_comp_eq_chi_projectSet]
    ring
  have hconvB (f : γ → Bool) :
      (𝔼 f₁ : γ → Bool, signVal (B f₁) * signVal (B (f₁ + f))) =
        convolution (fun h => signVal (B h)) (fun h => signVal (B h)) f := by
    rw [convolution]
    refine expect_congr rfl fun f₁ _ => ?_
    rw [add_comm]
  have hstep1 :
      linearCorr4 π δ B A =
        𝔼 f : γ → Bool,
          convolution (fun h => signVal (B h)) (fun h => signVal (B h)) f *
            ∑ T : Finset β,
              (1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (A g)) T ^ 2 *
                chi ℝ (projectSet π T) f := by
    unfold linearCorr4
    simp_rw [hinner, ← mul_expect, hconvA]
    rw [expect_comm]
    refine expect_congr rfl fun f _ => ?_
    rw [← expect_mul, hconvB]
  rw [hstep1]
  simp_rw [mul_sum]
  rw [expect_sum_comm]
  refine sum_congr rfl fun T _ => ?_
  have hterm (f : γ → Bool) :
      convolution (fun h => signVal (B h)) (fun h => signVal (B h)) f *
          ((1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (A g)) T ^ 2 *
            chi ℝ (projectSet π T) f) =
        ((1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (A g)) T ^ 2) *
          (convolution (fun h => signVal (B h)) (fun h => signVal (B h)) f *
            chi ℝ (projectSet π T) f) := by ring
  simp_rw [hterm, ← mul_expect]
  change _ * fourierCoeff (convolution (fun h => signVal (B h)) (fun h => signVal (B h)))
      (projectSet π T) = _
  rw [fourierCoeff_convolution]
  ring

private theorem fourierCoeff_sq_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (B : (α → Bool) → Bool) (S : Finset α) :
    fourierCoeff (fun f => signVal (B f)) S ^ 2 ≤ 1 := by
  rw [← sum_fourierCoeff_sq_signVal B]
  exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ S)

/-- Direct soundness bound for the 4-bit Håstad test (no Cauchy–Schwarz required). -/
private theorem linearCorr4_le (π : β → γ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (k : ℕ) {B : (γ → Bool) → Bool} (hB : IsOdd B) (A : (β → Bool) → Bool) :
    linearCorr4 π δ B A ≤
      (1 - 2 * δ) ^ k +
        (k : ℝ) ^ 2 * ∑ x : β, spectralWeight k A x * spectralWeight k B (π x) := by
  have hρ0 : 0 ≤ 1 - 2 * δ := by linarith
  have hρ1 : 1 - 2 * δ ≤ 1 := by linarith
  rw [linearCorr4_eq_sum]
  have hsplit :
      (∑ T : Finset β,
        (1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (A g)) T ^ 2 *
          fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2) =
      (∑ T ∈ univ.filter (fun T : Finset β => #T < k),
        (1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (A g)) T ^ 2 *
          fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2) +
      (∑ T ∈ univ.filter (fun T : Finset β => ¬ #T < k),
        (1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (A g)) T ^ 2 *
          fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit, add_comm]
  have hhigh :
      (∑ T ∈ univ.filter (fun T : Finset β => ¬ #T < k),
        (1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (A g)) T ^ 2 *
          fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2) ≤ (1 - 2 * δ) ^ k := by
    calc _ ≤ ∑ T ∈ univ.filter (fun T : Finset β => ¬ #T < k),
              (1 - 2 * δ) ^ k * fourierCoeff (fun g => signVal (A g)) T ^ 2 := by
            refine sum_le_sum fun T hT => ?_
            have hTk : k ≤ #T := Nat.le_of_not_lt (mem_filter.1 hT).2
            have hpow : (1 - 2 * δ) ^ #T ≤ (1 - 2 * δ) ^ k :=
              pow_le_pow_of_le_one hρ0 hρ1 hTk
            have hB1 := fourierCoeff_sq_le_one B (projectSet π T)
            have h1 : (1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (A g)) T ^ 2 *
                fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2 ≤
                (1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (A g)) T ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hB1 (mul_nonneg (pow_nonneg hρ0 _) (sq_nonneg _))
            rw [mul_one] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right hpow (sq_nonneg _))
      _ ≤ ∑ T : Finset β, (1 - 2 * δ) ^ k * fourierCoeff (fun g => signVal (A g)) T ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
              mul_nonneg (pow_nonneg hρ0 _) (sq_nonneg _)
      _ = (1 - 2 * δ) ^ k := by rw [← mul_sum, sum_fourierCoeff_sq_signVal, mul_one]
  have hlow :
      (∑ T ∈ univ.filter (fun T : Finset β => #T < k),
        (1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (A g)) T ^ 2 *
          fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2) ≤
      (k : ℝ) ^ 2 * ∑ x : β, spectralWeight k A x * spectralWeight k B (π x) := by
    have hterm : ∀ T : Finset β,
        (if #T < k then
          (1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (A g)) T ^ 2 *
            fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2
        else 0) ≤
        (k : ℝ) ^ 2 * ∑ x : β,
          (if #T < k ∧ x ∈ T then fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T else 0) *
            spectralWeight k B (π x) := by
      intro T
      have hnn (x : β) : 0 ≤ (if #T < k ∧ x ∈ T then
          fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T else 0) * spectralWeight k B (π x) := by
        split_ifs
        · exact mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
            (spectralWeight_nonneg k B (π x))
        · simp
      split_ifs with hTk
      · by_cases hne : projectSet π T = ∅
        · rw [hne, hB.fourierCoeff_empty]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
          exact mul_nonneg (sq_nonneg _) (sum_nonneg fun x _ => hnn x)
        · obtain ⟨_, hy⟩ := nonempty_iff_ne_empty.2 hne
          obtain ⟨x₀, hx₀T, rfl⟩ := exists_mem_of_mem_projectSet hy
          have hposT : (0 : ℝ) < #T := by exact_mod_cast card_pos.2 ⟨x₀, hx₀T⟩
          have hA : fourierCoeff (fun g => signVal (A g)) T ^ 2 ≤
              (k : ℝ) * (fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T) := by
            rw [mul_div_assoc', le_div_iff₀' hposT]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hTk.le : (#T : ℝ) ≤ k)
              (sq_nonneg _)
          have hS_lt : #(projectSet π T) < k := (card_projectSet_le π T).trans_lt hTk
          have hposS : (0 : ℝ) < #(projectSet π T) := by exact_mod_cast card_pos.2 ⟨π x₀, hy⟩
          have hB_le : fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2 ≤
              (k : ℝ) * spectralWeight k B (π x₀) := by
            have hsingle : fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2 /
                #(projectSet π T) ≤ spectralWeight k B (π x₀) := by
              rw [spectralWeight]
              exact single_le_sum
                (f := fun S : Finset γ => fourierCoeff (fun f => signVal (B f)) S ^ 2 / #S)
                (fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
                (mem_filter.2 ⟨mem_univ _, hS_lt, hy⟩)
            calc fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2
                = #(projectSet π T) *
                    (fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2 /
                      #(projectSet π T)) := (mul_div_cancel₀ _ hposS.ne').symm
              _ ≤ (k : ℝ) * spectralWeight k B (π x₀) :=
                  mul_le_mul (by exact_mod_cast hS_lt.le) hsingle
                    (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg k)
          have hsingle : (fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T) *
              spectralWeight k B (π x₀) ≤ ∑ x : β,
                (if #T < k ∧ x ∈ T then fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T else 0) *
                  spectralWeight k B (π x) := by
            simpa [hTk, hx₀T] using single_le_sum (fun x _ => hnn x) (mem_univ x₀)
          have hpow1 : (1 - 2 * δ) ^ #T ≤ 1 := pow_le_one₀ hρ0 hρ1
          have hprod1 : (1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (A g)) T ^ 2 *
              fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2 ≤
              fourierCoeff (fun g => signVal (A g)) T ^ 2 *
                fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2 := by
            have h0 : 0 ≤ fourierCoeff (fun g => signVal (A g)) T ^ 2 *
                fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2 := by positivity
            calc _ = (1 - 2 * δ) ^ #T * (fourierCoeff (fun g => signVal (A g)) T ^ 2 *
                      fourierCoeff (fun f => signVal (B f)) (projectSet π T) ^ 2) := by ring
              _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hpow1 h0
              _ = _ := one_mul _
          nlinarith [mul_le_mul hA hB_le (sq_nonneg _) (by positivity), sq_nonneg (k : ℝ)]
      · exact mul_nonneg (sq_nonneg _) (sum_nonneg fun x _ => hnn x)
    rw [sum_filter]
    calc _ ≤ ∑ T : Finset β, (k : ℝ) ^ 2 * ∑ x : β,
              (if #T < k ∧ x ∈ T then fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T else 0) *
                spectralWeight k B (π x) := sum_le_sum fun T _ => hterm T
      _ = (k : ℝ) ^ 2 * ∑ x : β, spectralWeight k A x * spectralWeight k B (π x) := by
            rw [← mul_sum, sum_comm]
            congr 1
            refine sum_congr rfl fun x _ => ?_
            rw [← sum_mul]
            congr 1
            rw [spectralWeight, sum_filter]
  exact add_le_add hhigh hlow

end FourBitTest

section GraphFourBitTest

variable {β γ : Type} [Fintype β] [DecidableEq β] [Nonempty β]
  [Fintype γ] [DecidableEq γ] [Nonempty γ]

private noncomputable def graphLinearCorr4 (g : Cslib.PCP.Encoded.Graph (β → γ)) (δ : ℝ)
    (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool) : ℝ :=
  𝔼 i : Fin g.edges.length,
    linearCorr4 (g.edges.get i).constraint δ (B (g.edges.get i).dst) (A (g.edges.get i).src)

private noncomputable def graphLinearProb4 (g : Cslib.PCP.Encoded.Graph (β → γ)) (δ : ℝ)
    (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool) : ℝ :=
  𝔼 i : Fin g.edges.length,
    linearProb4 (g.edges.get i).constraint δ (B (g.edges.get i).dst) (A (g.edges.get i).src)

omit [Nonempty β] [Nonempty γ] in
private theorem graphLinearProb4_eq_add {g : Cslib.PCP.Encoded.Graph (β → γ)} (hg : g.edges ≠ [])
    (δ : ℝ) (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool) :
    graphLinearProb4 g δ B A = 1 / 2 + 1 / 2 * graphLinearCorr4 g δ B A := by
  have hne : (univ : Finset (Fin g.edges.length)).Nonempty :=
    univ_nonempty_iff.2 ⟨⟨0, List.length_pos_of_ne_nil hg⟩⟩
  simp only [graphLinearProb4, graphLinearCorr4, linearProb4_eq_add_linearCorr4,
    expect_add_distrib, expect_const hne, ← mul_expect]

omit [Nonempty β] [Nonempty γ] in
private theorem graphLinearProb4_longCode {g : Cslib.PCP.Encoded.Graph (β → γ)} (hg : g.edges ≠ [])
    (δ : ℝ) {ℓ : ℕ → β} {r : ℕ → γ} (hℓr : ∀ d ∈ g.edges, d.constraint (ℓ d.src) = r d.dst) :
    (∀ w, IsOdd (longCode (r w))) ∧
      graphLinearProb4 g δ (fun w => longCode (r w)) (fun u => longCode (ℓ u)) = 1 - δ := by
  have hne : (univ : Finset (Fin g.edges.length)).Nonempty :=
    univ_nonempty_iff.2 ⟨⟨0, List.length_pos_of_ne_nil hg⟩⟩
  refine ⟨fun w => isOdd_longCode (r w), ?_⟩
  unfold graphLinearProb4
  have hterm (i : Fin g.edges.length) :
      linearProb4 (g.edges.get i).constraint δ
        (longCode (r (g.edges.get i).dst)) (longCode (ℓ (g.edges.get i).src)) = 1 - δ := by
    rw [← hℓr (g.edges.get i) (List.get_mem _ _), linearProb4_longCode]
  simp only [hterm, expect_const hne]

omit [Fintype β] [DecidableEq β] [Nonempty β] [Fintype γ] [Nonempty γ] in
private theorem sum_satisfies_le_unsatVal' (g : Cslib.PCP.Encoded.Graph (β → γ))
    (ℓ : ℕ → β) (r : ℕ → γ) :
    (∑ i : Fin g.edges.length,
      if (g.edges.get i).constraint (ℓ (g.edges.get i).src) = r (g.edges.get i).dst then (1 : ℝ)
      else 0) ≤
    g.edges.length * (1 - (g.toGraph projectionEval).unsatVal) := by
  let σ : ℕ → β × γ := fun v => (ℓ v, r v)
  have hsum :
      (∑ i : Fin g.edges.length,
        if (g.edges.get i).constraint (ℓ (g.edges.get i).src) = r (g.edges.get i).dst then (1 : ℝ)
        else 0) + #((g.toGraph projectionEval).unsatEdges σ) = g.edges.length := by
    have h1 : ∑ i : Fin g.edges.length,
        ((if (g.edges.get i).constraint (ℓ (g.edges.get i).src) = r (g.edges.get i).dst then (1 : ℝ)
          else 0) + (if i ∈ (g.toGraph projectionEval).unsatEdges σ then 1 else 0)) =
        ∑ _ : Fin g.edges.length, (1 : ℝ) :=
      sum_congr rfl fun i _ => by
        simp only [ConstraintGraph.mem_unsatEdges, satisfies_toGraph_projectionEval_iff, σ]
        split_ifs <;> ring
    simpa only [sum_add_distrib, sum_boole, filter_mem_eq_inter, univ_inter, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using h1
  have hcard := (g.toGraph projectionEval).card_mul_unsatFrac σ
  simp only [Fintype.card_fin] at hcard
  linarith [hcard ▸ mul_le_mul_of_nonneg_left ((g.toGraph projectionEval).unsatVal_le σ)
    (Nat.cast_nonneg g.edges.length)]

private theorem graphLinearCorr4_le (g : Cslib.PCP.Encoded.Graph (β → γ)) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (k : ℕ) {B : ℕ → (γ → Bool) → Bool}
    (hB : ∀ w, IsOdd (B w)) (A : ℕ → (β → Bool) → Bool) :
    graphLinearCorr4 g δ B A ≤
      (1 - 2 * δ) ^ k + (k : ℝ) ^ 2 * (1 - (g.toGraph projectionEval).unsatVal) := by
  have hρ0 : 0 ≤ 1 - 2 * δ := by linarith
  have hunsat1 : (g.toGraph projectionEval).unsatVal ≤ 1 :=
    (g.toGraph projectionEval).unsatVal_le_one
  rcases g.edges.eq_nil_or_concat with hnil | ⟨l, d, hconcat⟩
  · have hempty : IsEmpty (Fin g.edges.length) := by simp [hnil]
    rw [show graphLinearCorr4 g δ B A = 0 by simp [graphLinearCorr4]]
    positivity
  · have hm_pos : (0 : ℝ) < g.edges.length := by
      rw [hconcat, List.length_concat]; positivity
    rw [graphLinearCorr4, Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ hm_pos]
    obtain ⟨ℓ, r, hℓr⟩ := exists_labelling_of_spectralWeight g k B A
    have hsw := hℓr.trans (sum_satisfies_le_unsatVal' g ℓ r)
    calc (∑ i : Fin g.edges.length,
            linearCorr4 (g.edges.get i).constraint δ
              (B (g.edges.get i).dst) (A (g.edges.get i).src))
        ≤ ∑ i : Fin g.edges.length,
            ((1 - 2 * δ) ^ k + (k : ℝ) ^ 2 * ∑ x : β,
              spectralWeight k (A (g.edges.get i).src) x *
                spectralWeight k (B (g.edges.get i).dst) ((g.edges.get i).constraint x)) :=
          sum_le_sum fun i _ =>
            linearCorr4_le (g.edges.get i).constraint hδ0 hδ1 k
              (hB (g.edges.get i).dst) (A (g.edges.get i).src)
      _ = g.edges.length * (1 - 2 * δ) ^ k +
            (k : ℝ) ^ 2 * ∑ i : Fin g.edges.length, ∑ x : β,
              spectralWeight k (A (g.edges.get i).src) x *
                spectralWeight k (B (g.edges.get i).dst) ((g.edges.get i).constraint x) := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
      _ ≤ g.edges.length * (1 - 2 * δ) ^ k +
            (k : ℝ) ^ 2 * (g.edges.length * (1 - (g.toGraph projectionEval).unsatVal)) := by
          gcongr
      _ = ((1 - 2 * δ) ^ k + (k : ℝ) ^ 2 * (1 - (g.toGraph projectionEval).unsatVal)) *
            g.edges.length := by ring

/-- Dichotomy for the 4-bit Håstad test against `GapLabelCover`: for every `ε > 0` and
`0 < δ < 1 / 2`, there is a soundness threshold `η ∈ (0, 1)` (independent of `β, γ`). -/
private theorem gapLabelCover_dichotomy4 {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ {β γ : Type} [Fintype β] [DecidableEq β] [Nonempty β]
        [Fintype γ] [DecidableEq γ] [Nonempty γ]
        {g : Cslib.PCP.Encoded.Graph (β → γ)}, g.edges ≠ [] →
        (g ∈ (GapLabelCover β γ 1 η).yes →
          ∃ (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool),
            (∀ w, IsOdd (B w)) ∧ graphLinearProb4 g δ B A = 1 - δ) ∧
        (g ∈ (GapLabelCover β γ 1 η).no →
          ∀ (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool),
            (∀ w, IsOdd (B w)) → graphLinearProb4 g δ B A ≤ 1 / 2 + ε) := by
  have hρ0 : 0 < 1 - 2 * δ := by linarith
  have hρ1 : 1 - 2 * δ < 1 := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hρ1
  let η : ℝ := min (1 / 2) (ε / ((k : ℝ) ^ 2 + 1))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨η, hη0, hη1, fun {β γ} _ _ _ _ _ _ {g} hg => ⟨fun hyes => ?_, fun hno B A hB => ?_⟩⟩
  · rw [GapLabelCover, PromiseProblem.mem_yes_gapMax] at hyes
    have hsat : (g.toGraph projectionEval).Satisfiable :=
      (ConstraintGraph.unsatVal_eq_zero_iff _).1
        (le_antisymm (by linarith) (g.toGraph projectionEval).unsatVal_nonneg)
    obtain ⟨ℓ, r, hℓr⟩ := (satisfiable_toGraph_projectionEval_iff g).1 hsat
    exact ⟨fun w => longCode (r w), fun u => longCode (ℓ u),
      graphLinearProb4_longCode hg δ hℓr⟩
  · rw [GapLabelCover, PromiseProblem.mem_no_gapMax_of_lt hη1] at hno
    rw [graphLinearProb4_eq_add hg]
    have hcorr := graphLinearCorr4_le g hδ0.le hδ1.le k hB A
    have hη_le : η ≤ ε / ((k : ℝ) ^ 2 + 1) := min_le_right _ _
    have hval_le : 1 - (g.toGraph projectionEval).unsatVal ≤ ε / ((k : ℝ) ^ 2 + 1) :=
      hno.trans hη_le
    have hprod : (k : ℝ) ^ 2 * (1 - (g.toGraph projectionEval).unsatVal) ≤ ε := by
      have h1 : (k : ℝ) ^ 2 * (1 - (g.toGraph projectionEval).unsatVal) ≤
          (k : ℝ) ^ 2 * (ε / ((k : ℝ) ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left hval_le (sq_nonneg _)
      have h2 : (k : ℝ) ^ 2 * (ε / ((k : ℝ) ^ 2 + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      exact h1.trans h2
    linarith

end GraphFourBitTest

/-! ### Stage 2: Folded 4-bit Long Code reduction -/

section Reduction4

private def trivialEq4 : Constraint Bool ℕ := ⟨false, [0, 1, 2, 3]⟩

private def edgeEquations4 {β γ : Type} [Fintype β] [Fintype γ] {m : ℕ}
    (T : Tables β γ m) (d : Edge (β → γ)) : CSP Bool ℕ :=
  (T.rightQueries.filter fun f =>
    decide (f ≠ (fun _ => false) ∧ f ≠ (fun _ => true))).flatMap fun f =>
    T.rightQueries.flatMap fun f₁ =>
      (T.noiseDigits.filter fun r => decide (f ∘ d.constraint ≠ noiseMask r)).flatMap fun r =>
        T.leftQueries.map fun g =>
          ⟨f T.pivot,
            [rightVar d.dst (T.rightIdx (foldArg T.pivot f₁)),
             rightVar d.dst (T.rightIdx (foldArg T.pivot (f₁ + f))),
             leftVar d.src (T.leftIdx g),
             leftVar d.src (T.leftIdx ((f ∘ d.constraint) + g + noiseMask r))]⟩

private def reduce4 {β γ : Type} [Fintype β] [Fintype γ] {m : ℕ}
    (T : Tables β γ m) (g : Cslib.PCP.Encoded.Graph (β → γ)) : CSP Bool ℕ :=
  if g.edges.isEmpty then [trivialEq4] else g.edges.flatMap (edgeEquations4 T)

private theorem reduce4_of_edges_nil {β γ : Type} [Fintype β] [Fintype γ] {m : ℕ}
    (T : Tables β γ m) {g : Cslib.PCP.Encoded.Graph (β → γ)} (hg : g.edges = []) :
    reduce4 T g = [trivialEq4] := by
  simp [reduce4, hg]

private theorem reduce4_of_edges_ne_nil {β γ : Type} [Fintype β] [Fintype γ]
    {m : ℕ} (T : Tables β γ m) {g : Cslib.PCP.Encoded.Graph (β → γ)} (hg : g.edges ≠ []) :
    reduce4 T g = g.edges.flatMap (edgeEquations4 T) := by
  have he : g.edges.isEmpty = false := by
    cases h : g.edges with
    | nil => exact (hg h).elim
    | cons _ _ => rfl
  simp [reduce4, he]

private theorem rightVar_ne_leftVar' (w i u j : ℕ) : rightVar w i ≠ leftVar u j := by
  simp only [rightVar, leftVar]; omega

private theorem rightVar_inj' {w₁ i₁ w₂ i₂ : ℕ} (h : rightVar w₁ i₁ = rightVar w₂ i₂) :
    w₁ = w₂ ∧ i₁ = i₂ := by
  simp only [rightVar] at h
  exact Nat.pair_eq_pair.1 (by omega)

private theorem leftVar_inj' {u₁ i₁ u₂ i₂ : ℕ} (h : leftVar u₁ i₁ = leftVar u₂ i₂) :
    u₁ = u₂ ∧ i₁ = i₂ := by
  simp only [leftVar] at h
  exact Nat.pair_eq_pair.1 (by omega)

private theorem foldArg_ne_add {γ : Type} (y₀ : γ) (f₁ f : γ → Bool)
    (h0 : f ≠ fun _ => false) (h1 : f ≠ fun _ => true) :
    foldArg y₀ f₁ ≠ foldArg y₀ (f₁ + f) := by
  intro heq
  unfold foldArg at heq
  cases ha : f₁ y₀ <;> cases hb : (f₁ + f) y₀
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at heq
    apply h0; funext y
    have hy := congrFun heq y
    simp only [Pi.add_apply] at hy
    cases h1' : f₁ y <;> cases h2' : f y <;> simp [h1', h2', Bool.add_eq_xor] at hy ⊢
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at heq
    apply h1; funext y
    have hy := congrFun heq y
    simp only [Pi.add_apply] at hy
    cases h1' : f₁ y <;> cases h2' : f y <;> simp [h1', h2', Bool.add_eq_xor] at hy ⊢
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at heq
    apply h1; funext y
    have hy := congrFun heq y
    simp only [Pi.add_apply] at hy
    cases h1' : f₁ y <;> cases h2' : f y <;> simp [h1', h2', Bool.add_eq_xor] at hy ⊢
  · simp only [ha, hb, ↓reduceIte] at heq
    apply h0; funext y
    have hy := congrFun heq y
    simp only [Pi.add_apply] at hy
    cases h1' : f₁ y <;> cases h2' : f y <;> simp [h1', h2', Bool.add_eq_xor] at hy ⊢

private theorem scopes_reduce4 {β γ : Type} [Fintype β] [Fintype γ] {m : ℕ}
    {T : Tables β γ m} (hT : T.Valid) (g : Cslib.PCP.Encoded.Graph (β → γ)) :
    ∀ c ∈ reduce4 T g, c.scope.length = 4 ∧ c.scope.Nodup := by
  intro c hc
  by_cases hg : g.edges = []
  · rw [reduce4_of_edges_nil T hg] at hc
    rw [List.mem_singleton.1 hc]
    decide
  · rw [reduce4_of_edges_ne_nil T hg] at hc
    obtain ⟨d, _, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨f, hf, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨f₁, _, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨r, hr, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨g', _, rfl⟩ := List.mem_map.1 hc
    obtain ⟨hf0, hf1⟩ := of_decide_eq_true (List.mem_filter.1 hf).2
    have hne : f ∘ d.constraint ≠ noiseMask r := of_decide_eq_true (List.mem_filter.1 hr).2
    refine ⟨rfl, ?_⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨fun h => foldArg_ne_add T.pivot f₁ f hf0 hf1
        (hT.rightIdx_injective (rightVar_inj' h).2),
      rightVar_ne_leftVar' _ _ _ _, rightVar_ne_leftVar' _ _ _ _⟩,
      ⟨rightVar_ne_leftVar' _ _ _ _, rightVar_ne_leftVar' _ _ _ _⟩,
      fun heq => hne ?_⟩
    have hidx : g' = (f ∘ d.constraint) + g' + noiseMask r :=
      hT.leftIdx_injective (leftVar_inj' heq).2
    funext x
    have hx := congrFun hidx x
    simp only [Pi.add_apply] at hx
    cases h1 : g' x <;> cases h2 : f (d.constraint x) <;> cases h3 : noiseMask r x <;>
      simp [h1, h2, h3, Bool.add_eq_xor] at hx ⊢

private theorem eval_emitted4_eq {β γ : Type} {m : ℕ}
    (T : Tables β γ m) (σ : ℕ → Bool) (d : Edge (β → γ)) (f₁ f : γ → Bool)
    (r : β → Fin m) (g' : β → Bool) :
    Constraint.eval CSP.paritySem σ
      ⟨f T.pivot,
        [rightVar d.dst (T.rightIdx (foldArg T.pivot f₁)),
         rightVar d.dst (T.rightIdx (foldArg T.pivot (f₁ + f))),
         leftVar d.src (T.leftIdx g'),
         leftVar d.src (T.leftIdx ((f ∘ d.constraint) + g' + noiseMask r))]⟩ =
      decide ((decodeRight T σ d.dst f₁ ^^ decodeRight T σ d.dst (f₁ + f) ^^
        decodeLeft T σ d.src g' ^^
        decodeLeft T σ d.src ((f ∘ d.constraint) + g' + noiseMask r)) = false) := by
  have hfold (h : γ → Bool) : decodeRight T σ d.dst h =
      (σ (rightVar d.dst (T.rightIdx (foldArg T.pivot h))) ^^ h T.pivot) := by
    simp only [decodeRight, foldTable, foldArg]
    cases h T.pivot <;> simp
  have hadd : (f₁ + f) T.pivot = (f₁ T.pivot ^^ f T.pivot) := rfl
  simp only [Constraint.eval, List.map_cons, List.map_nil, CSP.paritySem, hfold, hadd, decodeLeft,
    List.foldl_cons, List.foldl_nil]
  cases σ (rightVar d.dst (T.rightIdx (foldArg T.pivot f₁))) <;>
    cases σ (rightVar d.dst (T.rightIdx (foldArg T.pivot (f₁ + f)))) <;>
    cases f₁ T.pivot <;> cases f T.pivot <;>
    cases σ (leftVar d.src (T.leftIdx g')) <;>
    cases σ (leftVar d.src (T.leftIdx ((f ∘ d.constraint) + g' + noiseMask r))) <;>
    rfl

private noncomputable def encodeTables4 {β γ : Type} {m : ℕ} (T : Tables β γ m)
    (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool) (v : ℕ) : Bool :=
  if v % 2 = 0 then
    let p := Nat.unpair (v / 2)
    B p.1 (Function.invFun T.rightIdx p.2)
  else
    let p := Nat.unpair (v / 2)
    A p.1 (Function.invFun T.leftIdx p.2)

private theorem decodeRight_encodeTables4 {β γ : Type} {m : ℕ} {T : Tables β γ m}
    (hT : T.Valid) {B : ℕ → (γ → Bool) → Bool} (hB : ∀ w, IsOdd (B w))
    (A : ℕ → (β → Bool) → Bool) (w : ℕ) :
    decodeRight T (encodeTables4 T B A) w = B w := by
  have hraw : (fun f => encodeTables4 T B A (rightVar w (T.rightIdx f))) = B w := by
    funext f
    simp only [encodeTables4, rightVar, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_right _ (by norm_num : 0 < 2), Nat.unpair_pair,
      Function.leftInverse_invFun hT.rightIdx_injective f]
  simpa only [decodeRight, hraw] using (hB w).foldTable_eq T.pivot

private theorem decodeLeft_encodeTables4 {β γ : Type} {m : ℕ} {T : Tables β γ m}
    (hT : T.Valid) (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool) (u : ℕ) :
    decodeLeft T (encodeTables4 T B A) u = A u := by
  funext g
  have hmod : (2 * Nat.pair u (T.leftIdx g) + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * Nat.pair u (T.leftIdx g) + 1) / 2 = Nat.pair u (T.leftIdx g) := by omega
  simp only [decodeLeft, encodeTables4, leftVar, hmod, ↓reduceIte, hdiv, Nat.unpair_pair,
    Function.leftInverse_invFun hT.leftIdx_injective g]

section Counting4

variable {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

private theorem sum_noiseMask_eq_bernoulliWeight' {m : ℕ} (hm : 0 < m) (P : β → Bool) :
    ∑ r : β → Fin m, (if noiseMask r = P then (1 : ℝ) else 0) =
      (m : ℝ) ^ Fintype.card β * bernoulliWeight (1 / (m : ℝ)) P := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hdigit (b : Bool) :
      ∑ r : Fin m, (if decide ((r : ℕ) = 0) = b then (1 : ℝ) else 0) =
        (m : ℝ) * if b then 1 / (m : ℝ) else 1 - 1 / (m : ℝ) := by
    have hzero : ∑ r : Fin m, (if (r : ℕ) = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
      · simp
      · intro r _ hr
        have hne : (r : ℕ) ≠ 0 := fun h => hr (Fin.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    cases b
    · have hnot (r : Fin m) :
          (if decide ((r : ℕ) = 0) = false then (1 : ℝ) else 0) =
            1 - if (r : ℕ) = 0 then 1 else 0 := by
        by_cases h : (r : ℕ) = 0 <;> simp [h]
      simp only [hnot, Finset.sum_sub_distrib, hzero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Bool.false_eq_true, ↓reduceIte]
      field_simp
    · simp only [decide_eq_true_eq, hzero, ↓reduceIte]; field_simp
  simp only [noiseMask, funext_iff, ← Fintype.prod_boole, bernoulliWeight]
  rw [← Fintype.prod_sum fun x (r : Fin m) =>
    if decide ((r : ℕ) = 0) = P x then (1 : ℝ) else 0]
  simp only [hdigit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

private theorem expect_noiseMask_eq_bernoulliAverage' {m : ℕ} (hm : 0 < m)
    (F : (β → Bool) → ℝ) :
    (𝔼 r : β → Fin m, F (noiseMask r)) = bernoulliAverage (1 / (m : ℝ)) F := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hfiber : ∑ r : β → Fin m, F (noiseMask r) =
      ∑ P : β → Bool, (∑ r : β → Fin m, if noiseMask r = P then (1 : ℝ) else 0) * F P := by
    simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rw [Fintype.expect_eq_sum_div_card, hfiber, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    div_eq_mul_inv, Finset.sum_mul, bernoulliAverage]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [sum_noiseMask_eq_bernoulliWeight' hm P]
  field_simp

omit [DecidableEq β] in
private theorem bernoulliWeight_inv_le' {m : ℕ} (hm : 2 ≤ m) (P : β → Bool) :
    bernoulliWeight (1 / (m : ℝ)) P ≤ (1 - 1 / (m : ℝ)) ^ Fintype.card β := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hinv_nn : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have hinv_le : 1 / (m : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [le_sub_iff_add_le, show 1 / (m : ℝ) + 1 / (m : ℝ) = 2 / (m : ℝ) by ring, div_le_one hm0]
    exact hm2
  rw [bernoulliWeight_eq_pow_mul_pow]
  have hsub : 0 ≤ 1 - 1 / (m : ℝ) := le_trans hinv_nn hinv_le
  have hpow : (1 / (m : ℝ)) ^ weight P ≤ (1 - 1 / (m : ℝ)) ^ weight P :=
    pow_le_pow_left₀ hinv_nn hinv_le _
  calc (1 / (m : ℝ)) ^ weight P * (1 - 1 / (m : ℝ)) ^ (Fintype.card β - weight P)
      ≤ (1 - 1 / (m : ℝ)) ^ weight P * (1 - 1 / (m : ℝ)) ^ (Fintype.card β - weight P) :=
        mul_le_mul_of_nonneg_right hpow (pow_nonneg hsub _)
    _ = (1 - 1 / (m : ℝ)) ^ (weight P + (Fintype.card β - weight P)) := (pow_add _ _ _).symm
    _ = (1 - 1 / (m : ℝ)) ^ Fintype.card β := by rw [Nat.add_sub_of_le (weight_le P)]

private theorem sum_map_filter_eq_sum_map_ite {α : Type*} (l : List α) (p : α → Bool)
    (F : α → ℕ) :
    ((l.filter p).map F).sum = (l.map fun x => if p x then F x else 0).sum := by
  induction l with
  | nil => simp
  | cons a ls ih =>
    cases hp : p a <;> simp [hp, ih]

private theorem sum_map_eq_univ_sum' {α : Type*} [Fintype α] {l : List α}
    (hnd : l.Nodup) (hmem : ∀ x, x ∈ l) (F : α → ℕ) :
    (l.map F).sum = ∑ x : α, F x := by
  classical
  have hfin : l.toFinset = Finset.univ := Finset.ext fun x => by simp [hmem x]
  rw [← hfin, List.sum_toFinset _ hnd]

private theorem countP_eq_sum_map' {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = (l.map fun x => if p x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    cases p a <;> simp [Nat.add_comm]

private theorem list_sum_map_eq_fin_sum' {α : Type*} (l : List α) (F : α → ℕ) :
    (l.map F).sum = ∑ i : Fin l.length, F (l.get i) := by
  induction l with
  | nil => simp
  | cons a ls ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ fun i : Fin (ls.length + 1) => F ((a :: ls).get i)).symm

private def quadsPerEdge (β' γ' : Type) [Fintype β'] [DecidableEq β']
    [Fintype γ'] [DecidableEq γ'] (m : ℕ) : ℕ :=
  Fintype.card (γ' → Bool) * Fintype.card (γ' → Bool) *
    Fintype.card (β' → Fin m) * Fintype.card (β' → Bool)

private theorem quadsPerEdge_pos {m : ℕ} (hm : 0 < m) : 0 < quadsPerEdge β γ m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simp only [quadsPerEdge]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
    Fintype.card_pos) Fintype.card_pos

private def edgeAllSat4 (d : Edge (β → γ)) (m : ℕ)
    (B : (γ → Bool) → Bool) (A : (β → Bool) → Bool) : ℕ :=
  ∑ f : γ → Bool, ∑ f₁ : γ → Bool, ∑ r : β → Fin m, ∑ g' : β → Bool,
    if (B f₁ ^^ B (f₁ + f) ^^ A g' ^^ A ((f ∘ d.constraint) + g' + noiseMask r)) = false
    then 1 else 0

private def edgeDropped4 (d : Edge (β → γ)) (m : ℕ) : ℕ :=
  ∑ f : γ → Bool, ∑ _f₁ : γ → Bool, ∑ r : β → Fin m, ∑ _g' : β → Bool,
    if (f = (fun _ => false) ∨ f = (fun _ => true) ∨ f ∘ d.constraint = noiseMask r)
    then 1 else 0

private theorem edgeAllSat4_eq_mul_linearProb4 {m : ℕ} (hm : 0 < m) (d : Edge (β → γ))
    (B : (γ → Bool) → Bool) (A : (β → Bool) → Bool) :
    (edgeAllSat4 d m B A : ℝ) =
      (quadsPerEdge β γ m : ℝ) * linearProb4 d.constraint (1 / (m : ℝ)) B A := by
  have hpos : (quadsPerEdge β γ m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (quadsPerEdge_pos (β := β) (γ := γ) hm).ne'
  rw [linearProb4]
  have hstep :
      (𝔼 f₁ : γ → Bool, 𝔼 f : γ → Bool, 𝔼 g' : β → Bool, bernoulliAverage (1 / (m : ℝ)) fun μ =>
        if (B f₁ ^^ B (f₁ + f) ^^ A g' ^^ A ((f ∘ d.constraint) + g' + μ)) = false
        then (1 : ℝ) else 0) =
      (𝔼 f : γ → Bool, 𝔼 f₁ : γ → Bool, 𝔼 r : β → Fin m, 𝔼 g' : β → Bool,
        if (B f₁ ^^ B (f₁ + f) ^^ A g' ^^ A ((f ∘ d.constraint) + g' + noiseMask r)) = false
        then (1 : ℝ) else 0) := by
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun f _ => Finset.expect_congr rfl fun f₁ _ => ?_
    simp_rw [← expect_noiseMask_eq_bernoulliAverage' hm]
    rw [Finset.expect_comm]
  rw [hstep]
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, div_div,
    edgeAllSat4, quadsPerEdge, Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  have hcard : (Fintype.card (β → Bool) : ℝ) * Fintype.card (β → Fin m) *
      Fintype.card (γ → Bool) * Fintype.card (γ → Bool) =
      (Fintype.card (γ → Bool) : ℝ) * Fintype.card (γ → Bool) *
        Fintype.card (β → Fin m) * Fintype.card (β → Bool) := by ring
  have hcard_pos : (Fintype.card (β → Bool) : ℝ) * Fintype.card (β → Fin m) *
      Fintype.card (γ → Bool) * Fintype.card (γ → Bool) ≠ 0 := by
    rw [hcard]; simpa [quadsPerEdge] using hpos
  rw [hcard]
  field_simp [show (Fintype.card (γ → Bool) : ℝ) * Fintype.card (γ → Bool) *
    Fintype.card (β → Fin m) * Fintype.card (β → Bool) ≠ 0 by
      simpa [quadsPerEdge] using hpos]

private theorem edgeDropped4_le {m : ℕ} (hm : 2 ≤ m) (d : Edge (β → γ)) :
    (edgeDropped4 d m : ℝ) ≤
      ((2 : ℝ) / Fintype.card (γ → Bool) + (1 - 1 / (m : ℝ)) ^ Fintype.card β) *
        (quadsPerEdge β γ m : ℝ) := by
  have hm0 : 0 < m := by omega
  have hconst : ∑ f : γ → Bool,
      (if f = (fun _ => false) ∨ f = (fun _ => true) then (1 : ℝ) else 0) ≤ 2 := by
    calc _ ≤ ∑ f : γ → Bool,
              ((if f = (fun _ => false) then (1 : ℝ) else 0) +
                (if f = (fun _ => true) then (1 : ℝ) else 0)) := by
            refine Finset.sum_le_sum fun f _ => ?_
            by_cases h1 : f = (fun _ => false) <;> by_cases h2 : f = (fun _ => true) <;>
              simp [h1, h2] <;> split_ifs <;> norm_num
      _ = 2 := by simp [Finset.sum_add_distrib]; norm_num
  have hnoise (f : γ → Bool) :
      ∑ r : β → Fin m, (if f ∘ d.constraint = noiseMask r then (1 : ℝ) else 0) ≤
        (m : ℝ) ^ Fintype.card β * (1 - 1 / (m : ℝ)) ^ Fintype.card β := by
    have heq : (∑ r : β → Fin m, if f ∘ d.constraint = noiseMask r then (1 : ℝ) else 0) =
        ∑ r : β → Fin m, if noiseMask r = f ∘ d.constraint then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun r _ => by simp only [eq_comm]
    rw [heq, sum_noiseMask_eq_bernoulliWeight' hm0 (f ∘ d.constraint)]
    exact mul_le_mul_of_nonneg_left (bernoulliWeight_inv_le' hm _) (by positivity)
  have hsplit : (edgeDropped4 d m : ℝ) ≤
      (∑ f : γ → Bool, ∑ _f₁ : γ → Bool, ∑ _r : β → Fin m, ∑ _g' : β → Bool,
        if f = (fun _ => false) ∨ f = (fun _ => true) then (1 : ℝ) else 0) +
      (∑ f : γ → Bool, ∑ _f₁ : γ → Bool, ∑ r : β → Fin m, ∑ _g' : β → Bool,
        if f ∘ d.constraint = noiseMask r then (1 : ℝ) else 0) := by
    simp only [edgeDropped4, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun f₁ _ =>
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun g' _ => ?_
    by_cases h1 : f = (fun _ => false) ∨ f = (fun _ => true) <;>
      by_cases h2 : f ∘ d.constraint = noiseMask r <;> simp [h1, h2]
  have hpart1 :
      (∑ f : γ → Bool, ∑ _f₁ : γ → Bool, ∑ _r : β → Fin m, ∑ _g' : β → Bool,
        if f = (fun _ => false) ∨ f = (fun _ => true) then (1 : ℝ) else 0) ≤
      ((2 : ℝ) / Fintype.card (γ → Bool)) * (quadsPerEdge β γ m : ℝ) := by
    have hcard_pos : (0 : ℝ) < Fintype.card (γ → Bool) := Nat.cast_pos.2 Fintype.card_pos
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    simp only [quadsPerEdge, Nat.cast_mul]
    have hrew : (Fintype.card (γ → Bool) : ℝ) *
        ((Fintype.card (β → Fin m) : ℝ) * ((Fintype.card (β → Bool) : ℝ) *
          ∑ f : γ → Bool, if f = (fun _ => false) ∨ f = (fun _ => true) then (1 : ℝ) else 0)) ≤
        (Fintype.card (γ → Bool) : ℝ) *
          ((Fintype.card (β → Fin m) : ℝ) * ((Fintype.card (β → Bool) : ℝ) * 2)) := by
      gcongr
    have hrhs : (2 : ℝ) / (Fintype.card (γ → Bool) : ℝ) *
        ((Fintype.card (γ → Bool) : ℝ) * (Fintype.card (γ → Bool) : ℝ) *
          (Fintype.card (β → Fin m) : ℝ) * (Fintype.card (β → Bool) : ℝ)) =
        (Fintype.card (γ → Bool) : ℝ) *
          ((Fintype.card (β → Fin m) : ℝ) * ((Fintype.card (β → Bool) : ℝ) * 2)) := by
      field_simp [hcard_pos.ne']
    linarith
  have hpart2 :
      (∑ f : γ → Bool, ∑ _f₁ : γ → Bool, ∑ r : β → Fin m, ∑ _g' : β → Bool,
        if f ∘ d.constraint = noiseMask r then (1 : ℝ) else 0) ≤
      (1 - 1 / (m : ℝ)) ^ Fintype.card β * (quadsPerEdge β γ m : ℝ) := by
    have hcard_r : (Fintype.card (β → Fin m) : ℝ) = (m : ℝ) ^ Fintype.card β := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hle : ∀ f : γ → Bool,
        (Fintype.card (γ → Bool) : ℝ) *
          ∑ r : β → Fin m, (Fintype.card (β → Bool) : ℝ) *
            (if f ∘ d.constraint = noiseMask r then (1 : ℝ) else 0) ≤
        (Fintype.card (γ → Bool) : ℝ) * (Fintype.card (β → Bool) : ℝ) *
          ((m : ℝ) ^ Fintype.card β * (1 - 1 / (m : ℝ)) ^ Fintype.card β) := by
      intro f
      rw [← Finset.mul_sum, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hnoise f) (by positivity)
    calc _ ≤ ∑ _f : γ → Bool,
              (Fintype.card (γ → Bool) : ℝ) * (Fintype.card (β → Bool) : ℝ) *
                ((m : ℝ) ^ Fintype.card β * (1 - 1 / (m : ℝ)) ^ Fintype.card β) :=
            Finset.sum_le_sum fun f _ => hle f
      _ = (1 - 1 / (m : ℝ)) ^ Fintype.card β * (quadsPerEdge β γ m : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, quadsPerEdge,
              Nat.cast_mul, hcard_r]; ring
  linarith

private theorem length_edgeEquations4_add_dropped {m : ℕ} {T : Tables β γ m}
    (hT : T.Valid) (d : Edge (β → γ)) :
    (edgeEquations4 T d).length + edgeDropped4 d m = quadsPerEdge β γ m := by
  have hlen : (edgeEquations4 T d).length =
      ∑ f : γ → Bool, ∑ _f₁ : γ → Bool, ∑ r : β → Fin m, ∑ _g' : β → Bool,
        if ¬ (f = (fun _ => false) ∨ f = (fun _ => true) ∨ f ∘ d.constraint = noiseMask r)
        then 1 else 0 := by
    simp only [edgeEquations4, List.length_flatMap, List.length_map]
    rw [sum_map_filter_eq_sum_map_ite]
    rw [sum_map_eq_univ_sum' hT.rightQueries_nodup hT.mem_rightQueries]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : f ≠ (fun _ => false) ∧ f ≠ (fun _ => true)
    · simp only [decide_eq_true hf, ↓reduceIte]
      rw [sum_map_eq_univ_sum' hT.rightQueries_nodup hT.mem_rightQueries]
      refine Finset.sum_congr rfl fun f₁ _ => ?_
      rw [sum_map_filter_eq_sum_map_ite]
      rw [sum_map_eq_univ_sum' hT.noiseDigits_nodup hT.mem_noiseDigits]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hl : T.leftQueries.length = Fintype.card (β → Bool) := by
        have h1 := sum_map_eq_univ_sum' hT.leftQueries_nodup hT.mem_leftQueries (fun _ => 1)
        simpa using h1
      by_cases hr : f ∘ d.constraint ≠ noiseMask r
      · simp [hf.1, hf.2, hr, hl]
      · simp [hf.1, hf.2, hr]
    · simp only [decide_eq_false hf, Bool.false_eq_true, ↓reduceIte]
      have hnot : f = (fun _ => false) ∨ f = (fun _ => true) := by
        by_contra h; push Not at h; exact hf h
      rcases hnot with rfl | rfl <;> simp
  rw [hlen, edgeDropped4]
  simp only [← Finset.sum_add_distrib]
  have h1 : ∀ (f _f₁ : γ → Bool) (r : β → Fin m) (_g' : β → Bool),
      (if ¬ (f = (fun _ => false) ∨ f = (fun _ => true) ∨ f ∘ d.constraint = noiseMask r)
        then 1 else 0) +
      (if f = (fun _ => false) ∨ f = (fun _ => true) ∨ f ∘ d.constraint = noiseMask r
        then 1 else 0) = 1 := by
    intro f _f₁ r _g'; split_ifs <;> omega
  have hsum : (∑ f : γ → Bool, ∑ f₁ : γ → Bool, ∑ r : β → Fin m, ∑ g' : β → Bool,
      ((if ¬ (f = (fun _ => false) ∨ f = (fun _ => true) ∨ f ∘ d.constraint = noiseMask r)
          then 1 else 0) +
        (if f = (fun _ => false) ∨ f = (fun _ => true) ∨ f ∘ d.constraint = noiseMask r
          then 1 else 0))) =
      ∑ _f : γ → Bool, ∑ _f₁ : γ → Bool, ∑ _r : β → Fin m, ∑ _g' : β → Bool, (1 : ℕ) := by
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun f₁ _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun g' _ => h1 f f₁ r g'
  rw [hsum]
  simp [quadsPerEdge, mul_assoc, mul_comm, mul_left_comm]

private theorem countSat_edgeEquations4_bounds {m : ℕ} {T : Tables β γ m}
    (hT : T.Valid) (σ : ℕ → Bool) (d : Edge (β → γ)) :
    (edgeEquations4 T d).countP (Constraint.eval CSP.paritySem σ) ≤
      edgeAllSat4 d m (decodeRight T σ d.dst) (decodeLeft T σ d.src) ∧
    edgeAllSat4 d m (decodeRight T σ d.dst) (decodeLeft T σ d.src) ≤
      (edgeEquations4 T d).countP (Constraint.eval CSP.paritySem σ) + edgeDropped4 d m := by
  have hcnt : (edgeEquations4 T d).countP (Constraint.eval CSP.paritySem σ) =
      ∑ f : γ → Bool, ∑ f₁ : γ → Bool, ∑ r : β → Fin m, ∑ g' : β → Bool,
        if ¬ (f = (fun _ => false) ∨ f = (fun _ => true) ∨ f ∘ d.constraint = noiseMask r) then
          (if (decodeRight T σ d.dst f₁ ^^ decodeRight T σ d.dst (f₁ + f) ^^
            decodeLeft T σ d.src g' ^^
            decodeLeft T σ d.src ((f ∘ d.constraint) + g' + noiseMask r)) = false
          then 1 else 0)
        else 0 := by
    simp only [edgeEquations4, List.countP_flatMap, List.countP_map, Function.comp_def]
    rw [sum_map_filter_eq_sum_map_ite]
    rw [sum_map_eq_univ_sum' hT.rightQueries_nodup hT.mem_rightQueries]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : f ≠ (fun _ => false) ∧ f ≠ (fun _ => true)
    · simp only [decide_eq_true hf, ↓reduceIte]
      rw [sum_map_eq_univ_sum' hT.rightQueries_nodup hT.mem_rightQueries]
      refine Finset.sum_congr rfl fun f₁ _ => ?_
      rw [sum_map_filter_eq_sum_map_ite]
      rw [sum_map_eq_univ_sum' hT.noiseDigits_nodup hT.mem_noiseDigits]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : (fun x => f (d.constraint x)) ≠ noiseMask r
      · simp only [decide_eq_true hr, ↓reduceIte, hf.1, hf.2, hr, or_self, not_false_eq_true]
        rw [countP_eq_sum_map', sum_map_eq_univ_sum' hT.leftQueries_nodup hT.mem_leftQueries]
        refine Finset.sum_congr rfl fun g' _ => ?_
        have hev := eval_emitted4_eq T σ d f₁ f r g'
        simp only [Function.comp_def] at hev
        simp [hev]
      · push Not at hr
        simp [hf.1, hf.2, hr]
    · simp only [decide_eq_false hf, Bool.false_eq_true, ↓reduceIte]
      have hnot : f = (fun _ => false) ∨ f = (fun _ => true) := by
        by_contra h; push Not at h; exact hf h
      rcases hnot with rfl | rfl <;> simp
  rw [hcnt, edgeAllSat4, edgeDropped4]
  constructor
  · refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun f₁ _ =>
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun g' _ => ?_
    split_ifs <;> omega
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun f₁ _ =>
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun g' _ => ?_
    split_ifs <;> omega

private theorem length_edgeEquations4_le {m : ℕ} {T : Tables β γ m}
    (hT : T.Valid) (d : Edge (β → γ)) :
    (edgeEquations4 T d).length ≤ quadsPerEdge β γ m := by
  have := length_edgeEquations4_add_dropped hT d
  omega

private theorem total_counts4_bounds {m : ℕ} (hm : 2 ≤ m) {T : Tables β γ m}
    (hT : T.Valid) {g : Cslib.PCP.Encoded.Graph (β → γ)} (hg : g.edges ≠ []) (σ : ℕ → Bool) :
    let w : ℝ := (2 : ℝ) / Fintype.card (γ → Bool) + (1 - 1 / (m : ℝ)) ^ Fintype.card β
    let N : ℝ := (g.edges.length : ℝ) * (quadsPerEdge β γ m : ℝ)
    let p : ℝ := graphLinearProb4 g (1 / (m : ℝ)) (decodeRight T σ) (decodeLeft T σ)
    (1 - w) * N ≤ ((reduce4 T g).length : ℝ) ∧
      ((reduce4 T g).length : ℝ) ≤ N ∧
      ((reduce4 T g).countP (Constraint.eval CSP.paritySem σ) : ℝ) ≤ N * p ∧
      N * p - w * N ≤ ((reduce4 T g).countP (Constraint.eval CSP.paritySem σ) : ℝ) := by
  intro w N p
  have hm0 : 0 < m := by omega
  have hred := reduce4_of_edges_ne_nil T hg
  let totalDrop : ℕ := (g.edges.map fun d => edgeDropped4 d m).sum
  let totalAllSat : ℕ := (g.edges.map fun d =>
    edgeAllSat4 d m (decodeRight T σ d.dst) (decodeLeft T σ d.src)).sum
  have hlen_eq : (reduce4 T g).length + totalDrop = g.edges.length * quadsPerEdge β γ m := by
    rw [hred, List.length_flatMap]
    dsimp only [totalDrop]
    induction g.edges with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hd := length_edgeEquations4_add_dropped hT d
      omega
  have hdrop_le : (totalDrop : ℝ) ≤ w * N := by
    dsimp only [totalDrop, N]
    rw [list_sum_map_eq_fin_sum']
    push_cast
    calc ∑ i : Fin g.edges.length, (edgeDropped4 (g.edges.get i) m : ℝ)
        ≤ ∑ _i : Fin g.edges.length, w * (quadsPerEdge β γ m : ℝ) :=
          Finset.sum_le_sum fun i _ => edgeDropped4_le (β := β) (γ := γ) hm (g.edges.get i)
      _ = w * ((g.edges.length : ℝ) * (quadsPerEdge β γ m : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hallSat_eq : (totalAllSat : ℝ) = N * p := by
    dsimp only [totalAllSat, N, p, graphLinearProb4]
    rw [list_sum_map_eq_fin_sum', Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    push_cast
    have hge : (g.edges.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (List.length_pos_of_ne_nil hg).ne'
    have hsum :
        ∑ i : Fin g.edges.length,
          (edgeAllSat4 (g.edges.get i) m (decodeRight T σ (g.edges.get i).dst)
            (decodeLeft T σ (g.edges.get i).src) : ℝ) =
        (quadsPerEdge β γ m : ℝ) *
          ∑ i : Fin g.edges.length,
            linearProb4 (g.edges.get i).constraint (1 / (m : ℝ))
              (decodeRight T σ (g.edges.get i).dst) (decodeLeft T σ (g.edges.get i).src) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => edgeAllSat4_eq_mul_linearProb4 hm0 _ _ _
    rw [hsum]
    field_simp
  have hsat_bounds :
      (reduce4 T g).countP (Constraint.eval CSP.paritySem σ) ≤ totalAllSat ∧
      totalAllSat ≤ (reduce4 T g).countP (Constraint.eval CSP.paritySem σ) + totalDrop := by
    rw [hred, List.countP_flatMap]
    dsimp only [totalAllSat, totalDrop]
    induction g.edges with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      have hd := countSat_edgeEquations4_bounds hT σ d
      omega
  have hlen_cast : ((reduce4 T g).length : ℝ) + (totalDrop : ℝ) = N := by
    dsimp only [N]; exact_mod_cast hlen_eq
  have hsat_le : ((reduce4 T g).countP (Constraint.eval CSP.paritySem σ) : ℝ) ≤ N * p := by
    rw [← hallSat_eq]; exact_mod_cast hsat_bounds.1
  have hsat_ge : N * p ≤
      ((reduce4 T g).countP (Constraint.eval CSP.paritySem σ) : ℝ) + (totalDrop : ℝ) := by
    rw [← hallSat_eq]; exact_mod_cast hsat_bounds.2
  refine ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) totalDrop], hsat_le, by linarith⟩

/-- Degree-bounded Label Cover maps to occurrence-bounded 4-LIN equations. -/
private theorem varOcc_reduce4_le {m : ℕ} {T : Tables β γ m} (hT : T.Valid)
    {g : Cslib.PCP.Encoded.Graph (β → γ)} {D : ℕ}
    (hsrc : ∀ u : ℕ, g.edges.countP (fun d => decide (d.src = u)) ≤ D)
    (hdst : ∀ w : ℕ, g.edges.countP (fun d => decide (d.dst = w)) ≤ D) :
    ∀ v : ℕ, varOcc (reduce4 T g) v ≤ max 1 (D * quadsPerEdge β γ m) := by
  intro v
  by_cases hg : g.edges = []
  · rw [varOcc, reduce4_of_edges_nil T hg]
    have hle : ([trivialEq4].countP fun c => decide (v ∈ c.scope)) ≤ 1 := by
      simp [List.countP_cons]
      split_ifs <;> omega
    exact hle.trans (le_max_left _ _)
  · rw [varOcc, reduce4_of_edges_ne_nil T hg, List.countP_flatMap]
    have h1 : ∀ d ∈ g.edges,
        (edgeEquations4 T d).countP (fun c => decide (v ∈ c.scope)) ≤
          if v % 2 = 0 then (if d.dst = (Nat.unpair (v / 2)).1 then quadsPerEdge β γ m else 0)
          else (if d.src = (Nat.unpair (v / 2)).1 then quadsPerEdge β γ m else 0) := by
      intro d _
      by_cases hev : v % 2 = 0
      · simp only [hev, ↓reduceIte]
        by_cases hdw : d.dst = (Nat.unpair (v / 2)).1
        · simp only [hdw, ↓reduceIte]
          exact (List.countP_le_length).trans (length_edgeEquations4_le hT d)
        · simp only [hdw, ↓reduceIte]
          rw [Nat.le_zero, List.countP_eq_zero]
          intro c hc
          obtain ⟨f, _, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨f₁, _, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨r, _, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨g', _, rfl⟩ := List.mem_map.1 hc
          simp only [decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, not_or]
          refine ⟨fun hv => hdw ?_, fun hv => hdw ?_, fun hv => ?_, fun hv => ?_⟩
          · rw [hv, rightVar, Nat.mul_div_right _ (by norm_num : 0 < 2), Nat.unpair_pair]
          · rw [hv, rightVar, Nat.mul_div_right _ (by norm_num : 0 < 2), Nat.unpair_pair]
          · rw [hv, leftVar] at hev; omega
          · rw [hv, leftVar] at hev; omega
      · simp only [hev, ↓reduceIte]
        by_cases hdu : d.src = (Nat.unpair (v / 2)).1
        · simp only [hdu, ↓reduceIte]
          exact (List.countP_le_length).trans (length_edgeEquations4_le hT d)
        · simp only [hdu, ↓reduceIte]
          rw [Nat.le_zero, List.countP_eq_zero]
          intro c hc
          obtain ⟨f, _, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨f₁, _, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨r, _, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨g', _, rfl⟩ := List.mem_map.1 hc
          simp only [decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, not_or]
          refine ⟨fun hv => ?_, fun hv => ?_, fun hv => hdu ?_, fun hv => hdu ?_⟩
          · rw [hv, rightVar] at hev; omega
          · rw [hv, rightVar] at hev; omega
          · have hdiv : (2 * Nat.pair d.src (T.leftIdx g') + 1) / 2 =
                Nat.pair d.src (T.leftIdx g') := by omega
            rw [hv, leftVar, hdiv, Nat.unpair_pair]
          · have hdiv : (2 * Nat.pair d.src
                (T.leftIdx ((f ∘ d.constraint) + g' + noiseMask r)) + 1) / 2 =
                Nat.pair d.src (T.leftIdx ((f ∘ d.constraint) + g' + noiseMask r)) := by omega
            rw [hv, leftVar, hdiv, Nat.unpair_pair]
    have hsum_le : (g.edges.map fun d =>
        (edgeEquations4 T d).countP (fun c => decide (v ∈ c.scope))).sum ≤
        D * quadsPerEdge β γ m := by
      have hle_sum : ∀ l : List (Edge (β → γ)), (∀ d ∈ l,
          (edgeEquations4 T d).countP (fun c => decide (v ∈ c.scope)) ≤
            if v % 2 = 0 then (if d.dst = (Nat.unpair (v / 2)).1 then quadsPerEdge β γ m else 0)
            else (if d.src = (Nat.unpair (v / 2)).1 then quadsPerEdge β γ m else 0)) →
          (l.map fun d => (edgeEquations4 T d).countP (fun c => decide (v ∈ c.scope))).sum ≤
            (if v % 2 = 0 then l.countP (fun d => decide (d.dst = (Nat.unpair (v / 2)).1))
             else l.countP (fun d => decide (d.src = (Nat.unpair (v / 2)).1))) *
              quadsPerEdge β γ m := by
        intro l hl
        induction l with
        | nil => simp
        | cons d ds ih =>
          have hd := hl d (List.mem_cons_self ..)
          have hds := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
          simp only [List.map_cons, List.sum_cons, List.countP_cons]
          by_cases hev : v % 2 = 0
          · simp only [hev, ↓reduceIte] at hd hds ⊢
            by_cases hdw : d.dst = (Nat.unpair (v / 2)).1 <;>
              simp only [hdw, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                Nat.add_mul, one_mul] at hd ⊢ <;> omega
          · simp only [hev, ↓reduceIte] at hd hds ⊢
            by_cases hdu : d.src = (Nat.unpair (v / 2)).1 <;>
              simp only [hdu, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                Nat.add_mul, one_mul] at hd ⊢ <;> omega
      have hstep := hle_sum g.edges h1
      refine hstep.trans (Nat.mul_le_mul_right _ ?_)
      by_cases hev : v % 2 = 0
      · simp only [hev, ↓reduceIte]; exact hdst _
      · simp only [hev, ↓reduceIte]; exact hsrc _
    exact hsum_le.trans (le_max_right _ _)

end Counting4

/-! ### Polynomial-time computability of `reduce4` -/

section PolyTime4

private abbrev EqTemplate4 := Bool × (ℕ × ℕ) × (ℕ × ℕ)

private abbrev encEqTemplate4 : EqTemplate4 ↪ List Bool :=
  encPair encBool (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))

private def edgeTemplates4 {β γ : Type} [Fintype β] [Fintype γ] {m : ℕ}
    (T : Tables β γ m) (π : β → γ) : List EqTemplate4 :=
  (T.rightQueries.filter fun f =>
    decide (f ≠ (fun _ => false) ∧ f ≠ (fun _ => true))).flatMap fun f =>
    T.rightQueries.flatMap fun f₁ =>
      (T.noiseDigits.filter fun r => decide (f ∘ π ≠ noiseMask r)).flatMap fun r =>
        T.leftQueries.map fun g =>
          (f T.pivot,
            (T.rightIdx (foldArg T.pivot f₁), T.rightIdx (foldArg T.pivot (f₁ + f))),
            (T.leftIdx g, T.leftIdx ((f ∘ π) + g + noiseMask r)))

private def instantiateTemplate4 {C : Type} (d : Edge C) (t : EqTemplate4) :
    Constraint Bool ℕ :=
  ⟨t.1, [rightVar d.dst t.2.1.1, rightVar d.dst t.2.1.2,
    leftVar d.src t.2.2.1, leftVar d.src t.2.2.2]⟩

private theorem edgeEquations4_eq_map_templates {β γ : Type} [Fintype β] [Fintype γ]
    {m : ℕ} (T : Tables β γ m) (d : Edge (β → γ)) :
    edgeEquations4 T d = (edgeTemplates4 T d.constraint).map (instantiateTemplate4 d) := by
  simp only [edgeEquations4, edgeTemplates4, instantiateTemplate4, List.map_flatMap, List.map_map,
    Function.comp_def]

private theorem isPolyTime_rightVar4 :
    ComputableInPolyTime (fun p : ℕ × ℕ => rightVar p.1 p.2)
      (encPair encUnary encUnary) encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_mul' (.const 2) ComputableInPolyTime.unary_pair)

private theorem isPolyTime_leftVar4 :
    ComputableInPolyTime (fun p : ℕ × ℕ => leftVar p.1 p.2)
      (encPair encUnary encUnary) encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const 2) ComputableInPolyTime.unary_pair) (.const 1))

private theorem isPolyTime_instantiateTemplate4 {C : Type} (encC : C ↪ List Bool) :
    ComputableInPolyTime
      (fun p : Edge C × EqTemplate4 => instantiateTemplate4 p.1 p.2)
      (encPair (Edge.encoding encC) encEqTemplate4)
      (encConstraint encBool encNat) := by
  have hright := isPolyTime_rightVar4
  have hleft := isPolyTime_leftVar4
  have hcons := ComputableInPolyTime.cons encNat
  unfold instantiateTemplate4
  fun_prop

private theorem isPolyTime_edgeEquations4 {β γ : Type} [Fintype β] [Fintype γ]
    {m : ℕ} (T : Tables β γ m) (encG : γ ↪ List Bool) :
    ComputableInPolyTime (edgeEquations4 T)
      (Edge.encoding (encPi encG)) (encCSP encBool encNat) := by
  have htpl : ComputableInPolyTime (edgeTemplates4 T)
      (encPi encG) (encList encEqTemplate4) := .of_finite _
  have hlist : ComputableInPolyTime (fun d : Edge (β → γ) => edgeTemplates4 T d.constraint)
      (Edge.encoding (encPi encG)) (encList encEqTemplate4) :=
    htpl.comp (Edge.isPolyTime_constraint .id')
  have hmap := ComputableInPolyTime.mapWithInput hlist
    (isPolyTime_instantiateTemplate4 (encPi encG))
  have heq : edgeEquations4 T =
      fun d => (edgeTemplates4 T d.constraint).map (instantiateTemplate4 d) :=
    funext (edgeEquations4_eq_map_templates T)
  rw [heq]
  exact hmap

private theorem isPolyTime_reduce4 {β γ : Type} [Fintype β] [Fintype γ]
    {m : ℕ} (T : Tables β γ m) (encG : γ ↪ List Bool) :
    ComputableInPolyTime (reduce4 T)
      (Cslib.PCP.Encoded.Graph.encoding (encPi encG)) (encCSP encBool encNat) := by
  have hedges : ComputableInPolyTime (fun g : Cslib.PCP.Encoded.Graph (β → γ) => g.edges)
      (Cslib.PCP.Encoded.Graph.encoding (encPi encG)) (encList (Edge.encoding (encPi encG))) :=
    Cslib.PCP.Encoded.Graph.isPolyTime_edges .id'
  have hempty : ComputableInPolyTime (fun g : Cslib.PCP.Encoded.Graph (β → γ) => g.edges.isEmpty)
      (Cslib.PCP.Encoded.Graph.encoding (encPi encG)) encBool :=
    (ComputableInPolyTime.listIsEmpty' (Edge.encoding (encPi encG))).comp hedges
  have hflat : ComputableInPolyTime
      (fun g : Cslib.PCP.Encoded.Graph (β → γ) => g.edges.flatMap (edgeEquations4 T))
      (Cslib.PCP.Encoded.Graph.encoding (encPi encG)) (encCSP encBool encNat) :=
    ComputableInPolyTime.flatMapWithInput hedges
      ((isPolyTime_edgeEquations4 T encG).comp (.snd _ _))
  exact ComputableInPolyTime.ite hempty (.const [trivialEq4]) hflat

end PolyTime4

end Reduction4

/-! ### Stage 4: Main theorem — NP-hardness of bounded-occurrence MAX-E4LIN-2 -/

private theorem countSat_div_add_countUnsat_div4 {F : CSP Bool ℕ} (hF : 0 < F.length)
    (σ : ℕ → Bool) :
    (F.countP (Constraint.eval CSP.paritySem σ) : ℝ) / F.length +
      (F.countP (fun c => !Constraint.eval CSP.paritySem σ c) : ℝ) / F.length = 1 := by
  have hsplit : F.countP (Constraint.eval CSP.paritySem σ) +
      F.countP (fun c => !Constraint.eval CSP.paritySem σ c) = F.length :=
    (List.length_eq_countP_add_countP (Constraint.eval CSP.paritySem σ) (l := F)).symm
  rw [← add_div, ← Nat.cast_add, hsplit, div_self (Nat.cast_ne_zero.2 hF.ne')]

/-- **Bounded-occurrence MAX-E4LIN-2 is NP-hard** for every `0 < δ`, `0 < ε` with
`1 / 2 + ε < 1 - δ`: there exists a universal occurrence bound `B ≥ 1` such that distinguishing
systems of 4-variable parity equations (with distinct variables per equation and at most `B`
occurrences per variable) of value `≥ 1 - δ` from those of value `≤ 1 / 2 + ε` is NP-hard. -/
theorem exists_GapBoundedFourLin_npHard {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (h : 1 / 2 + ε < 1 - δ) :
    ∃ B : ℕ, 1 ≤ B ∧
      PromiseProblem.NPHard (encCSP encBool encNat) (GapBoundedFourLin B (1 - δ) (1 / 2 + ε)) := by
  -- Step 1: choose rational noise rate `1 / m ≤ δ / 2` with `3 ≤ m`.
  let m : ℕ := Nat.ceil (2 / δ) + 3
  have hm2 : 2 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by positivity
  have hinv_le : 1 / (m : ℝ) ≤ δ / 2 := by
    have hm_ge : 2 / δ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 3)
    rw [div_le_iff₀ hm0, div_mul_eq_mul_div, le_div_iff₀ two_pos]
    rw [div_le_iff₀ hδ] at hm_ge; linarith
  have hinv_lt_half : 1 / (m : ℝ) < 1 / 2 :=
    one_div_lt_one_div_of_lt two_pos (by exact_mod_cast (by omega : 2 < m))
  -- Step 2: obtain the Label Cover soundness threshold `η ∈ (0, 1)` for `ε / 4`.
  obtain ⟨η, hη0, hη1, hdich⟩ :=
    gapLabelCover_dichotomy4 (ε := ε / 4) (δ := 1 / (m : ℝ))
      (by linarith) (by positivity) hinv_lt_half
  -- Step 3: pick `k₀` large enough so that `w = 2 / 2^|γ| + (1 - 1/m)^|β| < min (δ/2) (ε/4)`.
  let wMax : ℝ := min (δ / 2) (ε / 4)
  have hwMax_pos : 0 < wMax := lt_min (by linarith) (by linarith)
  let baseDrop : ℝ := 1 - 1 / (m : ℝ)
  have hbaseDrop0 : 0 ≤ baseDrop := by dsimp only [baseDrop]; linarith
  have hbaseDrop1 : baseDrop < 1 := sub_lt_self 1 (by positivity)
  obtain ⟨n₂, hn₂⟩ := exists_pow_lt_of_lt_one (half_pos hwMax_pos) hbaseDrop1
  obtain ⟨n₃, hn₃⟩ := exists_pow_lt_of_lt_one (show 0 < wMax / 4 by linarith)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨k, D, hk₀, hk_pos, hD1, hLC_npHard⟩ :=
    exists_boundedDeg_GapLabelCover_npHard hη0 hη1 (max n₂ n₃ + 1)
  let β := Fin k → BaseAlpha × BaseAlpha
  let γ := Fin k → BaseAlpha
  have hcard_γ : Fintype.card γ = 128 ^ k := by
    simp [γ]
  have hcard_β : Fintype.card β = (128 * 128) ^ k := by
    simp [β, Fintype.card_prod]
  have hcard_γ_ge : n₃ ≤ Fintype.card γ := by
    have h1 := Nat.lt_two_pow_self (n := k)
    have h2 := Nat.pow_le_pow_left (by norm_num : 2 ≤ 128) k
    have h3 : n₃ ≤ k := ((le_max_right n₂ n₃).trans (Nat.le_succ _)).trans hk₀
    omega
  have hcard_β_ge : n₂ ≤ Fintype.card β := by
    have h1 := Nat.lt_two_pow_self (n := k)
    have h2 := Nat.pow_le_pow_left (by norm_num : 2 ≤ 128 * 128) k
    have h3 : n₂ ≤ k := ((le_max_left n₂ n₃).trans (Nat.le_succ _)).trans hk₀
    omega
  set w : ℝ := (2 : ℝ) / Fintype.card (γ → Bool) + (1 - 1 / (m : ℝ)) ^ Fintype.card β
  have hw1 : (2 : ℝ) / Fintype.card (γ → Bool) < wMax / 2 := by
    have hcard_fun : (Fintype.card (γ → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card γ := by
      rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow]; norm_num
    rw [hcard_fun, div_eq_mul_inv, ← inv_pow]
    have hle : ((2 : ℝ)⁻¹) ^ Fintype.card γ ≤ ((1 / 2 : ℝ)) ^ n₃ := by
      rw [one_div]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard_γ_ge
    linarith [hn₃]
  have hw2 : (1 - 1 / (m : ℝ)) ^ Fintype.card β < wMax / 2 :=
    (pow_le_pow_of_le_one hbaseDrop0 hbaseDrop1.le hcard_β_ge).trans_lt hn₂
  have hw_lt : w < wMax := by dsimp only [w]; linarith
  have hw_lt_δ : w < δ / 2 := hw_lt.trans_le (min_le_left _ _)
  have hw_lt_ε : w < ε / 4 := hw_lt.trans_le (min_le_right _ _)
  have h1w : 0 < 1 - w := by linarith
  -- Step 4: reduce bounded-degree `GapLabelCover` to `GapBoundedFourLin B (1 - δ) (1 / 2 + ε)`.
  let y₀ : γ := fun _ => (false, fun _ => false)
  let T : Tables β γ m := Tables.ofFintype m y₀
  have hT : T.Valid := Tables.valid_ofFintype m y₀
  let B : ℕ := max 1 (D * quadsPerEdge β γ m)
  have hlen_pos : ∀ g : Cslib.PCP.Encoded.Graph (β → γ), 0 < (reduce4 T g).length := by
    intro g
    by_cases hg : g.edges = []
    · rw [reduce4_of_edges_nil T hg]; simp
    · obtain ⟨hge, _, _, _⟩ := total_counts4_bounds hm2 hT hg (fun _ => false)
      have hN : (0 : ℝ) < (g.edges.length : ℝ) * (quadsPerEdge β γ m : ℝ) :=
        mul_pos (Nat.cast_pos.2 (List.length_pos_of_ne_nil hg))
          (Nat.cast_pos.2 (quadsPerEdge_pos (by omega)))
      have : (0 : ℝ) < (reduce4 T g).length := lt_of_lt_of_le (mul_pos h1w hN) hge
      exact_mod_cast this
  refine ⟨B, le_max_left _ _, hLC_npHard.trans ⟨reduce4 T,
    isPolyTime_reduce4 T (encPi (encPair encBool (encPi encBool))),
    fun g hg => ?_, fun g hg => ?_⟩⟩
  · simp only [PromiseProblem.yes_restrict, Set.mem_inter_iff, Set.mem_ofPred_eq] at hg
    rw [mem_yes_GapBoundedFourLin]
    refine ⟨⟨List.ne_nil_of_length_pos (hlen_pos g), scopes_reduce4 hT g,
      varOcc_reduce4_le hT hg.2.1 hg.2.2⟩, ?_⟩
    by_cases hedge : g.edges = []
    · rw [reduce4_of_edges_nil T hedge, (CSP.unsatVal_eq_zero_iff CSP.paritySem [trivialEq4]).2
        ⟨fun _ => false, by decide⟩]
      linarith
    · obtain ⟨B_tbl, A_tbl, hB_odd, hprob⟩ := (hdich hedge).1 hg.1
      let σ := encodeTables4 T B_tbl A_tbl
      obtain ⟨_, hlen_le, _, hsat_ge⟩ := total_counts4_bounds hm2 hT hedge σ
      have hdecR : decodeRight T σ = B_tbl := funext fun w' =>
        decodeRight_encodeTables4 hT hB_odd A_tbl w'
      have hdecL : decodeLeft T σ = A_tbl := funext fun u =>
        decodeLeft_encodeTables4 hT B_tbl A_tbl u
      rw [hdecR, hdecL, hprob] at hsat_ge
      have hN : (0 : ℝ) < (g.edges.length : ℝ) * (quadsPerEdge β γ m : ℝ) :=
        mul_pos (Nat.cast_pos.2 (List.length_pos_of_ne_nil hedge))
          (Nat.cast_pos.2 (quadsPerEdge_pos (by omega)))
      have hsat_div : 1 - 1 / (m : ℝ) - w ≤
          ((reduce4 T g).countP (Constraint.eval CSP.paritySem σ) : ℝ) / (reduce4 T g).length := by
        have h1 : 1 - 1 / (m : ℝ) - w ≤
            ((reduce4 T g).countP (Constraint.eval CSP.paritySem σ) : ℝ) /
              ((g.edges.length : ℝ) * (quadsPerEdge β γ m : ℝ)) :=
          (le_div_iff₀ hN).2 (by linarith)
        exact h1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (Nat.cast_pos.2 (hlen_pos g)) hlen_le)
      linarith [countSat_div_add_countUnsat_div4 (hlen_pos g) σ,
        CSP.unsatVal_le CSP.paritySem (reduce4 T g) σ]
  · simp only [PromiseProblem.no_restrict, Set.mem_inter_iff, Set.mem_ofPred_eq] at hg
    rw [mem_no_GapBoundedFourLin h]
    refine ⟨⟨List.ne_nil_of_length_pos (hlen_pos g), scopes_reduce4 hT g,
      varOcc_reduce4_le hT hg.2.1 hg.2.2⟩, ?_⟩
    have hedge : g.edges ≠ [] := by
      intro hnil
      rw [GapLabelCover, PromiseProblem.mem_no_gapMax_of_lt hη1] at hg
      have hsat : (g.toGraph projectionEval).Satisfiable :=
        ⟨fun _ => ((fun _ => ((false, fun _ => false), (false, fun _ => false))), y₀),
          fun i => absurd (i.isLt.trans_eq (congrArg List.length hnil)) (Nat.not_lt_zero _)⟩
      rw [(ConstraintGraph.unsatVal_eq_zero_iff _).2 hsat] at hg; linarith
    refine sub_le_comm.mp ((CSP.le_unsatVal_iff _ _).2 fun σ => ?_)
    have hprob := (hdich hedge).2 hg.1 (decodeRight T σ) (decodeLeft T σ) (isOdd_decodeRight T σ)
    obtain ⟨hlen_ge, _, hsat_le, _⟩ := total_counts4_bounds hm2 hT hedge σ
    have hlenR : (0 : ℝ) < (reduce4 T g).length := Nat.cast_pos.2 (hlen_pos g)
    have hsat_div : ((reduce4 T g).countP (Constraint.eval CSP.paritySem σ) : ℝ) /
        (reduce4 T g).length ≤ 1 / 2 + ε := by
      have hdiv : ((reduce4 T g).countP (Constraint.eval CSP.paritySem σ) : ℝ) /
          (reduce4 T g).length ≤
          graphLinearProb4 g (1 / (m : ℝ)) (decodeRight T σ) (decodeLeft T σ) / (1 - w) := by
        rw [div_le_div_iff₀ hlenR h1w]
        calc ((reduce4 T g).countP (Constraint.eval CSP.paritySem σ) : ℝ) * (1 - w)
            ≤ ((g.edges.length : ℝ) * (quadsPerEdge β γ m : ℝ) *
                graphLinearProb4 g (1 / (m : ℝ)) (decodeRight T σ) (decodeLeft T σ)) * (1 - w) :=
              mul_le_mul_of_nonneg_right hsat_le h1w.le
          _ = graphLinearProb4 g (1 / (m : ℝ)) (decodeRight T σ) (decodeLeft T σ) *
              ((1 - w) * ((g.edges.length : ℝ) * (quadsPerEdge β γ m : ℝ))) := by ring
          _ ≤ graphLinearProb4 g (1 / (m : ℝ)) (decodeRight T σ) (decodeLeft T σ) *
              ((reduce4 T g).length : ℝ) := by
              refine mul_le_mul_of_nonneg_left hlen_ge ?_
              have hsat_nn : (0 : ℝ) ≤ (reduce4 T g).countP (Constraint.eval CSP.paritySem σ) :=
                Nat.cast_nonneg _
              have hN : (0 : ℝ) < (g.edges.length : ℝ) * (quadsPerEdge β γ m : ℝ) :=
                mul_pos (Nat.cast_pos.2 (List.length_pos_of_ne_nil hedge))
                  (Nat.cast_pos.2 (quadsPerEdge_pos (by omega)))
              nlinarith
      exact hdiv.trans <| (div_le_div_of_nonneg_right hprob h1w.le).trans
        ((div_le_iff₀ h1w).2 (by nlinarith))
    linarith [countSat_div_add_countUnsat_div4 (hlen_pos g) σ]

end Papers.arxiv_2602_14915
