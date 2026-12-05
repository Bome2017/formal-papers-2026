module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar, Abhiruk Lahiri, C. Seshadhri,
   "Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs",
   arXiv:2605.23509, https://arxiv.org/abs/2605.23509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23509.UpperBoundGlobal
public import Papers.arxiv_2605_23509.UpperBoundParams
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Seed Spaces, `prop:bwise:basic`, and `thm:findrv2` (Sections 3–5)

This module defines the `b`-wise independent seed spaces and decoders for the global partitioning
oracle of Kumar, Lahiri, and Seshadhri (`arXiv:2605.23509`), basic finite-expectation linearity
helpers (`ubExpect_add`, `ubExpect_sub`, `ubExpect_const_mul`, `ubExpect_sum`, `ubExpectProdEq`,
`ubExpectPiSplit`), and proves:

- `proposition_bwise_basic_repaired`: repaired Proposition `prop:bwise:basic`
  (`main.tex:1169-1171`).
- `GoodPhase` and `theorem_findr_v2`: Theorem `thm:findrv2` (`main.tex:1023-1026`), unconditionally
  under standard Lean axioms via `Cslib.Probability.PMF` and `Isoperimetric.lean`.
-/

namespace Papers.arxiv_2605_23509

open Finset SimpleGraph Cslib.Probability
open scoped BigOperators

public section

/-! ### 1. Structured Seed Types and Decoders -/

/-- Field degree `m_H` for the phase-indicator `b`-wise independent polynomial hash. -/
@[expose] noncomputable def ubFieldH (r N : ℕ) (ε : ℝ) : ℕ :=
  max (Nat.clog 2 (max N 2)) (ubDeltaExp r ε)

/-- Field degree `m_T` for the timestep `b`-wise independent polynomial hash. -/
@[expose] noncomputable def ubFieldT (r N : ℕ) (ε : ℝ) : ℕ :=
  max (Nat.clog 2 (max N 2)) (ubStepsExp r ε)

/-- Bit length `B` per vertex sample in `S_2`. -/
@[expose] noncomputable def ubSampleBits (r N : ℕ) (ε : ℝ) : ℕ :=
  Nat.clog 2 (max N 2) + ubSampleExtraBits r ε

/-- Phase-indicator seed space `S_1^{(H)}`. -/
noncomputable abbrev UbSeedH (r N : ℕ) (ε : ℝ) : Type :=
  Fin (ubHBar r ε) → (Fin (ubBwise r ε * ubFieldH r N ε) → Bool)

/-- Diffusion-length seed space `S_1^{(T)}`. -/
noncomputable abbrev UbSeedT (r N : ℕ) (ε : ℝ) : Type :=
  Fin (ubHBar r ε) → (Fin (ubBwise r ε * ubFieldT r N ε) → Bool)

/-- Preprocessing sample seed space `S_2`. -/
noncomputable abbrev UbSeedS2 (r N : ℕ) (ε : ℝ) : Type :=
  Fin (ubHBar r ε) → Fin (ubSamples r ε) → (Fin (ubSampleBits r N ε) → Bool)

/-- Combined structured seed space `(S_1^{(H)}, S_1^{(T)}, S_2)`. -/
noncomputable abbrev UbSeed (r N : ℕ) (ε : ℝ) : Type :=
  UbSeedH r N ε × UbSeedT r N ε × UbSeedS2 r N ε

/-- Positivity of `ubFieldH`. -/
theorem ubFieldH_pos (r N : ℕ) (ε : ℝ) : 1 ≤ ubFieldH r N ε := by
  unfold ubFieldH
  have h1 : 1 < max N 2 := lt_of_lt_of_le (by omega) (le_max_right N 2)
  have hpos : 0 < Nat.clog 2 (max N 2) := Nat.clog_pos (by omega) h1
  exact (Nat.succ_le_of_lt hpos).trans (le_max_left _ _)

/-- Coverage `N ≤ 2 ^ ubFieldH r N ε`. -/
theorem ubFieldH_ge_N (r N : ℕ) (ε : ℝ) : N ≤ 2 ^ ubFieldH r N ε := by
  unfold ubFieldH
  exact (le_max_left N 2).trans ((Nat.le_pow_clog (by omega) (max N 2)).trans
    (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))

/-- Bound `ubDeltaExp r ε ≤ ubFieldH r N ε`. -/
theorem ubFieldH_ge_deltaExp (r N : ℕ) (ε : ℝ) : ubDeltaExp r ε ≤ ubFieldH r N ε :=
  le_max_right _ _

/-- Positivity of `ubFieldT`. -/
theorem ubFieldT_pos (r N : ℕ) (ε : ℝ) : 1 ≤ ubFieldT r N ε := by
  unfold ubFieldT
  have h1 : 1 < max N 2 := lt_of_lt_of_le (by omega) (le_max_right N 2)
  have hpos : 0 < Nat.clog 2 (max N 2) := Nat.clog_pos (by omega) h1
  exact (Nat.succ_le_of_lt hpos).trans (le_max_left _ _)

/-- Coverage `N ≤ 2 ^ ubFieldT r N ε`. -/
theorem ubFieldT_ge_N (r N : ℕ) (ε : ℝ) : N ≤ 2 ^ ubFieldT r N ε := by
  unfold ubFieldT
  exact (le_max_left N 2).trans ((Nat.le_pow_clog (by omega) (max N 2)).trans
    (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))

/-- Bound `ubStepsExp r ε ≤ ubFieldT r N ε`. -/
theorem ubFieldT_ge_stepsExp (r N : ℕ) (ε : ℝ) : ubStepsExp r ε ≤ ubFieldT r N ε :=
  le_max_right _ _

/-- Exact cardinality of the combined structured seed space `UbSeed r N ε`. -/
theorem card_ubSeed_eq_pow (r N : ℕ) (ε : ℝ) :
    Fintype.card (UbSeed r N ε) =
      2 ^ (ubHBar r ε * (ubBwise r ε * ubFieldH r N ε + ubBwise r ε * ubFieldT r N ε +
        ubSamples r ε * ubSampleBits r N ε)) := by
  simp only [UbSeed, UbSeedH, UbSeedT, UbSeedS2, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ← pow_mul, ← pow_add]
  congr 1
  ring

/-- Linear-in-`⌈log₂(max N 2)⌉` upper bound on `ubFieldH r N ε`. -/
theorem ubFieldH_le_mul_clog (r N : ℕ) (ε : ℝ) :
    ubFieldH r N ε ≤ (ubDeltaExp r ε + 1) * Nat.clog 2 (max N 2) := by
  set L := Nat.clog 2 (max N 2)
  have hL1 : 1 ≤ L := Nat.succ_le_of_lt (Nat.clog_pos (by omega)
    (lt_of_lt_of_le (by omega) (le_max_right N 2)))
  unfold ubFieldH
  refine max_le (Nat.le_mul_of_pos_left L (by omega)) ?_
  calc ubDeltaExp r ε ≤ ubDeltaExp r ε + 1 := Nat.le_succ _
    _ = (ubDeltaExp r ε + 1) * 1 := (mul_one _).symm
    _ ≤ (ubDeltaExp r ε + 1) * L := Nat.mul_le_mul_left _ hL1

/-- Linear-in-`⌈log₂(max N 2)⌉` upper bound on `ubFieldT r N ε`. -/
theorem ubFieldT_le_mul_clog (r N : ℕ) (ε : ℝ) :
    ubFieldT r N ε ≤ (ubStepsExp r ε + 1) * Nat.clog 2 (max N 2) := by
  set L := Nat.clog 2 (max N 2)
  have hL1 : 1 ≤ L := Nat.succ_le_of_lt (Nat.clog_pos (by omega)
    (lt_of_lt_of_le (by omega) (le_max_right N 2)))
  unfold ubFieldT
  refine max_le (Nat.le_mul_of_pos_left L (by omega)) ?_
  calc ubStepsExp r ε ≤ ubStepsExp r ε + 1 := Nat.le_succ _
    _ = (ubStepsExp r ε + 1) * 1 := (mul_one _).symm
    _ ≤ (ubStepsExp r ε + 1) * L := Nat.mul_le_mul_left _ hL1

/-- Linear-in-`⌈log₂(max N 2)⌉` upper bound on `ubSampleBits r N ε`. -/
theorem ubSampleBits_le_mul_clog (r N : ℕ) (ε : ℝ) :
    ubSampleBits r N ε ≤ (ubSampleExtraBits r ε + 1) * Nat.clog 2 (max N 2) := by
  set L := Nat.clog 2 (max N 2)
  have hL1 : 1 ≤ L := Nat.succ_le_of_lt (Nat.clog_pos (by omega)
    (lt_of_lt_of_le (by omega) (le_max_right N 2)))
  unfold ubSampleBits
  have h1 : ubSampleExtraBits r ε ≤ ubSampleExtraBits r ε * L := Nat.le_mul_of_pos_right _ hL1
  have hring : (ubSampleExtraBits r ε + 1) * L = ubSampleExtraBits r ε * L + L := by ring
  omega

/-- Decode phase-indicator seed `sH` into phase membership functions `Fin hBar → Fin N → Bool`. -/
noncomputable def ubDecodeH (r N : ℕ) (ε : ℝ) (sH : UbSeedH r N ε) :
    Fin (ubHBar r ε) → Fin N → Bool :=
  fun h => kwiseBer (ubBwise r ε) (ubFieldH r N ε) N (ubDeltaExp r ε)
    (ubFieldH_pos r N ε) (ubFieldH_ge_N r N ε) (ubFieldH_ge_deltaExp r N ε) (sH h)

theorem ubDecodeH_apply (r N : ℕ) (ε : ℝ) (sH : UbSeedH r N ε) (h : Fin (ubHBar r ε)) (x : Fin N) :
    ubDecodeH r N ε sH h x =
      kwiseBer (ubBwise r ε) (ubFieldH r N ε) N (ubDeltaExp r ε)
        (ubFieldH_pos r N ε) (ubFieldH_ge_N r N ε) (ubFieldH_ge_deltaExp r N ε) (sH h) x := by
  rfl

/-- Decode diffusion-length seed `sT` into timestep functions `Fin hBar → Fin N → Fin ℓ`. -/
noncomputable def ubDecodeT (r N : ℕ) (ε : ℝ) (sT : UbSeedT r N ε) :
    Fin (ubHBar r ε) → Fin N → Fin (ubSteps r ε) :=
  fun h => kwiseUnif (ubBwise r ε) (ubFieldT r N ε) N (ubStepsExp r ε)
    (ubFieldT_pos r N ε) (ubFieldT_ge_N r N ε) (ubFieldT_ge_stepsExp r N ε) (sT h)

theorem ubDecodeT_apply (r N : ℕ) (ε : ℝ) (sT : UbSeedT r N ε) (h : Fin (ubHBar r ε)) (x : Fin N) :
    ubDecodeT r N ε sT h x =
      kwiseUnif (ubBwise r ε) (ubFieldT r N ε) N (ubStepsExp r ε)
        (ubFieldT_pos r N ε) (ubFieldT_ge_N r N ε) (ubFieldT_ge_stepsExp r N ε) (sT h) x := by
  rfl

/-- Decode a uniform `B`-bit string to a vertex index in `Fin n` via modulo reduction. -/
noncomputable def ubDecodeSample {B n : ℕ} (hn : 1 ≤ n) (w : Fin B → Bool) : Fin n :=
  ⟨(Fintype.equivFin (Fin B → Bool) w).1 % n, Nat.mod_lt _ (by omega)⟩

/-- Decode `S_2` into `hBar` phase sample tables `Fin hBar → Fin m_samp → Fin n`. -/
noncomputable def ubDecodeS2 (r N : ℕ) (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) (sS2 : UbSeedS2 r N ε) :
    Fin (ubHBar r ε) → Fin (ubSamples r ε) → Fin n :=
  fun h j => ubDecodeSample hn (sS2 h j)

theorem ubDecodeS2_apply (r N : ℕ) (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) (sS2 : UbSeedS2 r N ε)
    (h : Fin (ubHBar r ε)) (j : Fin (ubSamples r ε)) :
    ubDecodeS2 r N ε hn sS2 h j = ubDecodeSample hn (sS2 h j) := by
  rfl

/-! ### 2. Finite Expectation Conditioning and Modulo-Sampling Hoeffding Helpers -/

/-- Classical `0`-`1` indicator function of a proposition. -/
noncomputable def propInd (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

theorem propInd_of_true {P : Prop} (h : P) : propInd P = 1 := by
  classical
  simp [propInd, h]

theorem propInd_of_false {P : Prop} (h : ¬ P) : propInd P = 0 := by
  classical
  simp [propInd, h]

theorem propInd_nonneg (P : Prop) : 0 ≤ propInd P := by
  classical
  unfold propInd; split_ifs <;> norm_num

/-- Monotonicity of finite uniform expectation. -/
theorem ubExpect_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (𝔼 ω : Ω, f ω) ≤ 𝔼 ω : Ω, g ω := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

/-- Nonnegativity of finite uniform expectation. -/
theorem ubExpect_nonneg {Ω : Type*} [Fintype Ω] {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) :
    0 ≤ 𝔼 ω : Ω, f ω := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact div_nonneg (Finset.sum_nonneg fun ω _ => h ω) (Nat.cast_nonneg _)

/-- Linearity of finite uniform expectation over finite sums. -/
theorem ubExpect_sum {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (f : ι → Ω → ℝ) :
    (𝔼 ω : Ω, ∑ i ∈ s, f i ω) = ∑ i ∈ s, 𝔼 ω : Ω, f i ω := by
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Additivity of finite uniform expectation. -/
theorem ubExpect_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    (𝔼 ω : Ω, (f ω + g ω)) = (𝔼 ω : Ω, f ω) + 𝔼 ω : Ω, g ω := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.sum_add_distrib, add_div]

/-- Subtractivity of finite uniform expectation. -/
theorem ubExpect_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    (𝔼 ω : Ω, (f ω - g ω)) = (𝔼 ω : Ω, f ω) - 𝔼 ω : Ω, g ω := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.sum_sub_distrib, sub_div]

/-- Scalar multiplication for finite uniform expectation. -/
theorem ubExpect_const_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    (𝔼 ω : Ω, c * f ω) = c * 𝔼 ω : Ω, f ω := by
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, mul_div_assoc]

/-- Commutativity of iterated finite uniform expectations. -/
theorem ubExpect_comm {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    (𝔼 a : A, 𝔼 b : B, f a b) = 𝔼 b : B, 𝔼 a : A, f a b := by
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

/-- Product-type Fubini identity for finite uniform expectation. -/
theorem ubExpectProdEq {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 p : A × B, f p) = 𝔼 a : A, 𝔼 b : B, f (a, b) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
    ← Finset.sum_div, Fintype.sum_prod_type]
  rw [div_div, mul_comm]

/-- Split finite uniform expectation over `Fin k → α` by conditioning on coordinates `i ≠ h`. -/
theorem ubExpectPiSplit {k : ℕ} {α : Type*} [Fintype α]
    (h : Fin k) (f : (Fin k → α) → ℝ) :
    (𝔼 s : Fin k → α, f s) =
      𝔼 rest : ({i : Fin k // i ≠ h} → α),
        𝔼 cur : α, f (fun i => if hi : i = h then cur else rest ⟨i, hi⟩) := by
  let e : (Fin k → α) ≃ ({i : Fin k // i ≠ h} → α) × α :=
    { toFun := fun s => (fun i => s i.1, s h)
      invFun := fun p i => if hi : i = h then p.2 else p.1 ⟨i, hi⟩
      left_inv := fun s => by
        funext i; dsimp only; split_ifs with hi
        · subst hi; rfl
        · rfl
      right_inv := fun ⟨r, c⟩ => by
        apply Prod.ext
        · funext i; simp [i.2]
        · simp }
  have h1 : (𝔼 s : Fin k → α, f s) =
      𝔼 p : ({i : Fin k // i ≠ h} → α) × α, f (e.symm p) := by
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_congr e]
    congr 1
    exact (Fintype.sum_equiv e.symm (fun p => f (e.symm p)) f (fun _ => rfl)).symm
  rw [h1, ubExpectProdEq]
  rfl

private theorem expect_indicator_eq_dens {Ω : Type*} [Fintype Ω]
    (P : Ω → Prop) [DecidablePred P] :
    (𝔼 ω : Ω, if P ω then (1 : ℝ) else 0) =
      (#(univ.filter P) : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  simp only [Finset.sum_boole]

private theorem expect_indicator_eq_finset_dens {Ω : Type*} [Fintype Ω]
    (P : Ω → Prop) [DecidablePred P] :
    (𝔼 ω : Ω, if P ω then (1 : ℝ) else 0) = (dens (univ.filter P) : ℝ) := by
  rw [expect_indicator_eq_dens, Finset.dens_eq_card_div_card]
  push_cast; rfl

/-- Modulo-reduction bias on `Fin B → Bool` mapped to `Fin n`: for any subset `A ⊆ Fin n`,
`|𝔼_w [1_{decodeSample w ∈ A}] - #A / n| ≤ n / 2 ^ B`. -/
private theorem abs_expect_decodeSample_sub_le {B n : ℕ} (hn : 1 ≤ n) (A : Finset (Fin n)) :
    |(𝔼 w : Fin B → Bool, if ubDecodeSample hn w ∈ A then (1 : ℝ) else 0) -
        (#A : ℝ) / (n : ℝ)| ≤ (n : ℝ) / ((2 : ℝ) ^ B) := by
  classical
  let e : (Fin B → Bool) ≃ Fin (2 ^ B) :=
    (Fintype.equivFin (Fin B → Bool)).trans
      (finCongr (by simp [Fintype.card_bool, Fintype.card_fin]))
  have hcard_pre : ∀ a : Fin n,
      2 ^ B / n ≤ #(univ.filter fun w : Fin B → Bool => ubDecodeSample hn w = a) ∧
      #(univ.filter fun w : Fin B → Bool => ubDecodeSample hn w = a) ≤ 2 ^ B / n + 1 := by
    intro a
    set q := 2 ^ B / n
    set rem := 2 ^ B % n
    have hdiv : n * q + rem = 2 ^ B := Nat.div_add_mod (2 ^ B) n
    have hrem : rem < n := Nat.mod_lt _ (by omega)
    let S : Finset (Fin (2 ^ B)) := univ.filter fun x : Fin (2 ^ B) => x.1 % n = a.1
    have hcard_eq : #(univ.filter fun w : Fin B → Bool => ubDecodeSample hn w = a) = #S := by
      have hbij :
          (univ.filter fun w : Fin B → Bool => ubDecodeSample hn w = a).image e = S := by
        ext x
        simp only [S, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have h1 : (e w).1 = (Fintype.equivFin (Fin B → Bool) w).1 := rfl
          rw [h1]
          exact congrArg Fin.val hw
        · intro hx
          refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
          apply Fin.ext
          have h1 : (Fintype.equivFin (Fin B → Bool) (e.symm x)).1 = (e (e.symm x)).1 := rfl
          change (Fintype.equivFin (Fin B → Bool) (e.symm x)).1 % n = a.1
          rw [h1, e.apply_symm_apply x]
          exact hx
      rw [← hbij, Finset.card_image_of_injective _ e.injective]
    rw [hcard_eq]
    constructor
    · let emb : Fin q → Fin (2 ^ B) := fun j =>
        ⟨j.1 * n + a.1, by
          have hj := j.2; have ha := a.2
          have : (j.1 + 1) * n ≤ q * n := Nat.mul_le_mul_right n hj
          rw [add_mul, one_mul] at this
          have hmul : q * n = n * q := mul_comm q n
          omega⟩
      have hemb_inj : Function.Injective emb := by
        intro j₁ j₂ h
        have hv : j₁.1 * n + a.1 = j₂.1 * n + a.1 := congrArg Fin.val h
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel hv))
      have hsub : (univ : Finset (Fin q)).image emb ⊆ S := by
        intro x hx
        rcases mem_image.mp hx with ⟨j, _, rfl⟩
        simp only [S, mem_filter, mem_univ, true_and, emb]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.2]
      calc
        q = #((univ : Finset (Fin q)).image emb) := by
              rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
        _ ≤ #S := Finset.card_le_card hsub
    · let f : Fin (2 ^ B) → Fin (q + 1) := fun x =>
        ⟨x.1 / n, by
          have hx := x.2
          have hlt : x.1 / n < q + 1 := by
            rw [Nat.div_lt_iff_lt_mul (by omega)]
            rw [add_mul, one_mul]
            have hmul : q * n = n * q := mul_comm q n
            omega
          exact hlt⟩
      have hinj : Set.InjOn f (S : Set (Fin (2 ^ B))) := by
        intro x hx y hy hxy
        have hmx : x.1 % n = a.1 := (mem_filter.mp hx).2
        have hmy : y.1 % n = a.1 := (mem_filter.mp hy).2
        have hdx : x.1 / n = y.1 / n := congrArg Fin.val hxy
        apply Fin.ext
        rw [← Nat.div_add_mod x.1 n, ← Nat.div_add_mod y.1 n, hdx, hmx, hmy]
      calc
        #S = #(S.image f) := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (Fin (q + 1)) := Finset.card_le_univ _
        _ = q + 1 := Fintype.card_fin _
  have hsum_card : #(univ.filter fun w : Fin B → Bool => ubDecodeSample hn w ∈ A) =
      ∑ a ∈ A, #(univ.filter fun w : Fin B → Bool => ubDecodeSample hn w = a) := by
    rw [← Finset.card_biUnion]
    · congr 1; ext w; simp
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro w h₁ h₂
      exact hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have hlo_nat :
      #A * (2 ^ B / n) ≤ #(univ.filter fun w : Fin B → Bool => ubDecodeSample hn w ∈ A) := by
    rw [hsum_card]
    calc
      #A * (2 ^ B / n) = ∑ _a ∈ A, (2 ^ B / n) := by simp
      _ ≤ ∑ a ∈ A, #(univ.filter fun w : Fin B → Bool => ubDecodeSample hn w = a) :=
          Finset.sum_le_sum fun a _ => (hcard_pre a).1
  have hhi_nat : #(univ.filter fun w : Fin B → Bool => ubDecodeSample hn w ∈ A) ≤
      #A * (2 ^ B / n + 1) := by
    rw [hsum_card]
    calc
      ∑ a ∈ A, #(univ.filter fun w : Fin B → Bool => ubDecodeSample hn w = a)
          ≤ ∑ _a ∈ A, (2 ^ B / n + 1) := Finset.sum_le_sum fun a _ => (hcard_pre a).2
      _ = #A * (2 ^ B / n + 1) := by simp
  have hexp_eq : (𝔼 w : Fin B → Bool, if ubDecodeSample hn w ∈ A then (1 : ℝ) else 0) =
      (#(univ.filter fun w : Fin B → Bool => ubDecodeSample hn w ∈ A) : ℝ) / ((2 : ℝ) ^ B) := by
    rw [expect_indicator_eq_dens]
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [hexp_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hA_le_n : (#A : ℝ) ≤ (n : ℝ) := by
    have : #A ≤ Fintype.card (Fin n) := Finset.card_le_univ A
    rw [Fintype.card_fin] at this; exact_mod_cast this
  have hq_le : ((2 ^ B / n : ℕ) : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ B := by
    have : 2 ^ B / n * n ≤ 2 ^ B := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hq_ge : (2 : ℝ) ^ B - (n : ℝ) ≤ ((2 ^ B / n : ℕ) : ℝ) * (n : ℝ) := by
    have h1 : 2 ^ B = n * (2 ^ B / n) + 2 ^ B % n := (Nat.div_add_mod _ _).symm
    have h2 : 2 ^ B % n < n := Nat.mod_lt _ (by omega)
    have h1R : (2 : ℝ) ^ B = (n : ℝ) * ((2 ^ B / n : ℕ) : ℝ) + ((2 ^ B % n : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h2R : ((2 ^ B % n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt h2
    linarith only [h1R, h2R]
  have hq_div_lo : 1 / (n : ℝ) - 1 / (2 : ℝ) ^ B ≤ ((2 ^ B / n : ℕ) : ℝ) / (2 : ℝ) ^ B := by
    rw [div_sub_div _ _ (ne_of_gt hn_pos) (ne_of_gt h2pos),
      div_le_div_iff₀ (mul_pos hn_pos h2pos) h2pos]
    nlinarith only [hq_ge, h2pos]
  have hq_div_hi : ((2 ^ B / n : ℕ) : ℝ) / (2 : ℝ) ^ B ≤ 1 / (n : ℝ) := by
    rw [div_le_div_iff₀ h2pos hn_pos]; linarith only [hq_le]
  have hloR : (#A : ℝ) * (((2 ^ B / n : ℕ) : ℝ) / (2 : ℝ) ^ B) ≤
      (#(univ.filter fun w : Fin B → Bool => ubDecodeSample hn w ∈ A) : ℝ) / (2 : ℝ) ^ B := by
    have h1 : (#A : ℝ) * ((2 ^ B / n : ℕ) : ℝ) ≤
        (#(univ.filter fun w : Fin B → Bool => ubDecodeSample hn w ∈ A) : ℝ) := by
      exact_mod_cast hlo_nat
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 (le_of_lt h2pos)
  have hhiR :
      (#(univ.filter fun w : Fin B → Bool => ubDecodeSample hn w ∈ A) : ℝ) / (2 : ℝ) ^ B ≤
      (#A : ℝ) * (((2 ^ B / n : ℕ) : ℝ) / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ B) := by
    have h1 : (#(univ.filter fun w : Fin B → Bool => ubDecodeSample hn w ∈ A) : ℝ) ≤
        (#A : ℝ) * (((2 ^ B / n : ℕ) : ℝ) + 1) := by exact_mod_cast hhi_nat
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt h2pos)
    have hrhs : (#A : ℝ) * (((2 ^ B / n : ℕ) : ℝ) + 1) / (2 : ℝ) ^ B =
        (#A : ℝ) * (((2 ^ B / n : ℕ) : ℝ) / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ B) := by ring
    linarith only [h2, hrhs]
  have hA_div_le : (#A : ℝ) / (2 : ℝ) ^ B ≤ (n : ℝ) / (2 : ℝ) ^ B :=
    div_le_div_of_nonneg_right hA_le_n (le_of_lt h2pos)
  rw [abs_le]
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hq_div_lo (Nat.cast_nonneg #A)
    have hring : (#A : ℝ) * (1 / (n : ℝ) - 1 / (2 : ℝ) ^ B) =
        (#A : ℝ) / (n : ℝ) - (#A : ℝ) / (2 : ℝ) ^ B := by ring
    linarith only [hloR, hmul, hring, hA_div_le]
  · have hmul := mul_le_mul_of_nonneg_left hq_div_hi (Nat.cast_nonneg #A)
    have hring1 : (#A : ℝ) * (((2 ^ B / n : ℕ) : ℝ) / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ B) =
        (#A : ℝ) * (((2 ^ B / n : ℕ) : ℝ) / (2 : ℝ) ^ B) + (#A : ℝ) / (2 : ℝ) ^ B := by ring
    have hring2 : (#A : ℝ) * (1 / (n : ℝ)) = (#A : ℝ) / (n : ℝ) := by ring
    linarith only [hhiR, hmul, hring1, hring2, hA_div_le]

/-- Hoeffding tail bound for `m` independent uniform `B`-bit samples via
`Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le`. -/
private theorem uniform_hoeffding_samples {m B : ℕ}
    (P : (Fin B → Bool) → Prop) [DecidablePred P] {γ : ℝ} (hγ : 0 ≤ γ) :
    (𝔼 ω : Fin m → (Fin B → Bool),
      if γ ≤ |(#((univ : Finset (Fin m)).filter fun j => P (ω j)) : ℝ) / (m : ℝ) -
          (𝔼 w : Fin B → Bool, if P w then (1 : ℝ) else 0)| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-((m : ℝ) * γ ^ 2 / 2)) := by
  classical
  let s : (Fin B → Bool) → ℝ := fun w => if P w then 1 else 0
  have hs : ∀ w, |s w| ≤ 1 := fun w => by dsimp only [s]; split_ifs <;> norm_num
  have hpmf := Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le (m := m) s hs hγ
  have htoReal : ((PMF.uniformOfFintype (Fin m → (Fin B → Bool))).toOuterMeasure
      {ω | γ ≤ |(∑ j : Fin m, s (ω j)) / (m : ℝ) - 𝔼 w, s w|}).toReal ≤
      2 * Real.exp (-((m : ℝ) * γ ^ 2) / 2) := by
    have hne_top : ENNReal.ofReal (2 * Real.exp (-((m : ℝ) * γ ^ 2) / 2)) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    have h1 := ENNReal.toReal_mono hne_top hpmf
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hcard :=
    Cslib.Probability.PMF.card_filter_univ_le_of_toOuterMeasure_uniformOfFintype_le
      (fun ω : Fin m → (Fin B → Bool) =>
        γ ≤ |(∑ j : Fin m, s (ω j)) / (m : ℝ) - 𝔼 w, s w|) htoReal
  have hsum_eq : ∀ ω : Fin m → (Fin B → Bool),
      (∑ j : Fin m, s (ω j)) = (#((univ : Finset (Fin m)).filter fun j => P (ω j)) : ℝ) := by
    intro ω; simp [s]
  simp_rw [← hsum_eq]
  rw [expect_indicator_eq_dens]
  have htot_pos : (0 : ℝ) < (Fintype.card (Fin m → (Fin B → Bool)) : ℝ) := by
    have : 0 < Fintype.card (Fin m → (Fin B → Bool)) := Fintype.card_pos
    exact_mod_cast this
  rw [div_le_iff₀ htot_pos]
  have hexp_eq : -((m : ℝ) * γ ^ 2 / 2) = -((m : ℝ) * γ ^ 2) / 2 := by ring
  rw [hexp_eq, mul_comm]
  exact hcard

/-! ### 3. Repaired Proposition `prop:bwise:basic` (`main.tex:1169-1171`) -/

/-- **Proposition `prop:bwise:basic` (`main.tex:1169-1171`, repaired per Note 5)**:
if `hBar` phases each draw a `2 * m`-wise independent `Ber(δ)` phase-selection family `H h` on
`Fin n` (`0 < δ ≤ 1`, `0 < β`), and `(1 - δ / 2) ^ hBar ≤ β` (which holds for
`hBar = ⌈2 δ⁻¹ ln(1 / β)⌉`), then letting `Vge h` denote the vertices not selected in any phase
`< h`, the probability that `#(Vge hBar) > β * n` is at most
`hBar * ((2 * m)² / (β * n * δ²)) ^ m`. -/
theorem proposition_bwise_basic_repaired {ι Y : Type*} [Fintype ι] [Nonempty ι]
    [Fintype Y] [DecidableEq Y] {n m hBar : ℕ} (hn : 1 ≤ n)
    (H : Fin hBar → ι → Fin n → Y)
    (hH : ∀ h : Fin hBar, IsKWiseIndependentHash (2 * m) (H h))
    (ber : Fin n → Y → Bool) {δ β : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ0 : 0 < β) (hmean : ∀ v : Fin n, (𝔼 y : Y, if ber v y then (1 : ℝ) else 0) = δ)
    (hcut : (1 - δ / 2) ^ hBar ≤ β) :
    let Vge : (Fin hBar → ι) → ℕ → Finset (Fin n) := fun S k =>
      univ.filter fun v => ∀ h : Fin hBar, h.1 < k → ber v (H h (S h) v) = false
    (𝔼 S : Fin hBar → ι, if β * (n : ℝ) < (#(Vge S hBar) : ℝ) then (1 : ℝ) else 0) ≤
      (hBar : ℝ) * ((((2 * m : ℕ) : ℝ) ^ 2) / ((β * (n : ℝ)) * δ ^ 2)) ^ m := by
  classical
  intro Vge
  let badPhase : Fin hBar → (Fin hBar → ι) → Prop := fun h S =>
    β * (n : ℝ) ≤ (#(Vge S h.1) : ℝ) ∧
    (#((Vge S h.1).filter fun v => ber v (H h (S h) v) = true) : ℝ) ≤
      (δ / 2) * (#(Vge S h.1) : ℝ)
  have hcover : ∀ S : Fin hBar → ι,
      β * (n : ℝ) < (#(Vge S hBar) : ℝ) → ∃ h : Fin hBar, badPhase h S := by
    intro S hgt
    by_contra hnone
    push Not at hnone
    have hstep : ∀ k : ℕ, k ≤ hBar → (#(Vge S k) : ℝ) ≤ (1 - δ / 2) ^ k * (n : ℝ) := by
      intro k
      induction k with
      | zero =>
          intro _
          have hcard : #(Vge S 0) = n := by
            have : Vge S 0 = univ := by ext v; simp [Vge]
            rw [this, Finset.card_univ, Fintype.card_fin]
          rw [hcard]; simp
      | succ k ihk =>
          intro hk
          have hklt : k < hBar := by omega
          have hge_beta : β * (n : ℝ) ≤ (#(Vge S k) : ℝ) := by
            have hsub : Vge S hBar ⊆ Vge S k := by
              intro v hv; simp only [Vge, mem_filter, mem_univ, true_and] at hv ⊢
              exact fun h hlt => hv h (by omega)
            have hle : (#(Vge S hBar) : ℝ) ≤ (#(Vge S k) : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
            linarith only [hgt, hle]
          have hgood : (δ / 2) * (#(Vge S k) : ℝ) <
              (#((Vge S k).filter fun v => ber v (H ⟨k, hklt⟩ (S ⟨k, hklt⟩) v) = true) : ℝ) := by
            by_contra hle; push Not at hle
            exact hnone ⟨k, hklt⟩ ⟨hge_beta, hle⟩
          have hsplit : #(Vge S (k + 1)) +
              #((Vge S k).filter fun v => ber v (H ⟨k, hklt⟩ (S ⟨k, hklt⟩) v) = true) =
              #(Vge S k) := by
            have hdisj : Disjoint (Vge S (k + 1))
                ((Vge S k).filter fun v => ber v (H ⟨k, hklt⟩ (S ⟨k, hklt⟩) v) = true) := by
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              have hfalse := (mem_filter.mp hv1).2 ⟨k, hklt⟩ (Nat.lt_succ_self k)
              have htrue := (mem_filter.mp hv2).2
              rw [hfalse] at htrue; exact Bool.false_ne_true htrue
            rw [← Finset.card_union_of_disjoint hdisj]
            congr 1; ext v
            simp only [Vge, mem_union, mem_filter, mem_univ, true_and]
            constructor
            · rintro (h1 | ⟨h1, _⟩)
              · exact fun h hlt => h1 h (Nat.lt_succ_of_lt hlt)
              · exact h1
            · intro h1
              cases hval : ber v (H ⟨k, hklt⟩ (S ⟨k, hklt⟩) v)
              · left
                intro h hlt
                rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
                · exact h1 h hlt'
                · have hfin : h = ⟨k, hklt⟩ := Fin.ext heq
                  exact hfin ▸ hval
              · right; exact ⟨h1, rfl⟩
          have hsplitR : (#(Vge S (k + 1)) : ℝ) +
              (#((Vge S k).filter fun v => ber v (H ⟨k, hklt⟩ (S ⟨k, hklt⟩) v) = true) : ℝ) =
              (#(Vge S k) : ℝ) := by exact_mod_cast hsplit
          have hnext : (#(Vge S (k + 1)) : ℝ) ≤ (1 - δ / 2) * (#(Vge S k) : ℝ) := by
            linarith only [hsplitR, hgood]
          have hih := ihk (by omega)
          calc
            (#(Vge S (k + 1)) : ℝ) ≤ (1 - δ / 2) * (#(Vge S k) : ℝ) := hnext
            _ ≤ (1 - δ / 2) * ((1 - δ / 2) ^ k * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hih (by linarith only [hδ1])
            _ = (1 - δ / 2) ^ (k + 1) * (n : ℝ) := by rw [pow_succ]; ring
    have hfinal := hstep hBar le_rfl
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmul := mul_le_mul_of_nonneg_right hcut hn_nn
    linarith only [hgt, hfinal, hmul]
  have hper_h : ∀ h : Fin hBar,
      (𝔼 S : Fin hBar → ι, if badPhase h S then (1 : ℝ) else 0) ≤
        ((((2 * m : ℕ) : ℝ) ^ 2) / ((β * (n : ℝ)) * δ ^ 2)) ^ m := by
    intro h
    rw [ubExpectPiSplit h]
    have hpt : ∀ rest : {i : Fin hBar // i ≠ h} → ι,
        (𝔼 cur : ι,
          if badPhase h (fun i => if hi : i = h then cur else rest ⟨i, hi⟩) then (1 : ℝ) else 0) ≤
          ((((2 * m : ℕ) : ℝ) ^ 2) / ((β * (n : ℝ)) * δ ^ 2)) ^ m := by
      intro rest
      let S_of : ι → Fin hBar → ι := fun cur i => if hi : i = h then cur else rest ⟨i, hi⟩
      let Ffixed : Finset (Fin n) := univ.filter fun v =>
        ∀ (h' : Fin hBar) (hlt : h'.1 < h.1),
          ber v (H h' (rest ⟨h', Fin.ne_of_val_ne (Nat.ne_of_lt hlt)⟩) v) = false
      have hVge_eq : ∀ cur : ι, Vge (S_of cur) h.1 = Ffixed := by
        intro cur; ext v
        simp only [Vge, Ffixed, S_of, mem_filter, mem_univ, true_and]
        constructor
        · intro hv h' hlt
          have hne : h' ≠ h := Fin.ne_of_val_ne (Nat.ne_of_lt hlt)
          simpa [hne] using hv h' hlt
        · intro hv h' hlt
          have hne : h' ≠ h := Fin.ne_of_val_ne (Nat.ne_of_lt hlt)
          simpa [hne] using hv h' hlt
      by_cases hFge : β * (n : ℝ) ≤ (#Ffixed : ℝ)
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hFpos : (0 : ℝ) < (#Ffixed : ℝ) := lt_of_lt_of_le (mul_pos hβ0 hn_pos) hFge
        have hFne : Ffixed.Nonempty := Finset.card_pos.mp (by exact_mod_cast hFpos)
        have hcor := corollary_kwise_subset_exact (hH h) Ffixed hFne ber hδ0 (fun v _ => hmean v)
        have hsub : (univ.filter fun cur : ι => badPhase h (S_of cur)) ⊆
            (univ.filter fun cur : ι =>
              (δ / 2) * (#Ffixed : ℝ) ≤
                |(#(Ffixed.filter fun v => ber v (H h cur v)) : ℝ) - δ * (#Ffixed : ℝ)|) := by
          intro cur hcur
          simp only [badPhase, mem_filter, mem_univ, true_and, hVge_eq cur] at hcur ⊢
          have hcur_eq : S_of cur h = cur := by simp [S_of]
          rw [hcur_eq] at hcur
          have hneg : (δ / 2) * (#Ffixed : ℝ) ≤ δ * (#Ffixed : ℝ) -
              (#(Ffixed.filter fun v => ber v (H h cur v)) : ℝ) := by
            linarith only [hcur.2]
          rw [abs_sub_comm]
          exact hneg.trans (le_abs_self _)
        have hdens_le : (𝔼 cur : ι, if badPhase h (S_of cur) then (1 : ℝ) else 0) ≤
            (dens (univ.filter fun cur : ι =>
              (δ / 2) * (#Ffixed : ℝ) ≤
                |(#(Ffixed.filter fun v => ber v (H h cur v)) : ℝ) - δ * (#Ffixed : ℝ)|) : ℝ) := by
          rw [expect_indicator_eq_dens, Finset.dens_eq_card_div_card]
          push_cast
          exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
            (Nat.cast_nonneg _)
        have hbase_le :
            (((2 * m : ℕ) : ℝ) ^ 2) / ((#Ffixed : ℝ) * δ ^ 2) ≤
              (((2 * m : ℕ) : ℝ) ^ 2) / ((β * (n : ℝ)) * δ ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _)
            (mul_pos (mul_pos hβ0 hn_pos) (sq_pos_of_pos hδ0))
            (mul_le_mul_of_nonneg_right hFge (sq_nonneg δ))
        exact hdens_le.trans (hcor.trans (pow_le_pow_left₀ (by positivity) hbase_le m))
      · have hzero : ∀ cur : ι, ¬ badPhase h (S_of cur) := by
          intro cur hbad
          dsimp only [badPhase] at hbad
          rw [hVge_eq cur] at hbad
          exact hFge hbad.1
        have : (𝔼 cur : ι, if badPhase h (S_of cur) then (1 : ℝ) else 0) = 0 := by
          simp [hzero]
        rw [this]; positivity
    calc
      (𝔼 rest : {i : Fin hBar // i ≠ h} → ι,
          𝔼 cur : ι,
            if badPhase h (fun i => if hi : i = h then cur else rest ⟨i, hi⟩) then (1 : ℝ) else 0)
          ≤ 𝔼 _rest : {i : Fin hBar // i ≠ h} → ι,
              ((((2 * m : ℕ) : ℝ) ^ 2) / ((β * (n : ℝ)) * δ ^ 2)) ^ m :=
            ubExpect_mono hpt
      _ = ((((2 * m : ℕ) : ℝ) ^ 2) / ((β * (n : ℝ)) * δ ^ 2)) ^ m := Fintype.expect_const _
  have hpoint : ∀ S : Fin hBar → ι,
      (if β * (n : ℝ) < (#(Vge S hBar) : ℝ) then (1 : ℝ) else 0) ≤
        ∑ h : Fin hBar, if badPhase h S then (1 : ℝ) else 0 := by
    intro S
    by_cases hgt : β * (n : ℝ) < (#(Vge S hBar) : ℝ)
    · simp only [hgt, ↓reduceIte]
      obtain ⟨h₀, hh₀⟩ := hcover S hgt
      calc
        (1 : ℝ) = if badPhase h₀ S then 1 else 0 := by simp [hh₀]
        _ ≤ ∑ h : Fin hBar, if badPhase h S then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun h => if badPhase h S then (1 : ℝ) else 0)
              (fun h _ => by split_ifs <;> norm_num) (mem_univ h₀)
    · simp only [hgt, ↓reduceIte]
      exact Finset.sum_nonneg fun h _ => by split_ifs <;> norm_num
  calc
    (𝔼 S : Fin hBar → ι, if β * (n : ℝ) < (#(Vge S hBar) : ℝ) then (1 : ℝ) else 0)
        ≤ 𝔼 S : Fin hBar → ι, ∑ h : Fin hBar, if badPhase h S then (1 : ℝ) else 0 :=
          ubExpect_mono hpoint
    _ = ∑ h : Fin hBar, 𝔼 S : Fin hBar → ι, if badPhase h S then (1 : ℝ) else 0 :=
          ubExpect_sum univ _
    _ ≤ ∑ _h : Fin hBar, ((((2 * m : ℕ) : ℝ) ^ 2) / ((β * (n : ℝ)) * δ ^ 2)) ^ m :=
          Finset.sum_le_sum fun h _ => hper_h h
    _ = (hBar : ℝ) * ((((2 * m : ℕ) : ℝ) ^ 2) / ((β * (n : ℝ)) * δ ^ 2)) ^ m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### 4. Theorem `thm:findrv2` (`main.tex:1023-1026`) -/

/-- Number of `(F, k)`-viable vertices inside a given subset `V ⊆ Fin n`. -/
noncomputable def viableCountIn {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f : ℝ) (ℓ : ℕ)
    (F V : Finset (Fin n)) (k : ℕ) : ℕ := by
  classical
  exact #(V.filter fun v => IsViable G d ρ φ L c_t c_f ℓ F k v)

theorem viableCountIn_eq {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f : ℝ) (ℓ : ℕ)
    (F V S : Finset (Fin n)) (k : ℕ)
    (hS : ∀ v : Fin n, v ∈ S ↔ v ∈ V ∧ IsViable G d ρ φ L c_t c_f ℓ F k v) :
    viableCountIn G d ρ φ L c_t c_f ℓ F V k = #S := by
  classical
  unfold viableCountIn
  congr 1; ext v; simp [hS]

/-- Good-phase event `GoodPhase h` for phase `h : Fin (ubHBar r ε)`:
1. `#V_h ≤ 2 * δ * n`,
2. if `#F_h ≥ β * n`, then `k_h ≥ 1`, and
3. if `k_h ≥ 1`, then at least `(ubCv / 8) * δ * n` vertices in `V_h` are `(F_h, k_h)`-viable. -/
@[expose] noncomputable def GoodPhase {n N r : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ)
    (L : Fin n ↪ Fin N) (ε : ℝ) (h : Fin (ubHBar r ε))
    (seed : UbSeed r N ε) : Prop :=
  let H := ubDecodeH r N ε seed.1
  let T := ubDecodeT r N ε seed.2.1
  let S2 := ubDecodeS2 r N ε hn seed.2.2
  let Fh := globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
    (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε) H T S2 h.1
  let kh := globpartK G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
    (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε) H T S2 h
  let Vh := (univ : Finset (Fin n)).filter fun v => H h (L v) = true
  (#Vh : ℝ) ≤ 2 * ubDelta r ε * (n : ℝ) ∧
  (ubBeta ε * (n : ℝ) ≤ (#Fh : ℝ) → 1 ≤ kh) ∧
  (1 ≤ kh → (ubCv r ε / 8) * ubDelta r ε * (n : ℝ) ≤
    (viableCountIn G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
      (ubSteps r ε) Fh Vh kh : ℝ))

/-- Upper bound on `#V_h` extracted from `GoodPhase`. -/
theorem GoodPhase.card_Vh_le {n N r : ℕ} {hn : 1 ≤ n}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {d : ℕ}
    {L : Fin n ↪ Fin N} {ε : ℝ} {h : Fin (ubHBar r ε)} {seed : UbSeed r N ε}
    (hGood : GoodPhase hn G d L ε h seed) :
    (#((univ : Finset (Fin n)).filter fun v => ubDecodeH r N ε seed.1 h (L v) = true) : ℝ) ≤
      2 * ubDelta r ε * (n : ℝ) :=
  hGood.1

/-- Viable-vertex lower bound extracted from `GoodPhase` whenever `1 ≤ k_h`. -/
theorem GoodPhase.viableCount_ge {n N r : ℕ} {hn : 1 ≤ n}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {d : ℕ}
    {L : Fin n ↪ Fin N} {ε : ℝ} {h : Fin (ubHBar r ε)} {seed : UbSeed r N ε}
    (hGood : GoodPhase hn G d L ε h seed)
    (hk : 1 ≤ globpartK G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
      (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
      (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1) (ubDecodeS2 r N ε hn seed.2.2) h) :
    (ubCv r ε / 8) * ubDelta r ε * (n : ℝ) ≤
      (viableCountIn G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubSteps r ε)
        (globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
          (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
          (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1) (ubDecodeS2 r N ε hn seed.2.2) h.1)
        ((univ : Finset (Fin n)).filter fun v => ubDecodeH r N ε seed.1 h (L v) = true)
        (globpartK G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
          (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
          (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1) (ubDecodeS2 r N ε hn seed.2.2) h) :
        ℝ) :=
  hGood.2.2 hk

/-- Congruence of `GoodPhase` across two `sT` seeds yielding the same free set `F_h`. -/
theorem goodPhase_iff_of_free_eq {n N r : ℕ} {hn : 1 ≤ n}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ)
    (L : Fin n ↪ Fin N) (ε : ℝ) (h : Fin (ubHBar r ε))
    (sH : UbSeedH r N ε) (sT₁ sT₂ : UbSeedT r N ε) (sS2 : UbSeedS2 r N ε)
    (hF : globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
        (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
        (ubDecodeH r N ε sH) (ubDecodeT r N ε sT₁) (ubDecodeS2 r N ε hn sS2) h.1 =
      globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
        (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
        (ubDecodeH r N ε sH) (ubDecodeT r N ε sT₂) (ubDecodeS2 r N ε hn sS2) h.1) :
    GoodPhase hn G d L ε h (sH, sT₁, sS2) ↔ GoodPhase hn G d L ε h (sH, sT₂, sS2) := by
  unfold GoodPhase
  simp only [globpartK_eq, hF]

/-- **Theorem `thm:findrv2` (`main.tex:1023-1026`)**: for every `K_r`-minor-free `d`-bounded-degree
graph on `Fin n` with `ubMinN r ε ≤ n ≤ N`, `d ≥ 1`, and `0 < ε ≤ 1`, the probability over
`seed : UbSeed r N ε` that `GoodPhase h seed` fails for any phase `h : Fin (ubHBar r ε)` is at
most `ε / 24`. In particular, with probability at least `1 - ε / 24`, for every phase `h`,
whenever `#F_h ≥ β * n`, `findr` returns `k_h ≥ 1` and at least `(ubCv / 8) * δ * n` vertices in
`V_h` are `(F_h, k_h)`-viable. -/
theorem theorem_findr_v2 {n d N r : ℕ} (hd : 1 ≤ d) (hnN : n ≤ N)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d)
    (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin r)) G)
    (L : Fin n ↪ Fin N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hn : ubMinN r ε ≤ n) :
    have hn1 : 1 ≤ n := (by have := ubMinN_ge_two r ε; omega)
    (𝔼 seed : UbSeed r N ε,
      propInd (¬ ∀ h : Fin (ubHBar r ε), GoodPhase hn1 G d L ε h seed)) ≤
      ε / 24 := by
  classical
  intro hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hβ0 := ubBeta_pos hε0
  have hβ1 := ubBeta_le_one hε1
  have hφ0 := ubPhi_pos r ε
  have hδ0 := ubDelta_pos r ε
  have hcv0 := ubCv_pos r hε0
  have hHpos : (0 : ℝ) < (ubHBar r ε : ℝ) := by exact_mod_cast ubHBar_pos r ε
  have hLk_pos : (0 : ℝ) < ((ubRhoExp r ε + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨htail_viab, htail_all⟩ := ub_kwise_tail_le r hε0 hε1 hn
  have hhoeff := ub_hoeffding_le r hε0
  have hbias_extra := ub_sample_bias_le r hε0
  have hbias_B : (n : ℝ) / ((2 : ℝ) ^ ubSampleBits r N ε) ≤ ubCv r ε / 32 := by
    have hn_le_clog : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (max N 2) := by
      have h1 : n ≤ 2 ^ Nat.clog 2 (max N 2) :=
        hnN.trans ((le_max_left N 2).trans (Nat.le_pow_clog (by omega) (max N 2)))
      exact_mod_cast h1
    have hsplit : (2 : ℝ) ^ ubSampleBits r N ε =
        (2 : ℝ) ^ Nat.clog 2 (max N 2) * (2 : ℝ) ^ ubSampleExtraBits r ε := by
      unfold ubSampleBits; rw [pow_add]
    have hrew : (n : ℝ) / ((2 : ℝ) ^ Nat.clog 2 (max N 2) * (2 : ℝ) ^ ubSampleExtraBits r ε) =
        ((n : ℝ) / (2 : ℝ) ^ Nat.clog 2 (max N 2)) * (1 / (2 : ℝ) ^ ubSampleExtraBits r ε) := by
      ring
    rw [hsplit, hrew]
    have h1 : (n : ℝ) / (2 : ℝ) ^ Nat.clog 2 (max N 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr hn_le_clog
    calc
      (n : ℝ) / (2 : ℝ) ^ Nat.clog 2 (max N 2) * (1 / (2 : ℝ) ^ ubSampleExtraBits r ε)
          ≤ 1 * (1 / (2 : ℝ) ^ ubSampleExtraBits r ε) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 / (2 : ℝ) ^ ubSampleExtraBits r ε := one_mul _
      _ ≤ ubCv r ε / 32 := hbias_extra
  have hper_h : ∀ h : Fin (ubHBar r ε),
      (𝔼 seed : UbSeed r N ε, if GoodPhase hn1 G d L ε h seed then (0 : ℝ) else 1) ≤
        ε / (24 * (ubHBar r ε : ℝ)) := by
    intro h
    let MidGood : UbSeed r N ε → Prop := fun seed =>
      let H := ubDecodeH r N ε seed.1
      let T := ubDecodeT r N ε seed.2.1
      let S2 := ubDecodeS2 r N ε hn1 seed.2.2
      let Fh := globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
        (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε) H T S2 h.1
      let kh := globpartK G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
        (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε) H T S2 h
      (ubBeta ε * (n : ℝ) ≤ (#Fh : ℝ) → 1 ≤ kh) ∧
      (1 ≤ kh → (ubCv r ε / 4) * (n : ℝ) ≤
        (viableCountIn G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
          (ubSteps r ε) Fh univ kh : ℝ))
    let BadH : UbSeed r N ε → Prop := fun seed =>
      MidGood seed ∧ ¬ GoodPhase hn1 G d L ε h seed
    have hsplit_ind : ∀ seed : UbSeed r N ε,
        (if GoodPhase hn1 G d L ε h seed then (0 : ℝ) else 1) ≤
          (if MidGood seed then (0 : ℝ) else 1) + (if BadH seed then (1 : ℝ) else 0) := by
      intro seed
      by_cases hg : GoodPhase hn1 G d L ε h seed
      · simp [hg, BadH]; split_ifs <;> norm_num
      · by_cases hm : MidGood seed
        · simp [hg, hm, BadH]
        · simp [hg, hm, BadH]
    have hpartA : (𝔼 seed : UbSeed r N ε, if MidGood seed then (0 : ℝ) else 1) ≤
        ε / (96 * (ubHBar r ε : ℝ)) := by
      rw [ubExpectProdEq]
      refine (ubExpect_mono fun sH => ?_).trans_eq (Fintype.expect_const _)
      rw [ubExpectProdEq]
      refine (ubExpect_mono fun sT => ?_).trans_eq (Fintype.expect_const _)
      rw [ubExpectPiSplit h]
      refine (ubExpect_mono fun restS2 => ?_).trans_eq (Fintype.expect_const _)
      let S2_of :
          (Fin (ubSamples r ε) → (Fin (ubSampleBits r N ε) → Bool)) → UbSeedS2 r N ε :=
        fun cur i => if hi : i = h then cur else restS2 ⟨i, hi⟩
      let Ffixed := globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
        (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
        (ubDecodeH r N ε sH) (ubDecodeT r N ε sT)
        (ubDecodeS2 r N ε hn1 (S2_of (fun _ _ => false))) h.1
      have hFh_const : ∀ cur,
          globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
            (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
            (ubDecodeH r N ε sH) (ubDecodeT r N ε sT) (ubDecodeS2 r N ε hn1 (S2_of cur)) h.1 =
          Ffixed := by
        intro cur
        apply globpartFree_congr_prefix
        intro h' hlt
        refine ⟨rfl, rfl, ?_⟩
        funext j
        have hne : h' ≠ h := Fin.ne_of_val_ne (Nat.ne_of_lt hlt)
        simp [ubDecodeS2, S2_of, hne]
      let ViabQ : Fin (ubRhoExp r ε) → Finset (Fin n) := fun q =>
        univ.filter fun v => IsViable G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
          (ubSteps r ε) Ffixed (2 ^ q.1) v
      let badQ : Fin (ubRhoExp r ε) →
          (Fin (ubSamples r ε) → (Fin (ubSampleBits r N ε) → Bool)) → Prop := fun q cur =>
        ubCv r ε / 8 ≤
          |(#((univ : Finset (Fin (ubSamples r ε))).filter fun j =>
              ubDecodeSample hn1 (cur j) ∈ ViabQ q) : ℝ) / (ubSamples r ε : ℝ) -
            (𝔼 w : Fin (ubSampleBits r N ε) → Bool,
              if ubDecodeSample hn1 w ∈ ViabQ q then (1 : ℝ) else 0)|
      have himp : ∀ cur, ¬ MidGood (sH, sT, S2_of cur) → ∃ q : Fin (ubRhoExp r ε), badQ q cur := by
        intro cur hnot
        by_contra hall
        push Not at hall
        apply hnot
        dsimp only [MidGood]
        rw [hFh_const cur]
        have hS2h :
            ubDecodeS2 r N ε hn1 (S2_of cur) h = fun j => ubDecodeSample hn1 (cur j) := by
          funext j; simp [ubDecodeS2, S2_of]
        have hk_eq : globpartK G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
            (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
            (ubDecodeH r N ε sH) (ubDecodeT r N ε sT) (ubDecodeS2 r N ε hn1 (S2_of cur)) h =
            findrPhase G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubSamples r ε) Ffixed
              (fun j => ubDecodeSample hn1 (cur j)) := by
          rw [globpartK_eq, hFh_const cur, hS2h]
        rw [hk_eq]
        have hm_pos : (0 : ℝ) < (ubSamples r ε : ℝ) := by exact_mod_cast ubSamples_pos r ε
        have happrox : ∀ q : Fin (ubRhoExp r ε),
            |(viableSampleCount G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
                (ubSteps r ε) (ubSamples r ε) Ffixed (2 ^ q.1)
                (fun j => ubDecodeSample hn1 (cur j)) : ℝ) / (ubSamples r ε : ℝ) -
              (#(ViabQ q) : ℝ) / (n : ℝ)| < ubCv r ε / 8 + ubCv r ε / 32 := by
          intro q
          have h1 := hall q
          have h2 := (abs_expect_decodeSample_sub_le hn1 (ViabQ q)).trans hbias_B
          have hcnt : viableSampleCount G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
                (ubSteps r ε) (ubSamples r ε) Ffixed (2 ^ q.1)
                (fun j => ubDecodeSample hn1 (cur j)) =
              #((univ : Finset (Fin (ubSamples r ε))).filter fun j =>
                ubDecodeSample hn1 (cur j) ∈ ViabQ q) :=
            viableSampleCount_eq G d _ _ L _ _ _ _ Ffixed _ _ (ViabQ q) (fun v => by simp [ViabQ])
          rw [hcnt]
          have htri := abs_sub_le
            ((#((univ : Finset (Fin (ubSamples r ε))).filter fun j =>
              ubDecodeSample hn1 (cur j) ∈ ViabQ q) : ℝ) / (ubSamples r ε : ℝ))
            (𝔼 w : Fin (ubSampleBits r N ε) → Bool,
              if ubDecodeSample hn1 w ∈ ViabQ q then (1 : ℝ) else 0)
            ((#(ViabQ q) : ℝ) / (n : ℝ))
          linarith only [h1, h2, htri]
        constructor
        · intro hFge
          obtain ⟨q₀, hq₀⟩ := theorem_isoperimetric_guarantee hn1 hd G hdeg hfree L hβ0 hβ1 hφ0
            Ffixed hFge
          have hsub_viab : (Ffixed.filter fun v =>
              (3 * ubBeta ε / (16 * (ubRhoExp r ε : ℝ))) * (ubSteps r ε : ℝ) ≤
                (#((univ : Finset (Fin (ubSteps r ε))).filter fun t =>
                  ∃ k' ∈ Finset.Icc (2 ^ q₀.1) (2 * 2 ^ q₀.1),
                    k' ≤ #(truncSupp G d (ubRho r ε) (t.1 + 1) v) ∧
                    cutConductance G d (levelSet G d (ubRho r ε) L v (t.1 + 1) k') ≤ ubPhi r ε ∧
                    ((ubBeta ε) ^ 2 / (512 * (ubScaleCount r ε : ℝ) ^ 2)) *
                        ((2 ^ q₀.1 : ℕ) : ℝ) ≤
                      (#(levelSet G d (ubRho r ε) L v (t.1 + 1) k' ∩ Ffixed) : ℝ)) : ℝ)) ⊆
              ViabQ q₀ := by
            intro v hv
            simp only [ViabQ, mem_filter, mem_univ, true_and] at hv ⊢
            change ubCt r ε * (ubSteps r ε : ℝ) ≤ _
            refine hv.2.trans ?_
            have htsub : ((univ : Finset (Fin (ubSteps r ε))).filter fun t =>
                  ∃ k' ∈ Finset.Icc (2 ^ q₀.1) (2 * 2 ^ q₀.1),
                    k' ≤ #(truncSupp G d (ubRho r ε) (t.1 + 1) v) ∧
                    cutConductance G d (levelSet G d (ubRho r ε) L v (t.1 + 1) k') ≤ ubPhi r ε ∧
                    ((ubBeta ε) ^ 2 / (512 * (ubScaleCount r ε : ℝ) ^ 2)) *
                        ((2 ^ q₀.1 : ℕ) : ℝ) ≤
                      (#(levelSet G d (ubRho r ε) L v (t.1 + 1) k' ∩ Ffixed) : ℝ)) ⊆
                ((univ : Finset (Fin (ubSteps r ε))).filter fun t =>
                  ubCf r ε * ((2 ^ q₀.1 : ℕ) : ℝ) ≤
                    (#(cluster G d (ubRho r ε) (ubPhi r ε) L v (t.1 + 1) (2 ^ q₀.1) ∩
                      Ffixed) : ℝ)) := by
              intro t ht
              simp only [mem_filter, mem_univ, true_and] at ht ⊢
              rcases ht with ⟨k', hk'icc, hk'supp, hk'cond, hk'dense⟩
              have hk'1 := (Finset.mem_Icc.mp hk'icc).1
              have hk'2 := (Finset.mem_Icc.mp hk'icc).2
              have hcl := levelSet_subset_cluster G d (ubRho r ε) (ubPhi r ε) L v (t.1 + 1)
                (2 ^ q₀.1) k' (Nat.one_le_pow _ 2 (by omega)) hk'1 hk'2 hk'supp hk'cond
              have hinter_le :
                  (#(levelSet G d (ubRho r ε) L v (t.1 + 1) k' ∩ Ffixed) : ℝ) ≤
                  (#(cluster G d (ubRho r ε) (ubPhi r ε) L v (t.1 + 1) (2 ^ q₀.1) ∩
                    Ffixed) : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right hcl)
              exact hk'dense.trans hinter_le
            exact_mod_cast Finset.card_le_card htsub
          have hviab_ge : ubCv r ε ≤ (#(ViabQ q₀) : ℝ) / (n : ℝ) := by
            rw [le_div_iff₀ hn_pos]
            exact hq₀.trans (by exact_mod_cast Finset.card_le_card hsub_viab)
          have hclose := (abs_lt.mp (happrox q₀)).1
          have hemp_ge : ubCv r ε / 2 ≤
              (viableSampleCount G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
                (ubSteps r ε) (ubSamples r ε) Ffixed (2 ^ q₀.1)
                (fun j => ubDecodeSample hn1 (cur j)) : ℝ) / (ubSamples r ε : ℝ) := by
            linarith only [hviab_ge, hclose, hcv0]
          exact findrPhase_pos_of_exists_good G d (ubRho r ε) (ubPhi r ε) L
            (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubSamples r ε)
            Ffixed (fun j => ubDecodeSample hn1 (cur j)) q₀ ((le_div_iff₀ hm_pos).mp hemp_ge)
        · intro hkpos
          rcases findrPhase_eq_zero_or_pow G d (ubRho r ε) (ubPhi r ε) L
              (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubSamples r ε)
              Ffixed (fun j => ubDecodeSample hn1 (cur j)) with h0 | ⟨q, hq_eq, hq_cnt⟩
          · omega
          · rw [hq_eq]
            have hemp : ubCv r ε / 2 ≤
                (viableSampleCount G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
                  (ubSteps r ε) (ubSamples r ε) Ffixed (2 ^ q.1)
                  (fun j => ubDecodeSample hn1 (cur j)) : ℝ) / (ubSamples r ε : ℝ) :=
              (le_div_iff₀ hm_pos).mpr hq_cnt
            have hclose := (abs_lt.mp (happrox q)).2
            have hfrac : ubCv r ε / 4 ≤ (#(ViabQ q) : ℝ) / (n : ℝ) := by
              linarith only [hemp, hclose, hcv0]
            have hvc : viableCountIn G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
                (ubSteps r ε) Ffixed univ (2 ^ q.1) = #(ViabQ q) :=
              viableCountIn_eq G d _ _ L _ _ _ Ffixed univ (ViabQ q) (2 ^ q.1)
                (fun v => by simp [ViabQ])
            rw [hvc]
            exact (le_div_iff₀ hn_pos).mp hfrac
      have hpoint_cur : ∀ cur,
          (if MidGood (sH, sT, S2_of cur) then (0 : ℝ) else 1) ≤
            ∑ q : Fin (ubRhoExp r ε), if badQ q cur then (1 : ℝ) else 0 := by
        intro cur
        by_cases hm : MidGood (sH, sT, S2_of cur)
        · simp only [hm, ↓reduceIte]
          exact Finset.sum_nonneg fun q _ => by split_ifs <;> norm_num
        · simp only [hm, ↓reduceIte]
          obtain ⟨q₀, hq₀⟩ := himp cur hm
          calc
            (1 : ℝ) = if badQ q₀ cur then 1 else 0 := by simp [hq₀]
            _ ≤ ∑ q : Fin (ubRhoExp r ε), if badQ q cur then (1 : ℝ) else 0 :=
                Finset.single_le_sum (f := fun q => if badQ q cur then (1 : ℝ) else 0)
                  (fun q _ => by split_ifs <;> norm_num) (mem_univ q₀)
      calc
        (𝔼 cur, if MidGood (sH, sT, S2_of cur) then (0 : ℝ) else 1)
            ≤ 𝔼 cur, ∑ q : Fin (ubRhoExp r ε), if badQ q cur then (1 : ℝ) else 0 :=
              ubExpect_mono hpoint_cur
        _ = ∑ q : Fin (ubRhoExp r ε), 𝔼 cur, if badQ q cur then (1 : ℝ) else 0 :=
              ubExpect_sum univ _
        _ ≤ ∑ _q : Fin (ubRhoExp r ε),
              2 * Real.exp (-((ubSamples r ε : ℝ) * (ubCv r ε / 8) ^ 2 / 2)) :=
              Finset.sum_le_sum fun q _ =>
                uniform_hoeffding_samples
                  (fun w => ubDecodeSample hn1 w ∈ ViabQ q) (by positivity)
        _ = (ubRhoExp r ε : ℝ) *
              (2 * Real.exp (-((ubSamples r ε : ℝ) * (ubCv r ε / 8) ^ 2 / 2))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((ubRhoExp r ε + 1 : ℕ) : ℝ) *
              (ε / (96 * (ubHBar r ε : ℝ) * ((ubRhoExp r ε + 1 : ℕ) : ℝ))) := by
              have hle1 : (ubRhoExp r ε : ℝ) ≤ ((ubRhoExp r ε + 1 : ℕ) : ℝ) := by
                push_cast; linarith
              exact mul_le_mul hle1 hhoeff (by positivity) (by positivity)
        _ = ε / (96 * (ubHBar r ε : ℝ)) := by
              have hne : ((ubRhoExp r ε + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hLk_pos
              field_simp [hne]
    have hpartB : (𝔼 seed : UbSeed r N ε, if BadH seed then (1 : ℝ) else 0) ≤
        2 * (ε / (96 * (ubHBar r ε : ℝ))) := by
      have hswap : (𝔼 seed : UbSeed r N ε, if BadH seed then (1 : ℝ) else 0) =
          𝔼 p : UbSeedT r N ε × UbSeedS2 r N ε, 𝔼 sH : UbSeedH r N ε,
            if BadH (sH, p.1, p.2) then (1 : ℝ) else 0 := by
        rw [ubExpectProdEq, ubExpect_comm]
      rw [hswap]
      refine (ubExpect_mono fun ⟨sT, sS2⟩ => ?_).trans_eq (Fintype.expect_const _)
      rw [ubExpectPiSplit h]
      refine (ubExpect_mono fun restH => ?_).trans_eq (Fintype.expect_const _)
      let sH_of : (Fin (ubBwise r ε * ubFieldH r N ε) → Bool) → UbSeedH r N ε :=
        fun cur i => if hi : i = h then cur else restH ⟨i, hi⟩
      let Ffixed := globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
        (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
        (ubDecodeH r N ε (sH_of (fun _ => false))) (ubDecodeT r N ε sT)
        (ubDecodeS2 r N ε hn1 sS2) h.1
      let kfixed := findrPhase G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
        (ubSteps r ε) (ubRhoExp r ε) (ubSamples r ε) Ffixed (ubDecodeS2 r N ε hn1 sS2 h)
      have hFh_const : ∀ cur,
          globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
            (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
            (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT) (ubDecodeS2 r N ε hn1 sS2) h.1 =
          Ffixed := by
        intro cur
        apply globpartFree_congr_prefix
        intro h' hlt
        have hne : h' ≠ h := Fin.ne_of_val_ne (Nat.ne_of_lt hlt)
        exact ⟨by funext x; simp [ubDecodeH, sH_of, hne], rfl, rfl⟩
      have hkh_const : ∀ cur,
          globpartK G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
            (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
            (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT) (ubDecodeS2 r N ε hn1 sS2) h =
          kfixed := fun cur => by rw [globpartK_eq, hFh_const cur]
      let hhash :
          (Fin (ubBwise r ε * ubFieldH r N ε) → Bool) → Fin n → Fin (2 ^ ubFieldH r N ε) :=
        fun cur v => polyHashBits (ubBwise r ε) (ubFieldH r N ε) N
          (ubFieldH_pos r N ε) (ubFieldH_ge_N r N ε) cur (L v)
      have hh_ind : IsKWiseIndependentHash (2 * ubBHalf r ε) hhash := by
        have hbase := isKWiseIndependentHash_polyHashBits (ubBwise r ε) (ubFieldH r N ε) N
          (ubFieldH_pos r N ε) (ubFieldH_ge_N r N ε)
        exact hbase.comp L.injective
      let ber : Fin n → Fin (2 ^ ubFieldH r N ε) → Bool := fun _ y =>
        decide (y.1 < 2 ^ (ubFieldH r N ε - ubDeltaExp r ε))
      have hber_mean : ∀ v : Fin n,
          (𝔼 y : Fin (2 ^ ubFieldH r N ε), if ber v y then (1 : ℝ) else 0) = ubDelta r ε := by
        intro v
        have h1 := expect_ber_threshold (ubFieldH r N ε) (ubDeltaExp r ε)
          (ubFieldH_ge_deltaExp r N ε)
        have hrew : (𝔼 y : Fin (2 ^ ubFieldH r N ε), if ber v y then (1 : ℝ) else 0) =
            𝔼 y : Fin (2 ^ ubFieldH r N ε),
              if y.1 < 2 ^ (ubFieldH r N ε - ubDeltaExp r ε) then (1 : ℝ) else 0 := by
          congr 1; funext y; simp [ber]
        rw [hrew, h1, ubDelta_eq_inv_pow]
      have hber_eq : ∀ cur v, ber v (hhash cur v) = ubDecodeH r N ε (sH_of cur) h (L v) := by
        intro cur v
        rw [ubDecodeH_apply, kwiseBer_apply]
        simp [ber, hhash, sH_of]
      let BadSize : (Fin (ubBwise r ε * ubFieldH r N ε) → Bool) → Prop := fun cur =>
        (ubDelta r ε / 2) * (n : ℝ) ≤
          |(#((univ : Finset (Fin n)).filter fun v => ber v (hhash cur v)) : ℝ) -
            ubDelta r ε * (n : ℝ)|
      have hBadSize_le : (𝔼 cur, if BadSize cur then (1 : ℝ) else 0) ≤
          ε / (96 * (ubHBar r ε : ℝ)) := by
        rw [expect_indicator_eq_finset_dens]
        have huniv_ne : (univ : Finset (Fin n)).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega)
        have hcor := corollary_kwise_subset_exact hh_ind (univ : Finset (Fin n)) huniv_ne ber hδ0
          (fun v _ => hber_mean v)
        simp only [Finset.card_univ, Fintype.card_fin] at hcor
        refine hcor.trans ?_
        have hcast : (((2 * ubBHalf r ε : ℕ) : ℝ)) = (ubBwise r ε : ℝ) := by
          rw [← ubBwise_eq_two_mul]
        rw [hcast]
        exact htail_all
      let ViabF : Finset (Fin n) := univ.filter fun v =>
        IsViable G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubSteps r ε) Ffixed kfixed v
      let BadViab : (Fin (ubBwise r ε * ubFieldH r N ε) → Bool) → Prop := fun cur =>
        1 ≤ kfixed ∧ (ubCv r ε / 4) * (n : ℝ) ≤ (#ViabF : ℝ) ∧
        (#(ViabF.filter fun v => ber v (hhash cur v)) : ℝ) ≤
          (ubDelta r ε / 2) * ((ubCv r ε / 4) * (n : ℝ))
      have hBadViab_le : (𝔼 cur, if BadViab cur then (1 : ℝ) else 0) ≤
          ε / (96 * (ubHBar r ε : ℝ)) := by
        by_cases hcond : 1 ≤ kfixed ∧ (ubCv r ε / 4) * (n : ℝ) ≤ (#ViabF : ℝ)
        · have heq : (𝔼 cur, if BadViab cur then (1 : ℝ) else 0) =
              (dens (univ.filter fun cur =>
                (#(ViabF.filter fun v => ber v (hhash cur v)) : ℝ) ≤
                  (ubDelta r ε / 2) * ((ubCv r ε / 4) * (n : ℝ))) : ℝ) := by
            rw [expect_indicator_eq_finset_dens]
            congr 2; ext cur; simp [BadViab, hcond]
          rw [heq]
          have hcor := corollary_kwise_subset_lower hh_ind ViabF ber hδ0
            (by positivity : 0 < (ubCv r ε / 4) * (n : ℝ)) hcond.2 (fun v _ => hber_mean v)
          refine hcor.trans ?_
          have hcast : (((2 * ubBHalf r ε : ℕ) : ℝ)) = (ubBwise r ε : ℝ) := by
            rw [← ubBwise_eq_two_mul]
          rw [hcast]
          exact htail_viab
        · have hzero : ∀ cur, ¬ BadViab cur := fun cur hb => hcond ⟨hb.1, hb.2.1⟩
          simp only [hzero, ↓reduceIte, Fintype.expect_const]
          positivity
      have hpoint_cur : ∀ cur,
          (if BadH (sH_of cur, sT, sS2) then (1 : ℝ) else 0) ≤
            (if BadSize cur then (1 : ℝ) else 0) + (if BadViab cur then (1 : ℝ) else 0) := by
        intro cur
        by_cases hb : BadH (sH_of cur, sT, sS2)
        · simp only [hb, ↓reduceIte]
          obtain ⟨hmid, hnotG⟩ := hb
          dsimp only [MidGood] at hmid
          rw [hFh_const cur, hkh_const cur] at hmid
          by_cases hsz : BadSize cur
          · simp [hsz]; split_ifs <;> norm_num
          · by_cases hvb : BadViab cur
            · simp [hvb, hsz]
            · exfalso
              apply hnotG
              dsimp only [GoodPhase]
              rw [hFh_const cur, hkh_const cur]
              have hVh_eq :
                  (univ.filter fun v : Fin n => ubDecodeH r N ε (sH_of cur) h (L v) = true) =
                  univ.filter fun v : Fin n => ber v (hhash cur v) = true := by
                ext v; simp [hber_eq]
              rw [hVh_eq]
              refine ⟨?_, hmid.1, fun hk1 => ?_⟩
              · dsimp only [BadSize] at hsz; push Not at hsz
                have hup := (abs_lt.mp hsz).2
                linarith only [hup, hδ0, hn_pos]
              · have hvc : viableCountIn G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
                    (ubSteps r ε) Ffixed univ kfixed = #ViabF :=
                  viableCountIn_eq G d _ _ L _ _ _ Ffixed univ ViabF kfixed
                    (fun v => by simp [ViabF])
                have hviab_ge : (ubCv r ε / 4) * (n : ℝ) ≤ (#ViabF : ℝ) := by
                  have h1 := hmid.2 hk1
                  rwa [hvc] at h1
                dsimp only [BadViab] at hvb
                have hgt : (ubDelta r ε / 2) * ((ubCv r ε / 4) * (n : ℝ)) <
                    (#(ViabF.filter fun v => ber v (hhash cur v)) : ℝ) := by
                  by_contra hle; push Not at hle; exact hvb ⟨hk1, hviab_ge, hle⟩
                have hvc2 : viableCountIn G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
                    (ubSteps r ε) Ffixed
                    (univ.filter fun v : Fin n => ber v (hhash cur v) = true) kfixed =
                    #(ViabF.filter fun v => ber v (hhash cur v) = true) :=
                  viableCountIn_eq G d _ _ L _ _ _ Ffixed _ _ kfixed
                    (fun v => by simp only [ViabF, mem_filter, mem_univ, true_and]; tauto)
                rw [hvc2]
                linarith only [hgt]
        · simp only [hb, ↓reduceIte]; split_ifs <;> norm_num
      calc
        (𝔼 cur, if BadH (sH_of cur, sT, sS2) then (1 : ℝ) else 0)
            ≤ 𝔼 cur,
                ((if BadSize cur then (1 : ℝ) else 0) + (if BadViab cur then (1 : ℝ) else 0)) :=
              ubExpect_mono hpoint_cur
        _ = (𝔼 cur, if BadSize cur then (1 : ℝ) else 0) +
              (𝔼 cur, if BadViab cur then (1 : ℝ) else 0) := ubExpect_add _ _
        _ ≤ ε / (96 * (ubHBar r ε : ℝ)) + ε / (96 * (ubHBar r ε : ℝ)) :=
              add_le_add hBadSize_le hBadViab_le
        _ = 2 * (ε / (96 * (ubHBar r ε : ℝ))) := by ring
    calc
      (𝔼 seed : UbSeed r N ε, if GoodPhase hn1 G d L ε h seed then (0 : ℝ) else 1)
          ≤ 𝔼 seed : UbSeed r N ε,
              ((if MidGood seed then (0 : ℝ) else 1) + (if BadH seed then (1 : ℝ) else 0)) :=
            ubExpect_mono hsplit_ind
      _ = (𝔼 seed : UbSeed r N ε, if MidGood seed then (0 : ℝ) else 1) +
            (𝔼 seed : UbSeed r N ε, if BadH seed then (1 : ℝ) else 0) :=
            ubExpect_add _ _
      _ ≤ ε / (96 * (ubHBar r ε : ℝ)) + 2 * (ε / (96 * (ubHBar r ε : ℝ))) :=
            add_le_add hpartA hpartB
      _ ≤ ε / (24 * (ubHBar r ε : ℝ)) := by
            have h1 : ε / (96 * (ubHBar r ε : ℝ)) + 2 * (ε / (96 * (ubHBar r ε : ℝ))) =
                3 * (ε / (96 * (ubHBar r ε : ℝ))) := by ring
            have h2 : ε / (24 * (ubHBar r ε : ℝ)) = 4 * (ε / (96 * (ubHBar r ε : ℝ))) := by ring
            have h3 : 0 ≤ ε / (96 * (ubHBar r ε : ℝ)) := by positivity
            linarith only [h1, h2, h3]
  have hpoint_all : ∀ seed : UbSeed r N ε,
      propInd (¬ ∀ h : Fin (ubHBar r ε), GoodPhase hn1 G d L ε h seed) ≤
        ∑ h : Fin (ubHBar r ε), if GoodPhase hn1 G d L ε h seed then (0 : ℝ) else 1 := by
    intro seed
    by_cases hall : ∀ h : Fin (ubHBar r ε), GoodPhase hn1 G d L ε h seed
    · rw [propInd_of_false (not_not.mpr hall)]
      exact Finset.sum_nonneg fun h _ => by split_ifs <;> norm_num
    · rw [propInd_of_true hall]
      push Not at hall
      obtain ⟨h₀, hh₀⟩ := hall
      calc
        (1 : ℝ) = if GoodPhase hn1 G d L ε h₀ seed then 0 else 1 := by simp [hh₀]
        _ ≤ ∑ h : Fin (ubHBar r ε), if GoodPhase hn1 G d L ε h seed then (0 : ℝ) else 1 :=
            Finset.single_le_sum
              (f := fun h => if GoodPhase hn1 G d L ε h seed then (0 : ℝ) else 1)
              (fun h _ => by split_ifs <;> norm_num) (mem_univ h₀)
  calc
    (𝔼 seed : UbSeed r N ε,
        propInd (¬ ∀ h : Fin (ubHBar r ε), GoodPhase hn1 G d L ε h seed))
        ≤ 𝔼 seed : UbSeed r N ε,
            ∑ h : Fin (ubHBar r ε), if GoodPhase hn1 G d L ε h seed then (0 : ℝ) else 1 :=
          ubExpect_mono hpoint_all
    _ = ∑ h : Fin (ubHBar r ε),
          𝔼 seed : UbSeed r N ε, if GoodPhase hn1 G d L ε h seed then (0 : ℝ) else 1 :=
          ubExpect_sum univ _
    _ ≤ ∑ _h : Fin (ubHBar r ε), (ε / (24 * (ubHBar r ε : ℝ))) :=
          Finset.sum_le_sum fun h _ => hper_h h
    _ = ε / 24 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hne : (ubHBar r ε : ℝ) ≠ 0 := ne_of_gt hHpos
          field_simp [hne]

end

end Papers.arxiv_2605_23509
