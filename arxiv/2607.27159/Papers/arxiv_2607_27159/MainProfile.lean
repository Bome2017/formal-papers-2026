module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
public import Papers.arxiv_2607_27159.Degen
public import Papers.arxiv_2607_27159.Stage3

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Profile Sub-`2 ^ n` `k`-Coloring Algorithm (`thm:main`, `alg:coloring`)

This module combines Zamir's bounded-degree list-coloring algorithm (`thm:zamir`), the
mostly-light neighborhood speedup (`lem:degen`), and the Stage 3 random-sampling and forcing
verifier (`Stage3.lean`) into `Algorithm alg:coloring` (`main.tex:387-460`) to prove
**`Theorem thm:main` (`main.tex:352-358`)**: for every `k : ℕ` (in particular every `k ≥ 3`),
there exists `ε ∈ (0, 1)` such that the fixed-profile `k`-coloring promise problem
`profileColorPromise k` is solved with one-sided `RP` error `1 / 2` in multi-tape TM time
`O((2 - ε) ^ n)`.

## Main definitions

* `Papers.arxiv_2607_27159.profileColorPromise`: fixed-profile `k`-coloring promise problem.

## Main results

* `Papers.arxiv_2607_27159.theorem_main_raw`: raw Stage 1–3 verifier with `G.n`-only coin length,
  `O((2 - ε) ^ n)` time and space, unconditional soundness, and one-sided error `≤ 3 / 4`.
* `Papers.arxiv_2607_27159.theorem_main`: `Theorem thm:main` (`main.tex:352-358`) in
  `SolvesWithErrorInTimeO` form at `ErrorModel.oneSidedRP (1 / 2)`.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity

/-! ### Prefix-slicing probability bound -/

private theorem acceptCount_take_le {α : Type} {W V : α × List Bool → Bool} {a : α}
    {ℓ₁ ℓ : ℕ} (hle : ℓ₁ ≤ ℓ)
    (himp : ∀ w : List Bool, w.length = ℓ → W (a, w) = true → V (a, w.take ℓ₁) = true) :
    acceptCount W a ℓ ≤ acceptCount V a ℓ₁ * 2 ^ (ℓ - ℓ₁) := by
  have hsplit : ℓ = ℓ₁ + (ℓ - ℓ₁) := (Nat.add_sub_of_le hle).symm
  conv_lhs => rw [hsplit, acceptCount_add]
  set Good := Finset.univ.filter fun u : Fin ℓ₁ → Bool => V (a, List.ofFn u) = true
  have hzero : ∀ u : Fin ℓ₁ → Bool, u ∉ Good →
      acceptCount (fun p => W (p.1, List.ofFn u ++ p.2)) a (ℓ - ℓ₁) = 0 := by
    intro u hu
    rw [acceptCount_eq_zero_iff]
    intro v
    cases hW : W (a, List.ofFn u ++ List.ofFn v)
    · rfl
    · exfalso
      have hlen : (List.ofFn u ++ List.ofFn v).length = ℓ := by simp; omega
      have hV := himp (List.ofFn u ++ List.ofFn v) hlen hW
      rw [List.take_left' (List.length_ofFn (f := u))] at hV
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hV⟩)
  calc ∑ u : Fin ℓ₁ → Bool, acceptCount (fun p => W (p.1, List.ofFn u ++ p.2)) a (ℓ - ℓ₁)
      = ∑ u ∈ Good, acceptCount (fun p => W (p.1, List.ofFn u ++ p.2)) a (ℓ - ℓ₁) := by
        symm
        exact Finset.sum_subset (Finset.subset_univ Good) fun u _ hu => hzero u hu
    _ ≤ ∑ _u ∈ Good, 2 ^ (ℓ - ℓ₁) := Finset.sum_le_sum fun _ _ => acceptCount_le_two_pow
    _ = acceptCount V a ℓ₁ * 2 ^ (ℓ - ℓ₁) := by
        rw [Finset.sum_const, smul_eq_mul]; rfl

private theorem acceptCount_not_le_of_take {α : Type} {V₁ V : α × List Bool → Bool} {a : α}
    {ℓ₁ ℓ : ℕ} {B : ℝ} (hle : ℓ₁ ≤ ℓ)
    (himp : ∀ w : List Bool, w.length = ℓ → V₁ (a, w.take ℓ₁) = true → V (a, w) = true)
    (hB : (acceptCount (fun p => !V₁ p) a ℓ₁ : ℝ) ≤ B * (2 : ℝ) ^ ℓ₁) :
    (acceptCount (fun p => !V p) a ℓ : ℝ) ≤ B * (2 : ℝ) ^ ℓ := by
  have hnat : acceptCount (fun p => !V p) a ℓ ≤
      acceptCount (fun p => !V₁ p) a ℓ₁ * 2 ^ (ℓ - ℓ₁) := by
    refine acceptCount_take_le hle fun w hw hnot => ?_
    simp only [Bool.not_eq_true'] at hnot ⊢
    cases h1 : V₁ (a, w.take ℓ₁)
    · rfl
    · have h2 := himp w hw h1
      rw [h2] at hnot; exact absurd hnot (by decide)
  have hcast : (acceptCount (fun p => !V p) a ℓ : ℝ) ≤
      (acceptCount (fun p => !V₁ p) a ℓ₁ : ℝ) * (2 : ℝ) ^ (ℓ - ℓ₁) := by
    exact_mod_cast hnat
  have hpow : (2 : ℝ) ^ ℓ₁ * (2 : ℝ) ^ (ℓ - ℓ₁) = (2 : ℝ) ^ ℓ := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  calc (acceptCount (fun p => !V p) a ℓ : ℝ)
      ≤ (acceptCount (fun p => !V₁ p) a ℓ₁ : ℝ) * (2 : ℝ) ^ (ℓ - ℓ₁) := hcast
    _ ≤ (B * (2 : ℝ) ^ ℓ₁) * (2 : ℝ) ^ (ℓ - ℓ₁) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
    _ = B * ((2 : ℝ) ^ ℓ₁ * (2 : ℝ) ^ (ℓ - ℓ₁)) := by ring
    _ = B * (2 : ℝ) ^ ℓ := by rw [hpow]

/-! ### Fixed-profile `k`-coloring promise problem -/

/-- The fixed-profile `k`-coloring promise problem (`Theorem thm:main`, `main.tex:352-358`):
* `yes`: `G` admits a `k`-coloring with color-class size profile `p`;
* `no`: `G` is not `k`-colorable (under any profile). -/
def profileColorPromise (k : ℕ) : PromiseProblem (ProfileInput k) where
  yes := {x | HasProfileColoring x.G.toSimpleGraph x.p}
  no := {x | IsEmpty (x.G.toSimpleGraph.Coloring (Fin k))}
  disjoint := Set.disjoint_left.mpr fun _ hprof hno =>
    let ⟨col, _⟩ := hasProfileColoring_iff.mp hprof
    hno.false col

/-- Membership in `(profileColorPromise k).yes`. -/
theorem mem_profileColorPromise_yes {k : ℕ} {x : ProfileInput k} :
    x ∈ (profileColorPromise k).yes ↔ HasProfileColoring x.G.toSimpleGraph x.p := by
  unfold profileColorPromise; rfl

/-- Membership in `(profileColorPromise k).no`. -/
theorem mem_profileColorPromise_no {k : ℕ} {x : ProfileInput k} :
    x ∈ (profileColorPromise k).no ↔ IsEmpty (x.G.toSimpleGraph.Coloring (Fin k)) := by
  unfold profileColorPromise; rfl

private theorem isFracBounded_iff_isAlphaDeltaBounded {M Δ : ℕ} (hM : 1 ≤ M) (G : AdjGraph) :
    isFracBounded M Δ G = true ↔ IsAlphaDeltaBounded G.toSimpleGraph ((1 : ℝ) / M) Δ := by
  constructor
  · intro h
    rw [isFracBounded_eq_true_iff] at h
    rw [isAlphaDeltaBounded_iff, Fintype.card_fin]
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hcast : (G.n : ℝ) ≤
        (M : ℝ) * ((Finset.univ.filter fun u : Fin G.n =>
          G.toSimpleGraph.degree u ≤ Δ).card : ℝ) := by exact_mod_cast h
    rw [one_div_mul_eq_div, div_le_iff₀ hMpos]
    linarith only [hcast]
  · exact isFracBounded_of_isAlphaDeltaBounded hM le_rfl

private def fullListColorInstance (k : ℕ) (x : ProfileInput k) : ListColorInstance :=
  ⟨x.G, List.replicate x.G.n (List.replicate k true)⟩

private theorem fullListColorInstance_G (k : ℕ) (x : ProfileInput k) :
    (fullListColorInstance k x).G = x.G := rfl

private theorem fullListColorInstance_wf (k : ℕ) (x : ProfileInput k) :
    (fullListColorInstance k x).lists.length ≤ x.G.n ∧
    ∀ l ∈ (fullListColorInstance k x).lists, l.length ≤ k := by
  refine ⟨by simp [fullListColorInstance], fun l hl => ?_⟩
  simp only [fullListColorInstance, List.mem_replicate] at hl
  rw [hl.2]; simp

private theorem hasListColoringAdj_fullListColorInstance_iff {k : ℕ} (x : ProfileInput k) :
    HasListColoringAdj k (fullListColorInstance k x) ↔
      Nonempty (x.G.toSimpleGraph.Coloring (Fin k)) := by
  rw [hasListColoringAdj_iff, hasListColoring_iff]
  constructor
  · rintro ⟨col, _⟩
    exact ⟨col⟩
  · rintro ⟨col⟩
    refine ⟨col, fun u => ?_⟩
    rw [mem_colorListOf_iff]
    dsimp only [fullListColorInstance]
    have hu : u.val < x.G.n := u.isLt
    have hc : (col u).val < k := (col u).isLt
    rw [List.getD_eq_getElem _ [] (by rw [List.length_replicate]; exact hu), List.getElem_replicate,
      List.getD_eq_getElem _ false (by rw [List.length_replicate]; exact hc),
      List.getElem_replicate]

private theorem computableInPolyTime_fullListColorInstance (k : ℕ) :
    ComputableInPolyTime (fullListColorInstance k) (encProfileInput k) encListColorInstance := by
  have hG : ComputableInPolyTime (fun x : ProfileInput k => x.G)
      (encProfileInput k) AdjGraph.encAdjGraph := computableInPolyTime_profileInput_G k
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hconst : ComputableInPolyTime
      (fun _ : ProfileInput k × ℕ => List.replicate k true)
      (encPair (encProfileInput k) encUnary) encBits := const (List.replicate k true)
  have hlists : ComputableInPolyTime
      (fun x : ProfileInput k => List.replicate x.G.n (List.replicate k true))
      (encProfileInput k) (encList encBits) :=
    (mapWithInput (f := fun (_ : ProfileInput k) (_ : ℕ) => List.replicate k true)
      (unary_range' hn) hconst).of_enc_eq fun x => by
      congr 1; simp
  exact (hG.prod hlists).of_enc_eq fun x => by
    rw [encListColorInstance_apply]; rfl

/-! ### Polynomial-time wrapper for small `k` (`k = 0, 1, 2`) -/

private theorem main_raw_of_polytime (k : ℕ) (f : ProfileInput k → Bool)
    (hf : ComputableInPolyTime f (encProfileInput k) encBool)
    (hsound : ∀ x, f x = true → Nonempty (x.G.toSimpleGraph.Coloring (Fin k)))
    (hcomp : ∀ x, HasProfileColoring x.G.toSimpleGraph x.p → f x = true) :
    ∃ (ε : ℝ) (ℓ : ProfileInput k → ℕ) (V : ProfileInput k × List Bool → Bool)
      (Tℓ Sℓ : ProfileInput k → ℕ) (Tv Sv : ProfileInput k × List Bool → ℕ) (C : ℕ),
      0 < ε ∧ ε < 1 ∧
      ComputableInO ℓ (encProfileInput k) encUnary Tℓ Sℓ ∧
      ComputableInO V (encPair (encProfileInput k) encBits) encBool Tv Sv ∧
      (∀ x y, x.G.n = y.G.n → ℓ x = ℓ y) ∧
      (∀ x, (ℓ x : ℝ) + (Tℓ x : ℝ) + (Sℓ x : ℝ) ≤ (C : ℝ) * (2 - ε) ^ x.G.n + C) ∧
      (∀ x w, w.length = ℓ x →
        ((encProfileInput k x).length + Tℓ x + Sℓ x + Tv (x, w) + Sv (x, w) : ℝ) ≤
          (C : ℝ) * (2 - ε) ^ x.G.n + C) ∧
      (∀ x w, V (x, w) = true → Nonempty (x.G.toSimpleGraph.Coloring (Fin k))) ∧
      (∀ x, HasProfileColoring x.G.toSimpleGraph x.p →
        (acceptCount (fun p => !V p) x (ℓ x) : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (ℓ x)) := by
  let ℓ : ProfileInput k → ℕ := fun _ => 0
  let V : ProfileInput k × List Bool → Bool := fun p => f p.1
  have hℓ : ComputableInO ℓ (encProfileInput k) encUnary
      (fun x => (encProfileInput k x).length) (fun x => (encProfileInput k x).length) :=
    ComputableInO.const 0
  obtain ⟨d_f, _, hf_deg⟩ := hf.exists_degree
  have hV : ComputableInO V (encPair (encProfileInput k) encBits) encBool
      (fun p => (encPair (encProfileInput k) encBits p).length +
        ((encProfileInput k p.1).length + 1) ^ d_f)
      (fun p => (encPair (encProfileInput k) encBits p).length +
        ((encProfileInput k p.1).length + 1) ^ d_f) :=
    hf_deg.inO.comp (ComputableInO.fst (encProfileInput k) encBits)
  obtain ⟨ε, hε0, hε1, C_sub, _, hsub⟩ :=
    exists_subtwo_of_exp_lt_one (δ := 0) (by norm_num) (2 * d_f + 2)
  let K_poly : ℝ := (5 * (k : ℝ) + 32) ^ (d_f + 2) * 16
  let C : ℕ := Nat.ceil (C_sub * K_poly) + 16
  have hC_ge : C_sub * K_poly ≤ (C : ℝ) := by
    have hceil := Nat.le_ceil (C_sub * K_poly)
    dsimp only [C]; rw [Nat.cast_add]; linarith only [hceil]
  have hC16 : (16 : ℝ) ≤ (C : ℝ) := by dsimp only [C]; push_cast; linarith
  have h5k1 : (1 : ℝ) ≤ 5 * (k : ℝ) + 32 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨ε, ℓ, V, _, _, _, _, C, hε0, hε1, hℓ, hV, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro x
    have hnr1 : (1 : ℝ) ≤ (x.G.n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) x.G.n]
    have hLx : ((encProfileInput k x).length + 1 : ℝ) ≤
        (5 * (k : ℝ) + 32) * ((x.G.n : ℝ) + 1) ^ 2 := by
      exact_mod_cast length_encProfileInput_poly k x
    have hpow2 : ((x.G.n : ℝ) + 1) ^ 2 ≤ ((x.G.n : ℝ) + 1) ^ (2 * d_f + 2) :=
      pow_le_pow_right₀ hnr1 (by omega)
    have hsubx := hsub x.G.n
    simp only [zero_mul, Real.rpow_zero, one_mul] at hsubx
    have h5k_le : 2 * (5 * (k : ℝ) + 32) ≤ K_poly := by
      have h1 : 5 * (k : ℝ) + 32 ≤ (5 * (k : ℝ) + 32) ^ (d_f + 2) :=
        le_self_pow₀ h5k1 (by omega)
      dsimp only [K_poly]; linarith only [h1, h5k1]
    have hsum : ((0 : ℕ) : ℝ) + ((encProfileInput k x).length : ℝ) +
        ((encProfileInput k x).length : ℝ) ≤ K_poly * ((x.G.n : ℝ) + 1) ^ (2 * d_f + 2) := by
      have h1 : 2 * ((encProfileInput k x).length : ℝ) ≤
          2 * (5 * (k : ℝ) + 32) * ((x.G.n : ℝ) + 1) ^ (2 * d_f + 2) := by
        have ha : ((encProfileInput k x).length : ℝ) ≤
            (5 * (k : ℝ) + 32) * ((x.G.n : ℝ) + 1) ^ (2 * d_f + 2) :=
          (by linarith only [hLx] : ((encProfileInput k x).length : ℝ) ≤ _).trans
            (mul_le_mul_of_nonneg_left hpow2 (by positivity))
        linarith only [ha]
      have h2 := mul_le_mul_of_nonneg_right h5k_le
        (pow_nonneg (by positivity : (0 : ℝ) ≤ (x.G.n : ℝ) + 1) (2 * d_f + 2))
      rw [Nat.cast_zero]; linarith only [h1, h2]
    calc _ ≤ K_poly * (C_sub * (2 - ε) ^ x.G.n) :=
          hsum.trans (mul_le_mul_of_nonneg_left hsubx (by positivity))
      _ = C_sub * K_poly * (2 - ε) ^ x.G.n := by ring
      _ ≤ (C : ℝ) * (2 - ε) ^ x.G.n :=
          mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (by linarith only [hε1]) _)
      _ ≤ (C : ℝ) * (2 - ε) ^ x.G.n + (C : ℝ) := by
          exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · intro x w hw
    have hw0 : w.length = 0 := hw
    have hnr1 : (1 : ℝ) ≤ (x.G.n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) x.G.n]
    have hLx : ((encProfileInput k x).length + 1 : ℝ) ≤
        (5 * (k : ℝ) + 32) * ((x.G.n : ℝ) + 1) ^ 2 := by
      exact_mod_cast length_encProfileInput_poly k x
    have hpow2 : ((x.G.n : ℝ) + 1) ^ 2 ≤ ((x.G.n : ℝ) + 1) ^ (2 * d_f + 2) :=
      pow_le_pow_right₀ hnr1 (by omega)
    have hpow_df : (((encProfileInput k x).length : ℝ) + 1) ^ d_f ≤
        (5 * (k : ℝ) + 32) ^ (d_f + 2) * ((x.G.n : ℝ) + 1) ^ (2 * d_f + 2) := by
      calc (((encProfileInput k x).length : ℝ) + 1) ^ d_f
          ≤ ((5 * (k : ℝ) + 32) * ((x.G.n : ℝ) + 1) ^ 2) ^ d_f :=
            pow_le_pow_left₀ (by positivity) hLx d_f
        _ = (5 * (k : ℝ) + 32) ^ d_f * ((x.G.n : ℝ) + 1) ^ (2 * d_f) := by rw [mul_pow, ← pow_mul]
        _ ≤ (5 * (k : ℝ) + 32) ^ (d_f + 2) * ((x.G.n : ℝ) + 1) ^ (2 * d_f + 2) :=
            mul_le_mul (pow_le_pow_right₀ h5k1 (by omega)) (pow_le_pow_right₀ hnr1 (by omega))
              (by positivity) (by positivity)
    have hpair : (encPair (encProfileInput k) encBits (x, w)).length =
        2 * (encProfileInput k x).length + 1 := by
      rw [length_encPair, encBits_apply, hw0, add_zero]
    have hsubx := hsub x.G.n
    simp only [zero_mul, Real.rpow_zero, one_mul] at hsubx
    have hL_le : ((encProfileInput k x).length : ℝ) ≤
        (5 * (k : ℝ) + 32) ^ (d_f + 2) * ((x.G.n : ℝ) + 1) ^ (2 * d_f + 2) := by
      have h1 : ((encProfileInput k x).length : ℝ) ≤
          (5 * (k : ℝ) + 32) * ((x.G.n : ℝ) + 1) ^ (2 * d_f + 2) :=
        (by linarith only [hLx] : ((encProfileInput k x).length : ℝ) ≤ _).trans
          (mul_le_mul_of_nonneg_left hpow2 (by positivity))
      exact h1.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ h5k1 (by omega)) (by positivity))
    have hmul : K_poly * ((x.G.n : ℝ) + 1) ^ (2 * d_f + 2) ≤ (C : ℝ) * (2 - ε) ^ x.G.n := by
      calc _ ≤ K_poly * (C_sub * (2 - ε) ^ x.G.n) :=
            mul_le_mul_of_nonneg_left hsubx (by positivity)
        _ = C_sub * K_poly * (2 - ε) ^ x.G.n := by ring
        _ ≤ (C : ℝ) * (2 - ε) ^ x.G.n :=
            mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (by linarith only [hε1]) _)
    have hnn : (0 : ℝ) ≤ (5 * (k : ℝ) + 32) ^ (d_f + 2) * ((x.G.n : ℝ) + 1) ^ (2 * d_f + 2) := by
      positivity
    have hKeq : K_poly * ((x.G.n : ℝ) + 1) ^ (2 * d_f + 2) =
        16 * ((5 * (k : ℝ) + 32) ^ (d_f + 2) * ((x.G.n : ℝ) + 1) ^ (2 * d_f + 2)) := by
      dsimp only [K_poly]; ring
    dsimp only
    rw [hpair]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_pow]
    linarith only [hL_le, hpow_df, hnn, hKeq, hmul, hC16]
  · intro x _ hacc; exact hsound x hacc
  · intro x hprof
    have hacc0 : acceptCount (fun p => !V p) x 0 = 0 := by
      rw [acceptCount_eq_zero_iff]; intro w; simp [V, hcomp x hprof]
    dsimp only [ℓ]; rw [hacc0]; norm_num

/-! ### Asymptotic combination for `k ≥ 3` -/

private theorem main_ge3_asymptotics
    {k : ℕ} {μ₁ ε₂ ε₃ : ℝ} {C₁ e₁ C₂ C₃ d_c d_f K_wf : ℕ}
    (hμ₁0 : 0 < μ₁) (hμ₁1 : μ₁ < 1) (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ < 1)
    (hε₃0 : 0 < ε₃) (hε₃1 : ε₃ < 1) :
    ∃ (ε : ℝ) (C : ℕ), 0 < ε ∧ ε < 1 ∧
      (∀ (x : ProfileInput k),
        let L := (encProfileInput k x).length
        let n := x.G.n
        (C₂ : ℝ) * (2 - ε₂) ^ n + (C₂ : ℝ) + ((C₃ : ℝ) * (2 - ε₃) ^ n + (C₃ : ℝ)) ≤
          (C : ℝ) * (2 - ε) ^ n + C ∧
        4 * ((L : ℝ) + 1) ^ d_c + 4 * ((L : ℝ) + 1) ^ d_f +
          (C₁ : ℝ) * ((K_wf : ℝ) * ((n : ℝ) + 1) ^ 2) ^ e₁ + (C₁ : ℝ) * (2 - μ₁) ^ n +
          32 * ((C₂ : ℝ) * (2 - ε₂) ^ n + (C₂ : ℝ)) +
          32 * ((C₃ : ℝ) * (2 - ε₃) ^ n + (C₃ : ℝ)) + 64 * (L : ℝ) + 64 ≤
          (C : ℝ) * (2 - ε) ^ n + C) := by
  set δ₁ := Real.logb 2 (2 - μ₁)
  have hδ₁_lt1 : δ₁ < 1 := by
    calc δ₁ < Real.logb 2 2 := Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  set δ_m := max δ₁ 0
  have hδm_lt1 : δ_m < 1 := max_lt hδ₁_lt1 (by norm_num)
  have hδm_nn : 0 ≤ δ_m := le_max_right _ _
  set e_tot := max (max (2 * e₁) (2 * d_c)) (max (2 * d_f) 2)
  obtain ⟨ε₁, hε₁0, hε₁1, C_sub, _, hsub⟩ := exists_subtwo_of_exp_lt_one hδm_lt1 e_tot
  set ε := min ε₁ (min ε₂ ε₃)
  have hε0 : 0 < ε := lt_min hε₁0 (lt_min hε₂0 hε₃0)
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt hε₁1
  have hε_le1 : ε ≤ ε₁ := min_le_left _ _
  have hε_le2 : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le3 : ε ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
  let K₁ : ℝ := 4 * (5 * (k : ℝ) + 32) ^ (d_c + 1) + 4 * (5 * (k : ℝ) + 32) ^ (d_f + 1) +
    (C₁ : ℝ) * (K_wf : ℝ) ^ e₁ + (C₁ : ℝ) + 64 * (5 * (k : ℝ) + 32) + 64
  let C : ℕ := Nat.ceil (C_sub * K₁) + 32 * C₂ + 32 * C₃ + 64
  refine ⟨ε, C, hε0, hε1, fun x => ?_⟩
  set n := x.G.n
  set L := (encProfileInput k x).length
  have hnr1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2e_ge1 : (1 : ℝ) ≤ (2 - ε) ^ n := one_le_pow₀ (by linarith only [hε1])
  have h2_1 : (2 - ε₁) ^ n ≤ (2 - ε) ^ n :=
    pow_le_pow_left₀ (by linarith only [hε₁1]) (by linarith only [hε_le1]) n
  have h2_2 : (2 - ε₂) ^ n ≤ (2 - ε) ^ n :=
    pow_le_pow_left₀ (by linarith only [hε₂1]) (by linarith only [hε_le2]) n
  have h2_3 : (2 - ε₃) ^ n ≤ (2 - ε) ^ n :=
    pow_le_pow_left₀ (by linarith only [hε₃1]) (by linarith only [hε_le3]) n
  have h5k1 : (1 : ℝ) ≤ 5 * (k : ℝ) + 32 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hLx : ((L : ℝ) + 1) ≤ (5 * (k : ℝ) + 32) * ((n : ℝ) + 1) ^ 2 := by
    exact_mod_cast length_encProfileInput_poly k x
  set E_env : ℝ := (2 : ℝ) ^ (δ_m * (n : ℝ)) * ((n : ℝ) + 1) ^ e_tot
  have hE_ge_poly : ((n : ℝ) + 1) ^ e_tot ≤ E_env :=
    le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (by positivity))
  have hE_ge1 : (1 : ℝ) ≤ E_env := (one_le_pow₀ hnr1).trans hE_ge_poly
  have hpowL : ∀ d, 2 * d ≤ e_tot → ((L : ℝ) + 1) ^ d ≤ (5 * (k : ℝ) + 32) ^ (d + 1) * E_env := by
    intro d hd
    calc ((L : ℝ) + 1) ^ d
        ≤ ((5 * (k : ℝ) + 32) * ((n : ℝ) + 1) ^ 2) ^ d := pow_le_pow_left₀ (by positivity) hLx d
      _ = (5 * (k : ℝ) + 32) ^ d * ((n : ℝ) + 1) ^ (2 * d) := by rw [mul_pow, ← pow_mul]
      _ ≤ (5 * (k : ℝ) + 32) ^ (d + 1) * ((n : ℝ) + 1) ^ e_tot :=
          mul_le_mul (pow_le_pow_right₀ h5k1 (Nat.le_succ d)) (pow_le_pow_right₀ hnr1 hd)
            (by positivity) (by positivity)
      _ ≤ (5 * (k : ℝ) + 32) ^ (d + 1) * E_env :=
          mul_le_mul_of_nonneg_left hE_ge_poly (by positivity)
  have hdc_b := hpowL d_c ((le_max_right (2 * e₁) (2 * d_c)).trans (le_max_left _ _))
  have hdf_b := hpowL d_f ((le_max_left (2 * d_f) 2).trans (le_max_right _ _))
  have hL_b : 64 * (L : ℝ) ≤ 64 * (5 * (k : ℝ) + 32) * E_env := by
    have h1 : (L : ℝ) ≤ (5 * (k : ℝ) + 32) * ((n : ℝ) + 1) ^ e_tot :=
      (by linarith only [hLx] : (L : ℝ) ≤ _).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hnr1 ((le_max_right (2 * d_f) 2).trans (le_max_right _ _)))
          (by positivity))
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hE_ge_poly (by positivity))
    linarith only [h2]
  have he1_b : (C₁ : ℝ) * ((K_wf : ℝ) * ((n : ℝ) + 1) ^ 2) ^ e₁ ≤
      (C₁ : ℝ) * (K_wf : ℝ) ^ e₁ * E_env := by
    have h1 : ((K_wf : ℝ) * ((n : ℝ) + 1) ^ 2) ^ e₁ =
        (K_wf : ℝ) ^ e₁ * ((n : ℝ) + 1) ^ (2 * e₁) := by rw [mul_pow, ← pow_mul]
    rw [h1, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ hnr1 ((le_max_left (2 * e₁) (2 * d_c)).trans (le_max_left _ _))).trans
          hE_ge_poly) (by positivity)) (Nat.cast_nonneg C₁)
  have h2m_b : (C₁ : ℝ) * (2 - μ₁) ^ n ≤ (C₁ : ℝ) * E_env := by
    have h2m : (2 - μ₁) ^ n ≤ (2 : ℝ) ^ (δ_m * (n : ℝ)) := by
      have heq : (2 - μ₁) ^ n = (2 : ℝ) ^ (δ₁ * (n : ℝ)) := by
        dsimp only [δ₁]
        conv_lhs =>
          rw [← Real.rpow_logb (b := 2) (x := 2 - μ₁) (by norm_num) (by norm_num) (by linarith)]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      exact heq ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n))
    exact mul_le_mul_of_nonneg_left
      (h2m.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hnr1))) (Nat.cast_nonneg C₁)
  have hK1_E : 4 * ((L : ℝ) + 1) ^ d_c + 4 * ((L : ℝ) + 1) ^ d_f +
      (C₁ : ℝ) * ((K_wf : ℝ) * ((n : ℝ) + 1) ^ 2) ^ e₁ + (C₁ : ℝ) * (2 - μ₁) ^ n +
      64 * (L : ℝ) + 64 ≤ K₁ * E_env := by
    have h64 : (64 : ℝ) ≤ 64 * E_env := by linarith only [hE_ge1]
    have hdist : K₁ * E_env =
        4 * ((5 * (k : ℝ) + 32) ^ (d_c + 1) * E_env) +
        4 * ((5 * (k : ℝ) + 32) ^ (d_f + 1) * E_env) +
        (C₁ : ℝ) * (K_wf : ℝ) ^ e₁ * E_env + (C₁ : ℝ) * E_env +
        64 * (5 * (k : ℝ) + 32) * E_env + 64 * E_env := by dsimp only [K₁]; ring
    linarith only [hdc_b, hdf_b, he1_b, h2m_b, hL_b, h64, hdist]
  have hK1_sub : K₁ * E_env ≤ (Nat.ceil (C_sub * K₁) : ℝ) * (2 - ε) ^ n := by
    calc K₁ * E_env ≤ K₁ * (C_sub * (2 - ε₁) ^ n) :=
          mul_le_mul_of_nonneg_left (hsub n) (by positivity)
      _ = C_sub * K₁ * (2 - ε₁) ^ n := by ring
      _ ≤ (Nat.ceil (C_sub * K₁) : ℝ) * (2 - ε) ^ n :=
          mul_le_mul (Nat.le_ceil _) h2_1 (pow_nonneg (by linarith only [hε₁1]) _)
            (Nat.cast_nonneg _)
  have hC_cast : (C : ℝ) = (Nat.ceil (C_sub * K₁) : ℝ) + 32 * (C₂ : ℝ) + 32 * (C₃ : ℝ) + 64 := by
    dsimp only [C]; push_cast; ring
  have hC2_mul : (C₂ : ℝ) * (2 - ε₂) ^ n ≤ (C₂ : ℝ) * (2 - ε) ^ n :=
    mul_le_mul_of_nonneg_left h2_2 (Nat.cast_nonneg C₂)
  have hC3_mul : (C₃ : ℝ) * (2 - ε₃) ^ n ≤ (C₃ : ℝ) * (2 - ε) ^ n :=
    mul_le_mul_of_nonneg_left h2_3 (Nat.cast_nonneg C₃)
  have hC2_nn : (0 : ℝ) ≤ (C₂ : ℝ) := Nat.cast_nonneg C₂
  have hC3_nn : (0 : ℝ) ≤ (C₃ : ℝ) := Nat.cast_nonneg C₃
  have hceil_nn : (0 : ℝ) ≤ (Nat.ceil (C_sub * K₁) : ℝ) := Nat.cast_nonneg _
  have h2e_nn : (0 : ℝ) ≤ (2 - ε) ^ n := pow_nonneg (by linarith only [hε1]) n
  have hC_mul : (C : ℝ) * (2 - ε) ^ n =
      (Nat.ceil (C_sub * K₁) : ℝ) * (2 - ε) ^ n + 32 * ((C₂ : ℝ) * (2 - ε) ^ n) +
      32 * ((C₃ : ℝ) * (2 - ε) ^ n) + 64 * (2 - ε) ^ n := by rw [hC_cast]; ring
  constructor
  · have h1 : (0 : ℝ) ≤ (Nat.ceil (C_sub * K₁) : ℝ) * (2 - ε) ^ n := mul_nonneg hceil_nn h2e_nn
    have h2 : (0 : ℝ) ≤ (C₂ : ℝ) * (2 - ε) ^ n := mul_nonneg hC2_nn h2e_nn
    have h3 : (0 : ℝ) ≤ (C₃ : ℝ) * (2 - ε) ^ n := mul_nonneg hC3_nn h2e_nn
    linarith only [hC_cast, hC_mul, hC2_mul, hC3_mul, hC2_nn, hC3_nn, hceil_nn, h2e_ge1, h1, h2, h3]
  · linarith only [hK1_E, hK1_sub, hC_cast, hC_mul, hC2_mul, hC3_mul, hC2_nn, hC3_nn, hceil_nn,
      h2e_ge1]

/-! ### `Theorem thm:main` and `Algorithm alg:coloring` (`main.tex:352-460`) -/

/-- **Raw form of `Theorem thm:main` and `Algorithm alg:coloring` (`main.tex:352-460`)**: for every
`k : ℕ`, supplies `ε ∈ (0, 1)`, a unary coin-length function `ℓ` depending only on `x.G.n`, and a
seeded multi-tape TM verifier `V` running in time and space `O((2 - ε) ^ n)` with unconditional
soundness and one-sided rejection error `≤ 3 / 4` on every `HasProfileColoring` instance. -/
theorem theorem_main_raw (k : ℕ) :
    ∃ (ε : ℝ) (ℓ : ProfileInput k → ℕ) (V : ProfileInput k × List Bool → Bool)
      (Tℓ Sℓ : ProfileInput k → ℕ) (Tv Sv : ProfileInput k × List Bool → ℕ) (C : ℕ),
      0 < ε ∧ ε < 1 ∧
      ComputableInO ℓ (encProfileInput k) encUnary Tℓ Sℓ ∧
      ComputableInO V (encPair (encProfileInput k) encBits) encBool Tv Sv ∧
      (∀ x y, x.G.n = y.G.n → ℓ x = ℓ y) ∧
      (∀ x, (ℓ x : ℝ) + (Tℓ x : ℝ) + (Sℓ x : ℝ) ≤ (C : ℝ) * (2 - ε) ^ x.G.n + C) ∧
      (∀ x w, w.length = ℓ x →
        ((encProfileInput k x).length + Tℓ x + Sℓ x + Tv (x, w) + Sv (x, w) : ℝ) ≤
          (C : ℝ) * (2 - ε) ^ x.G.n + C) ∧
      (∀ x w, V (x, w) = true → Nonempty (x.G.toSimpleGraph.Coloring (Fin k))) ∧
      (∀ x, HasProfileColoring x.G.toSimpleGraph x.p →
        (acceptCount (fun p => !V p) x (ℓ x) : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (ℓ x)) := by
  match k with
  | 0 =>
    have hf : ComputableInPolyTime (fun x : ProfileInput 0 => decide (x.G.n = 0))
        (encProfileInput 0) encBool :=
      (unary_beq (computableInPolyTime_adjGraph_n_unary.comp
        (computableInPolyTime_profileInput_G 0)) (const 0)).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
    refine main_raw_of_polytime 0 _ hf (fun x h => ?_) (fun x hprof => ?_)
    · have hn0 : x.G.n = 0 := decide_eq_true_eq.mp h
      exact ⟨SimpleGraph.Coloring.mk (fun v => absurd v.isLt (by omega))
        (fun {v} => absurd v.isLt (by omega))⟩
    · obtain ⟨col, _⟩ := hasProfileColoring_iff.mp hprof
      refine decide_eq_true_eq.mpr ?_
      by_contra hne
      exact Fin.elim0 (col ⟨0, Nat.pos_of_ne_zero hne⟩)
  | 1 =>
    let f : ProfileInput 1 → Bool := fun x => isIndepMask x.G (List.replicate x.G.n true)
    have hG := computableInPolyTime_profileInput_G 1
    have hf : ComputableInPolyTime f (encProfileInput 1) encBool :=
      computableInPolyTime_isIndepMask.comp
        (hG.prod ((bitsReplicate true).comp (computableInPolyTime_adjGraph_n_unary.comp hG)))
    refine main_raw_of_polytime 1 f hf (fun x h => ?_) (fun x hprof => ?_)
    · rw [isIndepMask_eq_true_iff] at h
      refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {u v} hadj => ?_⟩
      have hu : u ∈ setOfBits x.G.n (List.replicate x.G.n true) := by
        rw [mem_setOfBits_iff, List.getD_eq_getElem _ false (by simp [u.isLt]),
          List.getElem_replicate]
      have hv : v ∈ setOfBits x.G.n (List.replicate x.G.n true) := by
        rw [mem_setOfBits_iff, List.getD_eq_getElem _ false (by simp [v.isLt]),
          List.getElem_replicate]
      exact absurd hadj (h u v hu hv)
    · obtain ⟨col, _⟩ := hasProfileColoring_iff.mp hprof
      rw [isIndepMask_eq_true_iff]
      intro u v _ _ hadj
      exact col.valid hadj (Subsingleton.elim (col u) (col v))
  | 2 =>
    let f : ProfileInput 2 → Bool := fun x =>
      twoColorableExactSizes x.G (List.replicate x.G.n true) (x.p.counts 0) (x.p.counts 1)
    have hG := computableInPolyTime_profileInput_G 2
    have hP := computableInPolyTime_profileInput_counts 2
    have hall := (bitsReplicate true).comp (computableInPolyTime_adjGraph_n_unary.comp hG)
    have hc0 : ComputableInPolyTime (fun x : ProfileInput 2 => x.p.counts 0)
        (encProfileInput 2) encUnary :=
      (listGetDWithInput hP (const 0) 0).of_enc_eq fun x =>
        congrArg encUnary (by simpa using (getD_profileCountsList x.p 0).symm)
    have hc1 : ComputableInPolyTime (fun x : ProfileInput 2 => x.p.counts 1)
        (encProfileInput 2) encUnary :=
      (listGetDWithInput hP (const 1) 0).of_enc_eq fun x =>
        congrArg encUnary (by simpa using (getD_profileCountsList x.p 1).symm)
    have hf : ComputableInPolyTime f (encProfileInput 2) encBool :=
      computableInPolyTime_twoColorableExactSizes.comp ((hG.prod hall).prod (hc0.prod hc1))
    have hall_set : ∀ G : AdjGraph, setOfBits G.n (List.replicate G.n true) = Finset.univ := by
      intro G; ext u
      simp only [mem_setOfBits_iff, Finset.mem_univ, iff_true]
      rw [List.getD_eq_getElem _ false (by simp [u.isLt]), List.getElem_replicate]
    refine main_raw_of_polytime 2 f hf (fun x h => ?_) (fun x hprof => ?_)
    · rw [twoColorableExactSizes_iff, hall_set] at h
      obtain ⟨_, col, hcol, _⟩ := h
      exact ⟨SimpleGraph.Coloring.mk (fun u => if col u then 1 else 0) fun {u v} hadj => by
        have hne := hcol u (Finset.mem_univ _) v (Finset.mem_univ _) hadj
        cases hu : col u <;> cases hv : col v <;> simp_all⟩
    · obtain ⟨col, hcol_p⟩ := hasProfileColoring_iff.mp hprof
      rw [twoColorableExactSizes_iff, hall_set]
      have hsum : x.p.counts 0 + x.p.counts 1 = x.G.n := by
        have h := x.p.sum_counts
        rw [Fin.sum_univ_two] at h; exact h
      refine ⟨by simpa using hsum.symm, fun u => decide (col u = 1), fun u _ v _ hadj => ?_, ?_⟩
      · have hne := col.valid hadj
        intro heq
        have h01 : ∀ c : Fin 2, c = 0 ∨ c = 1 := fun c => by fin_cases c <;> simp
        rcases h01 (col u) with hu | hu <;> rcases h01 (col v) with hv | hv <;> simp_all
      · have h0 := coloringHasProfile_iff.mp hcol_p 0
        have heq : (Finset.univ.filter fun u : Fin x.G.n => decide (col u = 1) = false) =
            Finset.univ.filter fun u : Fin x.G.n => col u = 0 := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
          have h01 : col u = 0 ∨ col u = 1 := by
            have hall2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := fun c => by fin_cases c <;> simp
            exact hall2 (col u)
          constructor
          · intro hne
            rcases h01 with h | h
            · exact h
            · exact absurd h hne
          · intro h0'; rw [h0']; decide
        rw [heq]; exact h0
  | k + 3 =>
    have hk : 3 ≤ k + 3 := by omega
    obtain ⟨T, η, ε₃, ℓ₃, V₃, Tℓ₃, Sℓ₃, Tv₃, Sv₃, C₃,
      hT1, hη, hε₃0, hε₃1, hℓ₃, hV₃, hℓ₃_n, hbd_c₃, hbd_v₃, hsound₃, hcomp₃⟩ := stage3_raw hk
    set d := degenDegree (k + 3) ((k + 3) * T)
    obtain ⟨ε₂, ℓ₂, V₂, Tℓ₂, Sℓ₂, Tv₂, Sv₂, C₂,
      hε₂0, hε₂1, hℓ₂, hV₂, hℓ₂_n, hbd_c₂, hbd_v₂, hsound₂, hcomp₂⟩ :=
      lemma_degen_raw (k + 3) ((k + 3) * T) hη
    obtain ⟨μ₁, alg₁, T₁, S₁, C₁, e₁, hμ₁0, hμ₁1, halg₁, hcorr₁, hsound₁, hbd₁⟩ :=
      zamir_induction (k + 3) d 100 (by omega)
    let ℓ : ProfileInput (k + 3) → ℕ := fun x => ℓ₂ x + ℓ₃ x
    have hℓ : ComputableInO ℓ (encProfileInput (k + 3)) encUnary
        (fun x => Tℓ₂ x + Tℓ₃ x) (fun x => Sℓ₂ x + Sℓ₃ x) :=
      hℓ₂.append hℓ₃ fun x => by dsimp only [ℓ]; simp only [encUnary_apply, List.replicate_add]
    let V : ProfileInput (k + 3) × List Bool → Bool := fun p =>
      if isFracBounded 100 d p.1.G then
        alg₁ (fullListColorInstance (k + 3) p.1)
      else
        if V₂ (p.1, p.2.take (ℓ₂ p.1)) then true else V₃ (p.1, p.2.take (ℓ₃ p.1))
    have hcond_poly : ComputableInPolyTime (fun x : ProfileInput (k + 3) => isFracBounded 100 d x.G)
        (encProfileInput (k + 3)) encBool :=
      (computableInPolyTime_isFracBounded 100 d).comp (computableInPolyTime_profileInput_G (k + 3))
    obtain ⟨d_c, _, hcond_deg⟩ := hcond_poly.exists_degree
    have hcondO := hcond_deg.inO.comp (ComputableInO.fst (encProfileInput (k + 3)) encBits)
    obtain ⟨d_f, _, hfull_deg⟩ := (computableInPolyTime_fullListColorInstance (k + 3)).exists_degree
    have hbranch1 :=
      halg₁.comp (hfull_deg.inO.comp (ComputableInO.fst (encProfileInput (k + 3)) encBits))
    have htake : ComputableInO (fun q : List Bool × ℕ => q.1.take q.2)
        (encPair encBits encUnary) encBits
        (fun q => (encPair encBits encUnary q).length)
        (fun q => (encPair encBits encUnary q).length) :=
      ComputableInO.of_linear ComputableInDegree.bitsTake
    have hℓ₂_fst := hℓ₂.comp (ComputableInO.fst (encProfileInput (k + 3)) encBits)
    have hℓ₃_fst := hℓ₃.comp (ComputableInO.fst (encProfileInput (k + 3)) encBits)
    have htake2 :=
      htake.comp_linear ((ComputableInO.snd (encProfileInput (k + 3)) encBits).prod hℓ₂_fst)
    have htake3 :=
      htake.comp_linear ((ComputableInO.snd (encProfileInput (k + 3)) encBits).prod hℓ₃_fst)
    have hbranch2 := hV₂.comp ((ComputableInO.fst (encProfileInput (k + 3)) encBits).prod htake2)
    have hbranch3 := hV₃.comp ((ComputableInO.fst (encProfileInput (k + 3)) encBits).prod htake3)
    have helse := hbranch2.ite (ComputableInO.constZero true) hbranch3
    have hV_o := hcondO.ite hbranch1 helse
    obtain ⟨K_wf, _, hK_wf⟩ := encLen_wf_poly (k + 3)
    obtain ⟨ε, C, hε0, hε1, hbound_all⟩ := main_ge3_asymptotics
      (k := k + 3) (μ₁ := μ₁) (ε₂ := ε₂) (ε₃ := ε₃)
      (C₁ := C₁) (e₁ := e₁) (C₂ := C₂) (C₃ := C₃) (d_c := d_c) (d_f := d_f) (K_wf := K_wf)
      hμ₁0 hμ₁1 hε₂0 hε₂1 hε₃0 hε₃1
    refine ⟨ε, ℓ, V, _, _, _, _, C, hε0, hε1, hℓ, hV_o,
      fun x y h => by dsimp only [ℓ]; rw [hℓ₂_n x y h, hℓ₃_n x y h], ?_, ?_, ?_, ?_⟩
    · intro x
      have h2 := hbd_c₂ x
      have h3 := hbd_c₃ x
      have hmain := (hbound_all x).1
      dsimp only [ℓ]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add]
      linarith only [h2, h3, hmain]
    · intro x w hw
      have hhw2 : (w.take (ℓ₂ x)).length = ℓ₂ x :=
        List.length_take_of_le (by dsimp only [ℓ] at hw; omega)
      have hhw3 : (w.take (ℓ₃ x)).length = ℓ₃ x :=
        List.length_take_of_le (by dsimp only [ℓ] at hw; omega)
      have hc2 := hbd_c₂ x
      have hc3 := hbd_c₃ x
      have hv2 := hbd_v₂ x (w.take (ℓ₂ x)) hhw2
      have hv3 := hbd_v₃ x (w.take (ℓ₃ x)) hhw3
      have hlen_full : ((encListColorInstance (fullListColorInstance (k + 3) x)).length + 1 : ℝ) ≤
          (K_wf : ℝ) * ((x.G.n : ℝ) + 1) ^ 2 := by
        have h := hK_wf (fullListColorInstance (k + 3) x)
          (fullListColorInstance_wf (k + 3) x).1 (fullListColorInstance_wf (k + 3) x).2
        rw [fullListColorInstance_G] at h
        exact_mod_cast h
      have hbd1x : (T₁ (fullListColorInstance (k + 3) x) : ℝ) +
          (S₁ (fullListColorInstance (k + 3) x) : ℝ) ≤
          (C₁ : ℝ) * ((K_wf : ℝ) * ((x.G.n : ℝ) + 1) ^ 2) ^ e₁ + (C₁ : ℝ) * (2 - μ₁) ^ x.G.n := by
        have h1 := hbd₁ (fullListColorInstance (k + 3) x)
        rw [fullListColorInstance_G] at h1
        have hpow := pow_le_pow_left₀ (by positivity) hlen_full e₁
        have hmul := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg C₁)
        linarith only [h1, hmul]
      have hpair : ((encPair (encProfileInput (k + 3)) encBits (x, w)).length : ℝ) =
          2 * ((encProfileInput (k + 3) x).length : ℝ) + 1 + (ℓ₂ x : ℝ) + (ℓ₃ x : ℝ) := by
        rw [length_encPair, encBits_apply, hw]
        dsimp only [ℓ]; push_cast; ring
      have hbound2 := (hbound_all x).2
      have hT1_nn : (0 : ℝ) ≤ T₁ (fullListColorInstance (k + 3) x) := Nat.cast_nonneg _
      have hS1_nn : (0 : ℝ) ≤ S₁ (fullListColorInstance (k + 3) x) := Nat.cast_nonneg _
      have hTℓ2_nn : (0 : ℝ) ≤ Tℓ₂ x := Nat.cast_nonneg _
      have hSℓ2_nn : (0 : ℝ) ≤ Sℓ₂ x := Nat.cast_nonneg _
      have hTℓ3_nn : (0 : ℝ) ≤ Tℓ₃ x := Nat.cast_nonneg _
      have hSℓ3_nn : (0 : ℝ) ≤ Sℓ₃ x := Nat.cast_nonneg _
      have hTv2_nn : (0 : ℝ) ≤ Tv₂ (x, w.take (ℓ₂ x)) := Nat.cast_nonneg _
      have hSv2_nn : (0 : ℝ) ≤ Sv₂ (x, w.take (ℓ₂ x)) := Nat.cast_nonneg _
      have hTv3_nn : (0 : ℝ) ≤ Tv₃ (x, w.take (ℓ₃ x)) := Nat.cast_nonneg _
      have hSv3_nn : (0 : ℝ) ≤ Sv₃ (x, w.take (ℓ₃ x)) := Nat.cast_nonneg _
      have hℓ2_nn : (0 : ℝ) ≤ ℓ₂ x := Nat.cast_nonneg _
      have hℓ3_nn : (0 : ℝ) ≤ ℓ₃ x := Nat.cast_nonneg _
      have hL_nn : (0 : ℝ) ≤ (encProfileInput (k + 3) x).length := Nat.cast_nonneg _
      have hdc_nn : (0 : ℝ) ≤ (((encProfileInput (k + 3) x).length : ℝ) + 1) ^ d_c := by positivity
      have hdf_nn : (0 : ℝ) ≤ (((encProfileInput (k + 3) x).length : ℝ) + 1) ^ d_f := by positivity
      have hC1_nn : (0 : ℝ) ≤ (C₁ : ℝ) * ((K_wf : ℝ) * ((x.G.n : ℝ) + 1) ^ 2) ^ e₁ +
          (C₁ : ℝ) * (2 - μ₁) ^ x.G.n := by
        have h1 : (0 : ℝ) ≤ (2 - μ₁) ^ x.G.n := pow_nonneg (by linarith only [hμ₁1]) _
        positivity
      have hE2_nn : (0 : ℝ) ≤ (C₂ : ℝ) * (2 - ε₂) ^ x.G.n + C₂ := by
        have h1 : (0 : ℝ) ≤ (2 - ε₂) ^ x.G.n := pow_nonneg (by linarith only [hε₂1]) _
        positivity
      have hE3_nn : (0 : ℝ) ≤ (C₃ : ℝ) * (2 - ε₃) ^ x.G.n + C₃ := by
        have h1 : (0 : ℝ) ≤ (2 - ε₃) ^ x.G.n := pow_nonneg (by linarith only [hε₃1]) _
        positivity
      dsimp only [Function.comp_apply]
      split_ifs <;>
        (simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_zero, hpair]
         linarith only [hc2, hc3, hv2, hv3, hbd1x, hbound2, hT1_nn, hS1_nn, hTℓ2_nn, hSℓ2_nn,
           hTℓ3_nn, hSℓ3_nn, hTv2_nn, hSv2_nn, hTv3_nn, hSv3_nn, hℓ2_nn, hℓ3_nn, hL_nn, hdc_nn,
           hdf_nn, hC1_nn, hE2_nn, hE3_nn])
    · intro x w hacc
      dsimp only [V] at hacc
      split_ifs at hacc with hfb hv2
      · exact (hasListColoringAdj_fullListColorInstance_iff x).mp (hsound₁ _ hacc)
      · exact hsound₂ x (w.take (ℓ₂ x)) hv2
      · obtain ⟨col, _⟩ := hasProfileColoring_iff.mp (hsound₃ x (w.take (ℓ₃ x)) hacc)
        exact ⟨col⟩
    · intro x hprof
      obtain ⟨col, hcol_p⟩ := hasProfileColoring_iff.mp hprof
      by_cases hfb : isFracBounded 100 d x.G = true
      · have hacc0 : acceptCount (fun p => !V p) x (ℓ x) = 0 := by
          rw [acceptCount_eq_zero_iff]
          intro w
          have h1 : alg₁ (fullListColorInstance (k + 3) x) = true :=
            (hcorr₁ _ (by rw [fullListColorInstance_G]; exact hfb)).mpr
              ((hasListColoringAdj_fullListColorInstance_iff x).mpr ⟨col⟩)
          simp [V, hfb, h1]
        rw [hacc0, Nat.cast_zero]; positivity
      · have hfb_f : isFracBounded 100 d x.G = false := Bool.eq_false_iff.mpr hfb
        by_cases hml : (15 : ℝ) / 16 * (x.G.n : ℝ) ≤
            ((mostlyLightFinset x.G.toSimpleGraph
              (by simpa [Fintype.card_fin] using x.p) col d ((k + 3) * T) η).card : ℝ)
        · have hmem : x ∈ (degenPromise (k + 3) d ((k + 3) * T) η).yes :=
            mem_degenPromise_yes.mpr ⟨col, hcol_p, hml⟩
          have h2 : (acceptCount (fun p => !V₂ p) x (ℓ₂ x) : ℝ) ≤
              (3 / 4 : ℝ) * (2 : ℝ) ^ (ℓ₂ x) :=
            (hcomp₂ x hmem).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
          exact acceptCount_not_le_of_take (Nat.le_add_right (ℓ₂ x) (ℓ₃ x))
            (fun w _ hv2 => by simp [V, hfb_f, hv2]) h2
        · have hnot_bd : ¬ IsAlphaDeltaBounded x.G.toSimpleGraph ((1 : ℝ) / 100) d := fun hbd =>
            hfb ((isFracBounded_iff_isAlphaDeltaBounded (by omega) x.G).mpr hbd)
          have h3 := hcomp₃ x col hcol_p hnot_bd hml
          exact acceptCount_not_le_of_take (Nat.le_add_left (ℓ₃ x) (ℓ₂ x))
            (fun w _ hv3 => by dsimp only [V]; simp [hfb_f, hv3]) h3

/-- **`Theorem thm:main` (`main.tex:352-358`)**: for every `k : ℕ` (in particular every `k ≥ 3`),
there exists `ε ∈ (0, 1)` such that the fixed-profile `k`-coloring promise problem
`profileColorPromise k` is solved by a randomized algorithm with one-sided `RP` error `1 / 2` in
multi-tape TM time `O((2 - ε) ^ n)`. -/
theorem theorem_main (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      SolvesWithErrorInTimeO (profileColorPromise k) (encProfileInput k)
        (ErrorModel.oneSidedRP (1 / 2) (by norm_num) (by norm_num))
        (fun x => (2 - ε) ^ x.G.n) := by
  obtain ⟨ε, ℓ, V, Tℓ, Sℓ, Tv, Sv, C, hε0, hε1, hℓ, hV, _, _, htime, hsound, hcomp⟩ :=
    theorem_main_raw k
  have h34 : SolvesWithErrorInTimeO (profileColorPromise k) (encProfileInput k)
      (ErrorModel.oneSidedRP (3 / 4) (by norm_num) (by norm_num))
      (fun x => (2 - ε) ^ x.G.n) := by
    refine ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, C, hℓ, hV, fun x w hw => ?_, fun x hx => hcomp x hx,
      fun x hno => ?_⟩
    · have h := htime x w hw
      have h1 : (0 : ℝ) ≤ (Sℓ x : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (Sv (x, w) : ℝ) := Nat.cast_nonneg _
      linarith only [h, h1, h2]
    · rw [mem_profileColorPromise_no] at hno
      have h0 : acceptCount V x (ℓ x) = 0 := by
        rw [acceptCount_eq_zero_iff]
        intro w
        cases h : V (x, List.ofFn w)
        · rfl
        · exact absurd (hsound x (List.ofFn w) h) (not_nonempty_iff.mpr hno)
      rw [h0]; simp [ErrorModel.oneSidedRP]
  exact ⟨ε, hε0, hε1, h34.amplify_oneSidedRP
    (fun x => pow_nonneg (by linarith only [hε1]) _) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2607_27159
