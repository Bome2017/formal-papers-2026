module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Yang Hu, and Hanlin Ren, "New
   Algebrization Barriers to Circuit Lower Bounds via Communication Complexity of Missing-String",
   lipics-itcs-2026-37, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.37. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_37.Defs
public import Papers.lipics_itcs_2026_37.OracleSliceCircuits

import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_37.MultilinearSimulation
import Papers.lipics_itcs_2026_37.RectangleBound
import Papers.lipics_itcs_2026_37.RobustFMA

/-!
# Rectangle-Shrinking Primitives for the Half-Exponential Barrier (Theorem 7)

This module defines `IsSuperHalfExponential` and proves the two core rectangle-shrinking steps
used in the proof of **Theorem 7** (Sections 1.3–1.4):

- `IsSuperHalfExponential`: a monotone function `h : ℕ → ℕ` growing super-linearly and satisfying
  `h(h(n) / c) ≥ 2 ^ (K * n)` eventually for every `c ≥ 1` and `K`.
- `shrink_rect_det_E`: given a deterministic `E` machine `M` at length `j` and a large ambient
  rectangle `𝒜 × ℬ`, partitions `𝒜 × ℬ` by the communication tree of `M` (via Theorem 15) and
  applies generalized Lemma 17 (`xorMissingString_rectangle_bound_aux`) to find a large
  subrectangle on which `M`'s truth table is a non-solution to `XOR-Missing-String(2 ^ j, m_j)`.
- `shrink_rect_robust_MAE`: given a robust `MA_E` machine `M` (`M.IsRobustAgainst h`) at length
  `i`, translates `M` into a robust FMA communication protocol `P_M`, applies generalized Lemma 8
  (`lemma8_robust_fma_lower_bound_aux`), and partitions `𝒜 × ℬ` by the exhaustive deterministic
  verifier tree `D_M` to extract a large subrectangle on which `M` fails the `MA_E ∩ coMA_E`
  promise on length `i`.
-/

public section

namespace Papers.lipics_itcs_2026_37

open Cslib Cslib.BitString Cslib.Communication Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM Finset

private theorem pmf_pi_uniform_toReal {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (s : Finset (ι → α)) :
    ((PMF.pi fun _ : ι => PMF.uniformOfFintype α).toOuterMeasure (s : Set (ι → α))).toReal =
      (s.card : ℝ) / (Fintype.card (ι → α) : ℝ) := by
  rw [PMF.pi_uniformOfFintype, PMF.toOuterMeasure_apply_finset]
  simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]

private theorem pmf_toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((p.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
      ((PMF.toOuterMeasure_apply_eq_one_iff (p := p) (s := Set.univ)).mpr (Set.subset_univ _)))

private def piCoordSplit {ι : Type*} [DecidableEq ι] (α : ι → Type*) (i : ι) :
    (∀ j : ι, α j) ≃ α i × (∀ j : {j : ι // j ≠ i}, α j.1) where
  toFun r := (r i, fun j => r j.1)
  invFun p j := if h : j = i then h ▸ p.1 else p.2 ⟨j, h⟩
  left_inv r := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv := fun ⟨r0, rest⟩ => by
    refine Prod.ext (by simp) ?_
    funext j
    simp [j.2]

private theorem bool_hoeffding_upper {α : Type*} [Fintype α] [Nonempty α]
    (f : α → Bool) (K : ℕ) {p μ δ : ℝ} (S : Finset (Fin K → α))
    (hδ : 0 ≤ δ)
    (hmean_le :
      ((Finset.univ.filter fun a : α => f a = true).card : ℝ) / (Fintype.card α : ℝ) ≤ p)
    (hgap : p + δ ≤ μ)
    (hS : ∀ row ∈ S,
      μ * (K : ℝ) ≤ ((Finset.univ.filter fun j : Fin K => f (row j) = true).card : ℝ)) :
    (S.card : ℝ) / (Fintype.card (Fin K → α) : ℝ) ≤ Real.exp (-2 * (K : ℝ) * δ ^ 2) := by
  let u := PMF.uniformOfFintype α
  let score : α → ℝ := fun a => if f a = true then 1 else 0
  have hmean : ∑ a : α, (u a).toReal * score a =
      ((Finset.univ.filter fun a : α => f a = true).card : ℝ) / (Fintype.card α : ℝ) := by
    simp_rw [u, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, inv_mul_eq_div]
    congr 1
    dsimp only [score]
    rw [Finset.sum_boole]
  have hhoeff := PMF.pi_sum_ge_mean_add_card_mul (fun _ : Fin K => u) (fun _ => score)
    (fun _ a _ => by dsimp only [score]; split_ifs <;> constructor <;> norm_num)
    (γ := δ) hδ
  have hsub : (S : Set (Fin K → α)) ⊆
      {row | (∑ _j : Fin K, ∑ a : α, (u a).toReal * score a) +
          (Fintype.card (Fin K) : ℝ) * δ ≤ ∑ j : Fin K, score (row j)} := by
    intro row hrow
    have hge := hS row hrow
    have hsc : ∑ j : Fin K, score (row j) =
        ((Finset.univ.filter fun j : Fin K => f (row j) = true).card : ℝ) := by
      dsimp only [score]; rw [Finset.sum_boole]
    have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    simp only [Set.mem_ofPred_eq, hmean, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [hsc]
    nlinarith
  have h1 := (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
    ((PMF.pi fun _ : Fin K => u).toOuterMeasure.mono hsub)).trans hhoeff
  change ((PMF.pi fun _ : Fin K => PMF.uniformOfFintype α).toOuterMeasure
    (S : Set (Fin K → α))).toReal ≤ _ at h1
  rw [pmf_pi_uniform_toReal S] at h1
  simpa only [Fintype.card_fin] using h1

private theorem bool_hoeffding_lower {α : Type*} [Fintype α] [Nonempty α]
    (f : α → Bool) (K : ℕ) {q μ δ : ℝ} (S : Finset (Fin K → α))
    (hδ : 0 ≤ δ)
    (hmean_ge :
      q ≤ ((Finset.univ.filter fun a : α => f a = true).card : ℝ) / (Fintype.card α : ℝ))
    (hgap : μ ≤ q - δ)
    (hS : ∀ row ∈ S,
      ((Finset.univ.filter fun j : Fin K => f (row j) = true).card : ℝ) ≤ μ * (K : ℝ)) :
    (S.card : ℝ) / (Fintype.card (Fin K → α) : ℝ) ≤ Real.exp (-2 * (K : ℝ) * δ ^ 2) := by
  let u := PMF.uniformOfFintype α
  let score : α → ℝ := fun a => if f a = true then 1 else 0
  have hmean : ∑ a : α, (u a).toReal * score a =
      ((Finset.univ.filter fun a : α => f a = true).card : ℝ) / (Fintype.card α : ℝ) := by
    simp_rw [u, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, inv_mul_eq_div]
    congr 1
    dsimp only [score]
    rw [Finset.sum_boole]
  have hhoeff := PMF.pi_sum_le_mean_sub_card_mul (fun _ : Fin K => u) (fun _ => score)
    (fun _ a _ => by dsimp only [score]; split_ifs <;> constructor <;> norm_num)
    (γ := δ) hδ
  have hsub : (S : Set (Fin K → α)) ⊆
      {row | ∑ j : Fin K, score (row j) ≤
          (∑ _j : Fin K, ∑ a : α, (u a).toReal * score a) -
            (Fintype.card (Fin K) : ℝ) * δ} := by
    intro row hrow
    have hle := hS row hrow
    have hsc : ∑ j : Fin K, score (row j) =
        ((Finset.univ.filter fun j : Fin K => f (row j) = true).card : ℝ) := by
      dsimp only [score]; rw [Finset.sum_boole]
    have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    simp only [Set.mem_ofPred_eq, hmean, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [hsc]
    nlinarith
  have h1 := (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
    ((PMF.pi fun _ : Fin K => u).toOuterMeasure.mono hsub)).trans hhoeff
  change ((PMF.pi fun _ : Fin K => PMF.uniformOfFintype α).toOuterMeasure
    (S : Set (Fin K → α))).toReal ≤ _ at h1
  rw [pmf_pi_uniform_toReal S] at h1
  simpa only [Fintype.card_fin] using h1

/-! ### Super-Half-Exponential Functions -/

/-- A function `h : ℕ → ℕ` is *super-half-exponential* (Section 1.3–1.4, Theorem 7) if it is
monotone, grows super-linearly (`∀ C, ∀ᶠ n, C * n ≤ h n`), and satisfies
`∀ c ≥ 1, ∀ K, ∀ᶠ n, 2 ^ (K * n) ≤ h (h n / c)` (capturing `k ≪ h(i)` and `2 ^ i ≪ h(k)`). -/
@[expose]
def IsSuperHalfExponential (h : ℕ → ℕ) : Prop :=
  Monotone h ∧
  (∀ C : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, C * n ≤ h n) ∧
  (∀ c K : ℕ, 1 ≤ c → ∃ N₀ : ℕ, ∀ n ≥ N₀, 2 ^ (K * n) ≤ h (h n / c))

/-! ### Deterministic Protocol Leaf-Pigeonhole Helper -/

/-- Pigeonhole over the leaves of a deterministic protocol `P` restricted to a rectangle `𝒜 × ℬ`:
if a predicate `BadLeaf` holds on leaf outputs covering at least `target` pairs in `𝒜 × ℬ`, then
there exists a leaf `l` satisfying `BadLeaf` whose intersection subrectangle `𝒜' × ℬ' ⊆ 𝒜 × ℬ`
has size at least `target / 2 ^ P.depth`. -/
theorem protocol_exists_large_leaf_rect {X Y Z : Type*} [Finite X] [Finite Y]
    (P : Protocol X Y Z) (𝒜 : Finset X) (ℬ : Finset Y) (Keep : Z → Prop) [DecidablePred Keep]
    (target : ℕ) (htarget : 1 ≤ target)
    (hcover : target ≤ ((𝒜 ×ˢ ℬ).filter fun p : X × Y => Keep (P.run p.1 p.2)).card) :
    ∃ (𝒜' : Finset X) (ℬ' : Finset Y) (z : Z),
      𝒜' ⊆ 𝒜 ∧ ℬ' ⊆ ℬ ∧ Keep z ∧
      target ≤ 2 ^ P.depth * (𝒜'.card * ℬ'.card) ∧
      ∀ x ∈ 𝒜', ∀ y ∈ ℬ', P.run x y = z := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let A_l (i : Fin P.leafCount) : Finset X := 𝒜.filter fun x => x ∈ P.leafAlice i
  let B_l (i : Fin P.leafCount) : Finset Y := ℬ.filter fun y => y ∈ P.leafBob i
  let keepLeaves : Finset (Fin P.leafCount) := Finset.univ.filter fun i => Keep (P.leafOutput i)
  have hsum_eq :
      ((𝒜 ×ˢ ℬ).filter fun p : X × Y => Keep (P.run p.1 p.2)).card =
        ∑ i ∈ keepLeaves, (A_l i).card * (B_l i).card := by
    have h1 : ((𝒜 ×ˢ ℬ).filter fun p : X × Y => Keep (P.run p.1 p.2)).card =
        ∑ x : X, ∑ y : Y, if x ∈ 𝒜 ∧ y ∈ ℬ ∧ Keep (P.run x y) then (1 : ℕ) else 0 := by
      rw [Finset.card_filter, Finset.sum_product]
      symm
      have hA : (Finset.univ.filter fun x : X => x ∈ 𝒜) = 𝒜 := by ext x; simp
      have hB : (Finset.univ.filter fun y : Y => y ∈ ℬ) = ℬ := by ext y; simp
      have hinner : ∀ x : X,
          (∑ y : Y, if x ∈ 𝒜 ∧ y ∈ ℬ ∧ Keep (P.run x y) then (1 : ℕ) else 0) =
          if x ∈ 𝒜 then ∑ y ∈ ℬ, if Keep (P.run x y) then (1 : ℕ) else 0 else 0 := fun x => by
        by_cases hx : x ∈ 𝒜
        · simp only [hx, true_and, ite_true]
          have h2 : ∀ y : Y, (if y ∈ ℬ ∧ Keep (P.run x y) then (1 : ℕ) else 0) =
              if y ∈ ℬ then (if Keep (P.run x y) then (1 : ℕ) else 0) else 0 := fun y => by
            by_cases hy : y ∈ ℬ <;> simp [hy]
          simp_rw [h2, ← Finset.sum_filter, hB]
        · simp [hx]
      simp_rw [hinner, ← Finset.sum_filter, hA]
    rw [h1, P.sum_eq_sum_leaves]
    have h2 : ∀ i : Fin P.leafCount,
        (∑ x ∈ Finset.univ.filter (fun x => x ∈ P.leafAlice i),
          ∑ y ∈ Finset.univ.filter (fun y => y ∈ P.leafBob i),
            if x ∈ 𝒜 ∧ y ∈ ℬ ∧ Keep (P.run x y) then (1 : ℕ) else 0) =
          if Keep (P.leafOutput i) then (A_l i).card * (B_l i).card else 0 := by
      intro i
      have hconst : ∀ x ∈ Finset.univ.filter (fun x => x ∈ P.leafAlice i),
          ∀ y ∈ Finset.univ.filter (fun y => y ∈ P.leafBob i),
            P.run x y = P.leafOutput i := fun x hx y hy =>
        P.run_eq_leafOutput (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      calc ∑ x ∈ Finset.univ.filter (fun x => x ∈ P.leafAlice i),
            ∑ y ∈ Finset.univ.filter (fun y => y ∈ P.leafBob i),
              (if x ∈ 𝒜 ∧ y ∈ ℬ ∧ Keep (P.run x y) then (1 : ℕ) else 0)
          = ∑ x ∈ Finset.univ.filter (fun x => x ∈ P.leafAlice i),
              ∑ y ∈ Finset.univ.filter (fun y => y ∈ P.leafBob i),
                (if x ∈ 𝒜 ∧ y ∈ ℬ ∧ Keep (P.leafOutput i) then (1 : ℕ) else 0) :=
            Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
              rw [hconst x hx y hy]
        _ = if Keep (P.leafOutput i) then (A_l i).card * (B_l i).card else 0 := by
            by_cases hk : Keep (P.leafOutput i)
            · simp only [hk, and_true, ite_true]
              have hinner : ∀ x : X,
                  (∑ y ∈ Finset.univ.filter (fun y => y ∈ P.leafBob i),
                    if x ∈ 𝒜 ∧ y ∈ ℬ then (1 : ℕ) else 0) =
                    if x ∈ 𝒜 then (B_l i).card else 0 := fun x => by
                by_cases hx : x ∈ 𝒜
                · simp only [hx, true_and, ite_true, Finset.sum_boole, Nat.cast_id]
                  congr 1; ext y; simp [B_l, and_comm]
                · simp [hx]
              simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                smul_eq_mul]
              congr 2; ext x; simp [A_l, and_comm]
            · simp [hk]
    simp_rw [h2]
    rw [← Finset.sum_filter]
  -- Handle `target = 0` separately? Wait: we need `Keep z`! If `target = 0`, we need
  -- `keepLeaves.Nonempty`.
  -- Wait: if `target = 0`, `hcover` gives nothing; require `1 ≤ target` or handle
  -- `keepLeaves.Nonempty`.
  by_cases hne : keepLeaves.Nonempty
  · obtain ⟨iMax, hiMax, hmax⟩ := Finset.exists_max_image keepLeaves
      (fun i => (A_l i).card * (B_l i).card) hne
    refine ⟨A_l iMax, B_l iMax, P.leafOutput iMax, Finset.filter_subset _ _,
      Finset.filter_subset _ _, (Finset.mem_filter.mp hiMax).2, ?_, ?_⟩
    · calc target ≤ ∑ i ∈ keepLeaves, (A_l i).card * (B_l i).card := hsum_eq ▸ hcover
        _ ≤ ∑ _i ∈ keepLeaves, (A_l iMax).card * (B_l iMax).card :=
            Finset.sum_le_sum fun i hi => hmax i hi
        _ = keepLeaves.card * ((A_l iMax).card * (B_l iMax).card) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ P.depth * ((A_l iMax).card * (B_l iMax).card) := by
            refine Nat.mul_le_mul_right _ ?_
            calc keepLeaves.card ≤ Fintype.card (Fin P.leafCount) := Finset.card_le_univ _
              _ = P.leafCount := Fintype.card_fin _
              _ ≤ 2 ^ P.depth := P.leafCount_le_two_pow_depth
    · intro x hx y hy
      exact P.run_eq_leafOutput (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hsum_eq
    omega

/-! ### Step 1: Shrinking a Rectangle to Refute a Deterministic `E` Machine -/

/-- Given a finite-horizon space `(XorList (2^j) (2^bitM) × U) × (XorList (2^j) (2^bitM) × V)`
embedding into half-oracles `aliceOf` / `bobOf` with `oracleOf p q = combineOracleHalves false
(aliceOf p) (bobOf q)`, a deterministic `E` machine `(M, T)` at length `j` can be refuted on a
large subrectangle `𝒜' × ℬ' ⊆ 𝒜 × ℬ` whenever `𝒜 × ℬ` has deficiency `D` satisfying
`D + 2 ^ j * (2 * T ^ 2) + 2 ≤ 2 ^ bitM`. -/
theorem shrink_rect_det_E {j bitM k m_st T D : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (M : MultiTapePTM k Bool (Fin m_st) Unit)
    (aliceOf : XorList (2 ^ j) (2 ^ bitM) × U → Language Bool)
    (bobOf : XorList (2 ^ j) (2 ^ bitM) × V → Language Bool)
    (𝒜 : Finset (XorList (2 ^ j) (2 ^ bitM) × U))
    (ℬ : Finset (XorList (2 ^ j) (2 ^ bitM) × V))
    (hdef : 2 ^ (2 * 2 ^ j * 2 ^ bitM) * Fintype.card U * Fintype.card V ≤
      2 ^ D * (𝒜.card * ℬ.card))
    (hbudget : D + 2 ^ j * (2 * T ^ 2) + 2 ≤ 2 ^ bitM) :
    ∃ (𝒜' : Finset (XorList (2 ^ j) (2 ^ bitM) × U))
      (ℬ' : Finset (XorList (2 ^ j) (2 ^ bitM) × V)),
      𝒜' ⊆ 𝒜 ∧ ℬ' ⊆ ℬ ∧
      2 ^ (2 * 2 ^ j * 2 ^ bitM) * Fintype.card U * Fintype.card V ≤
        2 ^ (D + 2 ^ j * (2 * T ^ 2) + (2 * 2 ^ j + 2)) * (𝒜'.card * ℬ'.card) ∧
      ∀ p ∈ 𝒜', ∀ q ∈ ℬ',
        ¬(xorMissingString (2 ^ j) (2 ^ bitM)).rel p.1 q.1
          (fun ix : Fin (2 ^ j) =>
            decodeBoolOut (runWithCoins M
              (mleOracle (combineOracleHalves false (aliceOf p) (bobOf q))) T
              (List.ofFn ((BitString.equivFin j).symm ix)) (fun _ => false))) := by
  classical
  let n := 2 ^ j
  let m := 2 ^ bitM
  have hn : 1 ≤ n := Nat.two_pow_pos j
  have hm : 1 ≤ m := Nat.two_pow_pos bitM
  -- Truth-table deterministic protocol for `M` on length `j`.
  let P : Protocol (XorList n m × U) (XorList n m × V) (BitString n) :=
    (Protocol.runAll
      (fun ix : Fin n =>
        (simMleProtocol M T (List.ofFn ((BitString.equivFin j).symm ix)) (fun _ => false)).map
          decodeBoolOut)
      id).comap aliceOf bobOf
  have hP_depth : P.depth ≤ n * (2 * T ^ 2) := by
    rw [Protocol.depth_comap]
    exact Protocol.depth_runAll_le fun ix => by
      rw [Protocol.depth_map]
      exact depth_simMleProtocol_le M T _ _
  have hP_run : ∀ p q, P.run p q = fun ix : Fin n =>
      decodeBoolOut (runWithCoins M
        (mleOracle (combineOracleHalves false (aliceOf p) (bobOf q))) T
        (List.ofFn ((BitString.equivFin j).symm ix)) (fun _ => false)) := by
    intro p q
    dsimp only [P]
    rw [Protocol.run_comap, Protocol.run_runAll]
    funext ix
    simp only [id_eq, Protocol.run_map]
    let A := combineOracleHalves false (aliceOf p) (bobOf q)
    have h0 : aliceOf p = oracleHalf A false :=
      (oracleHalf_combineOracleHalves_false false (aliceOf p) (bobOf q)).symm
    have h1 : bobOf q = oracleHalf A true :=
      (oracleHalf_combineOracleHalves_true false (aliceOf p) (bobOf q)).symm
    conv_lhs => rw [h0, h1, run_simMleProtocol]
  -- Pick a large leaf rectangle `𝒜₁ × ℬ₁ ⊆ 𝒜 × ℬ` where `P` outputs a constant `s`.
  have hAB_pos : 1 ≤ 𝒜.card * ℬ.card := by
    by_contra h0
    have hzero : 𝒜.card * ℬ.card = 0 := by omega
    rw [hzero, mul_zero] at hdef
    have hpos : 0 < 2 ^ (2 * n * m) * Fintype.card U * Fintype.card V :=
      Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) Fintype.card_pos) Fintype.card_pos
    dsimp only [n, m] at hpos
    omega
  obtain ⟨𝒜₁, ℬ₁, s, hA₁, hB₁, _, hcard₁, hconst₁⟩ :=
    protocol_exists_large_leaf_rect P 𝒜 ℬ (fun _ => True) (𝒜.card * ℬ.card) hAB_pos
      (by rw [Finset.filter_true, Finset.card_product])
  have hdef₁ : 2 ^ (2 * n * m) * Fintype.card U * Fintype.card V ≤
      2 ^ (D + n * (2 * T ^ 2)) * (𝒜₁.card * ℬ₁.card) := by
    calc 2 ^ (2 * n * m) * Fintype.card U * Fintype.card V
        ≤ 2 ^ D * (𝒜.card * ℬ.card) := hdef
      _ ≤ 2 ^ D * (2 ^ P.depth * (𝒜₁.card * ℬ₁.card)) := Nat.mul_le_mul_left _ hcard₁
      _ ≤ 2 ^ D * (2 ^ (n * (2 * T ^ 2)) * (𝒜₁.card * ℬ₁.card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hP_depth))
      _ = 2 ^ (D + n * (2 * T ^ 2)) * (𝒜₁.card * ℬ₁.card) := by
          rw [← mul_assoc, ← Nat.pow_add]
  have hsize₁ : 2 ^ (2 * n * m - m + 2) * Fintype.card U * Fintype.card V ≤ 𝒜₁.card * ℬ₁.card := by
    have hm_le : m ≤ 2 * n * m := by nlinarith
    have hexp : (D + n * (2 * T ^ 2)) + (2 * n * m - m + 2) ≤ 2 * n * m := by
      dsimp only [n, m] at hm_le ⊢
      omega
    have hmul : 2 ^ (D + n * (2 * T ^ 2)) *
        (2 ^ (2 * n * m - m + 2) * Fintype.card U * Fintype.card V) ≤
        2 ^ (D + n * (2 * T ^ 2)) * (𝒜₁.card * ℬ₁.card) := by
      refine le_trans ?_ hdef₁
      calc 2 ^ (D + n * (2 * T ^ 2)) *
            (2 ^ (2 * n * m - m + 2) * Fintype.card U * Fintype.card V)
          = 2 ^ ((D + n * (2 * T ^ 2)) + (2 * n * m - m + 2)) *
              Fintype.card U * Fintype.card V := by
            rw [Nat.pow_add]; ring
        _ ≤ 2 ^ (2 * n * m) * Fintype.card U * Fintype.card V :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp))
    exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)
  -- Apply generalized Lemma 17 (`xorMissingString_rectangle_bound_aux`).
  obtain ⟨𝒜', ℬ', hA', hB', hcard', hbad'⟩ :=
    xorMissingString_rectangle_bound_aux hn hm 𝒜₁ ℬ₁ hsize₁ s
  refine ⟨𝒜', ℬ', hA'.trans hA₁, hB'.trans hB₁, ?_, ?_⟩
  · calc 2 ^ (2 * n * m) * Fintype.card U * Fintype.card V
        ≤ 2 ^ (D + n * (2 * T ^ 2)) * (𝒜₁.card * ℬ₁.card) := hdef₁
      _ ≤ 2 ^ (D + n * (2 * T ^ 2)) * (2 ^ (2 * n + 2) * (𝒜'.card * ℬ'.card)) :=
          Nat.mul_le_mul_left _ hcard'
      _ = 2 ^ (D + n * (2 * T ^ 2) + (2 * n + 2)) * (𝒜'.card * ℬ'.card) := by
          rw [← mul_assoc, ← Nat.pow_add]
  · intro p hp q hq
    have hrun : P.run p q = s := hconst₁ p (hA' hp) q (hB' hq)
    rw [hP_run] at hrun
    rw [hrun]
    exact hbad' p hp q hq

/-! ### Step 2: Shrinking a Rectangle to Refute a Robust `MA_E` Machine -/

private noncomputable def fmaProofEquiv (n L : ℕ) :
    BitString (n + n * L) ≃ BitString n × (Fin n → BitString L) := by
  classical
  refine Fintype.equivOfCardEq ?_
  rw [BitString.card, Fintype.card_prod, BitString.card, Fintype.card_fun, BitString.card,
    Fintype.card_fin, ← Nat.pow_mul, ← Nat.pow_add, mul_comm L n]

private noncomputable def fmaCoinsEquiv (n R T : ℕ) :
    BitString (n * R * T) ≃ (Fin n → Fin R → BitString T) := by
  classical
  refine Fintype.equivOfCardEq ?_
  rw [BitString.card, Fintype.card_fun, Fintype.card_fun, BitString.card, Fintype.card_fin,
    Fintype.card_fin, ← Nat.pow_mul, ← Nat.pow_mul]
  congr 1; ring

/-- Truth-table FMA communication protocol `fmaFromMAEMachine` simulating `M : MAEMachine` at
input length `i` on ambient space `(XorList (2^i) (2^bitM) × U) × (XorList (2^i) (2^bitM) × V)`. -/
noncomputable def fmaFromMAEMachine {i bitM : ℕ} {U V : Type*}
    (M : MAEMachine)
    (aliceOf : XorList (2 ^ i) (2 ^ bitM) × U → Language Bool)
    (bobOf : XorList (2 ^ i) (2 ^ bitM) × V → Language Bool) :
    FMACommProtocol (XorList (2 ^ i) (2 ^ bitM) × U) (XorList (2 ^ i) (2 ^ bitM) × V)
      (BitString (2 ^ i)) := by
  classical
  let n := 2 ^ i
  let L := M.cπ * 2 ^ (M.dπ * i)
  let T := M.c * 2 ^ (M.d * i)
  let R := 18 * (i + 4)
  exact
    { proofBits := n + n * L
      randBits := n * R * T
      commBits := n * R * (2 * T ^ 2)
      verifier := fun πRaw rRaw =>
        let pw := fmaProofEquiv n L πRaw
        let w := pw.1
        let πs := pw.2
        let coins := fmaCoinsEquiv n R T rRaw
        (Protocol.runAll
          (fun idx : Fin (n * R) =>
            let q := finProdFinEquiv.symm idx
            let x := (BitString.equivFin i).symm q.1
            let inp := encPair encBits encBits (List.ofFn x, List.ofFn (πs q.1))
            if w q.1 then
              (simMleProtocol M.V₁ T inp (coins q.1 q.2)).map decodeBoolOut
            else
              (simMleProtocol M.V₀ T inp (coins q.1 q.2)).map decodeBoolOut)
          (fun outs =>
            if ∀ ix : Fin n,
                R < 2 * (Finset.univ.filter fun j : Fin R =>
                  outs (finProdFinEquiv (ix, j)) = true).card then
              some w
            else
              none)).comap aliceOf bobOf
      depth_le := fun πRaw rRaw => by
        rw [Protocol.depth_comap]
        exact Protocol.depth_runAll_le fun idx => by
          dsimp only
          split_ifs
          · rw [Protocol.depth_map]; exact depth_simMleProtocol_le M.V₁ T _ _
          · rw [Protocol.depth_map]; exact depth_simMleProtocol_le M.V₀ T _ _ }

/-- Complexity formula of `fmaFromMAEMachine`. -/
theorem fmaFromMAEMachine_complexity {i bitM : ℕ} {U V : Type*}
    (M : MAEMachine)
    (aliceOf : XorList (2 ^ i) (2 ^ bitM) × U → Language Bool)
    (bobOf : XorList (2 ^ i) (2 ^ bitM) × V → Language Bool) :
    (fmaFromMAEMachine M aliceOf bobOf).complexity =
      (2 ^ i + 2 ^ i * (M.cπ * 2 ^ (M.dπ * i))) +
      2 ^ i * (18 * (i + 4)) * (2 * (M.c * 2 ^ (M.d * i)) ^ 2) := by
  rw [FMACommProtocol.complexity_eq_add]
  unfold fmaFromMAEMachine
  rfl

/-- Refuting a robust `MA_E` machine `M` (`M.IsRobustAgainst h`) on a large ambient rectangle
`𝒜 × ℬ` via generalized Lemma 8 and exhaustive deterministic verifier partitioning. -/
theorem shrink_rect_robust_MAE {i bitM D : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    {h : ℕ → ℕ} (M : MAEMachine) (hrob : M.IsRobustAgainst h)
    (hcirc : 2 * (bitM + i + 1) + 6 ≤ h i)
    (aliceOf : XorList (2 ^ i) (2 ^ bitM) × U → Language Bool)
    (bobOf : XorList (2 ^ i) (2 ^ bitM) × V → Language Bool)
    (hslice : ∀ p q,
      (combineOracleHalves false (aliceOf p) (bobOf q)).slice (bitM + i + 1) =
        encodeXorSliceBit i bitM p.1 q.1)
    (𝒜 : Finset (XorList (2 ^ i) (2 ^ bitM) × U))
    (ℬ : Finset (XorList (2 ^ i) (2 ^ bitM) × V))
    (hdef : 2 ^ (2 * 2 ^ i * 2 ^ bitM) * Fintype.card U * Fintype.card V ≤
      2 ^ D * (𝒜.card * ℬ.card))
    (hbudget :
      let C := (fmaFromMAEMachine M aliceOf bobOf).complexity
      36 * C * (D + 3 * 2 ^ i + C + 6) ≤ 2 ^ bitM) :
    let L := M.cπ * 2 ^ (M.dπ * i)
    let T := M.c * 2 ^ (M.d * i)
    let detD := 2 ^ i * 2 ^ L * 2 ^ T * (4 * T ^ 2)
    ∃ (𝒜' : Finset (XorList (2 ^ i) (2 ^ bitM) × U))
      (ℬ' : Finset (XorList (2 ^ i) (2 ^ bitM) × V)),
      𝒜' ⊆ 𝒜 ∧ ℬ' ⊆ ℬ ∧
      2 ^ (2 * 2 ^ i * 2 ^ bitM) * Fintype.card U * Fintype.card V ≤
        2 ^ (D + detD + 1) * (𝒜'.card * ℬ'.card) ∧
      ∀ p ∈ 𝒜', ∀ q ∈ ℬ',
        ¬∃ f : BitString i → Bool,
          ∀ x : BitString i,
            M.DecidesAt (mleOracle (combineOracleHalves false (aliceOf p) (bobOf q)))
              (List.ofFn x) (f x) := by
  classical
  dsimp only
  let n := 2 ^ i
  let m := 2 ^ bitM
  let L := M.cπ * 2 ^ (M.dπ * i)
  let T := M.c * 2 ^ (M.d * i)
  let R := 18 * (i + 4)
  let P := fmaFromMAEMachine M aliceOf bobOf
  have hn : 1 ≤ n := Nat.two_pow_pos i
  have hm : 1 ≤ m := Nat.two_pow_pos bitM
  have hC_pos : 1 ≤ P.complexity := by
    dsimp only [P]
    rw [fmaFromMAEMachine_complexity]
    have : 1 ≤ 2 ^ i := Nat.two_pow_pos i
    omega
  -- Helper evaluating verifier output for a single `(p, q, x, bit, π, coins)`.
  let verBit (p : XorList n m × U) (q : XorList n m × V)
      (x : BitString i) (bit : Bool) (π : BitString L) (r : BitString T) : Bool :=
    let A := combineOracleHalves false (aliceOf p) (bobOf q)
    let inp := encPair encBits encBits (List.ofFn x, List.ofFn π)
    if bit then decodeBoolOut (runWithCoins M.V₁ (mleOracle A) T inp r)
    else decodeBoolOut (runWithCoins M.V₀ (mleOracle A) T inp r)
  have hP_run : ∀ p q πRaw rRaw,
      (P.verifier πRaw rRaw).run p q =
        let pw := fmaProofEquiv n L πRaw
        let coins := fmaCoinsEquiv n R T rRaw
        if ∀ ix : Fin n,
            R < 2 * (Finset.univ.filter fun j : Fin R =>
              verBit p q ((BitString.equivFin i).symm ix) (pw.1 ix) (pw.2 ix)
                (coins ix j) = true).card then
          some pw.1
        else
          none := by
    intro p q πRaw rRaw
    dsimp only [P, fmaFromMAEMachine]
    rw [Protocol.run_comap, Protocol.run_runAll]
    refine if_congr (forall_congr' fun ix => ?_) rfl rfl
    suffices hfilt :
        (Finset.univ.filter fun j : Fin R =>
          ((if (fmaProofEquiv n L πRaw).1 (finProdFinEquiv.symm (finProdFinEquiv (ix, j))).1 = true
            then (simMleProtocol M.V₁ T (encPair encBits encBits
              (List.ofFn ((BitString.equivFin i).symm
                (finProdFinEquiv.symm (finProdFinEquiv (ix, j))).1),
               List.ofFn ((fmaProofEquiv n L πRaw).2
                (finProdFinEquiv.symm (finProdFinEquiv (ix, j))).1)))
              (fmaCoinsEquiv n R T rRaw
                (finProdFinEquiv.symm (finProdFinEquiv (ix, j))).1
                (finProdFinEquiv.symm (finProdFinEquiv (ix, j))).2)).map decodeBoolOut
            else (simMleProtocol M.V₀ T (encPair encBits encBits
              (List.ofFn ((BitString.equivFin i).symm
                (finProdFinEquiv.symm (finProdFinEquiv (ix, j))).1),
               List.ofFn ((fmaProofEquiv n L πRaw).2
                (finProdFinEquiv.symm (finProdFinEquiv (ix, j))).1)))
              (fmaCoinsEquiv n R T rRaw
                (finProdFinEquiv.symm (finProdFinEquiv (ix, j))).1
                (finProdFinEquiv.symm (finProdFinEquiv (ix, j))).2)).map decodeBoolOut).run
            (aliceOf p) (bobOf q) = true)) =
        (Finset.univ.filter fun j : Fin R =>
          verBit p q ((BitString.equivFin i).symm ix) ((fmaProofEquiv n L πRaw).1 ix)
            ((fmaProofEquiv n L πRaw).2 ix) (fmaCoinsEquiv n R T rRaw ix j) = true) by
      rw [hfilt]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hp : finProdFinEquiv.symm (finProdFinEquiv (ix, j)) = (ix, j) :=
      finProdFinEquiv.symm_apply_apply _
    rw [hp]
    dsimp only [verBit]
    let A := combineOracleHalves false (aliceOf p) (bobOf q)
    have h0 : aliceOf p = oracleHalf A false :=
      (oracleHalf_combineOracleHalves_false false (aliceOf p) (bobOf q)).symm
    have h1 : bobOf q = oracleHalf A true :=
      (oracleHalf_combineOracleHalves_true false (aliceOf p) (bobOf q)).symm
    split_ifs <;> (simp only [Protocol.run_map]; conv_lhs => rw [h0, h1, run_simMleProtocol])
  -- Step 1: Prove `P.IsRobust (xorMissingStringAux n m U V)`.
  have hP_rob : P.IsRobust (xorMissingStringAux n m U V) := by
    intro p q πRaw w hnot
    let A := combineOracleHalves false (aliceOf p) (bobOf q)
    have hacc_eq : P.acceptProb p q πRaw w =
        ((Finset.univ.filter fun rRaw : BitString P.randBits =>
          (P.verifier πRaw rRaw).run p q = some w).card : ℝ) / (2 : ℝ) ^ P.randBits :=
      P.acceptProb_eq_card_div p q πRaw w
    by_cases hw_eq : (fmaProofEquiv n L πRaw).1 = w
    · -- `w` is a non-solution of `(p.1, q.1)` so `w` has an `A`-circuit of wire size `≤ h i`.
      have hnon : ¬(xorMissingString n m).rel p.1 q.1 w := by
        rwa [xorMissingStringAux_rel_iff] at hnot
      rw [xorMissingString_rel_iff] at hnon
      push Not at hnon
      obtain ⟨a, b, hab⟩ := hnon
      let f : BitString i → Bool := fun x => w (BitString.equivFin i x)
      let C := xorNonSolCircuitBit i bitM a b
      have hC_size : oracleCircuitWireSize C ≤ h i := by
        dsimp only [C]
        rw [wireSize_xorNonSolCircuitBit]
        exact hcirc
      have hC_eval : ∀ x : BitString i, C.eval (oracleInterpretation A) x 0 = f x := by
        intro x
        dsimp only [C, f]
        rw [eval_xorNonSolCircuitBit i bitM A p.1 q.1 (hslice p q) a b x]
        exact (congrFun hab (BitString.equivFin i x)).symm
      obtain ⟨xStar, hxStar⟩ := hrob A i f ⟨C, hC_size, hC_eval⟩
      let ixStar : Fin n := BitString.equivFin i xStar
      have hsym : (BitString.equivFin i).symm ixStar = xStar :=
        (BitString.equivFin i).symm_apply_apply xStar
      let πStar : BitString L := (fmaProofEquiv n L πRaw).2 ixStar
      have hprob_le :
          ((Finset.univ.filter fun r : BitString T =>
            verBit p q xStar (w ixStar) πStar r = true).card : ℝ) / (2 : ℝ) ^ T ≤ (1 : ℝ) / 3 := by
        have h1 := hxStar πStar
        have hfx : f xStar = w ixStar := rfl
        rw [hfx] at h1
        cases hw : w ixStar with
        | true =>
          simp only [hw, ite_true] at h1
          rw [machineProb_eq_card_div] at h1
          simpa only [verBit, A, L, T, hw, ite_true] using h1
        | false =>
          simp only [hw, Bool.false_eq_true, ite_false] at h1
          rw [machineProb_eq_card_div] at h1
          simpa only [verBit, A, L, T, hw, Bool.false_eq_true, ite_false] using h1
      -- Hoeffding on coordinate `ixStar`: prob that coordinate `ixStar` passes majority ≤
      -- `2^{-(i+4)} ≤ 1/3`.
      let passRow : Finset (Fin R → BitString T) :=
        Finset.univ.filter fun row =>
          R < 2 * (Finset.univ.filter fun j : Fin R =>
            verBit p q xStar (w ixStar) πStar (row j) = true).card
      have hrow_prob : (passRow.card : ℝ) / (Fintype.card (Fin R →
        BitString T) : ℝ) ≤ (1 : ℝ) / 3 := by
        have hmean_le :
            ((Finset.univ.filter fun r : BitString T =>
              verBit p q xStar (w ixStar) πStar r = true).card : ℝ) /
              (Fintype.card (BitString T) : ℝ) ≤ (1 : ℝ) / 3 := by
          rw [BitString.card]; push_cast; exact hprob_le
        have h1 := bool_hoeffding_upper (verBit p q xStar (w ixStar) πStar) R
          (μ := (1 : ℝ) / 2) (δ := (1 : ℝ) / 6) passRow
          (by norm_num) hmean_le (by norm_num) fun row hrow => by
            have hgt := (Finset.mem_filter.mp hrow).2
            have hR : (R : ℝ) < (2 : ℝ) * ((Finset.univ.filter fun j : Fin R =>
                verBit p q xStar (w ixStar) πStar (row j) = true).card : ℝ) := by
              exact_mod_cast hgt
            linarith only [hR]
        have hexp : -2 * (R : ℝ) * ((1 : ℝ) / 6) ^ 2 = -((i + 4 : ℕ) : ℝ) := by
          dsimp only [R]; push_cast; ring
        rw [hexp] at h1
        have h2 := exp_neg_le_two_rpow_neg (x := ((i + 4 : ℕ) : ℝ)) (Nat.cast_nonneg _)
        have h3 : (2 : ℝ) ^ (-((i + 4 : ℕ) : ℝ)) ≤ (1 : ℝ) / 3 := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_eq_one_div,
            div_le_div_iff₀ (by positivity) (by norm_num)]
          have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (i + 4) := by
            have : 16 ≤ 2 ^ (i + 4) := by
              calc 16 = 2 ^ 4 := by decide
                _ ≤ 2 ^ (i + 4) := Nat.pow_le_pow_right (by decide) (by omega)
            exact_mod_cast this
          linarith only [h16]
        exact (h1.trans h2).trans h3
      -- Project `BitString P.randBits` onto coordinate `ixStar`.
      let RestC := ∀ ix : {ix : Fin n // ix ≠ ixStar}, Fin R → BitString T
      let splitC : BitString P.randBits ≃ (Fin R → BitString T) × RestC :=
        (fmaCoinsEquiv n R T).trans (piCoordSplit (fun _ : Fin n => Fin R → BitString T) ixStar)
      have hcard_all : 2 ^ P.randBits = Fintype.card (Fin R →
        BitString T) * Fintype.card RestC := by
        rw [← BitString.card, Fintype.card_congr splitC, Fintype.card_prod]
      have hacc_le : (Finset.univ.filter fun rRaw : BitString P.randBits =>
          (P.verifier πRaw rRaw).run p q = some w).card ≤ passRow.card * Fintype.card RestC := by
        rw [← Finset.card_univ (α := RestC), ← Finset.card_product]
        refine Finset.card_le_card_of_injOn (fun r => splitC r) (fun r hr => ?_)
          (fun _ _ _ _ h => splitC.injective h)
        have hrun := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
        rw [hP_run] at hrun
        have hall_ix : ∀ ix : Fin n,
            R < 2 * (Finset.univ.filter fun j : Fin R =>
              verBit p q ((BitString.equivFin i).symm ix) ((fmaProofEquiv n L πRaw).1 ix)
                ((fmaProofEquiv n L πRaw).2 ix) (fmaCoinsEquiv n R T r ix j) = true).card := by
          by_contra hnot_all
          simp [hnot_all] at hrun
        refine Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩)
        have hstar := hall_ix ixStar
        rw [hsym, hw_eq] at hstar
        exact hstar
      rw [hacc_eq]
      have hcardR : (2 : ℝ) ^ P.randBits =
          (Fintype.card (Fin R → BitString T) : ℝ) * (Fintype.card RestC : ℝ) := by
        exact_mod_cast hcard_all
      have haccR : ((Finset.univ.filter fun rRaw : BitString P.randBits =>
          (P.verifier πRaw rRaw).run p q = some w).card : ℝ) ≤
          (passRow.card : ℝ) * (Fintype.card RestC : ℝ) := by exact_mod_cast hacc_le
      have hRest_pos : (0 : ℝ) < (Fintype.card RestC : ℝ) := by exact_mod_cast Fintype.card_pos
      have hRow_pos : (0 : ℝ) < (Fintype.card (Fin R → BitString T) : ℝ) := by
        exact_mod_cast Fintype.card_pos
      calc ((Finset.univ.filter fun rRaw : BitString P.randBits =>
              (P.verifier πRaw rRaw).run p q = some w).card : ℝ) / (2 : ℝ) ^ P.randBits
          ≤ ((passRow.card : ℝ) * (Fintype.card RestC : ℝ)) /
              ((Fintype.card (Fin R → BitString T) : ℝ) * (Fintype.card RestC : ℝ)) := by
            rw [hcardR]
            exact div_le_div_of_nonneg_right haccR (mul_pos hRow_pos hRest_pos).le
        _ = (passRow.card : ℝ) / (Fintype.card (Fin R → BitString T) : ℝ) :=
            mul_div_mul_right _ _ hRest_pos.ne'
        _ ≤ (1 : ℝ) / 3 := hrow_prob
    · -- `w ≠ (fmaProofEquiv n L πRaw).1`: verifier NEVER outputs `some w`, so `acceptProb = 0`.
      rw [hacc_eq]
      have hempty : (Finset.univ.filter fun rRaw : BitString P.randBits =>
          (P.verifier πRaw rRaw).run p q = some w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro rRaw _ hrun
        rw [hP_run] at hrun
        dsimp only at hrun
        split_ifs at hrun with hall
        exact hw_eq (Option.some.inj hrun)
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      norm_num
  -- Step 2: Completeness: if `M` decides some truth table `f` on length `i` under `(p, q)`, then
  -- `P.SolvesAt`.
  have hP_complete : ∀ p q,
      (∃ f : BitString i → Bool,
        ∀ x : BitString i,
          M.DecidesAt (mleOracle (combineOracleHalves false (aliceOf p) (bobOf q)))
            (List.ofFn x) (f x)) →
      P.SolvesAt (xorMissingStringAux n m U V) p q := by
    rintro p q ⟨f, hf⟩
    let A := combineOracleHalves false (aliceOf p) (bobOf q)
    let w : BitString n := fun ix => f ((BitString.equivFin i).symm ix)
    -- `w` must be a valid solution to `XOR-Missing-String(n, m)` on `(p.1, q.1)` by robustness.
    have hw_rel : (xorMissingStringAux n m U V).rel p q w := by
      rw [xorMissingStringAux_rel_iff, xorMissingString_rel_iff]
      intro a b hab
      let C := xorNonSolCircuitBit i bitM a b
      have hC_size : oracleCircuitWireSize C ≤ h i := by
        dsimp only [C]; rw [wireSize_xorNonSolCircuitBit]; exact hcirc
      obtain ⟨x, hx⟩ := hrob.no_small_circuit hf C hC_size
      apply hx
      dsimp only [C]
      rw [eval_xorNonSolCircuitBit i bitM A p.1 q.1 (hslice p q) a b x]
      have h1 : xor (p.1 a (BitString.equivFin i x)) (q.1 b (BitString.equivFin i x)) =
          w (BitString.equivFin i x) := (congrFun hab (BitString.equivFin i x)).symm
      rw [h1]
      dsimp only [w]
      rw [(BitString.equivFin i).symm_apply_apply]
    -- Choose witnessing proofs `πs ix : BitString L` for each `ix : Fin n`.
    have hex_proof : ∀ ix : Fin n, ∃ π : BitString L,
        (2 : ℝ) / 3 ≤ ((Finset.univ.filter fun r : BitString T =>
          verBit p q ((BitString.equivFin i).symm ix) (w ix) π r = true).card : ℝ) /
          (2 : ℝ) ^ T := by
      intro ix
      have hdx := hf ((BitString.equivFin i).symm ix)
      rw [MAEMachine.decidesAt_iff] at hdx
      have hlenL : M.cπ * 2 ^ (M.dπ * (List.ofFn ((BitString.equivFin i).symm ix)).length) = L := by
        rw [List.length_ofFn]
      have hlenT : M.c * 2 ^ (M.d * (List.ofFn ((BitString.equivFin i).symm ix)).length) = T := by
        rw [List.length_ofFn]
      dsimp only at hdx
      generalize M.cπ * 2 ^ (M.dπ * (List.ofFn ((BitString.equivFin i).symm ix)).length) = L'
        at hlenL hdx
      generalize M.c * 2 ^ (M.d * (List.ofFn ((BitString.equivFin i).symm ix)).length) = T'
        at hlenT hdx
      subst hlenL hlenT
      cases hwx : w ix with
      | true =>
        have hfx : f ((BitString.equivFin i).symm ix) = true := hwx
        simp only [hfx, ↓reduceIte] at hdx
        obtain ⟨π, hπ⟩ := hdx.1
        rw [machineProb_eq_card_div] at hπ
        refine ⟨π, ?_⟩
        simpa only [verBit, A, L, T, hwx, ite_true] using hπ
      | false =>
        have hfx : f ((BitString.equivFin i).symm ix) = false := hwx
        simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hdx
        obtain ⟨π, hπ⟩ := hdx.1
        rw [machineProb_eq_card_div] at hπ
        refine ⟨π, ?_⟩
        simpa only [verBit, A, L, T, hwx, Bool.false_eq_true, ite_false] using hπ
    let πs : Fin n → BitString L := fun ix => (hex_proof ix).choose
    let πRaw : BitString (n + n * L) := (fmaProofEquiv n L).symm (w, πs)
    refine ⟨πRaw, w, hw_rel, ?_⟩
    -- Union bound over `ix : Fin n`: each coordinate fails majority with prob `≤ 2^{-(i+4)}`, total
    -- `≤ 1/16`.
    let failAt (ix : Fin n) : Finset (BitString P.randBits) :=
      Finset.univ.filter fun rRaw =>
        2 * (Finset.univ.filter fun j : Fin R =>
          verBit p q ((BitString.equivFin i).symm ix) (w ix) (πs ix)
            (fmaCoinsEquiv n R T rRaw ix j) = true).card ≤ R
    have hfailAt_prob : ∀ ix : Fin n,
        ((failAt ix).card : ℝ) / (2 : ℝ) ^ P.randBits ≤ (2 : ℝ) ^ (-((i + 4 : ℕ) : ℝ)) := by
      intro ix
      let badRow : Finset (Fin R → BitString T) :=
        Finset.univ.filter fun row =>
          2 * (Finset.univ.filter fun j : Fin R =>
            verBit p q ((BitString.equivFin i).symm ix) (w ix) (πs ix) (row j) = true).card ≤ R
      have hrow_prob : (badRow.card : ℝ) / (Fintype.card (Fin R → BitString T) : ℝ) ≤
          (2 : ℝ) ^ (-((i + 4 : ℕ) : ℝ)) := by
        have hmean_ge : (2 : ℝ) / 3 ≤
            ((Finset.univ.filter fun r : BitString T =>
              verBit p q ((BitString.equivFin i).symm ix) (w ix) (πs ix) r = true).card : ℝ) /
              (Fintype.card (BitString T) : ℝ) := by
          rw [BitString.card]; push_cast; exact (hex_proof ix).choose_spec
        have h1 := bool_hoeffding_lower
          (verBit p q ((BitString.equivFin i).symm ix) (w ix) (πs ix)) R
          (μ := (1 : ℝ) / 2) (δ := (1 : ℝ) / 6) badRow
          (by norm_num) hmean_ge (by norm_num) fun row hrow => by
            have hle := (Finset.mem_filter.mp hrow).2
            have hR : (2 : ℝ) * ((Finset.univ.filter fun j : Fin R =>
                verBit p q ((BitString.equivFin i).symm ix) (w ix) (πs ix)
                  (row j) = true).card : ℝ) ≤ (R : ℝ) := by exact_mod_cast hle
            linarith only [hR]
        have hexp : -2 * (R : ℝ) * ((1 : ℝ) / 6) ^ 2 = -((i + 4 : ℕ) : ℝ) := by
          dsimp only [R]; push_cast; ring
        rw [hexp] at h1
        exact h1.trans (exp_neg_le_two_rpow_neg (Nat.cast_nonneg _))
      let RestC := ∀ j : {j : Fin n // j ≠ ix}, Fin R → BitString T
      let splitC : BitString (n * R * T) ≃ (Fin R → BitString T) × RestC :=
        (fmaCoinsEquiv n R T).trans (piCoordSplit (fun _ : Fin n => Fin R → BitString T) ix)
      let splitCP : BitString P.randBits ≃ (Fin R → BitString T) × RestC := splitC
      have hcard_all : 2 ^ P.randBits = Fintype.card (Fin R →
        BitString T) * Fintype.card RestC := by
        rw [← BitString.card, Fintype.card_congr splitCP, Fintype.card_prod]
      have hcard_f : (failAt ix).card = badRow.card * Fintype.card RestC := by
        rw [← Finset.card_univ (α := RestC), ← Finset.card_product]
        refine Finset.card_bij (fun r _ => splitCP r)
          (s := failAt ix)
          (fun r hr => Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩,
              Finset.mem_univ _⟩)
          (fun _ _ _ _ h => splitCP.injective h)
          (fun z hz => ⟨splitCP.symm z, ?_, splitCP.apply_symm_apply z⟩)
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : fmaCoinsEquiv n R T (splitCP.symm z) ix = z.1 := by
          change fmaCoinsEquiv n R T (splitC.symm z) ix = z.1
          dsimp only [splitC]
          rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]
          simp [piCoordSplit]
        rw [h1]
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hz).1).2
      have hcardR : (2 : ℝ) ^ P.randBits =
          (Fintype.card (Fin R → BitString T) : ℝ) * (Fintype.card RestC : ℝ) := by
        exact_mod_cast hcard_all
      rw [hcard_f, Nat.cast_mul, hcardR]
      have hRest_pos : (0 : ℝ) < (Fintype.card RestC : ℝ) := by exact_mod_cast Fintype.card_pos
      rw [mul_div_mul_right _ _ hRest_pos.ne']
      exact hrow_prob
    let rejSet : Finset (BitString P.randBits) :=
      Finset.univ.filter fun rRaw => (P.verifier πRaw rRaw).run p q ≠ some w
    have hrej_sub : rejSet ⊆ (Finset.univ : Finset (Fin n)).biUnion failAt := by
      intro rRaw hr
      have hne := (Finset.mem_filter.mp hr).2
      rw [hP_run p q πRaw rRaw] at hne
      have heq_pw : fmaProofEquiv n L πRaw = (w, πs) := (fmaProofEquiv n L).apply_symm_apply _
      dsimp only at hne
      rw [heq_pw] at hne
      have hnot_all : ¬∀ ix : Fin n,
          R < 2 * (Finset.univ.filter fun j : Fin R =>
            verBit p q ((BitString.equivFin i).symm ix) (w ix) (πs ix)
              (fmaCoinsEquiv n R T rRaw ix j) = true).card := by
        intro hall
        simp [hall] at hne
      push Not at hnot_all
      obtain ⟨ix, hix⟩ := hnot_all
      exact Finset.mem_biUnion.mpr ⟨ix, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hix⟩⟩
    have hrej_prob : (rejSet.card : ℝ) / (2 : ℝ) ^ P.randBits ≤ (1 : ℝ) / 16 := by
      have hcard_le : (rejSet.card : ℝ) ≤ ∑ ix : Fin n, ((failAt ix).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hrej_sub).trans Finset.card_biUnion_le
      calc (rejSet.card : ℝ) / (2 : ℝ) ^ P.randBits
          ≤ (∑ ix : Fin n, ((failAt ix).card : ℝ)) / (2 : ℝ) ^ P.randBits :=
            div_le_div_of_nonneg_right hcard_le (by positivity)
        _ = ∑ ix : Fin n, ((failAt ix).card : ℝ) / (2 : ℝ) ^ P.randBits := Finset.sum_div _ _ _
        _ ≤ ∑ _ix : Fin n, (2 : ℝ) ^ (-((i + 4 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun ix _ => hfailAt_prob ix
        _ = (2 : ℝ) ^ i * (2 : ℝ) ^ (-((i + 4 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp only [n]; push_cast; rfl
        _ = (1 : ℝ) / 16 := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_add]
            have hne : (2 : ℝ) ^ i ≠ 0 := by positivity
            norm_num; field_simp
    have hacc_eq : P.acceptProb p q πRaw w =
        ((Finset.univ.filter fun rRaw : BitString P.randBits =>
          (P.verifier πRaw rRaw).run p q = some w).card : ℝ) / (2 : ℝ) ^ P.randBits :=
      P.acceptProb_eq_card_div p q πRaw w
    rw [hacc_eq]
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString P.randBits)))
      (p := fun rRaw => (P.verifier πRaw rRaw).run p q = some w)
    rw [Finset.card_univ, BitString.card] at hcomp
    have hcompR :
        ((Finset.univ.filter fun rRaw : BitString P.randBits =>
          (P.verifier πRaw rRaw).run p q = some w).card : ℝ) + (rejSet.card : ℝ) =
        (2 : ℝ) ^ P.randBits := by exact_mod_cast hcomp
    have hadd :
        ((Finset.univ.filter fun rRaw : BitString P.randBits =>
          (P.verifier πRaw rRaw).run p q = some w).card : ℝ) / (2 : ℝ) ^ P.randBits +
        (rejSet.card : ℝ) / (2 : ℝ) ^ P.randBits = 1 := by
      rw [← add_div, hcompR, div_self (by positivity)]
    linarith only [hadd, hrej_prob]
  -- Step 3: Apply generalized Lemma 8 to bound the number of solved pairs in `𝒜 × ℬ`.
  let Dom := (XorList n m × U) × (XorList n m × V)
  have hDom_card : Fintype.card Dom = 2 ^ (2 * n * m) * Fintype.card U * Fintype.card V := by
    dsimp only [Dom]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, XorList.card]
    have h1 : 2 ^ (n * m) * 2 ^ (n * m) = 2 ^ (2 * n * m) := by
      rw [← Nat.pow_add]; congr 1; ring
    calc 2 ^ (n * m) * Fintype.card U * (2 ^ (n * m) * Fintype.card V)
        = (2 ^ (n * m) * 2 ^ (n * m)) * Fintype.card U * Fintype.card V := by ring
      _ = 2 ^ (2 * n * m) * Fintype.card U * Fintype.card V := by rw [h1]
  have hL8 := lemma8_robust_fma_lower_bound_aux hn hm P hC_pos hP_rob
  let solvedAll : Finset Dom :=
    Finset.univ.filter fun pq => P.SolvesAt (xorMissingStringAux n m U V) pq.1 pq.2
  have hsolved_le_half : 2 * solvedAll.card ≤ 𝒜.card * ℬ.card := by
    have hexp_le :
        -(m : ℝ) / (36 * (P.complexity : ℝ)) + 3 * (n : ℝ) + (P.complexity : ℝ) + 5 ≤
          -((D + 1 : ℕ) : ℝ) := by
      have hC_posR : (0 : ℝ) < 36 * (P.complexity : ℝ) := by positivity
      have hbR : 36 * (P.complexity : ℝ) * ((D : ℝ) + 3 * (n : ℝ) + (P.complexity : ℝ) + 6) ≤
          (m : ℝ) := by exact_mod_cast hbudget
      have hdiv : (D : ℝ) + 3 * (n : ℝ) + (P.complexity : ℝ) + 6 ≤
          (m : ℝ) / (36 * (P.complexity : ℝ)) := by
        rw [le_div_iff₀ hC_posR]; linarith
      push_cast
      linarith [show -(m : ℝ) / (36 * (P.complexity : ℝ)) =
        -((m : ℝ) / (36 * (P.complexity : ℝ))) from neg_div _ _]
    have hrpow_le :
        (2 : ℝ) ^ (-(m : ℝ) / (36 * (P.complexity : ℝ)) + 3 * (n : ℝ) + (P.complexity : ℝ) + 5) ≤
          ((2 : ℝ) ^ (D + 1))⁻¹ := by
      calc _ ≤ (2 : ℝ) ^ (-((D + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = ((2 : ℝ) ^ (D + 1))⁻¹ := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hfrac : (solvedAll.card : ℝ) / (Fintype.card Dom : ℝ) ≤ ((2 : ℝ) ^ (D + 1))⁻¹ :=
      hL8.trans hrpow_le
    have hDom_posR : (0 : ℝ) < (Fintype.card Dom : ℝ) := by exact_mod_cast Fintype.card_pos
    have h1 : (2 : ℝ) ^ (D + 1) * (solvedAll.card : ℝ) ≤ (Fintype.card Dom : ℝ) := by
      rw [div_le_iff₀ hDom_posR, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hfrac
      linarith
    have h1_nat : 2 ^ (D + 1) * solvedAll.card ≤ Fintype.card Dom := by exact_mod_cast h1
    rw [hDom_card] at h1_nat
    have h2 : 2 ^ D * (2 * solvedAll.card) ≤ 2 ^ D * (𝒜.card * ℬ.card) := by
      calc 2 ^ D * (2 * solvedAll.card) = 2 ^ (D + 1) * solvedAll.card := by
            rw [Nat.pow_succ]; ring
        _ ≤ 2 ^ (2 * n * m) * Fintype.card U * Fintype.card V := h1_nat
        _ ≤ 2 ^ D * (𝒜.card * ℬ.card) := hdef
    exact Nat.le_of_mul_le_mul_left h2 (Nat.two_pow_pos D)
  -- Step 4: Exhaustive deterministic protocol `D_M` computing `V₀` and `V₁` on all `(x, π, r)`.
  let Triple := BitString i × BitString L × BitString T
  let eTriple : Fin (2 ^ i * 2 ^ L * 2 ^ T) ≃ Triple := by
    refine Fintype.equivOfCardEq ?_
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, BitString.card, BitString.card,
      BitString.card, mul_assoc]
  let D_M : Protocol (XorList n m × U) (XorList n m × V) (Fin (2 ^ i * 2 ^ L * 2 ^ T) →
    Bool × Bool) :=
    (Protocol.runAll
      (fun idx : Fin (2 ^ i * 2 ^ L * 2 ^ T) =>
        let tr := eTriple idx
        let inp := encPair encBits encBits (List.ofFn tr.1, List.ofFn tr.2.1)
        ((simMleProtocol M.V₀ T inp tr.2.2).map decodeBoolOut).bind fun b0 =>
          ((simMleProtocol M.V₁ T inp tr.2.2).map decodeBoolOut).map fun b1 => (b0, b1))
      id).comap aliceOf bobOf
  have hDM_depth : D_M.depth ≤ 2 ^ i * 2 ^ L * 2 ^ T * (4 * T ^ 2) := by
    rw [Protocol.depth_comap]
    refine Protocol.depth_runAll_le (d := 4 * T ^ 2) fun idx => ?_
    refine (Protocol.depth_bind_le (d := 2 * T ^ 2) fun _ => ?_).trans ?_
    · rw [Protocol.depth_map, Protocol.depth_map]; exact depth_simMleProtocol_le M.V₁ T _ _
    · rw [Protocol.depth_map]
      have h0 := depth_simMleProtocol_le M.V₀ T (encPair encBits encBits
        (List.ofFn (eTriple idx).1, List.ofFn (eTriple idx).2.1)) (eTriple idx).2.2
      omega
  -- Define predicate `KeepTable tbl` on the full verifier output table: `M` does NOT decide length
  -- `i`.
  let KeepTable (tbl : Fin (2 ^ i * 2 ^ L * 2 ^ T) → Bool × Bool) : Prop :=
    ¬∃ f : BitString i → Bool,
      ∀ x : BitString i,
        let prob0 (π : BitString L) : ℝ :=
          ((Finset.univ.filter fun r : BitString T => (tbl (eTriple.symm (x, π, r))).1 =
            true).card : ℝ) /
            (2 : ℝ) ^ T
        let prob1 (π : BitString L) : ℝ :=
          ((Finset.univ.filter fun r : BitString T => (tbl (eTriple.symm (x, π, r))).2 =
            true).card : ℝ) /
            (2 : ℝ) ^ T
        if f x then
          (∃ π : BitString L, (2 : ℝ) / 3 ≤ prob1 π) ∧ (∀ π : BitString L, prob0 π ≤ (1 : ℝ) / 3)
        else
          (∃ π : BitString L, (2 : ℝ) / 3 ≤ prob0 π) ∧ (∀ π : BitString L, prob1 π ≤ (1 : ℝ) / 3)
  have hDM_iff : ∀ p q,
      KeepTable (D_M.run p q) ↔
        ¬∃ f : BitString i → Bool,
          ∀ x : BitString i,
            M.DecidesAt (mleOracle (combineOracleHalves false (aliceOf p) (bobOf q)))
              (List.ofFn x) (f x) := by
    intro p q
    have hrun : ∀ x π r,
        D_M.run p q (eTriple.symm (x, π, r)) =
          (decodeBoolOut (runWithCoins M.V₀
              (mleOracle (combineOracleHalves false (aliceOf p) (bobOf q))) T
              (encPair encBits encBits (List.ofFn x, List.ofFn π)) r),
           decodeBoolOut (runWithCoins M.V₁
              (mleOracle (combineOracleHalves false (aliceOf p) (bobOf q))) T
              (encPair encBits encBits (List.ofFn x, List.ofFn π)) r)) := by
      intro x π r
      dsimp only [D_M]
      rw [Protocol.run_comap, Protocol.run_runAll]
      simp only [id_eq, Protocol.run_bind, Protocol.run_map, eTriple.apply_symm_apply]
      let A := combineOracleHalves false (aliceOf p) (bobOf q)
      have h0 : aliceOf p = oracleHalf A false :=
        (oracleHalf_combineOracleHalves_false false (aliceOf p) (bobOf q)).symm
      have h1 : bobOf q = oracleHalf A true :=
        (oracleHalf_combineOracleHalves_true false (aliceOf p) (bobOf q)).symm
      conv_lhs => rw [h0, h1, run_simMleProtocol, run_simMleProtocol]
    refine not_congr (exists_congr fun f => forall_congr' fun x => ?_)
    have hlenL : M.cπ * 2 ^ (M.dπ * (List.ofFn x).length) = L := by rw [List.length_ofFn]
    have hlenT : M.c * 2 ^ (M.d * (List.ofFn x).length) = T := by rw [List.length_ofFn]
    rw [MAEMachine.decidesAt_iff]
    dsimp only
    generalize M.cπ * 2 ^ (M.dπ * (List.ofFn x).length) = L' at hlenL ⊢
    generalize M.c * 2 ^ (M.d * (List.ofFn x).length) = T' at hlenT ⊢
    subst hlenL hlenT
    have hprob0 : ∀ π : BitString L,
        ((Finset.univ.filter fun r : BitString T =>
          (D_M.run p q (eTriple.symm (x, π, r))).1 = true).card : ℝ) / (2 : ℝ) ^ T =
        machineProb M.V₀ (mleOracle (combineOracleHalves false (aliceOf p) (bobOf q))) T
          (encPair encBits encBits (List.ofFn x, List.ofFn π))
          (fun w => decodeBoolOut w = true) := fun π => by
      rw [machineProb_eq_card_div]
      congr 1
      apply congrArg Nat.cast
      apply congrArg Finset.card
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrun]
    have hprob1 : ∀ π : BitString L,
        ((Finset.univ.filter fun r : BitString T =>
          (D_M.run p q (eTriple.symm (x, π, r))).2 = true).card : ℝ) / (2 : ℝ) ^ T =
        machineProb M.V₁ (mleOracle (combineOracleHalves false (aliceOf p) (bobOf q))) T
          (encPair encBits encBits (List.ofFn x, List.ofFn π))
          (fun w => decodeBoolOut w = true) := fun π => by
      rw [machineProb_eq_card_div]
      congr 1
      apply congrArg Nat.cast
      apply congrArg Finset.card
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrun]
    simp only [hprob0, hprob1]
  -- Every `(p, q) ∈ (𝒜 ×ˢ ℬ)` with `(p, q) ∉ solvedAll` satisfies `KeepTable (D_M.run p q)`.
  have hcover : 𝒜.card * ℬ.card - solvedAll.card ≤
      ((𝒜 ×ˢ ℬ).filter fun pq => KeepTable (D_M.run pq.1 pq.2)).card := by
    have hsub : (𝒜 ×ˢ ℬ) \ solvedAll ⊆ (𝒜 ×ˢ ℬ).filter fun pq => KeepTable (D_M.run pq.1 pq.2) := by
      intro pq hpq
      obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hpq
      rw [Finset.mem_filter]
      refine ⟨hmem, (hDM_iff pq.1 pq.2).mpr fun hdec => hnot ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_complete pq.1 pq.2 hdec⟩
    calc 𝒜.card * ℬ.card - solvedAll.card
        = (𝒜 ×ˢ ℬ).card - solvedAll.card := by rw [Finset.card_product]
      _ ≤ ((𝒜 ×ˢ ℬ) \ solvedAll).card := Finset.le_card_sdiff _ _
      _ ≤ ((𝒜 ×ˢ ℬ).filter fun pq => KeepTable (D_M.run pq.1 pq.2)).card :=
          Finset.card_le_card hsub
  have hAB_pos : 1 ≤ 𝒜.card * ℬ.card := by
    by_contra h0
    have hzero : 𝒜.card * ℬ.card = 0 := by omega
    rw [hzero, mul_zero] at hdef
    have hpos : 0 < 2 ^ (2 * n * m) * Fintype.card U * Fintype.card V :=
      Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) Fintype.card_pos) Fintype.card_pos
    dsimp only [n, m] at hpos
    omega
  have htarg_pos : 1 ≤ 𝒜.card * ℬ.card - solvedAll.card := by omega
  obtain ⟨𝒜', ℬ', tbl, hA', hB', hKeep, hcard', hconst'⟩ :=
    protocol_exists_large_leaf_rect D_M 𝒜 ℬ KeepTable (𝒜.card * ℬ.card - solvedAll.card)
      htarg_pos hcover
  refine ⟨𝒜', ℬ', hA', hB', ?_, ?_⟩
  · have h2le : 𝒜.card * ℬ.card ≤ 2 * (𝒜.card * ℬ.card - solvedAll.card) := by omega
    calc 2 ^ (2 * n * m) * Fintype.card U * Fintype.card V
        ≤ 2 ^ D * (𝒜.card * ℬ.card) := hdef
      _ ≤ 2 ^ D * (2 * (𝒜.card * ℬ.card - solvedAll.card)) := Nat.mul_le_mul_left _ h2le
      _ ≤ 2 ^ D * (2 * (2 ^ D_M.depth * (𝒜'.card * ℬ'.card))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hcard')
      _ ≤ 2 ^ D * (2 * (2 ^ (2 ^ i * 2 ^ L * 2 ^ T * (4 * T ^ 2)) * (𝒜'.card * ℬ'.card))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hDM_depth)))
      _ = 2 ^ (D + 2 ^ i * 2 ^ L * 2 ^ T * (4 * T ^ 2) + 1) * (𝒜'.card * ℬ'.card) := by
          rw [Nat.pow_succ, Nat.pow_add]
          ring
  · intro p hp q hq
    have hrun := hconst' p hp q hq
    exact (hDM_iff p q).mp (hrun ▸ hKeep)

end Papers.lipics_itcs_2026_37
