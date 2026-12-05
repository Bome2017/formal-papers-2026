module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzam Nosrati, Nicolás Borrajo, Antonio
   Fernández Anta, Vincenzo Mancuso, "Variational Approach for Uniform Quantum Permutation
   Generators", arXiv:2606.10230, https://arxiv.org/abs/2606.10230. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_10230/README.md.
-/

public import Papers.arxiv_2606_10230.BenesDefs
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Conjecture 2 (`n ≥ 8` Beneš Impossibility) and Conjecture 3 (`arXiv:2606.10230`)

Formalizes the non-uniformity theorem for recursive half-split Beneš quantum circuits of
Section 6 of Nosrati, Borrajo, Fernández Anta, and Mancuso,
*"Variational Approach for Uniform Quantum Permutation Generators"* (`arXiv:2606.10230`):

- `halfSplit_not_uniform`: for EVERY `m ≥ 3` (`n = 2m ≥ 6`), no input half-split layer,
  independent middle distributions `μA, μB` on `S_m`, and pair-preserving output distribution
  `μOut` can generate the uniform distribution over `S_{2m}` (proved via exact 1-element and
  2-element mod-`m` marginal identities forcing `m = 2`).
- `benesPow2_not_uniform` and `conjecture2_benes8_not_uniform` (`main.tex:358-364`):
  **unconditional proof of Conjecture 2** — for `n = 8` (and every `n = 2^k ≥ 8`), no choice of
  variational parameters for `benesCircuit k` induces the uniform distribution over `S_{2^k}`;
  consequently `benes8_projLoss_regularRep_pos` and `benes8_channelCost_pos` hold for all `θ`.
- `ControlledSwapLowerBoundConjecture` (`main.tex:366-368`): faithful `Prop` statement of the
  open Conjecture 3 on `Ω(n²)`-size and `Ω(n)`-depth lower bounds for arbitrary controlled-SWAP
  architectures.
- `witness_benes4_nondegenerate`: unconditional non-degenerate intended-domain witness on `n = 4`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_10230

open Finset Cslib.Quantum

/-! ### Permutation fiber cardinalities and half-split convolution marginals -/

/-- Cardinality of `{ π ∈ S_N | π(x) = y }` is `(N - 1)!`. -/
private theorem card_perm_apply_eq {N : ℕ} (x y : Fin N) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin N) => π x = y).card = Nat.factorial (N - 1) := by
  cases N with
  | zero => exact Fin.elim0 x
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have heq_card : ∀ z : Fin (k + 1),
        (Finset.univ.filter fun π : Equiv.Perm (Fin (k + 1)) => π x = z).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin (k + 1)) => π x = y).card := by
      intro z
      refine Finset.card_bij (fun π _ => Equiv.swap z y * π) ?_ ?_ ?_
      · intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        rw [Equiv.Perm.mul_apply, hπ, Equiv.swap_apply_left]
      · intro _ _ _ _ h; exact mul_left_cancel h
      · intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
        refine ⟨Equiv.swap z y * π, ?_, by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Equiv.Perm.mul_apply, hπ, Equiv.swap_apply_right]
    have hsum : ∑ z : Fin (k + 1),
        (Finset.univ.filter fun π : Equiv.Perm (Fin (k + 1)) => π x = z).card =
        Nat.factorial (k + 1) := by
      rw [← Finset.card_biUnion (by
        intro z₁ _ z₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro π _ h1 h2
        exact hne (h1.symm.trans h2))]
      have huniv : (Finset.univ.biUnion fun z : Fin (k + 1) =>
          Finset.univ.filter fun π : Equiv.Perm (Fin (k + 1)) => π x = z) = Finset.univ := by
        ext π; simp
      rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    simp_rw [heq_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    rw [Nat.factorial_succ] at hsum
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hsum

/-- Cardinality of `{ π ∈ S_N | π(x₁) = y₁ ∧ π(x₂) = y₂ }` for `x₁ ≠ x₂`, `y₁ ≠ y₂` is
`(N - 2)!`. -/
private theorem card_perm_apply_two_eq {N : ℕ} {x₁ x₂ y₁ y₂ : Fin N}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin N) => π x₁ = y₁ ∧ π x₂ = y₂).card =
      Nat.factorial (N - 2) := by
  cases N with
  | zero => exact Fin.elim0 x₁
  | succ k =>
    cases k with
    | zero => exact absurd (Fin.ext (by have := x₁.2; have := x₂.2; omega)) hx
    | succ r =>
      simp only [show r + 1 + 1 - 2 = r by omega]
      have heq_card : ∀ z : Fin (r + 2), z ≠ y₁ →
          (Finset.univ.filter fun π : Equiv.Perm (Fin (r + 2)) => π x₁ = y₁ ∧ π x₂ = z).card =
          (Finset.univ.filter fun π : Equiv.Perm (Fin (r + 2)) => π x₁ = y₁ ∧ π x₂ = y₂).card := by
        intro z hz
        refine Finset.card_bij (fun π _ => Equiv.swap z y₂ * π) ?_ ?_ ?_
        · intro π hπ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          refine ⟨?_, ?_⟩
          · rw [Equiv.Perm.mul_apply, hπ.1, Equiv.swap_apply_of_ne_of_ne hz.symm hy]
          · rw [Equiv.Perm.mul_apply, hπ.2, Equiv.swap_apply_left]
        · intro _ _ _ _ h; exact mul_left_cancel h
        · intro π hπ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
          refine ⟨Equiv.swap z y₂ * π, ?_, by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · rw [Equiv.Perm.mul_apply, hπ.1, Equiv.swap_apply_of_ne_of_ne hz.symm hy]
          · rw [Equiv.Perm.mul_apply, hπ.2, Equiv.swap_apply_right]
      have hsum : ∑ z ∈ Finset.univ.erase y₁,
          (Finset.univ.filter fun π : Equiv.Perm (Fin (r + 2)) => π x₁ = y₁ ∧ π x₂ = z).card =
          Nat.factorial (r + 1) := by
        rw [← Finset.card_biUnion (by
          intro z₁ _ z₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_filter]
          intro π _ h1 h2
          exact hne (h1.2.symm.trans h2.2))]
        have hbi : ((Finset.univ.erase y₁).biUnion fun z =>
            Finset.univ.filter fun π : Equiv.Perm (Fin (r + 2)) => π x₁ = y₁ ∧ π x₂ = z) =
            Finset.univ.filter fun π : Equiv.Perm (Fin (r + 2)) => π x₁ = y₁ := by
          ext π
          simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_filter, true_and]
          constructor
          · rintro ⟨_, _, h1, _⟩; exact h1
          · intro h1
            refine ⟨π x₂, fun h => hx (π.injective (h1.trans h.symm)), h1, rfl⟩
        rw [hbi, card_perm_apply_eq]
        rfl
      have hsum' : ∑ z ∈ Finset.univ.erase y₁,
          (Finset.univ.filter fun π : Equiv.Perm (Fin (r + 2)) =>
            π x₁ = y₁ ∧ π x₂ = z).card =
          (r + 1) *
            (Finset.univ.filter fun π : Equiv.Perm (Fin (r + 2)) =>
              π x₁ = y₁ ∧ π x₂ = y₂).card := by
        calc
          _ = ∑ _z ∈ Finset.univ.erase y₁,
              (Finset.univ.filter fun π : Equiv.Perm (Fin (r + 2)) =>
                π x₁ = y₁ ∧ π x₂ = y₂).card :=
            Finset.sum_congr rfl fun z hz => heq_card z (Finset.mem_erase.mp hz).1
          _ = (Finset.univ.erase y₁).card * _ := by rw [Finset.sum_const, smul_eq_mul]
          _ = (r + 1) * _ := by rw [Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]; rfl
      rw [hsum', Nat.factorial_succ] at hsum
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) hsum

/-- Exact evaluation of an event probability under a half-split Beneš convolution
`outAlg * (topAlg * botAlg) * inAlg`, where `outAlg` preserves residues mod `m`. -/
private theorem halfSplit_event_sum {m : ℕ}
    (p : Fin m → ℝ) (μA μB : Equiv.Perm (Fin m) → ℝ)
    (μOut : Equiv.Perm (Fin (2 * m)) → ℝ)
    (hOut_sum : ∑ τ : Equiv.Perm (Fin (2 * m)), μOut τ = 1)
    (hOut_pres : ∀ τ : Equiv.Perm (Fin (2 * m)), μOut τ ≠ 0 →
      ∀ x : Fin (2 * m), (τ x).1 % m = x.1 % m)
    (P : Equiv.Perm (Fin (2 * m)) → Prop) [DecidablePred P]
    (hP_out : ∀ τ σ : Equiv.Perm (Fin (2 * m)),
      (∀ x : Fin (2 * m), (τ x).1 % m = x.1 % m) → (P (τ * σ) ↔ P σ)) :
    let inAlg := gateListAlg (halfSplitLayer m)
      (fun k => p ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩)
    let topAlg := ∑ α : Equiv.Perm (Fin m), MonoidAlgebra.single (topEmbedPerm m α) (μA α)
    let botAlg := ∑ β : Equiv.Perm (Fin m), MonoidAlgebra.single (botEmbedPerm m β) (μB β)
    let outAlg := ∑ τ : Equiv.Perm (Fin (2 * m)), MonoidAlgebra.single τ (μOut τ)
    (∑ π ∈ Finset.univ.filter P, (outAlg * (topAlg * botAlg) * inAlg).coeff π) =
      ∑ b : Fin m → Bool, ∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
        if P (topEmbedPerm m α * botEmbedPerm m β *
          evalGateList (halfSplitLayer m)
            (fun k => b ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩)) then
          (∏ k : Fin m, if b k then p k else 1 - p k) * μA α * μB β
        else 0 := by
  intro inAlg topAlg botAlg outAlg
  have hin : inAlg = ∑ b : Fin m → Bool,
      MonoidAlgebra.single
        (evalGateList (halfSplitLayer m)
          (fun k => b ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩))
        (∏ k : Fin m, if b k then p k else 1 - p k) := by
    ext π
    rw [coeff_gateListAlg_eq_pcsPermProb, pcsPermProb_eq, coeff_finset_sum]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_filter]
    let eFin : Fin (halfSplitLayer m).length ≃ Fin m := finCongr (length_halfSplitLayer m)
    let eBool : (Fin (halfSplitLayer m).length → Bool) ≃ (Fin m → Bool) :=
      Equiv.arrowCongr eFin (Equiv.refl Bool)
    refine Fintype.sum_equiv eBool _ _ fun b => ?_
    have hev : evalGateList (halfSplitLayer m) b =
        evalGateList (halfSplitLayer m)
          (fun k => eBool b ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩) := by
      congr 1
    rw [hev]
    split_ifs
    · refine Fintype.prod_equiv eFin _ _ fun k => ?_
      have hk : (⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩ : Fin m) = eFin k :=
        Fin.ext rfl
      rw [hk]; simp [eBool]
    · rfl
  have hprod_exp : outAlg * (topAlg * botAlg) * inAlg =
      ∑ τ : Equiv.Perm (Fin (2 * m)), ∑ b : Fin m → Bool,
        ∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
          MonoidAlgebra.single
            (τ * (topEmbedPerm m α * botEmbedPerm m β *
              evalGateList (halfSplitLayer m)
                (fun k => b ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩)))
            (μOut τ * ((∏ k : Fin m, if b k then p k else 1 - p k) * μA α * μB β)) := by
    rw [hin]
    dsimp only [outAlg, topAlg, botAlg]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [MonoidAlgebra.single_mul_single, mul_assoc]
    congr 1; ring
  rw [hprod_exp]
  simp only [coeff_finset_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_comm]
  calc
    (∑ τ : Equiv.Perm (Fin (2 * m)), ∑ π ∈ Finset.univ.filter P,
        ∑ b : Fin m → Bool, ∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
          (if τ * (topEmbedPerm m α * botEmbedPerm m β *
            evalGateList (halfSplitLayer m)
              (fun k => b ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩)) = π
          then μOut τ * ((∏ k : Fin m, if b k then p k else 1 - p k) * μA α * μB β) else 0))
      = ∑ τ : Equiv.Perm (Fin (2 * m)),
          μOut τ * ∑ b : Fin m → Bool, ∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
            (if P (topEmbedPerm m α * botEmbedPerm m β *
              evalGateList (halfSplitLayer m)
                (fun k => b ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩))
            then (∏ k : Fin m, if b k then p k else 1 - p k) * μA α * μB β else 0) := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases hτ : μOut τ = 0
        · simp [hτ]
        · rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP_out τ _ (hOut_pres τ hτ)]
          split_ifs <;> ring
    _ = (∑ τ : Equiv.Perm (Fin (2 * m)), μOut τ) * _ := (Finset.sum_mul _ _ _).symm
    _ = _ := by rw [hOut_sum, one_mul]

/-! ### General Half-Split Beneš Non-Uniformity Theorem & Proof of Conjecture 2 (`n ≥ 8`) -/

/-- **General Half-Split Beneš Non-Uniformity Theorem**:
for EVERY `m ≥ 3` (`n = 2m ≥ 6`, in particular `n = 8, 16, 32, …`), NO choice of input
half-split probabilities `p : Fin m → ℝ`, independent middle distributions `μA, μB` on `S_m`,
and pair-preserving output distribution `μOut` can produce the uniform distribution on `S_{2m}`.
Proved via exact 1-element and 2-element mod-`m` marginal identities (`a_ij + b_ij = 2/m`,
`a_ij b_ij = 1/(m(2m-1))`, `p_i = 1/2`, and `a_{0,0} b_{1,0} + b_{0,0} a_{1,0} = 4/(m(2m-1))`). -/
theorem halfSplit_not_uniform {m : ℕ} (hm : 3 ≤ m)
    (p : Fin m → ℝ)
    (μA μB : Equiv.Perm (Fin m) → ℝ)
    (hA : ∑ α : Equiv.Perm (Fin m), μA α = 1)
    (hB : ∑ β : Equiv.Perm (Fin m), μB β = 1)
    (μOut : Equiv.Perm (Fin (2 * m)) → ℝ)
    (hOut_sum : ∑ τ : Equiv.Perm (Fin (2 * m)), μOut τ = 1)
    (hOut_pres : ∀ τ : Equiv.Perm (Fin (2 * m)), μOut τ ≠ 0 →
      ∀ x : Fin (2 * m), (τ x).1 % m = x.1 % m) :
    let inAlg := gateListAlg (halfSplitLayer m)
      (fun k => p ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩)
    let topAlg := ∑ α : Equiv.Perm (Fin m), MonoidAlgebra.single (topEmbedPerm m α) (μA α)
    let botAlg := ∑ β : Equiv.Perm (Fin m), MonoidAlgebra.single (botEmbedPerm m β) (μB β)
    let outAlg := ∑ τ : Equiv.Perm (Fin (2 * m)), MonoidAlgebra.single τ (μOut τ)
    outAlg * (topAlg * botAlg) * inAlg ≠ uniformPermAlg (2 * m) := by
  intro inAlg topAlg botAlg outAlg hunif
  dsimp only [inAlg, topAlg, botAlg, outAlg] at hunif
  let a : Fin m → Fin m → ℝ := fun i j =>
    ∑ α ∈ Finset.univ.filter (fun α : Equiv.Perm (Fin m) => α i = j), μA α
  let b : Fin m → Fin m → ℝ := fun i j =>
    ∑ β ∈ Finset.univ.filter (fun β : Equiv.Perm (Fin m) => β i = j), μB β
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h2m1 : (2 * (m : ℝ) - 1) ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hsum_bool_prod : ∀ (i : Fin m) (v : Bool),
      (∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool => f i = v),
        ∏ k : Fin m, if f k then p k else 1 - p k) =
      if v then p i else 1 - p i := by
    intro i v
    have hsplit : ∀ f : Fin m → Bool,
        (∏ k : Fin m, if f k then p k else 1 - p k) =
        (if f i then p i else 1 - p i) *
          ∏ k ∈ Finset.univ.erase i, if f k then p k else 1 - p k := fun f =>
      (Finset.mul_prod_erase Finset.univ (fun k => if f k then p k else 1 - p k)
        (Finset.mem_univ i)).symm
    let eSub : (Fin m → Bool) ≃ Bool × ({k : Fin m // k ≠ i} → Bool) :=
      { toFun := fun f => (f i, fun k => f k.1)
        invFun := fun q k => if hk : k = i then q.1 else q.2 ⟨k, hk⟩
        left_inv := fun f => by funext k; by_cases hk : k = i <;> simp [hk]
        right_inv := fun ⟨u, g⟩ => Prod.ext (by simp) (by funext ⟨k, hk⟩; simp [hk]) }
    rw [Finset.sum_filter]
    rw [Fintype.sum_equiv eSub _ (fun q : Bool × ({k : Fin m // k ≠ i} → Bool) =>
        if q.1 = v then (if q.1 then p i else 1 - p i) *
          ∏ k : {k : Fin m // k ≠ i}, if q.2 k then p k.1 else 1 - p k.1 else 0) (fun f => by
      simp only [eSub, Equiv.coe_fn_mk]
      by_cases hfv : f i = v
      · simp only [hfv, ↓reduceIte]
        rw [hsplit f, hfv]
        congr 1
        exact Finset.prod_subtype (Finset.univ.erase i) (p := fun k => k ≠ i)
          (by simp) (fun k => if f k then p k else 1 - p k)
      · simp only [hfv, ↓reduceIte])]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single v]
    · simp only [↓reduceIte]
      have hfac : (∑ g : {k : Fin m // k ≠ i} → Bool,
            (if v then p i else 1 - p i) * ∏ k, if g k then p k.1 else 1 - p k.1) =
          (if v then p i else 1 - p i) *
            ∑ g : {k : Fin m // k ≠ i} → Bool, ∏ k, if g k then p k.1 else 1 - p k.1 :=
        (Finset.mul_sum Finset.univ _ _).symm
      rw [hfac, ← Fintype.prod_sum (fun (k : {k : Fin m // k ≠ i}) (u : Bool) =>
        if u then p k.1 else 1 - p k.1)]
      have h1 : (∏ k : {k : Fin m // k ≠ i}, ∑ u : Bool, if u then p k.1 else 1 - p k.1) = 1 :=
        Finset.prod_eq_one fun k _ => by simp
      rw [h1, mul_one]
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_two_bool : ∀ (i₀ i₁ : Fin m) (hne : i₀ ≠ i₁) (v₀ v₁ : Bool),
      (∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool => f i₀ = v₀ ∧ f i₁ = v₁),
        ∏ k : Fin m, if f k then p k else 1 - p k) =
      (if v₀ then p i₀ else 1 - p i₀) * (if v₁ then p i₁ else 1 - p i₁) := by
    intro i₀ i₁ hne v₀ v₁
    let S : Finset (Fin m) := (Finset.univ.erase i₀).erase i₁
    let T := {k : Fin m // k ≠ i₀ ∧ k ≠ i₁}
    let eSub : (Fin m → Bool) ≃ Bool × Bool × (T → Bool) :=
      { toFun := fun f => (f i₀, f i₁, fun k => f k.1)
        invFun := fun q k => if h0 : k = i₀ then q.1 else if h1 : k = i₁ then q.2.1
          else q.2.2 ⟨k, h0, h1⟩
        left_inv := fun f => by
          funext k; by_cases h0 : k = i₀ <;> by_cases h1 : k = i₁ <;> simp [h0, h1, hne.symm]
        right_inv := fun ⟨u₀, u₁, g⟩ => by
          refine Prod.ext (by simp) (Prod.ext (by simp [hne.symm]) ?_)
          funext ⟨k, hk0, hk1⟩; simp [hk0, hk1] }
    rw [Finset.sum_filter]
    have hsplit : ∀ f : Fin m → Bool,
        (∏ k : Fin m, if f k then p k else 1 - p k) =
        (if f i₀ then p i₀ else 1 - p i₀) * (if f i₁ then p i₁ else 1 - p i₁) *
          ∏ k : T, if f k.1 then p k.1 else 1 - p k.1 := by
      intro f
      rw [← Finset.mul_prod_erase Finset.univ (fun k => if f k then p k else 1 - p k)
          (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun k => if f k then p k else 1 - p k)
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
        ← mul_assoc]
      congr 1
      exact Finset.prod_subtype S (p := fun k => k ≠ i₀ ∧ k ≠ i₁) (by simp [S, and_comm])
        (fun k => if f k then p k else 1 - p k)
    rw [Fintype.sum_equiv eSub _ (fun q : Bool × Bool × (T → Bool) =>
        if q.1 = v₀ ∧ q.2.1 = v₁ then
          (if q.1 then p i₀ else 1 - p i₀) * (if q.2.1 then p i₁ else 1 - p i₁) *
            ∏ k : T, if q.2.2 k then p k.1 else 1 - p k.1 else 0) (fun f => by
      simp only [eSub, Equiv.coe_fn_mk]
      by_cases hfv : f i₀ = v₀ ∧ f i₁ = v₁
      · simp only [hfv, and_self, ↓reduceIte]
        rw [hsplit f, hfv.1, hfv.2]
      · simp only [hfv, ↓reduceIte])]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single v₀]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single v₁]
      · simp only [and_self, ↓reduceIte]
        have hfac : (∑ g : T → Bool,
              ((if v₀ then p i₀ else 1 - p i₀) * (if v₁ then p i₁ else 1 - p i₁)) *
                ∏ k : T, if g k then p k.1 else 1 - p k.1) =
            ((if v₀ then p i₀ else 1 - p i₀) * (if v₁ then p i₁ else 1 - p i₁)) *
              ∑ g : T → Bool, ∏ k : T, if g k then p k.1 else 1 - p k.1 :=
          (Finset.mul_sum Finset.univ _ _).symm
        rw [hfac, ← Fintype.prod_sum (fun (k : T) (u : Bool) => if u then p k.1 else 1 - p k.1)]
        have h1 : (∏ k : T, ∑ u : Bool, if u then p k.1 else 1 - p k.1) = 1 :=
          Finset.prod_eq_one fun k _ => by simp
        rw [h1, mul_one]
      · intro u₁ _ hu₁; simp [hu₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u₀ _ hu₀
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [hu₀]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hres : ∀ (f : Fin m → Bool) (α β : Equiv.Perm (Fin m)) (i : Fin m),
      let σ := topEmbedPerm m α * botEmbedPerm m β *
        evalGateList (halfSplitLayer m)
          (fun k => f ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩)
      (σ ⟨i.1, by omega⟩).1 % m = (if f i then (β i).1 else (α i).1) ∧
      (σ ⟨i.1 + m, by omega⟩).1 % m = (if f i then (α i).1 else (β i).1) := by
    intro f α β i
    have hev := evalGateList_halfSplitLayer_apply
      (fun k => f ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩) i
    simp only [Equiv.Perm.mul_apply, hev.1, hev.2]
    have hαi := (α i).2; have hβi := (β i).2; have hi := i.2
    constructor <;> cases hfi : f i
    · simp [topEmbedPerm_apply, botEmbedPerm_apply, hi, show ¬ m ≤ i.1 by omega,
        Nat.mod_eq_of_lt hαi]
    · simp [topEmbedPerm_apply, botEmbedPerm_apply, show m ≤ i.1 + m by omega,
        show ¬ (β i).1 + m < m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hβi]
    · simp [topEmbedPerm_apply, botEmbedPerm_apply, show m ≤ i.1 + m by omega,
        show ¬ (β i).1 + m < m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hβi]
    · simp [topEmbedPerm_apply, botEmbedPerm_apply, hi, show ¬ m ≤ i.1 by omega,
        Nat.mod_eq_of_lt hαi]
  have hunif_single : ∀ (x : Fin (2 * m)) (j : Fin m),
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * m)) => (π x).1 % m = j.1),
        (uniformPermAlg (2 * m)).coeff π) = (m : ℝ)⁻¹ := by
    intro x j
    simp_rw [coeff_uniformPermAlg, Finset.sum_const, nsmul_eq_mul]
    let S := Finset.univ.filter fun π : Equiv.Perm (Fin (2 * m)) => (π x).1 % m = j.1
    let S₁ := Finset.univ.filter fun π : Equiv.Perm (Fin (2 * m)) => π x = ⟨j.1, by omega⟩
    let S₂ := Finset.univ.filter fun π : Equiv.Perm (Fin (2 * m)) => π x = ⟨j.1 + m, by omega⟩
    have hunion : S = S₁ ∪ S₂ := by
      ext π
      simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hπ := (π x).2; have hj := j.2
      constructor
      · intro hmod
        by_cases hlt : (π x).1 < m
        · left; apply Fin.ext; rw [Nat.mod_eq_of_lt hlt] at hmod; exact hmod
        · right; apply Fin.ext
          have hmod' : (π x).1 % m = (π x).1 - m := by
            have heq : (π x).1 = ((π x).1 - m) + m := by omega
            conv_lhs => rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          change (π x).1 = j.1 + m
          omega
      · rintro (h | h) <;> rw [h]
        · exact Nat.mod_eq_of_lt hj
        · simp [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_filter]
      intro π _ h1 h2
      have := congrArg Fin.val (h1.symm.trans h2); dsimp at this; omega
    have hcard : S.card = 2 * Nat.factorial (2 * m - 1) := by
      rw [hunion, Finset.card_union_of_disjoint hdisj, card_perm_apply_eq, card_perm_apply_eq]
      omega
    rw [hcard]
    have hfac : Nat.factorial (2 * m) = (2 * m) * Nat.factorial (2 * m - 1) := by
      have : 2 * m = (2 * m - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      rw [← this]
    rw [hfac, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hfne : (Nat.factorial (2 * m - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  have hunif_pair : ∀ {x₁ x₂ : Fin (2 * m)} (_ : x₁ ≠ x₂) (j : Fin m),
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * m)) =>
          (π x₁).1 % m = j.1 ∧ (π x₂).1 % m = j.1),
        (uniformPermAlg (2 * m)).coeff π) = ((m : ℝ) * (2 * (m : ℝ) - 1))⁻¹ := by
    intro x₁ x₂ hne j
    simp_rw [coeff_uniformPermAlg, Finset.sum_const, nsmul_eq_mul]
    let j₁ : Fin (2 * m) := ⟨j.1, by omega⟩
    let j₂ : Fin (2 * m) := ⟨j.1 + m, by omega⟩
    have hjne : j₁ ≠ j₂ := fun h => by
      have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
    let S := Finset.univ.filter fun π : Equiv.Perm (Fin (2 * m)) =>
      (π x₁).1 % m = j.1 ∧ (π x₂).1 % m = j.1
    let S₁ := Finset.univ.filter fun π : Equiv.Perm (Fin (2 * m)) => π x₁ = j₁ ∧ π x₂ = j₂
    let S₂ := Finset.univ.filter fun π : Equiv.Perm (Fin (2 * m)) => π x₁ = j₂ ∧ π x₂ = j₁
    have hunion : S = S₁ ∪ S₂ := by
      ext π
      simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 := (π x₁).2; have h2 := (π x₂).2; have hj := j.2
      constructor
      · rintro ⟨hm1, hm2⟩
        have hopt : ∀ x : Fin (2 * m), (π x).1 % m = j.1 → π x = j₁ ∨ π x = j₂ := by
          intro x hmx
          have hx := (π x).2
          by_cases hlt : (π x).1 < m
          · left; apply Fin.ext; dsimp [j₁]; rw [Nat.mod_eq_of_lt hlt] at hmx; exact hmx
          · right; apply Fin.ext; dsimp [j₂]
            have hmod' : (π x).1 % m = (π x).1 - m := by
              have heq : (π x).1 = ((π x).1 - m) + m := by omega
              conv_lhs => rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
        rcases hopt x₁ hm1 with ha | ha <;> rcases hopt x₂ hm2 with hb | hb
        · exact absurd (π.injective (ha.trans hb.symm)) hne
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact absurd (π.injective (ha.trans hb.symm)) hne
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> rw [ha, hb]
        · exact ⟨Nat.mod_eq_of_lt hj, by simp [j₂, Nat.add_mod_right, Nat.mod_eq_of_lt hj]⟩
        · exact ⟨by simp [j₂, Nat.add_mod_right, Nat.mod_eq_of_lt hj], Nat.mod_eq_of_lt hj⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_filter]
      intro π _ h1 h2
      exact hjne (h1.1.symm.trans h2.1)
    have hcard : S.card = 2 * Nat.factorial (2 * m - 2) := by
      rw [hunion, Finset.card_union_of_disjoint hdisj, card_perm_apply_two_eq hne hjne,
        card_perm_apply_two_eq hne hjne.symm]
      omega
    rw [hcard]
    have hfac : Nat.factorial (2 * m) = (2 * m) * (2 * m - 1) * Nat.factorial (2 * m - 2) := by
      have h1 : 2 * m = (2 * m - 1) + 1 := by omega
      have h2 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
      conv_lhs => arg 2; rw [h2, Nat.factorial_succ, ← h2]
      ring
    rw [hfac]
    have hcast_sub : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hcast_sub]
    have hfne : (Nat.factorial (2 * m - 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  have hmarginals : ∀ i j : Fin m,
      a i j + b i j = 2 / (m : ℝ) ∧
      a i j * b i j = ((m : ℝ) * (2 * (m : ℝ) - 1))⁻¹ ∧
      p i = 1 / 2 := by
    intro i j
    have hev1 : (1 - p i) * a i j + p i * b i j = (m : ℝ)⁻¹ := by
      have h := halfSplit_event_sum p μA μB μOut hOut_sum hOut_pres
        (fun π => (π ⟨i.1, by omega⟩).1 % m = j.1)
        (fun τ σ hτ => by simp only [Equiv.Perm.mul_apply, hτ])
      dsimp only at h
      rw [hunif, hunif_single] at h
      symm
      rw [h]
      have hbody : ∀ f : Fin m → Bool,
          (∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
            if (if f i then (β i).1 else (α i).1) = j.1 then
              (∏ k : Fin m, if f k then p k else 1 - p k) * μA α * μB β
            else 0) =
          (∏ k : Fin m, if f k then p k else 1 - p k) * (if f i then b i j else a i j) := by
        intro f
        cases hfi : f i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          calc
            (∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
                if (α i).1 = j.1 then
                  (∏ k : Fin m, if f k then p k else 1 - p k) * μA α * μB β else 0)
              = ∑ α : Equiv.Perm (Fin m),
                  (if α i = j then (∏ k : Fin m, if f k then p k else 1 - p k) * μA α else 0) *
                    (∑ β : Equiv.Perm (Fin m), μB β) := by
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun β _ => ?_
                by_cases hα : α i = j
                · simp [hα]
                · have hαv : (α i).1 ≠ j.1 := fun hv => hα (Fin.ext hv)
                  simp [hα, hαv]
            _ = (∏ k : Fin m, if f k then p k else 1 - p k) * a i j := by
                rw [hB]
                simp only [mul_one, a, Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        · simp only [↓reduceIte]
          calc
            (∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
                if (β i).1 = j.1 then
                  (∏ k : Fin m, if f k then p k else 1 - p k) * μA α * μB β else 0)
              = (∑ α : Equiv.Perm (Fin m), μA α) *
                  ∑ β : Equiv.Perm (Fin m),
                    if β i = j then (∏ k : Fin m, if f k then p k else 1 - p k) * μB β else 0 := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun β _ => ?_
                by_cases hβ : β i = j
                · simp [hβ]; ring
                · have hβv : (β i).1 ≠ j.1 := fun hv => hβ (Fin.ext hv)
                  simp [hβ, hβv]
            _ = (∏ k : Fin m, if f k then p k else 1 - p k) * b i j := by
                rw [hA, one_mul]
                simp only [b, Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      have hrw : ∀ f : Fin m → Bool,
          (∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
            if ((topEmbedPerm m α * botEmbedPerm m β *
              evalGateList (halfSplitLayer m)
                (fun k => f ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩))
                ⟨i.1, by omega⟩).1 % m = j.1 then
              (∏ k : Fin m, if f k then p k else 1 - p k) * μA α * μB β else 0) =
          (∏ k : Fin m, if f k then p k else 1 - p k) * (if f i then b i j else a i j) := by
        intro f
        simpa only [(hres f _ _ i).1] using hbody f
      simp_rw [hrw]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : Fin m → Bool => f i = true)]
      have ht : (∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool => f i = true),
          (∏ k : Fin m, if f k then p k else 1 - p k) * (if f i then b i j else a i j)) =
          p i * b i j := by
        calc
          _ = (∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool => f i = true),
                ∏ k : Fin m, if f k then p k else 1 - p k) * b i j := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun f hf => ?_
              simp [(Finset.mem_filter.mp hf).2]
          _ = p i * b i j := by rw [hsum_bool_prod i true]; simp
      have hf : (∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool => ¬ f i = true),
          (∏ k : Fin m, if f k then p k else 1 - p k) * (if f i then b i j else a i j)) =
          (1 - p i) * a i j := by
        have hfilt : Finset.univ.filter (fun f : Fin m → Bool => ¬ f i = true) =
            Finset.univ.filter (fun f : Fin m → Bool => f i = false) := by
          ext f; simp
        rw [hfilt]
        calc
          _ = (∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool => f i = false),
                ∏ k : Fin m, if f k then p k else 1 - p k) * a i j := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun f hf => ?_
              simp [(Finset.mem_filter.mp hf).2]
          _ = (1 - p i) * a i j := by rw [hsum_bool_prod i false]; simp
      rw [ht, hf, add_comm]
    have hev2 : p i * a i j + (1 - p i) * b i j = (m : ℝ)⁻¹ := by
      have h := halfSplit_event_sum p μA μB μOut hOut_sum hOut_pres
        (fun π => (π ⟨i.1 + m, by omega⟩).1 % m = j.1)
        (fun τ σ hτ => by simp only [Equiv.Perm.mul_apply, hτ])
      dsimp only at h
      rw [hunif, hunif_single] at h
      symm
      rw [h]
      have hbody : ∀ f : Fin m → Bool,
          (∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
            if (if f i then (α i).1 else (β i).1) = j.1 then
              (∏ k : Fin m, if f k then p k else 1 - p k) * μA α * μB β
            else 0) =
          (∏ k : Fin m, if f k then p k else 1 - p k) * (if f i then a i j else b i j) := by
        intro f
        cases hfi : f i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          calc
            (∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
                if (β i).1 = j.1 then
                  (∏ k : Fin m, if f k then p k else 1 - p k) * μA α * μB β else 0)
              = (∑ α : Equiv.Perm (Fin m), μA α) *
                  ∑ β : Equiv.Perm (Fin m),
                    if β i = j then (∏ k : Fin m, if f k then p k else 1 - p k) * μB β else 0 := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun β _ => ?_
                by_cases hβ : β i = j
                · simp [hβ]; ring
                · have hβv : (β i).1 ≠ j.1 := fun hv => hβ (Fin.ext hv)
                  simp [hβ, hβv]
            _ = (∏ k : Fin m, if f k then p k else 1 - p k) * b i j := by
                rw [hA, one_mul]
                simp only [b, Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        · simp only [↓reduceIte]
          calc
            (∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
                if (α i).1 = j.1 then
                  (∏ k : Fin m, if f k then p k else 1 - p k) * μA α * μB β else 0)
              = ∑ α : Equiv.Perm (Fin m),
                  (if α i = j then (∏ k : Fin m, if f k then p k else 1 - p k) * μA α else 0) *
                    (∑ β : Equiv.Perm (Fin m), μB β) := by
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun β _ => ?_
                by_cases hα : α i = j
                · simp [hα]
                · have hαv : (α i).1 ≠ j.1 := fun hv => hα (Fin.ext hv)
                  simp [hα, hαv]
            _ = (∏ k : Fin m, if f k then p k else 1 - p k) * a i j := by
                rw [hB]
                simp only [mul_one, a, Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      have hrw : ∀ f : Fin m → Bool,
          (∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
            if ((topEmbedPerm m α * botEmbedPerm m β *
              evalGateList (halfSplitLayer m)
                (fun k => f ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩))
                ⟨i.1 + m, by omega⟩).1 % m = j.1 then
              (∏ k : Fin m, if f k then p k else 1 - p k) * μA α * μB β else 0) =
          (∏ k : Fin m, if f k then p k else 1 - p k) * (if f i then a i j else b i j) := by
        intro f
        simpa only [(hres f _ _ i).2] using hbody f
      simp_rw [hrw]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : Fin m → Bool => f i = true)]
      have ht : (∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool => f i = true),
          (∏ k : Fin m, if f k then p k else 1 - p k) * (if f i then a i j else b i j)) =
          p i * a i j := by
        calc
          _ = (∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool => f i = true),
                ∏ k : Fin m, if f k then p k else 1 - p k) * a i j := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun f hf => ?_
              simp [(Finset.mem_filter.mp hf).2]
          _ = p i * a i j := by rw [hsum_bool_prod i true]; simp
      have hf : (∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool => ¬ f i = true),
          (∏ k : Fin m, if f k then p k else 1 - p k) * (if f i then a i j else b i j)) =
          (1 - p i) * b i j := by
        have hfilt : Finset.univ.filter (fun f : Fin m → Bool => ¬ f i = true) =
            Finset.univ.filter (fun f : Fin m → Bool => f i = false) := by
          ext f; simp
        rw [hfilt]
        calc
          _ = (∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool => f i = false),
                ∏ k : Fin m, if f k then p k else 1 - p k) * b i j := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun f hf => ?_
              simp [(Finset.mem_filter.mp hf).2]
          _ = (1 - p i) * b i j := by rw [hsum_bool_prod i false]; simp
      rw [ht, hf]
    have hev3 : a i j * b i j = ((m : ℝ) * (2 * (m : ℝ) - 1))⁻¹ := by
      have hne_pair : (⟨i.1, by omega⟩ : Fin (2 * m)) ≠ ⟨i.1 + m, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have h := halfSplit_event_sum p μA μB μOut hOut_sum hOut_pres
        (fun π => (π ⟨i.1, by omega⟩).1 % m = j.1 ∧ (π ⟨i.1 + m, by omega⟩).1 % m = j.1)
        (fun τ σ hτ => by simp only [Equiv.Perm.mul_apply, hτ])
      dsimp only at h
      rw [hunif, hunif_pair hne_pair j] at h
      symm
      rw [h]
      have hbody : ∀ f : Fin m → Bool,
          (∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
            if ((topEmbedPerm m α * botEmbedPerm m β *
              evalGateList (halfSplitLayer m)
                (fun k => f ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩))
                ⟨i.1, by omega⟩).1 % m = j.1 ∧
              ((topEmbedPerm m α * botEmbedPerm m β *
                evalGateList (halfSplitLayer m)
                  (fun k => f ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩))
                ⟨i.1 + m, by omega⟩).1 % m = j.1 then
              (∏ k : Fin m, if f k then p k else 1 - p k) * μA α * μB β else 0) =
          (∏ k : Fin m, if f k then p k else 1 - p k) * (a i j * b i j) := by
        intro f
        have hcond : ∀ α β : Equiv.Perm (Fin m),
            (((if f i then (β i).1 else (α i).1) = j.1 ∧
              (if f i then (α i).1 else (β i).1) = j.1) ↔
            (α i = j ∧ β i = j)) := by
          intro α β
          cases f i <;> simp [Fin.ext_iff, and_comm]
        have hrw : ∀ α β : Equiv.Perm (Fin m),
            (if ((topEmbedPerm m α * botEmbedPerm m β *
              evalGateList (halfSplitLayer m)
                (fun k => f ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩))
                ⟨i.1, by omega⟩).1 % m = j.1 ∧
              ((topEmbedPerm m α * botEmbedPerm m β *
                evalGateList (halfSplitLayer m)
                  (fun k => f ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩))
                ⟨i.1 + m, by omega⟩).1 % m = j.1 then
              (∏ k : Fin m, if f k then p k else 1 - p k) * μA α * μB β else 0) =
            (∏ k : Fin m, if f k then p k else 1 - p k) *
              ((if α i = j then μA α else 0) * (if β i = j then μB β else 0)) := by
          intro α β
          rw [(hres f α β i).1, (hres f α β i).2]
          by_cases hαβ : α i = j ∧ β i = j
          · have ht' := (hcond α β).mpr hαβ
            rw [ite_eq_left ht', ite_eq_left hαβ.1, ite_eq_left hαβ.2]
            ring
          · have hf' := mt (hcond α β).mp hαβ
            simp only [hf', ↓reduceIte]
            by_cases hα : α i = j
            · have hβ : β i ≠ j := fun hb => hαβ ⟨hα, hb⟩
              simp [hα, hβ]
            · simp [hα]
        simp_rw [hrw, ← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        simp only [a, b, Finset.sum_filter]
      simp_rw [hbody, ← Finset.sum_mul]
      have htot : (∑ f : Fin m → Bool, ∏ k : Fin m, if f k then p k else 1 - p k) = 1 := by
        rw [← Fintype.prod_sum (fun k (u : Bool) => if u then p k else 1 - p k)]
        exact Finset.prod_eq_one fun k _ => by simp
      rw [htot, one_mul]
    have hsum : a i j + b i j = 2 / (m : ℝ) := by
      have : ((1 - p i) * a i j + p i * b i j) + (p i * a i j + (1 - p i) * b i j) =
          (m : ℝ)⁻¹ + (m : ℝ)⁻¹ := by rw [hev1, hev2]
      linarith [show (m : ℝ)⁻¹ + (m : ℝ)⁻¹ = 2 / (m : ℝ) by ring]
    have hdiff_ne : a i j - b i j ≠ 0 := by
      intro hzero
      have hsq : (a i j - b i j) ^ 2 = (a i j + b i j) ^ 2 - 4 * (a i j * b i j) := by ring
      rw [hzero, zero_pow two_ne_zero, hsum, hev3] at hsq
      have hgt : (0 : ℝ) < (2 / (m : ℝ)) ^ 2 - 4 * ((m : ℝ) * (2 * (m : ℝ) - 1))⁻¹ := by
        have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
        have hpos : 0 < (m : ℝ) ^ 2 * (2 * (m : ℝ) - 1) :=
          mul_pos (by positivity) (by linarith)
        have hident : (2 / (m : ℝ)) ^ 2 - 4 * ((m : ℝ) * (2 * (m : ℝ) - 1))⁻¹ =
            4 * ((m : ℝ) - 1) / ((m : ℝ) ^ 2 * (2 * (m : ℝ) - 1)) := by
          field_simp; ring
        rw [hident]
        exact div_pos (by linarith) hpos
      linarith
    have hp_half : p i = 1 / 2 := by
      have hlin : (1 - 2 * p i) * (a i j - b i j) = 0 := by
        have h1 : 2 * ((1 - p i) * a i j + p i * b i j) = 2 / (m : ℝ) := by
          rw [hev1]; ring
        linarith
      rcases mul_eq_zero.mp hlin with h1 | h2
      · linarith
      · exact absurd h2 hdiff_ne
    exact ⟨hsum, hev3, hp_half⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h => by
    have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hne_in : (⟨i₀.1, by omega⟩ : Fin (2 * m)) ≠ ⟨i₁.1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hm00 := hmarginals i₀ i₀
  have hm10 := hmarginals i₁ i₀
  have hev4 : (1 / 4 : ℝ) * (a i₀ i₀ * b i₁ i₀ + b i₀ i₀ * a i₁ i₀) =
      ((m : ℝ) * (2 * (m : ℝ) - 1))⁻¹ := by
    have h := halfSplit_event_sum p μA μB μOut hOut_sum hOut_pres
      (fun π => (π ⟨i₀.1, by omega⟩).1 % m = i₀.1 ∧ (π ⟨i₁.1, by omega⟩).1 % m = i₀.1)
      (fun τ σ hτ => by simp only [Equiv.Perm.mul_apply, hτ])
    dsimp only at h
    rw [hunif, hunif_pair hne_in i₀] at h
    symm
    rw [h]
    have hbody : ∀ f : Fin m → Bool,
        (∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
          if ((topEmbedPerm m α * botEmbedPerm m β *
            evalGateList (halfSplitLayer m)
              (fun k => f ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩))
              ⟨i₀.1, by omega⟩).1 % m = i₀.1 ∧
            ((topEmbedPerm m α * botEmbedPerm m β *
              evalGateList (halfSplitLayer m)
                (fun k => f ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩))
              ⟨i₁.1, by omega⟩).1 % m = i₀.1 then
            (∏ k : Fin m, if f k then p k else 1 - p k) * μA α * μB β else 0) =
        (∏ k : Fin m, if f k then p k else 1 - p k) *
          (if f i₀ = false ∧ f i₁ = true then a i₀ i₀ * b i₁ i₀
           else if f i₀ = true ∧ f i₁ = false then b i₀ i₀ * a i₁ i₀
           else 0) := by
      intro f
      cases hf0 : f i₀ <;> cases hf1 : f i₁
      · simp only [Bool.false_eq_true, and_false, and_true, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
        rw [(hres f α β i₀).1, (hres f α β i₁).1, hf0, hf1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with hcond
        · exfalso
          exact hi01 (α.injective (Fin.ext (hcond.1.trans hcond.2.symm)))
        · rfl
      · simp only [and_self, ↓reduceIte]
        have hrw : ∀ α β : Equiv.Perm (Fin m),
            (if ((topEmbedPerm m α * botEmbedPerm m β *
              evalGateList (halfSplitLayer m)
                (fun k => f ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩))
                ⟨i₀.1, by omega⟩).1 % m = i₀.1 ∧
              ((topEmbedPerm m α * botEmbedPerm m β *
                evalGateList (halfSplitLayer m)
                  (fun k => f ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩))
                ⟨i₁.1, by omega⟩).1 % m = i₀.1 then
              (∏ k : Fin m, if f k then p k else 1 - p k) * μA α * μB β else 0) =
            (∏ k : Fin m, if f k then p k else 1 - p k) *
              ((if α i₀ = i₀ then μA α else 0) * (if β i₁ = i₀ then μB β else 0)) := by
          intro α β
          rw [(hres f α β i₀).1, (hres f α β i₁).1, hf0, hf1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hα : α i₀ = i₀ <;> by_cases hβ : β i₁ = i₀
          · simp [hα, hβ]; ring
          · have hβv : (β i₁).1 ≠ i₀.1 := fun hv => hβ (Fin.ext hv)
            simp [hα, hβ, hβv]
          · have hαv : (α i₀).1 ≠ i₀.1 := fun hv => hα (Fin.ext hv)
            simp [hα, hαv]
          · have hαv : (α i₀).1 ≠ i₀.1 := fun hv => hα (Fin.ext hv)
            simp [hα, hαv]
        simp_rw [hrw, ← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        simp only [a, b, Finset.sum_filter]
      · simp only [Bool.true_eq_false, false_and, and_self, ↓reduceIte]
        have hrw : ∀ α β : Equiv.Perm (Fin m),
            (if ((topEmbedPerm m α * botEmbedPerm m β *
              evalGateList (halfSplitLayer m)
                (fun k => f ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩))
                ⟨i₀.1, by omega⟩).1 % m = i₀.1 ∧
              ((topEmbedPerm m α * botEmbedPerm m β *
                evalGateList (halfSplitLayer m)
                  (fun k => f ⟨k.1, lt_of_lt_of_eq k.2 (length_halfSplitLayer m)⟩))
                ⟨i₁.1, by omega⟩).1 % m = i₀.1 then
              (∏ k : Fin m, if f k then p k else 1 - p k) * μA α * μB β else 0) =
            (∏ k : Fin m, if f k then p k else 1 - p k) *
              ((if α i₁ = i₀ then μA α else 0) * (if β i₀ = i₀ then μB β else 0)) := by
          intro α β
          rw [(hres f α β i₀).1, (hres f α β i₁).1, hf0, hf1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hα : α i₁ = i₀ <;> by_cases hβ : β i₀ = i₀
          · simp [hα, hβ]; ring
          · have hβv : (β i₀).1 ≠ i₀.1 := fun hv => hβ (Fin.ext hv)
            simp [hα, hβ, hβv]
          · have hαv : (α i₁).1 ≠ i₀.1 := fun hv => hα (Fin.ext hv)
            simp [hα, hαv]
          · have hαv : (α i₁).1 ≠ i₀.1 := fun hv => hα (Fin.ext hv)
            simp [hα, hαv]
        simp_rw [hrw, ← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        simp only [a, b, Finset.sum_filter, mul_comm]
      · simp only [Bool.true_eq_false, false_and, and_false, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
        rw [(hres f α β i₀).1, (hres f α β i₁).1, hf0, hf1]
        simp only [↓reduceIte]
        split_ifs with hcond
        · exfalso
          exact hi01 (β.injective (Fin.ext (hcond.1.trans hcond.2.symm)))
        · rfl
    simp_rw [hbody]
    have hsplit_sum : (∑ f : Fin m → Bool,
        (∏ k : Fin m, if f k then p k else 1 - p k) *
          (if f i₀ = false ∧ f i₁ = true then a i₀ i₀ * b i₁ i₀
           else if f i₀ = true ∧ f i₁ = false then b i₀ i₀ * a i₁ i₀
           else 0)) =
        (∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool => f i₀ = false ∧ f i₁ = true),
          ∏ k : Fin m, if f k then p k else 1 - p k) * (a i₀ i₀ * b i₁ i₀) +
        (∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool => f i₀ = true ∧ f i₁ = false),
          ∏ k : Fin m, if f k then p k else 1 - p k) * (b i₀ i₀ * a i₁ i₀) := by
      have h1 : (∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool => f i₀ = false ∧ f i₁ = true),
          ∏ k : Fin m, if f k then p k else 1 - p k) * (a i₀ i₀ * b i₁ i₀) =
          ∑ f : Fin m → Bool, if f i₀ = false ∧ f i₁ = true then
            (∏ k : Fin m, if f k then p k else 1 - p k) * (a i₀ i₀ * b i₁ i₀) else 0 := by
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
      have h2 : (∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool => f i₀ = true ∧ f i₁ = false),
          ∏ k : Fin m, if f k then p k else 1 - p k) * (b i₀ i₀ * a i₁ i₀) =
          ∑ f : Fin m → Bool, if f i₀ = true ∧ f i₁ = false then
            (∏ k : Fin m, if f k then p k else 1 - p k) * (b i₀ i₀ * a i₁ i₀) else 0 := by
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      cases f i₀ <;> cases f i₁ <;> simp
    rw [hsplit_sum, hsum_two_bool i₀ i₁ hi01 false true, hsum_two_bool i₀ i₁ hi01 true false,
      hm00.2.2, hm10.2.2]
    norm_num
    ring
  have hroots : (a i₀ i₀ - a i₁ i₀) * (a i₀ i₀ - b i₁ i₀) = 0 := by
    have h1 := hm00.1; have h2 := hm00.2.1; have h3 := hm10.1; have h4 := hm10.2.1
    calc
      (a i₀ i₀ - a i₁ i₀) * (a i₀ i₀ - b i₁ i₀)
        = a i₀ i₀ ^ 2 - (a i₁ i₀ + b i₁ i₀) * a i₀ i₀ + a i₁ i₀ * b i₁ i₀ := by ring
      _ = a i₀ i₀ ^ 2 - (a i₀ i₀ + b i₀ i₀) * a i₀ i₀ + a i₀ i₀ * b i₀ i₀ := by
          rw [h3, ← h1, h4, ← h2]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hroots with hEq1 | hEq2
  · have ha_eq : a i₀ i₀ = a i₁ i₀ := sub_eq_zero.mp hEq1
    have hb_eq : b i₀ i₀ = b i₁ i₀ := by linarith [hm00.1, hm10.1]
    rw [← ha_eq, ← hb_eq] at hev4
    have hprod := hm00.2.1
    have hpos : (0 : ℝ) < ((m : ℝ) * (2 * (m : ℝ) - 1))⁻¹ := by
      have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
      exact inv_pos.mpr (mul_pos (by linarith) (by linarith))
    linarith
  · have hab_eq : a i₀ i₀ = b i₁ i₀ := sub_eq_zero.mp hEq2
    have hba_eq : b i₀ i₀ = a i₁ i₀ := by linarith [hm00.1, hm10.1]
    rw [← hab_eq, ← hba_eq] at hev4
    have hsq : a i₀ i₀ ^ 2 + b i₀ i₀ ^ 2 = (a i₀ i₀ + b i₀ i₀) ^ 2 - 2 * (a i₀ i₀ * b i₀ i₀) := by
      ring
    have hcomb : (a i₀ i₀ + b i₀ i₀) ^ 2 - 2 * (a i₀ i₀ * b i₀ i₀) =
        4 * ((m : ℝ) * (2 * (m : ℝ) - 1))⁻¹ := by
      nlinarith
    rw [hm00.1, hm00.2.1] at hcomb
    have hclear : 4 * (2 * (m : ℝ) - 1) - 2 * (m : ℝ) = 4 * (m : ℝ) := by
      field_simp at hcomb
      linarith
    have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith

/-! ### Factorization of `benesCircuit (k + 2)` and Proof of Conjecture 2 (`n ≥ 8`) -/

/-- Monoid homomorphism conjugating `S_{2^(k+2)}` to `S_{2 * 2^(k+1)}`. -/
private def pow2PermCongr (k : ℕ) :
    Equiv.Perm (Fin (2 ^ (k + 2))) →* Equiv.Perm (Fin (2 * 2 ^ (k + 1))) where
  toFun := Equiv.permCongr (finCongr (by rw [Nat.pow_succ']))
  map_one' := by ext x; simp [Equiv.permCongr_apply]
  map_mul' a b := by ext x; simp [Equiv.permCongr_apply]

/-- `gateListAlg` of the recursive Beneš circuit `benesCircuit (k + 2)` factors in the exact
half-split form `outAlg * (topAlg * botAlg) * inAlg`. -/
private theorem benesCircuit_alg_factors (k : ℕ)
    (p : Fin (benesCircuit (k + 2)).allGates.length → ℝ) :
    let m := 2 ^ (k + 1)
    ∃ (pIn : Fin m → ℝ) (μA μB : Equiv.Perm (Fin m) → ℝ)
      (μOut : Equiv.Perm (Fin (2 * m)) → ℝ),
      (∑ α, μA α = 1) ∧ (∑ β, μB β = 1) ∧ (∑ τ, μOut τ = 1) ∧
      (∀ τ, μOut τ ≠ 0 → ∀ x : Fin (2 * m), (τ x).1 % m = x.1 % m) ∧
      MonoidAlgebra.mapDomainAlgHom ℝ ℝ (pow2PermCongr k)
          (gateListAlg (benesCircuit (k + 2)).allGates p) =
        (∑ τ, MonoidAlgebra.single τ (μOut τ)) *
          ((∑ α, MonoidAlgebra.single (topEmbedPerm m α) (μA α)) *
            (∑ β, MonoidAlgebra.single (botEmbedPerm m β) (μB β))) *
          gateListAlg (halfSplitLayer m)
            (fun i => pIn ⟨i.1, lt_of_lt_of_eq i.2 (length_halfSplitLayer m)⟩) := by
  intro m
  let ePow : Fin (2 ^ (k + 2)) ≃ Fin (2 * m) := finCongr (by rw [Nat.pow_succ'])
  have hmap_gate : ∀ (L : List (Fin (2 * m) × Fin (2 * m)))
      (q : Fin (L.map castPow2Pair).length → ℝ),
      MonoidAlgebra.mapDomainAlgHom ℝ ℝ (pow2PermCongr k)
          (gateListAlg (L.map castPow2Pair) q) =
        gateListAlg L (fun i => q ⟨i.1, by simp⟩) := by
    intro L
    induction L with
    | nil =>
      intro q
      change MonoidAlgebra.mapDomainAlgHom ℝ ℝ (pow2PermCongr k) (gateListAlg [] q) =
        gateListAlg [] _
      simp [gateListAlg_nil]
    | cons e rest ih =>
      intro q
      change MonoidAlgebra.mapDomainAlgHom ℝ ℝ (pow2PermCongr k)
          (gateListAlg (castPow2Pair e :: rest.map castPow2Pair) q) = _
      rw [gateListAlg_cons, map_mul, ih (fun i => q i.succ), gateListAlg_cons]
      congr 1
      rw [pairSwapAlg_eq, pairSwapAlg_eq]
      simp only [map_add, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
        map_one]
      congr 2
      apply Equiv.Perm.ext
      intro x
      change Equiv.permCongr ePow (Equiv.swap (castPow2Pair e).1 (castPow2Pair e).2) x =
        Equiv.swap e.1 e.2 x
      simp only [Equiv.permCongr_apply]
      by_cases hx1 : x = e.1
      · have he1 : ePow.symm x = (castPow2Pair e).1 :=
          Fin.ext (by simp [ePow, castPow2Pair_eq, hx1])
        rw [he1, Equiv.swap_apply_left, hx1, Equiv.swap_apply_left]
        apply Fin.ext; simp [ePow, castPow2Pair_eq]
      · by_cases hx2 : x = e.2
        · have he2 : ePow.symm x = (castPow2Pair e).2 :=
            Fin.ext (by simp [ePow, castPow2Pair_eq, hx2])
          rw [he2, Equiv.swap_apply_right, hx2, Equiv.swap_apply_right]
          apply Fin.ext; simp [ePow, castPow2Pair_eq]
        · have hne1 : ePow.symm x ≠ (castPow2Pair e).1 := fun h =>
            hx1 (Fin.ext (by simpa [ePow, castPow2Pair_eq] using congrArg Fin.val h))
          have hne2 : ePow.symm x ≠ (castPow2Pair e).2 := fun h =>
            hx2 (Fin.ext (by simpa [ePow, castPow2Pair_eq] using congrArg Fin.val h))
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hx1 hx2,
            Equiv.apply_symm_apply]
  let outer := halfSplitLayer m
  let sub := benesLayers (k + 1)
  let midRaw : List (Fin (2 * m) × Fin (2 * m)) :=
    (sub.map fun L => topHalfGates L ++ botHalfGates L).flatten
  have hall_eq : (benesCircuit (k + 2)).allGates =
      (outer ++ midRaw ++ outer).map castPow2Pair := by
    rw [PCSCircuit.allGates_eq, benesCircuit_layers, benesLayers_succ_succ]
    simp only [outer, midRaw, sub, List.flatten_cons, List.flatten_append, List.flatten_nil,
      List.append_nil, List.map_append, List.map_flatten, List.map_map, List.append_assoc]
    congr 2
    congr 1
    refine List.map_congr_left fun L _ => by simp [List.map_append]
  let qAll : Fin (outer ++ midRaw ++ outer).length → ℝ :=
    fun i => p ⟨i.1, by rw [hall_eq, List.length_map]; exact i.2⟩
  have h1 : MonoidAlgebra.mapDomainAlgHom ℝ ℝ (pow2PermCongr k)
        (gateListAlg (benesCircuit (k + 2)).allGates p) =
      gateListAlg (outer ++ midRaw ++ outer) qAll := by
    have hcast : ∀ (gs : List (Fin (2 ^ (k + 2)) × Fin (2 ^ (k + 2))))
        (hgs : gs = (outer ++ midRaw ++ outer).map castPow2Pair)
        (q : Fin gs.length → ℝ),
        gateListAlg gs q =
          gateListAlg ((outer ++ midRaw ++ outer).map castPow2Pair)
            (fun i => q ⟨i.1, by rw [hgs]; exact i.2⟩) := by
      intro gs hgs q
      subst hgs
      rfl
    rw [hcast _ hall_eq p, hmap_gate]
  rw [h1, gateListAlg_append (outer ++ midRaw) outer, gateListAlg_append outer midRaw, ← mul_assoc]
  let pIn : Fin m → ℝ := fun i =>
    qAll ⟨i.1, by simp [List.length_append, outer]; omega⟩
  let qOut : Fin outer.length → ℝ := fun j =>
    qAll ⟨(outer ++ midRaw).length + j.1, by simp [List.length_append]; omega⟩
  let qMid : Fin midRaw.length → ℝ := fun j =>
    qAll ⟨outer.length + j.1, by simp [List.length_append]; omega⟩
  let μOut : Equiv.Perm (Fin (2 * m)) → ℝ := fun τ => (gateListAlg outer qOut).coeff τ
  have hOut_eq : gateListAlg outer qOut = ∑ τ, MonoidAlgebra.single τ (μOut τ) := by
    ext τ
    rw [coeff_finset_sum]
    simp [μOut, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hOut_sum : ∑ τ, μOut τ = 1 := by
    simp_rw [μOut, coeff_gateListAlg_eq_pcsPermProb]
    exact sum_pcsPermProb outer qOut
  have hOut_pres : ∀ τ, μOut τ ≠ 0 → ∀ x : Fin (2 * m), (τ x).1 % m = x.1 % m := by
    intro τ hne x
    rw [show μOut τ = pcsPermProb outer qOut τ from coeff_gateListAlg_eq_pcsPermProb outer qOut τ,
      pcsPermProb_eq] at hne
    have hnonempty : (Finset.univ.filter fun b => evalGateList outer b = τ).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hne
    obtain ⟨b, hb⟩ := hnonempty
    rw [← (Finset.mem_filter.mp hb).2]
    have hx := x.2
    by_cases hlt : x.1 < m
    · have hact := (evalGateList_halfSplitLayer_apply b ⟨x.1, hlt⟩).1
      change (evalGateList (halfSplitLayer m) b ⟨x.1, by omega⟩).1 % m = _
      rw [hact]
      split_ifs <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · have hsub : x.1 - m < m := by omega
      have hx' : x = ⟨(x.1 - m) + m, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hx']
      have hact := (evalGateList_halfSplitLayer_apply b ⟨x.1 - m, hsub⟩).2
      change (evalGateList (halfSplitLayer m) b ⟨(x.1 - m) + m, by omega⟩).1 % m = _
      rw [hact]
      split_ifs <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
  have hmid_factor : ∀ (L : List (Fin (2 * m) × Fin (2 * m)))
      (hL : ∀ e ∈ L, (e.1.1 < m ∧ e.2.1 < m) ∨ (m ≤ e.1.1 ∧ m ≤ e.2.1))
      (q : Fin L.length → ℝ),
      ∃ (μA μB : Equiv.Perm (Fin m) → ℝ),
        (∑ α, μA α = 1) ∧ (∑ β, μB β = 1) ∧
        gateListAlg L q =
          (∑ α, MonoidAlgebra.single (topEmbedPerm m α) (μA α)) *
          (∑ β, MonoidAlgebra.single (botEmbedPerm m β) (μB β)) := by
    intro L
    induction L with
    | nil =>
      intro _ q
      refine ⟨fun α => if α = 1 then 1 else 0, fun β => if β = 1 then 1 else 0,
        by simp, by simp, ?_⟩
      rw [gateListAlg_nil, Finset.sum_eq_single (1 : Equiv.Perm (Fin m)),
        Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
      · simp [MonoidAlgebra.one_def, MonoidAlgebra.single_mul_single]
      · intro β _ hβ; simp [hβ]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro α _ hα; simp [hα]
      · intro h; exact absurd (Finset.mem_univ _) h
    | cons e rest ih =>
      intro hL q
      obtain ⟨μA, μB, hA, hB, hrest⟩ :=
        ih (fun x hx => hL x (List.mem_cons_of_mem e hx)) (fun i => q i.succ)
      rw [gateListAlg_cons, hrest]
      rcases hL e List.mem_cons_self with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · let sw : Equiv.Perm (Fin m) := Equiv.swap ⟨e.1.1, h1⟩ ⟨e.2.1, h2⟩
        have hsw_emb : topEmbedPerm m sw = Equiv.swap e.1 e.2 := by
          ext x
          simp only [topEmbedPerm_apply, sw]
          by_cases hx : x.1 < m
          · simp only [hx, ↓reduceDIte]
            by_cases hx1 : x = e.1
            · subst hx1; simp
            · by_cases hx2 : x = e.2
              · subst hx2; simp
              · have hne1 : (⟨x.1, hx⟩ : Fin m) ≠ ⟨e.1.1, h1⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; exact hx1 (Fin.ext this)
                have hne2 : (⟨x.1, hx⟩ : Fin m) ≠ ⟨e.2.1, h2⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; exact hx2 (Fin.ext this)
                simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2,
                  Equiv.swap_apply_of_ne_of_ne hx1 hx2]
          · simp only [hx, ↓reduceDIte]
            have hne1 : x ≠ e.1 := fun h => hx (h ▸ h1)
            have hne2 : x ≠ e.2 := fun h => hx (h ▸ h2)
            exact congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
        let μA' : Equiv.Perm (Fin m) → ℝ := fun α => (1 - q 0) * μA α + q 0 * μA (α * sw)
        refine ⟨μA', μB, ?_, hB, ?_⟩
        · simp only [μA', Finset.sum_add_distrib, ← Finset.mul_sum, hA]
          have hreidx : ∑ α : Equiv.Perm (Fin m), μA (α * sw) = 1 :=
            (Fintype.sum_equiv (Equiv.mulRight sw) (fun α => μA (α * sw)) μA
              (fun _ => rfl)).trans hA
          rw [hreidx]; ring
        · have hcomm_bot : (∑ β, MonoidAlgebra.single (botEmbedPerm m β) (μB β)) *
              pairSwapAlg e.1 e.2 (q 0) =
              pairSwapAlg e.1 e.2 (q 0) *
                (∑ β, MonoidAlgebra.single (botEmbedPerm m β) (μB β)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            simp only [pairSwapAlg_eq, mul_add, add_mul, MonoidAlgebra.single_mul_single, one_mul,
              mul_one, ← hsw_emb, topEmbedPerm_comm_botEmbedPerm, mul_comm (μB β)]
          rw [mul_assoc, hcomm_bot, ← mul_assoc]
          congr 1
          simp only [pairSwapAlg_eq, mul_add, Finset.sum_mul, MonoidAlgebra.single_mul_single,
            mul_one, ← hsw_emb, ← map_mul]
          have hreidx : ∑ α : Equiv.Perm (Fin m),
              MonoidAlgebra.single (topEmbedPerm m (α * sw)) (μA α * q 0) =
              ∑ α : Equiv.Perm (Fin m),
                MonoidAlgebra.single (topEmbedPerm m α) (q 0 * μA (α * sw)) := by
            refine Fintype.sum_equiv (Equiv.mulRight sw) _ _ fun α => ?_
            change MonoidAlgebra.single (topEmbedPerm m (α * sw)) (μA α * q 0) =
              MonoidAlgebra.single (topEmbedPerm m (α * sw)) (q 0 * μA (α * sw * sw))
            rw [mul_assoc, show sw * sw = 1 from Equiv.swap_mul_self _ _, mul_one,
              mul_comm (μA α)]
          rw [hreidx, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [← MonoidAlgebra.single_add]
          congr 1; simp [μA']; ring
      · let sw : Equiv.Perm (Fin m) := Equiv.swap ⟨e.1.1 - m, by omega⟩ ⟨e.2.1 - m, by omega⟩
        have hsw_emb : botEmbedPerm m sw = Equiv.swap e.1 e.2 := by
          ext x
          simp only [botEmbedPerm_apply, sw]
          by_cases hx : m ≤ x.1
          · simp only [hx, ↓reduceDIte]
            by_cases hx1 : x = e.1
            · subst hx1; simp; omega
            · by_cases hx2 : x = e.2
              · subst hx2; simp; omega
              · have hne1 : (⟨x.1 - m, by omega⟩ : Fin m) ≠ ⟨e.1.1 - m, by omega⟩ := fun h =>
                  hx1 (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                have hne2 : (⟨x.1 - m, by omega⟩ : Fin m) ≠ ⟨e.2.1 - m, by omega⟩ := fun h =>
                  hx2 (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2,
                  Equiv.swap_apply_of_ne_of_ne hx1 hx2]; omega
          · simp only [hx, ↓reduceDIte]
            have hne1 : x ≠ e.1 := fun h => hx (h ▸ h1)
            have hne2 : x ≠ e.2 := fun h => hx (h ▸ h2)
            exact congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
        let μB' : Equiv.Perm (Fin m) → ℝ := fun β => (1 - q 0) * μB β + q 0 * μB (β * sw)
        refine ⟨μA, μB', hA, ?_, ?_⟩
        · simp only [μB', Finset.sum_add_distrib, ← Finset.mul_sum, hB]
          have hreidx : ∑ β : Equiv.Perm (Fin m), μB (β * sw) = 1 :=
            (Fintype.sum_equiv (Equiv.mulRight sw) (fun β => μB (β * sw)) μB
              (fun _ => rfl)).trans hB
          rw [hreidx]; ring
        · rw [mul_assoc]
          congr 1
          simp only [pairSwapAlg_eq, mul_add, Finset.sum_mul, MonoidAlgebra.single_mul_single,
            mul_one, ← hsw_emb, ← map_mul]
          have hreidx : ∑ β : Equiv.Perm (Fin m),
              MonoidAlgebra.single (botEmbedPerm m (β * sw)) (μB β * q 0) =
              ∑ β : Equiv.Perm (Fin m),
                MonoidAlgebra.single (botEmbedPerm m β) (q 0 * μB (β * sw)) := by
            refine Fintype.sum_equiv (Equiv.mulRight sw) _ _ fun β => ?_
            change MonoidAlgebra.single (botEmbedPerm m (β * sw)) (μB β * q 0) =
              MonoidAlgebra.single (botEmbedPerm m (β * sw)) (q 0 * μB (β * sw * sw))
            rw [mul_assoc, show sw * sw = 1 from Equiv.swap_mul_self _ _, mul_one,
              mul_comm (μB β)]
          rw [hreidx, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [← MonoidAlgebra.single_add]
          congr 1; simp [μB']; ring
  have hmid_mem : ∀ e ∈ midRaw, (e.1.1 < m ∧ e.2.1 < m) ∨ (m ≤ e.1.1 ∧ m ≤ e.2.1) := by
    intro e he
    simp only [midRaw, List.mem_flatten, List.mem_map] at he
    rcases he with ⟨_, ⟨L, _, rfl⟩, he⟩
    simp only [List.mem_append, topHalfGates_eq, botHalfGates_eq, List.mem_map] at he
    rcases he with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
    · exact Or.inl ⟨a.1.2, a.2.2⟩
    · exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩
  obtain ⟨μA, μB, hA, hB, hmid_eq⟩ := hmid_factor midRaw hmid_mem qMid
  refine ⟨pIn, μA, μB, μOut, hA, hB, hOut_sum, hOut_pres, ?_⟩
  rw [← hOut_eq, ← hmid_eq]

/-- **General Power-of-Two Beneš Non-Uniformity Theorem**:
for EVERY `k ≥ 3` (`n = 2^k ≥ 8`), NO choice of variational angles `θ` for `benesCircuit k`
induces the uniform distribution over `S_{2^k}`. -/
theorem benesPow2_not_uniform {k : ℕ} (hk : 3 ≤ k)
    (θ : Fin (benesCircuit k).allGates.length → ℝ) :
    ¬ ∀ π : Equiv.Perm (Fin (2 ^ k)),
      pcsPermProb (benesCircuit k).allGates (fun i => swapProbOfAngle (θ i)) π =
        (Nat.factorial (2 ^ k) : ℝ)⁻¹ := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  intro hunif
  rw [← gateListAlg_eq_uniformPermAlg_iff] at hunif
  let m := 2 ^ (r + 1)
  have hm : 3 ≤ m := by
    have : 2 ^ 2 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [m]; omega
  let ePow : Fin (2 ^ (r + 2)) ≃ Fin (2 * m) := finCongr (by rw [Nat.pow_succ'])
  obtain ⟨pIn, μA, μB, μOut, hA, hB, hOut_sum, hOut_pres, hfac⟩ :=
    benesCircuit_alg_factors r (fun i => swapProbOfAngle (θ i))
  rw [hunif] at hfac
  have hmap_unif : MonoidAlgebra.mapDomainAlgHom ℝ ℝ (pow2PermCongr r)
      (uniformPermAlg (2 ^ (r + 2))) = uniformPermAlg (2 * m) := by
    have hu1 : uniformPermAlg (2 ^ (r + 2)) =
        ∑ π : Equiv.Perm (Fin (2 ^ (r + 2))),
          MonoidAlgebra.single π ((Nat.factorial (2 ^ (r + 2)) : ℝ)⁻¹) := by
      ext π; rw [coeff_uniformPermAlg, coeff_finset_sum]
      simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hu2 : uniformPermAlg (2 * m) =
        ∑ π : Equiv.Perm (Fin (2 * m)),
          MonoidAlgebra.single π ((Nat.factorial (2 * m) : ℝ)⁻¹) := by
      ext π; rw [coeff_uniformPermAlg, coeff_finset_sum]
      simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [hu1, hu2, map_sum]
    simp_rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
    have hfac_eq : Nat.factorial (2 ^ (r + 2)) = Nat.factorial (2 * m) := by rw [Nat.pow_succ']
    rw [hfac_eq]
    exact Fintype.sum_equiv (Equiv.permCongr ePow) _ _ (fun _ => rfl)
  rw [hmap_unif] at hfac
  exact halfSplit_not_uniform hm pIn μA μB hA hB μOut hOut_sum hOut_pres hfac.symm

/-- **Proof of Conjecture 2 (`main.tex:360-362`)**:
for the 20-gate quantum Beneš circuit with `n = 8`, NO choice of variational parameters `θ`
yields the uniform distribution over `S₈`. -/
theorem conjecture2_benes8_not_uniform (θ : Fin (benesCircuit 3).allGates.length → ℝ) :
    ¬ ∀ π : Equiv.Perm (Fin 8),
      pcsPermProb (benesCircuit 3).allGates (fun i => swapProbOfAngle (θ i)) π =
        (Nat.factorial 8 : ℝ)⁻¹ :=
  benesPow2_not_uniform (k := 3) le_rfl θ

/-- For every choice of 20 parameters `θ`, the regular-representation Frobenius projection loss
`ℒ_proj(θ)` of the `n = 8` quantum Beneš circuit is strictly positive (`main.tex:358-362`). -/
theorem benes8_projLoss_regularRep_pos (θ : Fin (benesCircuit 3).allGates.length → ℝ) :
    0 < projLoss (regularRepMatrix 8) (benesCircuit 3).allGates θ := by
  refine lt_of_le_of_ne (projLoss_nonneg _ _ _) fun h => ?_
  exact conjecture2_benes8_not_uniform θ ((projLoss_regularRep_eq_zero_iff _ _).mp h.symm)

/-- For every choice of 20 parameters `θ` and any local dimension `|ι| ≥ 8`, the trace-distance
channel cost `ℒ(θ)` of the `n = 8` quantum Beneš circuit is strictly positive
(`main.tex:358-362`). -/
theorem benes8_channelCost_pos (ι : Type*) [Fintype ι] [DecidableEq ι] (e : Fin 8 ↪ ι)
    (θ : Fin (benesCircuit 3).allGates.length → ℝ) :
    0 < channelCost ι (benesCircuit 3).allGates θ :=
  channelCost_pos_of_not_uniform ι e _ θ (conjecture2_benes8_not_uniform θ)

/-! ### Conjecture 3 (Open Asymptotic Lower-Bound Conjecture) -/

/-- **Conjecture 3** (`main.tex:366-368`): open complexity lower-bound conjecture asserting that
any family of controlled-SWAP PCS circuits generating the uniform distribution over `S_n`
requires circuit size `Ω(n²)` and circuit depth `Ω(n)`. -/
def ControlledSwapLowerBoundConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ (C : PCSCircuit n), C.HasDisjointLayers →
      (∃ θ : Fin C.allGates.length → ℝ,
        ∀ π : Equiv.Perm (Fin n),
          pcsPermProb C.allGates (fun k => swapProbOfAngle (θ k)) π =
            (Nat.factorial n : ℝ)⁻¹) →
      c * (n : ℝ) ^ 2 ≤ (C.size : ℝ) ∧ c * (n : ℝ) ≤ (C.depth : ℝ)

/-- Characterization of `ControlledSwapLowerBoundConjecture`. -/
theorem controlledSwapLowerBoundConjecture_iff :
    ControlledSwapLowerBoundConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
        ∀ (C : PCSCircuit n), C.HasDisjointLayers →
          (∃ θ : Fin C.allGates.length → ℝ,
            ∀ π : Equiv.Perm (Fin n),
              pcsPermProb C.allGates (fun k => swapProbOfAngle (θ k)) π =
                (Nat.factorial n : ℝ)⁻¹) →
          c * (n : ℝ) ^ 2 ≤ (C.size : ℝ) ∧ c * (n : ℝ) ≤ (C.depth : ℝ) := by
  rfl

/-! ### Unconditional non-degenerate joint-hypothesis witness -/

/-- Non-degenerate witness on `n = 4`, `ι = Fin 4`: the Beneš-4 circuit has disjoint matching
layers, size `6`, depth `3`, strictly interior parameters in `(0, 1)`, reaches all `24`
permutations in `S₄`, and generates a coherent uniform superposition with orthonormal ancillas,
zero channel cost, and zero regular-representation projection loss. -/
theorem witness_benes4_nondegenerate :
    (benesCircuit 2).HasDisjointLayers ∧
    (benesCircuit 2).size = 6 ∧
    (benesCircuit 2).depth = 3 ∧
    (∀ k, benes4Probs k ∈ Set.Ioo 0 1) ∧
    (∀ π : Equiv.Perm (Fin 4), π ∈ (benesCircuit 2).reachablePerms) ∧
    GeneratesUniformPermSuperposition
      (pcsCircuitUnitary (benesCircuit 2).allGates benes4Angles)
      (ket (fun _ : Fin (benesCircuit 2).allGates.length => false))
      (fun i : Fin 4 => ket i) ∧
    channelCost (Fin 4) (benesCircuit 2).allGates benes4Angles = 0 ∧
    projLoss (regularRepMatrix 4) (benesCircuit 2).allGates benes4Angles = 0 :=
  ⟨benesCircuit_hasDisjointLayers 2, benes4_and_benes8_resources.2.1,
   benes4_and_benes8_resources.1, benes4Probs_mem_Ioo, benesCircuit_rearrangeable 2,
   benes4_generatesUniformPermSuperposition (fun i : Fin 4 => ket i),
   benes4_channelCost_eq_zero (Fin 4), benes4_projLoss_eq_zero (regularRepMatrix 4)⟩

end Papers.arxiv_2606_10230
