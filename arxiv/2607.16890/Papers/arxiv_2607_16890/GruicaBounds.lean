module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ermes Franch, Chunlei Li, Angelica Piccirillo,
"Decoding Desarguesian spread codes beyond half minimum distance",
arXiv:2607.16890 (v1), https://arxiv.org/abs/2607.16890v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_16890/README.md.
-/

public import Papers.arxiv_2607_16890.EvasiveExistence
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Gruica–Ravagnani Evasive Subspace Bounds and Probability Inequalities

Formalizes the subspace-lattice Möbius-inversion intersection counts $\partial_q(n, i, k, \eta)$
and $\omega_q(n, i, k, \eta)$, the identity $\partial_q = \delta_q$ and $\mathrm{LB}_{\eta,
\mathrm{Gev}} = \mathrm{LB}_\eta$, the Cauchy–Schwarz upper bound $\mathrm{UB}_{\eta,
\mathrm{Gev}}$ on $(\mathcal{G}, \eta)$-evasive and $(\boldsymbol{\mathcal{D}}, \eta)$-evasive
subspaces, the bound chain and exactness regime $i \le 2\eta + 1$, and the resulting rational
probability inequalities from Section 6 of Ermes Franch, Chunlei Li, and Angelica Piccirillo,
*"Decoding Desarguesian spread codes beyond half minimum distance"* (`arXiv:2607.16890v1`),
under standard Lean axioms.

## Source correspondence

* `ProbabiltyAnalysis.tex`:
  * Lemma 5 (lines 285–297): `partialQ`, `omegaQ`, `qBinom_alternating_sum`, Möbius counts.
  * Corollary 4 (lines 298–309): `lbGev`, `ubGev`, `ubGev_denom_pos`, `partialSpread_ub_ge`,
    `natCard_isDesarguesianEvasive_le_ubGev`.
  * Proposition 7 (lines 310–325): `partialQ_eq_deltaQ`, `lbGev_eq_evasiveLowerBound`.
  * Equations (19)–(20) (lines 326–342): `evasiveLowerBound_le_natCard_le_ubGev_le_qBinom`,
    `lbGev_pos`, `ubGev_eq_lbGev_of_le`, `evasiveLowerBound_div_le_prob_le_ubGev_div`.
-/

public section

namespace Papers.arxiv_2607_16890

open SubspaceCode

/-! ### 1. Definitions and basic vanishing API -/

/-- Alternating Möbius-inversion sum $\partial_q(n, i, k, \eta)$ counting $i$-dimensional
subspaces of $\mathbb{F}_q^n$ meeting a fixed $k$-dimensional subspace in dimension at least
$\eta + 1$, with guarded lower indices $b \le i$. -/
def partialQ (q n i k η : ℕ) : ℤ :=
  ∑ ℓ ∈ Finset.Icc (η + 1) k, ∑ b ∈ Finset.Icc ℓ k,
    ((qBinom q k ℓ : ℕ) : ℤ) * ((qBinom q (k - ℓ) (b - ℓ) : ℕ) : ℤ) *
      (if b ≤ i then ((qBinom q (n - b) (i - b) : ℕ) : ℤ) else 0) *
      (-1 : ℤ) ^ (b - ℓ) * (q : ℤ) ^ ((b - ℓ).choose 2)

/-- Definitional expansion of `partialQ`. -/
lemma partialQ_def (q n i k η : ℕ) :
    partialQ q n i k η =
      ∑ ℓ ∈ Finset.Icc (η + 1) k, ∑ b ∈ Finset.Icc ℓ k,
        ((qBinom q k ℓ : ℕ) : ℤ) * ((qBinom q (k - ℓ) (b - ℓ) : ℕ) : ℤ) *
          (if b ≤ i then ((qBinom q (n - b) (i - b) : ℕ) : ℤ) else 0) *
          (-1 : ℤ) ^ (b - ℓ) * (q : ℤ) ^ ((b - ℓ).choose 2) := by rfl

/-- Alternating Möbius-inversion sum $\omega_q(n, i, k, \eta)$ counting $i$-dimensional subspaces
of $\mathbb{F}_q^n$ meeting two fixed disjoint $k$-dimensional subspaces each in dimension at
least $\eta + 1$, with guarded lower indices $r' + s' \le i$. -/
def omegaQ (q n i k η : ℕ) : ℤ :=
  ∑ ℓ ∈ Finset.Icc (η + 1) k, ∑ ℓ' ∈ Finset.Icc (η + 1) k,
    ((qBinom q k ℓ : ℕ) : ℤ) * ((qBinom q k ℓ' : ℕ) : ℤ) *
      ∑ r' ∈ Finset.Icc ℓ k, ∑ s' ∈ Finset.Icc ℓ' k,
        ((qBinom q (k - ℓ) (r' - ℓ) : ℕ) : ℤ) * ((qBinom q (k - ℓ') (s' - ℓ') : ℕ) : ℤ) *
          (if r' + s' ≤ i then ((qBinom q (n - r' - s') (i - r' - s') : ℕ) : ℤ) else 0) *
          (-1 : ℤ) ^ (r' + s' - ℓ - ℓ') *
          (q : ℤ) ^ ((r' - ℓ).choose 2 + (s' - ℓ').choose 2)

/-- Definitional expansion of `omegaQ`. -/
lemma omegaQ_def (q n i k η : ℕ) :
    omegaQ q n i k η =
      ∑ ℓ ∈ Finset.Icc (η + 1) k, ∑ ℓ' ∈ Finset.Icc (η + 1) k,
        ((qBinom q k ℓ : ℕ) : ℤ) * ((qBinom q k ℓ' : ℕ) : ℤ) *
          ∑ r' ∈ Finset.Icc ℓ k, ∑ s' ∈ Finset.Icc ℓ' k,
            ((qBinom q (k - ℓ) (r' - ℓ) : ℕ) : ℤ) * ((qBinom q (k - ℓ') (s' - ℓ') : ℕ) : ℤ) *
              (if r' + s' ≤ i then ((qBinom q (n - r' - s') (i - r' - s') : ℕ) : ℤ) else 0) *
              (-1 : ℤ) ^ (r' + s' - ℓ - ℓ') *
              (q : ℤ) ^ ((r' - ℓ).choose 2 + (s' - ℓ').choose 2) := by rfl

/-- Gruica–Ravagnani lower bound $\mathrm{LB}_{\eta, \mathrm{Gev}} = \binom{n}{i}_q -
\frac{q^n - 1}{q^k - 1} \partial_q(n, i, k, \eta)$. -/
def lbGev (q n i k η : ℕ) : ℤ :=
  ((qBinom q n i : ℕ) : ℤ) - (((q ^ n - 1) / (q ^ k - 1) : ℕ) : ℤ) * partialQ q n i k η

/-- Definitional expansion of `lbGev`. -/
lemma lbGev_def (q n i k η : ℕ) :
    lbGev q n i k η = ((qBinom q n i : ℕ) : ℤ) -
      (((q ^ n - 1) / (q ^ k - 1) : ℕ) : ℤ) * partialQ q n i k η := by rfl

/-- Gruica–Ravagnani Cauchy–Schwarz upper bound $\mathrm{UB}_{\eta, \mathrm{Gev}}$ on
$(\boldsymbol{\mathcal{D}}, \eta)$-evasive $i$-dimensional subspaces. -/
def ubGev (q n i k η : ℕ) : ℚ :=
  ((qBinom q n i : ℕ) : ℚ) -
    ((((q ^ n - 1) / (q ^ k - 1) : ℕ) : ℚ) * (partialQ q n i k η : ℚ) ^ 2) /
      ((partialQ q n i k η : ℚ) +
        ((((q ^ n - 1) / (q ^ k - 1) : ℕ) : ℚ) - 1) * (omegaQ q n i k η : ℚ))

/-- Definitional expansion of `ubGev`. -/
lemma ubGev_def (q n i k η : ℕ) :
    ubGev q n i k η =
      ((qBinom q n i : ℕ) : ℚ) -
        ((((q ^ n - 1) / (q ^ k - 1) : ℕ) : ℚ) * (partialQ q n i k η : ℚ) ^ 2) /
          ((partialQ q n i k η : ℚ) +
            ((((q ^ n - 1) / (q ^ k - 1) : ℕ) : ℚ) - 1) * (omegaQ q n i k η : ℚ)) := by rfl

/-- Vanishing of `partialQ` when $k \le \eta$. -/
@[simp, grind =] lemma partialQ_eq_zero_of_k_le (q n i k η : ℕ) (hk : k ≤ η) :
    partialQ q n i k η = 0 := by
  rw [partialQ_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Vanishing of `partialQ` when $i \le \eta$. -/
@[simp, grind =] lemma partialQ_eq_zero_of_i_le (q n i k η : ℕ) (hi : i ≤ η) :
    partialQ q n i k η = 0 := by
  rw [partialQ_def]; refine Finset.sum_eq_zero fun ℓ hℓ ↦ Finset.sum_eq_zero fun b hb ↦ ?_
  rw [Finset.mem_Icc] at hℓ hb; simp [show ¬ b ≤ i by omega]

/-- Vanishing of `omegaQ` when $i \le 2 \eta + 1$. -/
@[simp, grind =] lemma omegaQ_eq_zero_of_le (q n i k η : ℕ) (hi : i ≤ 2 * η + 1) :
    omegaQ q n i k η = 0 := by
  rw [omegaQ_def]; refine Finset.sum_eq_zero fun ℓ hℓ ↦ Finset.sum_eq_zero fun ℓ' hℓ' ↦
    mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r' hr' ↦ Finset.sum_eq_zero fun s' hs' ↦ ?_)
  rw [Finset.mem_Icc] at hℓ hℓ' hr' hs'; simp [show ¬ r' + s' ≤ i by omega]

/-- Vanishing of `omegaQ` when $k \le \eta$. -/
@[simp, grind =] lemma omegaQ_eq_zero_of_k_le (q n i k η : ℕ) (hk : k ≤ η) :
    omegaQ q n i k η = 0 := by rw [omegaQ_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-! ### 2. Cauchy $q$-binomial alternating identity and Möbius-inversion counts -/

/-- Alternating Cauchy $q$-binomial sum: $\sum_{m = 0}^{d} \binom{d}{m}_q (-1)^m
q^{\binom{m}{2}} = \delta_{d, 0}$ in any commutative ring. -/
theorem qBinom_alternating_sum {R : Type*} [CommRing R] (q : R) (d : ℕ) :
    ∑ m ∈ Finset.range (d + 1), qBinom q d m * (-1 : R) ^ m * q ^ (m.choose 2) =
      if d = 0 then 1 else 0 := by
  cases d with
  | zero => simp
  | succ d =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    let f : ℕ → R := fun m ↦ qBinom q d m * (-1 : R) ^ m * q ^ ((m + 1).choose 2)
    have hstep : ∀ k : ℕ,
        qBinom q (d + 1) (k + 1) * (-1 : R) ^ (k + 1) * q ^ ((k + 1).choose 2) =
          f (k + 1) - f k := fun k ↦ by
      have hchoose : (k + 1).choose 2 + (k + 1) = (k + 2).choose 2 := by
        rw [show (k + 2).choose 2 = (k + 1).choose 1 + (k + 1).choose 2 from
          Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right, add_comm]
      rw [qBinom_succ_succ]; dsimp only [f]; rw [← hchoose, pow_add, pow_succ]; ring
    rw [Finset.sum_range_succ',
      show qBinom q (d + 1) 0 * (-1 : R) ^ 0 * q ^ (Nat.choose 0 2) = f 0 by simp [f],
      Finset.sum_congr rfl fun k _ ↦ hstep k, Finset.sum_range_sub, sub_add_cancel]
    simp [f, qBinom_eq_zero_of_lt q (Nat.lt_succ_self d)]

section SubspaceMobius

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private def mobiusWeight (q a b : ℕ) : ℤ :=
  (-1 : ℤ) ^ (b - a) * (q : ℤ) ^ ((b - a).choose 2)

private lemma card_finrank_eq_and_le [Fintype V] (W : Submodule F V) (i : ℕ)
    [DecidablePred fun B : Submodule F V ↦ Module.finrank F B = i ∧ W ≤ B] :
    (Finset.univ.filter fun B : Submodule F V ↦ Module.finrank F B = i ∧ W ≤ B).card =
      if Module.finrank F W ≤ i then
        qBinom (Nat.card F) (Module.finrank F V - Module.finrank F W) (i - Module.finrank F W)
      else 0 := by
  cases nonempty_fintype F; classical
  by_cases hWi : Module.finrank F W ≤ i
  · simp only [hWi, ↓reduceIte]
    rw [show (Finset.univ.filter fun B : Submodule F V ↦ Module.finrank F B = i ∧ W ≤ B) =
        Finset.univ.filter fun B : Submodule F V ↦ W ≤ B ∧ B ≤ ⊤ ∧
          Module.finrank F B = Module.finrank F W + (i - Module.finrank F W) by
      ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_top]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h1⟩⟩,
      Submodule.card_le_and_le_and_finrank_eq (le_top : W ≤ ⊤) (i - Module.finrank F W),
      finrank_top, Nat.card_eq_fintype_card]
  · simp only [hWi, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B _ ⟨hdim, hWB⟩; have := Submodule.finrank_mono hWB; omega

private lemma sum_filter_le_and_le_of_finrank [Fintype V]
    {U S : Submodule F V} {k : ℕ} (hUS : U ≤ S) (hS : Module.finrank F S = k) (f : ℕ → ℤ)
    [DecidablePred fun T : Submodule F V ↦ U ≤ T ∧ T ≤ S] :
    ∑ T ∈ Finset.univ.filter (fun T : Submodule F V ↦ U ≤ T ∧ T ≤ S), f (Module.finrank F T) =
      ∑ b ∈ Finset.Icc (Module.finrank F U) k,
        ((qBinom (Nat.card F) (k - Module.finrank F U) (b - Module.finrank F U) : ℕ) : ℤ) *
          f b := by
  cases nonempty_fintype F; classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun T : Submodule F V ↦ Module.finrank F T)
    (t := Finset.Icc (Module.finrank F U) k) fun T hT ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      exact Finset.mem_Icc.mpr ⟨Submodule.finrank_mono hT.1, hS ▸ Submodule.finrank_mono hT.2⟩]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [Finset.mem_Icc] at hb
  rw [Finset.sum_congr (s₂ := Finset.univ.filter fun T : Submodule F V ↦
      U ≤ T ∧ T ≤ S ∧ Module.finrank F T = Module.finrank F U + (b - Module.finrank F U))
    (g := fun _ ↦ f b)
    (by ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h1.2, by omega⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, by omega⟩⟩)
    (fun T hT ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT; congr 1; omega),
    Finset.sum_const, nsmul_eq_mul,
    Submodule.card_le_and_le_and_finrank_eq hUS (b - Module.finrank F U), hS,
    ← Nat.card_eq_fintype_card]

private lemma sum_filter_le_and_ge_of_finrank [Fintype V]
    {S : Submodule F V} {k : ℕ} (hS : Module.finrank F S = k) (η : ℕ) (f : ℕ → ℤ)
    [DecidablePred fun U : Submodule F V ↦ U ≤ S ∧ η + 1 ≤ Module.finrank F U] :
    ∑ U ∈ Finset.univ.filter (fun U : Submodule F V ↦ U ≤ S ∧ η + 1 ≤ Module.finrank F U),
        f (Module.finrank F U) =
      ∑ ℓ ∈ Finset.Icc (η + 1) k, ((qBinom (Nat.card F) k ℓ : ℕ) : ℤ) * f ℓ := by
  cases nonempty_fintype F; classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun U : Submodule F V ↦ Module.finrank F U)
    (t := Finset.Icc (η + 1) k) fun U hU ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
      exact Finset.mem_Icc.mpr ⟨hU.2, hS ▸ Submodule.finrank_mono hU.1⟩]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [Finset.mem_Icc] at hℓ
  rw [Finset.sum_congr (s₂ := Finset.univ.filter fun U : Submodule F V ↦
      U ≤ S ∧ Module.finrank F U = ℓ) (g := fun _ ↦ f ℓ)
    (by ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by omega⟩, h2⟩⟩)
    (fun U hU ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU; rw [hU.2]),
    Finset.sum_const, nsmul_eq_mul, Submodule.card_le_and_finrank_eq S ℓ, hS,
    ← Nat.card_eq_fintype_card]

private lemma sum_mobius_finrank_inf_eq [Fintype V] {S U B : Submodule F V}
    [DecidablePred fun T : Submodule F V ↦ U ≤ T ∧ T ≤ S ∧ T ≤ B] :
    ∑ T ∈ Finset.univ.filter (fun T : Submodule F V ↦ U ≤ T ∧ T ≤ S ∧ T ≤ B),
        mobiusWeight (Nat.card F) (Module.finrank F U) (Module.finrank F T) =
      if B ⊓ S = U then 1 else 0 := by
  cases nonempty_fintype F; classical
  let W : Submodule F V := B ⊓ S
  rw [show (Finset.univ.filter fun T : Submodule F V ↦ U ≤ T ∧ T ≤ S ∧ T ≤ B) =
      Finset.univ.filter fun T : Submodule F V ↦ U ≤ T ∧ T ≤ W by
    ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, le_inf_iff]; tauto]
  by_cases hUW : U ≤ W
  · let d : ℕ := Module.finrank F W - Module.finrank F U
    have hleW : Module.finrank F U ≤ Module.finrank F W := Submodule.finrank_mono hUW
    rw [sum_filter_le_and_le_of_finrank hUW rfl
        (fun b ↦ mobiusWeight (Nat.card F) (Module.finrank F U) b),
      Finset.sum_nbij' (t := Finset.range (d + 1))
        (g := fun m ↦ qBinom (Nat.card F : ℤ) d m * (-1 : ℤ) ^ m * (Nat.card F : ℤ) ^ m.choose 2)
        (fun b ↦ b - Module.finrank F U) (fun m ↦ Module.finrank F U + m)
        (fun b hb ↦ by rw [Finset.mem_Icc] at hb; rw [Finset.mem_range]; omega)
        (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega)
        (fun b hb ↦ by rw [Finset.mem_Icc] at hb; omega) (fun m _ ↦ by omega)
        (fun b _ ↦ by
          rw [show ((qBinom (Nat.card F) d (b - Module.finrank F U) : ℕ) : ℤ) =
              qBinom (Nat.card F : ℤ) d (b - Module.finrank F U) from
            RingHom.map_qBinom (Nat.castRingHom ℤ) _ _ _, mobiusWeight, mul_assoc]),
      qBinom_alternating_sum]
    refine if_congr ⟨fun hd0 ↦ (Submodule.eq_of_le_of_finrank_eq hUW (by omega)).symm,
      fun heq ↦ by
        dsimp only [d]
        rw [show Module.finrank F W = Module.finrank F U from
          congrArg (fun M : Submodule F V ↦ Module.finrank F M) heq, Nat.sub_self]⟩ rfl rfl
  · simp only [show B ⊓ S ≠ U from fun heq ↦ hUW (heq ▸ le_rfl), ↓reduceIte]
    exact Finset.sum_eq_zero fun T hT ↦
      (hUW (let ⟨h1, h2⟩ := (Finset.mem_filter.mp hT).2; h1.trans h2)).elim

/-- Subspace-lattice Möbius-inversion formula for the number of $i$-dimensional subspaces of $V$
meeting a fixed $k$-dimensional subspace $S \le V$ in dimension at least $\eta + 1$. -/
theorem natCard_finrank_eq_and_le_finrank_inf_eq_partialQ (S : Submodule F V) {k : ℕ}
    (hS : Module.finrank F S = k) (i η : ℕ) :
    (Nat.card {B : Submodule F V //
        Module.finrank F B = i ∧ η + 1 ≤ Module.finrank F ↥(B ⊓ S)} : ℤ) =
      partialQ (Nat.card F) (Module.finrank F V) i k η := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F; cases nonempty_fintype V; classical
  let allI := Finset.univ.filter fun B : Submodule F V ↦ Module.finrank F B = i
  let highU := Finset.univ.filter fun U : Submodule F V ↦ U ≤ S ∧ η + 1 ≤ Module.finrank F U
  let g (ℓ : ℕ) : ℤ := ∑ b ∈ Finset.Icc ℓ k, ((qBinom (Nat.card F) (k - ℓ) (b - ℓ) : ℕ) : ℤ) *
    (if b ≤ i then ((qBinom (Nat.card F) (Module.finrank F V - b) (i - b) : ℕ) : ℤ) else 0) *
    mobiusWeight (Nat.card F) ℓ b
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    show ((Finset.univ.filter fun B : Submodule F V ↦
        Module.finrank F B = i ∧ η + 1 ≤ Module.finrank F ↥(B ⊓ S)).card : ℤ) =
        ∑ U ∈ highU, ∑ B ∈ allI, (if B ⊓ S = U then (1 : ℤ) else 0) by
      rw [Finset.sum_comm]
      simp_rw [show ∀ B : Submodule F V, ∑ U ∈ highU, (if B ⊓ S = U then (1 : ℤ) else 0) =
          if η + 1 ≤ Module.finrank F ↥(B ⊓ S) then 1 else 0 from fun B ↦ by
        rw [Finset.sum_ite_eq highU (B ⊓ S)]; simp [highU, inf_le_right], Finset.sum_boole]
      congr 2; ext B; simp [allI],
    Finset.sum_congr rfl (g := fun U : Submodule F V ↦ g (Module.finrank F U)) fun U hU ↦ by
      let midT := Finset.univ.filter fun T : Submodule F V ↦ U ≤ T ∧ T ≤ S
      let hfun (b : ℕ) : ℤ :=
        (if b ≤ i then ((qBinom (Nat.card F) (Module.finrank F V - b) (i - b) : ℕ) : ℤ) else 0) *
          mobiusWeight (Nat.card F) (Module.finrank F U) b
      rw [Finset.sum_congr rfl (g := fun B ↦ ∑ T ∈ midT, if T ≤ B then
            mobiusWeight (Nat.card F) (Module.finrank F U) (Module.finrank F T) else 0)
          (fun B _ ↦ by
            rw [← sum_mobius_finrank_inf_eq, ← Finset.sum_filter]
            congr 1; ext T; simp [midT, and_assoc]), Finset.sum_comm,
        Finset.sum_congr rfl (g := fun T : Submodule F V ↦ hfun (Module.finrank F T)) fun T _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            show allI.filter (fun B ↦ T ≤ B) = Finset.univ.filter
              (fun B : Submodule F V ↦ Module.finrank F B = i ∧ T ≤ B) by ext B; simp [allI],
            card_finrank_eq_and_le T i]; dsimp only [hfun]; split_ifs <;> simp]
      dsimp only [midT]
      rw [sum_filter_le_and_le_of_finrank (Finset.mem_filter.mp hU).2.1 hS hfun]
      exact Finset.sum_congr rfl fun b _ ↦ by dsimp only [g, hfun]; ring]
  dsimp only [highU]; rw [sum_filter_le_and_ge_of_finrank hS η g, partialQ_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  dsimp only [g, mobiusWeight]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Subspace-lattice Möbius-inversion formula for the number of $i$-dimensional subspaces of $V$
meeting two fixed disjoint $k$-dimensional subspaces $S, S' \le V$ each in dimension at least
$\eta + 1$. -/
theorem natCard_finrank_eq_and_le_finrank_inf_both_eq_omegaQ (S S' : Submodule F V) {k : ℕ}
    (hS : Module.finrank F S = k) (hS' : Module.finrank F S' = k) (hdisj : Disjoint S S')
    (i η : ℕ) :
    (Nat.card {B : Submodule F V //
        Module.finrank F B = i ∧
          η + 1 ≤ Module.finrank F ↥(B ⊓ S) ∧ η + 1 ≤ Module.finrank F ↥(B ⊓ S')} : ℤ) =
      omegaQ (Nat.card F) (Module.finrank F V) i k η := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F; cases nonempty_fintype V; classical
  let allI := Finset.univ.filter fun B : Submodule F V ↦ Module.finrank F B = i
  let high (X : Submodule F V) :=
    Finset.univ.filter fun U : Submodule F V ↦ U ≤ X ∧ η + 1 ≤ Module.finrank F U
  let g (ℓ ℓ' : ℕ) : ℤ := ∑ r' ∈ Finset.Icc ℓ k, ∑ s' ∈ Finset.Icc ℓ' k,
    ((qBinom (Nat.card F) (k - ℓ) (r' - ℓ) : ℕ) : ℤ) *
      ((qBinom (Nat.card F) (k - ℓ') (s' - ℓ') : ℕ) : ℤ) *
      (if r' + s' ≤ i then
        ((qBinom (Nat.card F) (Module.finrank F V - r' - s') (i - r' - s') : ℕ) : ℤ) else 0) *
      mobiusWeight (Nat.card F) ℓ r' * mobiusWeight (Nat.card F) ℓ' s'
  let outerU (ℓ : ℕ) : ℤ :=
    ∑ ℓ' ∈ Finset.Icc (η + 1) k, ((qBinom (Nat.card F) k ℓ' : ℕ) : ℤ) * g ℓ ℓ'
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    show ((Finset.univ.filter fun B : Submodule F V ↦ Module.finrank F B = i ∧
        η + 1 ≤ Module.finrank F ↥(B ⊓ S) ∧ η + 1 ≤ Module.finrank F ↥(B ⊓ S')).card : ℤ) =
        ∑ U ∈ high S, ∑ U' ∈ high S', ∑ B ∈ allI,
          (if B ⊓ S = U then (1 : ℤ) else 0) * (if B ⊓ S' = U' then (1 : ℤ) else 0) by
      rw [show ((Finset.univ.filter fun B : Submodule F V ↦ Module.finrank F B = i ∧
          η + 1 ≤ Module.finrank F ↥(B ⊓ S) ∧ η + 1 ≤ Module.finrank F ↥(B ⊓ S')).card : ℤ) =
          ∑ B ∈ allI, (∑ U ∈ high S, if B ⊓ S = U then (1 : ℤ) else 0) *
            (∑ U' ∈ high S', if B ⊓ S' = U' then (1 : ℤ) else 0) by
        simp_rw [show ∀ B : Submodule F V,
            (∑ U ∈ high S, if B ⊓ S = U then (1 : ℤ) else 0) *
                (∑ U' ∈ high S', if B ⊓ S' = U' then (1 : ℤ) else 0) =
              if η + 1 ≤ Module.finrank F ↥(B ⊓ S) ∧ η + 1 ≤ Module.finrank F ↥(B ⊓ S')
              then 1 else 0 from fun B ↦ by
          rw [Finset.sum_ite_eq (high S) (B ⊓ S), Finset.sum_ite_eq (high S') (B ⊓ S')]
          simp only [high, Finset.mem_filter, Finset.mem_univ, true_and, inf_le_right]
          split_ifs <;> simp_all, Finset.sum_boole]
        congr 2; ext B; simp [allI]]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
    Finset.sum_congr rfl fun (U : Submodule F V) hU ↦ Finset.sum_congr rfl
        (g := fun U' : Submodule F V ↦ g (Module.finrank F U) (Module.finrank F U'))
        fun U' hU' ↦ by
      let mid (A X : Submodule F V) := Finset.univ.filter fun T : Submodule F V ↦ A ≤ T ∧ T ≤ X
      let term (r' s' : ℕ) : ℤ :=
        (if r' + s' ≤ i then
            ((qBinom (Nat.card F) (Module.finrank F V - r' - s') (i - r' - s') : ℕ) : ℤ) else 0) *
          mobiusWeight (Nat.card F) (Module.finrank F U) r' *
          mobiusWeight (Nat.card F) (Module.finrank F U') s'
      rw [Finset.sum_congr rfl (g := fun B ↦ ∑ T ∈ mid U S, ∑ T' ∈ mid U' S', if T ⊔ T' ≤ B then
            mobiusWeight (Nat.card F) (Module.finrank F U) (Module.finrank F T) *
              mobiusWeight (Nat.card F) (Module.finrank F U') (Module.finrank F T') else 0)
          (fun B _ ↦ by
            rw [← sum_mobius_finrank_inf_eq, ← sum_mobius_finrank_inf_eq,
              show (Finset.univ.filter fun T : Submodule F V ↦ U ≤ T ∧ T ≤ S ∧ T ≤ B) =
                (mid U S).filter (· ≤ B) by ext T; simp [mid, and_assoc],
              show (Finset.univ.filter fun T' : Submodule F V ↦ U' ≤ T' ∧ T' ≤ S' ∧ T' ≤ B) =
                (mid U' S').filter (· ≤ B) by ext T'; simp [mid, and_assoc]]
            simp_rw [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun T' _ ↦ ?_
            simp only [sup_le_iff]; split_ifs <;> simp_all),
        Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
        Finset.sum_congr rfl fun (T : Submodule F V) hT ↦ Finset.sum_congr rfl
          (g := fun T' : Submodule F V ↦ term (Module.finrank F T) (Module.finrank F T'))
          fun T' hT' ↦ by
            simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hT hT'
            have hdim_sup : Module.finrank F ↥(T ⊔ T') =
                Module.finrank F T + Module.finrank F T' := by
              have := Submodule.finrank_sup_add_finrank_inf_eq T T'
              rw [(hdisj.mono hT.2 hT'.2).eq_bot, finrank_bot, add_zero] at this; exact this
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
              show allI.filter (fun B ↦ T ⊔ T' ≤ B) =
                Finset.univ.filter (fun B : Submodule F V ↦ Module.finrank F B = i ∧ T ⊔ T' ≤ B)
                by ext B; simp [allI],
              card_finrank_eq_and_le (T ⊔ T') i, hdim_sup, ← Nat.sub_sub, ← Nat.sub_sub]
            dsimp only [term]; split_ifs <;> ring]
      let outerT (r' : ℕ) : ℤ := ∑ s' ∈ Finset.Icc (Module.finrank F U') k,
        ((qBinom (Nat.card F) (k - Module.finrank F U') (s' - Module.finrank F U') : ℕ) : ℤ) *
          term r' s'
      rw [Finset.sum_congr rfl (g := fun T : Submodule F V ↦ outerT (Module.finrank F T))
          fun T _ ↦ sum_filter_le_and_le_of_finrank (Finset.mem_filter.mp hU').2.1 hS'
            (fun s' ↦ term (Module.finrank F T) s')]
      dsimp only [mid]
      rw [sum_filter_le_and_le_of_finrank (Finset.mem_filter.mp hU).2.1 hS outerT]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      dsimp only [g, outerT, term]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s' _ ↦ by ring,
    Finset.sum_congr rfl (g := fun U : Submodule F V ↦ outerU (Module.finrank F U)) fun U _ ↦
      sum_filter_le_and_ge_of_finrank hS' η (fun ℓ' ↦ g (Module.finrank F U) ℓ')]
  dsimp only [high]; rw [sum_filter_le_and_ge_of_finrank hS η outerU, omegaQ_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  dsimp only [outerU]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  dsimp only [g]; rw [← mul_assoc]; congr 1
  refine Finset.sum_congr rfl fun r' hr' ↦ Finset.sum_congr rfl fun s' hs' ↦ ?_
  rw [Finset.mem_Icc] at hr' hs'
  rw [mobiusWeight, mobiusWeight, show r' + s' - ℓ - ℓ' = (r' - ℓ) + (s' - ℓ') by omega,
    pow_add, pow_add]; ring

/-- Over a finite field, $\partial_q(n, i, \dim_F S, \eta) = \delta_q(n, i, \dim_F S, \eta)$ for
every subspace $S \le V$. -/
theorem partialQ_eq_deltaQ_submodule (S : Submodule F V) (i η : ℕ) :
    partialQ (Nat.card F) (Module.finrank F V) i (Module.finrank F S) η =
      (deltaQ (Nat.card F) (Module.finrank F V) i (Module.finrank F S) η : ℤ) := by
  rw [← natCard_finrank_eq_and_le_finrank_inf_eq_partialQ S rfl i η,
    natCard_finrank_eq_and_le_finrank_inf S i η]

end SubspaceMobius

private lemma polynomial_eq_zero_of_eval_prime {P : Polynomial ℤ}
    (h : ∀ p : ℕ, p.Prime → P.eval (p : ℤ) = 0) : P = 0 := by
  by_contra hP
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (P.roots.toFinset.sup Int.natAbs + 1)
  have hle : Int.natAbs (p : ℤ) ≤ P.roots.toFinset.sup Int.natAbs := Finset.le_sup <|
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (Polynomial.IsRoot.def.mpr (h p hp)))
  rw [Int.natAbs_natCast] at hle; omega

private lemma partialQ_eq_qBinom_sub_sum_int (q n i k η : ℕ) (hk : k ≤ n) :
    partialQ q n i k η =
      ((qBinom q n i : ℕ) : ℤ) -
        ∑ h ∈ Finset.range (η + 1), (evasiveSliceCount q n i k h : ℤ) := by
  let P₁ : Polynomial ℤ :=
    ∑ ℓ ∈ Finset.Icc (η + 1) k, ∑ b ∈ Finset.Icc ℓ k,
      qBinom Polynomial.X k ℓ * qBinom Polynomial.X (k - ℓ) (b - ℓ) *
        (if b ≤ i then qBinom Polynomial.X (n - b) (i - b) else 0) *
        (-1 : Polynomial ℤ) ^ (b - ℓ) * Polynomial.X ^ ((b - ℓ).choose 2)
  let P₂ : Polynomial ℤ :=
    qBinom Polynomial.X n i - ∑ h ∈ Finset.range (η + 1), if h ≤ i then
      Polynomial.X ^ ((k - h) * (i - h)) * qBinom Polynomial.X (n - k) (i - h) *
        qBinom Polynomial.X k h else 0
  let ev (m : ℕ) := Polynomial.evalRingHom (m : ℤ)
  have hevX (m : ℕ) : ev m Polynomial.X = (m : ℤ) := Polynomial.eval_X
  have hqcast (m a c : ℕ) : qBinom (m : ℤ) a c = ((qBinom m a c : ℕ) : ℤ) :=
    (RingHom.map_qBinom (Nat.castRingHom ℤ) m a c).symm
  have heval₁ (m : ℕ) : P₁.eval (m : ℤ) = partialQ m n i k η := by
    change ev m P₁ = _; simp only [P₁, map_sum, map_mul, map_pow, map_neg, map_one,
      RingHom.map_qBinom, hevX, partialQ_def]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b ≤ i
    · simp only [hb, ↓reduceIte, RingHom.map_qBinom, hevX, hqcast]
    · simp only [hb, ↓reduceIte, map_zero, mul_zero, zero_mul]
  have heval₂ (m : ℕ) : P₂.eval (m : ℤ) = ((qBinom m n i : ℕ) : ℤ) -
      ∑ h ∈ Finset.range (η + 1), (evasiveSliceCount m n i k h : ℤ) := by
    change ev m P₂ = _; simp only [P₂, map_sub, map_sum, RingHom.map_qBinom, hevX, hqcast]
    congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hh : h ≤ i
    · simp only [hh, ↓reduceIte, evasiveSliceCount_of_le _ _ _ _ hh, map_mul, map_pow,
        RingHom.map_qBinom, hevX, hqcast, Nat.cast_mul, Nat.cast_pow]
    · simp only [hh, ↓reduceIte, map_zero, evasiveSliceCount_of_gt _ _ _ _ (Nat.lt_of_not_ge hh),
        Nat.cast_zero]
  have hPeq : P₁ = P₂ := sub_eq_zero.mp <| polynomial_eq_zero_of_eval_prime fun p hp ↦ by
    have : Fact p.Prime := ⟨hp⟩
    rw [Polynomial.eval_sub, heval₁ p, heval₂ p, sub_eq_zero]
    have hfn : Module.finrank (ZMod p) (Fin n → ZMod p) = n := Module.finrank_fin_fun (ZMod p)
    obtain ⟨S, -, hS⟩ := Submodule.exists_le_and_finrank_eq
      (⊤ : Submodule (ZMod p) (Fin n → ZMod p)) (h := k) (by rw [finrank_top, hfn]; exact hk)
    have hEq := partialQ_eq_deltaQ_submodule S i η
    have hle := sum_evasiveSliceCount_le_qBinom S i η
    rw [Nat.card_zmod, hfn, hS] at hEq hle
    rw [hEq, deltaQ_def, Nat.cast_sub hle, Nat.cast_sum]
  simpa only [heval₁, heval₂] using congrArg (Polynomial.eval (q : ℤ)) hPeq

private lemma evasiveSliceCount_eq_zero_of_lt_k {q n i k h : ℕ} (hhk : k < h) :
    evasiveSliceCount q n i k h = 0 := by
  by_cases hi : h ≤ i
  · rw [evasiveSliceCount_of_le _ _ _ _ hi, qBinom_eq_zero_of_lt q hhk, mul_zero]
  · exact evasiveSliceCount_of_gt _ _ _ _ (Nat.lt_of_not_ge hi)

/-- For any $q \in \mathbb{N}$ and $k \le n$, the Möbius-inversion sum $\partial_q(n, i, k, \eta)$
equals $\delta_q(n, i, k, \eta)$. -/
theorem partialQ_eq_deltaQ {q n i k η : ℕ} (hk : k ≤ n) :
    partialQ q n i k η = (deltaQ q n i k η : ℤ) := by
  have htot := partialQ_eq_qBinom_sub_sum_int q n i k k hk
  rw [partialQ_eq_zero_of_k_le q n i k k le_rfl] at htot
  have hfull : ∑ h ∈ Finset.range (k + 1), evasiveSliceCount q n i k h = qBinom q n i := by
    exact_mod_cast (show (∑ h ∈ Finset.range (k + 1), (evasiveSliceCount q n i k h : ℤ)) =
      ((qBinom q n i : ℕ) : ℤ) by omega)
  have hle : ∑ h ∈ Finset.range (η + 1), evasiveSliceCount q n i k h ≤ qBinom q n i := by
    rw [← hfull]
    by_cases hηk : η ≤ k
    · exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hηk))
    · rw [Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ η + 1))]
      exact fun h _ hnot ↦
        evasiveSliceCount_eq_zero_of_lt_k (by rw [Finset.mem_range] at hnot; omega)
  rw [partialQ_eq_qBinom_sub_sum_int q n i k η hk, deltaQ_def, Nat.cast_sub hle, Nat.cast_sum]

/-- Identity $\mathrm{LB}_{\eta, \mathrm{Gev}} = \mathrm{LB}_\eta$ whenever $k \le n$. -/
theorem lbGev_eq_evasiveLowerBound {q n i k η : ℕ} (hk : k ≤ n) :
    lbGev q n i k η = evasiveLowerBound q n i k η := by
  rw [lbGev_def, evasiveLowerBound_def, partialQ_eq_deltaQ hk]

/-- Nonnegativity of $\partial_q(n, i, k, \eta)$ whenever $k \le n$. -/
theorem partialQ_nonneg {q n i k η : ℕ} (hk : k ≤ n) : 0 ≤ partialQ q n i k η := by
  rw [partialQ_eq_deltaQ hk]; exact Nat.cast_nonneg _

/-- Any single intersection slice count at dimension $h \ge \eta + 1$ is bounded above by
$\partial_q(n, i, k, \eta)$ whenever $k \le n$. -/
theorem evasiveSliceCount_le_partialQ {q n i k η h : ℕ} (hk : k ≤ n) (hh : η + 1 ≤ h) :
    (evasiveSliceCount q n i k h : ℤ) ≤ partialQ q n i k η := by
  by_cases hhk : h ≤ k
  · have htot := partialQ_eq_qBinom_sub_sum_int q n i k k hk
    rw [partialQ_eq_zero_of_k_le q n i k k le_rfl] at htot
    rw [partialQ_eq_qBinom_sub_sum_int q n i k η hk]
    have hsplit := Finset.sum_sdiff (Finset.range_mono (by omega : η + 1 ≤ k + 1))
      (f := fun m ↦ (evasiveSliceCount q n i k m : ℤ))
    have := Finset.single_le_sum (s := Finset.range (k + 1) \ Finset.range (η + 1)) (a := h)
      (f := fun m ↦ (evasiveSliceCount q n i k m : ℤ)) (fun m _ ↦ Nat.cast_nonneg _)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), by rw [Finset.mem_range]; omega⟩)
    omega
  · rw [evasiveSliceCount_eq_zero_of_lt_k (by omega), Nat.cast_zero]; exact partialQ_nonneg hk

private lemma exists_disjoint_submodules_finrank_eq {F : Type*} [Field F] {n k : ℕ}
    (hk : 2 * k ≤ n) :
    ∃ S S' : Submodule F (Fin n → F),
      Module.finrank F S = k ∧ Module.finrank F S' = k ∧ Disjoint S S' := by
  have hfn : Module.finrank F (Fin n → F) = n := Module.finrank_fin_fun F
  obtain ⟨S, -, hS⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F (Fin n → F)) (h := k)
    (by rw [finrank_top, hfn]; omega)
  obtain ⟨S', hS'dim, hS'inf⟩ := Submodule.exists_finrank_eq_add_and_inf_eq S ⊥ bot_le
    (d := k) (by rw [hfn, hS]; omega)
  rw [finrank_bot, zero_add] at hS'dim
  exact ⟨S, S', hS, hS'dim, disjoint_iff.mpr (by rw [inf_comm]; exact hS'inf)⟩

/-- Nonnegativity of $\omega_q(|F|, n, i, k, \eta)$ over a finite field $F$ whenever
$2 k \le n$. -/
theorem omegaQ_nonneg {F : Type*} [Field F] [Finite F] {n i k η : ℕ} (hk : 2 * k ≤ n) :
    0 ≤ omegaQ (Nat.card F) n i k η := by
  obtain ⟨S, S', hS, hS', hdisj⟩ := exists_disjoint_submodules_finrank_eq (F := F) hk
  have hEq := natCard_finrank_eq_and_le_finrank_inf_both_eq_omegaQ S S' hS hS' hdisj i η
  rw [Module.finrank_fin_fun F] at hEq; rw [← hEq]; exact Nat.cast_nonneg _

/-- Upper bound $\omega_q(|F|, n, i, k, \eta) \le \binom{k}{\eta + 1}_q^2
\binom{n - 2(\eta + 1)}{i - 2(\eta + 1)}_q$ over a finite field $F$ when $2 k \le n$ and
$2 (\eta + 1) \le i$. -/
theorem omegaQ_le_qBinom_sq_mul_qBinom {F : Type*} [Field F] [Finite F] {n i k η : ℕ}
    (hk : 2 * k ≤ n) (hi : 2 * (η + 1) ≤ i) :
    omegaQ (Nat.card F) n i k η ≤
      ((qBinom (Nat.card F) k (η + 1) : ℕ) : ℤ) ^ 2 *
        ((qBinom (Nat.card F) (n - 2 * (η + 1)) (i - 2 * (η + 1)) : ℕ) : ℤ) := by
  obtain ⟨S, S', hS, hS', hdisj⟩ := exists_disjoint_submodules_finrank_eq (F := F) hk
  have hfn : Module.finrank F (Fin n → F) = n := Module.finrank_fin_fun F
  have hEq := natCard_finrank_eq_and_le_finrank_inf_both_eq_omegaQ S S' hS hS' hdisj i η
  rw [hfn] at hEq; rw [← hEq]
  have : Finite (Fin n → F) := Module.finite_of_finite F
  cases nonempty_fintype F; cases nonempty_fintype (Fin n → F); classical
  let sub (X : Submodule F (Fin n → F)) :=
    Finset.univ.filter fun W : Submodule F (Fin n → F) ↦ W ≤ X ∧ Module.finrank F W = η + 1
  let fiber (p : Submodule F (Fin n → F) × Submodule F (Fin n → F)) :=
    Finset.univ.filter fun B : Submodule F (Fin n → F) ↦ Module.finrank F B = i ∧ p.1 ⊔ p.2 ≤ B
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact_mod_cast show (Finset.univ.filter fun B : Submodule F (Fin n → F) ↦
        Module.finrank F B = i ∧
        η + 1 ≤ Module.finrank F ↥(B ⊓ S) ∧ η + 1 ≤ Module.finrank F ↥(B ⊓ S')).card ≤
      qBinom (Nat.card F) k (η + 1) ^ 2 *
        qBinom (Nat.card F) (n - 2 * (η + 1)) (i - 2 * (η + 1)) from
    calc _ ≤ ((sub S ×ˢ sub S').biUnion fiber).card := Finset.card_le_card fun B hB ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
          obtain ⟨W, hW, hWd⟩ := Submodule.exists_le_and_finrank_eq (B ⊓ S) hB.2.1
          obtain ⟨W', hW', hW'd⟩ := Submodule.exists_le_and_finrank_eq (B ⊓ S') hB.2.2
          refine Finset.mem_biUnion.mpr ⟨(W, W'), Finset.mem_product.mpr ?_, ?_⟩
          · simp only [sub, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨hW.trans inf_le_right, hWd⟩, ⟨hW'.trans inf_le_right, hW'd⟩⟩
          · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hB.1, sup_le (hW.trans inf_le_left) (hW'.trans inf_le_left)⟩
      _ ≤ ∑ p ∈ sub S ×ˢ sub S', (fiber p).card := Finset.card_biUnion_le
      _ = ∑ _p ∈ sub S ×ˢ sub S', qBinom (Nat.card F) (n - 2 * (η + 1)) (i - 2 * (η + 1)) :=
          Finset.sum_congr rfl fun p hp ↦ by
            rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
            simp only [sub, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
            have hdimW : Module.finrank F ↥(p.1 ⊔ p.2) = 2 * (η + 1) := by
              have := Submodule.finrank_sup_add_finrank_inf_eq p.1 p.2
              rw [(hdisj.mono hp1.1 hp2.1).eq_bot, finrank_bot, add_zero, hp1.2, hp2.2] at this
              omega
            dsimp only [fiber]
            rw [card_finrank_eq_and_le (p.1 ⊔ p.2) i, hdimW, hfn]; simp only [hi, ↓reduceIte]
      _ = _ := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_product,
            Submodule.card_le_and_finrank_eq S (η + 1),
            Submodule.card_le_and_finrank_eq S' (η + 1), hS, hS', ← Nat.card_eq_fintype_card, sq]

/-! ### 3. Cauchy–Schwarz upper bound, bound chain, and probability inequalities -/

/-- Denominator positivity in $\mathrm{UB}_{\eta, \mathrm{Gev}}$ whenever $q \ge 2$,
$1 \le k \le n$, $\partial_q(n, i, k, \eta) > 0$, and $\omega_q(n, i, k, \eta) \ge 0$. -/
theorem ubGev_denom_pos {q n i k η : ℕ} (hq : 2 ≤ q) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hp : 0 < partialQ q n i k η) (hω : 0 ≤ omegaQ q n i k η) :
    0 < (partialQ q n i k η : ℚ) +
      ((((q ^ n - 1) / (q ^ k - 1) : ℕ) : ℚ) - 1) * (omegaQ q n i k η : ℚ) := by
  have hqk : 0 < q ^ k - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) (by omega))
  have hdiv : (1 : ℚ) ≤ (((q ^ n - 1) / (q ^ k - 1) : ℕ) : ℚ) := by
    have := Nat.sub_le_sub_right (Nat.pow_le_pow_right (n := q) (by omega) hkn) 1
    exact_mod_cast (Nat.le_div_iff_mul_le hqk).mpr (by omega)
  linarith [show (0 : ℚ) < (partialQ q n i k η : ℚ) by exact_mod_cast hp,
    mul_nonneg (sub_nonneg.mpr hdiv) (show (0 : ℚ) ≤ (omegaQ q n i k η : ℚ) by exact_mod_cast hω)]

section PartialSpreadUpperBound

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma natCard_isEvasive_add_not (G : Set (Submodule F V)) (i η : ℕ) :
    Nat.card {B : Submodule F V // Module.finrank F B = i ∧ IsEvasive G η B} +
        Nat.card {B : Submodule F V // Module.finrank F B = i ∧ ¬ IsEvasive G η B} =
      qBinom (Nat.card F) (Module.finrank F V) i := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F; cases nonempty_fintype V; classical
  rw [← Submodule.natCard_finrank_eq (F := F) (V := V) i]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun B h₁ h₂ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂; exact h₂.2 h₁.2)]
  congr 1; ext B
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto

/-- Cauchy–Schwarz upper bound on the number of $(\mathcal{G}, \eta)$-evasive $i$-dimensional
subspaces for any partial $k$-spread $\mathcal{G}$ of $V$. -/
theorem partialSpread_ub_ge {G : Set (Submodule F V)} {k : ℕ}
    (hG : Projectivization.IsPartialSpread k G) (i η : ℕ) :
    (Nat.card {B : Submodule F V // Module.finrank F B = i ∧ IsEvasive G η B} : ℚ) ≤
      ((qBinom (Nat.card F) (Module.finrank F V) i : ℕ) : ℚ) -
        ((G.ncard : ℚ) * (partialQ (Nat.card F) (Module.finrank F V) i k η : ℚ) ^ 2) /
          ((partialQ (Nat.card F) (Module.finrank F V) i k η : ℚ) +
            ((G.ncard : ℚ) - 1) * (omegaQ (Nat.card F) (Module.finrank F V) i k η : ℚ)) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F; cases nonempty_fintype V; classical
  set U_card := Nat.card {B : Submodule F V // Module.finrank F B = i ∧ ¬ IsEvasive G η B}
  set dp := partialQ (Nat.card F) (Module.finrank F V) i k η
  set om := omegaQ (Nat.card F) (Module.finrank F V) i k η
  suffices hU : ((G.ncard : ℚ) * (dp : ℚ) ^ 2) /
      ((dp : ℚ) + ((G.ncard : ℚ) - 1) * (om : ℚ)) ≤ (U_card : ℚ) by
    have hq : (Nat.card {B : Submodule F V // Module.finrank F B = i ∧ IsEvasive G η B} : ℚ) +
        (U_card : ℚ) = ((qBinom (Nat.card F) (Module.finrank F V) i : ℕ) : ℚ) := by
      exact_mod_cast natCard_isEvasive_add_not G i η
    linarith
  have hGfin : G.Finite := Set.toFinite G; let Gs := hGfin.toFinset
  have hGs_card : Gs.card = G.ncard := (Set.ncard_eq_toFinset_card G hGfin).symm
  by_cases hdp0 : dp = 0
  · rw [hdp0]; simp
  by_cases hm0 : Gs.card = 0
  · rw [← hGs_card, hm0]; simp
  let bad (S : Submodule F V) := Finset.univ.filter fun B : Submodule F V ↦
    Module.finrank F B = i ∧ η + 1 ≤ Module.finrank F ↥(B ⊓ S)
  let U := Finset.univ.filter fun B : Submodule F V ↦ Module.finrank F B = i ∧ ¬ IsEvasive G η B
  have hbad_card : ∀ S ∈ Gs, ((bad S).card : ℤ) = dp := fun S hS ↦ by
    have hEq := natCard_finrank_eq_and_le_finrank_inf_eq_partialQ S
      (hG.1 S (hGfin.mem_toFinset.mp hS)) i η
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hEq
  have hdp_pos : 0 < dp := by
    obtain ⟨S₀, hS₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm0)
    have : 0 ≤ dp := by rw [← hbad_card S₀ hS₀]; exact Nat.cast_nonneg _
    omega
  have hboth_card : ∀ S ∈ Gs, ∀ S' ∈ Gs, S ≠ S' → ((bad S ∩ bad S').card : ℤ) = om :=
    fun S hS S' hS' hne ↦ by
      have hSmem := hGfin.mem_toFinset.mp hS; have hS'mem := hGfin.mem_toFinset.mp hS'
      have hEq := natCard_finrank_eq_and_le_finrank_inf_both_eq_omegaQ S S'
        (hG.1 S hSmem) (hG.1 S' hS'mem) (hG.2 hSmem hS'mem hne) i η
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hEq
      rwa [show bad S ∩ bad S' = Finset.univ.filter (fun B : Submodule F V ↦
          Module.finrank F B = i ∧ η + 1 ≤ Module.finrank F ↥(B ⊓ S) ∧
            η + 1 ≤ Module.finrank F ↥(B ⊓ S')) by
        ext B; simp only [bad, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto]
  have hden_pos : (0 : ℚ) < (dp : ℚ) + ((G.ncard : ℚ) - 1) * (om : ℚ) := by
    rw [← hGs_card]
    by_cases hm1 : Gs.card = 1
    · rw [hm1]; simp only [Nat.cast_one, sub_self, zero_mul, add_zero]; exact_mod_cast hdp_pos
    · obtain ⟨S₁, hS₁, S₂, hS₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Gs.card)
      have hom : (0 : ℚ) ≤ (om : ℚ) := by
        exact_mod_cast (by rw [← hboth_card S₁ hS₁ S₂ hS₂ hne]; exact Nat.cast_nonneg _ : 0 ≤ om)
      have hm1' : (1 : ℚ) ≤ (Gs.card : ℚ) := by exact_mod_cast (by omega : 1 ≤ Gs.card)
      linarith [show (0 : ℚ) < (dp : ℚ) by exact_mod_cast hdp_pos,
        mul_nonneg (sub_nonneg.mpr hm1') hom]
  have hbad_sub : ∀ S ∈ Gs, bad S ⊆ U := fun S hS B hB ↦ by
    simp only [bad, U, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
    exact ⟨hB.1, fun hev ↦ by have := isEvasive_iff.mp hev S (hGfin.mem_toFinset.mp hS); omega⟩
  let c : Submodule F V → ℚ := fun B ↦ ∑ S ∈ Gs, if B ∈ bad S then (1 : ℚ) else 0
  have hsum_ind : ∀ A ⊆ U, ∑ B ∈ U, (if B ∈ A then (1 : ℚ) else 0) = (A.card : ℚ) := fun A hA ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA]
  have hmoment1 : ∑ B ∈ U, c B = (Gs.card : ℚ) * (dp : ℚ) := by
    dsimp only [c]; rw [Finset.sum_comm, Finset.sum_congr rfl (g := fun _ ↦ (dp : ℚ))
      fun S hS ↦ by rw [hsum_ind _ (hbad_sub S hS)]; exact_mod_cast hbad_card S hS,
      Finset.sum_const, nsmul_eq_mul]
  have hmoment2 : ∑ B ∈ U, (c B) ^ 2 =
      (Gs.card : ℚ) * ((dp : ℚ) + ((Gs.card : ℚ) - 1) * (om : ℚ)) := by
    simp_rw [show ∀ B : Submodule F V, (c B) ^ 2 =
        ∑ S ∈ Gs, ∑ S' ∈ Gs, if B ∈ bad S ∩ bad S' then (1 : ℚ) else 0 from fun B ↦ by
      dsimp only [c]; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S' _ ↦ ?_
      simp only [Finset.mem_inter]; split_ifs <;> simp_all]
    rw [Finset.sum_comm, Finset.sum_congr rfl (g := fun S ↦
        ∑ S' ∈ Gs, ((bad S ∩ bad S').card : ℚ)) fun S hS ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun S' _ ↦
        hsum_ind _ (Finset.inter_subset_left.trans (hbad_sub S hS)),
      Finset.sum_congr rfl (g := fun _ ↦ (dp : ℚ) + ((Gs.card : ℚ) - 1) * (om : ℚ)) fun S hS ↦ by
        rw [← Finset.add_sum_erase Gs _ hS, Finset.inter_self,
          show ((bad S).card : ℚ) = (dp : ℚ) by exact_mod_cast hbad_card S hS,
          Finset.sum_congr rfl (g := fun _ ↦ (om : ℚ)) fun S' hS' ↦ by
            rcases Finset.mem_erase.mp hS' with ⟨hne, hS'm⟩
            exact_mod_cast hboth_card S hS S' hS'm hne.symm,
          Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hS,
          Nat.cast_sub (Finset.one_le_card.mpr ⟨S, hS⟩), Nat.cast_one],
      Finset.sum_const, nsmul_eq_mul]
  have hcs : (∑ B ∈ U, c B) ^ 2 ≤ (U.card : ℚ) * ∑ B ∈ U, (c B) ^ 2 := sq_sum_le_card_mul_sum_sq
  have hUeq : U.card = U_card := by
    dsimp only [U_card, U]; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hmoment1, hmoment2, hGs_card, hUeq] at hcs; rw [div_le_iff₀ hden_pos]
  exact le_of_mul_le_mul_left (by linarith [hcs] :
    (G.ncard : ℚ) * ((G.ncard : ℚ) * (dp : ℚ) ^ 2) ≤
      (G.ncard : ℚ) * ((U_card : ℚ) * ((dp : ℚ) + ((G.ncard : ℚ) - 1) * (om : ℚ))))
    (by rw [← hGs_card]; exact_mod_cast Nat.pos_of_ne_zero hm0)

end PartialSpreadUpperBound

section DesarguesianBounds

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] [FiniteDimensional F E]

omit [Finite F] in
private lemma finrank_intermediateField_le (K : IntermediateField F E) :
    Module.finrank F K ≤ Module.finrank F E := Submodule.finrank_le K.toSubmodule

/-- Cauchy–Schwarz upper bound $|S_{i, \eta}| \le \mathrm{UB}_{\eta, \mathrm{Gev}}$ on the
number of $(\boldsymbol{\mathcal{D}}, \eta)$-evasive $i$-dimensional subspaces of $E$. -/
theorem natCard_isDesarguesianEvasive_le_ubGev (K : IntermediateField F E) (i η : ℕ) :
    (Nat.card {B : Submodule F E //
        Module.finrank F B = i ∧ IsDesarguesianEvasive K η B} : ℚ) ≤
      ubGev (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η := by
  rw [ubGev_def, ← ncard_desarguesianSpread K,
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦
      isDesarguesianEvasive_def K η _)]
  exact partialSpread_ub_ge (isPartialSpread_desarguesianSpread K) i η

/-- Denominator positivity in $\mathrm{UB}_{\eta, \mathrm{Gev}}$ for the Desarguesian spread
whenever $\partial_q(n, i, k, \eta) > 0$. -/
theorem ubGev_denom_pos_desarguesian (K : IntermediateField F E) {i η : ℕ}
    (hp : 0 < partialQ (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η) :
    0 < (partialQ (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η : ℚ) +
      ((((Nat.card F ^ Module.finrank F E - 1) /
          (Nat.card F ^ Module.finrank F K - 1) : ℕ) : ℚ) - 1) *
        (omegaQ (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η : ℚ) := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  have hmul := Module.finrank_mul_finrank F K E
  have hr_pos : 0 < Module.finrank K E := Module.finrank_pos
  by_cases hr1 : Module.finrank K E = 1
  · have hkn : Module.finrank F K = Module.finrank F E := by rw [← hmul, hr1, mul_one]
    rw [hkn] at hp ⊢
    rw [Nat.div_self (Nat.sub_pos_of_lt (one_lt_pow₀ Finite.one_lt_card Module.finrank_pos.ne'))]
    simp only [Nat.cast_one, sub_self, zero_mul, add_zero]; exact_mod_cast hp
  · have h2k : 2 * Module.finrank F K ≤ Module.finrank F E := by
      have : 2 ≤ Module.finrank K E := by omega
      rw [← hmul]; nlinarith
    exact ubGev_denom_pos Finite.one_lt_card Module.finrank_pos (by omega) hp
      (omegaQ_nonneg (F := F) h2k)

/-- Upper bound $\mathrm{UB}_{\eta, \mathrm{Gev}} \le \binom{n}{i}_q$ whenever $q \ge 2$,
$1 \le k \le n$, and $\omega_q(n, i, k, \eta) \ge 0$. -/
theorem ubGev_le_qBinom {q n i k η : ℕ} (hq : 2 ≤ q) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hω : 0 ≤ omegaQ q n i k η) :
    ubGev q n i k η ≤ ((qBinom q n i : ℕ) : ℚ) := by
  rw [ubGev_def]; refine sub_le_self _ ?_
  by_cases hp0 : partialQ q n i k η = 0
  · simp [hp0]
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (ubGev_denom_pos hq hk1 hkn (lt_of_le_of_ne (partialQ_nonneg hkn) (Ne.symm hp0)) hω).le

/-- Upper bound $\mathrm{UB}_{\eta, \mathrm{Gev}} \le \binom{n}{i}_q$ for any Desarguesian
spread parameter tuple. -/
theorem ubGev_le_qBinom_desarguesian (K : IntermediateField F E) (i η : ℕ) :
    ubGev (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η ≤
      ((qBinom (Nat.card F) (Module.finrank F E) i : ℕ) : ℚ) := by
  rw [ubGev_def]; refine sub_le_self _ ?_
  by_cases hp0 : partialQ (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η = 0
  · simp [hp0]
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (ubGev_denom_pos_desarguesian K
        (lt_of_le_of_ne (partialQ_nonneg (finrank_intermediateField_le K)) (Ne.symm hp0))).le

/-- Full bound chain $\mathrm{LB}_{\eta, \mathrm{Gev}} = \mathrm{LB}_\eta \le |S_{i, \eta}| \le
\mathrm{UB}_{\eta, \mathrm{Gev}} \le \binom{n}{i}_q$ for the Desarguesian spread. -/
theorem evasiveLowerBound_le_natCard_le_ubGev_le_qBinom (K : IntermediateField F E) (i η : ℕ) :
    (lbGev (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η : ℚ) =
        (evasiveLowerBound (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η : ℚ) ∧
      (evasiveLowerBound (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η : ℚ) ≤
        (Nat.card {B : Submodule F E //
          Module.finrank F B = i ∧ IsDesarguesianEvasive K η B} : ℚ) ∧
      (Nat.card {B : Submodule F E //
          Module.finrank F B = i ∧ IsDesarguesianEvasive K η B} : ℚ) ≤
        ubGev (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η ∧
      ubGev (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η ≤
        ((qBinom (Nat.card F) (Module.finrank F E) i : ℕ) : ℚ) :=
  ⟨by exact_mod_cast lbGev_eq_evasiveLowerBound (finrank_intermediateField_le K),
    by exact_mod_cast evasiveLowerBound_le_natCard_isDesarguesianEvasive K i η,
    natCard_isDesarguesianEvasive_le_ubGev K i η, ubGev_le_qBinom_desarguesian K i η⟩

/-- Strict positivity $0 < \mathrm{LB}_{\eta, \mathrm{Gev}}$ for $[E : K] \ge 2$,
$1 \le \eta < \dim_F K$, $i \le 2 \eta + 1$, and $i \le \lfloor \eta n / (\eta + 1) \rfloor$. -/
theorem lbGev_pos {K : IntermediateField F E} (hr : 2 ≤ Module.finrank K E) {η i : ℕ}
    (hη0 : 1 ≤ η) (hηk : η < Module.finrank F K) (hi1 : i ≤ 2 * η + 1)
    (hi2 : i ≤ (η * Module.finrank F E) / (η + 1)) :
    0 < lbGev (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η := by
  rw [lbGev_eq_evasiveLowerBound (finrank_intermediateField_le K)]
  exact evasiveLowerBound_pos hr hη0 hηk hi1 hi2

/-- Collapse of the Gruica–Ravagnani upper and lower bounds $\mathrm{UB}_{\eta, \mathrm{Gev}} =
\mathrm{LB}_{\eta, \mathrm{Gev}}$ whenever $i \le 2 \eta + 1$. -/
theorem ubGev_eq_lbGev_of_le (q n i k η : ℕ) (hi : i ≤ 2 * η + 1) :
    ubGev q n i k η = (lbGev q n i k η : ℚ) := by
  rw [ubGev_def, lbGev_def, omegaQ_eq_zero_of_le q n i k η hi]
  simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_sub, Int.cast_natCast, Int.cast_mul]
  by_cases hp : (partialQ q n i k η : ℚ) = 0
  · simp [hp]
  · rw [sq, ← mul_assoc, mul_div_cancel_right₀ _ hp]

/-- Equality $\mathrm{UB}_{\eta, \mathrm{Gev}} = \mathrm{LB}_\eta$ whenever $k \le n$ and
$i \le 2 \eta + 1$. -/
theorem ubGev_eq_evasiveLowerBound_of_le {q n i k η : ℕ} (hk : k ≤ n) (hi : i ≤ 2 * η + 1) :
    ubGev q n i k η = (evasiveLowerBound q n i k η : ℚ) := by
  rw [ubGev_eq_lbGev_of_le q n i k η hi, lbGev_eq_evasiveLowerBound hk]

/-- Exactness $\mathrm{UB}_{\eta, \mathrm{Gev}} = |S_{i, \eta}|$ for the Desarguesian spread
whenever $i \le 2 \eta + 1$. -/
theorem ubGev_eq_natCard_isDesarguesianEvasive_of_le (K : IntermediateField F E) {i η : ℕ}
    (hi : i ≤ 2 * η + 1) :
    ubGev (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η =
      (Nat.card {B : Submodule F E //
        Module.finrank F B = i ∧ IsDesarguesianEvasive K η B} : ℚ) := by
  rw [ubGev_eq_evasiveLowerBound_of_le (finrank_intermediateField_le K) hi]
  exact_mod_cast evasiveLowerBound_eq_natCard_isDesarguesianEvasive_of_le K hi

/-- Rational upper bound on the probability that a uniformly random $i$-dimensional subspace of
$E$ is $(\boldsymbol{\mathcal{D}}, \eta)$-evasive. -/
theorem natCard_isDesarguesianEvasive_div_le_ubGev_div (K : IntermediateField F E) {i η : ℕ}
    (hi : i ≤ Module.finrank F E) :
    (Nat.card {B : Submodule F E //
          Module.finrank F B = i ∧ IsDesarguesianEvasive K η B} : ℚ) /
        (qBinom (Nat.card F) (Module.finrank F E) i : ℚ) ≤
      ubGev (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η /
        (qBinom (Nat.card F) (Module.finrank F E) i : ℚ) := by
  refine div_le_div_of_nonneg_right (natCard_isDesarguesianEvasive_le_ubGev K i η) ?_
  have h := (RingHom.map_qBinom (Nat.castRingHom ℚ) (Nat.card F) (Module.finrank F E) i).symm
  simp only [eq_natCast] at h; rw [h]; exact_mod_cast (Nat.qBinom_pos (Nat.card F) hi).le

/-- Two-sided rational probability bounds $\mathrm{LB}_\eta / \binom{n}{i}_q \le
|S_{i, \eta}| / \binom{n}{i}_q \le \mathrm{UB}_{\eta, \mathrm{Gev}} / \binom{n}{i}_q$. -/
theorem evasiveLowerBound_div_le_prob_le_ubGev_div (K : IntermediateField F E) {i η : ℕ}
    (hi : i ≤ Module.finrank F E) :
    (evasiveLowerBound (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η : ℚ) /
          (qBinom (Nat.card F) (Module.finrank F E) i : ℚ) ≤
        (Nat.card {B : Submodule F E //
            Module.finrank F B = i ∧ IsDesarguesianEvasive K η B} : ℚ) /
          (qBinom (Nat.card F) (Module.finrank F E) i : ℚ) ∧
      (Nat.card {B : Submodule F E //
            Module.finrank F B = i ∧ IsDesarguesianEvasive K η B} : ℚ) /
          (qBinom (Nat.card F) (Module.finrank F E) i : ℚ) ≤
        ubGev (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η /
          (qBinom (Nat.card F) (Module.finrank F E) i : ℚ) :=
  ⟨evasiveLowerBound_div_le_natCard_isDesarguesianEvasive_div K hi,
    natCard_isDesarguesianEvasive_div_le_ubGev_div K hi⟩

omit [Finite F] in
/-- Collapse of the rational lower and upper probability bounds when $i \le 2 \eta + 1$. -/
theorem evasiveLowerBound_div_eq_ubGev_div_of_le (K : IntermediateField F E) {i η : ℕ}
    (hi : i ≤ 2 * η + 1) :
    (evasiveLowerBound (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η : ℚ) /
        (qBinom (Nat.card F) (Module.finrank F E) i : ℚ) =
      ubGev (Nat.card F) (Module.finrank F E) i (Module.finrank F K) η /
        (qBinom (Nat.card F) (Module.finrank F E) i : ℚ) := by
  rw [ubGev_eq_evasiveLowerBound_of_le (finrank_intermediateField_le K) hi]

end DesarguesianBounds

end Papers.arxiv_2607_16890
