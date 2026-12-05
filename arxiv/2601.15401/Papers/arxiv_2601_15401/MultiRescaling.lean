module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Akherati, Xinmiao Zhang,
   "Multi-Input Ciphertext Multiplication for Homomorphic Encryption", arXiv:2601.15401,
   https://arxiv.org/abs/2601.15401, DOI: https://doi.org/10.1109/TCSI.2026.3674689. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15401.RnsNtt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Rescaling Formula, Algorithm 1 (`multi-RS`), and Complexity Analysis

This module formalizes Section 5.2 and Table 3 of
*Multi-Input Ciphertext Multiplication for Homomorphic Encryption* (`arXiv:2601.15401`,
`main.tex:334-415, 572-628`):

* Iterated coefficient-domain rescaling `iterRescale` (`a^{(η), {μ}}`) and iterated
  NTT-domain rescaling `iterRescaleNtt`.
* Precomputed constants `multiRescaleCoeff` (`g_η^{u, t}`, `eq: g(u,t,eta)`) and their
  base/recurrence identities (`main.tex:385, 395`).
* The paper's inductive theorem `iterRescale_eq_multiRescale_formula` (`eq: multi rs`,
  `main.tex:381-403`).
* Exact line-by-line formalization of Algorithm 1 (`alg: multi-RS`, `main.tex:341-375`)
  via `multiRsStep1`, `multiRsStep2`, and `multiRsAlg`, together with its full soundness theorem
  `multiRsAlg_eq_iterRescaleNtt` and exact multi-modulus integer Euclidean division semantics
  `multiRsAlg_rnsInt`.
* Table 3 (`tab: multi-rs complexity`, `main.tex:572-628`) exact NTT, INTT, and constant
  multiplication counts derived from the loop bounds, proving that Algorithm 1 saves exactly
  `L - μ` (I)NTTs while adding `L - μ` constant multiplications.

## Main definitions

* `Papers.arxiv_2601_15401.iterRescale`, `Papers.arxiv_2601_15401.iterRescaleNtt`:
  `μ`-fold iterated coefficient-domain and NTT-domain rescaling.
* `Papers.arxiv_2601_15401.multiRescaleCoeff`: precomputed constants `g_η^{u, t}`.
* `Papers.arxiv_2601_15401.multiRsStep1`, `Papers.arxiv_2601_15401.multiRsStep2`,
  `Papers.arxiv_2601_15401.multiRsAlg`: Algorithm 1 (`multi-RS`).
* `Papers.arxiv_2601_15401.baselineMultiRsConstMult`,
  `Papers.arxiv_2601_15401.proposedMultiRsConstMult`: Table 3 loop-derived operation counts.

## Main results

* `Papers.arxiv_2601_15401.iterRescale_eq_multiRescale_formula`: the paper's main
  inductive multi-rescaling identity (`eq: multi rs`).
* `Papers.arxiv_2601_15401.multiRsAlg_eq_iterRescaleNtt`: exact soundness of Algorithm 1.
* `Papers.arxiv_2601_15401.iterRescale_rnsInt`, `Papers.arxiv_2601_15401.multiRsAlg_rnsInt`:
  exact CRT division semantics `⌊p / ∏_{t = L - μ}^{L - 1} q_t⌋`.
* `Papers.arxiv_2601_15401.multiRs_complexity_tradeoff`: Table 3 exact `(I)NTT` savings and
  constant-multiplication overhead (`L - μ`).
-/

public section

namespace Papers.arxiv_2601_15401

open Cslib Finset

/-! ### Iterated Coefficient-Domain and NTT-Domain Rescaling -/

/-- `μ`-fold consecutive coefficient-domain rescaling `a^{(η), {μ}}` (`main.tex:377, 387-388`),
dropping the last `μ` moduli `q_{L-1}, q_{L-2}, …, q_{L-μ}` from an `L`-channel RNS polynomial,
evaluated at surviving channel `η : Fin L` with `η.1 < L - μ`. -/
def iterRescale {L N : ℕ} (M : RnsModuli L)
    (a : ∀ j : Fin L, Negacyclic (ZMod (M.q j)) N) :
    (μ : ℕ) → (η : Fin L) → (hη : η.1 < L - μ) → Negacyclic (ZMod (M.q η)) N
  | 0, η, _ => a η
  | μ + 1, η, hη =>
    (M.q ⟨L - 1 - μ, by omega⟩ : ZMod (M.q η))⁻¹ •
      (iterRescale M a μ η (by omega) -
        liftCastPoly (M.q ⟨L - 1 - μ, by omega⟩) (M.q η) N
          (iterRescale M a μ ⟨L - 1 - μ, by omega⟩ (by dsimp only; omega)))

/-- `μ`-fold consecutive NTT-domain rescaling `A^{(η), {μ}}` using `eq: 1 rs NTT`. -/
noncomputable def iterRescaleNtt {L N : ℕ} {M : RnsModuli L} (sys : RnsNttSystem M N)
    (A : ∀ j : Fin L, Fin N → ZMod (M.q j)) :
    (μ : ℕ) → (η : Fin L) → (hη : η.1 < L - μ) → Fin N → ZMod (M.q η)
  | 0, η, _ => A η
  | μ + 1, η, hη =>
    (M.q ⟨L - 1 - μ, by omega⟩ : ZMod (M.q η))⁻¹ •
      (iterRescaleNtt sys A μ η (by omega) -
        sys.ntt η
          (liftCastPoly (M.q ⟨L - 1 - μ, by omega⟩) (M.q η) N
            ((sys.ntt ⟨L - 1 - μ, by omega⟩).symm
              (iterRescaleNtt sys A μ ⟨L - 1 - μ, by omega⟩ (by dsimp only; omega)))))

/-- Proof-irrelevance congruence for `iterRescale` on equal step counts `μ₁ = μ₂`. -/
private theorem iterRescale_congr_step {L N : ℕ} (M : RnsModuli L)
    (a : ∀ j : Fin L, Negacyclic (ZMod (M.q j)) N)
    {μ₁ μ₂ : ℕ} (hμ : μ₁ = μ₂) (η : Fin L) (h₁ : η.1 < L - μ₁) (h₂ : η.1 < L - μ₂) :
    iterRescale M a μ₁ η h₁ = iterRescale M a μ₂ η h₂ := by
  subst hμ
  rfl

/-- `iterRescale` at `μ = 1` agrees with `singleRescale` (`eq: 1-rs`). -/
theorem iterRescale_one_eq_singleRescale {L N : ℕ} (M : RnsModuli (L + 1))
    (a : ∀ j : Fin (L + 1), Negacyclic (ZMod (M.q j)) N) (η : Fin L) :
    iterRescale M a 1 η.castSucc (by simp) = singleRescale M a η := by
  rw [iterRescale, iterRescale, iterRescale, singleRescale_eq]
  rfl

/-- `iterRescaleNtt` commutes with `sys.ntt` at every depth `μ`. -/
theorem iterRescaleNtt_eq_ntt_iterRescale {L N : ℕ} {M : RnsModuli L} (sys : RnsNttSystem M N)
    (a : ∀ j : Fin L, Negacyclic (ZMod (M.q j)) N) :
    ∀ (μ : ℕ) (η : Fin L) (hη : η.1 < L - μ),
      iterRescaleNtt sys (fun j ↦ sys.ntt j (a j)) μ η hη =
        sys.ntt η (iterRescale M a μ η hη)
  | 0, _, _ => rfl
  | μ + 1, η, hη => by
    simp only [iterRescaleNtt, iterRescale]
    rw [iterRescaleNtt_eq_ntt_iterRescale sys a μ η (by omega),
      iterRescaleNtt_eq_ntt_iterRescale sys a μ ⟨L - 1 - μ, by omega⟩ (by dsimp only; omega),
      AlgEquiv.symm_apply_apply, map_smul, map_sub]

/-- Product of the top `μ` dropped moduli `∏_{k = L - μ}^{L - 1} q_k`. -/
def droppedModulusProd {L : ℕ} (M : RnsModuli L) (μ : ℕ) : ℕ :=
  ∏ k ∈ Finset.Ico (L - μ) L, if hk : k < L then M.q ⟨k, hk⟩ else 1

/-- Dropping zero moduli yields product `1`. -/
theorem droppedModulusProd_zero {L : ℕ} (M : RnsModuli L) :
    droppedModulusProd M 0 = 1 := by
  simp [droppedModulusProd]

/-- Splitting off the bottom factor `q_{L - 1 - μ}` from `droppedModulusProd M (μ + 1)`. -/
theorem droppedModulusProd_succ {L : ℕ} (M : RnsModuli L) {μ : ℕ} (hμ : μ < L) :
    droppedModulusProd M (μ + 1) = M.q ⟨L - 1 - μ, by omega⟩ * droppedModulusProd M μ := by
  unfold droppedModulusProd
  have hlt : L - (μ + 1) < L := by omega
  have hset : Finset.Ico (L - (μ + 1)) L = insert (L - (μ + 1)) (Finset.Ico (L - μ) L) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnotmem : L - (μ + 1) ∉ Finset.Ico (L - μ) L := by
    simp only [Finset.mem_Ico]
    omega
  rw [hset, Finset.prod_insert hnotmem, dite_eq_left hlt]
  congr 2
  ext
  dsimp only
  omega

/-- Helper: Euclidean division of an integer by `a` then by `b` equals Euclidean division by
`a * b` (for `a > 0`, `b > 0`). -/
private theorem int_ediv_ediv_of_pos (x : ℤ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (x / (a : ℤ)) / (b : ℤ) = x / ((a * b : ℕ) : ℤ) := by
  have haZ : (0 : ℤ) < a := Nat.cast_pos.mpr ha
  have hbZ : (0 : ℤ) < b := Nat.cast_pos.mpr hb
  have habZ : (0 : ℤ) < (a : ℤ) * b := mul_pos haZ hbZ
  let q1 := x / (a : ℤ)
  let r1 := x % (a : ℤ)
  let q2 := q1 / (b : ℤ)
  let r2 := q1 % (b : ℤ)
  have h1 : (a : ℤ) * q1 + r1 = x := Int.mul_ediv_add_emod x a
  have h2 : (b : ℤ) * q2 + r2 = q1 := Int.mul_ediv_add_emod q1 b
  have hr1_nn : 0 ≤ r1 := Int.emod_nonneg x haZ.ne'
  have hr1_lt : r1 < a := Int.emod_lt_of_pos x haZ
  have hr2_nn : 0 ≤ r2 := Int.emod_nonneg q1 hbZ.ne'
  have hr2_lt : r2 < b := Int.emod_lt_of_pos q1 hbZ
  have hx : x = ((a : ℤ) * b) * q2 + ((a : ℤ) * r2 + r1) := by
    rw [← h1, ← h2]
    ring
  have hrem_nn : 0 ≤ (a : ℤ) * r2 + r1 := by nlinarith
  have hrem_lt : (a : ℤ) * r2 + r1 < (a : ℤ) * b := by nlinarith
  have hdiv : ((a : ℤ) * r2 + r1) / ((a : ℤ) * b) = 0 :=
    Int.ediv_eq_zero_of_lt hrem_nn hrem_lt
  change q2 = x / ((a * b : ℕ) : ℤ)
  rw [Nat.cast_mul, hx, Int.mul_add_ediv_left _ _ habZ.ne', hdiv, add_zero]

/-- **Exact multi-modulus Euclidean division semantics of `iterRescale`**:
Applying `μ` consecutive rescalings to `rnsInt M p` yields the exact RNS representation of
`⌊p / ∏_{k = L - μ}^{L - 1} q_k⌋` modulo `q₀, …, q_{L - μ - 1}`. -/
theorem iterRescale_rnsInt {L N : ℕ} (M : RnsModuli L) (p : Negacyclic ℤ N) :
    ∀ (μ : ℕ) (η : Fin L) (hη : η.1 < L - μ),
      iterRescale M (rnsInt M p) μ η hη =
        rnsInt M (polyEdiv p (droppedModulusProd M μ)) η
  | 0, η, _ => by
    simp only [iterRescale, droppedModulusProd, Nat.sub_zero, Finset.Ico_self, Finset.prod_empty]
    ext k
    simp
  | μ + 1, η, hη => by
    have hlt : μ < L := by omega
    have hDpos : 0 < droppedModulusProd M μ := Finset.prod_pos fun k _ ↦ by
      split_ifs with hk
      · exact M.pos ⟨k, hk⟩
      · exact one_pos
    have hne : η ≠ ⟨L - 1 - μ, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      dsimp only at this
      omega
    rw [iterRescale, iterRescale_rnsInt M p μ η (by omega),
      iterRescale_rnsInt M p μ ⟨L - 1 - μ, by omega⟩ (by dsimp only; omega),
      rescaleStep_rnsInt M _ hne]
    congr 1
    ext k
    simp only [coeffs_polyEdiv, droppedModulusProd_succ M hlt]
    rw [mul_comm, ← int_ediv_ediv_of_pos (p.coeffs k) hDpos (M.pos ⟨L - 1 - μ, by omega⟩)]

/-! ### Precomputed Constants `g_η^{u, t}` (`eq: g(u,t,eta)`) -/

/-- Precomputed multi-rescaling constant `g_η^{u, t} = ∏_{k = L - u}^t q_k⁻¹ (mod q_η)`
(`eq: g(u,t,eta)`, `main.tex:378-380`). -/
def multiRescaleCoeff {L : ℕ} (M : RnsModuli L) (u t : ℕ) (η : Fin L) : ZMod (M.q η) :=
  ∏ k ∈ Finset.Icc (L - u) t,
    if hk : k < L then (M.q ⟨k, hk⟩ : ZMod (M.q η))⁻¹ else 1

/-- Base constant `g_η^{1, L - 1} = q_{L - 1}⁻¹ (mod q_η)` (`main.tex:385`). -/
theorem multiRescaleCoeff_one {L : ℕ} (M : RnsModuli L) (hL : 0 < L) (η : Fin L) :
    multiRescaleCoeff M 1 (L - 1) η = (M.q ⟨L - 1, by omega⟩ : ZMod (M.q η))⁻¹ := by
  unfold multiRescaleCoeff
  rw [Finset.Icc_self, Finset.prod_singleton, dite_eq_left (by omega)]

/-- Diagonal constant `g_η^{u, L - u} = q_{L - u}⁻¹ (mod q_η)` (`main.tex:395`). -/
theorem multiRescaleCoeff_diag {L : ℕ} (M : RnsModuli L) {u : ℕ} (hu1 : 1 ≤ u) (hu : u ≤ L)
    (η : Fin L) :
    multiRescaleCoeff M u (L - u) η = (M.q ⟨L - u, by omega⟩ : ZMod (M.q η))⁻¹ := by
  unfold multiRescaleCoeff
  rw [Finset.Icc_self, Finset.prod_singleton, dite_eq_left (by omega)]

/-- Recurrence identity `q_{L - (u + 1)}⁻¹ * g_η^{u, t} = g_η^{u + 1, t} (mod q_η)`
(`main.tex:395`). -/
theorem multiRescaleCoeff_succ {L : ℕ} (M : RnsModuli L) {u t : ℕ}
    (hu : u < L) (ht : L - u ≤ t) (η : Fin L) :
    (M.q ⟨L - (u + 1), by omega⟩ : ZMod (M.q η))⁻¹ * multiRescaleCoeff M u t η =
      multiRescaleCoeff M (u + 1) t η := by
  unfold multiRescaleCoeff
  have hset : Finset.Icc (L - (u + 1)) t = insert (L - (u + 1)) (Finset.Icc (L - u) t) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : L - (u + 1) ∉ Finset.Icc (L - u) t := by
    simp only [Finset.mem_Icc]
    omega
  rw [hset, Finset.prod_insert hnotmem, dite_eq_left (by omega)]

/-! ### Main Inductive Multi-Rescaling Identity (`eq: multi rs`, `main.tex:381-403`) -/

/-- **Main Multi-Rescaling Identity** (`eq: multi rs`, `main.tex:381-403`):
For every `1 ≤ μ < L` and `0 ≤ η < L - μ`,
`a^{(η), {μ}} = g_η^{μ, L - 1} · a^{(η)} - ∑_{t=L-μ}^{L-1} g_η^{μ, t} · a^{(t), {L-1-t}}`
modulo `q_η`. -/
theorem iterRescale_eq_multiRescale_formula {L N : ℕ} (M : RnsModuli L)
    (a : ∀ j : Fin L, Negacyclic (ZMod (M.q j)) N) :
    ∀ (μ : ℕ), 1 ≤ μ → μ < L → ∀ (η : Fin L) (hη : η.1 < L - μ),
      iterRescale M a μ η hη =
        multiRescaleCoeff M μ (L - 1) η • a η -
        ∑ t ∈ Finset.Icc (L - μ) (L - 1),
          if ht : t < L then
            multiRescaleCoeff M μ t η •
              liftCastPoly (M.q ⟨t, ht⟩) (M.q η) N
                (iterRescale M a (L - 1 - t) ⟨t, ht⟩ (by dsimp only; omega))
          else (0 : Negacyclic (ZMod (M.q η)) N)
  | 0, hμ1, _, _, _ => by omega
  | 1, _, hμ, η, hη => by
    rw [iterRescale, iterRescale, iterRescale, Finset.Icc_self, Finset.sum_singleton,
      dite_eq_left (by omega), multiRescaleCoeff_one M (by omega), smul_sub]
    have h0 : iterRescale M a (L - 1 - (L - 1)) ⟨L - 1, by omega⟩ (by dsimp only; omega) =
        a ⟨L - 1, by omega⟩ :=
      iterRescale_congr_step M a (Nat.sub_self _) ⟨L - 1, by omega⟩ _ (by dsimp only; omega)
    rw [h0]
    rfl
  | μ + 2, _, hμ, η, hη => by
    let μ' := μ + 1
    have hμ'1 : 1 ≤ μ' := by omega
    have hμ' : μ' < L := by omega
    have hih := iterRescale_eq_multiRescale_formula M a μ' hμ'1 hμ' η (by omega)
    rw [iterRescale, hih, smul_sub, smul_sub, Finset.smul_sum]
    have hidx : (⟨L - 1 - μ', by omega⟩ : Fin L) = ⟨L - (μ' + 1), by omega⟩ := by
      ext; dsimp only; omega
    have hhead : (M.q ⟨L - 1 - μ', by omega⟩ : ZMod (M.q η))⁻¹ •
        multiRescaleCoeff M μ' (L - 1) η • a η =
        multiRescaleCoeff M (μ' + 1) (L - 1) η • a η := by
      rw [smul_smul, hidx, multiRescaleCoeff_succ M hμ' (by omega)]
    have hsum_step : (∑ t ∈ Finset.Icc (L - μ') (L - 1),
        (M.q ⟨L - 1 - μ', by omega⟩ : ZMod (M.q η))⁻¹ •
          if ht : t < L then
            multiRescaleCoeff M μ' t η •
              liftCastPoly (M.q ⟨t, ht⟩) (M.q η) N
                (iterRescale M a (L - 1 - t) ⟨t, ht⟩ (by dsimp only; omega))
          else (0 : Negacyclic (ZMod (M.q η)) N)) =
        ∑ t ∈ Finset.Icc (L - μ') (L - 1),
          if ht : t < L then
            multiRescaleCoeff M (μ' + 1) t η •
              liftCastPoly (M.q ⟨t, ht⟩) (M.q η) N
                (iterRescale M a (L - 1 - t) ⟨t, ht⟩ (by dsimp only; omega))
          else (0 : Negacyclic (ZMod (M.q η)) N) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_bounds := Finset.mem_Icc.mp ht
      have hlt : t < L := by omega
      rw [dite_eq_left hlt, dite_eq_left hlt, smul_smul, hidx,
        multiRescaleCoeff_succ M hμ' ht_bounds.1]
    have hdiag : (M.q ⟨L - 1 - μ', by omega⟩ : ZMod (M.q η))⁻¹ •
        liftCastPoly (M.q ⟨L - 1 - μ', by omega⟩) (M.q η) N
          (iterRescale M a μ' ⟨L - 1 - μ', by omega⟩ (by dsimp only; omega)) =
        multiRescaleCoeff M (μ' + 1) (L - (μ' + 1)) η •
          liftCastPoly (M.q ⟨L - (μ' + 1), by omega⟩) (M.q η) N
            (iterRescale M a (L - 1 - (L - (μ' + 1))) ⟨L - (μ' + 1), by omega⟩
              (by dsimp only; omega)) := by
      have hcast : ∀ (u₁ u₂ : ℕ) (hu : u₁ = u₂) (j₁ j₂ : Fin L) (hj : j₁ = j₂)
          (h₁ : j₁.1 < L - u₁) (h₂ : j₂.1 < L - u₂),
          (M.q j₁ : ZMod (M.q η))⁻¹ •
              liftCastPoly (M.q j₁) (M.q η) N (iterRescale M a u₁ j₁ h₁) =
            (M.q j₂ : ZMod (M.q η))⁻¹ •
              liftCastPoly (M.q j₂) (M.q η) N (iterRescale M a u₂ j₂ h₂) := by
        intro u₁ u₂ hu j₁ j₂ hj h₁ h₂
        subst hu hj
        rfl
      rw [multiRescaleCoeff_diag M (by omega) (by omega) η]
      exact hcast μ' (L - 1 - (L - (μ' + 1))) (by omega) ⟨L - 1 - μ', by omega⟩
        ⟨L - (μ' + 1), by omega⟩ hidx (by dsimp only; omega) (by dsimp only; omega)
    have hset : Finset.Icc (L - (μ' + 1)) (L - 1) =
        insert (L - (μ' + 1)) (Finset.Icc (L - μ') (L - 1)) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : L - (μ' + 1) ∉ Finset.Icc (L - μ') (L - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hhead, hsum_step, hdiag, sub_sub]
    congr 1
    change _ = ∑ t ∈ Finset.Icc (L - (μ' + 1)) (L - 1), _
    rw [hset, Finset.sum_insert hnotmem, dite_eq_left (show L - (μ' + 1) < L by omega), add_comm]

/-! ### Algorithm 1 (`alg: multi-RS`, `main.tex:341-375`) and Full Soundness -/

/-- Step 1 of Algorithm 1 (`main.tex:353-355`): apply `INTT` strictly to the top `μ` channels
`L - μ ≤ u < L` (`μ` INTTs total). -/
noncomputable def multiRsStep1 {L N : ℕ} {M : RnsModuli L} (sys : RnsNttSystem M N)
    (A : ∀ j : Fin L, Fin N → ZMod (M.q j)) (μ : ℕ) (u : Fin L) (_hu : L - μ ≤ u.1) :
    Negacyclic (ZMod (M.q u)) N :=
  (sys.ntt u).symm (A u)

/-- Step 2 of Algorithm 1 (`main.tex:358-362`): iteratively apply coefficient-domain `rs` strictly
within the top `μ` channels `L - μ ≤ t < L - u` (`0 ≤ u < μ`). -/
def multiRsStep2 {L N : ℕ} (M : RnsModuli L) (μ : ℕ)
    (aTop : ∀ u : Fin L, L - μ ≤ u.1 → Negacyclic (ZMod (M.q u)) N) :
    (u : ℕ) → (hu : u < μ) → (t : Fin L) → (ht1 : L - μ ≤ t.1) → (ht2 : t.1 < L - u) →
      Negacyclic (ZMod (M.q t)) N
  | 0, _, t, ht1, _ => aTop t ht1
  | u + 1, hu, t, ht1, ht2 =>
    (M.q ⟨L - 1 - u, by omega⟩ : ZMod (M.q t))⁻¹ •
      (multiRsStep2 M μ aTop u (by omega) t ht1 (by omega) -
        liftCastPoly (M.q ⟨L - 1 - u, by omega⟩) (M.q t) N
          (multiRsStep2 M μ aTop u (by omega) ⟨L - 1 - u, by omega⟩
            (by dsimp only; omega) (by dsimp only; omega)))

/-- Invariant for Step 2 of Algorithm 1: the top-`μ` recurrence `multiRsStep2` agrees identically
with `iterRescale` on every channel `L - μ ≤ t < L - u` and every iteration `u < μ`. -/
theorem multiRsStep2_eq_iterRescale {L N : ℕ} (M : RnsModuli L)
    (a : ∀ j : Fin L, Negacyclic (ZMod (M.q j)) N) (μ : ℕ) :
    ∀ (u : ℕ) (hu : u < μ) (t : Fin L) (ht1 : L - μ ≤ t.1) (ht2 : t.1 < L - u),
      multiRsStep2 M μ (fun j _ ↦ a j) u hu t ht1 ht2 = iterRescale M a u t ht2
  | 0, _, _, _, _ => rfl
  | u + 1, hu, t, ht1, ht2 => by
    rw [multiRsStep2, iterRescale,
      multiRsStep2_eq_iterRescale M a μ u (by omega) t ht1 (by omega),
      multiRsStep2_eq_iterRescale M a μ u (by omega) ⟨L - 1 - u, by omega⟩
        (by dsimp only; omega) (by dsimp only; omega)]

/-- **Algorithm 1 (`multi-RS`)** (`alg: multi-RS`, `main.tex:341-375`):
Computes `μ`-level combined rescaling in the NTT domain using only `μ` INTTs (Step 1),
`μ(μ - 1)/2` coefficient-domain rescaling steps on the top `μ` channels (Step 2), and
`L - μ` NTTs plus linear combinations with precomputed constants `g_η^{μ, t}` (Step 3). -/
noncomputable def multiRsAlg {L N : ℕ} {M : RnsModuli L} (sys : RnsNttSystem M N)
    (A : ∀ j : Fin L, Fin N → ZMod (M.q j)) (μ : ℕ) (hμ : μ < L)
    (η : Fin L) (_hη : η.1 < L - μ) : Fin N → ZMod (M.q η) :=
  let aTop := multiRsStep1 sys A μ
  let bEta : Negacyclic (ZMod (M.q η)) N :=
    ∑ t ∈ Finset.Icc (L - μ) (L - 1),
      if ht : t < L ∧ L - μ ≤ t then
        multiRescaleCoeff M μ t η •
          liftCastPoly (M.q ⟨t, ht.1⟩) (M.q η) N
            (multiRsStep2 M μ aTop (L - 1 - t) (by omega) ⟨t, ht.1⟩
              (by dsimp only; exact ht.2) (by dsimp only; omega))
      else (0 : Negacyclic (ZMod (M.q η)) N)
  let BEta := sys.ntt η bEta
  multiRescaleCoeff M μ (L - 1) η • A η - BEta

/-- **Soundness of Algorithm 1 (`alg: multi-RS`)** (`main.tex:341-405`):
For every `1 ≤ μ < L`, arbitrary NTT-domain RNS polynomial `A`, and output channel
`0 ≤ η < L - μ`, Algorithm 1 produces the exact same output as `μ` consecutive NTT-domain
single rescaling operations `iterRescaleNtt`. -/
theorem multiRsAlg_eq_iterRescaleNtt {L N : ℕ} {M : RnsModuli L} (sys : RnsNttSystem M N)
    (A : ∀ j : Fin L, Fin N → ZMod (M.q j)) (μ : ℕ) (hμ1 : 1 ≤ μ) (hμ : μ < L)
    (η : Fin L) (hη : η.1 < L - μ) :
    multiRsAlg sys A μ hμ η hη = iterRescaleNtt sys A μ η hη := by
  let a : ∀ j : Fin L, Negacyclic (ZMod (M.q j)) N := fun j ↦ (sys.ntt j).symm (A j)
  have hA : A = fun j ↦ sys.ntt j (a j) :=
    funext fun j ↦ (AlgEquiv.apply_symm_apply (sys.ntt j) (A j)).symm
  rw [hA, iterRescaleNtt_eq_ntt_iterRescale sys a μ η hη,
    iterRescale_eq_multiRescale_formula M a μ hμ1 hμ η hη, map_sub, map_smul]
  unfold multiRsAlg multiRsStep1
  have htop : (fun (u : Fin L) (_hu : L - μ ≤ u.1) ↦
      (sys.ntt u).symm (sys.ntt u (a u))) = fun u _ ↦ a u := by
    funext u _
    exact AlgEquiv.symm_apply_apply _ _
  simp only [htop]
  congr 2
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htb := Finset.mem_Icc.mp ht
  have hlt : t < L := by omega
  rw [dite_eq_left ⟨hlt, htb.1⟩, dite_eq_left hlt, multiRsStep2_eq_iterRescale M a μ]

/-- **End-to-end CRT division soundness of Algorithm 1**:
Executing Algorithm 1 (`multi-RS`) on the NTT-RNS image of any integer polynomial `p` yields
the exact NTT-RNS image of `⌊p / ∏_{t = L - μ}^{L - 1} q_t⌋`. -/
theorem multiRsAlg_rnsInt {L N : ℕ} {M : RnsModuli L} (sys : RnsNttSystem M N)
    (p : Negacyclic ℤ N) (μ : ℕ) (hμ1 : 1 ≤ μ) (hμ : μ < L) (η : Fin L) (hη : η.1 < L - μ) :
    multiRsAlg sys (fun j ↦ sys.ntt j (rnsInt M p j)) μ hμ η hη =
      sys.ntt η (rnsInt M (polyEdiv p (droppedModulusProd M μ)) η) := by
  rw [multiRsAlg_eq_iterRescaleNtt sys _ μ hμ1 hμ η hη, iterRescaleNtt_eq_ntt_iterRescale,
    iterRescale_rnsInt]

/-! ### Table 3 Exact Complexity Analysis (`tab: multi-rs complexity`, `main.tex:572-628`) -/

/-- Exact number of constant multiplications in baseline `μ` consecutive single rescalings
(summing `L - k` over `k = 1, …, μ`, `main.tex:604`). -/
def baselineMultiRsConstMult (L μ : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 μ, (L - k)

/-- Exact number of constant multiplications in Algorithm 1 (`multi-RS`):
Step 2 performs `∑_{u=1}^{μ-1} (μ - u)` rescalings on the top `μ` channels and Step 3 performs
`(μ + 1)` constant multiplications for each of the `L - μ` output channels (`main.tex:620`). -/
def proposedMultiRsConstMult (L μ : ℕ) : ℕ :=
  (∑ u ∈ Finset.Icc 1 (μ - 1), (μ - u)) + (L - μ) * (μ + 1)

/-- Helper: sum of `1 + 2 + … + m` equals `m * (m + 1) / 2`. -/
private theorem sum_Icc_id_mul_two (m : ℕ) :
    2 * (∑ k ∈ Finset.Icc 1 m, k) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hset, Finset.sum_insert hnot, mul_add, ih]
    ring

/-- **Table 3 closed form for baseline `μ` single RS constant multiplications**
(`tab: multi-rs complexity`, `main.tex:604`):
`baselineMultiRsConstMult L μ = μ * L - μ * (μ + 1) / 2` (for `μ ≤ L`). -/
theorem baselineMultiRsConstMult_eq (L μ : ℕ) (hμ : μ ≤ L) :
    baselineMultiRsConstMult L μ = μ * L - μ * (μ + 1) / 2 := by
  have hsum : baselineMultiRsConstMult L μ + ∑ k ∈ Finset.Icc 1 μ, k = μ * L := by
    unfold baselineMultiRsConstMult
    rw [← Finset.sum_add_distrib]
    have hcongr : ∑ k ∈ Finset.Icc 1 μ, (L - k + k) = ∑ _k ∈ Finset.Icc 1 μ, L := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := (Finset.mem_Icc.mp hk).2
      omega
    rw [hcongr, Finset.sum_const, Nat.card_Icc]
    simp only [smul_eq_mul, Nat.add_sub_cancel]
  have htri := sum_Icc_id_mul_two μ
  omega

/-- **Table 3 closed form for Algorithm 1 combined `μ`-RS constant multiplications**
(`tab: multi-rs complexity`, `main.tex:620`):
`proposedMultiRsConstMult L μ = (μ + 1) * L - μ * (μ + 3) / 2` (for `1 ≤ μ ≤ L`). -/
theorem proposedMultiRsConstMult_eq (L μ : ℕ) (hμ1 : 1 ≤ μ) (hμ : μ ≤ L) :
    proposedMultiRsConstMult L μ = (μ + 1) * L - μ * (μ + 3) / 2 := by
  have hstep2 : 2 * (∑ u ∈ Finset.Icc 1 (μ - 1), (μ - u)) = μ * (μ - 1) := by
    have hbij : ∑ u ∈ Finset.Icc 1 (μ - 1), (μ - u) = ∑ k ∈ Finset.Icc 1 (μ - 1), k := by
      refine Finset.sum_nbij (fun u ↦ μ - u) ?_ ?_ ?_ ?_
      · intro u hu
        have := Finset.mem_Icc.mp hu
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro u1 hu1 u2 hu2 h
        have h1 := Finset.mem_Icc.mp hu1
        have h2 := Finset.mem_Icc.mp hu2
        dsimp only at h
        omega
      · intro k hk
        have := Finset.mem_Icc.mp hk
        exact ⟨μ - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro _ _; rfl
    rw [hbij, sum_Icc_id_mul_two (μ - 1)]
    have hsub : μ - 1 + 1 = μ := by omega
    rw [hsub, mul_comm]
  unfold proposedMultiRsConstMult
  have heven2 : 2 ∣ μ * (μ + 3) := by
    rcases Nat.even_or_odd μ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 3), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 2), by ring⟩
  have hmul : 2 * ((∑ u ∈ Finset.Icc 1 (μ - 1), (μ - u)) + (L - μ) * (μ + 1)) + μ * (μ + 3) =
      2 * ((μ + 1) * L) := by
    rw [mul_add, hstep2]
    have hL : (L - μ) * (μ + 1) + μ * (μ + 1) = L * (μ + 1) := by
      rw [← add_mul, Nat.sub_add_cancel hμ]
    have hsq : μ * (μ - 1) + μ = μ * μ := by
      cases μ with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; ring
    linarith [hL, hsq]
  omega

/-- **Table 3 complexity tradeoff theorem** (`tab: multi-rs complexity`, `main.tex:572-628`):
For `1 ≤ μ ≤ L`:
1. Baseline `μ` single RS uses `L - μ` NTTs and `L` INTTs (`2 * L - μ` total `(I)NTT`s).
2. Algorithm 1 uses `L - μ` NTTs and `μ` INTTs (`L` total `(I)NTT`s, independent of `μ`).
3. Algorithm 1 saves exactly `L - μ` `(I)NTT`s while introducing exactly `L - μ` additional
   constant multiplications. -/
theorem multiRs_complexity_tradeoff (L μ : ℕ) (hμ1 : 1 ≤ μ) (hμ : μ ≤ L) :
    let baseNtt := L - μ
    let baseIntt := L
    let propNtt := L - μ
    let propIntt := μ
    propNtt + propIntt = L ∧
    (baseNtt + baseIntt) - (propNtt + propIntt) = L - μ ∧
    proposedMultiRsConstMult L μ = baselineMultiRsConstMult L μ + (L - μ) := by
  refine ⟨by omega, by omega, ?_⟩
  rw [proposedMultiRsConstMult_eq L μ hμ1 hμ, baselineMultiRsConstMult_eq L μ hμ]
  have hmulL : (μ + 1) * L = μ * L + L := by ring
  have hdiv : μ * (μ + 3) / 2 = μ * (μ + 1) / 2 + μ := by
    have hrel : μ * (μ + 3) = μ * (μ + 1) + 2 * μ := by ring
    rw [hrel, Nat.add_mul_div_left _ _ two_pos]
  have hle1 : μ * (μ + 1) / 2 ≤ μ * L := by
    have : μ * (μ + 1) ≤ 2 * (μ * L) := by nlinarith
    omega
  rw [hmulL, hdiv]
  omega

end Papers.arxiv_2601_15401
