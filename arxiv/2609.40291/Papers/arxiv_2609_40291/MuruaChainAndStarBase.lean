module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2609_40291.EulerianProjector
public import Papers.arxiv_2609_40291.TreePosets

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_40291.MuruaBootstrap

/-!
# Chain Murua Closed Formula, Contraction Uniqueness, and Oriented `n`-Star Graphs

This module formalizes the chain-graph closed formula and oriented star-graph constructions from
Appendix `app:Murua-chain` (lines 3809–4040) of `arXiv:2609.40291v1`, under standard Lean axioms:

- **Chain Murua closed formula and contraction uniqueness**:
  `chainMuruaClosed`, bridge `eulerianWeight_eq_neg_one_pow_mul_chainMuruaClosed`, base cases
  `chainMuruaClosed_zero` / `chainMuruaClosed_one`, contraction rule `chainMuruaClosed_add_succ`,
  worked evaluation `chainMuruaClosed_two`, double-induction uniqueness `chainMuruaClosed_unique`,
  reflection symmetry `chainMuruaClosed_sub`, binomial sum rule `sum_choose_chainMuruaClosed`, and
  orientation-sum identity `sum_orientationsOf_chainMuruaClosed` over
  `orientationsOf (directedChain m).underlying`.
- **Oriented `n`-star graphs**:
  `starGraph n k` (vertex `0` as center, `k` incoming leaves `i → 0`, `n - k` outgoing leaves
  `0 → i`), compatibility `starGraph_examples` with `threeStarOut`, `fourStarOut`, and
  `fourStarOneFlip`, tree verification `isTree_starGraph`, simplicity `starGraph_simple`, and
  orientation membership `starGraph_mem_orientationsOf`.

## Main declarations

- `Papers.«arxiv-2609.40291».chainMuruaClosed`,
  `Papers.«arxiv-2609.40291».eulerianWeight_eq_neg_one_pow_mul_chainMuruaClosed`,
  `Papers.«arxiv-2609.40291».chainMuruaClosed_zero`,
  `Papers.«arxiv-2609.40291».chainMuruaClosed_one`,
  `Papers.«arxiv-2609.40291».chainMuruaClosed_add_succ`,
  `Papers.«arxiv-2609.40291».chainMuruaClosed_two`,
  `Papers.«arxiv-2609.40291».chainMuruaClosed_unique`,
  `Papers.«arxiv-2609.40291».chainMuruaClosed_sub`,
  `Papers.«arxiv-2609.40291».sum_choose_chainMuruaClosed`,
  `Papers.«arxiv-2609.40291».sum_orientationsOf_chainMuruaClosed`.
- `Papers.«arxiv-2609.40291».starGraph`,
  `Papers.«arxiv-2609.40291».starGraph_examples`,
  `Papers.«arxiv-2609.40291».isTree_starGraph`,
  `Papers.«arxiv-2609.40291».starGraph_simple`,
  `Papers.«arxiv-2609.40291».starGraph_mem_orientationsOf`.

## Source correspondence

- `arXiv:2609.40291v1`, Appendix `app:Murua-chain` (`eq:muruaclosed-bis`, `eq:MuruaChain0Flip`,
  `eq:MuruaChain1Flip`, `eq:MuruaChainkFlip`, lines 3809–4040).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open scoped BigOperators

/-! ### Chain Murua closed formula and contraction proof -/

/-- Closed-form Murua coefficient `1 / (n * choose (n - 1) k)` for an `n`-vertex directed chain
with `k` reversed edges. -/
noncomputable def chainMuruaClosed (R : Type*) [Field R] [CharZero R] (n k : ℕ) : R :=
  Rat.castHom R (1 / ((n : ℚ) * ((n - 1).choose k : ℚ)))

/-- Unfolding characterization of `chainMuruaClosed`. -/
lemma chainMuruaClosed_def (R : Type*) [Field R] [CharZero R] (n k : ℕ) :
    chainMuruaClosed R n k = 1 / ((n : R) * ((n - 1).choose k : R)) := by
  simp [chainMuruaClosed]

/-- Signed Eulerian weight `eulerianWeight R n k` equals `(-1)^k * chainMuruaClosed R n k`. -/
theorem eulerianWeight_eq_neg_one_pow_mul_chainMuruaClosed (R : Type*) [Field R] [CharZero R]
    (n k : ℕ) :
    eulerianWeight R n k = (-1 : R) ^ k * chainMuruaClosed R n k := by
  rw [eulerianWeight_def, chainMuruaClosed_def]
  ring

/-- Base evaluation of `chainMuruaClosed` at `k = 0` for `1 ≤ n`. -/
@[simp]
theorem chainMuruaClosed_zero (R : Type*) [Field R] [CharZero R] {n : ℕ} (_hn : 1 ≤ n) :
    chainMuruaClosed R n 0 = 1 / (n : R) := by
  rw [chainMuruaClosed_def, Nat.choose_zero_right, Nat.cast_one, mul_one]

/-- Single-flip evaluation of `chainMuruaClosed` at `k = 1` for `2 ≤ n`. -/
theorem chainMuruaClosed_one (R : Type*) [Field R] [CharZero R] {n : ℕ} (hn : 2 ≤ n) :
    chainMuruaClosed R n 1 = 1 / ((n : R) * ((n : R) - 1)) := by
  rw [chainMuruaClosed_def, Nat.choose_one_right, Nat.cast_sub (by omega), Nat.cast_one]

private lemma nat_chain_contraction_identity (m k : ℕ) :
    (m + 1) * m.choose k * ((m + 1).choose (k + 1) + (m + 1).choose k) =
      (m + 2) * (m + 1).choose k * (m + 1).choose (k + 1) := by
  have hk_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk_ne)
  have hpas : (m + 1).choose (k + 1) + (m + 1).choose k = (m + 2).choose (k + 1) := by
    rw [add_comm, Nat.choose_succ_succ' (m + 1) k]
  have h1 : (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k := by
    rw [mul_comm, Nat.add_one_mul_choose_eq]
  have h2 : (k + 1) * (m + 2).choose (k + 1) = (m + 2) * (m + 1).choose k := by
    rw [mul_comm, Nat.add_one_mul_choose_eq]
  calc
    (k + 1) * ((m + 1) * m.choose k * ((m + 1).choose (k + 1) + (m + 1).choose k))
        = (m + 1) * m.choose k * ((k + 1) * (m + 2).choose (k + 1)) := by rw [hpas]; ring
    _ = (m + 1) * m.choose k * ((m + 2) * (m + 1).choose k) := by rw [h2]
    _ = (k + 1) * (m + 1).choose (k + 1) * ((m + 2) * (m + 1).choose k) := by rw [h1]
    _ = (k + 1) * ((m + 2) * (m + 1).choose k * (m + 1).choose (k + 1)) := by ring

/-- Edge-contraction rule for chain Murua coefficients: for `2 ≤ n` and `k + 1 ≤ n - 1`,
`chainMuruaClosed R n k + chainMuruaClosed R n (k + 1) = chainMuruaClosed R (n - 1) k`. -/
theorem chainMuruaClosed_add_succ (R : Type*) [Field R] [CharZero R] {n k : ℕ} (hn : 2 ≤ n)
    (hk : k + 1 ≤ n - 1) :
    chainMuruaClosed R n k + chainMuruaClosed R n (k + 1) = chainMuruaClosed R (n - 1) k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hkm : k ≤ m := by omega
  have hkm1 : k + 1 ≤ m + 1 := by omega
  rw [chainMuruaClosed_def, chainMuruaClosed_def, chainMuruaClosed_def]
  rw [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
  have hm1 : ((m + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : ((m + 2 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : (m.choose k : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
  have hc1 : ((m + 1).choose k : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc2 : ((m + 1).choose (k + 1) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm1).ne'
  have hid :
      ((m + 1 : ℕ) : R) * (m.choose k : R) *
          (((m + 1).choose (k + 1) : R) + ((m + 1).choose k : R)) =
        ((m + 2 : ℕ) : R) * ((m + 1).choose k : R) * ((m + 1).choose (k + 1) : R) := by
    exact_mod_cast nat_chain_contraction_identity m k
  field_simp [hm1, hm2, hc0, hc1, hc2]
  calc
    (((m + 1).choose (k + 1) : R) + ((m + 1).choose k : R)) *
        ((m + 1 : ℕ) : R) * (m.choose k : R)
        = ((m + 1 : ℕ) : R) * (m.choose k : R) *
            (((m + 1).choose (k + 1) : R) + ((m + 1).choose k : R)) := by ring
    _ = ((m + 2 : ℕ) : R) * ((m + 1).choose k : R) * ((m + 1).choose (k + 1) : R) := hid

/-- Two-flip evaluation of `chainMuruaClosed` at `k = 2` for `3 ≤ n`. -/
theorem chainMuruaClosed_two (R : Type*) [Field R] [CharZero R] {n : ℕ} (hn : 3 ≤ n) :
    chainMuruaClosed R n 2 =
      2 / ((n : R) * ((n : R) - 1) * ((n : R) - 2)) := by
  have hstep := chainMuruaClosed_add_succ R (n := n) (k := 1) (by omega) (by omega)
  rw [chainMuruaClosed_one R (by omega : 2 ≤ n),
    chainMuruaClosed_one R (by omega : 2 ≤ n - 1)] at hstep
  have hcast1 : ((n - 1 : ℕ) : R) = (n : R) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast1, show (n : R) - 1 - 1 = (n : R) - 2 by ring,
    show (1 + 1 : ℕ) = 2 by rfl] at hstep
  have hn0 : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : R) - 1 ≠ 0 := by
    rw [← hcast1]; exact Nat.cast_ne_zero.mpr (by omega)
  have hn2 : (n : R) - 2 ≠ 0 := by
    have hcast2 : ((n - 2 : ℕ) : R) = (n : R) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [← hcast2]; exact Nat.cast_ne_zero.mpr (by omega)
  have hsub : chainMuruaClosed R n 2 =
      1 / (((n : R) - 1) * ((n : R) - 2)) - 1 / ((n : R) * ((n : R) - 1)) :=
    eq_sub_of_add_eq' hstep
  rw [hsub]
  field_simp [hn0, hn1, hn2]
  ring

/-- Double-induction uniqueness for chain Murua coefficients: any function `f : ℕ → ℕ → R`
satisfying the unflipped base values `f n 0 = 1 / n` (`n ≥ 1`) and the contraction rule
`f n k + f n (k + 1) = f (n - 1) k` (`n ≥ 2`, `k + 1 ≤ n - 1`) coincides with
`chainMuruaClosed R n k` for all `1 ≤ n` and `k ≤ n - 1`. -/
theorem chainMuruaClosed_unique (R : Type*) [Field R] [CharZero R] (f : ℕ → ℕ → R)
    (hf0 : ∀ n, 1 ≤ n → f n 0 = 1 / (n : R))
    (hfstep : ∀ n, 2 ≤ n → ∀ k, k + 1 ≤ n - 1 → f n k + f n (k + 1) = f (n - 1) k) :
    ∀ {n k : ℕ}, 1 ≤ n → k ≤ n - 1 → f n k = chainMuruaClosed R n k := by
  intro n
  induction n with
  | zero => intro k hn _; omega
  | succ m ih =>
    intro k hm hk
    rcases m with _ | m'
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [hf0 1 le_rfl, chainMuruaClosed_zero R le_rfl]
    · induction k with
      | zero =>
        rw [hf0 (m' + 2) (by omega), chainMuruaClosed_zero R (by omega)]
      | succ k ihk =>
        have hstep_f := hfstep (m' + 2) (by omega) k (by omega)
        have hstep_c := chainMuruaClosed_add_succ R (n := m' + 2) (k := k) (by omega) (by omega)
        have ih_prev_n := ih (k := k) (by omega) (by omega)
        have ih_prev_k := ihk (by omega)
        rw [show m' + 2 - 1 = m' + 1 by omega] at hstep_f hstep_c
        change f (m' + 2) k = chainMuruaClosed R (m' + 2) k at ih_prev_k
        calc
          f (m' + 2) (k + 1) = f (m' + 1) k - f (m' + 2) k := eq_sub_of_add_eq' hstep_f
          _ = chainMuruaClosed R (m' + 1) k - chainMuruaClosed R (m' + 2) k := by
            rw [ih_prev_n, ih_prev_k]
          _ = chainMuruaClosed R (m' + 2) (k + 1) := (eq_sub_of_add_eq' hstep_c).symm

/-- Reflection invariance of `chainMuruaClosed` under global reversal `k ↦ n - 1 - k`. -/
theorem chainMuruaClosed_sub (R : Type*) [Field R] [CharZero R] {n k : ℕ} (hk : k ≤ n - 1) :
    chainMuruaClosed R n (n - 1 - k) = chainMuruaClosed R n k := by
  rw [chainMuruaClosed_def, chainMuruaClosed_def, Nat.choose_symm hk]

/-- Sum rule for chain Murua coefficients:
`∑ k ∈ Finset.range n, choose (n - 1) k * chainMuruaClosed R n k = 1` for `1 ≤ n`. -/
theorem sum_choose_chainMuruaClosed (R : Type*) [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, ((n - 1).choose k : R) * chainMuruaClosed R n k = 1 := by
  have hn0 : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ k ∈ Finset.range n,
      ((n - 1).choose k : R) * chainMuruaClosed R n k = 1 / (n : R) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hch0 : ((n - 1).choose k : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [chainMuruaClosed_def]
    field_simp [hn0, hch0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hn0]

private lemma card_upperEdgeFinset_directedChain (m : ℕ) :
    (upperEdgeFinset (directedChain m).underlying).card = m := by
  symm
  conv_lhs => rw [← Fintype.card_fin m, ← Finset.card_univ]
  refine Finset.card_bij (fun (k : Fin m) _ ↦ (k.castSucc, k.succ)) ?_ ?_ ?_
  · intro k _
    rw [mem_upperEdgeFinset]
    refine ⟨Fin.castSucc_lt_succ, ?_⟩
    simp [OrientedMultigraph.underlying_mult, directedChain_dirMult]
  · intro k₁ _ k₂ _ heq
    exact Fin.castSucc_injective m (Prod.mk.inj heq).1
  · intro ⟨i, j⟩ hp
    rw [mem_upperEdgeFinset] at hp
    have hij : i < j := hp.1
    have hmult : 0 < (directedChain m).dirMult i j + (directedChain m).dirMult j i := by
      simpa [OrientedMultigraph.underlying_mult] using hp.2
    simp only [directedChain_dirMult] at hmult
    have hji : (j : ℕ) + 1 ≠ (i : ℕ) := by
      have : (i : ℕ) < (j : ℕ) := hij
      omega
    have hij1 : (i : ℕ) + 1 = (j : ℕ) := by
      by_contra hne
      simp [hne, hji] at hmult
    refine ⟨⟨i.1, by have := j.isLt; omega⟩, Finset.mem_univ _, ?_⟩
    exact Prod.ext (Fin.ext rfl) (Fin.ext hij1)

private lemma simple_directedChain (m : ℕ) (i j : Fin (m + 1)) :
    (directedChain m).underlying.mult i j ≤ 1 := by
  simp only [OrientedMultigraph.underlying_mult, directedChain_dirMult]
  split_ifs with h1 h2 <;> omega

private lemma directedChain_mem_orientations (m : ℕ) :
    directedChain m ∈ orientationsOf (directedChain m).underlying := by
  rw [mem_orientationsOf_iff, OrientedMultigraph.isOrientationOf_iff]
  refine ⟨rfl, fun i j ↦ ?_⟩
  simp only [directedChain_dirMult]
  split_ifs with h1 h2 <;> omega

private lemma card_filter_flipCount_directedChain (m k : ℕ) :
    ((orientationsOf (directedChain m).underlying).filter
      fun g ↦ OrientedMultigraph.flipCount (directedChain m) g = k).card = m.choose k := by
  classical
  let G := (directedChain m).underlying
  let e := orientationFlipEquiv G (directedChain m) (directedChain_mem_orientations m)
  have hm : m = (Finset.univ : Finset (upperEdgeFinset G)).card := by
    rw [Finset.card_univ, Fintype.card_coe, card_upperEdgeFinset_directedChain]
  conv_rhs => rw [hm, ← Finset.card_powersetCard]
  symm
  refine Finset.card_bij
    (fun S _ ↦ (e (fun x : upperEdgeFinset G ↦ decide (x ∈ S))).1) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.mem_filter]
    refine ⟨(e _).2, ?_⟩
    rw [flipCount_orientationFlipEquiv (simple_directedChain m) (directedChain_mem_orientations m)]
    have hfilt : (Finset.univ.filter fun x : upperEdgeFinset G ↦ decide (x ∈ S) = true) = S := by
      ext x; simp
    rw [hfilt, hS.2]
  · intro S₁ _ S₂ _ heq
    have hsub : e (fun x : upperEdgeFinset G ↦ decide (x ∈ S₁)) =
        e (fun x : upperEdgeFinset G ↦ decide (x ∈ S₂)) := Subtype.ext heq
    have hfun := congr_fun (e.injective hsub)
    ext x
    simpa using congr_arg (· = true) (hfun x)
  · intro g hg
    rw [Finset.mem_filter] at hg
    let b : upperEdgeFinset G → Bool := e.symm ⟨g, hg.1⟩
    let S : Finset (upperEdgeFinset G) := Finset.univ.filter fun x ↦ b x = true
    have hS_card : S.card = k := by
      have hflip := flipCount_orientationFlipEquiv (simple_directedChain m)
        (directedChain_mem_orientations m) b
      have hgb : (e b).1 = g := congr_arg Subtype.val (e.apply_symm_apply ⟨g, hg.1⟩)
      rw [hgb, hg.2] at hflip
      exact hflip.symm
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩, ?_⟩
    have hdec : (fun x : upperEdgeFinset G ↦ decide (x ∈ S)) = b := by
      funext x
      cases hbx : b x <;> simp [S, hbx]
    rw [hdec]
    exact congr_arg Subtype.val (e.apply_symm_apply ⟨g, hg.1⟩)

/-- Sum rule for chain Murua coefficients summed over all `2^m` pure orientations of the
`(m + 1)`-vertex undirected chain `(directedChain m).underlying`. -/
theorem sum_orientationsOf_chainMuruaClosed (R : Type*) [Field R] [CharZero R] (m : ℕ) :
    ∑ g ∈ orientationsOf (directedChain m).underlying,
        chainMuruaClosed R (m + 1) (OrientedMultigraph.flipCount (directedChain m) g) = 1 := by
  have hmaps : ∀ g ∈ orientationsOf (directedChain m).underlying,
      OrientedMultigraph.flipCount (directedChain m) g ∈ Finset.range (m + 1) := by
    intro g hg
    rw [Finset.mem_range]
    let e := orientationFlipEquiv (directedChain m).underlying (directedChain m)
      (directedChain_mem_orientations m)
    let b := e.symm ⟨g, hg⟩
    have hgb : (e b).1 = g := congr_arg Subtype.val (e.apply_symm_apply ⟨g, hg⟩)
    have hflip := flipCount_orientationFlipEquiv (simple_directedChain m)
      (directedChain_mem_orientations m) b
    rw [hgb] at hflip
    rw [hflip]
    have hle : (Finset.univ.filter fun x : upperEdgeFinset (directedChain m).underlying ↦
        b x = true).card ≤ (upperEdgeFinset (directedChain m).underlying).card := by
      simpa using Finset.card_filter_le
        (Finset.univ : Finset (upperEdgeFinset (directedChain m).underlying)) (fun x ↦ b x = true)
    rw [card_upperEdgeFinset_directedChain m] at hle
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun g ↦ chainMuruaClosed R (m + 1) (OrientedMultigraph.flipCount (directedChain m) g))]
  calc
    ∑ k ∈ Finset.range (m + 1),
        ∑ g ∈ (orientationsOf (directedChain m).underlying).filter
            (fun g ↦ OrientedMultigraph.flipCount (directedChain m) g = k),
          chainMuruaClosed R (m + 1) (OrientedMultigraph.flipCount (directedChain m) g)
        = ∑ k ∈ Finset.range (m + 1),
            ∑ _ ∈ (orientationsOf (directedChain m).underlying).filter
                (fun g ↦ OrientedMultigraph.flipCount (directedChain m) g = k),
              chainMuruaClosed R (m + 1) k := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun g hg ↦ ?_
          rw [(Finset.mem_filter.mp hg).2]
    _ = ∑ k ∈ Finset.range (m + 1),
          (((orientationsOf (directedChain m).underlying).filter
            (fun g ↦ OrientedMultigraph.flipCount (directedChain m) g = k)).card : R) *
            chainMuruaClosed R (m + 1) k := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ k ∈ Finset.range (m + 1), (m.choose k : R) * chainMuruaClosed R (m + 1) k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [card_filter_flipCount_directedChain m k]
    _ = 1 := by
          simpa using sum_choose_chainMuruaClosed R (n := m + 1) (by omega)

/-! ### Oriented `n`-star graphs -/

/-- Oriented `(n + 1)`-vertex star graph `s_n^{(k)}` with center `0`, incoming leaves `i → 0`
for `1 ≤ i ≤ k`, and outgoing leaves `0 → i` for `k < i ≤ n`. -/
def starGraph (n k : ℕ) : OrientedMultigraph (n + 1) where
  dirMult i j :=
    if (j = 0 ∧ 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k) ∨ (i = 0 ∧ k < (j : ℕ)) then 1 else 0
  loopless i := by
    split_ifs with h <;> [rcases h with ⟨rfl, h1, _⟩ | ⟨rfl, h1⟩ <;> simp at h1; rfl]

/-- Unfolding characterization of `starGraph`. -/
lemma starGraph_def (n k : ℕ) :
    starGraph n k =
      { dirMult := fun i j ↦
          if (j = 0 ∧ 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k) ∨ (i = 0 ∧ k < (j : ℕ)) then 1 else 0
        loopless := fun i ↦ by
          split_ifs with h <;> [rcases h with ⟨rfl, h1, _⟩ | ⟨rfl, h1⟩ <;> simp at h1; rfl] } := by
  rfl

/-- Directed multiplicity of `starGraph n k`. -/
@[simp]
lemma starGraph_dirMult (n k : ℕ) (i j : Fin (n + 1)) :
    (starGraph n k).dirMult i j =
      if (j = 0 ∧ 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k) ∨ (i = 0 ∧ k < (j : ℕ)) then 1 else 0 := by
  rfl

/-- Compatibility of `starGraph` with `threeStarOut`, `fourStarOut`, and `fourStarOneFlip`. -/
theorem starGraph_examples :
    starGraph 2 0 = threeStarOut ∧
      starGraph 3 0 = fourStarOut ∧
      starGraph 3 1 = fourStarOneFlip := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;>
    simp only [starGraph_dirMult, threeStarOut_dirMult, fourStarOut_dirMult,
      fourStarOneFlip_dirMult] <;>
    fin_cases i <;> fin_cases j <;> decide

private lemma underlying_mult_starGraph (n k : ℕ) (i j : Fin (n + 1)) :
    (starGraph n k).underlying.mult i j =
      if (j = 0 ∧ i ≠ 0) ∨ (i = 0 ∧ j ≠ 0) then 1 else 0 := by
  rw [OrientedMultigraph.underlying_mult, starGraph_dirMult, starGraph_dirMult]
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · simp
  · have hjpos : 1 ≤ (j : ℕ) := Fin.pos_iff_ne_zero.mpr hj
    by_cases hjk : (j : ℕ) ≤ k
    · have hnot : ¬ k < (j : ℕ) := not_lt.mpr hjk
      simp [hj, hjpos, hjk, hnot]
    · simp [hj, hjpos, hjk, lt_of_not_ge hjk]
  · have hipos : 1 ≤ (i : ℕ) := Fin.pos_iff_ne_zero.mpr hi
    by_cases hik : (i : ℕ) ≤ k
    · have hnot : ¬ k < (i : ℕ) := not_lt.mpr hik
      simp [hi, hipos, hik, hnot]
    · simp [hi, hipos, hik, lt_of_not_ge hik]
  · simp [hi, hj]

/-- Every star orientation `starGraph n k` has an underlying tree. -/
theorem isTree_starGraph (n k : ℕ) : (starGraph n k).underlying.toSimpleGraph.IsTree := by
  classical
  let H := (starGraph n k).underlying.toSimpleGraph
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hreach : ∀ a : Fin (n + 1), H.Reachable 0 a := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · exact SimpleGraph.Reachable.refl 0
    · refine SimpleGraph.Adj.reachable ?_
      rw [UndirectedMultigraph.toSimpleGraph_adj, underlying_mult_starGraph]
      simp [ha]
  refine ⟨⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩, ?_⟩
  have hcard : H.edgeFinset.card = n := by
    symm
    conv_lhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
    refine Finset.card_bij (fun (t : Fin n) _ ↦ s((0 : Fin (n + 1)), t.succ)) ?_ ?_ ?_
    · intro t _
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        UndirectedMultigraph.toSimpleGraph_adj, underlying_mult_starGraph]
      simp [Fin.succ_ne_zero t]
    · intro t₁ _ t₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Fin.succ_injective n h2
      · exact absurd h1 (Fin.succ_ne_zero t₂).symm
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj := (UndirectedMultigraph.toSimpleGraph_adj _ x y).mp
          (SimpleGraph.mem_edgeFinset.mp he)
        rw [underlying_mult_starGraph] at hadj
        split_ifs at hadj with hcond
        · rcases hcond with ⟨rfl, hx⟩ | ⟨rfl, hy⟩
          · obtain ⟨t, rfl⟩ := Fin.eq_succ_of_ne_zero hx
            exact ⟨t, Finset.mem_univ _, Sym2.eq_swap⟩
          · obtain ⟨t, rfl⟩ := Fin.eq_succ_of_ne_zero hy
            exact ⟨t, Finset.mem_univ _, rfl⟩
        · simp at hadj
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, Nat.card_eq_fintype_card,
    Fintype.card_fin, hcard]

/-- Every star orientation `starGraph n k` has a simple underlying multigraph (`mult ≤ 1`). -/
theorem starGraph_simple (n k : ℕ) (i j : Fin (n + 1)) :
    (starGraph n k).underlying.mult i j ≤ 1 := by
  rw [underlying_mult_starGraph]
  split_ifs <;> omega

/-- `starGraph n k` belongs to `orientationsOf (starGraph n 0).underlying`. -/
theorem starGraph_mem_orientationsOf (n k : ℕ) :
    starGraph n k ∈ orientationsOf (starGraph n 0).underlying := by
  rw [mem_orientationsOf_iff, OrientedMultigraph.isOrientationOf_iff]
  refine ⟨?_, fun i j ↦ ?_⟩
  · ext i j
    rw [underlying_mult_starGraph, underlying_mult_starGraph]
  · simp only [starGraph_dirMult]
    rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
    · left; simp
    · by_cases hjk : (j : ℕ) ≤ k
      · left; simp [not_lt.mpr hjk]
      · right; simp [hjk]
    · by_cases hik : (i : ℕ) ≤ k
      · right; simp [not_lt.mpr hik]
      · left; simp [hik]
    · left; simp [hi, hj]

end Papers.arxiv_2609_40291
