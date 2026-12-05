module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Constrained Nonnegative
   Gram Feasibility is $\exists\mathbb{R}$-Complete", arXiv:2603.19976,
   https://arxiv.org/abs/2603.19976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19976.Reduction

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Consequences, Anchor Frame Rigidity, and Higher Fixed-Rank Reduction

Formalizes Section 5 of `arXiv:2603.19976`:
- `rank_lift`: embedding rank-2 realizations into `ℝ_+^r` (`r ≥ 2`),
- `gram3NotGram2Witness`: separating witness showing that rank-3 feasibility does not imply
  rank-2 feasibility on the same instance (documenting the proof gap in Subsection 5.3),
- `anchor_frame_rigidity`: uniqueness up to coordinate
  permutation of `r` orthonormal nonnegative anchor rows in `ℝ_+^r`,
- `reduceETRAMIToGramFixedR`, `reduceETRAMIToGramFixedR_sound`,
  `reduceETRAMIToGramFixedR_complete`: direct polynomial-time reduction from $\textsc{ETR-AMI}$
  to
  constrained rank-$r$ nonnegative Gram feasibility for every fixed `r ≥ 2`,
- `arithmetic_representability`.

## Main declarations

- `rank_lift`
- `gram3NotGram2Witness`, `gram3NotGram2Witness_feasibleInRank3`,
  `gram3NotGram2Witness_not_feasibleInRank2`
- `IsAnchorFrame`, `anchor_frame_rigidity`, `exists_normalized_frame_anchors`
- `reduceETRAMIToGramFixedR`, `reduceETRAMIToGramFixedR_sound`, `reduceETRAMIToGramFixedR_complete`,
  `reduceETRAMIToGramFixedR_isFeasible_iff`
- `arithmetic_representability`

## Source correspondence

- `05_consequences.tex` (Section 5).

## Formalization Notes

See `README.md#formalization-notes` for the Subsection 5.3 identity-reduction proof gap
(`gram3NotGram2Witness`).
-/

@[expose] public section

namespace Papers.arxiv_2603_19976

/-! ### Subsection 5.2: Exact Arithmetic Representability -/

/-- Exact arithmetic representability: every
$\textsc{ETR-AMI}$ system `I` over `n` nonnegative real variables and `m` constraints admits a
constrained rank-2 nonnegative Gram feasibility instance `reduceETRAMIToGram2 I` of size
`(n + 2, n + 3, m)` whose rank-2 feasibility is equivalent to satisfiability of `I`. -/
theorem arithmetic_representability (I : ETRAMIInstance) :
    (reduceETRAMIToGram2 I).numRows = I.numVars + 2 ∧
      (reduceETRAMIToGram2 I).specifiedEntries.length = I.numVars + 3 ∧
      (reduceETRAMIToGram2 I).affineConstraints.length = I.constraints.length ∧
      ((reduceETRAMIToGram2 I).IsFeasibleInRank 2 ↔ I.IsSatisfiable) :=
  ⟨rfl, specifiedEntries_length_reduceETRAMIToGram2 I,
    affineConstraints_length_reduceETRAMIToGram2 I,
    reduceETRAMIToGram2_isFeasible_iff I⟩

/-! ### Subsection 5.3: Rank Lifting and Separating Witness -/

/-- Zero-pad the columns of an `n × 2` matrix to an `n × r` matrix. -/
def padCols2ToR {n : ℕ} (r : ℕ) (H : Matrix (Fin n) (Fin 2) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  fun i k ↦ if hk : k.val < 2 then H i ⟨k.val, hk⟩ else 0

lemma isNonnegMatrix_padCols2ToR {n r : ℕ} {H : Matrix (Fin n) (Fin 2) ℝ}
    (hH : IsNonnegMatrix H) : IsNonnegMatrix (padCols2ToR r H) := by
  intro i k
  dsimp only [padCols2ToR]
  split_ifs with hk
  · exact hH i ⟨k.val, hk⟩
  · exact le_rfl

lemma gramMatrix_padCols2ToR {n r : ℕ} (hr : 2 ≤ r) (H : Matrix (Fin n) (Fin 2) ℝ) :
    gramMatrix (padCols2ToR r H) = gramMatrix H := by
  ext i j
  simp only [gramMatrix_apply, padCols2ToR, Fin.sum_univ_two]
  have hsplit : ∑ k : Fin r,
      (if hk : k.val < 2 then H i ⟨k.val, hk⟩ else 0) *
      (if hk : k.val < 2 then H j ⟨k.val, hk⟩ else 0) =
      H i 0 * H j 0 + H i 1 * H j 1 := by
    rw [← Finset.sum_subset (s₁ := {⟨0, by omega⟩, ⟨1, by omega⟩})
      (Finset.subset_univ _)]
    · rw [Finset.sum_pair (by intro h; injection h with h'; omega)]
      simp
    · intro k _ hk_not
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk_not
      push Not at hk_not
      have hk_ge : ¬ k.val < 2 := by
        have hk0 : k.val ≠ 0 := fun h0' ↦ hk_not.1 (Fin.ext h0')
        have hk1 : k.val ≠ 1 := fun h1' ↦ hk_not.2 (Fin.ext h1')
        omega
      simp [hk_ge]
  exact hsplit

/-- Rank lifting: for every `r ≥ 2`, any instance of constrained
nonnegative Gram feasibility that is feasible in rank `2` is also feasible in rank `r`. -/
theorem rank_lift {G : ConstrainedGramInstance} {r : ℕ} (hr : 2 ≤ r)
    (hG : G.IsFeasibleInRank 2) : G.IsFeasibleInRank r := by
  rcases hG with ⟨H, hH, hspec, haff⟩
  refine ⟨padCols2ToR r H, isNonnegMatrix_padCols2ToR hH, ?_, ?_⟩
  · intro e he
    rw [gramMatrix_padCols2ToR hr]
    exact hspec e he
  · intro ac hac
    rw [gramMatrix_padCols2ToR hr]
    exact haff ac hac

/-- Concrete `3 × 3` constrained Gram instance `W = I_3` (`W_{aa} = 1`, `W_{ab} = 0` for `a ≠ b`),
which is feasible in rank `3` but infeasible in rank `2`. -/
def gram3NotGram2Witness : ConstrainedGramInstance where
  numRows := 3
  specifiedEntries :=
    [ ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 2, 1⟩,
      ⟨0, 1, 0⟩, ⟨0, 2, 0⟩, ⟨1, 2, 0⟩ ]
  affineConstraints := []

/-- `gram3NotGram2Witness` is feasible in rank `3` via the `3 × 3` identity matrix. -/
theorem gram3NotGram2Witness_feasibleInRank3 : gram3NotGram2Witness.IsFeasibleInRank 3 := by
  rw [ConstrainedGramInstance.isFeasibleInRank_iff]
  simp only [ConstrainedGramInstance.isRealizedBy_iff, gram3NotGram2Witness]
  let H3 : Matrix (Fin 3) (Fin 3) ℝ := fun i k ↦ if i = k then 1 else 0
  refine ⟨H3, ?_, ?_, ?_⟩
  · intro i k
    dsimp only [H3]
    split_ifs <;> norm_num
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [gramMatrix_apply, Fin.sum_univ_three]; dsimp [H3]; norm_num)
  · intro ac hac
    cases hac

/-- `gram3NotGram2Witness` is infeasible in rank `2` (three pairwise orthogonal unit vectors in
`ℝ_+^2` cannot exist). -/
theorem gram3NotGram2Witness_not_feasibleInRank2 :
    ¬ gram3NotGram2Witness.IsFeasibleInRank 2 := by
  rw [ConstrainedGramInstance.isFeasibleInRank_iff]
  simp only [ConstrainedGramInstance.isRealizedBy_iff, gram3NotGram2Witness]
  rintro ⟨H, hH, hspec, _⟩
  have h00 : H 0 0 * H 0 0 + H 0 1 * H 0 1 = 1 := by
    simpa [gramMatrix_apply, Fin.sum_univ_two] using hspec ⟨0, 0, 1⟩ (by simp)
  have h11 : H 1 0 * H 1 0 + H 1 1 * H 1 1 = 1 := by
    simpa [gramMatrix_apply, Fin.sum_univ_two] using hspec ⟨1, 1, 1⟩ (by simp)
  have h22 : H 2 0 * H 2 0 + H 2 1 * H 2 1 = 1 := by
    simpa [gramMatrix_apply, Fin.sum_univ_two] using hspec ⟨2, 2, 1⟩ (by simp)
  have h01 : H 0 0 * H 1 0 + H 0 1 * H 1 1 = 0 := by
    simpa [gramMatrix_apply, Fin.sum_univ_two] using hspec ⟨0, 1, 0⟩ (by simp)
  have h02 : H 0 0 * H 2 0 + H 0 1 * H 2 1 = 0 := by
    simpa [gramMatrix_apply, Fin.sum_univ_two] using hspec ⟨0, 2, 0⟩ (by simp)
  have h12 : H 1 0 * H 2 0 + H 1 1 * H 2 1 = 0 := by
    simpa [gramMatrix_apply, Fin.sum_univ_two] using hspec ⟨1, 2, 0⟩ (by simp)
  have nn00 := hH 0 0; have nn01 := hH 0 1
  have nn10 := hH 1 0; have nn11 := hH 1 1
  have nn20 := hH 2 0; have nn21 := hH 2 1
  have p01_0 : H 0 0 * H 1 0 = 0 := by nlinarith
  have p01_1 : H 0 1 * H 1 1 = 0 := by nlinarith
  have p02_0 : H 0 0 * H 2 0 = 0 := by nlinarith
  have p02_1 : H 0 1 * H 2 1 = 0 := by nlinarith
  have p12_0 : H 1 0 * H 2 0 = 0 := by nlinarith
  have p12_1 : H 1 1 * H 2 1 = 0 := by nlinarith
  rcases mul_eq_zero.mp p01_0 with z00 | z10
  · have h01_nz : H 0 1 ≠ 0 := by intro h; rw [z00, h] at h00; norm_num at h00
    have z11 : H 1 1 = 0 := (mul_eq_zero.mp p01_1).resolve_left h01_nz
    have z21 : H 2 1 = 0 := (mul_eq_zero.mp p02_1).resolve_left h01_nz
    have h10_nz : H 1 0 ≠ 0 := by intro h; rw [h, z11] at h11; norm_num at h11
    have z20 : H 2 0 = 0 := (mul_eq_zero.mp p12_0).resolve_left h10_nz
    rw [z20, z21] at h22; norm_num at h22
  · have h11_nz : H 1 1 ≠ 0 := by intro h; rw [z10, h] at h11; norm_num at h11
    have z01 : H 0 1 = 0 := (mul_eq_zero.mp p01_1).resolve_right h11_nz
    have z21 : H 2 1 = 0 := (mul_eq_zero.mp p12_1).resolve_left h11_nz
    have h00_nz : H 0 0 ≠ 0 := by intro h; rw [h, z01] at h00; norm_num at h00
    have z20 : H 2 0 = 0 := (mul_eq_zero.mp p02_0).resolve_left h00_nz
    rw [z20, z21] at h22; norm_num at h22

/-- Rank-2 feasibility and rank-3 feasibility do not coincide on the same instance
(`README.md#formalization-notes`). -/
theorem not_iff_of_rank2_rank3 :
    ¬ (∀ G : ConstrainedGramInstance, G.IsFeasibleInRank 2 ↔ G.IsFeasibleInRank 3) := by
  intro h
  exact gram3NotGram2Witness_not_feasibleInRank2
    ((h gram3NotGram2Witness).mpr gram3NotGram2Witness_feasibleInRank3)

/-! ### Subsection 5.4: Anchor Frame Rigidity and
Higher Fixed-Rank Reduction -/

/-- Anchor frame condition: `r` distinguished indices
`e_1, ..., e_r` satisfy `W_{e_a e_b} = δ_{ab}` for all `a, b : Fin r`. -/
def IsAnchorFrame {N r : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (e : Fin r → Fin N) : Prop :=
  ∀ a b : Fin r, W (e a) (e b) = if a = b then 1 else 0

/-- **Anchor frame rigidity**: if `H ∈ ℝ_+^{N × r}` realizes
an anchor frame `W_{e_a e_b} = δ_{ab}`, then up to a common permutation `σ` of the `r` columns,
each row `h_{e_a}` is the `a`-th standard basis vector `e_a^{(r)}`. -/
theorem anchor_frame_rigidity {N r : ℕ} {H : Matrix (Fin N) (Fin r) ℝ}
    (hH : IsNonnegMatrix H) {e : Fin r → Fin N}
    (hanc : IsAnchorFrame (gramMatrix H) e) :
    ∃ σ : Equiv.Perm (Fin r), ∀ a t : Fin r, H (e a) t = if a = σ t then 1 else 0 := by
  have hex_pos : ∀ a : Fin r, ∃ t : Fin r, 0 < H (e a) t := by
    intro a
    by_contra hnone
    push Not at hnone
    have hdiag := hanc a a
    simp only [↓reduceIte, gramMatrix_apply] at hdiag
    have hsum0 : ∑ t : Fin r, H (e a) t * H (e a) t = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have ht0 : H (e a) t = 0 := le_antisymm (hnone t) (hH (e a) t)
      simp [ht0]
    linarith
  choose f hf_pos using hex_pos
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have horth := hanc a b
    simp only [hne, ↓reduceIte, gramMatrix_apply] at horth
    have hterm : H (e a) (f a) * H (e b) (f a) ≤
        ∑ t : Fin r, H (e a) t * H (e b) t :=
      Finset.single_le_sum (fun t _ ↦ mul_nonneg (hH (e a) t) (hH (e b) t))
        (Finset.mem_univ (f a))
    have hpos_prod : 0 < H (e a) (f a) * H (e b) (f a) := by
      have hb_pos : 0 < H (e b) (f a) := hab ▸ hf_pos b
      exact mul_pos (hf_pos a) hb_pos
    linarith
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  let τ : Equiv.Perm (Fin r) := Equiv.ofBijective f hf_bij
  refine ⟨τ.symm, fun a t ↦ ?_⟩
  have hτ_pos : ∀ b : Fin r, 0 < H (e b) (τ b) := fun b ↦ hf_pos b
  by_cases hat : a = τ.symm t
  · subst hat
    simp only [↓reduceIte]
    have hdiag := hanc (τ.symm t) (τ.symm t)
    simp only [↓reduceIte, gramMatrix_apply] at hdiag
    have hsingle : ∑ s : Fin r, H (e (τ.symm t)) s * H (e (τ.symm t)) s =
        H (e (τ.symm t)) t * H (e (τ.symm t)) t := by
      rw [Finset.sum_eq_single t]
      · intro s _ hst
        have hne_ab : τ.symm t ≠ τ.symm s := fun h ↦ hst (τ.symm.injective h).symm
        have horth := hanc (τ.symm t) (τ.symm s)
        simp only [hne_ab, ↓reduceIte, gramMatrix_apply] at horth
        have hle : H (e (τ.symm t)) s * H (e (τ.symm s)) s ≤
            ∑ u : Fin r, H (e (τ.symm t)) u * H (e (τ.symm s)) u :=
          Finset.single_le_sum (fun u _ ↦ mul_nonneg (hH (e (τ.symm t)) u) (hH (e (τ.symm s)) u))
            (Finset.mem_univ s)
        have hprod0 : H (e (τ.symm t)) s * H (e (τ.symm s)) s = 0 :=
          le_antisymm (by linarith) (mul_nonneg (hH _ _) (hH _ _))
        have hs_pos : 0 < H (e (τ.symm s)) s := by
          simpa using hτ_pos (τ.symm s)
        have h0 : H (e (τ.symm t)) s = 0 := (mul_eq_zero.mp hprod0).resolve_right hs_pos.ne'
        simp [h0]
      · intro ht_not
        exact (ht_not (Finset.mem_univ t)).elim
    rw [hsingle] at hdiag
    have hnn := hH (e (τ.symm t)) t
    nlinarith
  · simp only [hat, ↓reduceIte]
    have horth := hanc a (τ.symm t)
    simp only [hat, ↓reduceIte, gramMatrix_apply] at horth
    have hle : H (e a) t * H (e (τ.symm t)) t ≤
        ∑ s : Fin r, H (e a) s * H (e (τ.symm t)) s :=
      Finset.single_le_sum (fun s _ ↦ mul_nonneg (hH (e a) s) (hH (e (τ.symm t)) s))
        (Finset.mem_univ t)
    have hprod0 : H (e a) t * H (e (τ.symm t)) t = 0 :=
      le_antisymm (by linarith) (mul_nonneg (hH _ _) (hH _ _))
    have ht_pos : 0 < H (e (τ.symm t)) t := by
      simpa using hτ_pos (τ.symm t)
    exact (mul_eq_zero.mp hprod0).resolve_right ht_pos.ne'

/-- Permute columns of `H : Matrix (Fin N) (Fin r) ℝ` by `σ : Equiv.Perm (Fin r)`. -/
def permCols {N r : ℕ} (σ : Equiv.Perm (Fin r)) (H : Matrix (Fin N) (Fin r) ℝ) :
    Matrix (Fin N) (Fin r) ℝ :=
  fun i t ↦ H i (σ t)

lemma isNonnegMatrix_permCols {N r : ℕ} (σ : Equiv.Perm (Fin r)) {H : Matrix (Fin N) (Fin r) ℝ}
    (hH : IsNonnegMatrix H) : IsNonnegMatrix (permCols σ H) :=
  fun i t ↦ hH i (σ t)

lemma gramMatrix_permCols {N r : ℕ} (σ : Equiv.Perm (Fin r)) (H : Matrix (Fin N) (Fin r) ℝ) :
    gramMatrix (permCols σ H) = gramMatrix H := by
  ext i j
  simp only [gramMatrix_apply, permCols]
  exact Equiv.sum_comp σ fun t ↦ H i t * H j t

/-- Normalization of anchor frame realizations: any nonnegative realization `H₀` of an anchor
frame `e_1, ..., e_r` may be replaced (via column permutation) by a nonnegative realization `H`
with the same Gram matrix such that `h_{e_a} = e_a^{(r)}` for all `a : Fin r`. -/
theorem exists_normalized_frame_anchors {N r : ℕ} {H₀ : Matrix (Fin N) (Fin r) ℝ}
    (hH₀ : IsNonnegMatrix H₀) {e : Fin r → Fin N}
    (hanc : IsAnchorFrame (gramMatrix H₀) e) :
    ∃ H : Matrix (Fin N) (Fin r) ℝ,
      IsNonnegMatrix H ∧ gramMatrix H = gramMatrix H₀ ∧
      ∀ a t : Fin r, H (e a) t = if a = t then 1 else 0 := by
  rcases anchor_frame_rigidity hH₀ hanc with ⟨σ, hσ⟩
  refine ⟨permCols σ.symm H₀, isNonnegMatrix_permCols σ.symm hH₀, gramMatrix_permCols σ.symm H₀, ?_⟩
  intro a t
  dsimp only [permCols]
  rw [hσ a (σ.symm t), Equiv.apply_symm_apply]

/-- `a`-th anchor index `e_a` in `Fin (n + r)`. -/
def frameAnchor (n r : ℕ) (a : Fin r) : Fin (n + r) := ⟨a.val, by omega⟩

/-- Variable row index `u_i = i + r` in `Fin (n + r)` for `i : Fin n`. -/
def frameVarRow {n : ℕ} (r : ℕ) (i : Fin n) : Fin (n + r) := ⟨i.val + r, by omega⟩

/-- Higher fixed-rank reduction: for every fixed `r ≥ 2`,
maps an $\textsc{ETR-AMI}$ instance `I` with `n` variables and `m` constraints to a constrained
rank-`r` nonnegative Gram feasibility instance on `n + r` rows. -/
def reduceETRAMIToGramFixedR (r : ℕ) (hr : 2 ≤ r) (I : ETRAMIInstance) :
    ConstrainedGramInstance where
  numRows := I.numVars + r
  specifiedEntries :=
    ((List.finRange r).flatMap fun a ↦
      (List.finRange r).map fun b ↦
        ⟨frameAnchor I.numVars r a, frameAnchor I.numVars r b, if a = b then 1 else 0⟩) ++
    ((List.finRange I.numVars).flatMap fun i ↦
      ⟨frameAnchor I.numVars r ⟨1, by omega⟩, frameVarRow r i, 1⟩ ::
      ((List.finRange r).drop 2).map fun t ↦
        ⟨frameAnchor I.numVars r t, frameVarRow r i, 0⟩)
  affineConstraints :=
    let e1 := frameAnchor I.numVars r ⟨0, by omega⟩
    I.constraints.map fun c ↦
      match c with
      | .one i => ⟨[⟨1, e1, frameVarRow r i⟩], 1⟩
      | .add i j k =>
          ⟨[⟨1, e1, frameVarRow r j⟩,
            ⟨1, e1, frameVarRow r k⟩,
            ⟨-1, e1, frameVarRow r i⟩], 0⟩
      | .mul i j k =>
          ⟨[⟨1, frameVarRow r j, frameVarRow r k⟩,
            ⟨-1, e1, frameVarRow r i⟩], 1⟩

/-- **Soundness** of `reduceETRAMIToGramFixedR`:
if `I : ETRAMIInstance` is satisfiable, then `reduceETRAMIToGramFixedR r hr I` is feasible
in rank `r`. -/
theorem reduceETRAMIToGramFixedR_sound {r : ℕ} (hr : 2 ≤ r) {I : ETRAMIInstance}
    (hI : I.IsSatisfiable) : (reduceETRAMIToGramFixedR r hr I).IsFeasibleInRank r := by
  rw [ConstrainedGramInstance.isFeasibleInRank_iff]
  simp only [ConstrainedGramInstance.isRealizedBy_iff, reduceETRAMIToGramFixedR]
  rcases hI with ⟨x, hx_nonneg, hx_sat⟩
  let H : Matrix (Fin (I.numVars + r)) (Fin r) ℝ := fun row col ↦
    if hrow : row.val < r then
      if row.val = col.val then 1 else 0
    else if col.val = 0 then x ⟨row.val - r, by have := row.isLt; omega⟩
    else if col.val = 1 then 1
    else 0
  have hanc : ∀ a t : Fin r, H (frameAnchor I.numVars r a) t = if a = t then 1 else 0 := by
    intro a t
    simp only [H, frameAnchor, a.isLt, ↓reduceDIte]
    by_cases hat : a = t
    · subst hat; simp
    · have hne : a.val ≠ t.val := fun h ↦ hat (Fin.ext h)
      simp [hat, hne]
  have hvar : ∀ (i : Fin I.numVars) (t : Fin r),
      H (frameVarRow r i) t = if t.val = 0 then x i else if t.val = 1 then 1 else 0 := by
    intro i t
    have hnlt : ¬ (i.val + r < r) := by omega
    simp only [H, frameVarRow, hnlt, ↓reduceDIte]
    split_ifs
    · congr 1; ext; dsimp; omega
    · rfl
    · rfl
  have hW_e1_u : ∀ i : Fin I.numVars,
      (gramMatrix H) (frameAnchor I.numVars r ⟨0, by omega⟩) (frameVarRow r i) = x i := by
    intro i
    simp only [gramMatrix_apply]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [hanc, hvar]
    · intro t _ ht0
      have h0t : (⟨0, by omega⟩ : Fin r) ≠ t := fun h ↦ ht0 h.symm
      simp [hanc, h0t]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hW_u_u : ∀ j k : Fin I.numVars,
      (gramMatrix H) (frameVarRow r j) (frameVarRow r k) = x j * x k + 1 := by
    intro j k
    simp only [gramMatrix_apply]
    rw [← Finset.sum_subset (s₁ := {⟨0, by omega⟩, ⟨1, by omega⟩})
      (Finset.subset_univ _)]
    · rw [Finset.sum_pair (by intro h; injection h with h'; omega)]
      simp [hvar]
    · intro t _ ht_not
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht_not
      push Not at ht_not
      have ht0 : t.val ≠ 0 := fun h0 ↦ ht_not.1 (Fin.ext h0)
      have ht1 : t.val ≠ 1 := fun h1 ↦ ht_not.2 (Fin.ext h1)
      simp [hvar, ht0, ht1]
  refine ⟨H, ?_, ?_, ?_⟩
  · intro row col
    dsimp only [H]
    split_ifs
    · norm_num
    · norm_num
    · exact hx_nonneg _
    · norm_num
    · norm_num
  · intro entry hentry
    rw [List.mem_append, List.mem_flatMap, List.mem_flatMap] at hentry
    rcases hentry with ⟨a, _, hb⟩ | ⟨i, _, hi⟩
    · rw [List.mem_map] at hb
      rcases hb with ⟨b, _, rfl⟩
      simp only [gramMatrix_apply, hanc]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, Rat.cast_one]
        rw [Finset.sum_eq_single a]
        · simp
        · intro t _ hta
          have hat : a ≠ t := hta.symm
          simp [hat]
        · intro hmem; exact (hmem (Finset.mem_univ a)).elim
      · simp only [hab, ↓reduceIte, Rat.cast_zero]
        apply Finset.sum_eq_zero
        intro t _
        by_cases hat : a = t
        · subst hat
          have hba : b ≠ a := Ne.symm hab
          simp [hba]
        · simp [hat]
    · simp only [List.mem_cons, List.mem_map] at hi
      rcases hi with rfl | ⟨t, ht, rfl⟩
      · simp only [gramMatrix_apply]
        rw [Finset.sum_eq_single ⟨1, by omega⟩]
        · simp [hanc, hvar]
        · intro s _ hs1
          have h1s : (⟨1, by omega⟩ : Fin r) ≠ s := fun h ↦ hs1 h.symm
          simp [hanc, h1s]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · have ht_ge : 2 ≤ t.val := by
          rcases List.mem_iff_getElem.mp ht with ⟨k, _, hk⟩
          rw [List.getElem_drop, List.getElem_finRange] at hk
          subst hk; dsimp; omega
        simp only [gramMatrix_apply, Rat.cast_zero]
        apply Finset.sum_eq_zero
        intro s _
        by_cases hts : t = s
        · subst hts
          have hs0 : t.val ≠ 0 := by omega
          have hs1 : t.val ≠ 1 := by omega
          simp [hanc, hvar, hs0, hs1]
        · simp [hanc, hts]
  · intro ac hac
    rw [List.mem_map] at hac
    rcases hac with ⟨c, hc, rfl⟩
    have hsat := hx_sat c hc
    cases c with
    | one i =>
      simp only [ETRAMIConstraint.satisfies_one] at hsat
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_one,
        one_mul, add_zero, hW_e1_u, hsat]
    | add i j k =>
      simp only [ETRAMIConstraint.satisfies_add] at hsat
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_one,
        Rat.cast_neg, Rat.cast_zero, one_mul, neg_one_mul, add_zero, hW_e1_u]
      linarith
    | mul i j k =>
      simp only [ETRAMIConstraint.satisfies_mul] at hsat
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_one,
        Rat.cast_neg, one_mul, neg_one_mul, add_zero, hW_u_u, hW_e1_u]
      linarith

/-- **Completeness** of `reduceETRAMIToGramFixedR`:
if `reduceETRAMIToGramFixedR r hr I` is feasible in rank `r`, then `I : ETRAMIInstance` is
satisfiable. -/
theorem reduceETRAMIToGramFixedR_complete {r : ℕ} (hr : 2 ≤ r) {I : ETRAMIInstance}
    (hJ : (reduceETRAMIToGramFixedR r hr I).IsFeasibleInRank r) : I.IsSatisfiable := by
  rw [ConstrainedGramInstance.isFeasibleInRank_iff] at hJ
  simp only [ConstrainedGramInstance.isRealizedBy_iff, reduceETRAMIToGramFixedR] at hJ
  rcases hJ with ⟨H₀, hH₀, hspec, haff⟩
  have hanc₀ : IsAnchorFrame (gramMatrix H₀) (frameAnchor I.numVars r) := by
    intro a b
    have hmem : (⟨frameAnchor I.numVars r a, frameAnchor I.numVars r b,
        if a = b then 1 else 0⟩ : SpecifiedGramEntry (I.numVars + r)) ∈
        ((List.finRange r).flatMap fun a' ↦
          (List.finRange r).map fun b' ↦
            ⟨frameAnchor I.numVars r a', frameAnchor I.numVars r b',
              if a' = b' then 1 else 0⟩) ++
        ((List.finRange I.numVars).flatMap fun i ↦
          ⟨frameAnchor I.numVars r ⟨1, by omega⟩, frameVarRow r i, 1⟩ ::
          ((List.finRange r).drop 2).map fun t ↦
            ⟨frameAnchor I.numVars r t, frameVarRow r i, 0⟩) := by
      apply List.mem_append_left
      rw [List.mem_flatMap]
      refine ⟨a, List.mem_finRange a, ?_⟩
      rw [List.mem_map]
      exact ⟨b, List.mem_finRange b, rfl⟩
    have hsp := hspec _ hmem
    by_cases hab : a = b
    · subst hab; simpa using hsp
    · simpa [hab] using hsp
  rcases exists_normalized_frame_anchors hH₀ hanc₀ with ⟨H, hH, hGram, hanc⟩
  have hu_coord : ∀ (i : Fin I.numVars) (t : Fin r),
      H (frameVarRow r i) t =
        if t.val = 0 then H (frameVarRow r i) ⟨0, by omega⟩
        else if t.val = 1 then 1 else 0 := by
    intro i t
    by_cases ht0 : t.val = 0
    · have ht_eq : t = ⟨0, by omega⟩ := Fin.ext ht0
      rw [ht_eq]; simp
    · by_cases ht1 : t.val = 1
      · have ht_eq : t = ⟨1, by omega⟩ := Fin.ext ht1
        rw [ht_eq]
        simp only [↓reduceIte, Nat.one_ne_zero]
        have hmem : (⟨frameAnchor I.numVars r ⟨1, by omega⟩, frameVarRow r i, 1⟩ :
            SpecifiedGramEntry (I.numVars + r)) ∈
            ((List.finRange r).flatMap fun a' ↦
              (List.finRange r).map fun b' ↦
                ⟨frameAnchor I.numVars r a', frameAnchor I.numVars r b',
                  if a' = b' then 1 else 0⟩) ++
            ((List.finRange I.numVars).flatMap fun i' ↦
              ⟨frameAnchor I.numVars r ⟨1, by omega⟩, frameVarRow r i', 1⟩ ::
              ((List.finRange r).drop 2).map fun t' ↦
                ⟨frameAnchor I.numVars r t', frameVarRow r i', 0⟩) := by
          apply List.mem_append_right
          rw [List.mem_flatMap]
          exact ⟨i, List.mem_finRange i, List.Mem.head _⟩
        have hsp := hspec _ hmem
        rw [← hGram] at hsp
        simp only [gramMatrix_apply, Rat.cast_one] at hsp
        rw [Finset.sum_eq_single ⟨1, by omega⟩] at hsp
        · simp only [hanc, ↓reduceIte, one_mul] at hsp
          exact hsp
        · intro s _ hs1
          have h1s : (⟨1, by omega⟩ : Fin r) ≠ s := fun h ↦ hs1 h.symm
          simp [hanc, h1s]
        · intro hmem'; exact (hmem' (Finset.mem_univ _)).elim
      · simp only [ht0, ht1, ↓reduceIte]
        have ht_ge : 2 ≤ t.val := by omega
        have ht_drop : t ∈ (List.finRange r).drop 2 := by
          rw [List.mem_iff_getElem]
          refine ⟨t.val - 2, by simp; omega, ?_⟩
          rw [List.getElem_drop, List.getElem_finRange]
          ext; dsimp; omega
        let fEntry : Fin r → SpecifiedGramEntry (I.numVars + r) :=
          fun t' ↦ ⟨frameAnchor I.numVars r t', frameVarRow r i, 0⟩
        have hmem : fEntry t ∈
            ((List.finRange r).flatMap fun a' ↦
              (List.finRange r).map fun b' ↦
                ⟨frameAnchor I.numVars r a', frameAnchor I.numVars r b',
                  if a' = b' then 1 else 0⟩) ++
            ((List.finRange I.numVars).flatMap fun i' ↦
              ⟨frameAnchor I.numVars r ⟨1, by omega⟩, frameVarRow r i', 1⟩ ::
              ((List.finRange r).drop 2).map fun t' ↦
                ⟨frameAnchor I.numVars r t', frameVarRow r i', 0⟩) := by
          apply List.mem_append_right
          rw [List.mem_flatMap]
          refine ⟨i, List.mem_finRange i, List.Mem.tail _ ?_⟩
          exact List.mem_map_of_mem (f := fEntry) ht_drop
        have hsp := hspec _ hmem
        rw [← hGram] at hsp
        simp only [fEntry, gramMatrix_apply, Rat.cast_zero] at hsp
        rw [Finset.sum_eq_single t] at hsp
        · simp only [hanc, ↓reduceIte, one_mul] at hsp
          exact hsp
        · intro s _ hst
          have hts : t ≠ s := hst.symm
          simp [hanc, hts]
        · intro hmem'; exact (hmem' (Finset.mem_univ _)).elim
  have hW_e1_u : ∀ i : Fin I.numVars,
      (gramMatrix H) (frameAnchor I.numVars r ⟨0, by omega⟩) (frameVarRow r i) =
        H (frameVarRow r i) ⟨0, by omega⟩ := by
    intro i
    simp only [gramMatrix_apply]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [hanc]
    · intro s _ hs0
      have h0s : (⟨0, by omega⟩ : Fin r) ≠ s := fun h ↦ hs0 h.symm
      simp [hanc, h0s]
    · intro hmem'; exact (hmem' (Finset.mem_univ _)).elim
  have hW_u_u : ∀ j k : Fin I.numVars,
      (gramMatrix H) (frameVarRow r j) (frameVarRow r k) =
        H (frameVarRow r j) ⟨0, by omega⟩ * H (frameVarRow r k) ⟨0, by omega⟩ + 1 := by
    intro j k
    simp only [gramMatrix_apply]
    rw [← Finset.sum_subset (s₁ := {⟨0, by omega⟩, ⟨1, by omega⟩})
      (Finset.subset_univ _)]
    · rw [Finset.sum_pair (by intro h; injection h with h'; omega)]
      rw [hu_coord j ⟨0, by omega⟩, hu_coord k ⟨0, by omega⟩,
        hu_coord j ⟨1, by omega⟩, hu_coord k ⟨1, by omega⟩]
      simp
    · intro t _ ht_not
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht_not
      push Not at ht_not
      have ht0 : t.val ≠ 0 := fun h0 ↦ ht_not.1 (Fin.ext h0)
      have ht1 : t.val ≠ 1 := fun h1 ↦ ht_not.2 (Fin.ext h1)
      rw [hu_coord j t, hu_coord k t]
      simp [ht0, ht1]
  refine ⟨fun i ↦ H (frameVarRow r i) ⟨0, by omega⟩, fun i ↦ hH _ _, ?_⟩
  intro c hc
  have hac := haff _ (List.mem_map_of_mem hc)
  rw [← hGram] at hac
  cases c with
  | one i =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_one,
      one_mul, add_zero, hW_e1_u] at hac
    simpa [ETRAMIConstraint.satisfies_one] using hac
  | add i j k =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_one,
      Rat.cast_neg, Rat.cast_zero, one_mul, neg_one_mul, add_zero, hW_e1_u] at hac
    simp only [ETRAMIConstraint.satisfies_add]
    linarith
  | mul i j k =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_one,
      Rat.cast_neg, one_mul, neg_one_mul, add_zero, hW_u_u, hW_e1_u] at hac
    simp only [ETRAMIConstraint.satisfies_mul]
    linarith

/-- Equivalence characterization for `reduceETRAMIToGramFixedR`. -/
theorem reduceETRAMIToGramFixedR_isFeasible_iff {r : ℕ} (hr : 2 ≤ r) (I : ETRAMIInstance) :
    (reduceETRAMIToGramFixedR r hr I).IsFeasibleInRank r ↔ I.IsSatisfiable :=
  ⟨reduceETRAMIToGramFixedR_complete hr, reduceETRAMIToGramFixedR_sound hr⟩

/-- Definitional unfolding of `frameAnchor`. -/
theorem frameAnchor_def (n r : ℕ) (a : Fin r) :
    frameAnchor n r a = ⟨a.val, by omega⟩ := rfl

/-- Definitional unfolding of `frameVarRow`. -/
theorem frameVarRow_def {n : ℕ} (r : ℕ) (i : Fin n) :
    frameVarRow r i = ⟨i.val + r, by omega⟩ := rfl

/-- Definitional unfolding of `reduceETRAMIToGramFixedR`. -/
theorem reduceETRAMIToGramFixedR_def (r : ℕ) (hr : 2 ≤ r) (I : ETRAMIInstance) :
    reduceETRAMIToGramFixedR r hr I =
      { numRows := I.numVars + r
        specifiedEntries :=
          ((List.finRange r).flatMap fun a ↦
            (List.finRange r).map fun b ↦
              ⟨frameAnchor I.numVars r a, frameAnchor I.numVars r b, if a = b then 1 else 0⟩) ++
          ((List.finRange I.numVars).flatMap fun i ↦
            ⟨frameAnchor I.numVars r ⟨1, by omega⟩, frameVarRow r i, 1⟩ ::
            ((List.finRange r).drop 2).map fun t ↦
              ⟨frameAnchor I.numVars r t, frameVarRow r i, 0⟩)
        affineConstraints :=
          let e1 := frameAnchor I.numVars r ⟨0, by omega⟩
          I.constraints.map fun c ↦
            match c with
            | .one i => ⟨[⟨1, e1, frameVarRow r i⟩], 1⟩
            | .add i j k =>
                ⟨[⟨1, e1, frameVarRow r j⟩,
                  ⟨1, e1, frameVarRow r k⟩,
                  ⟨-1, e1, frameVarRow r i⟩], 0⟩
            | .mul i j k =>
                ⟨[⟨1, frameVarRow r j, frameVarRow r k⟩,
                  ⟨-1, e1, frameVarRow r i⟩], 1⟩ } := rfl

end Papers.arxiv_2603_19976
