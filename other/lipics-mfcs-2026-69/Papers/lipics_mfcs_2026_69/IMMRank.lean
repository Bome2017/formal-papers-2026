module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Kush, "On the Tension Between
   Full-Rankness and Self-Reducibility for Set-Multilinear Polynomials", lipics-mfcs-2026-69, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2026.69. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.WordPolynomial
public import Papers.lipics_mfcs_2026_69.Definitions
public import Papers.lipics_mfcs_2026_69.Propagation
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ListProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Rank Profile of Iterated Matrix Multiplication (Lemma 4, Appendix C)

This module formalizes:

* **Definition 20** (`signChangeSet`, `runCountOfPos`, `runCount`): the run count `κ(u)` of a
  sign word `u` and its specializations to constant-sign (`κ = 1`), contiguous midpoint (`κ = 2`),
  and alternating (`κ = d`) words.
* **Theorem 21** (`rank_relMatrix_imm_eq_pow_runCount`,
  `rank_relMatrix_immTrimmed_eq_pow_runCount`): for every word `u` of length `d ≥ 1` and every
  `n ≥ 1`, `rank (M_u(IMM_{n, d})) = n ^ (κ(u) - 1)`, proved for both the full `n × n`-block model
  `Cslib.Circuits.Arithmetic.imm` (Equation (1)) and the trimmed-endpoint model `immTrimmed`
  (Appendix C, `|Y_1| = |Y_d| = n`, `|Y_i| = n²`).
* **Lemma 4** (`imm_contiguous_midpoint_rank`, `imm_contiguous_midpoint_relRank`,
  `immTrimmed_contiguous_midpoint_relRank`, `lemma4_relrk_exponent_witness`): at the contiguous
  midpoint word `u₀`, `rank(M_{u₀}(IMM_{n, d})) = n`, giving exact relative rank `n ^ (1 - d)` in
  the `n × n`-block model and `n ^ (2 - d)` in the trimmed-endpoint model (both strictly stronger
  than the `n ^ (1 - d / 2)` exponent printed in Lemma 4 for `d ≥ 4`, witnessed at `d = 4, n = 2`).
* **Remark 22** (`imm_minSDecompWidth_eq_pow_runCount`,
  `immTrimmed_minSDecompWidth_eq_pow_runCount`): the minimum `S`-decomposition width of `IMM_{n, d}`
  equals `n ^ (κ(u_S^+) - 1)`.
-/

public section

open MvPolynomial Cslib.Circuits.Arithmetic

namespace Papers.lipics_mfcs_2026_69

/-! ### Definition 20: Sign changes and run count `κ(u)` -/

section RunCount

variable {d : ℕ}

/-- The set of boundary positions `t ∈ {0, ..., d - 2}` where adjacent blocks `t` and `t + 1`
lie on opposite sides of `(A, Aᶜ)`. -/
@[expose] public def signChangeSet (A : Finset (Fin d)) : Finset (Fin (d - 1)) :=
  Finset.univ.filter fun t : Fin (d - 1) =>
    ((⟨t.val, by omega⟩ : Fin d) ∈ A) ≠ ((⟨t.val + 1, by omega⟩ : Fin d) ∈ A)

/-- The **run count** `κ` of the bipartition `(A, Aᶜ)` (Definition 20): for `d ≥ 1`,
`κ = 1 + |signChangeSet A|`, and `0` for `d = 0`. -/
@[expose] public def runCountOfPos (A : Finset (Fin d)) : ℕ :=
  if d = 0 then 0 else (signChangeSet A).card + 1

/-- The **run count** `κ(u)` of a word `u : Fin d → ℤ` (Definition 20). -/
@[expose] public def runCount (u : Fin d → ℤ) : ℕ :=
  runCountOfPos (wordPos u)

/-- For `d ≥ 1`, `runCountOfPos A - 1 = (signChangeSet A).card`. -/
public theorem runCountOfPos_sub_one {d : ℕ} (hd : 1 ≤ d) (A : Finset (Fin d)) :
    runCountOfPos A - 1 = (signChangeSet A).card := by
  unfold runCountOfPos
  rw [ite_eq_right (by omega : d ≠ 0)]
  omega

/-- Constant-sign words have `κ = 1` (`d ≥ 1`). -/
public theorem runCountOfPos_univ {d : ℕ} (hd : 1 ≤ d) :
    runCountOfPos (Finset.univ : Finset (Fin d)) = 1 := by
  unfold runCountOfPos
  rw [ite_eq_right (by omega : d ≠ 0)]
  have hempty : signChangeSet (Finset.univ : Finset (Fin d)) = ∅ := by
    ext t
    simp [signChangeSet]
  rw [hempty, Finset.card_empty]

/-- Constant-negative words have `κ = 1` (`d ≥ 1`). -/
public theorem runCountOfPos_empty {d : ℕ} (hd : 1 ≤ d) :
    runCountOfPos (∅ : Finset (Fin d)) = 1 := by
  unfold runCountOfPos
  rw [ite_eq_right (by omega : d ≠ 0)]
  have hempty : signChangeSet (∅ : Finset (Fin d)) = ∅ := by
    ext t
    simp [signChangeSet]
  rw [hempty, Finset.card_empty]

/-- The contiguous midpoint bipartition `midpointSet (2 * m)` (`m ≥ 1`) has run count `κ = 2`. -/
public theorem runCountOfPos_midpoint {m : ℕ} (hm : 1 ≤ m) :
    runCountOfPos (midpointSet (2 * m)) = 2 := by
  unfold runCountOfPos
  rw [ite_eq_right (by omega : 2 * m ≠ 0)]
  have hsing : signChangeSet (midpointSet (2 * m)) = {⟨m - 1, by omega⟩} := by
    ext t
    simp only [signChangeSet, mem_midpointSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff]
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv]
    constructor
    · intro hne
      by_cases hlt : t.val < m
      · by_cases hlt1 : t.val + 1 < m
        · exact absurd (propext ⟨fun _ => hlt1, fun _ => hlt⟩) hne
        · omega
      · have hlt1 : ¬ t.val + 1 < m := by omega
        exact absurd (propext ⟨fun h => absurd h hlt, fun h => absurd h hlt1⟩) hne
    · intro heq
      have h1 : t.val < m := by omega
      have h2 : ¬ t.val + 1 < m := by omega
      intro hiff
      exact h2 (hiff.mp h1)
  rw [hsing, Finset.card_singleton]

/-- The alternating bipartition `{i : Fin d | Even i.val}` (`d ≥ 1`) has run count `κ = d`. -/
public theorem runCountOfPos_alternating {d : ℕ} (hd : 1 ≤ d) :
    runCountOfPos (Finset.univ.filter fun i : Fin d => Even i.val) = d := by
  unfold runCountOfPos
  rw [ite_eq_right (by omega : d ≠ 0)]
  have huniv : signChangeSet (Finset.univ.filter fun i : Fin d => Even i.val) = Finset.univ := by
    ext t
    simp only [signChangeSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro heq
    have hiff : Even t.val ↔ Even (t.val + 1) := by simpa using heq
    rw [Nat.even_add_one] at hiff
    exact iff_not_self hiff
  rw [huniv, Finset.card_univ, Fintype.card_fin]
  omega

end RunCount

/-! ### Theorem 21 for `Cslib.Circuits.Arithmetic.imm` -/

section IMMFullRank

variable {K : Type*} [Field K]

/-- Every monomial of `imm K n d` is set-multilinear on `Finset.univ`. -/
public theorem isSetMultilinear_imm {n d : ℕ} [NeZero n] :
    IsSetMultilinear (Prod.fst : Fin d × Fin n × Fin n → Fin d) Finset.univ (imm K n d) := by
  unfold imm
  rw [Matrix.list_prod_ofFn_apply]
  refine IsSetMultilinear.sum Finset.univ fun p _ => ?_
  split_ifs
  · have hprod := IsSetMultilinear.prod (blk := (Prod.fst : Fin d × Fin n × Fin n → Fin d))
      Finset.univ (T := fun i : Fin d => ({i} : Finset (Fin d)))
      (f := fun i : Fin d => immMatrix K n d i (p i.castSucc) (p i.succ))
      (fun i _ j _ hij => Finset.disjoint_singleton.mpr hij)
      (fun i _ => by
        simpa [immMatrix] using
          isSetMultilinear_X (K := K) (Prod.fst : Fin d × Fin n × Fin n → Fin d)
            (i, p i.castSucc, p i.succ))
    have hbi : Finset.univ.biUnion (fun i : Fin d => ({i} : Finset (Fin d))) = Finset.univ := by
      ext x; simp
    rwa [hbi] at hprod
  · exact IsSetMultilinear.zero

/-- Exact entry formula for `relMatrix Prod.fst A Aᶜ (imm K n d)`: entry `(r, c)` is `1` iff the
combined edge tuple `z : Fin d → Fin n × Fin n` forms a valid path from `0` to `0`, and `0`
otherwise. -/
private theorem relMatrix_imm_apply {n d : ℕ} [NeZero n] (hd : 1 ≤ d) (A : Finset (Fin d))
    (r : BlockChoice (Prod.fst : Fin d × Fin n × Fin n → Fin d) A)
    (c : BlockChoice (Prod.fst : Fin d × Fin n × Fin n → Fin d) Aᶜ) :
    let z : Fin d → Fin n × Fin n := fun i =>
      if h : i ∈ A then (r ⟨i, h⟩).1.2 else (c ⟨i, Finset.mem_compl.mpr h⟩).1.2
    relMatrix (Prod.fst : Fin d × Fin n × Fin n → Fin d) A Aᶜ (imm K n d) r c =
      if (z ⟨0, hd⟩).1 = 0 ∧ (z ⟨d - 1, by omega⟩).2 = 0 ∧
          ∀ t : Fin (d - 1), (z ⟨t.val, by omega⟩).2 = (z ⟨t.val + 1, by omega⟩).1
      then 1 else 0 := by
  classical
  intro z
  rw [relMatrix_apply, imm, Matrix.list_prod_ofFn_apply, coeff_sum]
  have hmono_rc : blockMonomial (Prod.fst : Fin d × Fin n × Fin n → Fin d) A r +
      blockMonomial (Prod.fst : Fin d × Fin n × Fin n → Fin d) Aᶜ c =
      ∑ i : Fin d, Finsupp.single (i, (z i).1, (z i).2) 1 := by
    ext ⟨i, a, b⟩
    rw [Finsupp.add_apply, blockMonomial_apply, blockMonomial_apply, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single i]
    · simp only [true_and, Finset.mem_compl]
      by_cases hi : i ∈ A
      · rw [dite_eq_left hi, dite_eq_right (not_not.mpr hi), add_zero]
        have hri : (r ⟨i, hi⟩).1 = (i, (z i).1, (z i).2) := by
          have h1 := (r ⟨i, hi⟩).2
          have h2 : z i = (r ⟨i, hi⟩).1.2 := dite_eq_left hi
          exact Prod.ext h1 (by rw [h2])
        rw [hri]
        simp only [Prod.mk.injEq, true_and]
      · rw [dite_eq_right hi, dite_eq_left hi, zero_add]
        have hci : (c ⟨i, Finset.mem_compl.mpr hi⟩).1 = (i, (z i).1, (z i).2) := by
          have h1 := (c ⟨i, Finset.mem_compl.mpr hi⟩).2
          have h2 : z i = (c ⟨i, Finset.mem_compl.mpr hi⟩).1.2 := dite_eq_right hi
          exact Prod.ext h1 (by rw [h2])
        rw [hci]
        simp only [Prod.mk.injEq, true_and]
    · intro j _ hji
      exact ite_eq_right fun h => hji h.1
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hmono_rc]
  have hprod_coeff : ∀ p : Fin (d + 1) → Fin n,
      (∏ i : Fin d, immMatrix K n d i (p i.castSucc) (p i.succ)).coeff
        (∑ i : Fin d, Finsupp.single (i, (z i).1, (z i).2) 1) =
      if ∀ i : Fin d, (p i.castSucc, p i.succ) = z i then (1 : K) else 0 := by
    intro p
    have hprod_mono : (∏ i : Fin d, immMatrix K n d i (p i.castSucc) (p i.succ)) =
        monomial (∑ i : Fin d, Finsupp.single (i, p i.castSucc, p i.succ) 1) (1 : K) := by
      simp only [immMatrix, Matrix.of_apply, X]
      have hgen : ∀ s : Finset (Fin d),
          (∏ i ∈ s, monomial (Finsupp.single (i, p i.castSucc, p i.succ) 1) (1 : K)) =
            monomial (∑ i ∈ s, Finsupp.single (i, p i.castSucc, p i.succ) 1) 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [monomial_zero']
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]
      exact hgen Finset.univ
    rw [hprod_mono, coeff_monomial]
    have hiff : (∑ i : Fin d, Finsupp.single (i, p i.castSucc, p i.succ) 1 =
        ∑ i : Fin d, Finsupp.single (i, (z i).1, (z i).2) 1) ↔
        ∀ i : Fin d, (p i.castSucc, p i.succ) = z i := by
      constructor
      · intro heq i
        have hval := DFunLike.congr_fun heq (i, p i.castSucc, p i.succ)
        simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq] at hval
        rw [Finset.sum_eq_single i (fun j _ hji => ite_eq_right fun h => hji h.1)
              (fun hi => absurd (Finset.mem_univ i) hi),
            Finset.sum_eq_single i (fun j _ hji => ite_eq_right fun h => hji h.1)
              (fun hi => absurd (Finset.mem_univ i) hi)] at hval
        simp only [true_and, ↓reduceIte] at hval
        by_contra hne
        have hneq : ¬ ((z i).1 = p i.castSucc ∧ (z i).2 = p i.succ) := by
          rintro ⟨h1, h2⟩
          exact hne (Prod.ext h1.symm h2.symm)
        rw [ite_eq_right hneq] at hval
        omega
      · intro hall
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi := hall i
        rw [← hi]
    by_cases h : ∀ i : Fin d, (p i.castSucc, p i.succ) = z i
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  by_cases hvalid : (z ⟨0, hd⟩).1 = 0 ∧ (z ⟨d - 1, by omega⟩).2 = 0 ∧
      ∀ t : Fin (d - 1), (z ⟨t.val, by omega⟩).2 = (z ⟨t.val + 1, by omega⟩).1
  · rw [ite_eq_left hvalid]
    let p₀ : Fin (d + 1) → Fin n := fun j => if h : j.val < d then (z ⟨j.val, h⟩).1 else 0
    have hp₀_ends : p₀ 0 = 0 ∧ p₀ (Fin.last d) = 0 := by
      constructor
      · simp [p₀, hvalid.1]
      · simp [p₀]
    have hp₀_edges : ∀ i : Fin d, (p₀ i.castSucc, p₀ i.succ) = z i := by
      intro i
      apply Prod.ext
      · simp [p₀, i.isLt]
      · dsimp only [p₀]
        simp only [Fin.val_succ]
        by_cases hlt : i.val + 1 < d
        · rw [dite_eq_left hlt]
          have ht := hvalid.2.2 ⟨i.val, by omega⟩
          exact ht.symm
        · rw [dite_eq_right hlt]
          have hi_last : i = ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hi_last, hvalid.2.1]
    rw [Finset.sum_eq_single p₀]
    · rw [ite_eq_left hp₀_ends, hprod_coeff p₀, ite_eq_left hp₀_edges]
    · intro p _ hne
      split_ifs with hp_ends
      · rw [hprod_coeff p]
        refine ite_eq_right fun hp_edges => hne ?_
        funext j
        by_cases hj : j.val < d
        · have hj1 : p j = (p (⟨j.val, hj⟩ : Fin d).castSucc) := rfl
          have he := congrArg Prod.fst (hp_edges ⟨j.val, hj⟩)
          simp only [p₀, dite_eq_left hj]
          exact hj1.trans he
        · have hj_last : j = Fin.last d := Fin.ext (by simp [Fin.val_last]; omega)
          rw [hj_last, hp_ends.2, hp₀_ends.2]
      · simp
    · intro hp; exact absurd (Finset.mem_univ p₀) hp
  · rw [ite_eq_right hvalid]
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with hp_ends
    · rw [hprod_coeff p]
      refine ite_eq_right fun hp_edges => hvalid ?_
      refine ⟨?_, ?_, ?_⟩
      · have h0 := congrArg Prod.fst (hp_edges ⟨0, hd⟩)
        exact h0.symm.trans hp_ends.1
      · have hl := congrArg Prod.snd (hp_edges ⟨d - 1, by omega⟩)
        have hlast : (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d :=
          Fin.ext (by simp [Fin.val_last]; omega)
        rw [hlast] at hl
        exact hl.symm.trans hp_ends.2
      · intro t
        have h1 := congrArg Prod.snd (hp_edges ⟨t.val, by omega⟩)
        have h2 := congrArg Prod.fst (hp_edges ⟨t.val + 1, by omega⟩)
        have heq : (⟨t.val, by omega⟩ : Fin d).succ = (⟨t.val + 1, by omega⟩ : Fin d).castSucc :=
          Fin.ext rfl
        rw [heq] at h1
        exact h1.symm.trans h2
    · simp

/-- **Theorem 21 (Rank of IMM at general words)**, for `Cslib.Circuits.Arithmetic.imm`:
for every `d ≥ 1`, `n ≥ 1`, and bipartition `(A, Aᶜ)`,
`rank (relMatrix Prod.fst A Aᶜ (imm K n d)) = n ^ (runCountOfPos A - 1)`. -/
public theorem rank_relMatrix_imm_eq_pow_runCount {n d : ℕ} [NeZero n] (hd : 1 ≤ d)
    (A : Finset (Fin d)) :
    (relMatrix (Prod.fst : Fin d × Fin n × Fin n → Fin d) A Aᶜ (imm K n d)).rank =
      n ^ (runCountOfPos A - 1) := by
  classical
  rw [runCountOfPos_sub_one hd A]
  set B := signChangeSet A
  let validRow : (B → Fin n) →
      BlockChoice (Prod.fst : Fin d × Fin n × Fin n → Fin d) A → Prop :=
    fun a r =>
      (∀ h0 : (⟨0, hd⟩ : Fin d) ∈ A, (r ⟨⟨0, hd⟩, h0⟩).1.2.1 = 0) ∧
      (∀ hlast : (⟨d - 1, by omega⟩ : Fin d) ∈ A,
        (r ⟨⟨d - 1, by omega⟩, hlast⟩).1.2.2 = 0) ∧
      (∀ t : Fin (d - 1), ∀ (h1 : (⟨t.val, by omega⟩ : Fin d) ∈ A)
        (h2 : (⟨t.val + 1, by omega⟩ : Fin d) ∈ A),
        (r ⟨⟨t.val, by omega⟩, h1⟩).1.2.2 = (r ⟨⟨t.val + 1, by omega⟩, h2⟩).1.2.1) ∧
      (∀ t : B,
        (∀ h1 : (⟨t.1.val, by omega⟩ : Fin d) ∈ A,
          (r ⟨⟨t.1.val, by omega⟩, h1⟩).1.2.2 = a t) ∧
        (∀ h2 : (⟨t.1.val + 1, by omega⟩ : Fin d) ∈ A,
          (r ⟨⟨t.1.val + 1, by omega⟩, h2⟩).1.2.1 = a t))
  let validCol : (B → Fin n) →
      BlockChoice (Prod.fst : Fin d × Fin n × Fin n → Fin d) Aᶜ → Prop :=
    fun a c =>
      (∀ h0 : (⟨0, hd⟩ : Fin d) ∈ Aᶜ, (c ⟨⟨0, hd⟩, h0⟩).1.2.1 = 0) ∧
      (∀ hlast : (⟨d - 1, by omega⟩ : Fin d) ∈ Aᶜ,
        (c ⟨⟨d - 1, by omega⟩, hlast⟩).1.2.2 = 0) ∧
      (∀ t : Fin (d - 1), ∀ (h1 : (⟨t.val, by omega⟩ : Fin d) ∈ Aᶜ)
        (h2 : (⟨t.val + 1, by omega⟩ : Fin d) ∈ Aᶜ),
        (c ⟨⟨t.val, by omega⟩, h1⟩).1.2.2 = (c ⟨⟨t.val + 1, by omega⟩, h2⟩).1.2.1) ∧
      (∀ t : B,
        (∀ h1 : (⟨t.1.val, by omega⟩ : Fin d) ∈ Aᶜ,
          (c ⟨⟨t.1.val, by omega⟩, h1⟩).1.2.2 = a t) ∧
        (∀ h2 : (⟨t.1.val + 1, by omega⟩ : Fin d) ∈ Aᶜ,
          (c ⟨⟨t.1.val + 1, by omega⟩, h2⟩).1.2.1 = a t))
  have huniqRow : ∀ {a₁ a₂ r}, validRow a₁ r → validRow a₂ r → a₁ = a₂ := by
    intro a₁ a₂ r h₁ h₂
    funext t
    have ht : ((⟨t.1.val, by omega⟩ : Fin d) ∈ A) ≠ ((⟨t.1.val + 1, by omega⟩ : Fin d) ∈ A) :=
      (Finset.mem_filter.mp t.2).2
    by_cases h1 : (⟨t.1.val, by omega⟩ : Fin d) ∈ A
    · exact (h₁.2.2.2 t).1 h1 |>.symm.trans ((h₂.2.2.2 t).1 h1)
    · have h2 : (⟨t.1.val + 1, by omega⟩ : Fin d) ∈ A := by
        by_contra h2'
        exact ht (propext ⟨fun h => absurd h h1, fun h => absurd h h2'⟩)
      exact (h₁.2.2.2 t).2 h2 |>.symm.trans ((h₂.2.2.2 t).2 h2)
  let C : Matrix (BlockChoice (Prod.fst : Fin d × Fin n × Fin n → Fin d) A) (B → Fin n) K :=
    Matrix.of fun r a => if validRow a r then 1 else 0
  let D : Matrix (B → Fin n) (BlockChoice (Prod.fst : Fin d × Fin n × Fin n → Fin d) Aᶜ) K :=
    Matrix.of fun a c => if validCol a c then 1 else 0
  have hfactor : relMatrix (Prod.fst : Fin d × Fin n × Fin n → Fin d) A Aᶜ (imm K n d) = C * D := by
    ext r c
    rw [relMatrix_imm_apply hd A r c, Matrix.mul_apply]
    dsimp only [C, D, Matrix.of_apply]
    set z : Fin d → Fin n × Fin n := fun i =>
      if h : i ∈ A then (r ⟨i, h⟩).1.2 else (c ⟨i, Finset.mem_compl.mpr h⟩).1.2
    by_cases hvalid : (z ⟨0, hd⟩).1 = 0 ∧ (z ⟨d - 1, by omega⟩).2 = 0 ∧
        ∀ t : Fin (d - 1), (z ⟨t.val, by omega⟩).2 = (z ⟨t.val + 1, by omega⟩).1
    · rw [ite_eq_left hvalid]
      let a₀ : B → Fin n := fun t => (z ⟨t.1.val, by omega⟩).2
      have ha₀_row : validRow a₀ r := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h0; simpa [z, dite_eq_left h0] using hvalid.1
        · intro hl; simpa [z, dite_eq_left hl] using hvalid.2.1
        · intro t h1 h2; simpa [z, dite_eq_left h1, dite_eq_left h2] using hvalid.2.2 t
        · intro t
          refine ⟨fun h1 => ?_, fun h2 => ?_⟩
          · simp [a₀, z, dite_eq_left h1]
          · have hstep := hvalid.2.2 t.1
            simpa [a₀, z, dite_eq_left h2] using hstep.symm
      have ha₀_col : validCol a₀ c := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h0
          have h0' : (⟨0, hd⟩ : Fin d) ∉ A := Finset.mem_compl.mp h0
          simpa [z, dite_eq_right h0'] using hvalid.1
        · intro hl
          have hl' : (⟨d - 1, by omega⟩ : Fin d) ∉ A := Finset.mem_compl.mp hl
          simpa [z, dite_eq_right hl'] using hvalid.2.1
        · intro t h1 h2
          have h1' : (⟨t.val, by omega⟩ : Fin d) ∉ A := Finset.mem_compl.mp h1
          have h2' : (⟨t.val + 1, by omega⟩ : Fin d) ∉ A := Finset.mem_compl.mp h2
          simpa [z, dite_eq_right h1', dite_eq_right h2'] using hvalid.2.2 t
        · intro t
          refine ⟨fun h1 => ?_, fun h2 => ?_⟩
          · have h1' : (⟨t.1.val, by omega⟩ : Fin d) ∉ A := Finset.mem_compl.mp h1
            simp [a₀, z, dite_eq_right h1']
          · have h2' : (⟨t.1.val + 1, by omega⟩ : Fin d) ∉ A := Finset.mem_compl.mp h2
            have hstep := hvalid.2.2 t.1
            simpa [a₀, z, dite_eq_right h2'] using hstep.symm
      rw [Finset.sum_eq_single a₀]
      · simp [ha₀_row, ha₀_col]
      · intro a _ ha
        have hnot : ¬ validRow a r := fun hr => ha (huniqRow hr ha₀_row)
        simp [hnot]
      · intro ha; exact absurd (Finset.mem_univ a₀) ha
    · rw [ite_eq_right hvalid]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hr : validRow a r
      · by_cases hc : validCol a c
        · exfalso
          apply hvalid
          refine ⟨?_, ?_, ?_⟩
          · by_cases h0 : (⟨0, hd⟩ : Fin d) ∈ A
            · simpa [z, dite_eq_left h0] using hr.1 h0
            · simpa [z, dite_eq_right h0] using hc.1 (Finset.mem_compl.mpr h0)
          · by_cases hl : (⟨d - 1, by omega⟩ : Fin d) ∈ A
            · simpa [z, dite_eq_left hl] using hr.2.1 hl
            · simpa [z, dite_eq_right hl] using hc.2.1 (Finset.mem_compl.mpr hl)
          · intro t
            by_cases h1 : (⟨t.val, by omega⟩ : Fin d) ∈ A <;>
              by_cases h2 : (⟨t.val + 1, by omega⟩ : Fin d) ∈ A
            · simpa [z, dite_eq_left h1, dite_eq_left h2] using hr.2.2.1 t h1 h2
            · have htB : t ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ t,
                fun heq => h2 (heq.mp h1)⟩
              have hL := (hr.2.2.2 ⟨t, htB⟩).1 h1
              have hR := (hc.2.2.2 ⟨t, htB⟩).2 (Finset.mem_compl.mpr h2)
              simpa [z, dite_eq_left h1, dite_eq_right h2] using hL.trans hR.symm
            · have htB : t ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ t,
                fun heq => h1 (heq.mpr h2)⟩
              have hL := (hc.2.2.2 ⟨t, htB⟩).1 (Finset.mem_compl.mpr h1)
              have hR := (hr.2.2.2 ⟨t, htB⟩).2 h2
              simpa [z, dite_eq_right h1, dite_eq_left h2] using hL.trans hR.symm
            · simpa [z, dite_eq_right h1, dite_eq_right h2] using
                hc.2.2.1 t (Finset.mem_compl.mpr h1) (Finset.mem_compl.mpr h2)
        · simp [hc]
      · simp [hr]
  -- Upper bound from factorization `M = C * D` through `B → Fin n`.
  have hle : (relMatrix (Prod.fst : Fin d × Fin n × Fin n → Fin d) A Aᶜ (imm K n d)).rank ≤
      n ^ B.card := by
    calc (relMatrix (Prod.fst : Fin d × Fin n × Fin n → Fin d) A Aᶜ (imm K n d)).rank
        = (C * D).rank := by rw [hfactor]
      _ ≤ C.rank := Matrix.rank_mul_le_left C D
      _ ≤ Fintype.card (B → Fin n) := Matrix.rank_le_card_width C
      _ = n ^ B.card := by simp
  -- Lower bound: explicit representatives yielding an identity submatrix of size `n ^ B.card`.
  let leftIdx : (B → Fin n) → Fin d → Fin n := fun a i =>
    if h : 0 < i.val then
      if hB : (⟨i.val - 1, by omega⟩ : Fin (d - 1)) ∈ B then a ⟨⟨i.val - 1, by omega⟩, hB⟩ else 0
    else 0
  let rightIdx : (B → Fin n) → Fin d → Fin n := fun a i =>
    if h : i.val < d - 1 then
      if hB : (⟨i.val, h⟩ : Fin (d - 1)) ∈ B then a ⟨⟨i.val, h⟩, hB⟩ else 0
    else 0
  let repRow : (B → Fin n) → BlockChoice (Prod.fst : Fin d × Fin n × Fin n → Fin d) A :=
    fun a i => ⟨(i.1, leftIdx a i.1, rightIdx a i.1), rfl⟩
  let repCol : (B → Fin n) → BlockChoice (Prod.fst : Fin d × Fin n × Fin n → Fin d) Aᶜ :=
    fun a i => ⟨(i.1, leftIdx a i.1, rightIdx a i.1), rfl⟩
  have hrepRow_valid : ∀ a : B → Fin n, validRow a (repRow a) := by
    intro a
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _; simp [repRow, leftIdx]
    · intro _; simp [repRow, rightIdx]
    · intro t h1 h2
      have hnotB : t ∉ B := by
        simp only [B, signChangeSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        exact propext ⟨fun _ => h2, fun _ => h1⟩
      have hsub : t.val + 1 - 1 = t.val := by omega
      simp [repRow, rightIdx, leftIdx, t.isLt, hnotB]
    · intro t
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · simp [repRow, rightIdx, t.1.isLt, t.2]
      · simp [repRow, leftIdx, t.2]
  have hrepCol_valid : ∀ a : B → Fin n, validCol a (repCol a) := by
    intro a
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _; simp [repCol, leftIdx]
    · intro _; simp [repCol, rightIdx]
    · intro t h1 h2
      have h1' : (⟨t.val, by omega⟩ : Fin d) ∉ A := Finset.mem_compl.mp h1
      have h2' : (⟨t.val + 1, by omega⟩ : Fin d) ∉ A := Finset.mem_compl.mp h2
      have hnotB : t ∉ B := by
        simp only [B, signChangeSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        exact propext ⟨fun h => absurd h h1', fun h => absurd h h2'⟩
      simp [repCol, rightIdx, leftIdx, t.isLt, hnotB]
    · intro t
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · simp [repCol, rightIdx, t.1.isLt, t.2]
      · simp [repCol, leftIdx, t.2]
  have hsub_id : (relMatrix (Prod.fst : Fin d × Fin n × Fin n → Fin d) A Aᶜ (imm K n d)).submatrix
      repRow repCol = (1 : Matrix (B → Fin n) (B → Fin n) K) := by
    ext a₁ a₂
    rw [Matrix.submatrix_apply, hfactor, Matrix.mul_apply, Matrix.one_apply]
    dsimp only [C, D, Matrix.of_apply]
    rw [Finset.sum_eq_single a₁]
    · by_cases h12 : a₁ = a₂
      · subst h12
        simp [hrepRow_valid a₁, hrepCol_valid a₁]
      · rw [ite_eq_right h12, ite_eq_left (hrepRow_valid a₁), one_mul]
        refine ite_eq_right fun hc => h12 ?_
        funext t
        have ht : ((⟨t.1.val, by omega⟩ : Fin d) ∈ A) ≠ ((⟨t.1.val + 1, by omega⟩ : Fin d) ∈ A) :=
          (Finset.mem_filter.mp t.2).2
        by_cases h1 : (⟨t.1.val, by omega⟩ : Fin d) ∈ A
        · have h2 : (⟨t.1.val + 1, by omega⟩ : Fin d) ∈ Aᶜ := by
            rw [Finset.mem_compl]
            intro h2'
            exact ht (propext ⟨fun _ => h2', fun _ => h1⟩)
          exact (hc.2.2.2 t).2 h2 |>.symm.trans ((hrepCol_valid a₂).2.2.2 t |>.2 h2)
        · have h1' : (⟨t.1.val, by omega⟩ : Fin d) ∈ Aᶜ := Finset.mem_compl.mpr h1
          exact (hc.2.2.2 t).1 h1' |>.symm.trans ((hrepCol_valid a₂).2.2.2 t |>.1 h1')
    · intro a _ ha
      have hnot : ¬ validRow a (repRow a₁) := fun hr => ha (huniqRow hr (hrepRow_valid a₁))
      simp [hnot]
    · intro ha; exact absurd (Finset.mem_univ a₁) ha
  have hge : n ^ B.card ≤
      (relMatrix (Prod.fst : Fin d × Fin n × Fin n → Fin d) A Aᶜ (imm K n d)).rank := by
    calc n ^ B.card = Fintype.card (B → Fin n) := by simp
      _ = (1 : Matrix (B → Fin n) (B → Fin n) K).rank := by rw [Matrix.rank_one]
      _ = ((relMatrix (Prod.fst : Fin d × Fin n × Fin n → Fin d) A Aᶜ (imm K n d)).submatrix
            repRow repCol).rank := by rw [hsub_id]
      _ ≤ (relMatrix (Prod.fst : Fin d × Fin n × Fin n → Fin d) A Aᶜ (imm K n d)).rank :=
          Matrix.rank_submatrix_le _ _ _
  exact le_antisymm hle hge

/-- **Theorem 21** stated directly in terms of `coeffMatrix` and `runCount u`. -/
public theorem rank_coeffMatrix_imm {n d : ℕ} [NeZero n] (hd : 1 ≤ d) (u : Fin d → ℤ) :
    (coeffMatrix (Prod.fst : Fin d × Fin n × Fin n → Fin d) u (imm K n d)).rank =
      n ^ (runCount u - 1) := by
  rw [coeffMatrix_eq_relMatrix, ← compl_wordPos]
  exact rank_relMatrix_imm_eq_pow_runCount hd (wordPos u)

/-- **Remark 22**: the minimum `S`-decomposition width of `IMM_{n, d}` equals
`n ^ (runCountOfPos S - 1)`. -/
public theorem imm_minSDecompWidth_eq_pow_runCount {n d : ℕ} [NeZero n] (hd : 1 ≤ d)
    (S : Finset (Fin d)) :
    minSDecompWidth (Prod.fst : Fin d × Fin n × Fin n → Fin d) S (imm K n d) =
      n ^ (runCountOfPos S - 1) := by
  rw [minSDecompWidth_eq_rank_relMatrix S isSetMultilinear_imm]
  exact rank_relMatrix_imm_eq_pow_runCount hd S

end IMMFullRank

/-! ### Appendix C trimmed-endpoint IMM (`|Y_1| = |Y_d| = n`, `|Y_i| = n²`) and Lemma 4 -/

section IMMTrimmedAndLemma4

variable {K : Type*} [Field K]

/-- Variable index type for the trimmed-endpoint parameterization of `IMM_{n, d}` (`d ≥ 2`) in
Appendix C: blocks `0` and `d - 1` have `n` variables, and interior blocks have `n²` variables. -/
@[expose] public def IMMTrimmedFiber (n d : ℕ) (i : Fin d) : Type :=
  if i.val = 0 ∨ i.val + 1 = d then Fin n else Fin n × Fin n

instance instFintypeIMMTrimmedFiber (n d : ℕ) (i : Fin d) : Fintype (IMMTrimmedFiber n d i) := by
  unfold IMMTrimmedFiber
  split_ifs <;> infer_instance

/-- Total variable space for the Appendix C trimmed-endpoint `IMM_{n, d}`. -/
public abbrev IMMTrimmedVar (n d : ℕ) : Type := Σ i : Fin d, IMMTrimmedFiber n d i

/-- Block-preserving embedding of trimmed `IMM_{n, d}` variables into full `n × n` `IMM_{n, d}`
variables. -/
@[expose] public def immTrimmedEmbed {n d : ℕ} [NeZero n] :
    IMMTrimmedVar n d → Fin d × Fin n × Fin n := fun v =>
  if h0 : v.1.val = 0 then
    (v.1, 0, cast (by simp [IMMTrimmedFiber, h0]) v.2)
  else if hl : v.1.val + 1 = d then
    (v.1, cast (by simp [IMMTrimmedFiber, hl]) v.2, 0)
  else
    let p : Fin n × Fin n := cast (by simp [IMMTrimmedFiber, h0, hl]) v.2
    (v.1, p.1, p.2)

private theorem immTrimmedEmbed_fst {n d : ℕ} [NeZero n]
    (v : IMMTrimmedVar n d) : (immTrimmedEmbed v).1 = v.1 := by
  unfold immTrimmedEmbed
  split_ifs <;> rfl

private theorem immTrimmedEmbed_injective {n d : ℕ} [NeZero n] :
    Function.Injective (immTrimmedEmbed (n := n) (d := d)) := by
  rintro ⟨i₁, v₁⟩ ⟨i₂, v₂⟩ heq
  have hi : i₁ = i₂ := by
    have := congrArg Prod.fst heq
    simpa [immTrimmedEmbed_fst] using this
  subst hi
  congr 1
  unfold immTrimmedEmbed at heq
  dsimp only at heq
  split_ifs at heq with h0 hl
  · have h2 := congrArg (fun x => x.2.2) heq
    exact eq_of_heq ((cast_heq _ v₁).symm.trans ((heq_of_eq h2).trans (cast_heq _ v₂)))
  · have h2 := congrArg (fun x => x.2.1) heq
    exact eq_of_heq ((cast_heq _ v₁).symm.trans ((heq_of_eq h2).trans (cast_heq _ v₂)))
  · have h1 := congrArg (fun x => x.2.1) heq
    have h2 := congrArg (fun x => x.2.2) heq
    have hp : (cast (by simp [IMMTrimmedFiber, h0, hl]) v₁ : Fin n × Fin n) =
        cast (by simp [IMMTrimmedFiber, h0, hl]) v₂ := Prod.ext h1 h2
    exact eq_of_heq ((cast_heq _ v₁).symm.trans ((heq_of_eq hp).trans (cast_heq _ v₂)))

/-- The trimmed-endpoint `IMM_{n, d}` polynomial of Appendix C (`d ≥ 2`):
`∑ p ∈ [n]^{d-1}, y_{0, p_0} * (∏_{1 ≤ t ≤ d-2} y_{t, p_{t-1}, p_t}) * y_{d-1, p_{d-2}}`. -/
@[expose] public noncomputable def immTrimmed (K : Type*) [CommSemiring K] (n d : ℕ)
    (hd2 : 2 ≤ d) : MvPolynomial (IMMTrimmedVar n d) K :=
  ∑ p : Fin (d - 1) → Fin n,
    ∏ i : Fin d,
      if h0 : i.val = 0 then
        X ⟨i, cast (by simp [IMMTrimmedFiber, h0]) (p ⟨0, by omega⟩)⟩
      else if hl : i.val + 1 = d then
        X ⟨i, cast (by simp [IMMTrimmedFiber, hl]) (p ⟨d - 2, by omega⟩)⟩
      else
        X ⟨i, cast (by simp [IMMTrimmedFiber, h0, hl])
          (p ⟨i.val - 1, by omega⟩, p ⟨i.val, by omega⟩)⟩

/-- `immTrimmed K n d hd2` is set-multilinear on `Finset.univ`. -/
public theorem isSetMultilinear_immTrimmed {n d : ℕ} (hd2 : 2 ≤ d) :
    IsSetMultilinear (Sigma.fst : IMMTrimmedVar n d → Fin d) Finset.univ
      (immTrimmed K n d hd2) := by
  refine IsSetMultilinear.sum Finset.univ fun p _ => ?_
  have hprod := IsSetMultilinear.prod (blk := (Sigma.fst : IMMTrimmedVar n d → Fin d))
    (f := fun i : Fin d =>
      if h0 : i.val = 0 then
        (X ⟨i, cast (by simp [IMMTrimmedFiber, h0]) (p ⟨0, by omega⟩)⟩ :
          MvPolynomial (IMMTrimmedVar n d) K)
      else if hl : i.val + 1 = d then
        X ⟨i, cast (by simp [IMMTrimmedFiber, hl]) (p ⟨d - 2, by omega⟩)⟩
      else
        X ⟨i, cast (by simp [IMMTrimmedFiber, h0, hl])
          (p ⟨i.val - 1, by omega⟩, p ⟨i.val, by omega⟩)⟩)
    Finset.univ (T := fun i : Fin d => ({i} : Finset (Fin d)))
    (fun i _ j _ hij => Finset.disjoint_singleton.mpr hij)
    (fun i _ => by
      split_ifs
      · exact isSetMultilinear_X _ _
      · exact isSetMultilinear_X _ _
      · exact isSetMultilinear_X _ _)
  have hbi : Finset.univ.biUnion (fun i : Fin d => ({i} : Finset (Fin d))) = Finset.univ := by
    ext x; simp
  rwa [hbi] at hprod

/-- Renaming `immTrimmed` along `immTrimmedEmbed` recovers `Cslib.Circuits.Arithmetic.imm`. -/
public theorem rename_immTrimmed_eq_imm {n d : ℕ} [NeZero n] (hd2 : 2 ≤ d) :
    rename (immTrimmedEmbed (n := n) (d := d)) (immTrimmed K n d hd2) = imm K n d := by
  classical
  rw [immTrimmed, map_sum, imm, Matrix.list_prod_ofFn_apply]
  let e : (Fin (d - 1) → Fin n) → (Fin (d + 1) → Fin n) := fun p j =>
    if h0 : j.val = 0 then 0
    else if hl : j.val = d then 0
    else p ⟨j.val - 1, by omega⟩
  have he_ends : ∀ p, e p 0 = 0 ∧ e p (Fin.last d) = 0 := by
    intro p; constructor <;> simp [e]
  have he_inj : Function.Injective e := by
    intro p₁ p₂ h
    funext t
    have hval := congrFun h ⟨t.val + 1, by omega⟩
    have h1 : t.val + 1 ≠ 0 := by omega
    have h2 : t.val + 1 ≠ d := by omega
    have h3 : t.val + 1 - 1 = t.val := by omega
    simpa [e, h1, h2, h3] using hval
  have hsum_filter :
      ∑ q : Fin (d + 1) → Fin n,
        (if q 0 = 0 ∧ q (Fin.last d) = 0 then
          ∏ i : Fin d, immMatrix K n d i (q i.castSucc) (q i.succ) else 0) =
      ∑ p : Fin (d - 1) → Fin n,
        ∏ i : Fin d, immMatrix K n d i (e p i.castSucc) (e p i.succ) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun p _ => e p) ?_ ?_ ?_ ?_
    · intro p _; simp [he_ends p]
    · intro p₁ _ p₂ _ h; exact he_inj h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨fun t => q ⟨t.val + 1, by omega⟩, Finset.mem_univ _, ?_⟩
      funext j
      dsimp only [e]
      by_cases h0 : j.val = 0
      · rw [dite_eq_left h0]
        have hj : j = 0 := Fin.ext h0
        rw [hj, hq.1]
      · rw [dite_eq_right h0]
        by_cases hl : j.val = d
        · rw [dite_eq_left hl]
          have hj : j = Fin.last d := Fin.ext hl
          rw [hj, hq.2]
        · rw [dite_eq_right hl]
          congr 1
          exact Fin.ext (by simp; omega)
    · intro p _; rfl
  rw [hsum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [immMatrix, Matrix.of_apply]
  by_cases h0 : i.val = 0
  · rw [dite_eq_left h0, rename_X]
    unfold immTrimmedEmbed
    dsimp only
    rw [dite_eq_left h0, cast_cast, cast_eq]
    have h1 : e p i.castSucc = 0 := by
      dsimp only [e]; exact dite_eq_left (by simp [h0])
    have h2 : e p i.succ = p ⟨0, by omega⟩ := by
      dsimp only [e]
      rw [dite_eq_right (by simp), dite_eq_right (by simp; omega)]
      congr 1; exact Fin.ext (by simp; omega)
    rw [h1, h2]
  · rw [dite_eq_right h0]
    by_cases hl : i.val + 1 = d
    · rw [dite_eq_left hl, rename_X]
      unfold immTrimmedEmbed
      dsimp only
      rw [dite_eq_right h0, dite_eq_left hl, cast_cast, cast_eq]
      have h1 : e p i.castSucc = p ⟨d - 2, by omega⟩ := by
        dsimp only [e]
        rw [dite_eq_right (by simp [h0]), dite_eq_right (by simp; omega)]
        congr 1; exact Fin.ext (by simp; omega)
      have h2 : e p i.succ = 0 := by
        dsimp only [e]
        rw [dite_eq_right (by simp), dite_eq_left (by simp [hl])]
      rw [h1, h2]
    · rw [dite_eq_right hl, rename_X]
      unfold immTrimmedEmbed
      dsimp only
      rw [dite_eq_right h0, dite_eq_right hl, cast_cast, cast_eq]
      have h1 : e p i.castSucc = p ⟨i.val - 1, by omega⟩ := by
        dsimp only [e]
        rw [dite_eq_right (by simp [h0]), dite_eq_right (by simp; omega)]
        rfl
      have h2 : e p i.succ = p ⟨i.val, by omega⟩ := by
        dsimp only [e]
        rw [dite_eq_right (by simp), dite_eq_right (by simp; omega)]
        rfl
      rw [h1, h2]

/-- **Theorem 21 (Rank of trimmed-endpoint IMM at general words, Appendix C)**:
for every `d ≥ 2`, `n ≥ 1`, and bipartition `(A, Aᶜ)`,
`rank (relMatrix Sigma.fst A Aᶜ (immTrimmed K n d hd2)) = n ^ (runCountOfPos A - 1)`. -/
public theorem rank_relMatrix_immTrimmed_eq_pow_runCount {n d : ℕ} [NeZero n] (hd2 : 2 ≤ d)
    (A : Finset (Fin d)) :
    (relMatrix (Sigma.fst : IMMTrimmedVar n d → Fin d) A Aᶜ (immTrimmed K n d hd2)).rank =
      n ^ (runCountOfPos A - 1) := by
  classical
  let embChoice : ∀ S : Finset (Fin d),
      BlockChoice (Sigma.fst : IMMTrimmedVar n d → Fin d) S →
      BlockChoice (Prod.fst : Fin d × Fin n × Fin n → Fin d) S :=
    fun S x i => ⟨immTrimmedEmbed (x i).1, (immTrimmedEmbed_fst _).trans (x i).2⟩
  have hemb_mono : ∀ S x,
      blockMonomial (Prod.fst : Fin d × Fin n × Fin n → Fin d) S (embChoice S x) =
        Finsupp.mapDomain (immTrimmedEmbed (n := n) (d := d))
          (blockMonomial (Sigma.fst : IMMTrimmedVar n d → Fin d) S x) := by
    intro S x
    simp [blockMonomial, embChoice, Finsupp.mapDomain_finsetSum]
  have hsub : relMatrix (Sigma.fst : IMMTrimmedVar n d → Fin d) A Aᶜ (immTrimmed K n d hd2) =
      (relMatrix (Prod.fst : Fin d × Fin n × Fin n → Fin d) A Aᶜ (imm K n d)).submatrix
        (embChoice A) (embChoice Aᶜ) := by
    ext r c
    rw [Matrix.submatrix_apply, relMatrix_apply, relMatrix_apply, ← rename_immTrimmed_eq_imm hd2,
      hemb_mono A r, hemb_mono Aᶜ c, ← Finsupp.mapDomain_add,
      coeff_rename_mapDomain _ immTrimmedEmbed_injective]
  -- Also every nonzero entry of `relMatrix ... (imm K n d)` lies in the image of `embChoice`!
  have himg : ∀ (r : BlockChoice (Prod.fst : Fin d × Fin n × Fin n → Fin d) A)
      (c : BlockChoice (Prod.fst : Fin d × Fin n × Fin n → Fin d) Aᶜ),
      relMatrix (Prod.fst : Fin d × Fin n × Fin n → Fin d) A Aᶜ (imm K n d) r c ≠ 0 →
      (∃ r', embChoice A r' = r) ∧ (∃ c', embChoice Aᶜ c' = c) := by
    intro r c hne
    rw [relMatrix_apply, ← rename_immTrimmed_eq_imm hd2] at hne
    have hmem : blockMonomial Prod.fst A r + blockMonomial Prod.fst Aᶜ c ∈
        (rename (immTrimmedEmbed (n := n) (d := d)) (immTrimmed K n d hd2)).support :=
      mem_support_iff.mpr hne
    rw [MvPolynomial.support_rename_of_injective immTrimmedEmbed_injective] at hmem
    obtain ⟨m, hm_supp, hm_eq⟩ := Finset.mem_image.mp hmem
    obtain ⟨z, rfl⟩ := isSetMultilinear_immTrimmed (K := K) hd2 m hm_supp
    set r' : BlockChoice (Sigma.fst : IMMTrimmedVar n d → Fin d) A :=
      BlockChoice.restrict (Finset.subset_univ A) z
    set c' : BlockChoice (Sigma.fst : IMMTrimmedVar n d → Fin d) Aᶜ :=
      BlockChoice.restrict (Finset.subset_univ Aᶜ) z
    have hsplit : blockMonomial (Sigma.fst : IMMTrimmedVar n d → Fin d) Finset.univ z =
        blockMonomial Sigma.fst A r' + blockMonomial Sigma.fst Aᶜ c' := by
      ext v
      rw [Finsupp.add_apply, blockMonomial_restrict_apply, blockMonomial_restrict_apply]
      by_cases hv : v.1 ∈ A <;> simp [hv]
    rw [hsplit, Finsupp.mapDomain_add, ← hemb_mono A r', ← hemb_mono Aᶜ c'] at hm_eq
    have hr_eq : embChoice A r' = r := by
      apply blockMonomial_injective Prod.fst A
      ext v
      have hv := DFunLike.congr_fun hm_eq v
      rw [Finsupp.add_apply, Finsupp.add_apply] at hv
      by_cases hA : v.1 ∈ A
      · have hnot : v.1 ∉ Aᶜ := by simp [hA]
        rw [blockMonomial_apply_of_notMem Prod.fst (embChoice Aᶜ c') hnot,
            blockMonomial_apply_of_notMem Prod.fst c hnot, add_zero, add_zero] at hv
        exact hv
      · rw [blockMonomial_apply_of_notMem Prod.fst (embChoice A r') hA,
            blockMonomial_apply_of_notMem Prod.fst r hA]
    have hc_eq : embChoice Aᶜ c' = c := by
      apply blockMonomial_injective Prod.fst Aᶜ
      ext v
      have hv := DFunLike.congr_fun hm_eq v
      rw [Finsupp.add_apply, Finsupp.add_apply] at hv
      by_cases hA : v.1 ∈ Aᶜ
      · have hnotA : v.1 ∉ A := Finset.mem_compl.mp hA
        rw [blockMonomial_apply_of_notMem Prod.fst (embChoice A r') hnotA,
            blockMonomial_apply_of_notMem Prod.fst r hnotA, zero_add, zero_add] at hv
        exact hv
      · rw [blockMonomial_apply_of_notMem Prod.fst (embChoice Aᶜ c') hA,
            blockMonomial_apply_of_notMem Prod.fst c hA]
    exact ⟨⟨r', hr_eq⟩, ⟨c', hc_eq⟩⟩
  have hle : (relMatrix (Sigma.fst : IMMTrimmedVar n d → Fin d) A Aᶜ (immTrimmed K n d hd2)).rank ≤
      (relMatrix (Prod.fst : Fin d × Fin n × Fin n → Fin d) A Aᶜ (imm K n d)).rank := by
    rw [hsub]
    exact Matrix.rank_submatrix_le _ _ _
  -- Reverse inequality via zero-padded linear factorization `M_full = P * M_trim * Q`.
  let P : Matrix (BlockChoice (Prod.fst : Fin d × Fin n × Fin n → Fin d) A)
      (BlockChoice (Sigma.fst : IMMTrimmedVar n d → Fin d) A) K :=
    Matrix.of fun r r' => if embChoice A r' = r then 1 else 0
  let Q : Matrix (BlockChoice (Sigma.fst : IMMTrimmedVar n d → Fin d) Aᶜ)
      (BlockChoice (Prod.fst : Fin d × Fin n × Fin n → Fin d) Aᶜ) K :=
    Matrix.of fun c' c => if embChoice Aᶜ c' = c then 1 else 0
  have hemb_inj : ∀ S, Function.Injective (embChoice S) := by
    intro S x y hxy
    funext i
    have hi := congrFun hxy i
    have hval := congrArg Subtype.val hi
    exact Subtype.ext (immTrimmedEmbed_injective hval)
  have hfull_eq : relMatrix (Prod.fst : Fin d × Fin n × Fin n → Fin d) A Aᶜ (imm K n d) =
      P * relMatrix (Sigma.fst : IMMTrimmedVar n d → Fin d) A Aᶜ (immTrimmed K n d hd2) * Q := by
    ext r c
    rw [Matrix.mul_apply]
    by_cases hzero : relMatrix (Prod.fst : Fin d × Fin n × Fin n → Fin d) A Aᶜ (imm K n d) r c = 0
    · rw [hzero]
      symm
      refine Finset.sum_eq_zero fun c' _ => ?_
      rw [Matrix.mul_apply]
      by_cases hc' : embChoice Aᶜ c' = c
      · subst hc'
        simp only [Q, Matrix.of_apply, ↓reduceIte, mul_one]
        refine Finset.sum_eq_zero fun r' _ => ?_
        by_cases hr' : embChoice A r' = r
        · subst hr'
          simp only [P, Matrix.of_apply, ↓reduceIte, one_mul]
          have := congrFun (congrFun hsub r') c'
          rw [Matrix.submatrix_apply] at this
          rw [this, hzero]
        · simp [P, hr']
      · simp [Q, hc']
    · obtain ⟨⟨r₀, rfl⟩, ⟨c₀, rfl⟩⟩ := himg r c hzero
      symm
      rw [Finset.sum_eq_single c₀]
      · simp only [Q, Matrix.of_apply, ↓reduceIte, mul_one, Matrix.mul_apply]
        rw [Finset.sum_eq_single r₀]
        · simp only [P, Matrix.of_apply, ↓reduceIte, one_mul]
          have := congrFun (congrFun hsub r₀) c₀
          simpa [Matrix.submatrix_apply] using this
        · intro r' _ hr'
          have : embChoice A r' ≠ embChoice A r₀ := fun h => hr' (hemb_inj A h)
          simp [P, this]
        · intro hr; exact absurd (Finset.mem_univ r₀) hr
      · intro c' _ hc'
        have : embChoice Aᶜ c' ≠ embChoice Aᶜ c₀ := fun h => hc' (hemb_inj Aᶜ h)
        simp [Q, this]
      · intro hc; exact absurd (Finset.mem_univ c₀) hc
  have hge : (relMatrix (Prod.fst : Fin d × Fin n × Fin n → Fin d) A Aᶜ (imm K n d)).rank ≤
      (relMatrix (Sigma.fst : IMMTrimmedVar n d → Fin d) A Aᶜ (immTrimmed K n d hd2)).rank := by
    calc (relMatrix (Prod.fst : Fin d × Fin n × Fin n → Fin d) A Aᶜ (imm K n d)).rank
        = (P * relMatrix (Sigma.fst : IMMTrimmedVar n d → Fin d) A Aᶜ
            (immTrimmed K n d hd2) * Q).rank := by rw [hfull_eq]
      _ ≤ (P * relMatrix (Sigma.fst : IMMTrimmedVar n d → Fin d) A Aᶜ
            (immTrimmed K n d hd2)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (relMatrix (Sigma.fst : IMMTrimmedVar n d → Fin d) A Aᶜ
            (immTrimmed K n d hd2)).rank := Matrix.rank_mul_le_right _ _
  rw [le_antisymm hle hge]
  exact rank_relMatrix_imm_eq_pow_runCount (by omega : 1 ≤ d) A

/-- **Remark 22** for trimmed-endpoint `IMM_{n, d}`: minimum `S`-decomposition width equals
`n ^ (runCountOfPos S - 1)`. -/
public theorem immTrimmed_minSDecompWidth_eq_pow_runCount {n d : ℕ} [NeZero n] (hd2 : 2 ≤ d)
    (S : Finset (Fin d)) :
    minSDecompWidth (Sigma.fst : IMMTrimmedVar n d → Fin d) S (immTrimmed K n d hd2) =
      n ^ (runCountOfPos S - 1) := by
  rw [minSDecompWidth_eq_rank_relMatrix S (isSetMultilinear_immTrimmed hd2)]
  exact rank_relMatrix_immTrimmed_eq_pow_runCount hd2 S

/-- **Lemma 4 (Rank part)**: at the contiguous midpoint word
`u₀ = signWordOfSubset k (midpointSet (2 * m))`, `rank (M_{u₀}(IMM_{n, 2m})) = n` (for both full
`n × n` and trimmed-endpoint models). -/
public theorem imm_contiguous_midpoint_rank {n m k : ℕ} [NeZero n] (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (coeffMatrix (Prod.fst : Fin (2 * m) × Fin n × Fin n → Fin (2 * m))
      (signWordOfSubset k (midpointSet (2 * m))) (imm K n (2 * m))).rank = n := by
  rw [rank_coeffMatrix_imm (by omega : 1 ≤ 2 * m), runCount, wordPos_signWordOfSubset hk,
    runCountOfPos_midpoint hm]
  simp

/-- **Lemma 4 (Exact relative rank, `n × n`-block model of Eq. (1))**:
`relrk_{u₀}(IMM_{n, 2m}) = (n : ℝ) ^ (1 - (2 * m : ℤ))` (i.e., `n / n ^ (2 m)`). -/
public theorem imm_contiguous_midpoint_relRank {n m k : ℕ} [NeZero n] (hm : 1 ≤ m) (hk : 1 ≤ k) :
    relrk (Prod.fst : Fin (2 * m) × Fin n × Fin n → Fin (2 * m))
      (signWordOfSubset k (midpointSet (2 * m))) (imm K n (2 * m)) =
      (n : ℝ) ^ (1 - (2 * m : ℤ)) := by
  have hblk : ∀ i : Fin (2 * m),
      Fintype.card {x : Fin (2 * m) × Fin n × Fin n // x.1 = i} = n * n := by
    intro i
    let e : {x : Fin (2 * m) × Fin n × Fin n // x.1 = i} ≃ Fin n × Fin n :=
      { toFun := fun x => x.1.2
        invFun := fun p => ⟨(i, p), rfl⟩
        left_inv := fun ⟨⟨j, p⟩, hj⟩ => by dsimp at hj; subst hj; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  have hrank := imm_contiguous_midpoint_rank (K := K) (n := n) hm hk
  rw [relrk_eq_relRank, relRank, wordPos_signWordOfSubset hk, wordNeg_signWordOfSubset hk]
  rw [coeffMatrix_eq_relMatrix, wordPos_signWordOfSubset hk, wordNeg_signWordOfSubset hk] at hrank
  rw [hrank, card_blockChoice_uniform hblk, card_blockChoice_uniform hblk,
    card_midpointSet, card_compl_midpointSet ⟨m, by omega⟩]
  have hdiv : 2 * m / 2 = m := by omega
  rw [hdiv]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hcard_nat : (n * n) ^ m * (n * n) ^ m = (n ^ (2 * m)) ^ 2 := by
    rw [← pow_two, ← pow_two, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have hcard : (((n * n) ^ m * (n * n) ^ m : ℕ) : ℝ) = ((n : ℝ) ^ (2 * m)) ^ 2 := by
    rw [hcard_nat]
    push_cast
    rfl
  rw [hcard, Real.sqrt_sq (by positivity)]
  have hexp : (1 : ℤ) - (2 * m : ℤ) = (1 : ℤ) - ((2 * m : ℕ) : ℤ) := by push_cast; rfl
  rw [hexp, zpow_sub₀ (ne_of_gt hn_pos), zpow_one, zpow_natCast]

/-- **Lemma 4 (Exact relative rank, Appendix C trimmed-endpoint model)**:
`relrk_{u₀}(IMM_{n, 2m}) = (n : ℝ) ^ (2 - (2 * m : ℤ))` (i.e., `n / n ^ (2 m - 1)`). -/
public theorem immTrimmed_contiguous_midpoint_relRank {n m k : ℕ} [NeZero n]
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    relrk (Sigma.fst : IMMTrimmedVar n (2 * m) → Fin (2 * m))
      (signWordOfSubset k (midpointSet (2 * m))) (immTrimmed K n (2 * m) (by omega)) =
      (n : ℝ) ^ (2 - (2 * m : ℤ)) := by
  have hrank : (relMatrix (Sigma.fst : IMMTrimmedVar n (2 * m) → Fin (2 * m))
      (midpointSet (2 * m)) (midpointSet (2 * m))ᶜ
      (immTrimmed K n (2 * m) (by omega))).rank = n := by
    rw [rank_relMatrix_immTrimmed_eq_pow_runCount (by omega), runCountOfPos_midpoint hm]
    simp
  have hfiber : ∀ i : Fin (2 * m),
      Fintype.card {x : IMMTrimmedVar n (2 * m) // x.1 = i} =
        if i.val = 0 ∨ i.val + 1 = 2 * m then n else n ^ 2 := by
    intro i
    let e : {x : IMMTrimmedVar n (2 * m) // x.1 = i} ≃ IMMTrimmedFiber n (2 * m) i :=
      { toFun := fun ⟨⟨j, v⟩, hj⟩ => cast (by dsimp at hj; rw [hj]) v
        invFun := fun v => ⟨⟨i, v⟩, rfl⟩
        left_inv := fun ⟨⟨j, v⟩, hj⟩ => by
          dsimp at hj; subst hj; rfl
        right_inv := fun v => rfl }
    rw [Fintype.card_congr e]
    unfold IMMTrimmedFiber
    split_ifs <;> simp [sq]
  have hprod_all : ∏ i : Fin (2 * m), Fintype.card {x : IMMTrimmedVar n (2 * m) // x.1 = i} =
      n ^ (4 * m - 2) := by
    simp_rw [hfiber]
    have h0_mem : (⟨0, by omega⟩ : Fin (2 * m)) ∈ (Finset.univ : Finset (Fin (2 * m))) :=
      Finset.mem_univ _
    have hl_mem : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ∈
        (Finset.univ : Finset (Fin (2 * m))).erase ⟨0, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    rw [← Finset.mul_prod_erase _ _ h0_mem, ← Finset.mul_prod_erase _ _ hl_mem]
    have h0v : (if (⟨0, by omega⟩ : Fin (2 * m)).val = 0 ∨
        (⟨0, by omega⟩ : Fin (2 * m)).val + 1 = 2 * m then n else n ^ 2) = n := by simp
    have hlv : (if (⟨2 * m - 1, by omega⟩ : Fin (2 * m)).val = 0 ∨
        (⟨2 * m - 1, by omega⟩ : Fin (2 * m)).val + 1 = 2 * m then n else n ^ 2) = n := by
      have : 2 * m - 1 + 1 = 2 * m := by omega
      simp [this]
    rw [h0v, hlv]
    have hinter : ∏ i ∈ ((Finset.univ : Finset (Fin (2 * m))).erase ⟨0, by omega⟩).erase
        ⟨2 * m - 1, by omega⟩,
        (if i.val = 0 ∨ i.val + 1 = 2 * m then n else n ^ 2) =
        ∏ _i ∈ ((Finset.univ : Finset (Fin (2 * m))).erase ⟨0, by omega⟩).erase
          ⟨2 * m - 1, by omega⟩, n ^ 2 := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      have hne0 : i.val ≠ 0 := fun h => hi.2 (Fin.ext h)
      have hnel : i.val + 1 ≠ 2 * m := fun h => hi.1 (Fin.ext (by simp; omega))
      simp [hne0, hnel]
    rw [hinter, Finset.prod_const, Finset.card_erase_of_mem hl_mem,
      Finset.card_erase_of_mem h0_mem, Finset.card_univ, Fintype.card_fin]
    have hsub : 2 * m - 1 - 1 = 2 * m - 2 := by omega
    rw [hsub]
    calc n * (n * (n ^ 2) ^ (2 * m - 2))
        = n ^ 1 * (n ^ 1 * n ^ (2 * (2 * m - 2))) := by
          rw [pow_one, ← pow_mul]
      _ = n ^ (1 + (1 + 2 * (2 * m - 2))) := by rw [← pow_add, ← pow_add]
      _ = n ^ (4 * m - 2) := by congr 1; omega
  rw [relrk_eq_relRank, relRank, wordPos_signWordOfSubset hk, wordNeg_signWordOfSubset hk, hrank,
    card_blockChoice, card_blockChoice, ← Finset.prod_union disjoint_compl_right,
    Finset.union_compl, hprod_all]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsq : ((n ^ (4 * m - 2) : ℕ) : ℝ) = ((n : ℝ) ^ (2 * m - 1)) ^ 2 := by
    push_cast
    rw [← pow_mul]
    congr 1
    omega
  rw [hsq, Real.sqrt_sq (by positivity)]
  have hexp : (2 : ℤ) - (2 * m : ℤ) = (1 : ℤ) - ((2 * m - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_sub₀ (ne_of_gt hn_pos), zpow_one, zpow_natCast]

/-- **Compiling witness for Lemma 4 normalization exponent**: at `d = 4` (`m = 2`) and `n = 2`,
the exact rank of `M_{u₀}(IMM_{2, 4})` is `2`, while the true relative rank is `2^(1-4) = 1/8` in
the `n × n`-block model and `2^(2-4) = 1/4` in the trimmed-endpoint model — both strictly smaller
than (and unequal to) the `2^(1-4/2) = 1/2` printed in Lemma 4. -/
public theorem lemma4_relrk_exponent_witness :
    relrk (Prod.fst : Fin 4 × Fin 2 × Fin 2 → Fin 4)
      (signWordOfSubset 1 (midpointSet 4)) (imm K 2 4) = 1 / 8 ∧
    relrk (Sigma.fst : IMMTrimmedVar 2 4 → Fin 4)
      (signWordOfSubset 1 (midpointSet 4)) (immTrimmed K 2 4 (by omega)) = 1 / 4 ∧
    ((1 / 8 : ℝ) ≠ (2 : ℝ) ^ ((1 : ℤ) - 4 / 2)) ∧
    ((1 / 4 : ℝ) ≠ (2 : ℝ) ^ ((1 : ℤ) - 4 / 2)) := by
  have h1 := imm_contiguous_midpoint_relRank (K := K) (n := 2) (m := 2) (k := 1)
    (by omega) le_rfl
  have h2 := immTrimmed_contiguous_midpoint_relRank (K := K) (n := 2) (m := 2) (k := 1)
    (by omega) le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using h1.trans (by norm_num)
  · simpa using h2.trans (by norm_num)
  · norm_num
  · norm_num

end IMMTrimmedAndLemma4

end Papers.lipics_mfcs_2026_69
