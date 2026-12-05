module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aurora Hiveley, "Repetition in Permutation
   Wordle", arXiv:2601.05971, https://arxiv.org/abs/2601.05971, DOI:
   https://doi.org/10.47443/dml.2026.112. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05971.CyclicShift
public import Papers.arxiv_2601_05971.DisplacementTwo
public import Papers.arxiv_2601_05971.CycleMultiplicity

import Mathlib.Tactic

/-!
# Offending Permutations for General Strategies

This module completes the characterization of strategies in *Repetition in Permutation Wordle*
(`arXiv:2601.05971`) that admit an offending permutation, lifting the inductive constructions to
arbitrary strategies:

* **Prefix / identity extension reduction** (`extendPermById`, `guessSeq_extendPermById`,
  `isOffending_extendPermById`): extending a permutation on `Fin k` by fixing indices `≥ k`
  intertwines `guessSeq` with `S.prefix hk` and preserves offending permutations.
* **Inductive dispatch constructors** (`offendingRightInductive`,
  `offendingRightInductive_isOffending`, `offendingLeftInductive`,
  `offendingLeftInductive_isOffending`): unified offending-permutation constructors for
  right-inductive strategies distinct from `csRight n` and left-inductive strategies distinct from
  `csLeft n` when `4 ≤ n`.
* **General algorithm and main theorem** (`algGenKappa`, `algGen`, `algGen_isOffending`,
  `exists_isOffending_of_ne_cs`, `exists_isOffending_iff_ne_cs`): every strategy `S` of length `n`
  admits an offending permutation if and only if `S ≠ csRight n ∧ S ≠ csLeft n`.
-/

@[expose] public section

namespace Papers.arxiv_2601_05971

open Equiv Equiv.Perm Finset

section PrefixExtension

/-- Extend a permutation `ω'` on `Fin k` to a permutation on `Fin n` (for `k ≤ n`) acting as `ω'`
on indices `< k` and fixing all indices `≥ k`. -/
def extendPermById {n k : ℕ} (hk : k ≤ n) (ω' : Equiv.Perm (Fin k)) : Equiv.Perm (Fin n) :=
  let e : Fin k ≃ { i : Fin n // i.val < k } :=
    { toFun := fun j ↦ ⟨Fin.castLE hk j, j.isLt⟩
      invFun := fun i ↦ ⟨i.1.val, i.2⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  ω'.extendDomain e

/-- Definitional characterization of `extendPermById`. -/
theorem extendPermById_def {n k : ℕ} (hk : k ≤ n) (ω' : Equiv.Perm (Fin k)) :
    extendPermById hk ω' =
      ω'.extendDomain
        ({ toFun := fun j ↦ ⟨Fin.castLE hk j, j.isLt⟩
           invFun := fun i ↦ ⟨i.1.val, i.2⟩
           left_inv := fun _ ↦ Fin.ext rfl
           right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) } :
          Fin k ≃ { i : Fin n // i.val < k }) :=
  rfl

/-- Evaluation of `extendPermById hk ω'` at an index `i : Fin n` with `i.val < k`. -/
theorem extendPermById_apply_lt {n k : ℕ} (hk : k ≤ n) (ω' : Equiv.Perm (Fin k))
    {i : Fin n} (hi : i.val < k) :
    extendPermById hk ω' i = Fin.castLE hk (ω' ⟨i.val, hi⟩) := by
  rw [extendPermById_def, Equiv.Perm.extendDomain_apply_subtype (b := i) ω' _ hi]
  rfl

/-- Evaluation of `extendPermById hk ω'` on embedded indices `Fin.castLE hk j`. -/
theorem extendPermById_apply_castLE {n k : ℕ} (hk : k ≤ n) (ω' : Equiv.Perm (Fin k))
    (j : Fin k) : extendPermById hk ω' (Fin.castLE hk j) = Fin.castLE hk (ω' j) :=
  extendPermById_apply_lt hk ω' j.isLt

/-- Evaluation of `extendPermById hk ω'` at an index `i : Fin n` with `k ≤ i.val`. -/
theorem extendPermById_apply_ge {n k : ℕ} (hk : k ≤ n) (ω' : Equiv.Perm (Fin k))
    {i : Fin n} (hi : k ≤ i.val) : extendPermById hk ω' i = i :=
  Equiv.Perm.extendDomain_apply_not_subtype ω' _ (Nat.not_lt_of_ge hi)

/-- Extending the identity permutation on `Fin k` yields the identity permutation on `Fin n`. -/
@[simp]
theorem extendPermById_one {n k : ℕ} (hk : k ≤ n) :
    extendPermById hk (1 : Equiv.Perm (Fin k)) = 1 :=
  Equiv.Perm.extendDomain_one _

/-- Inversion commutes with `extendPermById`. -/
@[simp]
theorem extendPermById_inv {n k : ℕ} (hk : k ≤ n) (ω' : Equiv.Perm (Fin k)) :
    (extendPermById hk ω')⁻¹ = extendPermById hk ω'⁻¹ :=
  Equiv.Perm.extendDomain_inv ω' _

/-- Multiplication commutes with `extendPermById`. -/
theorem extendPermById_mul {n k : ℕ} (hk : k ≤ n) (ω₁ ω₂ : Equiv.Perm (Fin k)) :
    extendPermById hk (ω₁ * ω₂) = extendPermById hk ω₁ * extendPermById hk ω₂ :=
  (Equiv.Perm.extendDomain_mul _ ω₁ ω₂).symm

private theorem castLE_injective {n k : ℕ} (hk : k ≤ n) :
    Function.Injective (Fin.castLE hk) :=
  fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

private theorem incorrectPositions_extendPermById {n k : ℕ} (hk : k ≤ n)
    (γ' ω' : Equiv.Perm (Fin k)) :
    incorrectPositions (extendPermById hk γ') (extendPermById hk ω') =
      (incorrectPositions γ' ω').image (Fin.castLE hk) := by
  apply Finset.ext; intro i
  rw [mem_incorrectPositions, Finset.mem_image]
  constructor
  · intro hne
    have hik : i.val < k := by
      by_contra hge
      have hge' : k ≤ i.val := Nat.le_of_not_lt hge
      rw [extendPermById_apply_ge hk γ' hge', extendPermById_apply_ge hk ω' hge'] at hne
      exact hne rfl
    refine ⟨⟨i.val, hik⟩, ?_, Fin.ext rfl⟩
    rw [mem_incorrectPositions]
    intro heq
    apply hne
    rw [extendPermById_apply_lt hk γ' hik, extendPermById_apply_lt hk ω' hik, heq]
  · rintro ⟨j, hj, rfl⟩
    rw [mem_incorrectPositions] at hj
    rw [extendPermById_apply_castLE hk γ' j, extendPermById_apply_castLE hk ω' j]
    intro heq
    exact hj (castLE_injective hk heq)

private theorem orderIsoOfFin_extendPermById {n k : ℕ} (hk : k ≤ n)
    {s : Finset (Fin n)} {s' : Finset (Fin k)} (hs : s = s'.image (Fin.castLE hk))
    (hcard : s.card = s'.card) (x : Fin s.card) :
    (s.orderIsoOfFin rfl x).1 = Fin.castLE hk (s'.orderIsoOfFin rfl (x.cast hcard)).1 := by
  let f : Fin s.card → Fin n := fun y ↦ Fin.castLE hk (s'.orderEmbOfFin rfl (y.cast hcard))
  have hfs : ∀ y, f y ∈ s := fun y ↦ by
    rw [hs]
    exact Finset.mem_image_of_mem _ (s'.orderEmbOfFin_mem rfl (y.cast hcard))
  have hmono : StrictMono f := fun a b hab ↦ by
    dsimp only [f]
    exact (Fin.strictMono_castLE hk) ((s'.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr hab))
  have hf := Finset.orderEmbOfFin_unique (s := s) rfl hfs hmono
  have hval := congrFun hf x
  simpa [f, Finset.coe_orderIsoOfFin_apply] using hval.symm

private theorem stepPerm_extendPermById {n k : ℕ} (hk : k ≤ n) (S : Strategy n)
    (ω' γ' : Equiv.Perm (Fin k)) :
    stepPerm S (extendPermById hk ω') (extendPermById hk γ') =
      extendPermById hk (stepPerm (S.prefix hk) ω' γ') := by
  set s := incorrectPositions (extendPermById hk γ') (extendPermById hk ω')
  set s' := incorrectPositions γ' ω'
  have hs : s = s'.image (Fin.castLE hk) := incorrectPositions_extendPermById hk γ' ω'
  have hcard : s.card = s'.card := by
    rw [hs, Finset.card_image_of_injective _ (castLE_injective hk)]
  have hle : s.card ≤ n := card_incorrectPositions_le _ _
  have hle' : s'.card ≤ k := card_incorrectPositions_le _ _
  apply Equiv.Perm.ext; intro i
  rw [stepPerm_def, stepPerm_def]
  change subsetPermLift s (S.component s.card hle) i =
    extendPermById hk (subsetPermLift s' ((S.prefix hk).component s'.card hle')) i
  by_cases hi : i ∈ s
  · have his : ∃ j : Fin k, j ∈ s' ∧ Fin.castLE hk j = i := by
      rw [hs] at hi; exact Finset.mem_image.mp hi
    obtain ⟨i', hi', rfl⟩ := his
    let j := (s.orderIsoOfFin rfl).symm ⟨Fin.castLE hk i', hi⟩
    have hj : (s.orderIsoOfFin rfl j).1 = Fin.castLE hk i' := by simp [j]
    have hj' : (s'.orderIsoOfFin rfl (j.cast hcard)).1 = i' := by
      apply castLE_injective hk
      rw [← orderIsoOfFin_extendPermById hk hs hcard j, hj]
    have hcast := S.component_cast hle (hle'.trans hk) hcard
    have happ := congrArg (fun σ ↦ σ (j.cast hcard)) hcast
    have heqv : Equiv.permCongr (Fin.castOrderIso hcard).toEquiv (S.component s.card hle)
        (j.cast hcard) = (S.component s.card hle j).cast hcard := by
      simp [Equiv.permCongr_apply]
    rw [heqv] at happ
    have hLHS : subsetPermLift s (S.component s.card hle) (Fin.castLE hk i') =
        Fin.castLE hk (s'.orderIsoOfFin rfl (S.component s'.card (hle'.trans hk)
          (j.cast hcard))).1 := by
      nth_rw 1 [← hj]
      rw [subsetPermLift_apply_orderIso, orderIsoOfFin_extendPermById hk hs hcard, happ]
    have hRHS : extendPermById hk (subsetPermLift s' ((S.prefix hk).component s'.card hle'))
        (Fin.castLE hk i') =
        Fin.castLE hk (s'.orderIsoOfFin rfl (S.component s'.card (hle'.trans hk)
          (j.cast hcard))).1 := by
      rw [extendPermById_apply_castLE, ← hj', subsetPermLift_apply_orderIso,
        Strategy.prefix_component]
    rw [hLHS, hRHS]
  · rw [subsetPermLift_apply_notMem s _ hi]
    by_cases hik : i.val < k
    · have hi' : ⟨i.val, hik⟩ ∉ s' := fun hm ↦ by
        apply hi
        rw [hs]
        exact Finset.mem_image.mpr ⟨⟨i.val, hik⟩, hm, Fin.ext rfl⟩
      rw [extendPermById_apply_lt hk _ hik, subsetPermLift_apply_notMem s' _ hi']
      exact (Fin.ext rfl : i = Fin.castLE hk ⟨i.val, hik⟩)
    · exact (extendPermById_apply_ge hk _ (Nat.le_of_not_lt hik)).symm

private theorem stepGuess_extendPermById {n k : ℕ} (hk : k ≤ n) (S : Strategy n)
    (ω' γ' : Equiv.Perm (Fin k)) :
    stepGuess S (extendPermById hk ω') (extendPermById hk γ') =
      extendPermById hk (stepGuess (S.prefix hk) ω' γ') := by
  rw [stepGuess_def, stepGuess_def, extendPermById_mul, ← extendPermById_inv,
    stepPerm_extendPermById]

/-- Running `guessSeq S` against `extendPermById hk ω'` agrees at every step `t` with
extending the guess sequence of `S.prefix hk` against `ω'`. -/
theorem guessSeq_extendPermById {n k : ℕ} (hk : k ≤ n) (S : Strategy n)
    (ω' : Equiv.Perm (Fin k)) (t : ℕ) :
    guessSeq S (extendPermById hk ω') t = extendPermById hk (guessSeq (S.prefix hk) ω' t) := by
  induction t with
  | zero => rw [guessSeq_zero, guessSeq_zero, extendPermById_one]
  | succ t ih => rw [guessSeq_succ, guessSeq_succ, ih, stepGuess_extendPermById]

/-- Extending an offending permutation `ω'` of `S.prefix hk` by the identity on indices `≥ k`
yields an offending permutation of `S`. -/
theorem isOffending_extendPermById {n k : ℕ} (hk : k ≤ n) {S : Strategy n}
    {ω' : Equiv.Perm (Fin k)} (h : IsOffending (S.prefix hk) ω') :
    IsOffending S (extendPermById hk ω') := by
  rw [isOffending_def] at h ⊢
  obtain ⟨s, t, hst, i, hne, heq⟩ := h
  refine ⟨s, t, hst, Fin.castLE hk i, ?_, ?_⟩
  · rw [guessSeq_extendPermById, extendPermById_apply_castLE, extendPermById_apply_castLE]
    intro hbad
    exact hne (castLE_injective hk hbad)
  · rw [guessSeq_extendPermById, guessSeq_extendPermById, extendPermById_apply_castLE,
      extendPermById_apply_castLE, heq]

end PrefixExtension

section InductiveConstructors

/-- Unified offending-permutation constructor for right-inductive strategies of length `n ≥ 4`.
Dispatches to `offendingCsL`, `evenAdjSwap₁ 4` (for `n = 4` with top component
`finRotate 4 ^ 2`), `alg2sOmega`, `algNo2sOmega`, or `finRotate n ^ 2`. -/
def offendingRightInductive {n : ℕ} (hn : 4 ≤ n) (S : Strategy n) : Equiv.Perm (Fin n) :=
  let _ : NeZero n := ⟨by omega⟩
  let _ : DecidableEq (Equiv.Perm (Fin n)) :=
    fun a b ↦ decidable_of_iff (∀ i : Fin n, a i = b i) Equiv.Perm.ext_iff.symm
  let sn := S.component n le_rfl
  let π := sn⁻¹
  if sn = (finRotate n)⁻¹ then offendingCsL n hn
  else if n = 4 ∧ sn = finRotate n ^ 2 then evenAdjSwap₁ n
  else if ∃ i : Fin n, disp π i = 2 then alg2sOmega sn
  else if ∃ i : Fin n, 3 ≤ (disp π i).val ∧ (disp π i).val ≤ n - 2 then algNo2sOmega sn
  else finRotate n ^ 2

/-- Definitional formula for `offendingRightInductive`. -/
theorem offendingRightInductive_def {n : ℕ} (hn : 4 ≤ n) (S : Strategy n) :
    offendingRightInductive hn S =
      let _ : NeZero n := ⟨by omega⟩
      let _ : DecidableEq (Equiv.Perm (Fin n)) :=
        fun a b ↦ decidable_of_iff (∀ i : Fin n, a i = b i) Equiv.Perm.ext_iff.symm
      let sn := S.component n le_rfl
      let π := sn⁻¹
      if sn = (finRotate n)⁻¹ then offendingCsL n hn
      else if n = 4 ∧ sn = finRotate n ^ 2 then evenAdjSwap₁ n
      else if ∃ i : Fin n, disp π i = 2 then alg2sOmega sn
      else if ∃ i : Fin n, 3 ≤ (disp π i).val ∧ (disp π i).val ≤ n - 2 then algNo2sOmega sn
      else finRotate n ^ 2 :=
  rfl

private theorem top_ne_finRotate_of_isRightInductive {n : ℕ} (S : Strategy n)
    (hInd : IsRightInductive S) (hNe : S ≠ csRight n) :
    S.component n le_rfl ≠ finRotate n := by
  intro hTop
  apply hNe
  apply Strategy.ext
  funext k hk
  rcases hk.lt_or_eq with hlt | rfl
  · rw [isRightInductive_def] at hInd
    rw [hInd k hlt, csRight_component]
  · rw [hTop, csRight_component]

private theorem finRotate_four_sq_inv : (finRotate 4 ^ 2)⁻¹ = finRotate 4 ^ 2 :=
  Equiv.Perm.ext fun x ↦ by fin_cases x <;> decide

private theorem perm_eq_finRotate_sq_of_disp_eq_two {π : Equiv.Perm (Fin 4)}
    (h : ∀ i : Fin 4, disp π i = 2) : π = finRotate 4 ^ 2 := by
  apply Equiv.Perm.ext; intro i
  have hi := h i
  rw [disp_def] at hi
  have hpi : π i = i + 2 := sub_eq_iff_eq_add'.mp hi
  have hrot : (finRotate 4 ^ 2) i = i + 2 := by
    rw [sq, Perm.mul_apply, finRotate_apply, finRotate_apply, add_assoc]
    have h11 : (1 : Fin 4) + 1 = 2 := by decide
    rw [h11]
  rw [hpi, hrot]

/-- For `4 ≤ n`, every right-inductive strategy `S ≠ csRight n` is offended by
`offendingRightInductive hn S`. -/
theorem offendingRightInductive_isOffending {n : ℕ} (hn : 4 ≤ n) (S : Strategy n)
    (hInd : IsRightInductive S) (hNe : S ≠ csRight n) :
    IsOffending S (offendingRightInductive hn S) := by
  classical
  have : NeZero n := ⟨by omega⟩
  set sn := S.component n le_rfl
  set π := sn⁻¹
  have htop_ne : sn ≠ finRotate n := top_ne_finRotate_of_isRightInductive S hInd hNe
  have hder : sn ∈ derangements (Fin n) := S.component_mem_derangements n (by omega) le_rfl
  have hπder : π ∈ derangements (Fin n) := fun x hx ↦ hder x (Perm.inv_eq_iff_eq.mp hx).symm
  rw [offendingRightInductive_def]
  dsimp only
  split_ifs with h1 h2 h3 h4
  · exact isOffending_of_csL_top hn S hInd h1
  · rcases h2 with ⟨rfl, hsq⟩
    exact fin4Sq_isOffending S hsq
  · have hne4 : ¬ (n = 4 ∧ ∀ i : Fin n, disp π i = 2) := by
      rintro ⟨rfl, hall⟩
      apply h2
      refine ⟨rfl, ?_⟩
      have hπeq : (S.component 4 le_rfl)⁻¹ = finRotate 4 ^ 2 :=
        perm_eq_finRotate_sq_of_disp_eq_two hall
      calc S.component 4 le_rfl
          = ((S.component 4 le_rfl)⁻¹)⁻¹ := (inv_inv _).symm
        _ = (finRotate 4 ^ 2)⁻¹ := congrArg Inv.inv hπeq
        _ = finRotate 4 ^ 2 := finRotate_four_sq_inv
    exact alg2sOmega_isOffending hn S hInd h3 hne4
  · have hno2 : ∀ i : Fin n, (disp π i).val ≠ 2 := by
      intro i hi2
      apply h3
      refine ⟨i, Fin.ext ?_⟩
      rw [hi2]
      change 2 = 2 % n
      exact (Nat.mod_eq_of_lt (by omega : 2 < n)).symm
    exact algNo2sOmega_isOffending hn S hInd hno2 h4
  · have hdisp1 : ∀ i : Fin n, (disp π i).val = 1 ∨ (disp π i).val = n - 1 := by
      intro i
      have hne0 : (disp π i).val ≠ 0 := fun h0 ↦
        (mem_derangements_iff_disp_ne_zero π).mp hπder i (Fin.ext h0)
      have hne2 : (disp π i).val ≠ 2 := fun h2' ↦ by
        apply h3
        refine ⟨i, Fin.ext ?_⟩
        rw [h2']
        change 2 = 2 % n
        exact (Nat.mod_eq_of_lt (by omega : 2 < n)).symm
      have hnot3 : ¬ (3 ≤ (disp π i).val ∧ (disp π i).val ≤ n - 2) := fun hm ↦ h4 ⟨i, hm⟩
      have hlt := (disp π i).isLt
      omega
    rcases disp_mem_one_neg_one_classification_of_val (by omega) hπder hdisp1 with
      hrot | hrotInv | ⟨heven, _, hadj⟩
    · exfalso
      apply h1
      calc sn = π⁻¹ := (inv_inv sn).symm
        _ = (finRotate n)⁻¹ := by rw [hrot]
    · exfalso
      apply htop_ne
      calc sn = π⁻¹ := (inv_inv sn).symm
        _ = ((finRotate n)⁻¹)⁻¹ := by rw [hrotInv]
        _ = finRotate n := inv_inv _
    · have hS : sn = evenAdjSwap₁ n ∨ sn = evenAdjSwap₂ n := by
        rcases hadj with ha | ha
        · left
          calc sn = π⁻¹ := (inv_inv sn).symm
            _ = (evenAdjSwap₁ n)⁻¹ := by rw [ha]
            _ = evenAdjSwap₁ n := evenAdjSwap₁_inv n
        · right
          calc sn = π⁻¹ := (inv_inv sn).symm
            _ = (evenAdjSwap₂ n)⁻¹ := by rw [ha]
            _ = evenAdjSwap₂ n := evenAdjSwap₂_inv n
      exact alg1AndNm1_isOffending hn heven S hS

/-- Unified offending-permutation constructor for left-inductive strategies of length `n ≥ 4`.
Uses `offendingCsR` when the top component is `finRotate n`, and conjugates
`offendingRightInductive hn S.revConj` by `Fin.revPerm` otherwise. -/
def offendingLeftInductive {n : ℕ} (hn : 4 ≤ n) (S : Strategy n) : Equiv.Perm (Fin n) :=
  let _ : DecidableEq (Equiv.Perm (Fin n)) :=
    fun a b ↦ decidable_of_iff (∀ i : Fin n, a i = b i) Equiv.Perm.ext_iff.symm
  if S.component n le_rfl = finRotate n then offendingCsR n hn
  else Fin.revPerm * offendingRightInductive hn S.revConj * Fin.revPerm

/-- Definitional formula for `offendingLeftInductive`. -/
theorem offendingLeftInductive_def {n : ℕ} (hn : 4 ≤ n) (S : Strategy n) :
    offendingLeftInductive hn S =
      let _ : DecidableEq (Equiv.Perm (Fin n)) :=
        fun a b ↦ decidable_of_iff (∀ i : Fin n, a i = b i) Equiv.Perm.ext_iff.symm
      if S.component n le_rfl = finRotate n then offendingCsR n hn
      else Fin.revPerm * offendingRightInductive hn S.revConj * Fin.revPerm :=
  rfl

/-- For `4 ≤ n`, every left-inductive strategy `S ≠ csLeft n` is offended by
`offendingLeftInductive hn S`. -/
theorem offendingLeftInductive_isOffending {n : ℕ} (hn : 4 ≤ n) (S : Strategy n)
    (hInd : IsLeftInductive S) (hNe : S ≠ csLeft n) :
    IsOffending S (offendingLeftInductive hn S) := by
  classical
  rw [offendingLeftInductive_def]
  dsimp only
  split_ifs with hTop
  · exact isOffending_of_csR_top hn S hInd hTop
  · have hIndR : IsRightInductive S.revConj :=
      (Strategy.revConj_isRightInductive_iff S).mpr hInd
    have hNeR : S.revConj ≠ csRight n := by
      intro hEq
      apply hNe
      have h2 := congrArg Strategy.revConj hEq
      simpa using h2
    have hoffR := offendingRightInductive_isOffending hn S.revConj hIndR hNeR
    have hrr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
      apply Equiv.Perm.ext; intro x; simp
    have hconj :
        Fin.revPerm * (Fin.revPerm * offendingRightInductive hn S.revConj * Fin.revPerm) *
          Fin.revPerm = offendingRightInductive hn S.revConj := by
      simp only [mul_assoc, hrr, mul_one]
      rw [← mul_assoc, hrr, one_mul]
    rw [← isOffending_revConj_iff S, hconj]
    exact hoffR

end InductiveConstructors

section GeneralStrategies

private theorem component_three_cases {n : ℕ} (hn : 3 ≤ n) (S : Strategy n) :
    S.component 3 hn = finRotate 3 ∨ S.component 3 hn = (finRotate 3)⁻¹ := by
  have h := strategy_eq_csRight_or_csLeft_of_le_three (le_refl 3) (S.prefix hn)
  rcases h with hR | hL
  · left
    have hcomp := congrArg (fun T : Strategy 3 ↦ T.component 3 le_rfl) hR
    simpa [Strategy.prefix_component, csRight_component] using hcomp
  · right
    have hcomp := congrArg (fun T : Strategy 3 ↦ T.component 3 le_rfl) hL
    simpa [Strategy.prefix_component, csLeft_component] using hcomp

private theorem finRotate_two_inv : (finRotate 2)⁻¹ = finRotate 2 := by
  decide

/-- The finite set of indices `k ∈ [4, n]` at which `S` disagrees with the cyclic-shift
direction indicated by `S.component 3`. -/
def algGenKappaSet {n : ℕ} (S : Strategy n) : Finset ℕ :=
  if h4 : 4 ≤ n then
    let rightDir := ∀ i : Fin 3, S.component 3 (by omega) i = finRotate 3 i
    (Finset.Icc 4 n).filter fun k ↦
      if hk : k ≤ n then
        if rightDir then ∃ i : Fin k, S.component k hk i ≠ finRotate k i
        else ∃ i : Fin k, S.component k hk i ≠ (finRotate k)⁻¹ i
      else False
  else ∅

/-- Definitional formula for `algGenKappaSet`. -/
theorem algGenKappaSet_def {n : ℕ} (S : Strategy n) :
    algGenKappaSet S =
      if h4 : 4 ≤ n then
        let rightDir := ∀ i : Fin 3, S.component 3 (by omega) i = finRotate 3 i
        (Finset.Icc 4 n).filter fun k ↦
          if hk : k ≤ n then
            if rightDir then ∃ i : Fin k, S.component k hk i ≠ finRotate k i
            else ∃ i : Fin k, S.component k hk i ≠ (finRotate k)⁻¹ i
          else False
      else ∅ :=
  rfl

/-- Membership characterization for `algGenKappaSet` when `4 ≤ n`. -/
theorem mem_algGenKappaSet {n : ℕ} (hn : 4 ≤ n) (S : Strategy n) {k : ℕ} :
    k ∈ algGenKappaSet S ↔
      4 ≤ k ∧ ∃ hk : k ≤ n,
        if S.component 3 (by omega) = finRotate 3 then S.component k hk ≠ finRotate k
        else S.component k hk ≠ (finRotate k)⁻¹ := by
  rw [algGenKappaSet_def, dite_eq_left hn]
  dsimp only
  rw [Finset.mem_filter, Finset.mem_Icc]
  have h3iff : (∀ i : Fin 3, S.component 3 (by omega) i = finRotate 3 i) ↔
      S.component 3 (by omega) = finRotate 3 :=
    Equiv.Perm.ext_iff.symm
  constructor
  · rintro ⟨⟨hk4, hkn⟩, hp⟩
    refine ⟨hk4, hkn, ?_⟩
    rw [dite_eq_left hkn] at hp
    by_cases h3 : S.component 3 (by omega) = finRotate 3
    · rw [ite_eq_left (h3iff.mpr h3)] at hp
      rw [ite_eq_left h3]
      intro hEq
      exact hp.elim fun i hi ↦ hi (congrArg (fun σ ↦ σ i) hEq)
    · rw [ite_eq_right (mt h3iff.mp h3)] at hp
      rw [ite_eq_right h3]
      intro hEq
      exact hp.elim fun i hi ↦ hi (congrArg (fun σ ↦ σ i) hEq)
  · rintro ⟨hk4, hkn, hp⟩
    refine ⟨⟨hk4, hkn⟩, ?_⟩
    rw [dite_eq_left hkn]
    by_cases h3 : S.component 3 (by omega) = finRotate 3
    · rw [ite_eq_left (h3iff.mpr h3)]
      rw [ite_eq_left h3] at hp
      exact not_forall.mp (mt Equiv.Perm.ext hp)
    · rw [ite_eq_right (mt h3iff.mp h3)]
      rw [ite_eq_right h3] at hp
      exact not_forall.mp (mt Equiv.Perm.ext hp)

/-- The smallest component size `4 ≤ k ≤ n` at which `S` diverges from the cyclic-shift direction
indicated by `S.component 3`, returning `0` when `n ≤ 3` or when `S` equals `csRight n` or
`csLeft n`. -/
def algGenKappa {n : ℕ} (S : Strategy n) : ℕ :=
  if hs : (algGenKappaSet S).Nonempty then (algGenKappaSet S).min' hs else 0

/-- Definitional formula for `algGenKappa`. -/
theorem algGenKappa_def {n : ℕ} (S : Strategy n) :
    algGenKappa S =
      if hs : (algGenKappaSet S).Nonempty then (algGenKappaSet S).min' hs else 0 :=
  rfl

private theorem algGenKappa_right_spec {n : ℕ} (hn : 4 ≤ n) (S : Strategy n)
    (hNe : S ≠ csRight n) (h3 : S.component 3 (by omega) = finRotate 3) :
    let κ := algGenKappa S
    4 ≤ κ ∧ ∃ hκn : κ ≤ n, IsRightInductive (S.prefix hκn) ∧ S.prefix hκn ≠ csRight κ := by
  have hs : (algGenKappaSet S).Nonempty := by
    by_contra hne
    apply hNe
    apply Strategy.ext_ge_two
    intro k hk2 hk
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
    · rw [S.component_two_eq_finRotate hk, csRight_component]
    · rw [h3, csRight_component]
    · rw [csRight_component]
      by_contra hdiff
      apply hne
      refine ⟨k, (mem_algGenKappaSet hn S).mpr ⟨hk4, hk, ?_⟩⟩
      rw [ite_eq_left h3]
      exact hdiff
  have hκeq : algGenKappa S = (algGenKappaSet S).min' hs := by
    rw [algGenKappa_def, dite_eq_left hs]
  have hmem := (mem_algGenKappaSet hn S).mp (hκeq ▸ Finset.min'_mem (algGenKappaSet S) hs)
  obtain ⟨hκ4, hκn, hκdiff'⟩ := hmem
  have hκdiff : S.component (algGenKappa S) hκn ≠ finRotate (algGenKappa S) := by
    rwa [ite_eq_left h3] at hκdiff'
  have hInd : IsRightInductive (S.prefix hκn) := by
    rw [isRightInductive_iff]
    intro k hk2 hklt
    rw [Strategy.prefix_component]
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
    · exact S.component_two_eq_finRotate (hklt.le.trans hκn)
    · exact h3
    · by_contra hdiff
      have hkn : k ≤ n := hklt.le.trans hκn
      have hk_mem : k ∈ algGenKappaSet S :=
        (mem_algGenKappaSet hn S).mpr ⟨hk4, hkn, by rw [ite_eq_left h3]; exact hdiff⟩
      have hle : algGenKappa S ≤ k := by
        rw [hκeq]; exact Finset.min'_le (algGenKappaSet S) k hk_mem
      omega
  have hNePre : S.prefix hκn ≠ csRight (algGenKappa S) := by
    intro hEq
    apply hκdiff
    have hcomp :=
      congrArg (fun T : Strategy (algGenKappa S) ↦ T.component (algGenKappa S) le_rfl) hEq
    simpa [Strategy.prefix_component, csRight_component] using hcomp
  exact ⟨hκ4, hκn, hInd, hNePre⟩

private theorem algGenKappa_left_spec {n : ℕ} (hn : 4 ≤ n) (S : Strategy n)
    (hNe : S ≠ csLeft n) (h3 : S.component 3 (by omega) ≠ finRotate 3) :
    let κ := algGenKappa S
    4 ≤ κ ∧ ∃ hκn : κ ≤ n, IsLeftInductive (S.prefix hκn) ∧ S.prefix hκn ≠ csLeft κ := by
  have h3inv : S.component 3 (by omega) = (finRotate 3)⁻¹ :=
    (component_three_cases (by omega) S).resolve_left h3
  have hs : (algGenKappaSet S).Nonempty := by
    by_contra hne
    apply hNe
    apply Strategy.ext_ge_two
    intro k hk2 hk
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
    · rw [S.component_two_eq_finRotate hk, csLeft_component, finRotate_two_inv]
    · rw [h3inv, csLeft_component]
    · rw [csLeft_component]
      by_contra hdiff
      apply hne
      refine ⟨k, (mem_algGenKappaSet hn S).mpr ⟨hk4, hk, ?_⟩⟩
      rw [ite_eq_right h3]
      exact hdiff
  have hκeq : algGenKappa S = (algGenKappaSet S).min' hs := by
    rw [algGenKappa_def, dite_eq_left hs]
  have hmem := (mem_algGenKappaSet hn S).mp (hκeq ▸ Finset.min'_mem (algGenKappaSet S) hs)
  obtain ⟨hκ4, hκn, hκdiff'⟩ := hmem
  have hκdiff : S.component (algGenKappa S) hκn ≠ (finRotate (algGenKappa S))⁻¹ := by
    rwa [ite_eq_right h3] at hκdiff'
  have hInd : IsLeftInductive (S.prefix hκn) := by
    rw [isLeftInductive_iff]
    intro k hk2 hklt
    rw [Strategy.prefix_component]
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
    · rw [S.component_two_eq_finRotate (hklt.le.trans hκn), finRotate_two_inv]
    · exact h3inv
    · by_contra hdiff
      have hkn : k ≤ n := hklt.le.trans hκn
      have hk_mem : k ∈ algGenKappaSet S :=
        (mem_algGenKappaSet hn S).mpr ⟨hk4, hkn, by rw [ite_eq_right h3]; exact hdiff⟩
      have hle : algGenKappa S ≤ k := by
        rw [hκeq]; exact Finset.min'_le (algGenKappaSet S) k hk_mem
      omega
  have hNePre : S.prefix hκn ≠ csLeft (algGenKappa S) := by
    intro hEq
    apply hκdiff
    have hcomp :=
      congrArg (fun T : Strategy (algGenKappa S) ↦ T.component (algGenKappa S) le_rfl) hEq
    simpa [Strategy.prefix_component, csLeft_component] using hcomp
  exact ⟨hκ4, hκn, hInd, hNePre⟩

/-- General offending-permutation constructor for an arbitrary strategy `S : Strategy n`.
When `S ≠ csRight n` and `S ≠ csLeft n`, locates the minimal non-cyclic-shift index
`κ := algGenKappa S` and extends the inductive offending permutation on `S.prefix hκn` by the
identity on indices `≥ κ`; returns `1` otherwise. -/
def algGen {n : ℕ} (S : Strategy n) : Equiv.Perm (Fin n) :=
  let κ := algGenKappa S
  if h4 : 4 ≤ κ then
    if hκn : κ ≤ n then
      if ∀ i : Fin 3, S.component 3 (by omega) i = finRotate 3 i then
        extendPermById hκn (offendingRightInductive h4 (S.prefix hκn))
      else
        extendPermById hκn (offendingLeftInductive h4 (S.prefix hκn))
    else 1
  else 1

/-- Definitional formula for `algGen`. -/
theorem algGen_def {n : ℕ} (S : Strategy n) :
    algGen S =
      let κ := algGenKappa S
      if h4 : 4 ≤ κ then
        if hκn : κ ≤ n then
          if ∀ i : Fin 3, S.component 3 (by omega) i = finRotate 3 i then
            extendPermById hκn (offendingRightInductive h4 (S.prefix hκn))
          else
            extendPermById hκn (offendingLeftInductive h4 (S.prefix hκn))
        else 1
      else 1 :=
  rfl

/-- For any strategy `S` distinct from both `csRight n` and `csLeft n`, `algGen S` is an offending
permutation for `S`. -/
theorem algGen_isOffending {n : ℕ} (S : Strategy n) (hR : S ≠ csRight n) (hL : S ≠ csLeft n) :
    IsOffending S (algGen S) := by
  have hn : 4 ≤ n := by
    by_contra hlt
    rcases strategy_eq_csRight_or_csLeft_of_le_three (by omega) S with rfl | rfl
    · exact hR rfl
    · exact hL rfl
  have h3iff : (∀ i : Fin 3, S.component 3 (by omega) i = finRotate 3 i) ↔
      S.component 3 (by omega) = finRotate 3 :=
    Equiv.Perm.ext_iff.symm
  rw [algGen_def]
  dsimp only
  by_cases h3 : S.component 3 (by omega) = finRotate 3
  · obtain ⟨hκ4, hκn, hInd, hNePre⟩ := algGenKappa_right_spec hn S hR h3
    rw [dite_eq_left hκ4, dite_eq_left hκn, ite_eq_left (h3iff.mpr h3)]
    exact isOffending_extendPermById hκn
      (offendingRightInductive_isOffending hκ4 (S.prefix hκn) hInd hNePre)
  · obtain ⟨hκ4, hκn, hInd, hNePre⟩ := algGenKappa_left_spec hn S hL h3
    rw [dite_eq_left hκ4, dite_eq_left hκn, ite_eq_right (mt h3iff.mp h3)]
    exact isOffending_extendPermById hκn
      (offendingLeftInductive_isOffending hκ4 (S.prefix hκn) hInd hNePre)

/-- Any strategy `S` of length `n` distinct from both `csRight n` and `csLeft n` admits an
offending permutation. -/
theorem exists_isOffending_of_ne_cs {n : ℕ} (S : Strategy n)
    (hR : S ≠ csRight n) (hL : S ≠ csLeft n) :
    ∃ ω : Equiv.Perm (Fin n), IsOffending S ω :=
  ⟨algGen S, algGen_isOffending S hR hL⟩

/-- A strategy `S` of length `n` admits an offending permutation if and only if it is neither the
rightward cyclic-shift strategy `csRight n` nor the leftward cyclic-shift strategy `csLeft n`. -/
theorem exists_isOffending_iff_ne_cs {n : ℕ} (S : Strategy n) :
    (∃ ω : Equiv.Perm (Fin n), IsOffending S ω) ↔ S ≠ csRight n ∧ S ≠ csLeft n := by
  refine ⟨fun ⟨ω, hω⟩ ↦ ⟨?_, ?_⟩, fun ⟨hR, hL⟩ ↦ exists_isOffending_of_ne_cs S hR hL⟩
  · rintro rfl
    exact csRight_not_isOffending n ω hω
  · rintro rfl
    exact csLeft_not_isOffending n ω hω

end GeneralStrategies

section BenchmarkExample

/-- A concrete non-inductive strategy of length `5` with `k = 3` rightward (`finRotate 3`),
`k = 4` equal to `[1, 3, 0, 2]`, and `k = 5` equal to `(finRotate 5)⁻¹`. -/
def exAlgGenStrategy : Strategy 5 where
  component k _ :=
    match k with
    | 0 => 1
    | 1 => 1
    | 2 => finRotate 2
    | 3 => finRotate 3
    | 4 => ⟨![1, 3, 0, 2], ![2, 0, 3, 1],
        fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
    | 5 => (finRotate 5)⁻¹
    | _ + 6 => 1
  component_mem_derangements k hk2 _ := by
    rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl
    · exact finRotate_mem_derangements (by omega)
    · exact finRotate_mem_derangements (by omega)
    · dsimp only; exact fun x ↦ by fin_cases x <;> decide
    · exact finRotate_inv_mem_derangements (by omega)

/-- On `exAlgGenStrategy`, `algGenKappa` evaluates to `4`. -/
theorem exAlgGenStrategy_kappa : algGenKappa exAlgGenStrategy = 4 := by
  have h3 : exAlgGenStrategy.component 3 (by omega) = finRotate 3 := rfl
  have h4ne : exAlgGenStrategy.component 4 (by omega) ≠ finRotate 4 := by
    intro h
    exact absurd (congrArg (fun σ ↦ σ 1) h) (by decide)
  have hmem4 : 4 ∈ algGenKappaSet exAlgGenStrategy :=
    (mem_algGenKappaSet (by omega) exAlgGenStrategy).mpr ⟨le_rfl, by omega, by
      rw [ite_eq_left h3]; exact h4ne⟩
  have hs : (algGenKappaSet exAlgGenStrategy).Nonempty := ⟨4, hmem4⟩
  have hκeq : algGenKappa exAlgGenStrategy = (algGenKappaSet exAlgGenStrategy).min' hs := by
    rw [algGenKappa_def, dite_eq_left hs]
  have hle : algGenKappa exAlgGenStrategy ≤ 4 := by
    rw [hκeq]; exact Finset.min'_le _ 4 hmem4
  have hge : 4 ≤ algGenKappa exAlgGenStrategy :=
    ((mem_algGenKappaSet (by omega) exAlgGenStrategy).mp
      (hκeq ▸ Finset.min'_mem _ hs)).1
  omega

/-- On `exAlgGenStrategy`, `algGen` fixes index `4` (`≥ algGenKappa exAlgGenStrategy`). -/
theorem exAlgGenStrategy_algGen_apply_four : algGen exAlgGenStrategy 4 = 4 := by
  have h3 : exAlgGenStrategy.component 3 (by omega) = finRotate 3 := rfl
  have h3all : ∀ i : Fin 3, exAlgGenStrategy.component 3 (by omega) i = finRotate 3 i :=
    fun i ↦ congrArg (fun σ ↦ σ i) h3
  have hκ4 : 4 ≤ algGenKappa exAlgGenStrategy := by rw [exAlgGenStrategy_kappa]
  have hκ5 : algGenKappa exAlgGenStrategy ≤ 5 := by rw [exAlgGenStrategy_kappa]; decide
  rw [algGen_def]
  dsimp only
  rw [dite_eq_left hκ4, dite_eq_left hκ5, ite_eq_left h3all]
  exact extendPermById_apply_ge hκ5 _ (by rw [exAlgGenStrategy_kappa]; decide)

/-- `algGen exAlgGenStrategy` is an offending permutation for `exAlgGenStrategy`. -/
theorem exAlgGenStrategy_isOffending :
    IsOffending exAlgGenStrategy (algGen exAlgGenStrategy) := by
  refine algGen_isOffending exAlgGenStrategy ?_ ?_
  · intro h
    have h4 := congrArg (fun T : Strategy 5 ↦ T.component 4 (by omega) 1) h
    rw [csRight_component] at h4
    exact absurd h4 (by decide)
  · intro h
    have h3 := congrArg (fun T : Strategy 5 ↦ T.component 3 (by omega) 0) h
    rw [csLeft_component] at h3
    exact absurd h3 (by decide)

end BenchmarkExample

end Papers.arxiv_2601_05971
