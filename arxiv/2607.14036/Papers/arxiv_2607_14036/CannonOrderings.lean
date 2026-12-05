module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucía Asencio-Martín and Paloma López-Larios,
"Groups with finitely many shortlex cones", arXiv:2607.14036 (v1),
https://arxiv.org/abs/2607.14036. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2607_14036.CannonGeodesics

/-!
# Total Orderings on `{a, a⁻¹, t}` and Regularity of Shortlex Representatives for Cannon's Group

This module formalizes the six total orderings on the symmetric generating alphabet
$\{a, a^{-1}, t\}$ of Cannon's group and proves Theorem 4.4 of Section 4
(`sec_fftp_vs_slfftp.tex`, lines 44–66) of Lucía Asencio-Martín
and Paloma López-Larios, *Groups with finitely many shortlex cones* (`arXiv:2607.14036v1`):

- **Total orderings on `{a, a⁻¹, t}`**: `CannonGroup.cannonLinearOrder` lifts distinct integer
  ranks via `CannonGroup.cannonSymmGenRank`, yielding the six orderings
  `CannonGroup.cannonOrderAAInvT` ($a < a^{-1} < t$),
  `CannonGroup.cannonOrderAInvAT` ($a^{-1} < a < t$),
  `CannonGroup.cannonOrderTAAInv` ($t < a < a^{-1}$),
  `CannonGroup.cannonOrderTAInvA` ($t < a^{-1} < a$),
  `CannonGroup.cannonOrderATAInv` ($a < t < a^{-1}$), and
  `CannonGroup.cannonOrderAInvTA` ($a^{-1} < t < a$), together with exhaustive trichotomy
  `CannonGroup.cannonSymmGen_linearOrder_cases`.
- **Canonical shortlex representatives**: `CannonGroup.shortlexRep_cannonA_zpow`,
  `CannonGroup.shortlexRep_cannonA_zpow_mul_cannonT_mul_cannonA_zpow`,
  `CannonGroup.shortlexRep_bottom_head`, and `CannonGroup.shortlexRep_bottom_tail`.
- **Regularity and finite shortlex cones for every ordering**:
  `CannonGroup.shortlexLanguage_cannonGenSet_eq`,
  `CannonGroup.isRegular_shortlexLanguage_cannonGenSet`, and
  `CannonGroup.finite_range_shortlexCone_cannonGenSet`.

## Main declarations

- `CannonGroup.cannonSymmGenRank`, `CannonGroup.cannonLinearOrder`,
  `CannonGroup.cannonOrderAAInvT`, `CannonGroup.cannonOrderAInvAT`,
  `CannonGroup.cannonOrderTAAInv`, `CannonGroup.cannonOrderTAInvA`,
  `CannonGroup.cannonOrderATAInv`, `CannonGroup.cannonOrderAInvTA`,
  `CannonGroup.cannonSymmGen_linearOrder_cases`.
- `CannonGroup.shortlexRep_cannonA_zpow`,
  `CannonGroup.shortlexRep_cannonA_zpow_mul_cannonT_mul_cannonA_zpow`,
  `CannonGroup.shortlexRep_bottom_head`, `CannonGroup.shortlexRep_bottom_tail`.
- `CannonGroup.shortlexLanguage_cannonGenSet_eq`,
  `CannonGroup.isRegular_shortlexLanguage_cannonGenSet`,
  `CannonGroup.finite_range_shortlexCone_cannonGenSet`.

## Source correspondence

Corresponds to Section 4 (`sec_fftp_vs_slfftp.tex`, lines 44–66):
- Theorem 4.4: `CannonGroup.shortlexLanguage_cannonGenSet_eq`,
  `CannonGroup.isRegular_shortlexLanguage_cannonGenSet`, and
  `CannonGroup.finite_range_shortlexCone_cannonGenSet`.
-/

@[expose] public section

namespace Papers.arxiv_2607_14036

open scoped Computability Pointwise

namespace CannonGroup

/-! ### 1. Total Orderings on `{a, a⁻¹, t}` -/

/-- Rank assignment on `↥(cannonGenSet ∪ cannonGenSet⁻¹)` mapping `genA ↦ a`, `genAInv ↦ aInv`,
and `genT ↦ t`. -/
noncomputable def cannonSymmGenRank (a aInv t : ℕ)
    (s : ↥(cannonGenSet ∪ cannonGenSet⁻¹)) : ℕ := by
  classical exact if s = genA then a else if s = genAInv then aInv else t

@[simp] lemma cannonSymmGenRank_genA (a aInv t : ℕ) : cannonSymmGenRank a aInv t genA = a := by
  classical simp [cannonSymmGenRank]

@[simp] lemma cannonSymmGenRank_genAInv (a aInv t : ℕ) :
    cannonSymmGenRank a aInv t genAInv = aInv := by
  classical simp [cannonSymmGenRank, genA_ne_genAInv.symm]

@[simp] lemma cannonSymmGenRank_genT (a aInv t : ℕ) : cannonSymmGenRank a aInv t genT = t := by
  classical simp [cannonSymmGenRank, genA_ne_genT.symm, genAInv_ne_genT.symm]

lemma cannonSymmGenRank_injective {a aInv t : ℕ} (ha : a ≠ aInv) (hat : a ≠ t)
    (hit : aInv ≠ t) : Function.Injective (cannonSymmGenRank a aInv t) := by
  intro s₁ s₂ h
  rcases cannonSymmGen_cases s₁ with rfl | rfl | rfl <;>
    rcases cannonSymmGen_cases s₂ with rfl | rfl | rfl <;>
    simp only [cannonSymmGenRank_genA, cannonSymmGenRank_genAInv, cannonSymmGenRank_genT] at h
  all_goals first | rfl | exact absurd h ha | exact absurd h ha.symm |
    exact absurd h hat | exact absurd h hat.symm |
    exact absurd h hit | exact absurd h hit.symm

/-- Linear order on `↥(cannonGenSet ∪ cannonGenSet⁻¹)` induced by three distinct ranks
`(a, aInv, t)`. -/
noncomputable abbrev cannonLinearOrder (a aInv t : ℕ) (ha : a ≠ aInv) (hat : a ≠ t)
    (hit : aInv ≠ t) : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹) :=
  LinearOrder.lift' (cannonSymmGenRank a aInv t) (cannonSymmGenRank_injective ha hat hit)

lemma cannonLinearOrder_lt_iff {a aInv t : ℕ} (ha : a ≠ aInv) (hat : a ≠ t) (hit : aInv ≠ t)
    {s₁ s₂ : ↥(cannonGenSet ∪ cannonGenSet⁻¹)} :
    (cannonLinearOrder a aInv t ha hat hit).lt s₁ s₂ ↔
      cannonSymmGenRank a aInv t s₁ < cannonSymmGenRank a aInv t s₂ :=
  Iff.rfl

/-- Total ordering $a < a^{-1} < t$ on `{a, a⁻¹, t}`. -/
noncomputable abbrev cannonOrderAAInvT : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹) :=
  cannonLinearOrder 0 1 2 (by decide) (by decide) (by decide)

/-- Total ordering $a^{-1} < a < t$ on `{a, a⁻¹, t}`. -/
noncomputable abbrev cannonOrderAInvAT : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹) :=
  cannonLinearOrder 1 0 2 (by decide) (by decide) (by decide)

/-- Total ordering $t < a < a^{-1}$ on `{a, a⁻¹, t}`. -/
noncomputable abbrev cannonOrderTAAInv : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹) :=
  cannonLinearOrder 1 2 0 (by decide) (by decide) (by decide)

/-- Total ordering $t < a^{-1} < a$ on `{a, a⁻¹, t}`. -/
noncomputable abbrev cannonOrderTAInvA : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹) :=
  cannonLinearOrder 2 1 0 (by decide) (by decide) (by decide)

/-- Total ordering $a < t < a^{-1}$ on `{a, a⁻¹, t}`. -/
noncomputable abbrev cannonOrderATAInv : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹) :=
  cannonLinearOrder 0 2 1 (by decide) (by decide) (by decide)

/-- Total ordering $a^{-1} < t < a$ on `{a, a⁻¹, t}`. -/
noncomputable abbrev cannonOrderAInvTA : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹) :=
  cannonLinearOrder 2 0 1 (by decide) (by decide) (by decide)

/-- Strict chain $a < a^{-1} < t$ for `cannonOrderAAInvT`. -/
theorem cannonOrderAAInvT_lt :
    cannonOrderAAInvT.lt genA genAInv ∧ cannonOrderAAInvT.lt genAInv genT := by
  simp [cannonLinearOrder_lt_iff]

/-- Strict chain $a^{-1} < a < t$ for `cannonOrderAInvAT`. -/
theorem cannonOrderAInvAT_lt :
    cannonOrderAInvAT.lt genAInv genA ∧ cannonOrderAInvAT.lt genA genT := by
  simp [cannonLinearOrder_lt_iff]

/-- Strict chain $t < a < a^{-1}$ for `cannonOrderTAAInv`. -/
theorem cannonOrderTAAInv_lt :
    cannonOrderTAAInv.lt genT genA ∧ cannonOrderTAAInv.lt genA genAInv := by
  simp [cannonLinearOrder_lt_iff]

/-- Strict chain $t < a^{-1} < a$ for `cannonOrderTAInvA`. -/
theorem cannonOrderTAInvA_lt :
    cannonOrderTAInvA.lt genT genAInv ∧ cannonOrderTAInvA.lt genAInv genA := by
  simp [cannonLinearOrder_lt_iff]

/-- Strict chain $a < t < a^{-1}$ for `cannonOrderATAInv`. -/
theorem cannonOrderATAInv_lt :
    cannonOrderATAInv.lt genA genT ∧ cannonOrderATAInv.lt genT genAInv := by
  simp [cannonLinearOrder_lt_iff]

/-- Strict chain $a^{-1} < t < a$ for `cannonOrderAInvTA`. -/
theorem cannonOrderAInvTA_lt :
    cannonOrderAInvTA.lt genAInv genT ∧ cannonOrderAInvTA.lt genT genA := by
  simp [cannonLinearOrder_lt_iff]

/-- Exhaustive trichotomy of any `LinearOrder` on `↥(cannonGenSet ∪ cannonGenSet⁻¹)` into the six
total orderings on `{a, a⁻¹, t}`. -/
theorem cannonSymmGen_linearOrder_cases (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    (ord.lt genA genAInv ∧ ord.lt genAInv genT) ∨
      (ord.lt genAInv genA ∧ ord.lt genA genT) ∨
      (ord.lt genT genA ∧ ord.lt genA genAInv) ∨
      (ord.lt genT genAInv ∧ ord.lt genAInv genA) ∨
      (ord.lt genA genT ∧ ord.lt genT genAInv) ∨
      (ord.lt genAInv genT ∧ ord.lt genT genA) := by
  let instOrd := ord
  rcases lt_trichotomy genA genT with hAT | hAT | hTA
  · rcases lt_trichotomy genAInv genT with hIT | hIT | hTI
    · rcases lt_trichotomy genA genAInv with hAI | hAI | hIA
      · exact Or.inl ⟨hAI, hIT⟩
      · exact absurd hAI genA_ne_genAInv
      · exact Or.inr (Or.inl ⟨hIA, hAT⟩)
    · exact absurd hIT genAInv_ne_genT
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hAT, hTI⟩))))
  · exact absurd hAT genA_ne_genT
  · rcases lt_trichotomy genAInv genT with hIT | hIT | hTI
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hIT, hTA⟩))))
    · exact absurd hIT genAInv_ne_genT
    · rcases lt_trichotomy genA genAInv with hAI | hAI | hIA
      · exact Or.inr (Or.inr (Or.inl ⟨hTA, hAI⟩))
      · exact absurd hAI genA_ne_genAInv
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hTI, hIA⟩)))

/-! ### 2. Shortlex Representatives on `CannonGroup` under Any Ordering -/

private lemma lt_of_lex_cons_ne {α : Type*} {r : α → α → Prop} {a b : α} {as bs : List α}
    (hne : a ≠ b) (h : List.Lex r (a :: as) (b :: bs)) : r a b := by
  cases h with
  | rel hab => exact hab
  | cons _ => exact (hne rfl).elim

private lemma false_of_lex_append_cons_ne {α : Type*} [LinearOrder α] {p : List α} {a b : α}
    {as bs : List α} (hne : a ≠ b) (hnot : ¬ a < b)
    (h : List.Lex (· < ·) (p ++ a :: as) (p ++ b :: bs)) : False :=
  hnot (lt_of_lex_cons_ne hne ((list_lex_append_left_iff p (a :: as) (b :: bs)).mp h))

/-- Every bottom-layer element $(x, 0, -)$ has unique shortlex representative `genAPow x` under
any ordering on `{a, a⁻¹, t}`. -/
theorem shortlexRep_cannonA_zpow (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹)) (x : ℤ) :
    @shortlexRep _ _ cannonGenSet ord (cannonA ^ x) = genAPow x := by
  let instOrd := ord
  have hmem : genAPow x ∈ shortlexLanguage cannonGenSet := by
    refine mem_shortlexLanguage_of_unique_geodesic ?_ ?_
    · rw [wordEval_genAPow, wordLength_cannonGenSet_eq]; simp
    · intro w' hw'_eval hw'_len
      rw [wordEval_genAPow] at hw'_eval
      have hw'_eq := eq_genAPow_of_geodesic_bottom_y_zero (w := w')
        (by simp [hw'_eval]) (by simp [hw'_eval])
        (by rw [hw'_len, length_genAPow, hw'_eval, wordLength_cannonGenSet_eq]; simp)
      simpa [hw'_eval] using hw'_eq
  simpa [wordEval_genAPow] using mem_shortlexLanguage_iff.mp hmem

/-- Every top-layer element $(x, y, +)$ has unique shortlex representative
`genAPow x ++ [genT] ++ genAPow y` under any ordering on `{a, a⁻¹, t}`. -/
theorem shortlexRep_cannonA_zpow_mul_cannonT_mul_cannonA_zpow
    (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹)) (x y : ℤ) :
    @shortlexRep _ _ cannonGenSet ord (cannonA ^ x * cannonT * cannonA ^ y) =
      genAPow x ++ [genT] ++ genAPow y := by
  let instOrd := ord
  have hev : wordEval (genAPow x ++ [genT] ++ genAPow y) =
      cannonA ^ x * cannonT * cannonA ^ y := by
    rw [wordEval_append, wordEval_append, wordEval_genAPow, wordEval_singleton, val_genT,
      wordEval_genAPow]
  have hwl : Group.wordLength cannonGenSet (cannonA ^ x * cannonT * cannonA ^ y) =
      x.natAbs + y.natAbs + 1 := by
    rw [wordLength_cannonGenSet_eq]; simp
  have hmem : genAPow x ++ [genT] ++ genAPow y ∈ shortlexLanguage cannonGenSet := by
    refine mem_shortlexLanguage_of_unique_geodesic ?_ ?_
    · rw [hev, hwl]; simp; omega
    · intro w' hw'_eval hw'_len
      rw [hev] at hw'_eval
      have hw'_eq := eq_genAPow_append_genT_of_geodesic_top (w := w')
        (by simp [hw'_eval]) (by rw [hw'_len, hw'_eval, hwl]; simp; omega)
      simpa [hw'_eval] using hw'_eq
  have hm := mem_shortlexLanguage_iff.mp hmem
  rwa [hev] at hm

private lemma bottom_shortlex_geodesic_decomp
    (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹)) {x y : ℤ} (hy : y ≠ 0)
    {u w' : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hu_len : u.length = x.natAbs + y.natAbs + 2)
    (hw'_eval : wordEval w' = cannonA ^ x * cannonT * cannonA ^ y * cannonT)
    (hlt : @List.Shortlex _ (fun a b ↦ ord.lt a b) w' u) :
    ∃ x₁ x₂ : ℤ, x₁ + x₂ = x ∧ 0 ≤ x₁ * x₂ ∧
      w' = genAPow x₁ ++ [genT] ++ genAPow y ++ [genT] ++ genAPow x₂ ∧
      @List.Lex _ (fun a b ↦ ord.lt a b) w' u := by
  let instOrd := ord
  have hwl : Group.wordLength cannonGenSet (cannonA ^ x * cannonT * cannonA ^ y * cannonT) =
      x.natAbs + y.natAbs + 2 := by
    rw [wordLength_cannonGenSet_eq]; simp [ite_eq_right hy]
  have hle_len := wordLength_le_length_wordEval w'
  rw [hw'_eval, hwl, ← hu_len] at hle_len
  rcases List.shortlex_def.mp hlt with hlt_len | ⟨hw'_len, hlex⟩
  · omega
  · have hw'_geo : w'.length = Group.wordLength cannonGenSet (wordEval w') := by
      rw [hw'_len, hu_len, hw'_eval, hwl]
    obtain ⟨x₁, x₂, hx, hmul, hw'_eq⟩ := exists_genAPow_of_geodesic_bottom_y_ne_zero
      (by simp [hw'_eval]) (by simp [hw'_eval, hy]) hw'_geo
    have hcy : cannonY (wordEval w') = y := by simp [hw'_eval]
    have hcx : cannonX (wordEval w') = x := by simp [hw'_eval]
    rw [hcy] at hw'_eq
    rw [hcx] at hx
    exact ⟨x₁, x₂, hx, hmul, hw'_eq, hlex⟩

private lemma genAPow_split_of_mul_nonneg {x x₁ x₂ : ℤ} (hx : x₁ + x₂ = x) (hmul : 0 ≤ x₁ * x₂)
    (hne : x₁ ≠ x) :
    (0 < x ∧ genAPow x =
      genAPow x₁ ++ genA :: List.replicate (x.natAbs - x₁.natAbs - 1) genA) ∨
      (x < 0 ∧ genAPow x =
        genAPow x₁ ++ genAInv :: List.replicate (x.natAbs - x₁.natAbs - 1) genAInv) := by
  rcases sign_of_mul_nonneg hmul with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hpos : 0 < x := by omega
    refine Or.inl ⟨hpos, ?_⟩
    rw [genAPow_def, genAPow_def]; split_ifs <;> try omega
    rw [← List.replicate_succ, ← List.replicate_add]
    congr 1; omega
  · have hneg : x < 0 := by omega
    refine Or.inr ⟨hneg, ?_⟩
    rcases eq_or_lt_of_le h₁ with rfl | h₁neg
    · rw [genAPow_zero, List.nil_append, genAPow_def]; split_ifs <;> try omega
      rw [← List.replicate_succ]; congr 1; omega
    · rw [genAPow_def, genAPow_def]; split_ifs <;> try omega
      rw [← List.replicate_succ, ← List.replicate_add]
      congr 1; omega

/-- Head-first canonical shortlex representative on the bottom layer with $y \neq 0$: whenever
$x > 0 \implies a < t$ and $x < 0 \implies a^{-1} < t$,
$\mathrm{SL}(a^x t a^y t) = a^x t a^y t$. -/
theorem shortlexRep_bottom_head (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹)) {x y : ℤ}
    (hy : y ≠ 0) (hxA : 0 < x → ord.lt genA genT) (hxI : x < 0 → ord.lt genAInv genT) :
    @shortlexRep _ _ cannonGenSet ord (cannonA ^ x * cannonT * cannonA ^ y * cannonT) =
      genAPow x ++ [genT] ++ genAPow y ++ [genT] := by
  let instOrd := ord
  let u := genAPow x ++ [genT] ++ genAPow y ++ [genT]
  have hu_eval : wordEval u = cannonA ^ x * cannonT * cannonA ^ y * cannonT := by
    simp only [u, wordEval_append, wordEval_genAPow, wordEval_singleton, val_genT]
  refine shortlexRep_eq_of_isShortlexMinRep ⟨hu_eval, fun w' hw'_eval hlt ↦ ?_⟩
  obtain ⟨x₁, x₂, hx, hmul, hw'_eq, hlex⟩ :=
    bottom_shortlex_geodesic_decomp ord hy (by simp [Nat.add_assoc]) hw'_eval hlt
  by_cases hxeq : x₁ = x
  · have hx₂ : x₂ = 0 := by omega
    rw [hxeq, hx₂, genAPow_zero, List.append_nil] at hw'_eq
    rw [hw'_eq] at hlex; exact irrefl_of (List.Lex (· < ·)) u hlex
  · have hw'_rw : w' = genAPow x₁ ++ (genT :: (genAPow y ++ [genT] ++ genAPow x₂)) := by
      simp [hw'_eq, List.append_assoc]
    rcases genAPow_split_of_mul_nonneg hx hmul hxeq with ⟨hpos, hsplit⟩ | ⟨hneg, hsplit⟩
    · have hu_rw : genAPow x ++ [genT] ++ genAPow y ++ [genT] = genAPow x₁ ++
          (genA :: (List.replicate (x.natAbs - x₁.natAbs - 1) genA ++
            [genT] ++ genAPow y ++ [genT])) := by
        simp [hsplit, List.append_assoc]
      rw [hw'_rw, hu_rw] at hlex
      exact false_of_lex_append_cons_ne genA_ne_genT.symm (hxA hpos).asymm hlex
    · have hu_rw : genAPow x ++ [genT] ++ genAPow y ++ [genT] = genAPow x₁ ++
          (genAInv :: (List.replicate (x.natAbs - x₁.natAbs - 1) genAInv ++
            [genT] ++ genAPow y ++ [genT])) := by
        simp [hsplit, List.append_assoc]
      rw [hw'_rw, hu_rw] at hlex
      exact false_of_lex_append_cons_ne genAInv_ne_genT.symm (hxI hneg).asymm hlex

private lemma wordEval_tailBottom (x y : ℤ) :
    wordEval ([genT] ++ genAPow y ++ [genT] ++ genAPow x) =
      cannonA ^ x * cannonT * cannonA ^ y * cannonT :=
  ext_cannonCoords (by simp) (by simp) (by simp)

/-- Tail-first canonical shortlex representative on the bottom layer with $y \neq 0$: whenever
$x > 0 \implies t < a$ and $x < 0 \implies t < a^{-1}$,
$\mathrm{SL}(a^x t a^y t) = t a^y t a^x$. -/
theorem shortlexRep_bottom_tail (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹)) {x y : ℤ}
    (hy : y ≠ 0) (hxA : 0 < x → ord.lt genT genA) (hxI : x < 0 → ord.lt genT genAInv) :
    @shortlexRep _ _ cannonGenSet ord (cannonA ^ x * cannonT * cannonA ^ y * cannonT) =
      [genT] ++ genAPow y ++ [genT] ++ genAPow x := by
  let instOrd := ord
  let u := [genT] ++ genAPow y ++ [genT] ++ genAPow x
  have hu_eval : wordEval u = cannonA ^ x * cannonT * cannonA ^ y * cannonT :=
    wordEval_tailBottom x y
  refine shortlexRep_eq_of_isShortlexMinRep ⟨hu_eval, fun w' hw'_eval hlt ↦ ?_⟩
  obtain ⟨x₁, x₂, hx, hmul, hw'_eq, hlex⟩ :=
    bottom_shortlex_geodesic_decomp ord hy (by simp; omega) hw'_eval hlt
  by_cases hx₁0 : x₁ = 0
  · have hx₂ : x₂ = x := by omega
    rw [hx₁0, hx₂, genAPow_zero, List.nil_append] at hw'_eq
    rw [hw'_eq] at hlex; exact irrefl_of (List.Lex (· < ·)) u hlex
  · have hu_rw : [genT] ++ genAPow y ++ [genT] ++ genAPow x =
        [] ++ genT :: (genAPow y ++ [genT] ++ genAPow x) := by simp
    rcases sign_of_mul_nonneg hmul with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hpos₁ : 0 < x₁ := by omega
      have hpos : 0 < x := by omega
      have hw'_rw : w' = [] ++ genA :: (List.replicate (x₁.natAbs - 1) genA ++
          [genT] ++ genAPow y ++ [genT] ++ genAPow x₂) := by
        have hg : genAPow x₁ = genA :: List.replicate (x₁.natAbs - 1) genA := by
          rw [genAPow_def]; split_ifs
          rw [← List.replicate_succ]; congr 1; omega
        simp [hw'_eq, hg, List.append_assoc]
      rw [hw'_rw, hu_rw] at hlex
      exact false_of_lex_append_cons_ne genA_ne_genT (hxA hpos).asymm hlex
    · have hneg₁ : x₁ < 0 := by omega
      have hneg : x < 0 := by omega
      have hw'_rw : w' = [] ++ genAInv :: (List.replicate (x₁.natAbs - 1) genAInv ++
          [genT] ++ genAPow y ++ [genT] ++ genAPow x₂) := by
        have hg : genAPow x₁ = genAInv :: List.replicate (x₁.natAbs - 1) genAInv := by
          rw [genAPow_def]; split_ifs
          · omega
          · rw [← List.replicate_succ]; congr 1; omega
        simp [hw'_eq, hg, List.append_assoc]
      rw [hw'_rw, hu_rw] at hlex
      exact false_of_lex_append_cons_ne genAInv_ne_genT (hxI hneg).asymm hlex

/-! ### 3. Regularity of $\mathrm{SL}_G$ and Finitely Many $\mathrm{SL}$-Cones -/

/-- Head-first bottom-layer regular language `{u ++ [genT] ++ genAPow y ++ [genT] | u ∈ L, y ≠ 0}`.
-/
def headBottomLang (L : Language ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    Language ↥(cannonGenSet ∪ cannonGenSet⁻¹) :=
  L * {[genT]} * nonZeroAPowLang * {[genT]}

/-- Tail-first bottom-layer regular language `{[genT] ++ genAPow y ++ [genT] ++ u | u ∈ L, y ≠ 0}`.
-/
def tailBottomLang (L : Language ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    Language ↥(cannonGenSet ∪ cannonGenSet⁻¹) :=
  {[genT]} * nonZeroAPowLang * {[genT]} * L

lemma mem_headBottomLang_iff {L : Language ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)} :
    w ∈ headBottomLang L ↔
      ∃ u ∈ L, ∃ y : ℤ, y ≠ 0 ∧ w = u ++ [genT] ++ genAPow y ++ [genT] := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · simp only [headBottomLang, Language.mem_mul, mem_nonZeroAPowLang_iff] at hw
    obtain ⟨_, ⟨_, ⟨u, hu, _, rfl, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, _, rfl, rfl⟩ := hw
    exact ⟨u, hu, y, hy, rfl⟩
  · rintro ⟨u, hu, y, hy, rfl⟩
    have ht : ([genT] : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)) ∈ ({[genT]} : Language _) := rfl
    exact Language.append_mem_mul (Language.append_mem_mul (Language.append_mem_mul hu ht)
      (mem_nonZeroAPowLang_iff.mpr ⟨y, hy, rfl⟩)) ht

lemma mem_tailBottomLang_iff {L : Language ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)} :
    w ∈ tailBottomLang L ↔
      ∃ u ∈ L, ∃ y : ℤ, y ≠ 0 ∧ w = [genT] ++ genAPow y ++ [genT] ++ u := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · simp only [tailBottomLang, Language.mem_mul, mem_nonZeroAPowLang_iff] at hw
    obtain ⟨_, ⟨_, ⟨_, rfl, _, ⟨y, hy, rfl⟩, rfl⟩, _, rfl, rfl⟩, u, hu, rfl⟩ := hw
    exact ⟨u, hu, y, hy, rfl⟩
  · rintro ⟨u, hu, y, hy, rfl⟩
    have ht : ([genT] : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)) ∈ ({[genT]} : Language _) := rfl
    exact Language.append_mem_mul (Language.append_mem_mul (Language.append_mem_mul ht
      (mem_nonZeroAPowLang_iff.mpr ⟨y, hy, rfl⟩)) ht) hu

lemma isRegular_headBottomLang {L : Language ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hL : L.IsRegular) : (headBottomLang L).IsRegular :=
  isRegular_mul (isRegular_mul (isRegular_mul hL (isRegular_singleton_char genT))
    isRegular_nonZeroAPowLang) (isRegular_singleton_char genT)

lemma isRegular_tailBottomLang {L : Language ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hL : L.IsRegular) : (tailBottomLang L).IsRegular :=
  isRegular_mul (isRegular_mul (isRegular_mul (isRegular_singleton_char genT)
    isRegular_nonZeroAPowLang) (isRegular_singleton_char genT)) hL

/-- Explicit regular decomposition of `shortlexLanguage cannonGenSet` for an arbitrary linear order
on `{a, a⁻¹, t}`. -/
theorem shortlexLanguage_cannonGenSet_eq (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    @shortlexLanguage _ _ cannonGenSet ord =
      anyAPowLang + anyAPowLang * {[genT]} * anyAPowLang +
        (if ord.lt genA genT then headBottomLang posAPowLang else tailBottomLang posAPowLang) +
        (if ord.lt genAInv genT then headBottomLang negAPowLang
          else tailBottomLang negAPowLang) := by
  let instOrd := ord
  ext w
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have hw_geo : w ∈ cannonGeodesicLanguage :=
      mem_cannonGeodesicLanguage.mpr
        (length_eq_wordLength_of_mem_shortlexLanguage cannonGenSet_finite closure_cannonGenSet hw)
    rcases mem_cannonGeodesicLanguage_iff.mp hw_geo with
      ⟨x, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x₁, y, x₂, hmul, hy, hw_eq⟩
    · exact Or.inl (Or.inl (Or.inl (mem_anyAPowLang_iff.mpr ⟨x, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr (Language.append_mem_mul (Language.append_mem_mul
        (mem_anyAPowLang_iff.mpr ⟨x, rfl⟩) rfl) (mem_anyAPowLang_iff.mpr ⟨y, rfl⟩))))
    · have hrep : w = shortlexRep cannonGenSet
          (cannonA ^ (x₁ + x₂) * cannonT * cannonA ^ y * cannonT) := by
        have hw_eval : wordEval w = cannonA ^ (x₁ + x₂) * cannonT * cannonA ^ y * cannonT := by
          rw [hw_eq]; apply ext_cannonCoords <;> simp
        rw [← hw_eval]; exact (mem_shortlexLanguage_iff.mp hw).symm
      rcases sign_of_mul_nonneg hmul with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have hx_nn : 0 ≤ x₁ + x₂ := add_nonneg h₁ h₂
        refine Or.inl (Or.inr ?_)
        split_ifs with hAT
        · rw [shortlexRep_bottom_head ord hy (fun _ ↦ hAT) (fun h ↦ by omega)] at hrep
          rw [hrep]
          exact mem_headBottomLang_iff.mpr ⟨genAPow (x₁ + x₂),
            genAPow_mem_posAPowLang hx_nn, y, hy, rfl⟩
        · have hTA : ord.lt genT genA := lt_of_le_of_ne (not_lt.mp hAT) genA_ne_genT.symm
          rw [shortlexRep_bottom_tail ord hy (fun _ ↦ hTA) (fun h ↦ by omega)] at hrep
          rw [hrep]
          exact mem_tailBottomLang_iff.mpr ⟨genAPow (x₁ + x₂),
            genAPow_mem_posAPowLang hx_nn, y, hy, rfl⟩
      · have hx_np : x₁ + x₂ ≤ 0 := add_nonpos h₁ h₂
        refine Or.inr ?_
        split_ifs with hIT
        · rw [shortlexRep_bottom_head ord hy (fun h ↦ by omega) (fun _ ↦ hIT)] at hrep
          rw [hrep]
          exact mem_headBottomLang_iff.mpr ⟨genAPow (x₁ + x₂),
            genAPow_mem_negAPowLang hx_np, y, hy, rfl⟩
        · have hTI : ord.lt genT genAInv := lt_of_le_of_ne (not_lt.mp hIT) genAInv_ne_genT.symm
          rw [shortlexRep_bottom_tail ord hy (fun h ↦ by omega) (fun _ ↦ hTI)] at hrep
          rw [hrep]
          exact mem_tailBottomLang_iff.mpr ⟨genAPow (x₁ + x₂),
            genAPow_mem_negAPowLang hx_np, y, hy, rfl⟩
  · rw [Language.mem_add, Language.mem_add, Language.mem_add] at hw
    rcases hw with ((hw₁ | hw₂) | hw₃) | hw₄
    · obtain ⟨x, rfl⟩ := mem_anyAPowLang_iff.mp hw₁
      rw [mem_shortlexLanguage_iff, wordEval_genAPow, shortlexRep_cannonA_zpow]
    · simp only [Language.mem_mul, mem_anyAPowLang_iff] at hw₂
      rcases hw₂ with ⟨_, ⟨_, ⟨x, rfl⟩, _, rfl, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
      rw [mem_shortlexLanguage_iff, wordEval_append, wordEval_append, wordEval_genAPow,
        wordEval_singleton, val_genT, wordEval_genAPow]
      exact shortlexRep_cannonA_zpow_mul_cannonT_mul_cannonA_zpow ord x y
    · split_ifs at hw₃ with hAT
      · obtain ⟨u, hu, y, hy, rfl⟩ := mem_headBottomLang_iff.mp hw₃
        obtain ⟨n, rfl⟩ := mem_posAPowLang_iff.mp hu
        rw [mem_shortlexLanguage_iff, wordEval_append, wordEval_append, wordEval_append,
          wordEval_genAPow, wordEval_singleton, val_genT, wordEval_genAPow]
        exact shortlexRep_bottom_head ord hy (fun _ ↦ hAT) (fun h ↦ by omega)
      · have hTA : ord.lt genT genA := lt_of_le_of_ne (not_lt.mp hAT) genA_ne_genT.symm
        obtain ⟨u, hu, y, hy, rfl⟩ := mem_tailBottomLang_iff.mp hw₃
        obtain ⟨n, rfl⟩ := mem_posAPowLang_iff.mp hu
        rw [mem_shortlexLanguage_iff, wordEval_tailBottom]
        exact shortlexRep_bottom_tail ord hy (fun _ ↦ hTA) (fun h ↦ by omega)
    · split_ifs at hw₄ with hIT
      · obtain ⟨u, hu, y, hy, rfl⟩ := mem_headBottomLang_iff.mp hw₄
        obtain ⟨n, rfl⟩ := mem_negAPowLang_iff.mp hu
        rw [mem_shortlexLanguage_iff, wordEval_append, wordEval_append, wordEval_append,
          wordEval_genAPow, wordEval_singleton, val_genT, wordEval_genAPow]
        exact shortlexRep_bottom_head ord hy (fun h ↦ by omega) (fun _ ↦ hIT)
      · have hTI : ord.lt genT genAInv := lt_of_le_of_ne (not_lt.mp hIT) genAInv_ne_genT.symm
        obtain ⟨u, hu, y, hy, rfl⟩ := mem_tailBottomLang_iff.mp hw₄
        obtain ⟨n, rfl⟩ := mem_negAPowLang_iff.mp hu
        rw [mem_shortlexLanguage_iff, wordEval_tailBottom]
        exact shortlexRep_bottom_tail ord hy (fun h ↦ by omega) (fun _ ↦ hTI)

/-- For every linear order on `{a, a⁻¹, t}`, the shortlex language `shortlexLanguage cannonGenSet`
of Cannon's group is regular. -/
theorem isRegular_shortlexLanguage_cannonGenSet
    (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    (@shortlexLanguage _ _ cannonGenSet ord).IsRegular := by
  rw [shortlexLanguage_cannonGenSet_eq ord]
  have ht := isRegular_singleton_char genT
  refine ((isRegular_anyAPowLang.add
    (isRegular_mul (isRegular_mul isRegular_anyAPowLang ht) isRegular_anyAPowLang)).add ?_).add ?_
  · split_ifs
    · exact isRegular_headBottomLang isRegular_posAPowLang
    · exact isRegular_tailBottomLang isRegular_posAPowLang
  · split_ifs
    · exact isRegular_headBottomLang isRegular_negAPowLang
    · exact isRegular_tailBottomLang isRegular_negAPowLang

/-- For every linear order on `{a, a⁻¹, t}`, Cannon's group has finitely many shortlex cones. -/
theorem finite_range_shortlexCone_cannonGenSet
    (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    (Set.range (@shortlexCone _ _ cannonGenSet ord)).Finite := by
  let instOrd := ord
  exact (finite_range_shortlexCone_iff_isRegular cannonGenSet_finite closure_cannonGenSet).mpr
    (isRegular_shortlexLanguage_cannonGenSet ord)

end CannonGroup

end Papers.arxiv_2607_14036

end
