module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, "List and total colorings
   of multiset permutation graphs", arXiv:2602.09965, https://arxiv.org/abs/2602.09965. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09965.MultisetPerm

/-!
# Block Stabilizer and Multinomial Counting Identities for Multiset Permutations

Formalizes the block-stabilizer subgroup of `canonicalWord k ℓ hℓ`, its group isomorphism with
`Fin k → Equiv.Perm (Fin ℓ)`, the transitive position-permutation orbit-stabilizer formula
$|V_k^\ell| = (k\ell)! / (\ell!)^k$, and the exact subset cardinalities $|S_i^k| = |V_k^\ell| / k$
and $|\Sigma_i^k| = |V_k^2| / (2k - 1)$ from Sections 3, 7, and 8 of Italo J. Dejter, *"List and
total colorings of multiset permutation graphs"* (`arXiv:2602.09965`, `te021026.tex`).

## Main declarations

- `MultisetPerm.blockStabilizer`, `MultisetPerm.blockStabilizerMulEquiv`,
  `MultisetPerm.card_blockStabilizer`: stabilizer subgroup of $0^\ell 1^\ell \cdots (k - 1)^\ell$
  and its cardinality $(\ell!)^k$.
- `MultisetPerm.surjective_canonicalWord_permAct`,
  `MultisetPerm.card_multisetPerm_mul_factorial`, `MultisetPerm.card_multisetPerm`,
  `MultisetPerm.card_multisetPerm_two`: orbit-stabilizer multinomial cardinality formulas.
- `MultisetPerm.firstEntrySetEquiv`, `MultisetPerm.mul_card_firstEntrySet`,
  `MultisetPerm.card_firstEntrySet`, `MultisetPerm.sigmaSetEquiv`,
  `MultisetPerm.mul_card_sigmaSet`, `MultisetPerm.card_sigmaSet`: exact cardinalities of $S_i^k$
  and $\Sigma_i^k$.
- `MultisetPerm.card_multisetPerm_three_two`, `MultisetPerm.card_firstEntrySet_three_two`,
  `MultisetPerm.card_multisetPerm_two_two`, `MultisetPerm.card_sigmaSet_two_two`: concrete
  cardinality witnesses from Sections 3 and 7.

## Source correspondence

Corresponds to `te021026.tex` (`arXiv:2602.09965`):
- Section 3 (`\label{Galphak}`, lines 186–198): `MultisetPerm.mul_card_firstEntrySet`,
  `MultisetPerm.card_firstEntrySet`, `MultisetPerm.card_multisetPerm_three_two`,
  `MultisetPerm.card_firstEntrySet_three_two`.
- Section 7 (`\label{s3}`, lines 332, 364): `MultisetPerm.card_multisetPerm_two`,
  `MultisetPerm.mul_card_sigmaSet`, `MultisetPerm.card_sigmaSet`,
  `MultisetPerm.card_sigmaSet_two_two`.
- Section 8 (`\label{Cs}`, lines 429–440): `MultisetPerm.blockStabilizer`,
  `MultisetPerm.blockStabilizerMulEquiv`, `MultisetPerm.card_blockStabilizer`,
  `MultisetPerm.surjective_canonicalWord_permAct`, `MultisetPerm.card_multisetPerm_mul_factorial`,
  `MultisetPerm.card_multisetPerm`, `MultisetPerm.card_multisetPerm_two_two`.

-/

@[expose] public section

namespace Papers.arxiv_2602_09965

namespace MultisetPerm

/-! ### 1. Block stabilizer and orbit-stabilizer multinomial formula -/

/-- The subgroup of `Equiv.Perm (Fin (k * ℓ))` stabilizing `canonicalWord k ℓ hℓ` under
`MultisetPerm.permAct`, isomorphic to `(Fin k → Equiv.Perm (Fin ℓ))`. -/
def blockStabilizer (k ℓ : ℕ) (hℓ : 0 < ℓ) : Subgroup (Equiv.Perm (Fin (k * ℓ))) where
  carrier := {σ | (canonicalWord k ℓ hℓ).permAct σ = canonicalWord k ℓ hℓ}
  mul_mem' {σ₁ σ₂} h₁ h₂ := by
    simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    rw [permAct_mul, h₁, h₂]
  one_mem' := permAct_one _
  inv_mem' {σ} h := by
    simp only [Set.mem_ofPred_eq] at h ⊢
    calc
      (canonicalWord k ℓ hℓ).permAct σ⁻¹ = ((canonicalWord k ℓ hℓ).permAct σ).permAct σ⁻¹ := by
        rw [h]
      _ = (canonicalWord k ℓ hℓ).permAct (σ * σ⁻¹) := (permAct_mul _ _ _).symm
      _ = canonicalWord k ℓ hℓ := by simp

@[simp]
theorem mem_blockStabilizer_iff {k ℓ : ℕ} (hℓ : 0 < ℓ) (σ : Equiv.Perm (Fin (k * ℓ))) :
    σ ∈ blockStabilizer k ℓ hℓ ↔ (canonicalWord k ℓ hℓ).permAct σ = canonicalWord k ℓ hℓ :=
  Iff.rfl

/-- Decidable membership in `blockStabilizer k ℓ hℓ`. -/
instance instDecidablePredMemBlockStabilizer (k ℓ : ℕ) (hℓ : 0 < ℓ) :
    DecidablePred (· ∈ blockStabilizer k ℓ hℓ) :=
  fun σ ↦ decidable_of_iff ((canonicalWord k ℓ hℓ).permAct σ = canonicalWord k ℓ hℓ)
    (mem_blockStabilizer_iff hℓ σ).symm

private theorem blockStabilizer_finProdFinEquiv_fst {k ℓ : ℕ} (hℓ : 0 < ℓ)
    {σ : Equiv.Perm (Fin (k * ℓ))} (hσ : σ ∈ blockStabilizer k ℓ hℓ) (i : Fin k) (r : Fin ℓ) :
    (finProdFinEquiv.symm (σ (finProdFinEquiv (i, r)))).1 = i := by
  have hword : canonicalWord k ℓ hℓ (σ (finProdFinEquiv (i, r))) =
      canonicalWord k ℓ hℓ (finProdFinEquiv (i, r)) :=
    congrArg (fun v : MultisetPerm k ℓ ↦ v (finProdFinEquiv (i, r)))
      ((mem_blockStabilizer_iff hℓ σ).mp hσ)
  rw [canonicalWord_finProdFinEquiv, canonicalWord_apply] at hword
  refine Fin.ext ?_
  simpa [finProdFinEquiv_symm_apply, Fin.divNat] using congrArg Fin.val hword

private theorem blockStabilizer_finProdFinEquiv_pair {k ℓ : ℕ} (hℓ : 0 < ℓ)
    {σ : Equiv.Perm (Fin (k * ℓ))} (hσ : σ ∈ blockStabilizer k ℓ hℓ) (i : Fin k) (r : Fin ℓ) :
    finProdFinEquiv (i, (finProdFinEquiv.symm (σ (finProdFinEquiv (i, r)))).2) =
      σ (finProdFinEquiv (i, r)) := by
  have hfst := blockStabilizer_finProdFinEquiv_fst hℓ hσ i r
  have hpair :
      (i, (finProdFinEquiv.symm (σ (finProdFinEquiv (i, r)))).2) =
        finProdFinEquiv.symm (σ (finProdFinEquiv (i, r))) :=
    Prod.ext hfst.symm rfl
  rw [hpair, finProdFinEquiv.apply_symm_apply]

/-- Group isomorphism between `blockStabilizer k ℓ hℓ` and the `k`-fold product
`Fin k → Equiv.Perm (Fin ℓ)` of within-block permutations. -/
def blockStabilizerMulEquiv (k ℓ : ℕ) (hℓ : 0 < ℓ) :
    blockStabilizer k ℓ hℓ ≃* (Fin k → Equiv.Perm (Fin ℓ)) where
  toFun σ i :=
    { toFun := fun r ↦ (finProdFinEquiv.symm (σ.1 (finProdFinEquiv (i, r)))).2
      invFun := fun r ↦ (finProdFinEquiv.symm (σ.1⁻¹ (finProdFinEquiv (i, r)))).2
      left_inv := fun r ↦ by
        dsimp only
        rw [blockStabilizer_finProdFinEquiv_pair hℓ σ.2 i r]
        simp
      right_inv := fun r ↦ by
        have hinv : σ.1⁻¹ ∈ blockStabilizer k ℓ hℓ := (blockStabilizer k ℓ hℓ).inv_mem σ.2
        dsimp only
        rw [blockStabilizer_finProdFinEquiv_pair hℓ hinv i r]
        simp }
  invFun τ :=
    let prodPerm : Equiv.Perm (Fin k × Fin ℓ) :=
      { toFun := fun p ↦ (p.1, τ p.1 p.2)
        invFun := fun p ↦ (p.1, (τ p.1).symm p.2)
        left_inv := fun p ↦ by simp
        right_inv := fun p ↦ by simp }
    ⟨Equiv.permCongr finProdFinEquiv prodPerm, by
      rw [mem_blockStabilizer_iff]
      refine MultisetPerm.ext fun j ↦ ?_
      obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective j
      rw [permAct_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      change canonicalWord k ℓ hℓ (finProdFinEquiv (i, τ i r)) =
        canonicalWord k ℓ hℓ (finProdFinEquiv (i, r))
      rw [canonicalWord_finProdFinEquiv, canonicalWord_finProdFinEquiv]⟩
  left_inv σ := by
    refine Subtype.ext (Equiv.Perm.ext fun j ↦ ?_)
    obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk]
    exact blockStabilizer_finProdFinEquiv_pair hℓ σ.2 i r
  right_inv τ := by
    refine funext fun i ↦ Equiv.Perm.ext fun r ↦ ?_
    simp
  map_mul' σ₁ σ₂ := by
    refine funext fun i ↦ Equiv.Perm.ext fun r ↦ ?_
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Pi.mul_apply]
    rw [blockStabilizer_finProdFinEquiv_pair hℓ σ₂.2 i r]

@[simp]
theorem blockStabilizerMulEquiv_apply (k ℓ : ℕ) (hℓ : 0 < ℓ) (σ : blockStabilizer k ℓ hℓ)
    (i : Fin k) (r : Fin ℓ) :
    blockStabilizerMulEquiv k ℓ hℓ σ i r =
      (finProdFinEquiv.symm (σ.1 (finProdFinEquiv (i, r)))).2 :=
  rfl

@[simp]
theorem blockStabilizerMulEquiv_symm_apply (k ℓ : ℕ) (hℓ : 0 < ℓ)
    (τ : Fin k → Equiv.Perm (Fin ℓ)) (i : Fin k) (r : Fin ℓ) :
    ((blockStabilizerMulEquiv k ℓ hℓ).symm τ).1 (finProdFinEquiv (i, r)) =
      finProdFinEquiv (i, τ i r) := by
  simp [blockStabilizerMulEquiv]

/-- Cardinality of the block stabilizer: `Fintype.card (blockStabilizer k ℓ hℓ) = (ℓ !) ^ k`. -/
theorem card_blockStabilizer (k ℓ : ℕ) (hℓ : 0 < ℓ) :
    Fintype.card (blockStabilizer k ℓ hℓ) = (ℓ.factorial) ^ k := by
  rw [Fintype.card_congr (blockStabilizerMulEquiv k ℓ hℓ).toEquiv, Fintype.card_pi]
  simp [Fintype.card_perm]

/-- Transitivity of the position-permutation action from the canonical word: every
`v : MultisetPerm k ℓ` is of the form `(canonicalWord k ℓ hℓ).permAct σ`. -/
theorem surjective_canonicalWord_permAct (k ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∀ v : MultisetPerm k ℓ, ∃ σ : Equiv.Perm (Fin (k * ℓ)),
      (canonicalWord k ℓ hℓ).permAct σ = v := by
  intro v
  have hcard : ∀ i : Fin k, Fintype.card { j : Fin (k * ℓ) // v j = i } = ℓ := fun i ↦ by
    rw [Fintype.card_subtype]
    exact v.card_filter_eq i
  let eFiber : (Σ i : Fin k, { j : Fin (k * ℓ) // v j = i }) ≃ Fin (k * ℓ) :=
    Equiv.sigmaFiberEquiv v
  let eToProd : (Σ i : Fin k, { j : Fin (k * ℓ) // v j = i }) ≃ Fin k × Fin ℓ :=
    (Equiv.sigmaCongrRight fun i ↦ Fintype.equivFinOfCardEq (hcard i)).trans
      (Equiv.sigmaEquivProd (Fin k) (Fin ℓ))
  let σ : Equiv.Perm (Fin (k * ℓ)) := eFiber.symm.trans (eToProd.trans finProdFinEquiv)
  refine ⟨σ, ?_⟩
  refine MultisetPerm.ext fun j ↦ ?_
  have heFiber : eFiber.symm j = ⟨v j, ⟨j, rfl⟩⟩ := rfl
  simp only [permAct_apply, σ, Equiv.trans_apply, heFiber]
  dsimp only [eToProd, Equiv.sigmaCongrRight_apply, Equiv.sigmaEquivProd_apply]
  exact canonicalWord_finProdFinEquiv k ℓ hℓ (v j) _

/-- Orbit-stabilizer product identity:
`Fintype.card (MultisetPerm k ℓ) * (ℓ !) ^ k = (k * ℓ)!`. -/
theorem card_multisetPerm_mul_factorial (k ℓ : ℕ) :
    Fintype.card (MultisetPerm k ℓ) * (ℓ.factorial) ^ k = (k * ℓ).factorial := by
  cases ℓ with
  | zero =>
    have hcard : Fintype.card (MultisetPerm k 0) = 1 :=
      Fintype.card_eq_one_iff.mpr
        ⟨Classical.arbitrary _, fun v ↦ ext fun j ↦ absurd j.isLt (by omega)⟩
    rw [hcard, Nat.factorial_zero, one_pow, mul_one, mul_zero, Nat.factorial_zero]
  | succ n =>
    have hℓ : 0 < n + 1 := Nat.succ_pos n
    let H := blockStabilizer k (n + 1) hℓ
    let c := canonicalWord k (n + 1) hℓ
    let φ : Equiv.Perm (Fin (k * (n + 1))) ⧸ H → MultisetPerm k (n + 1) :=
      Quotient.lift (fun σ ↦ c.permAct σ⁻¹) fun σ₁ σ₂ hrel ↦ by
        have hmem : σ₁⁻¹ * σ₂ ∈ H := (QuotientGroup.leftRel_apply).mp hrel
        have hstab : c.permAct (σ₁⁻¹ * σ₂) = c := (mem_blockStabilizer_iff hℓ _).mp hmem
        calc
          c.permAct σ₁⁻¹ = (c.permAct (σ₁⁻¹ * σ₂)).permAct σ₂⁻¹ := by
            rw [← permAct_mul, mul_assoc, mul_inv_cancel, mul_one]
          _ = c.permAct σ₂⁻¹ := by rw [hstab]
    have hbij : Function.Bijective φ := by
      refine ⟨fun q₁ q₂ hq ↦ ?_, fun v ↦ ?_⟩
      · refine Quotient.inductionOn₂' q₁ q₂ (fun σ₁ σ₂ h ↦ ?_) hq
        refine Quotient.sound' (QuotientGroup.leftRel_apply.mpr ?_)
        rw [mem_blockStabilizer_iff, permAct_mul]
        change c.permAct σ₁⁻¹ = c.permAct σ₂⁻¹ at h
        rw [h, ← permAct_mul, inv_mul_cancel, permAct_one]
      · obtain ⟨σ, rfl⟩ := surjective_canonicalWord_permAct k (n + 1) hℓ v
        exact ⟨QuotientGroup.mk σ⁻¹, by change c.permAct (σ⁻¹)⁻¹ = c.permAct σ; simp⟩
    have hquot : Fintype.card (MultisetPerm k (n + 1)) =
        Nat.card (Equiv.Perm (Fin (k * (n + 1))) ⧸ H) := by
      rw [← Nat.card_eq_fintype_card]
      exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm
    rw [hquot, ← card_blockStabilizer k (n + 1) hℓ, ← Nat.card_eq_fintype_card (α := H),
      ← Subgroup.card_eq_card_quotient_mul_card_subgroup H,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Exact multinomial cardinality of `MultisetPerm k ℓ`:
`Fintype.card (MultisetPerm k ℓ) = (k * ℓ)! / (ℓ !) ^ k`. -/
theorem card_multisetPerm (k ℓ : ℕ) :
    Fintype.card (MultisetPerm k ℓ) = (k * ℓ).factorial / (ℓ.factorial) ^ k := by
  have hpos : 0 < (ℓ.factorial) ^ k := pow_pos (Nat.factorial_pos ℓ) k
  rw [← card_multisetPerm_mul_factorial k ℓ, Nat.mul_div_cancel _ hpos]

/-- Exact cardinality for `ℓ = 2`:
`Fintype.card (MultisetPerm k 2) = (2 * k)! / 2 ^ k`. -/
theorem card_multisetPerm_two (k : ℕ) :
    Fintype.card (MultisetPerm k 2) = (2 * k).factorial / 2 ^ k := by
  rw [card_multisetPerm, Nat.mul_comm k 2, Nat.factorial_two]

/-! ### 2. Subset equivalences and exact cardinalities -/

/-- Equivalence between `firstEntrySet k ℓ hk hℓ i₁` and `firstEntrySet k ℓ hk hℓ i₂` via symbol
transposition. -/
def firstEntrySetEquiv (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ) (i₁ i₂ : Fin k) :
    firstEntrySet k ℓ hk hℓ i₁ ≃ firstEntrySet k ℓ hk hℓ i₂ where
  toFun v := ⟨symbolPermAct (Equiv.swap i₁ i₂) v.1, by
    have hv : v.1 (zeroFin hk hℓ) = i₁ := v.2
    rw [mem_firstEntrySet_iff, symbolPermAct_apply, hv, Equiv.swap_apply_left]⟩
  invFun v := ⟨symbolPermAct (Equiv.swap i₁ i₂) v.1, by
    have hv : v.1 (zeroFin hk hℓ) = i₂ := v.2
    rw [mem_firstEntrySet_iff, symbolPermAct_apply, hv, Equiv.swap_apply_right]⟩
  left_inv v := by
    ext j
    rw [symbolPermAct_apply, symbolPermAct_apply, Equiv.swap_apply_self]
  right_inv v := by
    ext j
    rw [symbolPermAct_apply, symbolPermAct_apply, Equiv.swap_apply_self]

@[simp]
theorem firstEntrySetEquiv_apply (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ) (i₁ i₂ : Fin k)
    (v : firstEntrySet k ℓ hk hℓ i₁) :
    (firstEntrySetEquiv k ℓ hk hℓ i₁ i₂ v).1 = symbolPermAct (Equiv.swap i₁ i₂) v.1 :=
  rfl

@[simp]
theorem firstEntrySetEquiv_symm_apply (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ) (i₁ i₂ : Fin k)
    (v : firstEntrySet k ℓ hk hℓ i₂) :
    ((firstEntrySetEquiv k ℓ hk hℓ i₁ i₂).symm v).1 = symbolPermAct (Equiv.swap i₁ i₂) v.1 :=
  rfl

/-- Partition counting identity for `firstEntrySet`:
`k * Nat.card (firstEntrySet k ℓ hk hℓ i) = Fintype.card (MultisetPerm k ℓ)`. -/
theorem mul_card_firstEntrySet (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ) (i : Fin k) :
    k * Nat.card (firstEntrySet k ℓ hk hℓ i) = Fintype.card (MultisetPerm k ℓ) := by
  classical
  let e : (Σ j : Fin k, firstEntrySet k ℓ hk hℓ j) ≃ MultisetPerm k ℓ :=
    { toFun := fun p ↦ p.2.1
      invFun := fun v ↦ ⟨v (zeroFin hk hℓ), ⟨v, rfl⟩⟩
      left_inv := fun ⟨j, ⟨v, hv⟩⟩ ↦ by
        have hveq : v (zeroFin hk hℓ) = j := hv
        cases hveq
        rfl
      right_inv := fun _ ↦ rfl }
  have hcard : Fintype.card (MultisetPerm k ℓ) =
      ∑ j : Fin k, Nat.card (firstEntrySet k ℓ hk hℓ j) := by
    rw [← Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (Nat.card_eq_fintype_card (α := firstEntrySet k ℓ hk hℓ j)).symm
  have hconst : ∀ j : Fin k,
      Nat.card (firstEntrySet k ℓ hk hℓ j) = Nat.card (firstEntrySet k ℓ hk hℓ i) :=
    fun j ↦ Nat.card_congr (firstEntrySetEquiv k ℓ hk hℓ j i)
  simp_rw [hconst, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hcard
  exact hcard.symm

/-- Exact cardinality of each first-entry subset $S_i^k$:
`Nat.card (firstEntrySet k ℓ hk hℓ i) = Fintype.card (MultisetPerm k ℓ) / k`. -/
theorem card_firstEntrySet (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ) (i : Fin k) :
    Nat.card (firstEntrySet k ℓ hk hℓ i) = Fintype.card (MultisetPerm k ℓ) / k := by
  rw [← mul_card_firstEntrySet k ℓ hk hℓ i, Nat.mul_div_right _ hk]

/-- Equivalence between `sigmaSet k hk i₁` and `sigmaSet k hk i₂` for nonzero `i₁, i₂ : Fin (2 * k)`
via swapping positions `i₁` and `i₂`. -/
def sigmaSetEquiv (k : ℕ) (hk : 0 < k) {i₁ i₂ : Fin (2 * k)}
    (hi₁ : i₁ ≠ ⟨0, Nat.mul_pos two_pos hk⟩) (hi₂ : i₂ ≠ ⟨0, Nat.mul_pos two_pos hk⟩) :
    sigmaSet k hk i₁ ≃ sigmaSet k hk i₂ :=
  let j₁ : Fin (k * 2) := i₁.cast (Nat.mul_comm 2 k)
  let j₂ : Fin (k * 2) := i₂.cast (Nat.mul_comm 2 k)
  let z : Fin (k * 2) := ⟨0, Nat.mul_pos hk two_pos⟩
  have hne₁ : z ≠ j₁ := fun h ↦ hi₁ (Fin.ext (by simpa [z, j₁] using congrArg Fin.val h.symm))
  have hne₂ : z ≠ j₂ := fun h ↦ hi₂ (Fin.ext (by simpa [z, j₂] using congrArg Fin.val h.symm))
  let σ : Equiv.Perm (Fin (k * 2)) := Equiv.swap j₁ j₂
  { toFun := fun v ↦ ⟨v.1.permAct σ, by
      have hv : v.1 z = v.1 j₁ := v.2
      rw [mem_sigmaSet_iff, permAct_apply, permAct_apply]
      change v.1 (σ z) = v.1 (σ j₂)
      rw [Equiv.swap_apply_of_ne_of_ne hne₁ hne₂, Equiv.swap_apply_right]
      exact hv⟩
    invFun := fun v ↦ ⟨v.1.permAct σ, by
      have hv : v.1 z = v.1 j₂ := v.2
      rw [mem_sigmaSet_iff, permAct_apply, permAct_apply]
      change v.1 (σ z) = v.1 (σ j₁)
      rw [Equiv.swap_apply_of_ne_of_ne hne₁ hne₂, Equiv.swap_apply_left]
      exact hv⟩
    left_inv := fun v ↦ by
      refine Subtype.ext (MultisetPerm.ext fun j ↦ ?_)
      rw [permAct_apply, permAct_apply]
      exact congrArg (v.1 ·) (Equiv.swap_apply_self j₁ j₂ j)
    right_inv := fun v ↦ by
      refine Subtype.ext (MultisetPerm.ext fun j ↦ ?_)
      rw [permAct_apply, permAct_apply]
      exact congrArg (v.1 ·) (Equiv.swap_apply_self j₁ j₂ j) }

@[simp]
theorem sigmaSetEquiv_apply (k : ℕ) (hk : 0 < k) {i₁ i₂ : Fin (2 * k)}
    (hi₁ : i₁ ≠ ⟨0, Nat.mul_pos two_pos hk⟩) (hi₂ : i₂ ≠ ⟨0, Nat.mul_pos two_pos hk⟩)
    (v : sigmaSet k hk i₁) :
    (sigmaSetEquiv k hk hi₁ hi₂ v).1 =
      v.1.permAct (Equiv.swap (i₁.cast (Nat.mul_comm 2 k)) (i₂.cast (Nat.mul_comm 2 k))) :=
  rfl

@[simp]
theorem sigmaSetEquiv_symm_apply (k : ℕ) (hk : 0 < k) {i₁ i₂ : Fin (2 * k)}
    (hi₁ : i₁ ≠ ⟨0, Nat.mul_pos two_pos hk⟩) (hi₂ : i₂ ≠ ⟨0, Nat.mul_pos two_pos hk⟩)
    (v : sigmaSet k hk i₂) :
    ((sigmaSetEquiv k hk hi₁ hi₂).symm v).1 =
      v.1.permAct (Equiv.swap (i₁.cast (Nat.mul_comm 2 k)) (i₂.cast (Nat.mul_comm 2 k))) :=
  rfl

/-- Partition counting identity for `sigmaSet`: for `i ≠ 0`,
`(2 * k - 1) * Nat.card (sigmaSet k hk i) = Fintype.card (MultisetPerm k 2)`. -/
theorem mul_card_sigmaSet (k : ℕ) (hk : 0 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos hk⟩) :
    (2 * k - 1) * Nat.card (sigmaSet k hk i) = Fintype.card (MultisetPerm k 2) := by
  classical
  let z0 : Fin (2 * k) := ⟨0, Nat.mul_pos two_pos hk⟩
  let I := { j : Fin (2 * k) // j ≠ z0 }
  let pick : MultisetPerm k 2 → I := fun v ↦
    ⟨Classical.choose (existsUnique_eq_zero_of_two hk v),
      (Classical.choose_spec (existsUnique_eq_zero_of_two hk v)).1.1⟩
  have hpick_mem : ∀ v : MultisetPerm k 2, v ∈ sigmaSet k hk (pick v).1 := fun v ↦
    (Classical.choose_spec (existsUnique_eq_zero_of_two hk v)).1.2
  have hpick_uniq : ∀ (v : MultisetPerm k 2) (j : I), v ∈ sigmaSet k hk j.1 → pick v = j :=
    fun v j hv ↦ Subtype.ext <|
      (Classical.choose_spec (existsUnique_eq_zero_of_two hk v)).2 j.1 ⟨j.2, hv⟩ |>.symm
  let e : (Σ j : I, sigmaSet k hk j.1) ≃ MultisetPerm k 2 :=
    { toFun := fun p ↦ p.2.1
      invFun := fun v ↦ ⟨pick v, ⟨v, hpick_mem v⟩⟩
      left_inv := fun ⟨j, ⟨v, hv⟩⟩ ↦ by
        have hp : pick v = j := hpick_uniq v j hv
        cases hp
        rfl
      right_inv := fun _ ↦ rfl }
  have hIcard : Fintype.card I = 2 * k - 1 := by
    simp [I]
  have hcard : Fintype.card (MultisetPerm k 2) =
      ∑ j : I, Nat.card (sigmaSet k hk j.1) := by
    rw [← Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (Nat.card_eq_fintype_card (α := sigmaSet k hk j.1)).symm
  have hconst : ∀ j : I, Nat.card (sigmaSet k hk j.1) = Nat.card (sigmaSet k hk i) :=
    fun j ↦ Nat.card_congr (sigmaSetEquiv k hk j.2 hi)
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, hIcard, smul_eq_mul] at hcard
  exact hcard.symm

/-- Exact cardinality of each pair-matching subset $\Sigma_i^k$ ($i \ne 0$):
`Nat.card (sigmaSet k hk i) = Fintype.card (MultisetPerm k 2) / (2 * k - 1)`. -/
theorem card_sigmaSet (k : ℕ) (hk : 0 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos hk⟩) :
    Nat.card (sigmaSet k hk i) = Fintype.card (MultisetPerm k 2) / (2 * k - 1) := by
  have hpos : 0 < 2 * k - 1 := by omega
  rw [← mul_card_sigmaSet k hk hi, Nat.mul_div_right _ hpos]

/-! ### 3. Concrete cardinality witnesses -/

/-- Concrete witness from Section 3 of `te021026.tex`: $|V_3^2| = 6! / (2!)^3 = 90$. -/
theorem card_multisetPerm_three_two : Fintype.card (MultisetPerm 3 2) = 90 := by
  rw [card_multisetPerm_two]
  norm_num [Nat.factorial]

/-- Concrete witness from Section 3 of `te021026.tex`: $|S_i^3| = 90 / 3 = 30$. -/
theorem card_firstEntrySet_three_two (i : Fin 3) :
    Nat.card (firstEntrySet 3 2 (by omega) (by omega) i) = 30 := by
  rw [card_firstEntrySet, card_multisetPerm_three_two]

/-- Concrete witness from Section 3 of `te021026.tex`: $|V_2^2| = 4! / 2^2 = 6$. -/
theorem card_multisetPerm_two_two : Fintype.card (MultisetPerm 2 2) = 6 := by
  rw [card_multisetPerm_two]
  norm_num [Nat.factorial]

/-- Concrete witness from Section 7 of `te021026.tex`: $|\Sigma_1^2| = 6 / 3 = 2$. -/
theorem card_sigmaSet_two_two :
    Nat.card (sigmaSet 2 (by omega) ⟨1, by omega⟩) = 2 := by
  rw [card_sigmaSet (hi := by decide), card_multisetPerm_two_two]

end MultisetPerm

end Papers.arxiv_2602_09965
