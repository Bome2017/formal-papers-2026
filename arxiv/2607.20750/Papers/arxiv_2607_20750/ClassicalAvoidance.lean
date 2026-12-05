module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ömer Eğecioğlu, Collier Gaiser, Mei Yin,
   "Pattern avoidance in permutations and their rotations", arXiv:2607.20750 (v1),
   https://arxiv.org/abs/2607.20750v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import PaperLib.Combinatorics.PermutationPattern.FerrersWilf

/-!
# Classical Single-Pattern and Pair-Avoidance Enumerations for Length-3 Patterns

Complete formalization under standard Lean axioms of the classical length-3 single-pattern and
pair-avoidance enumerations and structural decompositions used in Ömer Eğecioğlu, Collier Gaiser,
and Mei Yin, *Pattern avoidance in permutations and their rotations* (`arXiv:2607.20750v1`):

1. **Knuth's length-3 Catalan enumeration and Wilf-equivalence**: adapting the Ferrers-board
   transversal bijection method to the depth-1 right-larger board `hasRightLarger` yields an
   explicit bijection `avoids123Equiv213` between `123`-avoiding and `213`-avoiding permutations
   of `Fin n`, completing the Catalan count `|S_n(σ)| = catalan n = Nat.choose (2 * n) n / (n + 1)`
   and Wilf-equivalence across all six patterns `σ` of size `3`.
2. **Pair-avoidance finsets, dihedral symmetries, and Erdős–Szekeres for `(123, 321)`**:
   canonical pair-avoidance finsets `avoidsPairFinset n q₁ q₂`, dihedral and inverse equivariance,
   and `avoidsPairFinset n perm123 perm321 = ∅` for all `n ≥ 5` (together with sharpness at
   `n = 4`).
3. **Simion–Schmidt length-3 pair enumerations and structural classification of `S_n(123, 231)`**:
   exact counts `2 ^ (n - 1)` for all ten exponential length-3 pairs (`n ≥ 1`), explicit split
   decreasing permutations `splitDecrPerm` and the structural characterization
   `avoidsPair_perm123_perm231_of_symm_last_pos` when the maximum entry occurs after index `0`,
   and exact counts `Nat.choose n 2 + 1` for all four quadratic length-3 pairs (`n ≥ 1`).

## Main declarations

- `Papers.arxiv_2607_20750.avoids123Equiv213`,
  `Papers.arxiv_2607_20750.card_avoidsFinset_perm123`,
  `Papers.arxiv_2607_20750.card_avoidsFinset_perm321`,
  `Papers.arxiv_2607_20750.card_avoidsFinset_of_size_three`,
  `Papers.arxiv_2607_20750.card_avoidsFinset_of_size_three_eq_choose`,
  `Papers.arxiv_2607_20750.succ_mul_card_avoidsFinset_of_size_three`,
  `Papers.arxiv_2607_20750.isWilfEquivalent_of_size_three`: Knuth's Catalan enumeration and
  single Wilf-equivalence class for length-3 patterns.
- `Papers.arxiv_2607_20750.avoidsPairFinset`,
  `Papers.arxiv_2607_20750.avoidsPairComplementEquiv`,
  `Papers.arxiv_2607_20750.avoidsPairReverseEquiv`,
  `Papers.arxiv_2607_20750.avoidsPairRevComplementEquiv`,
  `Papers.arxiv_2607_20750.avoidsPairInvEquiv`,
  `Papers.arxiv_2607_20750.avoidsPairFinset_perm123_perm321_eq_empty`: pair-avoidance finsets,
  dihedral symmetries, and Erdős–Szekeres emptiness for `n ≥ 5`.
- `Papers.arxiv_2607_20750.splitDecrPerm`,
  `Papers.arxiv_2607_20750.avoidsPair_perm123_perm231_of_symm_last_pos`,
  `Papers.arxiv_2607_20750.eq_splitDecrPerm_of_avoidsPair_perm123_perm231`: structural
  characterization of `(123, 231)`-avoiding permutations with `0 < (p.symm (Fin.last m)).val`.
- `Papers.arxiv_2607_20750.card_avoidsPairFinset_perm123_perm132` ..
  `Papers.arxiv_2607_20750.card_avoidsPairFinset_perm321_perm213`,
  `Papers.arxiv_2607_20750.theorem_pairs3`: Simion–Schmidt enumerations for all 14 nontrivial
  pairs of distinct length-3 patterns.

## Source correspondence

- Section 1 (`arXiv:2607.20750v1`, lines 70–86), Theorem 1.1
  and length-3 Wilf-equivalence: `avoids123Equiv213`, `card_avoidsFinset_perm123`,
  `card_avoidsFinset_perm321`, `card_avoidsFinset_of_size_three`,
  `card_avoidsFinset_of_size_three_eq_choose`, `succ_mul_card_avoidsFinset_of_size_three`,
  `isWilfEquivalent_of_size_three`.
- Section 5 (`arXiv:2607.20750v1`, lines 519–522), Erdős–Szekeres bound for `(123, 321)`:
  `avoidsPairFinset_perm123_perm321_eq_empty`, `card_avoidsPairFinset_perm123_perm321_eq_zero`,
  and sharpness witness `card_avoidsPairFinset_perm123_perm321_four`.
- Section 5 (`arXiv:2607.20750v1`, lines 523–535), Theorem 5.1:
  `card_avoidsPairFinset_perm123_perm132` .. `card_avoidsPairFinset_perm321_perm213` and
  `theorem_pairs3`.
- Section 5 (`arXiv:2607.20750v1`, lines 654–658), Proposition 5.8
  Subcase 4.2 structural classification of `S_{m+1}(123, 231)`: `splitDecrPerm`,
  `avoidsPair_perm123_perm231_of_symm_last_pos`, `eq_splitDecrPerm_of_avoidsPair_perm123_perm231`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2607_20750

/-! ### Depth-1 Ferrers-board bijection `123 ↔ 213` and Knuth's Catalan theorem -/

public section SingleLengthThree

private def hasRightLarger {n : ℕ} (ω : Equiv.Perm (Fin n)) (i y : Fin n) : Prop :=
  ∃ k : Fin n, i < k ∧ y < ω k

private instance instDecidableHasRightLarger {n : ℕ} (ω : Equiv.Perm (Fin n)) (i y : Fin n) :
    Decidable (hasRightLarger ω i y) :=
  inferInstanceAs (Decidable (∃ k : Fin n, i < k ∧ y < ω k))

private theorem isFerrersBoard_hasRightLarger {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    IsFerrersBoard (hasRightLarger ω) := fun _ _ _ _ hi hy ⟨k, hik, hyk⟩ ↦
  ⟨k, lt_of_le_of_lt hi hik, lt_of_le_of_lt hy hyk⟩

private def rightLargerActive {n : ℕ} (ω : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ hasRightLarger ω i (ω i)

@[simp] private theorem mem_rightLargerActive_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ rightLargerActive ω ↔ hasRightLarger ω i (ω i) := by simp [rightLargerActive]

private def rightLargerImageEquiv {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    rightLargerActive ω ≃ (rightLargerActive ω).image ω where
  toFun x := ⟨ω x.1, Finset.mem_image_of_mem ω x.2⟩
  invFun y := ⟨ω.symm y.1, by
    rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxy⟩; rwa [← hxy, ω.symm_apply_apply]⟩
  left_inv x := Subtype.ext (ω.symm_apply_apply x.1)
  right_inv y := Subtype.ext (ω.apply_symm_apply y.1)

@[simp] private theorem rightLargerImageEquiv_apply {n : ℕ} (ω : Equiv.Perm (Fin n))
    (x : rightLargerActive ω) : (rightLargerImageEquiv ω x).1 = ω x.1 := rfl

private theorem isBoardTransversal_rightLargerImageEquiv {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    IsBoardTransversal (hasRightLarger ω) (rightLargerImageEquiv ω) := fun x ↦
  (mem_rightLargerActive_iff ω x.1).mp x.2

private theorem exists_inactive_rightLarger {n : ℕ} (ω : Equiv.Perm (Fin n)) {i y : Fin n}
    (h : hasRightLarger ω i y) :
    ∃ k : Fin n, k ∉ rightLargerActive ω ∧ i < k ∧ y < ω k := by
  let W : Finset (Fin n) := Finset.univ.filter fun k ↦ i < k ∧ y < ω k
  have hW : W.Nonempty := by
    rcases h with ⟨k, hik, hyk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hyk⟩⟩
  obtain ⟨k, hk_mem, hmax⟩ := Finset.exists_max_image W ω hW
  have hkw := (Finset.mem_filter.mp hk_mem).2
  refine ⟨k, fun hk_act ↦ ?_, hkw.1, hkw.2⟩
  rcases (mem_rightLargerActive_iff ω k).mp hk_act with ⟨k', hkk', hωk'⟩
  exact hωk'.not_ge (hmax k'
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkw.1.trans hkk', hkw.2.trans hωk'⟩))

private def replaceRightLargerActive {n : ℕ} (ω : Equiv.Perm (Fin n))
    (f : rightLargerActive ω ≃ (rightLargerActive ω).image ω) : Equiv.Perm (Fin n) where
  toFun x := if hx : x ∈ rightLargerActive ω then (f ⟨x, hx⟩).1 else ω x
  invFun y := if hy : y ∈ (rightLargerActive ω).image ω then (f.symm ⟨y, hy⟩).1 else ω.symm y
  left_inv x := by
    by_cases hx : x ∈ rightLargerActive ω
    · simp only [hx, ↓reduceDIte, (f ⟨x, hx⟩).2, Subtype.coe_eta, f.symm_apply_apply]
    · have hωx : ω x ∉ (rightLargerActive ω).image ω := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨a, ha, heq⟩; exact hx (ω.injective heq ▸ ha)
      simp only [hx, ↓reduceDIte, hωx, ω.symm_apply_apply]
  right_inv y := by
    by_cases hy : y ∈ (rightLargerActive ω).image ω
    · simp only [hy, ↓reduceDIte, (f.symm ⟨y, hy⟩).2, Subtype.coe_eta, f.apply_symm_apply]
    · have hωy : ω.symm y ∉ rightLargerActive ω := fun h ↦
        hy (Finset.mem_image.mpr ⟨ω.symm y, h, ω.apply_symm_apply y⟩)
      simp only [hy, ↓reduceDIte, hωy, ω.apply_symm_apply]

@[simp] private theorem replaceRightLargerActive_apply_mem {n : ℕ} (ω : Equiv.Perm (Fin n))
    (f : rightLargerActive ω ≃ (rightLargerActive ω).image ω) {x : Fin n}
    (hx : x ∈ rightLargerActive ω) :
    replaceRightLargerActive ω f x = (f ⟨x, hx⟩).1 := by
  change (if h : x ∈ rightLargerActive ω then (f ⟨x, h⟩).1 else ω x) = (f ⟨x, hx⟩).1
  split_ifs; rfl

@[simp] private theorem replaceRightLargerActive_apply_notMem {n : ℕ} (ω : Equiv.Perm (Fin n))
    (f : rightLargerActive ω ≃ (rightLargerActive ω).image ω) {x : Fin n}
    (hx : x ∉ rightLargerActive ω) :
    replaceRightLargerActive ω f x = ω x := by
  change (if h : x ∈ rightLargerActive ω then (f ⟨x, h⟩).1 else ω x) = ω x
  split_ifs; rfl

private theorem hasRightLarger_replaceRightLargerActive {n : ℕ} {ω : Equiv.Perm (Fin n)}
    {f : rightLargerActive ω ≃ (rightLargerActive ω).image ω}
    (hf : IsBoardTransversal (hasRightLarger ω) f) :
    hasRightLarger (replaceRightLargerActive ω f) = hasRightLarger ω := by
  have hfwd : ∀ i y, hasRightLarger ω i y →
      hasRightLarger (replaceRightLargerActive ω f) i y := fun i y h ↦ by
    obtain ⟨k, hk, hik, hyk⟩ := exists_inactive_rightLarger ω h
    exact ⟨k, hik, (replaceRightLargerActive_apply_notMem ω f hk).symm ▸ hyk⟩
  ext i y; refine ⟨fun h ↦ ?_, hfwd i y⟩
  obtain ⟨k, hk', hik, hyk⟩ := exists_inactive_rightLarger (replaceRightLargerActive ω f) h
  have hk : k ∉ rightLargerActive ω := fun hk ↦ hk' ((mem_rightLargerActive_iff _ _).mpr
    (hfwd k _ (by simpa only [replaceRightLargerActive_apply_mem _ _ hk] using hf ⟨k, hk⟩)))
  exact ⟨k, hik, replaceRightLargerActive_apply_notMem ω f hk ▸ hyk⟩

private theorem rightLargerActive_replaceRightLargerActive {n : ℕ} {ω : Equiv.Perm (Fin n)}
    {f : rightLargerActive ω ≃ (rightLargerActive ω).image ω}
    (hf : IsBoardTransversal (hasRightLarger ω) f) :
    rightLargerActive (replaceRightLargerActive ω f) = rightLargerActive ω := by
  ext i; rw [mem_rightLargerActive_iff, hasRightLarger_replaceRightLargerActive hf]
  by_cases hi : i ∈ rightLargerActive ω
  · simp only [replaceRightLargerActive_apply_mem _ _ hi, hi, iff_true]; exact hf ⟨i, hi⟩
  · simp only [replaceRightLargerActive_apply_notMem _ _ hi, mem_rightLargerActive_iff]

private theorem image_rightLargerActive_replaceRightLargerActive {n : ℕ} {ω : Equiv.Perm (Fin n)}
    {f : rightLargerActive ω ≃ (rightLargerActive ω).image ω}
    (hf : IsBoardTransversal (hasRightLarger ω) f) :
    (rightLargerActive (replaceRightLargerActive ω f)).image (replaceRightLargerActive ω f) =
      (rightLargerActive ω).image ω := by
  rw [rightLargerActive_replaceRightLargerActive hf]; ext y; simp only [Finset.mem_image]
  refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ replaceRightLargerActive_apply_mem _ _ hx ▸
    Finset.mem_image.mp (f ⟨x, hx⟩).2, fun hy ↦ ?_⟩
  refine ⟨(f.symm ⟨y, Finset.mem_image.mpr hy⟩).1, (f.symm ⟨y, Finset.mem_image.mpr hy⟩).2, ?_⟩
  rw [replaceRightLargerActive_apply_mem _ _ (f.symm ⟨y, Finset.mem_image.mpr hy⟩).2]; simp

private theorem avoidsPattern_perm123_iff_avoids12_active {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm123 ↔
      ∀ i ∈ rightLargerActive ω, ∀ j ∈ rightLargerActive ω, i < j → ω j < ω i := by
  rw [Equiv.Perm.avoidsPattern_perm123_iff]; constructor
  · intro h i _ j hj hij
    obtain ⟨k, hjk, hωjk⟩ := (mem_rightLargerActive_iff ω j).mp hj
    exact lt_of_le_of_ne (not_lt.mp fun hlt ↦ h i j k hij hjk ⟨hlt, hωjk⟩)
      (fun heq ↦ hij.ne (ω.injective heq.symm))
  · rintro h i j k hij hjk ⟨hωij, hωjk⟩
    exact (h i ((mem_rightLargerActive_iff ω i).mpr ⟨k, hij.trans hjk, hωij.trans hωjk⟩)
      j ((mem_rightLargerActive_iff ω j).mpr ⟨k, hjk, hωjk⟩) hij).asymm hωij

private theorem avoidsPattern_perm213_iff_avoids21_active {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm213 ↔
      ∀ i ∈ rightLargerActive ω, ∀ j ∈ rightLargerActive ω, i < j → ω j < ω i →
        ¬ hasRightLarger ω j (ω i) := by
  rw [Equiv.Perm.avoidsPattern_perm213_iff]; constructor
  · rintro h i _ j _ hij hji ⟨k, hjk, hik⟩; exact h i j k hij hjk ⟨hji, hik⟩
  · rintro h i j k hij hjk ⟨hωji, hωik⟩
    exact h i ((mem_rightLargerActive_iff ω i).mpr ⟨k, hij.trans hjk, hωik⟩)
      j ((mem_rightLargerActive_iff ω j).mpr ⟨k, hjk, hωji.trans hωik⟩) hij hωji ⟨k, hjk, hωik⟩

private theorem avoidsPattern_perm213_replaceRightLarger_uniqueAvoids21 {n : ℕ}
    (ω : Equiv.Perm (Fin n)) :
    (replaceRightLargerActive ω
      (uniqueAvoids21InBoard (isFerrersBoard_hasRightLarger ω)
        ⟨rightLargerImageEquiv ω, isBoardTransversal_rightLargerImageEquiv ω⟩)).AvoidsPattern
      PatternPerm.perm213 := by
  let hF := isFerrersBoard_hasRightLarger ω
  let hg : ∃ g : rightLargerActive ω ≃ (rightLargerActive ω).image ω,
      IsBoardTransversal (hasRightLarger ω) g :=
    ⟨rightLargerImageEquiv ω, isBoardTransversal_rightLargerImageEquiv ω⟩
  have hf_tr := isBoardTransversal_uniqueAvoids21InBoard hF hg
  rw [avoidsPattern_perm213_iff_avoids21_active]
  intro i hi' j hj' hij hji
  have hi : i ∈ rightLargerActive ω := (rightLargerActive_replaceRightLargerActive hf_tr) ▸ hi'
  have hj : j ∈ rightLargerActive ω := (rightLargerActive_replaceRightLargerActive hf_tr) ▸ hj'
  rw [hasRightLarger_replaceRightLargerActive hf_tr, replaceRightLargerActive_apply_mem _ _ hi]
  rw [replaceRightLargerActive_apply_mem _ _ hi, replaceRightLargerActive_apply_mem _ _ hj] at hji
  exact avoids21InBoard_uniqueAvoids21InBoard hF hg ⟨i, hi⟩ ⟨j, hj⟩ hij hji

private theorem avoidsPattern_perm123_replaceRightLarger_uniqueAvoids12 {n : ℕ}
    (ω : Equiv.Perm (Fin n)) :
    (replaceRightLargerActive ω
      (uniqueAvoids12Transversal (isFerrersBoard_hasRightLarger ω)
        ⟨rightLargerImageEquiv ω, isBoardTransversal_rightLargerImageEquiv ω⟩)).AvoidsPattern
      PatternPerm.perm123 := by
  let hF := isFerrersBoard_hasRightLarger ω
  let hg : ∃ g : rightLargerActive ω ≃ (rightLargerActive ω).image ω,
      IsBoardTransversal (hasRightLarger ω) g :=
    ⟨rightLargerImageEquiv ω, isBoardTransversal_rightLargerImageEquiv ω⟩
  have hf_tr := isBoardTransversal_uniqueAvoids12Transversal hF hg
  rw [avoidsPattern_perm123_iff_avoids12_active]
  intro i hi' j hj' hij
  have hi : i ∈ rightLargerActive ω := (rightLargerActive_replaceRightLargerActive hf_tr) ▸ hi'
  have hj : j ∈ rightLargerActive ω := (rightLargerActive_replaceRightLargerActive hf_tr) ▸ hj'
  rw [replaceRightLargerActive_apply_mem _ _ hi, replaceRightLargerActive_apply_mem _ _ hj]
  exact avoids12Transversal_uniqueAvoids12Transversal hF hg ⟨i, hi⟩ ⟨j, hj⟩ hij

private theorem replaceRightLarger_uniqueAvoids12_uniqueAvoids21 {n : ℕ} (ω : Equiv.Perm (Fin n))
    (hω : ω.AvoidsPattern PatternPerm.perm123) :
    replaceRightLargerActive
        (replaceRightLargerActive ω
          (uniqueAvoids21InBoard (isFerrersBoard_hasRightLarger ω)
            ⟨rightLargerImageEquiv ω, isBoardTransversal_rightLargerImageEquiv ω⟩))
        (uniqueAvoids12Transversal
          (isFerrersBoard_hasRightLarger
            (replaceRightLargerActive ω
              (uniqueAvoids21InBoard (isFerrersBoard_hasRightLarger ω)
                ⟨rightLargerImageEquiv ω, isBoardTransversal_rightLargerImageEquiv ω⟩)))
          ⟨rightLargerImageEquiv _, isBoardTransversal_rightLargerImageEquiv _⟩) = ω := by
  let hF := isFerrersBoard_hasRightLarger ω
  let hg : ∃ g : rightLargerActive ω ≃ (rightLargerActive ω).image ω,
      IsBoardTransversal (hasRightLarger ω) g :=
    ⟨rightLargerImageEquiv ω, isBoardTransversal_rightLargerImageEquiv ω⟩
  have hf₂₁_tr := isBoardTransversal_uniqueAvoids21InBoard hF hg
  let ω' := replaceRightLargerActive ω (uniqueAvoids21InBoard hF hg)
  have hF_eq : hasRightLarger ω' = hasRightLarger ω :=
    hasRightLarger_replaceRightLargerActive hf₂₁_tr
  have hA_eq : rightLargerActive ω' = rightLargerActive ω :=
    rightLargerActive_replaceRightLargerActive hf₂₁_tr
  have hI_eq : (rightLargerActive ω').image ω' = (rightLargerActive ω).image ω :=
    image_rightLargerActive_replaceRightLargerActive hf₂₁_tr
  let g₀ : rightLargerActive ω' ≃ (rightLargerActive ω').image ω' :=
    (Equiv.subtypeEquivRight (fun x ↦ by rw [hA_eq])).trans
      ((rightLargerImageEquiv ω).trans (Equiv.subtypeEquivRight (fun y ↦ by rw [hI_eq])))
  have hg₀_tr : IsBoardTransversal (hasRightLarger ω') g₀ := fun x ↦ by
    change hasRightLarger ω' x.1 (ω x.1); rw [hF_eq]
    exact (mem_rightLargerActive_iff ω x.1).mp (hA_eq ▸ x.2)
  have hg₀_av : Avoids12Transversal g₀ := fun x y hxy ↦
    (avoidsPattern_perm123_iff_avoids12_active ω).mp hω x.1 (hA_eq ▸ x.2) y.1 (hA_eq ▸ y.2) hxy
  have hf₁₂_eq : uniqueAvoids12Transversal (isFerrersBoard_hasRightLarger ω')
      ⟨rightLargerImageEquiv ω', isBoardTransversal_rightLargerImageEquiv ω'⟩ = g₀ :=
    (eq_uniqueAvoids12Transversal (isFerrersBoard_hasRightLarger ω')
      ⟨rightLargerImageEquiv ω', isBoardTransversal_rightLargerImageEquiv ω'⟩ hg₀_tr hg₀_av).symm
  refine Equiv.ext fun x ↦ ?_
  change replaceRightLargerActive ω' (uniqueAvoids12Transversal _ _) x = ω x
  rw [hf₁₂_eq]
  by_cases hx : x ∈ rightLargerActive ω
  · simp [replaceRightLargerActive_apply_mem _ _ (hA_eq ▸ hx), g₀]
  · rw [replaceRightLargerActive_apply_notMem _ _ (hA_eq ▸ hx)]
    exact replaceRightLargerActive_apply_notMem _ _ hx

private theorem replaceRightLarger_uniqueAvoids21_uniqueAvoids12 {n : ℕ} (ω : Equiv.Perm (Fin n))
    (hω : ω.AvoidsPattern PatternPerm.perm213) :
    replaceRightLargerActive
        (replaceRightLargerActive ω
          (uniqueAvoids12Transversal (isFerrersBoard_hasRightLarger ω)
            ⟨rightLargerImageEquiv ω, isBoardTransversal_rightLargerImageEquiv ω⟩))
        (uniqueAvoids21InBoard
          (isFerrersBoard_hasRightLarger
            (replaceRightLargerActive ω
              (uniqueAvoids12Transversal (isFerrersBoard_hasRightLarger ω)
                ⟨rightLargerImageEquiv ω, isBoardTransversal_rightLargerImageEquiv ω⟩)))
          ⟨rightLargerImageEquiv _, isBoardTransversal_rightLargerImageEquiv _⟩) = ω := by
  let hF := isFerrersBoard_hasRightLarger ω
  let hg : ∃ g : rightLargerActive ω ≃ (rightLargerActive ω).image ω,
      IsBoardTransversal (hasRightLarger ω) g :=
    ⟨rightLargerImageEquiv ω, isBoardTransversal_rightLargerImageEquiv ω⟩
  have hf₁₂_tr := isBoardTransversal_uniqueAvoids12Transversal hF hg
  let ω' := replaceRightLargerActive ω (uniqueAvoids12Transversal hF hg)
  have hF_eq : hasRightLarger ω' = hasRightLarger ω :=
    hasRightLarger_replaceRightLargerActive hf₁₂_tr
  have hA_eq : rightLargerActive ω' = rightLargerActive ω :=
    rightLargerActive_replaceRightLargerActive hf₁₂_tr
  have hI_eq : (rightLargerActive ω').image ω' = (rightLargerActive ω).image ω :=
    image_rightLargerActive_replaceRightLargerActive hf₁₂_tr
  let g₀ : rightLargerActive ω' ≃ (rightLargerActive ω').image ω' :=
    (Equiv.subtypeEquivRight (fun x ↦ by rw [hA_eq])).trans
      ((rightLargerImageEquiv ω).trans (Equiv.subtypeEquivRight (fun y ↦ by rw [hI_eq])))
  have hg₀_tr : IsBoardTransversal (hasRightLarger ω') g₀ := fun x ↦ by
    change hasRightLarger ω' x.1 (ω x.1); rw [hF_eq]
    exact (mem_rightLargerActive_iff ω x.1).mp (hA_eq ▸ x.2)
  have hg₀_av : Avoids21InBoard (hasRightLarger ω') g₀ := fun x y hxy hgy ↦ by
    have hlt : ω y.1 < ω x.1 := Subtype.coe_lt_coe.mpr hgy
    change ¬ hasRightLarger ω' y.1 (ω x.1); rw [hF_eq]
    exact (avoidsPattern_perm213_iff_avoids21_active ω).mp hω x.1 (hA_eq ▸ x.2) y.1
      (hA_eq ▸ y.2) hxy hlt
  have hf₂₁_eq : uniqueAvoids21InBoard (isFerrersBoard_hasRightLarger ω')
      ⟨rightLargerImageEquiv ω', isBoardTransversal_rightLargerImageEquiv ω'⟩ = g₀ :=
    (eq_uniqueAvoids21InBoard (isFerrersBoard_hasRightLarger ω')
      ⟨rightLargerImageEquiv ω', isBoardTransversal_rightLargerImageEquiv ω'⟩ hg₀_tr hg₀_av).symm
  refine Equiv.ext fun x ↦ ?_
  change replaceRightLargerActive ω' (uniqueAvoids21InBoard _ _) x = ω x
  rw [hf₂₁_eq]
  by_cases hx : x ∈ rightLargerActive ω
  · simp [replaceRightLargerActive_apply_mem _ _ (hA_eq ▸ hx), g₀]
  · rw [replaceRightLargerActive_apply_notMem _ _ (hA_eq ▸ hx)]
    exact replaceRightLargerActive_apply_notMem _ _ hx

/-- Explicit Ferrers-board bijection between `123`-avoiding and `213`-avoiding permutations in
`Equiv.Perm (Fin n)`. -/
noncomputable def avoids123Equiv213 (n : ℕ) :
    Equiv.Perm.avoidsFinset n PatternPerm.perm123 ≃
      Equiv.Perm.avoidsFinset n PatternPerm.perm213 where
  toFun x := ⟨replaceRightLargerActive x.1
      (uniqueAvoids21InBoard (isFerrersBoard_hasRightLarger x.1)
        ⟨rightLargerImageEquiv x.1, isBoardTransversal_rightLargerImageEquiv x.1⟩),
    Equiv.Perm.mem_avoidsFinset.mpr
      (avoidsPattern_perm213_replaceRightLarger_uniqueAvoids21 x.1)⟩
  invFun y := ⟨replaceRightLargerActive y.1
      (uniqueAvoids12Transversal (isFerrersBoard_hasRightLarger y.1)
        ⟨rightLargerImageEquiv y.1, isBoardTransversal_rightLargerImageEquiv y.1⟩),
    Equiv.Perm.mem_avoidsFinset.mpr
      (avoidsPattern_perm123_replaceRightLarger_uniqueAvoids12 y.1)⟩
  left_inv x := Subtype.ext
    (replaceRightLarger_uniqueAvoids12_uniqueAvoids21 x.1 (Equiv.Perm.mem_avoidsFinset.mp x.2))
  right_inv y := Subtype.ext
    (replaceRightLarger_uniqueAvoids21_uniqueAvoids12 y.1 (Equiv.Perm.mem_avoidsFinset.mp y.2))

end SingleLengthThree

@[expose] public section CatalanSingleLengthThree

/-- The number of `123`-avoiding permutations in `Equiv.Perm (Fin n)` equals `catalan n`. -/
theorem card_avoidsFinset_perm123 (n : ℕ) :
    (Equiv.Perm.avoidsFinset n PatternPerm.perm123).card = catalan n := by
  have hcard := Fintype.card_congr (avoids123Equiv213 n)
  simp only [Fintype.card_coe] at hcard
  rw [hcard, Equiv.Perm.card_avoidsFinset_perm213]

/-- The number of `321`-avoiding permutations in `Equiv.Perm (Fin n)` equals `catalan n`. -/
theorem card_avoidsFinset_perm321 (n : ℕ) :
    (Equiv.Perm.avoidsFinset n PatternPerm.perm321).card = catalan n := by
  rw [← PatternPerm.reverse_perm123, Equiv.Perm.card_avoidsFinset_reverse,
    card_avoidsFinset_perm123]

/-- For every length-3 pattern `σ` (`σ.size = 3`) and every `n : ℕ`, the number of `σ`-avoiding
permutations in `Equiv.Perm (Fin n)` equals `catalan n`. -/
theorem card_avoidsFinset_of_size_three (n : ℕ) {σ : PatternPerm} (hσ : σ.size = 3) :
    (Equiv.Perm.avoidsFinset n σ).card = catalan n := by
  rcases PatternPerm.eq_of_size_eq_three hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact card_avoidsFinset_perm123 n
  · exact Equiv.Perm.card_avoidsFinset_perm132 n
  · exact Equiv.Perm.card_avoidsFinset_perm213 n
  · exact Equiv.Perm.card_avoidsFinset_perm231 n
  · exact Equiv.Perm.card_avoidsFinset_perm312 n
  · exact card_avoidsFinset_perm321 n

/-- Explicit binomial formula `|S_n(σ)| = Nat.choose (2 * n) n / (n + 1)` for every pattern `σ` of
size `3`. -/
theorem card_avoidsFinset_of_size_three_eq_choose (n : ℕ) {σ : PatternPerm} (hσ : σ.size = 3) :
    (Equiv.Perm.avoidsFinset n σ).card = Nat.choose (2 * n) n / (n + 1) := by
  rw [card_avoidsFinset_of_size_three n hσ, catalan_eq_centralBinom_div]; rfl

/-- Division-free form `(n + 1) * |S_n(σ)| = Nat.choose (2 * n) n` for every pattern `σ` of
size `3`. -/
theorem succ_mul_card_avoidsFinset_of_size_three (n : ℕ) {σ : PatternPerm} (hσ : σ.size = 3) :
    (n + 1) * (Equiv.Perm.avoidsFinset n σ).card = Nat.choose (2 * n) n := by
  rw [card_avoidsFinset_of_size_three n hσ, succ_mul_catalan_eq_centralBinom]; rfl

/-- Any two patterns `q₁, q₂` of size `3` are Wilf-equivalent. -/
theorem isWilfEquivalent_of_size_three {q₁ q₂ : PatternPerm} (hq₁ : q₁.size = 3)
    (hq₂ : q₂.size = 3) : PatternPerm.IsWilfEquivalent q₁ q₂ := fun n ↦ by
  change (Equiv.Perm.avoidsFinset n q₁).card = (Equiv.Perm.avoidsFinset n q₂).card
  rw [card_avoidsFinset_of_size_three n hq₁, card_avoidsFinset_of_size_three n hq₂]

end CatalanSingleLengthThree

/-! ### Pair-avoidance finsets, dihedral symmetries, and Erdős–Szekeres for `(123, 321)` -/

@[expose] public section AvoidsPair

/-- The finset of permutations in `Equiv.Perm (Fin n)` simultaneously avoiding `q₁` and `q₂`. -/
def avoidsPairFinset (n : ℕ) (q₁ q₂ : PatternPerm) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun p ↦ p.AvoidsPattern q₁ ∧ p.AvoidsPattern q₂

/-- Definitional unfolding of `avoidsPairFinset n q₁ q₂` as a filtered `Finset.univ`. -/
theorem avoidsPairFinset_def (n : ℕ) (q₁ q₂ : PatternPerm) :
    avoidsPairFinset n q₁ q₂ =
      Finset.univ.filter fun p ↦ p.AvoidsPattern q₁ ∧ p.AvoidsPattern q₂ := rfl

/-- Membership characterization for `avoidsPairFinset n q₁ q₂`. -/
@[simp, grind =] theorem mem_avoidsPairFinset {n : ℕ} {q₁ q₂ : PatternPerm}
    {p : Equiv.Perm (Fin n)} :
    p ∈ avoidsPairFinset n q₁ q₂ ↔ p.AvoidsPattern q₁ ∧ p.AvoidsPattern q₂ := by
  simp [avoidsPairFinset]

/-- `avoidsPairFinset n q₁ q₂` is the intersection of `avoidsFinset n q₁` and `avoidsFinset n q₂`.
-/
theorem avoidsPairFinset_eq_inter (n : ℕ) (q₁ q₂ : PatternPerm) :
    avoidsPairFinset n q₁ q₂ =
      Equiv.Perm.avoidsFinset n q₁ ∩ Equiv.Perm.avoidsFinset n q₂ := by ext p; simp

/-- Symmetry of `avoidsPairFinset` in the pattern pair `(q₁, q₂)`. -/
theorem avoidsPairFinset_comm (n : ℕ) (q₁ q₂ : PatternPerm) :
    avoidsPairFinset n q₁ q₂ = avoidsPairFinset n q₂ q₁ := by ext p; simp [and_comm]

/-- Symmetry of the cardinality of `avoidsPairFinset` in `(q₁, q₂)`. -/
theorem card_avoidsPairFinset_comm (n : ℕ) (q₁ q₂ : PatternPerm) :
    (avoidsPairFinset n q₁ q₂).card = (avoidsPairFinset n q₂ q₁).card := by
  rw [avoidsPairFinset_comm]

/-- Complement `p ↦ Fin.revPerm * p` gives a bijection
`avoidsPairFinset n q₁ q₂ ≃ avoidsPairFinset n q₁.complement q₂.complement`. -/
def avoidsPairComplementEquiv (n : ℕ) (q₁ q₂ : PatternPerm) :
    avoidsPairFinset n q₁ q₂ ≃ avoidsPairFinset n q₁.complement q₂.complement where
  toFun x := ⟨Fin.revPerm * x.1, by
    simpa only [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_revPerm_mul_iff,
      PatternPerm.complement_complement] using x.2⟩
  invFun y := ⟨Fin.revPerm * y.1, by
    simpa only [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_revPerm_mul_iff] using y.2⟩
  left_inv x := by apply Subtype.ext; ext i; simp
  right_inv y := by apply Subtype.ext; ext i; simp

/-- Pointwise action of `avoidsPairComplementEquiv`. -/
@[simp, grind =] theorem avoidsPairComplementEquiv_apply (n : ℕ) (q₁ q₂ : PatternPerm)
    (x : avoidsPairFinset n q₁ q₂) :
    ((avoidsPairComplementEquiv n q₁ q₂ x : Equiv.Perm (Fin n))) = Fin.revPerm * x.1 := rfl

/-- Pointwise inverse action of `avoidsPairComplementEquiv`. -/
@[simp, grind =] theorem avoidsPairComplementEquiv_symm_apply (n : ℕ) (q₁ q₂ : PatternPerm)
    (y : avoidsPairFinset n q₁.complement q₂.complement) :
    (((avoidsPairComplementEquiv n q₁ q₂).symm y : Equiv.Perm (Fin n))) = Fin.revPerm * y.1 := rfl

/-- Reversal `p ↦ p * Fin.revPerm` gives a bijection
`avoidsPairFinset n q₁ q₂ ≃ avoidsPairFinset n q₁.reverse q₂.reverse`. -/
def avoidsPairReverseEquiv (n : ℕ) (q₁ q₂ : PatternPerm) :
    avoidsPairFinset n q₁ q₂ ≃ avoidsPairFinset n q₁.reverse q₂.reverse where
  toFun x := ⟨x.1 * Fin.revPerm, by
    simpa only [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_mul_revPerm_iff,
      PatternPerm.reverse_reverse] using x.2⟩
  invFun y := ⟨y.1 * Fin.revPerm, by
    simpa only [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_mul_revPerm_iff] using y.2⟩
  left_inv x := by apply Subtype.ext; ext i; simp
  right_inv y := by apply Subtype.ext; ext i; simp

/-- Pointwise action of `avoidsPairReverseEquiv`. -/
@[simp, grind =] theorem avoidsPairReverseEquiv_apply (n : ℕ) (q₁ q₂ : PatternPerm)
    (x : avoidsPairFinset n q₁ q₂) :
    ((avoidsPairReverseEquiv n q₁ q₂ x : Equiv.Perm (Fin n))) = x.1 * Fin.revPerm := rfl

/-- Pointwise inverse action of `avoidsPairReverseEquiv`. -/
@[simp, grind =] theorem avoidsPairReverseEquiv_symm_apply (n : ℕ) (q₁ q₂ : PatternPerm)
    (y : avoidsPairFinset n q₁.reverse q₂.reverse) :
    (((avoidsPairReverseEquiv n q₁ q₂).symm y : Equiv.Perm (Fin n))) = y.1 * Fin.revPerm := rfl

/-- Reverse-complement `p ↦ Fin.revPerm * p * Fin.revPerm` gives a bijection
`avoidsPairFinset n q₁ q₂ ≃ avoidsPairFinset n q₁.revComplement q₂.revComplement`. -/
def avoidsPairRevComplementEquiv (n : ℕ) (q₁ q₂ : PatternPerm) :
    avoidsPairFinset n q₁ q₂ ≃ avoidsPairFinset n q₁.revComplement q₂.revComplement where
  toFun x := ⟨Fin.revPerm * x.1 * Fin.revPerm, by
    simpa only [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_revComplement_iff,
      PatternPerm.revComplement_revComplement] using x.2⟩
  invFun y := ⟨Fin.revPerm * y.1 * Fin.revPerm, by
    simpa only [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_revComplement_iff] using y.2⟩
  left_inv x := by apply Subtype.ext; ext i; simp
  right_inv y := by apply Subtype.ext; ext i; simp

/-- Pointwise action of `avoidsPairRevComplementEquiv`. -/
@[simp, grind =] theorem avoidsPairRevComplementEquiv_apply (n : ℕ) (q₁ q₂ : PatternPerm)
    (x : avoidsPairFinset n q₁ q₂) :
    ((avoidsPairRevComplementEquiv n q₁ q₂ x : Equiv.Perm (Fin n))) =
      Fin.revPerm * x.1 * Fin.revPerm := rfl

/-- Pointwise inverse action of `avoidsPairRevComplementEquiv`. -/
@[simp, grind =] theorem avoidsPairRevComplementEquiv_symm_apply (n : ℕ) (q₁ q₂ : PatternPerm)
    (y : avoidsPairFinset n q₁.revComplement q₂.revComplement) :
    (((avoidsPairRevComplementEquiv n q₁ q₂).symm y : Equiv.Perm (Fin n))) =
      Fin.revPerm * y.1 * Fin.revPerm := rfl

/-- Group inversion `p ↦ p⁻¹` gives a bijection
`avoidsPairFinset n q₁ q₂ ≃ avoidsPairFinset n q₁.inv q₂.inv`. -/
def avoidsPairInvEquiv (n : ℕ) (q₁ q₂ : PatternPerm) :
    avoidsPairFinset n q₁ q₂ ≃ avoidsPairFinset n q₁.inv q₂.inv where
  toFun x := ⟨x.1⁻¹, by
    simpa only [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_inv_iff, PatternPerm.inv_inv]
      using x.2⟩
  invFun y := ⟨y.1⁻¹, by
    simpa only [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_inv_iff] using y.2⟩
  left_inv x := by exact Subtype.ext (inv_inv x.1)
  right_inv y := by exact Subtype.ext (inv_inv y.1)

/-- Pointwise action of `avoidsPairInvEquiv`. -/
@[simp, grind =] theorem avoidsPairInvEquiv_apply (n : ℕ) (q₁ q₂ : PatternPerm)
    (x : avoidsPairFinset n q₁ q₂) :
    ((avoidsPairInvEquiv n q₁ q₂ x : Equiv.Perm (Fin n))) = x.1⁻¹ := rfl

/-- Pointwise inverse action of `avoidsPairInvEquiv`. -/
@[simp, grind =] theorem avoidsPairInvEquiv_symm_apply (n : ℕ) (q₁ q₂ : PatternPerm)
    (y : avoidsPairFinset n q₁.inv q₂.inv) :
    (((avoidsPairInvEquiv n q₁ q₂).symm y : Equiv.Perm (Fin n))) = y.1⁻¹ := rfl

/-- Complement preserves pair-avoidance cardinality. -/
@[simp] theorem card_avoidsPairFinset_complement (n : ℕ) (q₁ q₂ : PatternPerm) :
    (avoidsPairFinset n q₁.complement q₂.complement).card = (avoidsPairFinset n q₁ q₂).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (avoidsPairComplementEquiv n q₁ q₂)).symm

/-- Reversal preserves pair-avoidance cardinality. -/
@[simp] theorem card_avoidsPairFinset_reverse (n : ℕ) (q₁ q₂ : PatternPerm) :
    (avoidsPairFinset n q₁.reverse q₂.reverse).card = (avoidsPairFinset n q₁ q₂).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (avoidsPairReverseEquiv n q₁ q₂)).symm

/-- Reverse-complement preserves pair-avoidance cardinality. -/
@[simp] theorem card_avoidsPairFinset_revComplement (n : ℕ) (q₁ q₂ : PatternPerm) :
    (avoidsPairFinset n q₁.revComplement q₂.revComplement).card =
      (avoidsPairFinset n q₁ q₂).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr (avoidsPairRevComplementEquiv n q₁ q₂)).symm

/-- Inversion preserves pair-avoidance cardinality. -/
@[simp] theorem card_avoidsPairFinset_inv (n : ℕ) (q₁ q₂ : PatternPerm) :
    (avoidsPairFinset n q₁.inv q₂.inv).card = (avoidsPairFinset n q₁ q₂).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (avoidsPairInvEquiv n q₁ q₂)).symm

/-- Erdős–Szekeres bound for `(123, 321)`: for `5 ≤ n`, no permutation of `Fin n` simultaneously
avoids `123` and `321`. -/
theorem avoidsPairFinset_perm123_perm321_eq_empty {n : ℕ} (hn : 5 ≤ n) :
    avoidsPairFinset n PatternPerm.perm123 PatternPerm.perm321 = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  obtain ⟨h123, h321⟩ := mem_avoidsPairFinset.mp hp
  let f : Fin n → Bool × Bool := fun i ↦
    (decide (∃ j : Fin n, j < i ∧ p j < p i), decide (∃ j : Fin n, j < i ∧ p i < p j))
  have hstep : ∀ a b : Fin n, a < b → f a ≠ f b := by
    intro a b hab heq
    rcases lt_or_gt_of_ne (fun h ↦ hab.ne (p.injective h)) with hpab | hpba
    · have hb1 : (f b).1 = true := decide_eq_true ⟨a, hab, hpab⟩
      have ha1 : (f a).1 = true := (congrArg Prod.fst heq).trans hb1
      rcases of_decide_eq_true ha1 with ⟨j, hja, hpja⟩
      exact (Equiv.Perm.avoidsPattern_perm123_iff p).mp h123 j a b hja hab ⟨hpja, hpab⟩
    · have hb2 : (f b).2 = true := decide_eq_true ⟨a, hab, hpba⟩
      have ha2 : (f a).2 = true := (congrArg Prod.snd heq).trans hb2
      rcases of_decide_eq_true ha2 with ⟨j, hja, hpaj⟩
      exact (Equiv.Perm.avoidsPattern_perm321_iff p).mp h321 j a b hja hab ⟨hpba, hpaj⟩
  have hf : Function.Injective f := fun a b heq ↦ by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact absurd heq (hstep a b hab)
    · rfl
    · exact absurd heq.symm (hstep b a hba)
  have hle : n ≤ 4 := by
    simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] using
      Fintype.card_le_of_injective f hf
  omega

/-- For `5 ≤ n`, the cardinality of `avoidsPairFinset n perm123 perm321` is `0`. -/
theorem card_avoidsPairFinset_perm123_perm321_eq_zero {n : ℕ} (hn : 5 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm123 PatternPerm.perm321).card = 0 := by
  rw [avoidsPairFinset_perm123_perm321_eq_empty hn, Finset.card_empty]

end AvoidsPair

/-! ### First-entry permutation insertion/deletion and Simion–Schmidt `2^(n-1)` pairs -/

@[expose] public section PairEnumerations

private def unsuccAbove {m : ℕ} (v y : Fin (m + 1)) (hne : y ≠ v) : Fin m :=
  if hlt : y.val < v.val then ⟨y.val, by have := v.isLt; omega⟩
  else ⟨y.val - 1, by have := y.isLt; have := Fin.val_ne_of_ne hne; omega⟩

private lemma succAbove_unsuccAbove {m : ℕ} (v y : Fin (m + 1)) (hne : y ≠ v) :
    v.succAbove (unsuccAbove v y hne) = y := by
  dsimp only [unsuccAbove]
  split_ifs with hlt
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hlt))]
    exact Fin.ext rfl
  · have hgt : v.val < y.val := by have := Fin.val_ne_of_ne hne; omega
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))]
    exact Fin.ext (by dsimp; omega)

private lemma unsuccAbove_succAbove {m : ℕ} (v : Fin (m + 1)) (a : Fin m) :
    unsuccAbove v (v.succAbove a) (Fin.succAbove_ne v a) = a :=
  (Fin.strictMono_succAbove v).injective (succAbove_unsuccAbove v _ _)

private def consPerm {m : ℕ} (v : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) where
  toFun x := if hx : x = 0 then v else v.succAbove (σ (x.pred hx))
  invFun y := if hy : y = v then 0 else (σ.symm (unsuccAbove v y hy)).succ
  left_inv x := by
    by_cases hx : x = 0
    · simp [hx]
    · have hne : v.succAbove (σ (x.pred hx)) ≠ v := Fin.succAbove_ne v _
      simp only [hx, ↓reduceDIte, hne, unsuccAbove_succAbove, σ.symm_apply_apply, Fin.succ_pred]
  right_inv y := by
    by_cases hy : y = v
    · simp [hy]
    · have hne : (σ.symm (unsuccAbove v y hy)).succ ≠ 0 := Fin.succ_ne_zero _
      simp only [hy, ↓reduceDIte, hne, Fin.pred_succ, σ.apply_symm_apply, succAbove_unsuccAbove]

@[simp] private lemma consPerm_zero {m : ℕ} (v : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    consPerm v σ 0 = v := by
  simp [consPerm]

@[simp] private lemma consPerm_succ {m : ℕ} (v : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    (j : Fin m) : consPerm v σ j.succ = v.succAbove (σ j) := by
  simp [consPerm, Fin.succ_ne_zero]

@[simp] private lemma consPerm_symm_self {m : ℕ} (v : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    (consPerm v σ).symm v = 0 :=
  (consPerm v σ).injective (by simp)

private def tailPerm {m : ℕ} (p : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin m) where
  toFun j := unsuccAbove (p 0) (p j.succ) (fun h ↦ Fin.succ_ne_zero j (p.injective h))
  invFun z := (p.symm ((p 0).succAbove z)).pred
    (fun h ↦ Fin.succAbove_ne (p 0) z ((p.apply_symm_apply _).symm.trans (congrArg p h)))
  left_inv j := by
    dsimp only
    simp only [succAbove_unsuccAbove, p.symm_apply_apply, Fin.pred_succ]
  right_inv z := by
    dsimp only
    simp only [Fin.succ_pred, p.apply_symm_apply, unsuccAbove_succAbove]

@[simp] private lemma consPerm_tailPerm {m : ℕ} (p : Equiv.Perm (Fin (m + 1))) :
    consPerm (p 0) (tailPerm p) = p := by
  ext x
  refine Fin.cases ?_ (fun j ↦ ?_) x
  · simp
  · simp [tailPerm, succAbove_unsuccAbove]

@[simp] private lemma tailPerm_consPerm {m : ℕ} (v : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    tailPerm (consPerm v σ) = σ := by
  ext j
  simp [tailPerm, unsuccAbove_succAbove]

private lemma forall_triple_consPerm {m : ℕ} (v : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    (R : ∀ {k}, Fin k → Fin k → Fin k → Prop)
    (hR : ∀ {x y z : Fin m}, R (v.succAbove x) (v.succAbove y) (v.succAbove z) ↔ R x y z) :
    (∀ a b c : Fin (m + 1), a < b → b < c →
        ¬ R (consPerm v σ a) (consPerm v σ b) (consPerm v σ c)) ↔
      (∀ i j k : Fin m, i < j → j < k → ¬ R (σ i) (σ j) (σ k)) ∧
        (∀ j k : Fin m, j < k → ¬ R v (v.succAbove (σ j)) (v.succAbove (σ k))) := by
  constructor
  · intro h
    refine ⟨fun i j k hij hjk hσ ↦ ?_, fun j k hjk hv ↦ ?_⟩
    · refine h i.succ j.succ k.succ (Fin.succ_lt_succ_iff.mpr hij)
        (Fin.succ_lt_succ_iff.mpr hjk) ?_
      simpa only [consPerm_succ, hR] using hσ
    · refine h 0 j.succ k.succ (Fin.succ_pos j) (Fin.succ_lt_succ_iff.mpr hjk) ?_
      simpa only [consPerm_zero, consPerm_succ] using hv
  · rintro ⟨hσ, hv⟩ a b c hab hbc
    refine Fin.cases (fun h0 _ _ ↦ absurd h0 (Fin.zero_le _).not_gt) (fun j ↦ ?_) b hab hbc
    refine Fin.cases (fun _ h0 _ ↦ absurd h0 (Fin.zero_le _).not_gt) (fun k ↦ ?_) c
    refine Fin.cases (fun _ hjk ↦ ?_) (fun i hij hjk ↦ ?_) a
    · simpa only [consPerm_zero, consPerm_succ] using hv j k (Fin.succ_lt_succ_iff.mp hjk)
    · simpa only [consPerm_succ, hR] using
        hσ i j k (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hjk)

private lemma succAbove_lt_self_iff {m : ℕ} (v : Fin (m + 1)) (x : Fin m) :
    v.succAbove x < v ↔ x.val < v.val := by
  by_cases h : x.val < v.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr h)]
    exact ⟨fun _ ↦ h, fun _ ↦ Fin.lt_def.mpr h⟩
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (not_lt.mp h))]
    rw [Fin.lt_def, Fin.val_succ]
    omega

private lemma self_lt_succAbove_iff {m : ℕ} (v : Fin (m + 1)) (x : Fin m) :
    v < v.succAbove x ↔ v.val ≤ x.val := by
  by_cases h : x.val < v.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr h)]
    rw [Fin.lt_def]
    change x.val < v.val at h
    dsimp
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (not_lt.mp h))]
    rw [Fin.lt_def, Fin.val_succ]
    omega

private def boolBranchPairEquiv {m : ℕ} {q₁ q₂ : PatternPerm}
    (vTrue vFalse : Equiv.Perm (Fin (m + 1)) → Fin (m + 2))
    (hne : ∀ σ, vTrue σ ≠ vFalse σ)
    (hmem : ∀ (v : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 1))),
      consPerm v σ ∈ avoidsPairFinset (m + 2) q₁ q₂ ↔
        σ ∈ avoidsPairFinset (m + 1) q₁ q₂ ∧ (v = vTrue σ ∨ v = vFalse σ)) :
    Bool × avoidsPairFinset (m + 1) q₁ q₂ ≃ avoidsPairFinset (m + 2) q₁ q₂ where
  toFun bs :=
    let v := if bs.1 then vTrue bs.2.1 else vFalse bs.2.1
    ⟨consPerm v bs.2.1, (hmem v bs.2.1).mpr ⟨bs.2.2, by by_cases hb : bs.1 <;> simp [v, hb]⟩⟩
  invFun p :=
    let σ := tailPerm p.1
    have hp' : consPerm (p.1 0) σ ∈ avoidsPairFinset (m + 2) q₁ q₂ := by
      simpa only [σ, consPerm_tailPerm] using p.2
    (decide (p.1 0 = vTrue σ), ⟨σ, ((hmem (p.1 0) σ).mp hp').1⟩)
  left_inv bs := by
    rcases bs with ⟨b, σ⟩
    refine Prod.ext ?_ (Subtype.ext (tailPerm_consPerm _ σ.1))
    cases b
    · simp [(hne σ.1).symm]
    · simp
  right_inv p := Subtype.ext <| by
    let σ := tailPerm p.1
    have hp' : consPerm (p.1 0) σ ∈ avoidsPairFinset (m + 2) q₁ q₂ := by
      simpa only [σ, consPerm_tailPerm] using p.2
    dsimp only
    rcases ((hmem (p.1 0) σ).mp hp').2 with hT | hF
    · simp only [σ, hT, decide_true, ↓reduceIte]
      rw [← hT]
      exact consPerm_tailPerm p.1
    · have hne' : p.1 0 ≠ vTrue σ := hF ▸ (hne σ).symm
      simp only [σ, decide_eq_true_eq, hne', ↓reduceIte]
      rw [← hF]
      exact consPerm_tailPerm p.1

private lemma consPerm_mem_perm213_perm231_iff {m : ℕ} (v : Fin (m + 2))
    (σ : Equiv.Perm (Fin (m + 1))) :
    consPerm v σ ∈ avoidsPairFinset (m + 2) PatternPerm.perm213 PatternPerm.perm231 ↔
      σ ∈ avoidsPairFinset (m + 1) PatternPerm.perm213 PatternPerm.perm231 ∧
        (v = 0 ∨ v = Fin.last (m + 1)) := by
  simp only [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_perm213_iff,
    Equiv.Perm.avoidsPattern_perm231_iff]
  have h1 := forall_triple_consPerm v σ (fun a b c ↦ b < a ∧ a < c)
    (by simp [(Fin.strictMono_succAbove v).lt_iff_lt])
  have h2 := forall_triple_consPerm v σ (fun a b c ↦ c < a ∧ a < b)
    (by simp [(Fin.strictMono_succAbove v).lt_iff_lt])
  rw [h1, h2]
  constructor
  · rintro ⟨⟨h213, hv1⟩, ⟨h231, hv2⟩⟩
    refine ⟨⟨h213, h231⟩, ?_⟩
    by_cases hv0 : v = 0
    · exact Or.inl hv0
    · by_cases hvl : v = Fin.last (m + 1)
      · exact Or.inr hvl
      · have hvpos : 0 < v.val := Fin.pos_iff_ne_zero.mpr hv0
        have hvlt : v.val < m + 1 := by
          have := v.isLt; have := Fin.val_ne_of_ne hvl; rw [Fin.val_last] at this; omega
        let a := σ.symm 0
        let b := σ.symm (Fin.last m)
        have hab_ne : a ≠ b := fun h ↦ by
          have h0m : (0 : Fin (m + 1)) = Fin.last m := by
            simpa [a, b] using congrArg σ h
          have : 0 = m := congrArg Fin.val h0m
          omega
        have ha_lt : v.succAbove (σ a) < v := by
          rw [succAbove_lt_self_iff]; simp [a, hvpos]
        have hb_gt : v < v.succAbove (σ b) := by
          rw [self_lt_succAbove_iff]; simp [b]; omega
        rcases lt_or_gt_of_ne hab_ne with hab | hba
        · exact absurd ⟨ha_lt, hb_gt⟩ (hv1 a b hab)
        · exact absurd ⟨ha_lt, hb_gt⟩ (hv2 b a hba)
  · rintro ⟨⟨h213, h231⟩, rfl | rfl⟩
    · refine ⟨⟨h213, fun j k _ ⟨h, _⟩ ↦ (Fin.zero_le _).not_gt h⟩,
        ⟨h231, fun j k _ ⟨h, _⟩ ↦ (Fin.zero_le _).not_gt h⟩⟩
    · refine ⟨⟨h213, fun j k _ ⟨_, h⟩ ↦ (Fin.le_last _).not_gt h⟩,
        ⟨h231, fun j k _ ⟨_, h⟩ ↦ (Fin.le_last _).not_gt h⟩⟩

private theorem card_avoidsPairFinset_perm213_perm231_succ (m : ℕ) :
    (avoidsPairFinset (m + 1) PatternPerm.perm213 PatternPerm.perm231).card = 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have heq := Fintype.card_congr (boolBranchPairEquiv (fun _ ↦ 0) (fun _ ↦ Fin.last (m + 1))
      (fun _ h ↦ by have := congrArg Fin.val h; rw [Fin.val_last] at this; dsimp at this; omega)
      consPerm_mem_perm213_perm231_iff)
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at heq
    rw [← heq, ih, pow_succ']

/-- For `1 ≤ n`, `|S_n(213, 231)| = 2 ^ (n - 1)`. -/
theorem card_avoidsPairFinset_perm213_perm231 {n : ℕ} (hn : 1 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm213 PatternPerm.perm231).card = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using card_avoidsPairFinset_perm213_perm231_succ m

/-- For `1 ≤ n`, `|S_n(132, 312)| = 2 ^ (n - 1)`. -/
theorem card_avoidsPairFinset_perm132_perm312 {n : ℕ} (hn : 1 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm132 PatternPerm.perm312).card = 2 ^ (n - 1) := by
  rw [avoidsPairFinset_comm, ← PatternPerm.reverse_perm213, ← PatternPerm.reverse_perm231,
    card_avoidsPairFinset_reverse]
  exact card_avoidsPairFinset_perm213_perm231 hn

/-- For `1 ≤ n`, `|S_n(312, 213)| = 2 ^ (n - 1)`. -/
theorem card_avoidsPairFinset_perm312_perm213 {n : ℕ} (hn : 1 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm312 PatternPerm.perm213).card = 2 ^ (n - 1) := by
  rw [avoidsPairFinset_comm, ← PatternPerm.inv_perm213, ← PatternPerm.inv_perm231,
    card_avoidsPairFinset_inv]
  exact card_avoidsPairFinset_perm213_perm231 hn

/-- For `1 ≤ n`, `|S_n(132, 231)| = 2 ^ (n - 1)`. -/
theorem card_avoidsPairFinset_perm132_perm231 {n : ℕ} (hn : 1 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm132 PatternPerm.perm231).card = 2 ^ (n - 1) := by
  rw [← PatternPerm.complement_perm312, ← PatternPerm.complement_perm213,
    card_avoidsPairFinset_complement]
  exact card_avoidsPairFinset_perm312_perm213 hn

private lemma consPerm_mem_perm321_perm312_iff {m : ℕ} (v : Fin (m + 2))
    (σ : Equiv.Perm (Fin (m + 1))) :
    consPerm v σ ∈ avoidsPairFinset (m + 2) PatternPerm.perm321 PatternPerm.perm312 ↔
      σ ∈ avoidsPairFinset (m + 1) PatternPerm.perm321 PatternPerm.perm312 ∧
        (v = 0 ∨ v = 1) := by
  simp only [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_perm321_iff,
    Equiv.Perm.avoidsPattern_perm312_iff]
  have h1 := forall_triple_consPerm v σ (fun a b c ↦ c < b ∧ b < a)
    (by simp [(Fin.strictMono_succAbove v).lt_iff_lt])
  have h2 := forall_triple_consPerm v σ (fun a b c ↦ b < c ∧ c < a)
    (by simp [(Fin.strictMono_succAbove v).lt_iff_lt])
  rw [h1, h2]
  constructor
  · rintro ⟨⟨h321, hv1⟩, ⟨h312, hv2⟩⟩
    refine ⟨⟨h321, h312⟩, ?_⟩
    by_cases hvle : v.val ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hvle with h0 | h1'
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext (by simpa [Fin.val_one'] using h1'))
    · have hvge : 2 ≤ v.val := by omega
      have hm : 1 ≤ m := by have := v.isLt; omega
      let a := σ.symm ⟨0, by omega⟩
      let b := σ.symm ⟨1, by omega⟩
      have hab_ne : a ≠ b := fun h ↦ by
        have h01 := congrArg (fun x ↦ (σ x).val) h
        simp [a, b] at h01
      have h01_lt : v.succAbove (σ a) < v.succAbove (σ b) := by
        rw [(Fin.strictMono_succAbove v).lt_iff_lt]
        simp only [a, b, σ.apply_symm_apply, Fin.lt_def]
        omega
      have hb_lt : v.succAbove (σ b) < v := by
        rw [succAbove_lt_self_iff]
        simp only [b, σ.apply_symm_apply]
        omega
      rcases lt_or_gt_of_ne hab_ne with hab | hba
      · exact absurd ⟨h01_lt, hb_lt⟩ (hv2 a b hab)
      · exact absurd ⟨h01_lt, hb_lt⟩ (hv1 b a hba)
  · rintro ⟨⟨h321, h312⟩, rfl | rfl⟩
    · refine ⟨⟨h321, fun j k _ ⟨_, h⟩ ↦ (Fin.zero_le _).not_gt h⟩,
        ⟨h312, fun j k _ ⟨_, h⟩ ↦ (Fin.zero_le _).not_gt h⟩⟩
    · refine ⟨⟨h321, fun j k _ ⟨h1', h2'⟩ ↦ ?_⟩, ⟨h312, fun j k _ ⟨h1', h2'⟩ ↦ ?_⟩⟩
      · rw [Fin.lt_def] at h1'; rw [Fin.lt_def, Fin.val_one] at h2'; omega
      · rw [Fin.lt_def] at h1'; rw [Fin.lt_def, Fin.val_one] at h2'; omega

private theorem card_avoidsPairFinset_perm321_perm312_succ (m : ℕ) :
    (avoidsPairFinset (m + 1) PatternPerm.perm321 PatternPerm.perm312).card = 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have heq := Fintype.card_congr (boolBranchPairEquiv (m := m) (fun _ ↦ 0) (fun _ ↦ 1)
      (fun _ ↦ Fin.zero_ne_one) consPerm_mem_perm321_perm312_iff)
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at heq
    rw [← heq, ih, pow_succ']

/-- For `1 ≤ n`, `|S_n(321, 312)| = 2 ^ (n - 1)`. -/
theorem card_avoidsPairFinset_perm321_perm312 {n : ℕ} (hn : 1 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm321 PatternPerm.perm312).card = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using card_avoidsPairFinset_perm321_perm312_succ m

/-- For `1 ≤ n`, `|S_n(123, 132)| = 2 ^ (n - 1)`. -/
theorem card_avoidsPairFinset_perm123_perm132 {n : ℕ} (hn : 1 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm123 PatternPerm.perm132).card = 2 ^ (n - 1) := by
  rw [← PatternPerm.complement_perm321, ← PatternPerm.complement_perm312,
    card_avoidsPairFinset_complement]
  exact card_avoidsPairFinset_perm321_perm312 hn

/-- For `1 ≤ n`, `|S_n(123, 213)| = 2 ^ (n - 1)`. -/
theorem card_avoidsPairFinset_perm123_perm213 {n : ℕ} (hn : 1 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm123 PatternPerm.perm213).card = 2 ^ (n - 1) := by
  rw [← PatternPerm.reverse_perm321, ← PatternPerm.reverse_perm312,
    card_avoidsPairFinset_reverse]
  exact card_avoidsPairFinset_perm321_perm312 hn

/-- For `1 ≤ n`, `|S_n(321, 231)| = 2 ^ (n - 1)`. -/
theorem card_avoidsPairFinset_perm321_perm231 {n : ℕ} (hn : 1 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm321 PatternPerm.perm231).card = 2 ^ (n - 1) := by
  rw [← PatternPerm.complement_perm123, ← PatternPerm.complement_perm213,
    card_avoidsPairFinset_complement]
  exact card_avoidsPairFinset_perm123_perm213 hn

private lemma consPerm_mem_perm132_perm213_iff {m : ℕ} (v : Fin (m + 2))
    (σ : Equiv.Perm (Fin (m + 1))) :
    consPerm v σ ∈ avoidsPairFinset (m + 2) PatternPerm.perm132 PatternPerm.perm213 ↔
      σ ∈ avoidsPairFinset (m + 1) PatternPerm.perm132 PatternPerm.perm213 ∧
        (v = Fin.last (m + 1) ∨ v = (σ 0).castSucc) := by
  simp only [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_perm132_iff,
    Equiv.Perm.avoidsPattern_perm213_iff]
  have h1 := forall_triple_consPerm v σ (fun a b c ↦ a < c ∧ c < b)
    (by simp [(Fin.strictMono_succAbove v).lt_iff_lt])
  have h2 := forall_triple_consPerm v σ (fun a b c ↦ b < a ∧ a < c)
    (by simp [(Fin.strictMono_succAbove v).lt_iff_lt])
  rw [h1, h2]
  constructor
  · rintro ⟨⟨h132, hv1⟩, ⟨h213, hv2⟩⟩
    refine ⟨⟨h132, h213⟩, ?_⟩
    by_cases hvl : v = Fin.last (m + 1)
    · exact Or.inl hvl
    · right
      have hvlt : v.val < m + 1 := by
        have := v.isLt; have := Fin.val_ne_of_ne hvl; rw [Fin.val_last] at this; omega
      let v₀ : Fin (m + 1) := ⟨v.val, hvlt⟩
      let r := σ.symm v₀
      have hr0 : r = 0 := by
        by_contra hr_ne
        have hr_pos : 0 < r := Fin.pos_iff_ne_zero.mpr hr_ne
        have hvr : v < v.succAbove (σ r) := by
          rw [self_lt_succAbove_iff]; simp [r, v₀]
        have hne0 : σ 0 ≠ σ r := fun h ↦ hr_ne (σ.injective h).symm
        rcases lt_or_gt_of_ne hne0 with hlt0 | hgt0
        · have hv0 : v.succAbove (σ 0) < v := by
            rw [succAbove_lt_self_iff]
            simpa [r, v₀, Fin.lt_def] using hlt0
          exact hv2 0 r hr_pos ⟨hv0, hvr⟩
        · exact hv1 0 r hr_pos ⟨hvr, (Fin.strictMono_succAbove v).lt_iff_lt.mpr hgt0⟩
      have hσ0 : σ 0 = v₀ := by simpa [r] using (congrArg σ hr0).symm
      exact Fin.ext (by simp [hσ0, v₀])
  · rintro ⟨⟨h132, h213⟩, rfl | rfl⟩
    · refine ⟨⟨h132, fun j k _ ⟨h, _⟩ ↦ (Fin.le_last _).not_gt h⟩,
        ⟨h213, fun j k _ ⟨_, h⟩ ↦ (Fin.le_last _).not_gt h⟩⟩
    · refine ⟨⟨h132, fun j k hjk ⟨hvk, hkj⟩ ↦ ?_⟩, ⟨h213, fun j k hjk ⟨hvj, hvk⟩ ↦ ?_⟩⟩
      · rw [self_lt_succAbove_iff, Fin.val_castSucc] at hvk
        rw [(Fin.strictMono_succAbove _).lt_iff_lt] at hkj
        have hle : σ 0 ≤ σ k := Fin.le_def.mpr hvk
        have hj0 : 0 < j := Fin.pos_iff_ne_zero.mpr fun hj ↦ by
          rw [hj] at hkj; exact (hle.trans_lt hkj).false
        have h0k : σ 0 < σ k := lt_of_le_of_ne hle fun heq ↦
          (hj0.trans hjk).ne (σ.injective heq)
        exact h132 0 j k hj0 hjk ⟨h0k, hkj⟩
      · rw [succAbove_lt_self_iff, Fin.val_castSucc] at hvj
        rw [self_lt_succAbove_iff, Fin.val_castSucc] at hvk
        have hjlt : σ j < σ 0 := Fin.lt_def.mpr hvj
        have hle : σ 0 ≤ σ k := Fin.le_def.mpr hvk
        have hj0 : 0 < j := Fin.pos_iff_ne_zero.mpr fun hj ↦ by
          rw [hj] at hjlt; exact hjlt.false
        have h0k : σ 0 < σ k := lt_of_le_of_ne hle fun heq ↦
          (hj0.trans hjk).ne (σ.injective heq)
        exact h213 0 j k hj0 hjk ⟨hjlt, h0k⟩

private theorem card_avoidsPairFinset_perm132_perm213_succ (m : ℕ) :
    (avoidsPairFinset (m + 1) PatternPerm.perm132 PatternPerm.perm213).card = 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have heq := Fintype.card_congr (boolBranchPairEquiv (fun _ ↦ Fin.last (m + 1))
      (fun σ ↦ (σ 0).castSucc)
      (fun σ h ↦ by
        have h1 := congrArg Fin.val h; have h2 := (σ 0).isLt
        rw [Fin.val_last, Fin.val_castSucc] at h1; omega)
      consPerm_mem_perm132_perm213_iff)
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at heq
    rw [← heq, ih, pow_succ']

/-- For `1 ≤ n`, `|S_n(132, 213)| = 2 ^ (n - 1)`. -/
theorem card_avoidsPairFinset_perm132_perm213 {n : ℕ} (hn : 1 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm132 PatternPerm.perm213).card = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using card_avoidsPairFinset_perm132_perm213_succ m

/-- For `1 ≤ n`, `|S_n(312, 231)| = 2 ^ (n - 1)`. -/
theorem card_avoidsPairFinset_perm312_perm231 {n : ℕ} (hn : 1 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm312 PatternPerm.perm231).card = 2 ^ (n - 1) := by
  rw [← PatternPerm.complement_perm132, ← PatternPerm.complement_perm213,
    card_avoidsPairFinset_complement]
  exact card_avoidsPairFinset_perm132_perm213 hn

/-! ### Structural classification of `S_n(123, 231)` and Simion–Schmidt quadratic pairs -/

private lemma strictAnti_fin_val_le {k : ℕ} {g : Fin k → Fin k} (hg : StrictAnti g) :
    ∀ a : ℕ, (ha : a < k) → (g ⟨a, ha⟩).val ≤ k - 1 - a
  | 0, ha => by have := (g ⟨0, ha⟩).isLt; omega
  | a + 1, ha => by
    have hprev := strictAnti_fin_val_le hg a (by omega)
    have hlt : (g ⟨a + 1, ha⟩).val < (g ⟨a, by omega⟩).val := hg (Fin.lt_def.mpr (by dsimp; omega))
    omega

private lemma strictAnti_fin_eq {k : ℕ} {g : Fin k → Fin k} (hg : StrictAnti g) (i : Fin k) :
    (g i).val = k - 1 - i.val := by
  have h1 := strictAnti_fin_val_le hg i.val i.isLt
  rw [Fin.eta] at h1
  let g' : Fin k → Fin k := fun j ↦ (g j.rev).rev
  have hg' : StrictAnti g' := fun a b hab ↦ Fin.rev_lt_rev.mpr (hg (Fin.rev_lt_rev.mpr hab))
  have h2 := strictAnti_fin_val_le hg' i.rev.val i.rev.isLt
  rw [Fin.eta] at h2
  dsimp only [g'] at h2
  rw [Fin.rev_rev, Fin.val_rev, Fin.val_rev] at h2
  have := i.isLt
  have := (g i).isLt
  omega

/-- The split decreasing permutation `(r - 1, r - 2, ..., 0, m, m - 1, ..., r)` on `Fin (m + 1)`
associated with `r : Fin (m + 1)`. -/
def splitDecrPerm {m : ℕ} (r : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  let toF : Fin (m + 1) → Fin (m + 1) := fun i ↦
    if hlt : i.val < r.val then ⟨r.val - 1 - i.val, by have := r.isLt; omega⟩
    else ⟨m + r.val - i.val, by have := i.isLt; have := r.isLt; omega⟩
  have hinv : Function.Involutive toF := fun i ↦ Fin.ext <| by
    have h1 : (toF i).val =
        if i.val < r.val then r.val - 1 - i.val else m + r.val - i.val := by
      dsimp only [toF]; split_ifs <;> rfl
    have h2 : (toF (toF i)).val =
        if (toF i).val < r.val then r.val - 1 - (toF i).val else m + r.val - (toF i).val := by
      dsimp only [toF]; split_ifs <;> rfl
    have := i.isLt; have := r.isLt
    split_ifs at h1 h2 <;> omega
  { toFun := toF
    invFun := toF
    left_inv := by exact hinv
    right_inv := by exact hinv }

/-- Definitional characterization of `(splitDecrPerm r i).val`. -/
theorem splitDecrPerm_def {m : ℕ} (r i : Fin (m + 1)) :
    (splitDecrPerm r i).val =
      if i.val < r.val then r.val - 1 - i.val else m + r.val - i.val := by
  dsimp only [splitDecrPerm]
  rw [Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- Value of `splitDecrPerm r i` on `i.val < r.val`. -/
@[simp, grind =] theorem val_splitDecrPerm_lt {m : ℕ} (r : Fin (m + 1)) {i : Fin (m + 1)}
    (hi : i.val < r.val) : (splitDecrPerm r i).val = r.val - 1 - i.val := by
  rw [splitDecrPerm_def, ite_eq_left hi]

/-- Value of `splitDecrPerm r i` on `r.val ≤ i.val`. -/
@[simp, grind =] theorem val_splitDecrPerm_ge {m : ℕ} (r : Fin (m + 1)) {i : Fin (m + 1)}
    (hi : r.val ≤ i.val) : (splitDecrPerm r i).val = m + r.val - i.val := by
  rw [splitDecrPerm_def, ite_eq_right (not_lt.mpr hi)]

/-- Under `splitDecrPerm r`, the maximum value `Fin.last m` occurs at index `r`. -/
@[simp, grind =] theorem splitDecrPerm_symm_last {m : ℕ} (r : Fin (m + 1)) :
    (splitDecrPerm r).symm (Fin.last m) = r := by
  refine (splitDecrPerm r).injective (Fin.ext ?_)
  simp [val_splitDecrPerm_ge r (le_refl r.val)]

/-- Every `splitDecrPerm r` avoids both `123` and `231`. -/
theorem splitDecrPerm_mem_avoidsPairFinset {m : ℕ} (r : Fin (m + 1)) :
    splitDecrPerm r ∈ avoidsPairFinset (m + 1) PatternPerm.perm123 PatternPerm.perm231 := by
  rw [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_perm123_iff,
    Equiv.Perm.avoidsPattern_perm231_iff]
  refine ⟨fun i j k hij hjk ⟨hpij, hpjk⟩ ↦ ?_, fun i j k hij hjk ⟨hpki, hpij⟩ ↦ ?_⟩
  · have hij' : i.val < j.val := hij
    have hjk' : j.val < k.val := hjk
    by_cases hj : j.val < r.val
    · have hi : i.val < r.val := hij'.trans hj
      rw [Fin.lt_def, val_splitDecrPerm_lt r hi, val_splitDecrPerm_lt r hj] at hpij
      omega
    · have hj' : r.val ≤ j.val := not_lt.mp hj
      have hk' : r.val ≤ k.val := hj'.trans hjk'.le
      rw [Fin.lt_def, val_splitDecrPerm_ge r hj', val_splitDecrPerm_ge r hk'] at hpjk
      have := k.isLt
      omega
  · have hij' : i.val < j.val := hij
    have hjk' : j.val < k.val := hjk
    by_cases hi : i.val < r.val
    · by_cases hj : j.val < r.val
      · rw [Fin.lt_def, val_splitDecrPerm_lt r hi, val_splitDecrPerm_lt r hj] at hpij
        omega
      · have hj' : r.val ≤ j.val := not_lt.mp hj
        have hk' : r.val ≤ k.val := hj'.trans hjk'.le
        rw [Fin.lt_def, val_splitDecrPerm_ge r hk', val_splitDecrPerm_lt r hi] at hpki
        have := k.isLt
        omega
    · have hi' : r.val ≤ i.val := not_lt.mp hi
      have hj' : r.val ≤ j.val := hi'.trans hij'.le
      rw [Fin.lt_def, val_splitDecrPerm_ge r hi', val_splitDecrPerm_ge r hj'] at hpij
      have := j.isLt
      omega

/-- Structural classification of `p ∈ avoidsPairFinset (m + 1) perm123 perm231` when the maximum
entry `Fin.last m` occurs at an index `r = p.symm (Fin.last m)` with `0 < r.val`: `p` must equal
`(r - 1, r - 2, ..., 0, m, m - 1, ..., r)`. -/
theorem avoidsPair_perm123_perm231_of_symm_last_pos {m : ℕ} {p : Equiv.Perm (Fin (m + 1))}
    (hp : p ∈ avoidsPairFinset (m + 1) PatternPerm.perm123 PatternPerm.perm231)
    (hr : 0 < (p.symm (Fin.last m)).val) (i : Fin (m + 1)) :
    (i.val < (p.symm (Fin.last m)).val →
      (p i).val = (p.symm (Fin.last m)).val - 1 - i.val) ∧
    ((p.symm (Fin.last m)).val ≤ i.val →
      (p i).val = m + (p.symm (Fin.last m)).val - i.val) := by
  obtain ⟨h123, h231⟩ := mem_avoidsPairFinset.mp hp
  let r := p.symm (Fin.last m)
  have hpr : p r = Fin.last m := p.apply_symm_apply _
  have hlt_cross : ∀ {x y : Fin (m + 1)}, x < r → r < y → p x < p y := by
    intro x y hxr hry
    have hxr_val : p x < p r := by
      rw [hpr]
      exact lt_of_le_of_ne (Fin.le_last _) fun heq ↦
        hxr.ne (p.injective (heq.trans hpr.symm))
    by_contra hge
    have hyx : p y < p x := lt_of_le_of_ne (not_lt.mp hge) fun heq ↦
      (hxr.trans hry).ne (p.injective heq.symm)
    exact (Equiv.Perm.avoidsPattern_perm231_iff p).mp h231 x r y hxr hry ⟨hyx, hxr_val⟩
  have hleft_bound : ∀ {x : Fin (m + 1)}, x < r → (p x).val < r.val := by
    intro x hxr
    let f : Fin (m + 1 - r.val) → Fin (m - (p x).val) := fun t ↦
      ⟨m - (p ⟨r.val + t.val, by have := t.isLt; omega⟩).val, by
        rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
        · have hzeq : (⟨r.val + t.val, by have := t.isLt; omega⟩ : Fin (m + 1)) = r :=
            Fin.ext (by dsimp; omega)
          rw [hzeq, hpr, Fin.val_last]
          have hne : p x ≠ Fin.last m := fun heq ↦ hxr.ne (p.injective (heq.trans hpr.symm))
          have := (p x).isLt; have := Fin.val_ne_of_ne hne; rw [Fin.val_last] at this; omega
        · have hlt := hlt_cross hxr (y := ⟨r.val + t.val, by have := t.isLt; omega⟩)
            (Fin.lt_def.mpr (by dsimp; omega))
          have : (p x).val < (p ⟨r.val + t.val, by have := t.isLt; omega⟩).val := hlt
          have := (p ⟨r.val + t.val, by have := t.isLt; omega⟩).isLt
          omega⟩
    have hf : Function.Injective f := fun t₁ t₂ h ↦ by
      have hval : m - (p ⟨r.val + t₁.val, by have := t₁.isLt; omega⟩).val =
          m - (p ⟨r.val + t₂.val, by have := t₂.isLt; omega⟩).val := congrArg Fin.val h
      have h1 := (p ⟨r.val + t₁.val, by have := t₁.isLt; omega⟩).isLt
      have h2 := (p ⟨r.val + t₂.val, by have := t₂.isLt; omega⟩).isLt
      have heq : (p ⟨r.val + t₁.val, by have := t₁.isLt; omega⟩).val =
          (p ⟨r.val + t₂.val, by have := t₂.isLt; omega⟩).val := by omega
      have hinj := congrArg Fin.val (p.injective (Fin.ext heq))
      exact Fin.ext (by dsimp at hinj; omega)
    have hcard : m + 1 - r.val ≤ m - (p x).val := by simpa using Fintype.card_le_of_injective f hf
    have := r.isLt
    omega
  let gL : Fin r.val → Fin r.val := fun x ↦
    ⟨(p ⟨x.val, by have := x.isLt; have := r.isLt; omega⟩).val,
      hleft_bound (Fin.lt_def.mpr x.isLt)⟩
  have hgL : StrictAnti gL := fun a b hab ↦ by
    let xa : Fin (m + 1) := ⟨a.val, by have := a.isLt; have := r.isLt; omega⟩
    let xb : Fin (m + 1) := ⟨b.val, by have := b.isLt; have := r.isLt; omega⟩
    have hxab : xa < xb := Fin.lt_def.mpr hab
    have hxbr : xb < r := Fin.lt_def.mpr b.isLt
    have hpbr : p xb < p r := by
      rw [hpr]
      exact lt_of_le_of_ne (Fin.le_last _) fun heq ↦
        hxbr.ne (p.injective (heq.trans hpr.symm))
    have hnlt : ¬ p xa < p xb := fun hlt ↦
      (Equiv.Perm.avoidsPattern_perm123_iff p).mp h123 xa xb r hxab hxbr ⟨hlt, hpbr⟩
    have hba : p xb < p xa :=
      lt_of_le_of_ne (not_lt.mp hnlt) fun heq ↦ hxab.ne (p.injective heq.symm)
    exact Fin.lt_def.mpr hba
  have hleft_eq : ∀ {x : Fin (m + 1)} (hx : x.val < r.val), (p x).val = r.val - 1 - x.val := by
    intro x hx
    simpa [gL, Fin.eta] using strictAnti_fin_eq hgL ⟨x.val, hx⟩
  have hp0 : (p 0).val = r.val - 1 := by
    have := hleft_eq (x := 0) hr
    simpa using this
  have hright_bound : ∀ {y : Fin (m + 1)}, r.val ≤ y.val → r.val ≤ (p y).val := by
    intro y hy
    rcases eq_or_lt_of_le (Fin.le_def.mpr hy) with rfl | hry
    · rw [hpr, Fin.val_last]; have := r.isLt; omega
    · have h0y : (p 0).val < (p y).val := hlt_cross (Fin.lt_def.mpr hr) hry
      omega
  let gR : Fin (m + 1 - r.val) → Fin (m + 1 - r.val) := fun t ↦
    ⟨(p ⟨r.val + t.val, by have := t.isLt; omega⟩).val - r.val, by
      have hge := hright_bound (y := ⟨r.val + t.val, by have := t.isLt; omega⟩) (by dsimp; omega)
      have := (p ⟨r.val + t.val, by have := t.isLt; omega⟩).isLt
      omega⟩
  have hgR : StrictAnti gR := fun a b hab ↦ by
    let ya : Fin (m + 1) := ⟨r.val + a.val, by have := a.isLt; omega⟩
    let yb : Fin (m + 1) := ⟨r.val + b.val, by have := b.isLt; omega⟩
    have hyab : ya < yb := Fin.lt_def.mpr (by dsimp [ya, yb]; have : a.val < b.val := hab; omega)
    have hpba : p yb < p ya := by
      rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
      · have hya_eq : ya = r := Fin.ext (by dsimp [ya]; omega)
        rw [hya_eq, hpr]
        exact lt_of_le_of_ne (Fin.le_last _) fun heq ↦
          (hya_eq ▸ hyab).ne' (p.injective (heq.trans hpr.symm))
      · have h0ya : (0 : Fin (m + 1)) < ya := Fin.lt_def.mpr (by dsimp [ya]; omega)
        have hp0ya : p 0 < p ya := hlt_cross (Fin.lt_def.mpr hr)
          (Fin.lt_def.mpr (by dsimp [ya]; omega))
        have hnlt : ¬ p ya < p yb := fun hlt ↦
          (Equiv.Perm.avoidsPattern_perm123_iff p).mp h123 0 ya yb h0ya hyab ⟨hp0ya, hlt⟩
        exact lt_of_le_of_ne (not_lt.mp hnlt) fun heq ↦ hyab.ne (p.injective heq.symm)
    have hgea := hright_bound (y := ya) (by dsimp [ya]; omega)
    have hgeb := hright_bound (y := yb) (by dsimp [yb]; omega)
    have hlt_val : (p yb).val < (p ya).val := hpba
    dsimp only [ya, yb] at hgea hgeb hlt_val
    exact Fin.lt_def.mpr (by dsimp [gR]; omega)
  refine ⟨fun hi ↦ hleft_eq hi, fun hi ↦ ?_⟩
  let t : Fin (m + 1 - r.val) := ⟨i.val - r.val, by have := i.isLt; omega⟩
  have ht_eq : (⟨r.val + t.val, by have := t.isLt; omega⟩ : Fin (m + 1)) = i :=
    Fin.ext (by dsimp [t]; omega)
  have hval := strictAnti_fin_eq hgR t
  dsimp [gR] at hval
  rw [ht_eq] at hval
  have hge := hright_bound hi
  have := i.isLt
  dsimp [t] at hval
  omega

/-- Equality form of `avoidsPair_perm123_perm231_of_symm_last_pos`: when
`0 < (p.symm (Fin.last m)).val`, `p = splitDecrPerm (p.symm (Fin.last m))`. -/
theorem eq_splitDecrPerm_of_avoidsPair_perm123_perm231 {m : ℕ} {p : Equiv.Perm (Fin (m + 1))}
    (hp : p ∈ avoidsPairFinset (m + 1) PatternPerm.perm123 PatternPerm.perm231)
    (hr : 0 < (p.symm (Fin.last m)).val) :
    p = splitDecrPerm (p.symm (Fin.last m)) := by
  ext i
  have h := avoidsPair_perm123_perm231_of_symm_last_pos hp hr i
  rw [splitDecrPerm_def]
  split_ifs with hlt
  · exact h.1 hlt
  · exact h.2 (not_lt.mp hlt)

private lemma consPerm_last_mem_perm123_perm231_iff {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    consPerm (Fin.last (m + 1)) σ ∈
      avoidsPairFinset (m + 2) PatternPerm.perm123 PatternPerm.perm231 ↔
      σ ∈ avoidsPairFinset (m + 1) PatternPerm.perm123 PatternPerm.perm231 := by
  simp only [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_perm123_iff,
    Equiv.Perm.avoidsPattern_perm231_iff]
  have h1 := forall_triple_consPerm (Fin.last (m + 1)) σ (fun a b c ↦ a < b ∧ b < c) (by simp)
  have h2 := forall_triple_consPerm (Fin.last (m + 1)) σ (fun a b c ↦ c < a ∧ a < b) (by simp)
  rw [h1, h2]
  exact ⟨fun ⟨⟨h123, _⟩, ⟨h231, _⟩⟩ ↦ ⟨h123, h231⟩, fun ⟨h123, h231⟩ ↦
    ⟨⟨h123, fun _ _ _ ⟨h, _⟩ ↦ (Fin.le_last _).not_gt h⟩,
     ⟨h231, fun _ _ _ ⟨_, h⟩ ↦ (Fin.le_last _).not_gt h⟩⟩⟩

private def avoidsPair123And231DecompEquiv (m : ℕ) :
    avoidsPairFinset (m + 1) PatternPerm.perm123 PatternPerm.perm231 ⊕ Fin (m + 1) ≃
      avoidsPairFinset (m + 2) PatternPerm.perm123 PatternPerm.perm231 where
  toFun := Sum.elim
    (fun σ ↦ ⟨consPerm (Fin.last (m + 1)) σ.1,
      (consPerm_last_mem_perm123_perm231_iff σ.1).mpr σ.2⟩)
    (fun j ↦ ⟨splitDecrPerm j.succ, splitDecrPerm_mem_avoidsPairFinset j.succ⟩)
  invFun p :=
    if hr : p.1.symm (Fin.last (m + 1)) = 0 then
      Sum.inl ⟨tailPerm p.1, (consPerm_last_mem_perm123_perm231_iff (tailPerm p.1)).mp <| by
        have hp0 : p.1 0 = Fin.last (m + 1) := by simpa using (congrArg p.1 hr).symm
        rw [← hp0, consPerm_tailPerm]
        exact p.2⟩
    else
      Sum.inr ((p.1.symm (Fin.last (m + 1))).pred hr)
  left_inv
    | Sum.inl σ => by simp
    | Sum.inr j => by simp [Fin.succ_ne_zero]
  right_inv p := Subtype.ext <| by
    by_cases hr : p.1.symm (Fin.last (m + 1)) = 0
    · have hp0 : p.1 0 = Fin.last (m + 1) := by simpa using (congrArg p.1 hr).symm
      simp only [hr, ↓reduceDIte, Sum.elim_inl]
      rw [← hp0, consPerm_tailPerm]
    · have hpos : 0 < (p.1.symm (Fin.last (m + 1))).val := Fin.pos_iff_ne_zero.mpr hr
      simp only [hr, ↓reduceDIte, Sum.elim_inr, Fin.succ_pred]
      exact (eq_splitDecrPerm_of_avoidsPair_perm123_perm231 p.2 hpos).symm

private theorem card_avoidsPairFinset_perm123_perm231_succ (m : ℕ) :
    (avoidsPairFinset (m + 1) PatternPerm.perm123 PatternPerm.perm231).card =
      Nat.choose (m + 1) 2 + 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have heq := Fintype.card_congr (avoidsPair123And231DecompEquiv m)
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at heq
    have hch : Nat.choose (m + 2) 2 = Nat.choose (m + 1) 1 + Nat.choose (m + 1) 2 :=
      Nat.choose_succ_succ (m + 1) 1
    rw [← heq, ih, hch, Nat.choose_one_right]
    omega

/-- For `1 ≤ n`, `|S_n(123, 231)| = Nat.choose n 2 + 1`. -/
theorem card_avoidsPairFinset_perm123_perm231 {n : ℕ} (hn : 1 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm123 PatternPerm.perm231).card = Nat.choose n 2 + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact card_avoidsPairFinset_perm123_perm231_succ m

/-- For `1 ≤ n`, `|S_n(321, 213)| = Nat.choose n 2 + 1`. -/
theorem card_avoidsPairFinset_perm321_perm213 {n : ℕ} (hn : 1 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm321 PatternPerm.perm213).card = Nat.choose n 2 + 1 := by
  rw [← PatternPerm.complement_perm123, ← PatternPerm.complement_perm231,
    card_avoidsPairFinset_complement]
  exact card_avoidsPairFinset_perm123_perm231 hn

/-- For `1 ≤ n`, `|S_n(123, 312)| = Nat.choose n 2 + 1`. -/
theorem card_avoidsPairFinset_perm123_perm312 {n : ℕ} (hn : 1 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm123 PatternPerm.perm312).card = Nat.choose n 2 + 1 := by
  rw [← PatternPerm.inv_perm123, ← PatternPerm.inv_perm231, card_avoidsPairFinset_inv]
  exact card_avoidsPairFinset_perm123_perm231 hn

/-- For `1 ≤ n`, `|S_n(321, 132)| = Nat.choose n 2 + 1`. -/
theorem card_avoidsPairFinset_perm321_perm132 {n : ℕ} (hn : 1 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm321 PatternPerm.perm132).card = Nat.choose n 2 + 1 := by
  rw [← PatternPerm.complement_perm123, ← PatternPerm.complement_perm312,
    card_avoidsPairFinset_complement]
  exact card_avoidsPairFinset_perm123_perm312 hn

/-- Complete Simion–Schmidt length-3 pair enumeration: for all `1 ≤ n`, the ten exponential
length-3 pattern pairs have cardinality `2 ^ (n - 1)` and the four quadratic length-3 pattern
pairs have cardinality `Nat.choose n 2 + 1`. -/
theorem theorem_pairs3 {n : ℕ} (hn : 1 ≤ n) :
    (avoidsPairFinset n PatternPerm.perm123 PatternPerm.perm132).card = 2 ^ (n - 1) ∧
    (avoidsPairFinset n PatternPerm.perm321 PatternPerm.perm312).card = 2 ^ (n - 1) ∧
    (avoidsPairFinset n PatternPerm.perm123 PatternPerm.perm213).card = 2 ^ (n - 1) ∧
    (avoidsPairFinset n PatternPerm.perm321 PatternPerm.perm231).card = 2 ^ (n - 1) ∧
    (avoidsPairFinset n PatternPerm.perm132 PatternPerm.perm213).card = 2 ^ (n - 1) ∧
    (avoidsPairFinset n PatternPerm.perm312 PatternPerm.perm231).card = 2 ^ (n - 1) ∧
    (avoidsPairFinset n PatternPerm.perm132 PatternPerm.perm231).card = 2 ^ (n - 1) ∧
    (avoidsPairFinset n PatternPerm.perm312 PatternPerm.perm213).card = 2 ^ (n - 1) ∧
    (avoidsPairFinset n PatternPerm.perm132 PatternPerm.perm312).card = 2 ^ (n - 1) ∧
    (avoidsPairFinset n PatternPerm.perm213 PatternPerm.perm231).card = 2 ^ (n - 1) ∧
    (avoidsPairFinset n PatternPerm.perm123 PatternPerm.perm312).card = Nat.choose n 2 + 1 ∧
    (avoidsPairFinset n PatternPerm.perm321 PatternPerm.perm132).card = Nat.choose n 2 + 1 ∧
    (avoidsPairFinset n PatternPerm.perm123 PatternPerm.perm231).card = Nat.choose n 2 + 1 ∧
    (avoidsPairFinset n PatternPerm.perm321 PatternPerm.perm213).card = Nat.choose n 2 + 1 :=
  ⟨card_avoidsPairFinset_perm123_perm132 hn,
   card_avoidsPairFinset_perm321_perm312 hn,
   card_avoidsPairFinset_perm123_perm213 hn,
   card_avoidsPairFinset_perm321_perm231 hn,
   card_avoidsPairFinset_perm132_perm213 hn,
   card_avoidsPairFinset_perm312_perm231 hn,
   card_avoidsPairFinset_perm132_perm231 hn,
   card_avoidsPairFinset_perm312_perm213 hn,
   card_avoidsPairFinset_perm132_perm312 hn,
   card_avoidsPairFinset_perm213_perm231 hn,
   card_avoidsPairFinset_perm123_perm312 hn,
   card_avoidsPairFinset_perm321_perm132 hn,
   card_avoidsPairFinset_perm123_perm231 hn,
   card_avoidsPairFinset_perm321_perm213 hn⟩

/-! ### Sharpness and concrete benchmark witnesses -/

/-- Sharpness of the `5 ≤ n` threshold in `avoidsPairFinset_perm123_perm321_eq_empty`: for `n = 4`,
`(avoidsPairFinset 4 perm123 perm321)` has cardinality `4` (witnessed by `2143`, `2413`, `3142`,
`3412`). -/
theorem card_avoidsPairFinset_perm123_perm321_four :
    (avoidsPairFinset 4 PatternPerm.perm123 PatternPerm.perm321).card = 4 ∧
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) ∈
        avoidsPairFinset 4 PatternPerm.perm123 PatternPerm.perm321 :=
  ⟨by decide, by decide⟩

/-- Concrete `Fin 4` benchmark verification of single-pattern Catalan count `14`, exponential
pair count `8`, quadratic pair count `7`, and `splitDecrPerm 2` (`(1, 0, 3, 2)` = `2143`). -/
theorem benchmark_counts_fin4 :
    (Equiv.Perm.avoidsFinset 4 PatternPerm.perm123).card = 14 ∧
      (avoidsPairFinset 4 PatternPerm.perm132 PatternPerm.perm213).card = 8 ∧
      (avoidsPairFinset 4 PatternPerm.perm123 PatternPerm.perm231).card = 7 ∧
      splitDecrPerm (2 : Fin 4) = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 :=
  ⟨by decide, by decide, by decide, by decide⟩

end PairEnumerations

end Papers.arxiv_2607_20750
