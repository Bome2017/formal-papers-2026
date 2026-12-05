module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azem Adibelli and István Tomon, "Ramsey
   theory of low-degree semialgebraic relations", arXiv:2602.18316 (v1),
   https://arxiv.org/abs/2602.18316v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18316.ExpSepStep

/-!
# Simultaneous Exponential Separation of Tuple Functions

Formalizes the simultaneous exponential separation theorem (`Lemma 5.2` / `Lemma 4.2` /
`Lemma 4.1`) from Azem Adibelli and István Tomon, *Ramsey theory of low-degree semialgebraic
relations* (`arXiv:2602.18316v1`), under standard Lean axioms: tower height `expSepTowerHeight`,
Stage A diagonal iteration `exists_stageA_diagonal`, Stage B Claim 5.3 thinning
`hasKMProperty_thinInterior` / `exists_weak_separation_neighborhoods`, and Stage C final theorems
`exists_simultaneous_tupleEquiv_isExpSeparated`,
`exists_simultaneous_tupleEquiv_isExpSeparated_fin`,
`exists_simultaneous_pair_tupleEquiv_isExpSeparated`, and `exists_pair_tupleEquiv_isExpSeparated`.

## Source correspondence

- `semialgebraic.tex`:
  - Section 5.2, `\label{lemma:exp_sep_general}` (lines 398–405, 455–465, 535–540);
    Claim 5.3 (lines 466–532): `nextKMSeqType`, `oddInteriorSet`, `hasKMProperty_thinInterior`.
  - Section 4, `\label{lemma:exp_sep2}` (lines 297–299) and `\label{lemma:exp_sep}` (240–242).
-/

public section

namespace Papers.arxiv_2602_18316

section Helpers

private lemma map_orderEmbedding_finset_iso {U A : Type*} [LinearOrder U] [LinearOrder A]
    (f : U ↪o A) (S : Finset U) :
    ∃ iso : S.map f.toEmbedding ≃o S, (S.map f.toEmbedding).card = S.card ∧
      (iso.toOrderEmbedding.trans (finsetSubtypeEmb S)).trans f =
        finsetSubtypeEmb (S.map f.toEmbedding) := by
  let eST : S ≃o S.map f.toEmbedding :=
    { toEquiv := Equiv.ofBijective (fun x ↦ ⟨f x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩)
        ⟨fun _ _ h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)),
         fun y ↦ let ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2; ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
      map_rel_iff' := f.le_iff_le }
  refine ⟨eST.symm, Finset.card_map _, RelEmbedding.ext fun x ↦ ?_⟩
  simp only [RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding, finsetSubtypeEmb_apply]
  exact congrArg Subtype.val (eST.apply_symm_apply x)

private lemma restrictTupleFun_trans_iso {U A : Type*} [LinearOrder U] [LinearOrder A]
    {D : ℕ} {f : U ↪o A} {S : Finset U} (g : (Fin D ↪o A) → ℝ) (g' : (Fin D ↪o U) → ℝ)
    (hg : ∀ x, g' x = g (x.trans f)) {iso : S.map f.toEmbedding ≃o S}
    (hemb : (iso.toOrderEmbedding.trans (finsetSubtypeEmb S)).trans f =
      finsetSubtypeEmb (S.map f.toEmbedding)) :
    (fun x : Fin D ↪o S.map f.toEmbedding ↦ restrictTupleFun g' S (x.trans iso.toOrderEmbedding)) =
      restrictTupleFun g (S.map f.toEmbedding) := by
  ext x; rw [restrictTupleFun_apply, restrictTupleFun_apply, hg]
  congr 1; ext j; exact DFunLike.congr_fun hemb (x j)

private lemma hasKMProperty_cast {W : Type*} [LinearOrder W] {D k k' m : ℕ} (hkk : k = k')
    {hm : 1 ≤ m} {hmk : m ≤ k} {hk : k ≤ D} {τ : SeqType} {σ σ' : (Fin D ↪o W) → ℝ}
    (hσ : σ = σ') (h : HasKMProperty k m hm hmk hk τ σ) :
    HasKMProperty k' m hm (hkk ▸ hmk) (hkk ▸ hk) τ σ' := by subst hkk hσ; exact h

end Helpers

/-! ### Tower height and Stage A diagonal iteration -/

section StageAIteration

/-- Tower height `K = 3D²/2 + D/2 + 1 = D * (3 * D + 1) / 2 + 1` for simultaneous exponential
separation of `D`-tuple functions. -/
def expSepTowerHeight (D : ℕ) : ℕ := D * (3 * D + 1) / 2 + 1

/-- Definitional unfolding of `expSepTowerHeight`. -/
theorem expSepTowerHeight_def (D : ℕ) : expSepTowerHeight D = D * (3 * D + 1) / 2 + 1 := by rfl

@[simp] theorem expSepTowerHeight_one : expSepTowerHeight 1 = 3 := by decide
@[simp] theorem expSepTowerHeight_two : expSepTowerHeight 2 = 8 := by decide

private def stageATowerHeight (D l : ℕ) : ℕ := (∑ j ∈ Finset.range l, (2 * D + 1 - j)) - (l - 1)

private lemma two_mul_sum_range_sub :
    ∀ D : ℕ, 1 ≤ D → 2 * ∑ j ∈ Finset.range D, (2 * D + 1 - j) = D * (3 * D + 3)
  | 0, h => by omega
  | d + 1, _ => by
    rw [Finset.sum_range_succ]; rcases eq_or_ne d 0 with rfl | hd; · simp
    rw [Finset.sum_congr rfl fun j hj ↦ show 2 * (d + 1) + 1 - j = (2 * d + 1 - j) + 2 from
        by have := Finset.mem_range.mp hj; omega,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      show 2 * (d + 1) + 1 - d = d + 3 by omega]
    linarith [two_mul_sum_range_sub d (by omega)]

private lemma exists_stageA_prefix {D : ℕ} (hD : 1 ≤ D) (s : ℕ) :
    ∀ (l : ℕ) (hlD : l ≤ D), ∃ C : ℕ, 1 ≤ C ∧
      ∀ (A : Type*) [Fintype A] [LinearOrder A] (φ : Fin s → (Fin D ↪o A) → ℝ),
        ∃ (U : Finset A) (σ : Fin s → (Fin D ↪o U) → ℝ),
          Fintype.card A ≤ towerNat (max 1 (stageATowerHeight D l)) (C * U.card) ∧
          (1 ≤ Fintype.card A → 1 ≤ U.card) ∧
          (∀ i : Fin s, TupleEquiv (restrictTupleFun (φ i) U) (σ i)) ∧
          ∀ (i : Fin s) (k : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ l),
            ∃ τ : SeqType, HasKMProperty k k hk1 le_rfl (hkl.trans hlD) τ (σ i) := by
  intro l; induction l with
  | zero =>
    intro _; exact ⟨1, le_rfl, fun A _ _ φ ↦ ⟨Finset.univ, fun i ↦ restrictTupleFun (φ i) _,
      by simp [stageATowerHeight], by simp, fun _ ↦ TupleEquiv.refl _, fun _ _ _ _ ↦ by omega⟩⟩
  | succ l ih =>
    intro hl1D; rcases eq_or_lt_of_le (Nat.zero_le l) with rfl | hl_pos
    · obtain ⟨C₀, hC₀, hstep⟩ := exists_stageA_step hD hl1D s
      refine ⟨C₀, hC₀, fun A _ _ φ ↦ ?_⟩
      obtain ⟨U, σ, hcard, hpos, hteq, hkm⟩ := hstep A φ (fun _ _ _ _ ↦ by omega)
      rw [show stageATowerHeight D 1 = 2 * D + 1 by simp [stageATowerHeight],
        max_eq_right (by omega)]
      exact ⟨U, σ, by simpa using hcard, hpos, hteq, hkm⟩
    · obtain ⟨C₁, _, hprev⟩ := ih (Nat.le_of_succ_le hl1D)
      obtain ⟨C₂, hC₂, hstep⟩ := exists_stageA_step hD hl1D s
      have hge : 2 * D + 1 ≤ ∑ j ∈ Finset.range l, (2 * D + 1 - j) := by
        simpa using Finset.single_le_sum (f := fun j ↦ 2 * D + 1 - j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr hl_pos)
      have hs := Finset.sum_range_succ (fun j ↦ 2 * D + 1 - j) l
      have hH : 2 ≤ stageATowerHeight D l ∧
          stageATowerHeight D (l + 1) = stageATowerHeight D l + (2 * D + 1 - l) - 1 := by
        dsimp [stageATowerHeight] at *; exact ⟨by omega, by rw [hs]; omega⟩
      refine ⟨(C₁ + 1) * C₂, Nat.mul_pos (Nat.succ_pos _) hC₂, fun A _ _ φ ↦ ?_⟩
      obtain ⟨U₁, σ₁, hA_U₁, hpos_U₁, hteq_U₁, hkm_U₁⟩ := hprev A φ
      obtain ⟨U₂_sub, σ₂, hU₁_U₂, hpos_U₂, hteq_U₂, hkm_U₂⟩ := hstep U₁ σ₁ hkm_U₁
      obtain ⟨isoU, hU₂_card, hemb_comm⟩ :=
        map_orderEmbedding_finset_iso (finsetSubtypeEmb U₁) U₂_sub
      refine ⟨U₂_sub.map (finsetSubtypeEmb U₁).toEmbedding,
        fun i x ↦ σ₂ i (x.trans isoU.toOrderEmbedding), ?_,
        fun hA1 ↦ hU₂_card ▸ hpos_U₂ (by simpa using hpos_U₁ hA1), fun i ↦ ?_,
        fun i k hk1 hkl1 ↦ let ⟨τ, hτ⟩ := hkm_U₂ i k hk1 hkl1; ⟨τ, hτ.comp_orderEmbedding _⟩⟩
      · by_cases hA0 : Fintype.card A = 0; · rw [hA0]; exact Nat.zero_le _
        have hU₂_pos : 1 ≤ U₂_sub.card :=
          hpos_U₂ (by rw [Fintype.card_coe]; exact hpos_U₁ (Nat.pos_of_ne_zero hA0))
        rw [max_eq_right (by omega : 1 ≤ stageATowerHeight D l)] at hA_U₁
        rw [Fintype.card_coe] at hU₁_U₂
        have h3 := hA_U₁.trans (towerNat_mono_right ((Nat.mul_le_mul_left C₁ hU₁_U₂).trans
          (mul_towerNat_le (by omega : 2 ≤ 2 * D + 1 - l) (Nat.mul_pos hC₂ hU₂_pos))))
        rw [towerNat_towerNat (by omega) (by omega), ← hH.2,
          ← max_eq_right (by omega : 1 ≤ stageATowerHeight D (l + 1))] at h3
        simpa only [hU₂_card, mul_assoc] using h3
      · rw [← restrictTupleFun_trans_iso (φ i) (restrictTupleFun (φ i) U₁)
            (fun _ ↦ restrictTupleFun_apply _ _ _) hemb_comm]
        exact (((hteq_U₁ i).restrictTupleFun U₂_sub).trans (hteq_U₂ i)).comp_orderEmbedding _

/-- Stage A diagonal regularization: iterating `exists_stageA_step` `D` times yields `U ⊆ A` and
`σ : Fin s → (Fin D ↪o U) → ℝ` with `Fintype.card A ≤ towerNat (expSepTowerHeight D) (C * U.card)`
and `HasKMProperty k k` for all `1 ≤ k ≤ D`. -/
theorem exists_stageA_diagonal {D : ℕ} (hD : 1 ≤ D) (s : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (A : Type*) [Fintype A] [LinearOrder A] (φ : Fin s → (Fin D ↪o A) → ℝ),
        ∃ (U : Finset A) (σ : Fin s → (Fin D ↪o U) → ℝ),
          Fintype.card A ≤ towerNat (expSepTowerHeight D) (C * U.card) ∧
          (1 ≤ Fintype.card A → 1 ≤ U.card) ∧
          (∀ i : Fin s, TupleEquiv (restrictTupleFun (φ i) U) (σ i)) ∧
          ∀ (i : Fin s) (k : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D),
            ∃ τ : SeqType, HasKMProperty k k hk1 le_rfl hkD τ (σ i) := by
  obtain ⟨C, hC, hpref⟩ := exists_stageA_prefix hD s D le_rfl
  refine ⟨C, hC, fun A _ _ φ ↦ ?_⟩; obtain ⟨U, σ, hcard, hpos, hteq, hkm⟩ := hpref A φ
  have h2 := two_mul_sum_range_sub D hD
  have hmul : D * (3 * D + 3) = D * (3 * D + 1) + 2 * D := by ring
  have hev : D * (3 * D + 1) % 2 = 0 := by
    rcases Nat.even_or_odd D with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> omega
  have hEq : stageATowerHeight D D = expSepTowerHeight D := by
    dsimp [stageATowerHeight, expSepTowerHeight]; omega
  rw [hEq, max_eq_right (by dsimp [expSepTowerHeight]; omega)] at hcard
  exact ⟨U, σ, hcard, hpos, hteq, hkm⟩

end StageAIteration

/-! ### Stage B (Claim 5.3): off-diagonal `(k, m) → (k + 1, m)` thinning -/

section StageBThinning

/-- Output sequence type `nextKMSeqType τ_k1 τ_km` for the `(k + 1, m)` step of Claim 5.3 from
types `τ_{k+1}` at `(k + 1, k + 1)` and `τ_km` at `(k, m)`. -/
def nextKMSeqType (τ_k1 τ_km : SeqType) : SeqType :=
  match τ_k1, τ_km with
  | .T1, .T1 | .T1, .T3 | .T2, .T1 | .T2, .T3 => .T1
  | .T1, .T2 | .T1, .T4 | .T2, .T2 | .T2, .T4 => .T2
  | .T3, .T1 | .T3, .T3 | .T4, .T1 | .T4, .T3 => .T3
  | .T3, .T2 | .T3, .T4 | .T4, .T2 | .T4, .T4 => .T4

/-- Definitional unfolding of `nextKMSeqType`. -/
theorem nextKMSeqType_def (τ_k1 τ_km : SeqType) :
    nextKMSeqType τ_k1 τ_km =
      match τ_k1, τ_km with
      | .T1, .T1 | .T1, .T3 | .T2, .T1 | .T2, .T3 => .T1
      | .T1, .T2 | .T1, .T4 | .T2, .T2 | .T2, .T4 => .T2
      | .T3, .T1 | .T3, .T3 | .T4, .T1 | .T4, .T3 => .T3
      | .T3, .T2 | .T3, .T4 | .T4, .T2 | .T4, .T4 => .T4 := by rfl

private def seqSignRel (τ : SeqType) (u : ℝ) : Prop :=
  match τ with | .T1 | .T2 => 0 ≤ u | .T3 | .T4 => 0 ≤ -u

private def seqScaledRel (c : ℝ) (τ : SeqType) (u v : ℝ) : Prop :=
  match τ with
  | .T1 => 0 ≤ u ∧ 0 ≤ v ∧ c * u ≤ v | .T2 => 0 ≤ u ∧ 0 ≤ v ∧ c * v ≤ u
  | .T3 => 0 ≤ -u ∧ 0 ≤ -v ∧ c * (-u) ≤ -v | .T4 => 0 ≤ -u ∧ 0 ≤ -v ∧ c * (-v) ≤ -u

private lemma nextKMSeqType_ineq (τ_k1 τ_km : SeqType) {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : ℝ}
    (hX1 : X₁ = Y₁ - Z₁) (hX2 : X₂ = Y₂ - Z₂) (hk1 : seqScaledRel 2 τ_k1 Z₁ Y₁)
    (hk2 : seqScaledRel 2 τ_k1 Z₂ Y₂) (hkm : seqScaledRel 4 τ_km X₁ X₂) :
    seqScaledRel 2 (nextKMSeqType τ_k1 τ_km)
      (match τ_k1 with | .T1 | .T3 => Y₁ | .T2 | .T4 => Z₁)
      (match τ_k1 with | .T1 | .T3 => Y₂ | .T2 | .T4 => Z₂) := by
  cases τ_k1 <;> cases τ_km <;> simp only [nextKMSeqType, seqScaledRel] at hk1 hk2 hkm ⊢ <;>
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma nextKMSeqType_single (τ_k1 τ_km : SeqType) {Z Y : ℝ} (hk : seqScaledRel 2 τ_k1 Z Y) :
    seqSignRel (nextKMSeqType τ_k1 τ_km) (match τ_k1 with | .T1 | .T3 => Y | .T2 | .T4 => Z) := by
  cases τ_k1 <;> cases τ_km <;> simp only [nextKMSeqType, seqScaledRel, seqSignRel] at hk ⊢ <;>
    linarith

private lemma seqSignRel_of_wex {A : Type*} [LinearOrder A] {τ : SeqType} {f : A → ℝ}
    (hf : IsWeaklyExponentialSeq τ f) (x : A) : seqSignRel τ (f x) := by
  cases τ with
  | T1 => exact (isExponentialSeq_iff.mp (isWeaklyExponentialSeq_T1_iff.mp hf)).1 x
  | T2 => exact (isWeaklyExponentialSeq_T2_iff.mp hf).1 x
  | T3 => exact (isExponentialSeq_iff.mp (isWeaklyExponentialSeq_T3_iff.mp hf)).1 x
  | T4 => exact (isWeaklyExponentialSeq_T4_iff.mp hf).1 x

private lemma seqScaledRel_2_of_wex {A : Type*} [LinearOrder A] {τ : SeqType} {f : A → ℝ}
    (hf : IsWeaklyExponentialSeq τ f) {x₁ x₂ : A} (hlt : x₁ < x₂) :
    seqScaledRel 2 τ (f x₁) (f x₂) := by
  have h1 := seqSignRel_of_wex hf x₁; have h2 := seqSignRel_of_wex hf x₂
  cases τ with
  | T1 => exact ⟨h1, h2, (isExponentialSeq_iff.mp (isWeaklyExponentialSeq_T1_iff.mp hf)).2 hlt⟩
  | T2 => exact ⟨h1, h2, (isWeaklyExponentialSeq_T2_iff.mp hf).2 hlt⟩
  | T3 => exact ⟨h1, h2, (isExponentialSeq_iff.mp (isWeaklyExponentialSeq_T3_iff.mp hf)).2 hlt⟩
  | T4 => exact ⟨h1, h2, (isWeaklyExponentialSeq_T4_iff.mp hf).2 hlt⟩

private lemma seqScaledRel_4_of_wex {A : Type*} [LinearOrder A] {τ : SeqType} {f : A → ℝ}
    (hf : IsWeaklyExponentialSeq τ f) {x₁ x₂ : A} (hgap : ∃ z : A, x₁ < z ∧ z < x₂) :
    seqScaledRel 4 τ (f x₁) (f x₂) := by
  have h1 := seqSignRel_of_wex hf x₁; have h2 := seqSignRel_of_wex hf x₂
  cases τ with
  | T1 => exact ⟨h1, h2, hf.four_mul_le_T1 hgap⟩ | T2 => exact ⟨h1, h2, hf.four_mul_le_T2 hgap⟩
  | T3 => exact ⟨h1, h2, hf.four_mul_le_T3 hgap⟩ | T4 => exact ⟨h1, h2, hf.four_mul_le_T4 hgap⟩

private lemma isWeaklyExponentialSeq_of_pair {A : Type*} [LinearOrder A] (τ : SeqType)
    (val : A → ℝ) (hpair : ∀ ⦃b₁ b₂ : A⦄, b₁ < b₂ → seqScaledRel 2 τ (val b₁) (val b₂))
    (hsingle : ∀ b : A, (∀ b' : A, b' = b) → seqSignRel τ (val b)) :
    IsWeaklyExponentialSeq τ val := by
  have h0 : ∀ b : A, seqSignRel τ (val b) := fun b ↦ by
    by_cases hss : ∀ b' : A, b' = b; · exact hsingle b hss
    push Not at hss; rcases hss with ⟨b', hne⟩
    rcases lt_or_gt_of_ne hne with h | h <;> cases τ <;>
      (first | exact (hpair h).2.1 | exact (hpair h).1)
  cases τ with
  | T1 =>
    exact isWeaklyExponentialSeq_T1_iff.mpr
      (isExponentialSeq_iff.mpr ⟨h0, fun _ _ h ↦ (hpair h).2.2⟩)
  | T2 => exact isWeaklyExponentialSeq_T2_iff.mpr ⟨h0, fun _ _ h ↦ (hpair h).2.2⟩
  | T3 =>
    exact isWeaklyExponentialSeq_T3_iff.mpr
      (isExponentialSeq_iff.mpr ⟨h0, fun _ _ h ↦ (hpair h).2.2⟩)
  | T4 => exact isWeaklyExponentialSeq_T4_iff.mpr ⟨h0, fun _ _ h ↦ (hpair h).2.2⟩

private def oddInteriorFin (N : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun x : Fin N ↦ x.1 % 2 = 1 ∧ x.1 + 1 < N

/-- Thinned odd-interior subset of a finite linear order `W`, retaining every second element after
removing the minimum and maximum elements (`Fintype.card W ≤ 4 * (oddInteriorSet W).card` when
`3 ≤ Fintype.card W`). -/
noncomputable def oddInteriorSet (W : Type*) [Fintype W] [LinearOrder W] : Finset W :=
  (oddInteriorFin (Fintype.card W)).map
    (Fintype.orderIsoFinOfCardEq W rfl).toOrderEmbedding.toEmbedding

/-- Definitional unfolding of `oddInteriorSet`. -/
theorem oddInteriorSet_def (W : Type*) [Fintype W] [LinearOrder W] :
    oddInteriorSet W =
      (Finset.univ.filter fun x : Fin (Fintype.card W) ↦
        x.1 % 2 = 1 ∧ x.1 + 1 < Fintype.card W).map
        (Fintype.orderIsoFinOfCardEq W rfl).toOrderEmbedding.toEmbedding := by rfl

/-- Cardinality bounds for `oddInteriorSet W` when `3 ≤ Fintype.card W`. -/
theorem card_oddInteriorSet_bounds (W : Type*) [Fintype W] [LinearOrder W]
    (hW : 3 ≤ Fintype.card W) :
    1 ≤ (oddInteriorSet W).card ∧ Fintype.card W ≤ 4 * (oddInteriorSet W).card := by
  set N := Fintype.card W; let k := (N - 1) / 2
  let f : Fin k ↪ Fin N :=
    { toFun := fun j ↦ ⟨2 * j.1 + 1, by have := j.isLt; dsimp [k] at this; omega⟩
      inj' := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega) }
  have hc : k ≤ (oddInteriorFin N).card := by
    have hsub : Finset.univ.map f ⊆ oddInteriorFin N := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩; have := j.isLt; dsimp [k] at this
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (2 * j.1 + 1) % 2 = 1; omega,
        by change 2 * j.1 + 1 + 1 < N; omega⟩
    simpa using Finset.card_le_card hsub
  simpa [oddInteriorSet, oddInteriorFin, N, Finset.card_map] using
    (⟨(by dsimp [k]; omega : 1 ≤ k).trans hc, by dsimp [k] at hc; omega⟩ :
      1 ≤ (oddInteriorFin N).card ∧ N ≤ 4 * (oddInteriorFin N).card)

private lemma oddInteriorFin_gap_and_succ {N : ℕ} {x y : oddInteriorFin N} (hxy : x < y) :
    ∃ z : Fin N, x.1 < z ∧ z < y.1 := by
  have hx := (Finset.mem_filter.mp x.2).2.2; have hlt : x.1.1 < y.1.1 := hxy
  refine ⟨⟨x.1.1 + 1, hx⟩, Fin.lt_def.mpr (Nat.lt_succ_self _), Fin.lt_def.mpr ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with _ | hgt
  · have := (Finset.mem_filter.mp x.2).2.1; have := (Finset.mem_filter.mp y.2).2.1; omega
  · exact hgt

private lemma midTupleEmb_lt_of {W : Type*} [LinearOrder W] {p q n : ℕ} (hn : p + 1 + q = n)
    (a : Fin p ↪o W) (b : W) (c : Fin q ↪o W) (hab : ∀ i, a i < b) (hbc : ∀ j, b < c j)
    {d : W} (had : ∀ i, a i < d) (hbd : b < d) (hcd : ∀ j, c j < d) (idx : Fin n) :
    midTupleEmb hn a b c hab hbc idx < d := by
  by_cases h1 : idx.1 < p; · rw [midTupleEmb_apply_lt hn a b c hab hbc h1]; exact had _
  by_cases h2 : idx.1 = p; · rw [midTupleEmb_apply_eq hn a b c hab hbc h2]; exact hbd
  rw [midTupleEmb_apply_gt hn a b c hab hbc (by omega)]; exact hcd _

private lemma midTupleEmb_gt_of {W : Type*} [LinearOrder W] {p q n : ℕ} (hn : p + 1 + q = n)
    (a : Fin p ↪o W) (b : W) (c : Fin q ↪o W) (hab : ∀ i, a i < b) (hbc : ∀ j, b < c j)
    {x : W} (hxa : ∀ i, x < a i) (hxb : x < b) (hxc : ∀ j, x < c j) (idx : Fin n) :
    x < midTupleEmb hn a b c hab hbc idx := by
  by_cases h1 : idx.1 < p; · rw [midTupleEmb_apply_lt hn a b c hab hbc h1]; exact hxa _
  by_cases h2 : idx.1 = p; · rw [midTupleEmb_apply_eq hn a b c hab hbc h2]; exact hxb
  rw [midTupleEmb_apply_gt hn a b c hab hbc (by omega)]; exact hxc _

private lemma consOrderEmb_gt_of {W : Type*} [LinearOrder W] {r : ℕ} {x d : W} {e : Fin r ↪o W}
    (hde : ∀ j, d < e j) (hxd : x < d) (hxe : ∀ j, x < e j) (j : Fin (r + 1)) :
    x < consOrderEmb d e hde j := by
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨q, rfl⟩
  · rw [consOrderEmb_zero]; exact hxd
  · rw [consOrderEmb_succ]; exact hxe q

private lemma midTupleEmb_assoc {W : Type*} [LinearOrder W] {p q r n₁ n₂ n : ℕ}
    (h1 : p + 1 + q = n₁) (h2 : q + 1 + r = n₂) (hnL : n₁ + 1 + r = n) (hnR : p + 1 + n₂ = n)
    (a : Fin p ↪o W) (b : W) (c : Fin q ↪o W) (d : W) (e : Fin r ↪o W)
    (hab : ∀ i, a i < b) (hbc : ∀ j, b < c j) (hbd : b < d) (hcd : ∀ j, c j < d)
    (hde : ∀ s, d < e s) :
    midTupleEmb hnL (midTupleEmb h1 a b c hab hbc) d e
        (midTupleEmb_lt_of h1 a b c hab hbc (fun i ↦ (hab i).trans hbd) hbd hcd) hde =
      midTupleEmb hnR a b (midTupleEmb h2 c d e hcd hde) hab
        (midTupleEmb_gt_of h2 c d e hcd hde hbc hbd (fun s ↦ hbd.trans (hde s))) := by
  refine RelEmbedding.ext fun idx ↦ ?_
  by_cases hlt1 : idx.1 < p
  · rw [midTupleEmb_apply_lt hnL _ _ _ _ _ (by omega : idx.1 < n₁),
      midTupleEmb_apply_lt h1 a b c hab hbc hlt1, midTupleEmb_apply_lt hnR _ _ _ _ _ hlt1]
  by_cases heq1 : idx.1 = p
  · rw [midTupleEmb_apply_lt hnL _ _ _ _ _ (by omega : idx.1 < n₁),
      midTupleEmb_apply_eq h1 a b c hab hbc heq1, midTupleEmb_apply_eq hnR _ _ _ _ _ heq1]
  rw [midTupleEmb_apply_gt hnR _ _ _ _ _ (by omega : p < idx.1)]
  by_cases hlt2 : idx.1 < n₁
  · rw [midTupleEmb_apply_lt hnL _ _ _ _ _ hlt2,
      midTupleEmb_apply_gt h1 a b c hab hbc (by change p < idx.1; omega),
      midTupleEmb_apply_lt h2 c d e hcd hde (by omega : idx.1 - (p + 1) < q)]
  by_cases heq2 : idx.1 = n₁
  · rw [midTupleEmb_apply_eq hnL _ _ _ _ _ heq2,
      midTupleEmb_apply_eq h2 c d e hcd hde (by omega : idx.1 - (p + 1) = q)]
  rw [midTupleEmb_apply_gt hnL _ _ _ _ _ (by omega : n₁ < idx.1),
    midTupleEmb_apply_gt h2 c d e hcd hde (by omega : q < idx.1 - (p + 1))]
  exact congrArg e (Fin.ext (by change idx.1 - (n₁ + 1) = idx.1 - (p + 1) - (q + 1); omega))

private lemma fin_succAbove_val {n : ℕ} (p : Fin (n + 1)) (idx : Fin n) :
    (p.succAbove idx : ℕ) = if idx.1 < p.1 then idx.1 else idx.1 + 1 := by
  by_cases hlt : idx.1 < p.1
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hlt), Fin.val_castSucc]
    simp [hlt]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using not_lt.mp hlt), Fin.val_succ]
    simp [hlt]

private lemma partialEval_midTupleEmb_cons_step {W : Type*} [LinearOrder W] {D k : ℕ}
    (hk : k < D) (σ : (Fin D ↪o W) → ℝ) (pre : Fin k ↪o W) {d₁ d₂ : W} (hd12 : d₁ < d₂)
    (e : Fin (2 * D - (k + 1) - (k + 1)) ↪o W) (hpd1 : ∀ i, pre i < d₁) (hd2e : ∀ r, d₂ < e r) :
    partialEval k hk.le σ (midTupleEmb (by omega : k + 1 + ((2 * D - (k + 1) - (k + 1)) + 1) =
        2 * D - k) pre d₁ (consOrderEmb d₂ e hd2e) hpd1
        (consOrderEmb_gt_of hd2e hd12 (fun r ↦ hd12.trans (hd2e r)))) =
      partialEval (k + 1) hk σ (midTupleEmb (by omega : k + 1 + (2 * D - (k + 1) - (k + 1)) =
        2 * D - (k + 1)) pre d₂ e (fun i ↦ (hpd1 i).trans hd12) hd2e) -
      partialEval (k + 1) hk σ (midTupleEmb (by omega : k + 1 + (2 * D - (k + 1) - (k + 1)) =
        2 * D - (k + 1)) pre d₁ e hpd1 (fun r ↦ hd12.trans (hd2e r))) := by
  let z := midTupleEmb (by omega : k + 1 + ((2 * D - (k + 1) - (k + 1)) + 1) = 2 * D - k)
    pre d₁ (consOrderEmb d₂ e hd2e) hpd1
    (consOrderEmb_gt_of hd2e hd12 (fun r ↦ hd12.trans (hd2e r)))
  have hdrop : ∀ (p : Fin ((2 * D - (k + 1)) + 1)) (d : W) (hpd : ∀ i, pre i < d)
      (hde : ∀ r, d < e r), (p.1 = k ∧ d = d₂) ∨ (p.1 = k + 1 ∧ d = d₁) →
      subTuple (subTuple z (Fin.castOrderIso (by omega : _ = 2 * D - k)).toOrderEmbedding)
        (Fin.succAboveOrderEmb p) = midTupleEmb (by omega :
          k + 1 + (2 * D - (k + 1) - (k + 1)) = 2 * D - (k + 1)) pre d e hpd hde := by
    intro p d hpd hde hcase; ext idx
    rw [subTuple_apply, Fin.succAboveOrderEmb_apply, subTuple_apply,
      OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply]
    have hv := fin_succAbove_val p idx; have := idx.isLt; have := p.isLt; dsimp only [z]
    by_cases h1 : idx.1 < k
    · have hp : (p.succAbove idx : ℕ) = idx.1 := by
        rw [hv]; rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega
      rw [midTupleEmb_apply_lt _ pre d e hpd hde h1,
        midTupleEmb_apply_lt _ pre _ _ _ _ (by simp [hp, h1])]
      exact congrArg pre (Fin.ext (by simp [hp]))
    by_cases h2 : idx.1 = k
    · rw [midTupleEmb_apply_eq _ pre d e hpd hde h2]
      rcases hcase with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
      · have hpv : (p.succAbove idx : ℕ) = k + 1 := by rw [hv, hp, h2]; split_ifs <;> omega
        rw [midTupleEmb_apply_gt _ pre _ _ _ _ (by simp [hpv])]
        conv_lhs => rw [show (⟨_, _⟩ : Fin _) = (0 : Fin (2 * D - (k + 1) - (k + 1) + 1)) from
          Fin.ext (by change (p.succAbove idx : ℕ) - (k + 1) = 0; omega), consOrderEmb_zero]
      · have hpv : (p.succAbove idx : ℕ) = k := by rw [hv, hp, h2]; split_ifs <;> omega
        rw [midTupleEmb_apply_eq _ pre _ _ _ _ (by simp [hpv])]
    have hp : (p.succAbove idx : ℕ) = idx.1 + 1 := by
      rw [hv]; rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega
    rw [midTupleEmb_apply_gt _ pre d e hpd hde (by omega),
      midTupleEmb_apply_gt _ pre _ _ _ _ (by simp [hp]; omega)]
    conv_lhs => rw [show (⟨_, _⟩ : Fin _) =
        (⟨idx.1 - (k + 1), by omega⟩ : Fin (2 * D - (k + 1) - (k + 1))).succ from
      Fin.ext (by change (p.succAbove idx : ℕ) - (k + 1) = idx.1 - (k + 1) + 1; omega),
      consOrderEmb_succ]
  rw [partialEval_step hk σ z, hdrop ⟨k, by omega⟩ d₂ _ hd2e (Or.inl ⟨rfl, rfl⟩),
    hdrop ⟨k + 1, by omega⟩ d₁ _ _ (Or.inr ⟨rfl, rfl⟩)]

private lemma thin_k1_pair {W : Type*} [LinearOrder W] {D k m : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) (hk : k < D) (τ_k1 : SeqType) {σ : (Fin D ↪o W) → ℝ}
    (hk1 : HasKMProperty (k + 1) (k + 1) (by omega) le_rfl hk τ_k1 σ)
    (a : Fin (m - 1) ↪o W) (b : W) (c : Fin (k - m) ↪o W) {d₁ d₂ : W} (hd12 : d₁ < d₂)
    (e : Fin (2 * D - (k + 1) - (k + 1)) ↪o W) (hab : ∀ i, a i < b) (hbc : ∀ j, b < c j)
    (hbd1 : b < d₁) (hcd1 : ∀ j, c j < d₁) (hd2e : ∀ r, d₂ < e r) :
    let hk_len : (k - m) + 1 + (2 * D - (k + 1) - (k + 1)) = 2 * D - (k + 1) - m := by omega
    let suf₁ := midTupleEmb hk_len c d₁ e hcd1 (fun r ↦ hd12.trans (hd2e r))
    let suf₂ := midTupleEmb hk_len c d₂ e (fun j ↦ (hcd1 j).trans hd12) hd2e
    seqScaledRel 2 τ_k1
      (partialEval (k + 1) hk σ (midTupleEmb (by omega) a b suf₁ hab
        (midTupleEmb_gt_of _ _ _ _ _ _ hbc hbd1 (fun r ↦ hbd1.trans (hd12.trans (hd2e r))))))
      (partialEval (k + 1) hk σ (midTupleEmb (by omega) a b suf₂ hab
        (midTupleEmb_gt_of _ _ _ _ _ _ hbc (hbd1.trans hd12)
          (fun r ↦ (hbd1.trans hd12).trans (hd2e r))))) := by
  intro hk_len suf₁ suf₂
  let pre := midTupleEmb (by omega : (m - 1) + 1 + (k - m) = k) a b c hab hbc
  let hpd1 := midTupleEmb_lt_of (by omega : (m - 1) + 1 + (k - m) = k) a b c hab hbc
    (fun i ↦ (hab i).trans hbd1) hbd1 hcd1
  have hm_k1 : (m - 1) + 1 + (2 * D - (k + 1) - m) = 2 * D - (k + 1) := by omega
  have h1 := midTupleEmb_assoc (by omega : (m - 1) + 1 + (k - m) = k) hk_len
    (by omega : k + 1 + (2 * D - (k + 1) - (k + 1)) = 2 * D - (k + 1)) hm_k1
    a b c d₁ e hab hbc hbd1 hcd1 (fun r ↦ hd12.trans (hd2e r))
  have h2 := midTupleEmb_assoc (by omega : (m - 1) + 1 + (k - m) = k) hk_len
    (by omega : k + 1 + (2 * D - (k + 1) - (k + 1)) = 2 * D - (k + 1)) hm_k1
    a b c d₂ e hab hbc (hbd1.trans hd12) (fun j ↦ (hcd1 j).trans hd12) hd2e
  rw [show midTupleEmb hm_k1 a b suf₁ hab _ = _ from rfl, ← h1,
    show midTupleEmb hm_k1 a b suf₂ hab _ = _ from rfl, ← h2]
  exact seqScaledRel_2_of_wex (hasKMProperty_iff.mp hk1 pre e)
    (x₁ := ⟨d₁, hpd1, fun r ↦ hd12.trans (hd2e r)⟩)
    (x₂ := ⟨d₂, fun i ↦ (hpd1 i).trans hd12, hd2e⟩) hd12

private lemma thin_pair_ineq {W : Type*} [LinearOrder W] {D k m : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) (hk : k < D) (τ_k1 τ_km : SeqType) {σ : (Fin D ↪o W) → ℝ}
    (hk1 : HasKMProperty (k + 1) (k + 1) (by omega) le_rfl hk τ_k1 σ)
    (hkm : HasKMProperty k m hm hmk hk.le τ_km σ)
    (a : Fin (m - 1) ↪o W) {b₁ b_mid b₂ : W} (hb1m : b₁ < b_mid) (hmb2 : b_mid < b₂)
    (c : Fin (k - m) ↪o W) {d₁ d₂ : W} (hd12 : d₁ < d₂)
    (e : Fin (2 * D - (k + 1) - (k + 1)) ↪o W) (hab1 : ∀ i, a i < b₁) (hb2c : ∀ j, b₂ < c j)
    (hb2d1 : b₂ < d₁) (hcd1 : ∀ j, c j < d₁) (hd2e : ∀ r, d₂ < e r) :
    let hb12 := hb1m.trans hmb2; let hab2 := fun i ↦ (hab1 i).trans hb12
    let hb1c := fun j ↦ hb12.trans (hb2c j); let hb1d1 := hb12.trans hb2d1
    let hk_len : (k - m) + 1 + (2 * D - (k + 1) - (k + 1)) = 2 * D - (k + 1) - m := by omega
    let suf₁ := midTupleEmb hk_len c d₁ e hcd1 (fun r ↦ hd12.trans (hd2e r))
    let suf₂ := midTupleEmb hk_len c d₂ e (fun j ↦ (hcd1 j).trans hd12) hd2e
    let val := fun b suf hab hgt ↦ partialEval (k + 1) hk σ (midTupleEmb (by omega) a b suf hab hgt)
    seqScaledRel 2 (nextKMSeqType τ_k1 τ_km)
      (match τ_k1 with
       | .T1 | .T3 => val b₁ suf₂ hab1 (midTupleEmb_gt_of _ _ _ _ _ _ hb1c (hb1d1.trans hd12)
           (fun r ↦ (hb1d1.trans hd12).trans (hd2e r)))
       | .T2 | .T4 => val b₁ suf₁ hab1 (midTupleEmb_gt_of _ _ _ _ _ _ hb1c hb1d1
           (fun r ↦ hb1d1.trans (hd12.trans (hd2e r)))))
      (match τ_k1 with
       | .T1 | .T3 => val b₂ suf₂ hab2 (midTupleEmb_gt_of _ _ _ _ _ _ hb2c (hb2d1.trans hd12)
           (fun r ↦ (hb2d1.trans hd12).trans (hd2e r)))
       | .T2 | .T4 => val b₂ suf₁ hab2 (midTupleEmb_gt_of _ _ _ _ _ _ hb2c hb2d1
           (fun r ↦ hb2d1.trans (hd12.trans (hd2e r))))) := by
  intro hb12 hab2 hb1c hb1d1 hk_len suf₁ suf₂ val
  let e2 := consOrderEmb d₂ e hd2e
  have hcd12 := consOrderEmb_gt_of hd2e hd12 (fun r ↦ hd12.trans (hd2e r))
  let suf6 := midTupleEmb (by omega : (k - m) + 1 + ((2 * D - (k + 1) - (k + 1)) + 1) =
    2 * D - k - m) c d₁ e2 hcd1 hcd12
  have mk_X : ∀ (b : W) (hab : ∀ i, a i < b) (hbc : ∀ j, b < c j) (hbd1 : b < d₁)
      (hbc6 : ∀ j, b < suf6 j) (s2gt : ∀ j, b < suf₂ j) (s1gt : ∀ j, b < suf₁ j),
      partialEval k hk.le σ (midTupleEmb (by omega) a b suf6 hab hbc6) =
        val b suf₂ hab s2gt - val b suf₁ hab s1gt := fun b hab hbc hbd1 hbc6 s2gt s1gt ↦ by
    have hm_k6 : (m - 1) + 1 + (2 * D - k - m) = 2 * D - k := by omega
    have hm_k1 : (m - 1) + 1 + (2 * D - (k + 1) - m) = 2 * D - (k + 1) := by omega
    have h1 := midTupleEmb_assoc (by omega : (m - 1) + 1 + (k - m) = k) hk_len
      (by omega : k + 1 + (2 * D - (k + 1) - (k + 1)) = 2 * D - (k + 1)) hm_k1
      a b c d₁ e hab hbc hbd1 hcd1 (fun r ↦ hd12.trans (hd2e r))
    have h2 := midTupleEmb_assoc (by omega : (m - 1) + 1 + (k - m) = k) hk_len
      (by omega : k + 1 + (2 * D - (k + 1) - (k + 1)) = 2 * D - (k + 1)) hm_k1
      a b c d₂ e hab hbc (hbd1.trans hd12) (fun j ↦ (hcd1 j).trans hd12) hd2e
    have h6 := midTupleEmb_assoc (by omega : (m - 1) + 1 + (k - m) = k)
      (by omega : (k - m) + 1 + ((2 * D - (k + 1) - (k + 1)) + 1) = 2 * D - k - m)
      (by omega : k + 1 + ((2 * D - (k + 1) - (k + 1)) + 1) = 2 * D - k) hm_k6
      a b c d₁ e2 hab hbc hbd1 hcd1 hcd12
    rw [show midTupleEmb hm_k6 a b suf6 hab hbc6 = _ from rfl, ← h6]; dsimp only [val]
    rw [show midTupleEmb hm_k1 a b suf₂ hab s2gt = _ from rfl, ← h2,
      show midTupleEmb hm_k1 a b suf₁ hab s1gt = _ from rfl, ← h1]
    exact partialEval_midTupleEmb_cons_step hk σ _ hd12 e
      (midTupleEmb_lt_of _ a b c hab hbc (fun i ↦ (hab i).trans hbd1) hbd1 hcd1) hd2e
  let xb₁ : {x : W // (∀ i, a i < x) ∧ (∀ j, x < suf6 j)} := ⟨b₁, hab1, midTupleEmb_gt_of _ c d₁
    e2 hcd1 hcd12 hb1c hb1d1 (consOrderEmb_gt_of hd2e (hb1d1.trans hd12)
      (fun r ↦ (hb1d1.trans hd12).trans (hd2e r)))⟩
  let xb₂ : {x : W // (∀ i, a i < x) ∧ (∀ j, x < suf6 j)} := ⟨b₂, hab2, midTupleEmb_gt_of _ c d₁
    e2 hcd1 hcd12 hb2c hb2d1 (consOrderEmb_gt_of hd2e (hb2d1.trans hd12)
      (fun r ↦ (hb2d1.trans hd12).trans (hd2e r)))⟩
  have hres := nextKMSeqType_ineq τ_k1 τ_km (mk_X b₁ hab1 hb1c hb1d1 xb₁.2.2 _ _)
    (mk_X b₂ hab2 hb2c hb2d1 xb₂.2.2 _ _)
    (thin_k1_pair hm hmk hk τ_k1 hk1 a b₁ c hd12 e hab1 hb1c hb1d1 hcd1 hd2e)
    (thin_k1_pair hm hmk hk τ_k1 hk1 a b₂ c hd12 e hab2 hb2c hb2d1 hcd1 hd2e)
    (seqScaledRel_4_of_wex (hasKMProperty_iff.mp hkm a suf6) (x₁ := xb₁) (x₂ := xb₂)
      ⟨⟨b_mid, fun i ↦ (hab1 i).trans hb1m, fun j ↦ hmb2.trans (xb₂.2.2 j)⟩, hb1m, hmb2⟩)
  cases τ_k1 <;> exact hres

/-- **Claim 5.3**: if `σ : (Fin D ↪o W) → ℝ` satisfies `HasKMProperty` at `(k + 1, k + 1)` of
type `τ_k1` and at `(k, m)` of type `τ_km` (`1 ≤ m ≤ k < D`), then on `oddInteriorSet W`, `σ`
satisfies `HasKMProperty (k + 1) m` of type `nextKMSeqType τ_k1 τ_km`. -/
theorem hasKMProperty_thinInterior {W : Type*} [Fintype W] [LinearOrder W] {D k m : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) (hk : k < D) {τ_k1 τ_km : SeqType} {σ : (Fin D ↪o W) → ℝ}
    (hk1 : HasKMProperty (k + 1) (k + 1) (by omega) le_rfl hk τ_k1 σ)
    (hkm : HasKMProperty k m hm hmk hk.le τ_km σ) :
    HasKMProperty (k + 1) m hm (by omega) hk (nextKMSeqType τ_k1 τ_km)
      (restrictTupleFun σ (oddInteriorSet W)) := by
  set N := Fintype.card W; let eW : Fin N ≃o W := Fintype.orderIsoFinOfCardEq W rfl
  obtain ⟨isoV, _, hemb_comm⟩ :=
    map_orderEmbedding_finset_iso eW.toOrderEmbedding (oddInteriorFin N)
  let σN : (Fin D ↪o Fin N) → ℝ := fun x ↦ σ (x.trans eW.toOrderEmbedding)
  have hV_main : HasKMProperty (k + 1) m hm (by omega) hk (nextKMSeqType τ_k1 τ_km)
      (restrictTupleFun σN (oddInteriorFin N)) := by
    rw [hasKMProperty_iff]; intro a ce
    let c₀ : Fin (k - m) ↪o oddInteriorFin N :=
      OrderEmbedding.ofStrictMono (fun j ↦ ce ⟨j.1, by omega⟩) (fun _ _ h ↦ ce.strictMono h)
    let w₀ := ce ⟨k - m, by omega⟩
    let e₀ : Fin (2 * D - (k + 1) - (k + 1)) ↪o oddInteriorFin N :=
      OrderEmbedding.ofStrictMono (fun r ↦ ce ⟨k - m + 1 + r.1, by omega⟩)
        (fun _ _ h ↦ ce.strictMono (by change k - m + 1 + _ < k - m + 1 + _; have := h; omega))
    let emb := finsetSubtypeEmb (oddInteriorFin N)
    let a' := a.trans emb; let c' := c₀.trans emb; let w' := w₀.1; let e' := e₀.trans emb
    have hc'w' : ∀ j, c' j < w' := fun j ↦ by
      rw [RelEmbedding.trans_apply, finsetSubtypeEmb_apply]
      exact ce.strictMono (a := ⟨j.1, by omega⟩) (b := ⟨k - m, by omega⟩) (Fin.lt_def.mpr j.isLt)
    have hw'e' : ∀ r, w' < e' r := fun r ↦ by
      rw [RelEmbedding.trans_apply, finsetSubtypeEmb_apply]
      exact ce.strictMono (a := ⟨k - m, by omega⟩) (b := ⟨k - m + 1 + r.1, by omega⟩)
        (Fin.lt_def.mpr (by change k - m < k - m + 1 + r.1; omega))
    have hce_split : ce.trans emb = midTupleEmb (by omega :
        (k - m) + 1 + (2 * D - (k + 1) - (k + 1)) = 2 * D - (k + 1) - m) c' w' e' hc'w' hw'e' := by
      refine RelEmbedding.ext fun idx ↦ ?_; rw [RelEmbedding.trans_apply, finsetSubtypeEmb_apply]
      by_cases h1 : idx.1 < k - m
      · rw [midTupleEmb_apply_lt _ c' w' e' hc'w' hw'e' h1, RelEmbedding.trans_apply,
          finsetSubtypeEmb_apply]; rfl
      by_cases h2 : idx.1 = k - m
      · rw [midTupleEmb_apply_eq _ c' w' e' hc'w' hw'e' h2]
        exact congrArg (fun j ↦ (ce j).1) (Fin.ext h2)
      rw [midTupleEmb_apply_gt _ c' w' e' hc'w' hw'e' (by omega), RelEmbedding.trans_apply,
        finsetSubtypeEmb_apply]
      exact congrArg (fun j ↦ (ce j).1)
        (Fin.ext (by change idx.1 = (k - m) + 1 + (idx.1 - (k - m + 1)); omega))
    have ha_lift : ∀ {b : oddInteriorFin N}, (∀ i, a i < b) → ∀ i, a' i < b.1 := fun hb i ↦ by
      rw [RelEmbedding.trans_apply, finsetSubtypeEmb_apply]; exact hb i
    have hc_lift : ∀ {b : oddInteriorFin N}, (∀ j, b < ce j) →
        (∀ j, b.1 < c' j) ∧ b.1 < w' := fun hb ↦
      ⟨fun j ↦ by rw [RelEmbedding.trans_apply, finsetSubtypeEmb_apply]; exact hb ⟨j.1, by omega⟩,
       hb ⟨k - m, by omega⟩⟩
    let suf_w := midTupleEmb (by omega : (k - m) + 1 + (2 * D - (k + 1) - (k + 1)) =
      2 * D - (k + 1) - m) c' w' e' hc'w' hw'e'
    let val : {b : oddInteriorFin N // (∀ i, a i < b) ∧ (∀ j, b < ce j)} → ℝ := fun b ↦
      partialEval (k + 1) hk (restrictTupleFun σN (oddInteriorFin N))
        (midTupleEmb (by omega) a b.1 ce b.2.1 b.2.2)
    have hsplit : ∀ b, val b = partialEval (k + 1) hk σN (midTupleEmb (by omega) a' b.1.1 suf_w
        (ha_lift b.2.1) (midTupleEmb_gt_of _ c' w' e' hc'w' hw'e' (hc_lift b.2.2).1
          (hc_lift b.2.2).2 (fun r ↦ (hc_lift b.2.2).2.trans (hw'e' r)))) := fun b ↦ by
      dsimp only [val]; rw [partialEval_restrictTupleFun, midTupleEmb_trans]; congr 1; ext idx
      by_cases h1 : idx.1 < m - 1
      · rw [midTupleEmb_apply_lt _ _ _ _ _ _ h1, midTupleEmb_apply_lt _ _ _ _ _ _ h1]
      by_cases h2 : idx.1 = m - 1
      · rw [midTupleEmb_apply_eq _ _ _ _ _ _ h2, midTupleEmb_apply_eq _ _ _ _ _ _ h2,
          finsetSubtypeEmb_apply]
      rw [midTupleEmb_apply_gt _ _ _ _ _ _ (by omega),
        midTupleEmb_apply_gt _ _ _ _ _ _ (by omega), hce_split]
    have hd1_ex : ∀ b : {b : oddInteriorFin N // (∀ i, a i < b) ∧ (∀ j, b < ce j)},
        ∃ d₁ : Fin N, b.1.1 < d₁ ∧ (∀ j, c' j < d₁) ∧ d₁ < w' := fun b ↦ by
      rcases eq_or_lt_of_le (Nat.zero_le (k - m)) with hkm0 | _
      · have := (Finset.mem_filter.mp w₀.2).2.1; have := (Finset.mem_filter.mp b.1.2).2.1
        have : b.1.1.1 < w'.1 := b.2.2 ⟨k - m, by omega⟩
        exact ⟨⟨w'.1 - 1, by omega⟩, Fin.lt_def.mpr (by change b.1.1.1 < w'.1 - 1; omega),
          fun j ↦ Fin.elim0 (Fin.cast hkm0.symm j),
          Fin.lt_def.mpr (by change w'.1 - 1 < w'.1; omega)⟩
      · obtain ⟨d₁, hcl_d1, hd1_w⟩ := oddInteriorFin_gap_and_succ (ce.strictMono
          (a := ⟨k - m - 1, by omega⟩) (b := ⟨k - m, by omega⟩)
          (Fin.lt_def.mpr (by change k - m - 1 < k - m; omega)) : c₀ ⟨k - m - 1, by omega⟩ < w₀)
        have hceq : c' ⟨k - m - 1, by omega⟩ = (c₀ ⟨k - m - 1, by omega⟩).1 := by
          rw [RelEmbedding.trans_apply, finsetSubtypeEmb_apply]
        exact ⟨d₁, ((hc_lift b.2.2).1 ⟨k - m - 1, by omega⟩).trans (hceq.symm ▸ hcl_d1),
          fun j ↦ (OrderEmbedding.monotone c' (show j ≤ ⟨k - m - 1, by omega⟩ by
            change j.1 ≤ k - m - 1; omega)).trans_lt (hceq.symm ▸ hcl_d1), hd1_w⟩
    have hd2_ex : ∃ d₂ : Fin N, w' < d₂ ∧ ∀ r, d₂ < e' r := by
      rcases eq_or_lt_of_le (Nat.zero_le (D - k - 1)) with _ | _
      · exact ⟨⟨w'.1 + 1, (Finset.mem_filter.mp w₀.2).2.2⟩, Nat.lt_succ_self w'.1,
          fun r ↦ Fin.elim0 (Fin.cast (by omega) r)⟩
      · obtain ⟨d₂, hwd2, hd2e0⟩ := oddInteriorFin_gap_and_succ (ce.strictMono
          (a := ⟨k - m, by omega⟩) (b := ⟨k - m + 1 + 0, by omega⟩)
          (Fin.lt_def.mpr (by change k - m < k - m + 1 + 0; omega)) : w₀ < e₀ ⟨0, by omega⟩)
        have he0 : e' ⟨0, by omega⟩ = (e₀ ⟨0, by omega⟩).1 := by
          rw [RelEmbedding.trans_apply, finsetSubtypeEmb_apply]
        exact ⟨d₂, hwd2, fun r ↦
          hd2e0.trans_le (he0 ▸ OrderEmbedding.monotone e' (Nat.zero_le r.1))⟩
    have hk1N := hk1.comp_orderEmbedding eW.toOrderEmbedding
    have hkmN := hkm.comp_orderEmbedding eW.toOrderEmbedding
    refine isWeaklyExponentialSeq_of_pair (nextKMSeqType τ_k1 τ_km) val (fun b₁ b₂ hb12 ↦ ?_)
      (fun b _ ↦ ?_)
    · obtain ⟨b_mid, hbm1, hbm2⟩ := oddInteriorFin_gap_and_succ hb12
      by_cases hcase : τ_k1 = .T1 ∨ τ_k1 = .T3
      · obtain ⟨d₁, hbd2, hcd1, hd1w⟩ := hd1_ex b₂; rw [hsplit b₁, hsplit b₂]
        have hstep := thin_pair_ineq hm hmk hk τ_k1 τ_km hk1N hkmN a' hbm1 hbm2 c' hd1w e'
          (ha_lift b₁.2.1) (hc_lift b₂.2.2).1 hbd2 hcd1 hw'e'
        rcases hcase with rfl | rfl <;> exact hstep
      · obtain ⟨d₂, hwd2, hd2e⟩ := hd2_ex; rw [hsplit b₁, hsplit b₂]
        have hstep := thin_pair_ineq hm hmk hk τ_k1 τ_km hk1N hkmN a' hbm1 hbm2 c' hwd2 e'
          (ha_lift b₁.2.1) (hc_lift b₂.2.2).1 (hc_lift b₂.2.2).2 hc'w' hd2e
        cases τ_k1 <;> simp at hcase <;> exact hstep
    · by_cases hcase : τ_k1 = .T1 ∨ τ_k1 = .T3
      · obtain ⟨d₁, hbd1, hcd1, hd1w⟩ := hd1_ex b; rw [hsplit b]
        have hres := nextKMSeqType_single τ_k1 τ_km (thin_k1_pair hm hmk hk τ_k1 hk1N a' b.1.1 c'
          hd1w e' (ha_lift b.2.1) (hc_lift b.2.2).1 hbd1 hcd1 hw'e')
        rcases hcase with rfl | rfl <;> exact hres
      · obtain ⟨d₂, hwd2, hd2e⟩ := hd2_ex; rw [hsplit b]
        have hres := nextKMSeqType_single τ_k1 τ_km (thin_k1_pair hm hmk hk τ_k1 hk1N a' b.1.1 c'
          hwd2 e' (ha_lift b.2.1) (hc_lift b.2.2).1 (hc_lift b.2.2).2 hc'w' hd2e)
        cases τ_k1 <;> simp at hcase <;> exact hres
  exact hasKMProperty_cast rfl (restrictTupleFun_trans_iso σ σN (fun _ ↦ rfl) hemb_comm)
    (hV_main.comp_orderEmbedding isoV.toOrderEmbedding)

private lemma hasKMProperty_stageB_iter {D s : ℕ} (hD : 1 ≤ D) :
    ∀ (t : ℕ) (_ht : t ≤ D - 1), ∃ C : ℕ, 1 ≤ C ∧
      ∀ (U : Type*) [Fintype U] [LinearOrder U] (σ : Fin s → (Fin D ↪o U) → ℝ),
        (∀ (i : Fin s) (k : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D),
          ∃ τ : SeqType, HasKMProperty k k hk1 le_rfl hkD τ (σ i)) →
        ∃ V : Finset U, Fintype.card U ≤ C * V.card ∧ (1 ≤ Fintype.card U → 1 ≤ V.card) ∧
          ∀ (i : Fin s) (m : ℕ) (hm1 : 1 ≤ m) (hmD : m ≤ D), ∃ τ : SeqType,
            HasKMProperty (min D (m + t)) m hm1 (by omega) (min_le_left _ _) τ
              (restrictTupleFun (σ i) V) := by
  intro t; induction t with
  | zero =>
    intro _; exact ⟨1, le_rfl, fun U _ _ σ hdiag ↦ ⟨Finset.univ, by simp, by simp,
      fun i m hm1 hmD ↦ let ⟨τ, hτ⟩ := hdiag i m hm1 hmD
        ⟨τ, hasKMProperty_cast (min_eq_right hmD).symm rfl (hτ.restrictTupleFun Finset.univ)⟩⟩⟩
  | succ t ih =>
    intro ht1; obtain ⟨C₁, hC₁, hprev⟩ := ih (Nat.le_of_succ_le ht1)
    refine ⟨4 * C₁, Nat.mul_pos (by omega) hC₁, fun U _ _ σ hdiag ↦ ?_⟩
    obtain ⟨V₁, hU_V₁, hpos_V₁, hkm_V₁⟩ := hprev U σ hdiag
    by_cases hV₁3 : 3 ≤ V₁.card
    · let V₂_sub := oddInteriorSet V₁
      obtain ⟨isoV, hVcard, hemb_comm⟩ := map_orderEmbedding_finset_iso (finsetSubtypeEmb V₁) V₂_sub
      obtain ⟨hV₂_pos, hV₁_le⟩ := card_oddInteriorSet_bounds V₁ (by rwa [Fintype.card_coe])
      rw [Fintype.card_coe] at hV₁_le
      refine ⟨V₂_sub.map (finsetSubtypeEmb V₁).toEmbedding, hU_V₁.trans
        ((Nat.mul_le_mul_left C₁ hV₁_le).trans (by rw [← hVcard]; exact le_of_eq (by ring))),
        fun _ ↦ hVcard ▸ hV₂_pos, fun i m hm1 hmD ↦ ?_⟩
      have hfn := restrictTupleFun_trans_iso (σ i) (restrictTupleFun (σ i) V₁)
        (fun _ ↦ restrictTupleFun_apply _ _ _) hemb_comm
      by_cases hmtD : m + t < D
      · obtain ⟨τ_k1, hτ_k1⟩ := hdiag i (m + t + 1) (by omega) hmtD
        obtain ⟨τ_km, hτ_km⟩ := hkm_V₁ i m hm1 hmD
        exact ⟨nextKMSeqType τ_k1 τ_km, hasKMProperty_cast (min_eq_right (by omega :
            m + (t + 1) ≤ D)).symm hfn ((hasKMProperty_thinInterior hm1 (by omega) hmtD
            (hτ_k1.restrictTupleFun V₁) (hasKMProperty_cast (min_eq_right (by omega : m + t ≤ D))
            rfl hτ_km)).comp_orderEmbedding isoV.toOrderEmbedding)⟩
      · obtain ⟨τ, hτ⟩ := hkm_V₁ i m hm1 hmD
        exact ⟨τ, hasKMProperty_cast (min_eq_left (by omega : D ≤ m + (t + 1))).symm hfn
          (((hasKMProperty_cast (min_eq_left (by omega : D ≤ m + t)) rfl
            hτ).restrictTupleFun V₂_sub).comp_orderEmbedding isoV.toOrderEmbedding)⟩
    · have hD2 : 2 ≤ D := by omega
      by_cases hU0 : Fintype.card U = 0
      · refine ⟨∅, by rw [hU0]; exact Nat.zero_le _, fun h ↦ by omega, fun i m hm1 hmD ↦ ?_⟩
        have : Subsingleton (∅ : Finset U) := Fintype.card_le_one_iff_subsingleton.mp (by simp)
        exact ⟨.T1, hasKMProperty_of_subsingleton hD2 hm1 (by omega) (min_le_left _ _) .T1 _⟩
      · have hV₁_ne : V₁.Nonempty := Finset.card_pos.mp (hpos_V₁ (Nat.pos_of_ne_zero hU0))
        have : Subsingleton ({hV₁_ne.choose} : Finset U) :=
          Fintype.card_le_one_iff_subsingleton.mp (by simp)
        refine ⟨{hV₁_ne.choose},
          hU_V₁.trans ((Nat.mul_le_mul_left C₁ (by omega : V₁.card ≤ 4)).trans
            (by rw [Finset.card_singleton]; exact le_of_eq (by ring))),
          fun _ ↦ by simp, fun i m hm1 hmD ↦ ⟨.T1, hasKMProperty_of_subsingleton hD2 hm1
            (by omega) (min_le_left _ _) .T1 _⟩⟩

/-- Stage B weak separation of coordinate slices: given `HasKMProperty k k` for all `1 ≤ k ≤ D`
on `U`, there exists `V ⊆ U` with `Fintype.card U ≤ C * V.card` (`1 ≤ V.card` if `U` is nonempty)
satisfying `HasKMProperty D m` for all `1 ≤ m ≤ D`. -/
theorem exists_weak_separation_neighborhoods {D : ℕ} (hD : 1 ≤ D) (s : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (U : Type*) [Fintype U] [LinearOrder U] (σ : Fin s → (Fin D ↪o U) → ℝ),
        (∀ (i : Fin s) (k : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D),
          ∃ τ : SeqType, HasKMProperty k k hk1 le_rfl hkD τ (σ i)) →
        ∃ V : Finset U, Fintype.card U ≤ C * V.card ∧ (1 ≤ Fintype.card U → 1 ≤ V.card) ∧
          ∀ (i : Fin s) (m : ℕ) (hm1 : 1 ≤ m) (hmD : m ≤ D),
            ∃ τ : SeqType, HasKMProperty D m hm1 hmD le_rfl τ (restrictTupleFun (σ i) V) := by
  obtain ⟨C, hC, hiter⟩ := hasKMProperty_stageB_iter (s := s) hD (D - 1) le_rfl
  refine ⟨C, hC, fun U _ _ σ hdiag ↦ ?_⟩; obtain ⟨V, hcard, hpos, hkm⟩ := hiter U σ hdiag
  exact ⟨V, hcard, hpos, fun i m hm1 hmD ↦ let ⟨τ, hτ⟩ := hkm i m hm1 hmD
    ⟨τ, hasKMProperty_cast (min_eq_left (by omega : D ≤ m + (D - 1))) rfl hτ⟩⟩

end StageBThinning

/-! ### Stage C: uniform sign, `2 * D ^ 2` conflict bound, and final separation theorems -/

section StageC

private lemma hasSameSign_of_hasKMProperty_D_one {V : Type*} [LinearOrder V] {D : ℕ}
    (hD : 1 ≤ D) {τ : SeqType} {σ : (Fin D ↪o V) → ℝ}
    (h : HasKMProperty D 1 le_rfl hD le_rfl τ σ) : HasSameSign σ := by
  let a₀ : Fin (1 - 1) ↪o V := OrderEmbedding.ofStrictMono Fin.elim0 fun i ↦ Fin.elim0 i
  have hsign : ∀ x : Fin D ↪o V, seqSignRel τ (σ x) := fun x ↦ by
    let c₀ : Fin (2 * D - D - 1) ↪o V := OrderEmbedding.ofStrictMono
      (fun j ↦ x ⟨j.1 + 1, by omega⟩) (fun _ _ h ↦ x.strictMono (by change _ + 1 < _ + 1; omega))
    have hbc : ∀ j, x ⟨0, hD⟩ < c₀ j := fun j ↦ x.strictMono (by change 0 < j.1 + 1; omega)
    have ha0 : ∀ i : Fin (1 - 1), a₀ i < x ⟨0, hD⟩ := fun i ↦ Fin.elim0 i
    have hx_eq : σ x = partialEval D le_rfl σ (midTupleEmb (by omega :
        (1 - 1) + 1 + (2 * D - D - 1) = 2 * D - D) a₀ (x ⟨0, hD⟩) c₀ ha0 hbc) := by
      rw [partialEval_self]; congr 1; ext j
      rw [subTuple_apply, OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply]; symm
      by_cases hj0 : j.1 = 0
      · rw [midTupleEmb_apply_eq (hn := by omega) a₀ (x ⟨0, hD⟩) c₀ ha0 hbc
          (by change (Fin.cast (by omega) j).1 = 1 - 1; simpa using hj0)]
        exact congrArg x (Fin.ext hj0.symm)
      · rw [midTupleEmb_apply_gt (hn := by omega) a₀ (x ⟨0, hD⟩) c₀ ha0 hbc
          (by change 1 - 1 < (Fin.cast (by omega) j).1; have := j.isLt; simp; omega)]
        exact congrArg x (Fin.ext (by change j.1 - (1 - 1 + 1) + 1 = j.1; omega))
    rw [hx_eq]; exact seqSignRel_of_wex (hasKMProperty_iff.mp h a₀ c₀) ⟨x ⟨0, hD⟩, ha0, hbc⟩
  rw [hasSameSign_iff]; cases τ with
  | T1 => exact Or.inl hsign | T2 => exact Or.inl hsign
  | T3 => exact Or.inr fun x ↦ neg_nonneg.mp (hsign x)
  | T4 => exact Or.inr fun x ↦ neg_nonneg.mp (hsign x)

private lemma map_deleteCoord_eq_inter {V : Type*} [LinearOrder V] {D : ℕ}
    {a : Fin D ↪o V} {S_int : Finset V} {p : Fin D}
    (hp : Finset.univ.map a.toEmbedding \ S_int = {a p})
    (hsub : S_int ⊆ Finset.univ.map a.toEmbedding) :
    Finset.univ.map (deleteCoord p a).toEmbedding = S_int := by
  ext z; simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, true_and,
    deleteCoord_apply]
  refine ⟨fun ⟨j, hj⟩ ↦ by_contra fun hnot ↦ ?_, fun hz ↦ ?_⟩
  · have hs := Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hj⟩, hnot⟩
    rw [hp, Finset.mem_singleton] at hs; exact deleteCoordEmb_ne p j (a.injective (hj.trans hs))
  · rcases Finset.mem_map.mp (hsub hz) with ⟨k, _, rfl⟩
    obtain ⟨j, hj⟩ := (mem_range_deleteCoordEmb_iff p k).mpr fun hk ↦
      (Finset.mem_sdiff.mp (hp ▸ Finset.mem_singleton_self (a p))).2 (hk ▸ hz)
    exact ⟨j, congrArg a hj⟩

private lemma exists_deleteCoord_eq_of_inter_card {V : Type*} [LinearOrder V] {D : ℕ}
    (hD : 1 ≤ D) {a b : Fin D ↪o V}
    (hinter : ((Finset.univ.map a.toEmbedding) ∩ (Finset.univ.map b.toEmbedding)).card = D - 1) :
    ∃ p q : Fin D, deleteCoord p a = deleteCoord q b := by
  set Sa := Finset.univ.map a.toEmbedding; set Sb := Finset.univ.map b.toEmbedding
  have hda : (Sa \ (Sa ∩ Sb)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left]; simp [Sa, hinter]; omega
  have hdb : (Sb \ (Sa ∩ Sb)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]; simp [Sb, hinter]; omega
  obtain ⟨xa, hxa⟩ := Finset.card_eq_one.mp hda; obtain ⟨xb, hxb⟩ := Finset.card_eq_one.mp hdb
  rcases Finset.mem_map.mp (Finset.mem_sdiff.mp (hxa ▸ Finset.mem_singleton_self xa)).1 with
    ⟨p, _, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_sdiff.mp (hxb ▸ Finset.mem_singleton_self xb)).1 with
    ⟨q, _, rfl⟩
  have ha := map_deleteCoord_eq_inter hxa Finset.inter_subset_left
  have hb := map_deleteCoord_eq_inter hxb Finset.inter_subset_right
  exact ⟨p, q, (Finset.orderEmbOfFin_unique' hinter fun j ↦ by
      rw [← ha, Finset.mem_map]; exact ⟨j, Finset.mem_univ _, rfl⟩).trans
    (Finset.orderEmbOfFin_unique' hinter fun j ↦ by
      rw [← hb, Finset.mem_map]; exact ⟨j, Finset.mem_univ _, rfl⟩).symm⟩

private lemma coord_conflict_bound_two_mul_sq {V : Type*} [Fintype V] [LinearOrder V] {D : ℕ}
    (hD : 1 ≤ D) (σ : (Fin D ↪o V) → ℝ)
    (hkm : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmD : m ≤ D),
      ∃ τ : SeqType, HasKMProperty D m hm1 hmD le_rfl τ σ) (a : Fin D ↪o V) :
    (Finset.univ.filter fun b : Fin D ↪o V ↦
      ((Finset.univ.map a.toEmbedding) ∩ (Finset.univ.map b.toEmbedding)).card = D - 1 ∧
        |σ a| < 2 * |σ b| ∧ |σ b| < 2 * |σ a|).card ≤ 2 * D ^ 2 := by
  classical
  let F_pq (pq : Fin D × Fin D) : Finset (Fin D ↪o V) := Finset.univ.filter fun b : Fin D ↪o V ↦
    deleteCoord pq.1 a = deleteCoord pq.2 b ∧ |σ a| < 2 * |σ b| ∧ |σ b| < 2 * |σ a|
  have hsub : (Finset.univ.filter fun b : Fin D ↪o V ↦
        ((Finset.univ.map a.toEmbedding) ∩ (Finset.univ.map b.toEmbedding)).card = D - 1 ∧
          |σ a| < 2 * |σ b| ∧ |σ b| < 2 * |σ a|) ⊆ Finset.univ.biUnion F_pq := fun b hb ↦ by
    rcases (Finset.mem_filter.mp hb).2 with ⟨hinter, h1, h2⟩
    obtain ⟨p, q, hpq⟩ := exists_deleteCoord_eq_of_inter_card hD hinter
    exact Finset.mem_biUnion.mpr ⟨(p, q), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpq, h1, h2⟩⟩
  have hcard_pq : ∀ pq : Fin D × Fin D, (F_pq pq).card ≤ 2 := fun ⟨p, q⟩ ↦ by
    obtain ⟨τ, hτ⟩ := hkm (q.1 + 1) (by omega) q.isLt
    let d := deleteCoord p a
    let a₀ := subTuple d (OrderEmbedding.ofStrictMono
      (fun i : Fin ((q.1 + 1) - 1) ↦ ⟨i.1, by omega⟩) fun _ _ h ↦ h)
    let c₀ := subTuple d (OrderEmbedding.ofStrictMono
      (fun j : Fin (2 * D - D - (q.1 + 1)) ↦ ⟨q.1 + j.1, by omega⟩)
      fun _ _ h ↦ by change q.1 + _ < q.1 + _; have := h; omega)
    let Dom := {x : V // (∀ i : Fin ((q.1 + 1) - 1), a₀ i < x) ∧
      (∀ j : Fin (2 * D - D - (q.1 + 1)), x < c₀ j)}
    let toDom : (b : Fin D ↪o V) → deleteCoord p a = deleteCoord q b → Dom := fun b hEq ↦
      ⟨b q,
        fun i ↦ by
          have hi : a₀ i = b (deleteCoordEmb q ⟨i.1, by omega⟩) := by
            dsimp [a₀, d]; rw [subTuple_apply, hEq, deleteCoord_apply]; rfl
          rw [hi]; exact b.strictMono (by rw [Fin.lt_def, deleteCoordEmb_apply]; simp),
        fun j ↦ by
          have hj : c₀ j = b (deleteCoordEmb q ⟨q.1 + j.1, by omega⟩) := by
            dsimp [c₀, d]; rw [subTuple_apply, hEq, deleteCoord_apply]; rfl
          rw [hj]; exact b.strictMono (by
            rw [Fin.lt_def, deleteCoordEmb_apply]; simp [show ¬ q.1 + j.1 < q.1 by omega])⟩
    have hf_val : ∀ (b : Fin D ↪o V) (hEq : deleteCoord p a = deleteCoord q b),
        partialEval D le_rfl σ (midTupleEmb (by omega) a₀ (toDom b hEq).1 c₀
          (toDom b hEq).2.1 (toDom b hEq).2.2) = σ b := fun b hEq ↦ by
      rw [partialEval_self]; congr 1; ext j
      rw [subTuple_apply, OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply]; dsimp only [toDom]
      change (midTupleEmb _ a₀ (b q) c₀ _ _ : Fin _ → _) ⟨j.1, by omega⟩ = b j
      rw [midTupleEmb_def]; dsimp only; split_ifs with hj1 hj2
      · have hi : a₀ ⟨j.1, hj1⟩ = b (deleteCoordEmb q ⟨j.1, by omega⟩) := by
          dsimp [a₀, d]; rw [subTuple_apply, hEq, deleteCoord_apply]; rfl
        rw [hi]; congr 1; ext; rw [deleteCoordEmb_apply]; simp [show j.1 < q.1 by omega]
      · exact congrArg b (Fin.ext (by omega))
      · have hj : c₀ ⟨j.1 - ((q.1 + 1 - 1) + 1), by omega⟩ =
            b (deleteCoordEmb q ⟨j.1 - 1, by omega⟩) := by
          dsimp [c₀, d]; rw [subTuple_apply, hEq, deleteCoord_apply]; congr 2; ext
          change q.1 + (j.1 - (q.1 + 1 - 1 + 1)) = j.1 - 1; omega
        rw [hj]; congr 1; ext; rw [deleteCoordEmb_apply]
        simp [show ¬ j.1 - 1 < q.1 by omega]; omega
    have hcard_att : (F_pq (p, q)).card ≤ (Finset.univ.filter fun x : Dom ↦
        |σ a| < 2 * |partialEval D le_rfl σ (midTupleEmb (by omega) a₀ x.1 c₀ x.2.1 x.2.2)| ∧
        |partialEval D le_rfl σ (midTupleEmb (by omega) a₀ x.1 c₀ x.2.1 x.2.2)| <
          2 * |σ a|).card := by
      rw [← Finset.card_attach (s := F_pq (p, q))]
      refine Finset.card_le_card_of_injOn (fun b ↦ toDom b.1 (Finset.mem_filter.mp b.2).2.1)
        (fun b _ ↦ let hb := (Finset.mem_filter.mp b.2).2; Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [hf_val b.1 hb.1] using hb.2⟩))
        (fun b₁ _ b₂ _ hEq ↦ Subtype.ext (RelEmbedding.ext fun j ↦ by
          by_cases hjq : j = q
          · have hq : b₁.1 q = b₂.1 q := congrArg Subtype.val hEq; rw [hjq, hq]
          · obtain ⟨r, hr⟩ := (mem_range_deleteCoordEmb_iff q j).mpr hjq
            rw [← hr, ← deleteCoord_apply q b₁.1 r, ← deleteCoord_apply q b₂.1 r,
              ← (Finset.mem_filter.mp b₁.2).2.1, ← (Finset.mem_filter.mp b₂.2).2.1]))
    exact hcard_att.trans (card_filter_abs_lt_two_mul_le_two (hasKMProperty_iff.mp hτ a₀ c₀) |σ a|)
  calc _ ≤ ∑ pq : Fin D × Fin D, (F_pq pq).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _pq : Fin D × Fin D, 2 := Finset.sum_le_sum fun pq _ ↦ hcard_pq pq
    _ = 2 * D ^ 2 := by simp [Finset.sum_const, Fintype.card_prod, pow_two]; ring

/-- Simultaneous exponential separation of `D`-tuple functions:
for all `1 ≤ D` and `s : ℕ`, there exists `C ≥ 1` such that for every finite linear order `A` and
every family `φ : Fin s → (Fin D ↪o A) → ℝ`, there exist `S : Finset A` and
`σ : Fin s → (Fin D ↪o S) → ℝ` with
`Fintype.card A ≤ towerNat (expSepTowerHeight D) (C * S.card ^ (2 * D - 1))` (and `1 ≤ S.card`
whenever `1 ≤ Fintype.card A`) such that `TupleEquiv (restrictTupleFun (φ i) S) (σ i)` and
`IsExpSeparated (σ i)` hold for every `i : Fin s`. -/
theorem exists_simultaneous_tupleEquiv_isExpSeparated {D : ℕ} (hD : 1 ≤ D) (s : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (A : Type*) [Fintype A] [LinearOrder A] (φ : Fin s → (Fin D ↪o A) → ℝ),
        ∃ (S : Finset A) (σ : Fin s → (Fin D ↪o S) → ℝ),
          Fintype.card A ≤ towerNat (expSepTowerHeight D) (C * S.card ^ (2 * D - 1)) ∧
          (1 ≤ Fintype.card A → 1 ≤ S.card) ∧
          ∀ i : Fin s, TupleEquiv (restrictTupleFun (φ i) S) (σ i) ∧ IsExpSeparated (σ i) := by
  obtain ⟨C₁, hC₁, hStageA⟩ := exists_stageA_diagonal hD s
  obtain ⟨C₂, hC₂, hStageB⟩ := exists_weak_separation_neighborhoods hD s
  obtain ⟨C₃, hC₃, hStageC⟩ :=
    exists_multiplicative_separated_subset_of_coord_bound hD s (2 * D ^ 2)
  refine ⟨C₁ * C₂ * C₃, Nat.mul_pos (Nat.mul_pos hC₁ hC₂) hC₃, fun A _ _ φ ↦ ?_⟩
  obtain ⟨U, σ₁, hA_U, hpos_U, hteq_U, hdiag_U⟩ := hStageA A φ
  obtain ⟨V_sub, hU_V, hpos_V, hkm_V⟩ := hStageB U σ₁ hdiag_U
  let σ₂ : Fin s → (Fin D ↪o V_sub) → ℝ := fun i ↦ restrictTupleFun (σ₁ i) V_sub
  obtain ⟨S_sub, hV_S, hpos_S, hsep_S⟩ :=
    hStageC V_sub σ₂ fun i a ↦ coord_conflict_bound_two_mul_sq hD (σ₂ i) (hkm_V i) a
  let embVS := (finsetSubtypeEmb V_sub).trans (finsetSubtypeEmb U)
  obtain ⟨isoS, hScard, hemb_comm⟩ := map_orderEmbedding_finset_iso embVS S_sub
  let σ : Fin s → (Fin D ↪o S_sub.map embVS.toEmbedding) → ℝ :=
    fun i x ↦ restrictTupleFun (σ₂ i) S_sub (x.trans isoS.toOrderEmbedding)
  refine ⟨S_sub.map embVS.toEmbedding, σ, ?_, fun hA1 ↦ hScard ▸ hpos_S (by
      have := hpos_V (by rw [Fintype.card_coe]; exact hpos_U hA1); rwa [Fintype.card_coe]),
    fun i ↦ ⟨?_, ?_⟩⟩
  · rw [Fintype.card_coe] at hU_V hV_S
    exact hA_U.trans (towerNat_mono_right (by
      calc C₁ * U.card ≤ C₁ * (C₂ * V_sub.card) := Nat.mul_le_mul_left _ hU_V
        _ ≤ C₁ * (C₂ * (C₃ * S_sub.card ^ (2 * D - 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hV_S)
        _ = C₁ * C₂ * C₃ * (S_sub.map embVS.toEmbedding).card ^ (2 * D - 1) := by
          rw [← hScard]; ring))
  · have hcomp := (((hteq_U i).restrictTupleFun V_sub).restrictTupleFun S_sub).comp_orderEmbedding
      isoS.toOrderEmbedding
    convert hcomp using 1; ext x; simp only [restrictTupleFun_apply]
    congr 1; ext j; exact DFunLike.congr_fun hemb_comm.symm (x j)
  · obtain ⟨τ₁, hτ₁⟩ := hkm_V i 1 le_rfl hD
    have hss_S : HasSameSign (σ i) := by
      rw [hasSameSign_iff] at *
      rcases hasSameSign_iff.mp (hasSameSign_of_hasKMProperty_D_one hD hτ₁) with hpos | hneg
      · exact Or.inl fun x ↦ by dsimp only [σ]; rw [restrictTupleFun_apply]; exact hpos _
      · exact Or.inr fun x ↦ by dsimp only [σ]; rw [restrictTupleFun_apply]; exact hneg _
    rw [isExpSeparated_iff]; refine ⟨hss_S, fun a b hab ↦ ?_⟩
    dsimp only [σ]; rw [restrictTupleFun_apply, restrictTupleFun_apply]
    exact hsep_S (a.trans isoS.toOrderEmbedding) (b.trans isoS.toOrderEmbedding)
      (fun hEq ↦ hab (RelEmbedding.ext fun j ↦ isoS.injective (DFunLike.congr_fun hEq j))) i

/-- Specialization of `exists_simultaneous_tupleEquiv_isExpSeparated` to `Fin N`. -/
theorem exists_simultaneous_tupleEquiv_isExpSeparated_fin {D : ℕ} (hD : 1 ≤ D) (s : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (N : ℕ) (φ : Fin s → (Fin D ↪o Fin N) → ℝ),
        ∃ (S : Finset (Fin N)) (σ : Fin s → (Fin D ↪o S) → ℝ),
          N ≤ towerNat (expSepTowerHeight D) (C * S.card ^ (2 * D - 1)) ∧
          (1 ≤ N → 1 ≤ S.card) ∧
          ∀ i : Fin s, TupleEquiv (restrictTupleFun (φ i) S) (σ i) ∧ IsExpSeparated (σ i) := by
  obtain ⟨C, hC, hgen⟩ := exists_simultaneous_tupleEquiv_isExpSeparated hD s
  exact ⟨C, hC, fun N φ ↦ by simpa only [Fintype.card_fin] using hgen (Fin N) φ⟩

/-- Simultaneous exponential separation for `2`-tuple functions. -/
theorem exists_simultaneous_pair_tupleEquiv_isExpSeparated (s : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (A : Type*) [Fintype A] [LinearOrder A] (φ : Fin s → (Fin 2 ↪o A) → ℝ),
        ∃ (S : Finset A) (σ : Fin s → (Fin 2 ↪o S) → ℝ),
          Fintype.card A ≤ towerNat 8 (C * S.card ^ 3) ∧
          (1 ≤ Fintype.card A → 1 ≤ S.card) ∧
          ∀ i : Fin s, TupleEquiv (restrictTupleFun (φ i) S) (σ i) ∧ IsExpSeparated (σ i) := by
  simpa only [expSepTowerHeight_two] using
    exists_simultaneous_tupleEquiv_isExpSeparated (D := 2) (by omega) s

/-- Single-function exponential separation for `2`-tuple functions on `Fin N`. -/
theorem exists_pair_tupleEquiv_isExpSeparated :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (N : ℕ) (φ : (Fin 2 ↪o Fin N) → ℝ),
        ∃ (S : Finset (Fin N)) (σ : (Fin 2 ↪o S) → ℝ),
          N ≤ towerNat 8 (C * S.card ^ 3) ∧
          (1 ≤ N → 1 ≤ S.card) ∧
          TupleEquiv (restrictTupleFun φ S) σ ∧ IsExpSeparated σ := by
  obtain ⟨C, hC, hpair⟩ := exists_simultaneous_pair_tupleEquiv_isExpSeparated 1
  refine ⟨C, hC, fun N φ ↦ ?_⟩
  obtain ⟨S, σ, hN, hpos, hsep⟩ := hpair (Fin N) (fun _ ↦ φ)
  exact ⟨S, σ 0, by simpa using hN, by simpa using hpos, hsep 0⟩

end StageC

end Papers.arxiv_2602_18316
