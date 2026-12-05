module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Frembs, Giovanni Natale, Christopher
   S. P. Wever, Philipp A. Hoehn, "An algebraically closed family of informational n-qubit
   purity invariants", arXiv:2607.24987 (v1), https://arxiv.org/abs/2607.24987. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24987.PauliBloch
public import Papers.arxiv_2607_24987.ClosureAndArf
public import Papers.arxiv_2607_24987.ConjugateGenerators

/-!
# Piece Cardinalities, Main Purity Invariance Theorem, Clifford Orbit, and Counting

Completes the formalization of `arXiv:2607.24987v1`:
1. Lemma 9 (`\label{lm: cardinalities}`, `App-AbelianPauliGroup.tex:97-120`): exact piece
   cardinalities and even/odd binomial sum identities.
2. Theorem 1 (`\label{thm: invariance}`, `ExplicitConstruction.tex:158-172`): for every $n \ge 1$,
   every purity-invariant set $J$ (`PurityData n` and `GenPurityData n`), and every unit pure state
   $\psi$, $I_\psi(J) = 2^{n-1}$, $I_\psi(J^\circ) = 2^{n-1} - 1$, and $I_\psi(L) = 2^{n-1}$.
3. Lemma 6 (`\label{lm: Clifford covariance}`, `ExplicitConstruction.tex:180-182`,
   `App-ProofCliffordInvariance.tex:3-9`): universal reparameterization over `(stdAX n, stdAZ n)`
   (`App-ProofCounting.tex:26`), Clifford orbit equivalence, and Clifford normalizer converse for
   $n \ge 2$.
4. Theorem 2 (`\label{thm: counting}`, `ExplicitConstruction.tex:190-192`,
   `App-ProofCounting.tex:3-27`): codimension-1 subgroup counts, ordered-generator product
   identities, injectivity of `PurityPair n → Finset (SympVec n)`, and exact count
   $2^{n-1}(2^n - 1)$.

## Main declarations
- `GenPurityData.two_mul_card_pieces`, `GenPurityData.card_pieces_real`,
  `GenPurityData.card_pieces`, `GenPurityData.card_finsetJ_alt`.
- `GenPurityData.bzInfo_finsetJ_pure`, `PurityData.bzInfo_finsetJ_pure`,
  `GenPurityData.isPurityInvariant_finsetJ`, `PurityData.isPurityInvariant_finsetJ`.
- `GenPurityData.toPurityPair`, `GenPurityData.mapClifford`,
  `purityFamilyFinsets_eq_cliffordOrbit`, `GenPurityData.mem_cliffordGroup_of_conj_setJ`.
- `ncard_codim_one_subgroups`, `ncard_codim_one_subgroups_mem`,
  `ncard_codim_one_subgroups_notMem`, `card_purityPair`, `ncard_purityFamilyFinsets`,
  `ncard_cliffordConjugate_finsetJ`.
-/

public section

namespace Papers.arxiv_2607_24987

open _root_.Matrix

/-! ### 0. Internal symplectic helpers -/

private lemma zmod2_cases_ic (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma sympOmega_sum_right_ic {n : ℕ} {ι : Type*} (u : SympVec n) (s : Finset ι)
    (g : ι → SympVec n) : sympOmega u (∑ i ∈ s, g i) = ∑ i ∈ s, sympOmega u (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, sympOmega_add_right, ih, Finset.sum_insert ha]

private lemma sympOmega_sum_smul_ic {n m : ℕ} (g h : Fin m → SympVec n)
    (c d : Fin m → ZMod 2) :
    sympOmega (∑ i, c i • g i) (∑ j, d j • h j) =
      ∑ i, ∑ j, c i * d j * sympOmega (g i) (h j) := by
  rw [sympOmega_comm, sympOmega_sum_right_ic]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sympOmega_comm, sympOmega_sum_right_ic]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sympOmega_smul_left, sympOmega_smul_right]; ring

private lemma nondeg_tA_tB_ic {n : ℕ} (d : GenPurityData n) :
    ∀ y ∈ d.tB, (∀ x ∈ d.tA, sympOmega x y = 0) → y = 0 := fun y hyB htAy ↦
  sympOmega_nondegenerate fun v ↦ by
    have hv : v ∈ d.A ⊔ d.B := by rw [d.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hv with ⟨x, hxA, z, hzB, rfl⟩
    rw [sympOmega_add_right, d.hB.abelian (d.htB_le hyB) hzB, add_zero, ← d.span_tA_a] at *
    rcases Submodule.mem_sup.mp hxA with ⟨ta, hta, u, hu, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rw [sympOmega_add_right, sympOmega_comm y ta, htAy ta hta, zero_add,
      sympOmega_smul_right, sympOmega_comm y d.a, d.ha_comm y hyB, mul_zero]

/-! ### 1. Lemma 8 (`lm: cardinalities`, `App-AbelianPauliGroup.tex:97-120`) -/

/-- Finite set version of piece 1 `d.pieceAntiIn`. -/
noncomputable def GenPurityData.finsetPieceAntiIn {n : ℕ} (d : GenPurityData n) :
    Finset (SympVec n) := by
  classical exact Finset.univ.filter fun w ↦ w ∈ d.pieceAntiIn

/-- Finite set version of piece 2 `d.pieceAntiOut`. -/
noncomputable def GenPurityData.finsetPieceAntiOut {n : ℕ} (d : GenPurityData n) :
    Finset (SympVec n) := by
  classical exact Finset.univ.filter fun w ↦ w ∈ d.pieceAntiOut

/-- Finite set version of piece 3 `d.pieceCommInOut`. -/
noncomputable def GenPurityData.finsetPieceCommInOut {n : ℕ} (d : GenPurityData n) :
    Finset (SympVec n) := by
  classical exact Finset.univ.filter fun w ↦ w ∈ d.pieceCommInOut

/-- Finite set version of piece 4 `d.pieceCommOutIn`. -/
noncomputable def GenPurityData.finsetPieceCommOutIn {n : ℕ} (d : GenPurityData n) :
    Finset (SympVec n) := by
  classical exact Finset.univ.filter fun w ↦ w ∈ d.pieceCommOutIn

@[simp]
theorem GenPurityData.mem_finsetPieceAntiIn_iff {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    w ∈ d.finsetPieceAntiIn ↔ w ∈ d.pieceAntiIn := by
  classical simp [finsetPieceAntiIn]

@[simp]
theorem GenPurityData.mem_finsetPieceAntiOut_iff {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    w ∈ d.finsetPieceAntiOut ↔ w ∈ d.pieceAntiOut := by
  classical simp [finsetPieceAntiOut]

@[simp]
theorem GenPurityData.mem_finsetPieceCommInOut_iff {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    w ∈ d.finsetPieceCommInOut ↔ w ∈ d.pieceCommInOut := by
  classical simp [finsetPieceCommInOut]

@[simp]
theorem GenPurityData.mem_finsetPieceCommOutIn_iff {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    w ∈ d.finsetPieceCommOutIn ↔ w ∈ d.pieceCommOutIn := by
  classical simp [finsetPieceCommOutIn]

/-- Pairwise disjointness of the four finite pieces of `d.finsetJ`. -/
theorem GenPurityData.finsetPieces_pairwiseDisjoint {n : ℕ} (d : GenPurityData n) :
    Disjoint d.finsetPieceAntiIn d.finsetPieceAntiOut ∧
    Disjoint d.finsetPieceAntiIn d.finsetPieceCommInOut ∧
    Disjoint d.finsetPieceAntiIn d.finsetPieceCommOutIn ∧
    Disjoint d.finsetPieceAntiOut d.finsetPieceCommInOut ∧
    Disjoint d.finsetPieceAntiOut d.finsetPieceCommOutIn ∧
    Disjoint d.finsetPieceCommInOut d.finsetPieceCommOutIn := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := d.pieces_pairwiseDisjoint
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro w ha hb
  · exact Set.disjoint_left.mp h1 ((d.mem_finsetPieceAntiIn_iff w).mp ha)
      ((d.mem_finsetPieceAntiOut_iff w).mp hb)
  · exact Set.disjoint_left.mp h2 ((d.mem_finsetPieceAntiIn_iff w).mp ha)
      ((d.mem_finsetPieceCommInOut_iff w).mp hb)
  · exact Set.disjoint_left.mp h3 ((d.mem_finsetPieceAntiIn_iff w).mp ha)
      ((d.mem_finsetPieceCommOutIn_iff w).mp hb)
  · exact Set.disjoint_left.mp h4 ((d.mem_finsetPieceAntiOut_iff w).mp ha)
      ((d.mem_finsetPieceCommInOut_iff w).mp hb)
  · exact Set.disjoint_left.mp h5 ((d.mem_finsetPieceAntiOut_iff w).mp ha)
      ((d.mem_finsetPieceCommOutIn_iff w).mp hb)
  · exact Set.disjoint_left.mp h6 ((d.mem_finsetPieceCommInOut_iff w).mp ha)
      ((d.mem_finsetPieceCommOutIn_iff w).mp hb)

/-- Decomposition of `d.finsetJ` as the union of its four disjoint pieces. -/
theorem GenPurityData.finsetJ_eq_union {n : ℕ} (d : GenPurityData n) :
    d.finsetJ =
      d.finsetPieceAntiIn ∪ d.finsetPieceAntiOut ∪ d.finsetPieceCommInOut ∪
        d.finsetPieceCommOutIn := by
  ext w; simp [d.mem_setJ_iff]

/-- Cardinality of `d.finsetJ` as the sum of its four disjoint piece cardinalities. -/
theorem GenPurityData.card_finsetJ_eq_sum_pieces {n : ℕ} (d : GenPurityData n) :
    d.finsetJ.card =
      d.finsetPieceAntiIn.card + d.finsetPieceAntiOut.card +
        d.finsetPieceCommInOut.card + d.finsetPieceCommOutIn.card := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := d.finsetPieces_pairwiseDisjoint
  rw [d.finsetJ_eq_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12]

/-- Even-index binomial sum identity (`App-AbelianPauliGroup.tex:114`):
`2 * ∑_{even k = 0}^m C(m, k) * 3^(m - k) = (2^m + 1) * 2^m`. -/
theorem two_mul_sum_even_choose_mul_three_pow (m : ℕ) :
    2 * ∑ k ∈ (Finset.range (m + 1)).filter Even, m.choose k * 3 ^ (m - k) =
      (2 ^ m + 1) * 2 ^ m := by
  have hadd : ((4 : ℤ) ^ m) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℤ) * 3 ^ (m - k) := by
    have h := add_pow (1 : ℤ) 3 m; norm_num at h; simpa [mul_comm, mul_assoc] using h
  have hsub : ((2 : ℤ) ^ m) =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (m.choose k : ℤ) * 3 ^ (m - k) := by
    have h := add_pow (-1 : ℤ) 3 m; norm_num at h; rw [h]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hpart : ∀ f : ℕ → ℤ, ∑ k ∈ Finset.range (m + 1), f k =
      (∑ k ∈ (Finset.range (m + 1)).filter Even, f k) +
      (∑ k ∈ (Finset.range (m + 1)).filter Odd, f k) := fun f ↦ by
    simpa [Nat.not_even_iff_odd] using
      (Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) Even f).symm
  have heven_eq : ∑ k ∈ (Finset.range (m + 1)).filter Even,
        (-1 : ℤ) ^ k * (m.choose k : ℤ) * 3 ^ (m - k) =
      ∑ k ∈ (Finset.range (m + 1)).filter Even, (m.choose k : ℤ) * 3 ^ (m - k) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2.neg_one_pow, one_mul]
  have hodd_eq : ∑ k ∈ (Finset.range (m + 1)).filter Odd,
        (-1 : ℤ) ^ k * (m.choose k : ℤ) * 3 ^ (m - k) =
      -(∑ k ∈ (Finset.range (m + 1)).filter Odd, (m.choose k : ℤ) * 3 ^ (m - k)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2.neg_one_pow]; ring
  rw [hpart] at hadd hsub; rw [heven_eq, hodd_eq] at hsub
  have hz : (2 : ℤ) * ∑ k ∈ (Finset.range (m + 1)).filter Even,
      (m.choose k : ℤ) * 3 ^ (m - k) = ((2 : ℤ) ^ m + 1) * (2 : ℤ) ^ m := by
    have h4 : (4 : ℤ) ^ m = (2 : ℤ) ^ m * (2 : ℤ) ^ m := by rw [← mul_pow]; norm_num
    linarith
  exact_mod_cast hz

/-- Odd-index binomial sum identity (`App-AbelianPauliGroup.tex:118`):
`2 * ∑_{odd k = 0}^m C(m, k) * 3^(m - k) = (2^m - 1) * 2^m`. -/
theorem two_mul_sum_odd_choose_mul_three_pow (m : ℕ) :
    2 * ∑ k ∈ (Finset.range (m + 1)).filter Odd, m.choose k * 3 ^ (m - k) =
      (2 ^ m - 1) * 2 ^ m := by
  have htot : ∑ k ∈ Finset.range (m + 1), m.choose k * 3 ^ (m - k) = 4 ^ m := by
    have h := add_pow (1 : ℕ) 3 m; norm_num at h; simpa [mul_comm, mul_assoc] using h.symm
  have hpart : (∑ k ∈ (Finset.range (m + 1)).filter Even, m.choose k * 3 ^ (m - k)) +
      (∑ k ∈ (Finset.range (m + 1)).filter Odd, m.choose k * 3 ^ (m - k)) = 4 ^ m := by
    simpa [Nat.not_even_iff_odd, htot] using Finset.sum_filter_add_sum_filter_not
      (Finset.range (m + 1)) Even (fun k ↦ m.choose k * 3 ^ (m - k))
  have hev := two_mul_sum_even_choose_mul_three_pow m
  have h4 : 4 ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  zify [hpos]; zify at hpart hev h4; linarith

/-- Divided even-index binomial sum for `1 ≤ m`. -/
theorem sum_even_choose_mul_three_pow {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ (Finset.range (m + 1)).filter Even, m.choose k * 3 ^ (m - k) =
      (2 ^ m + 1) * 2 ^ (m - 1) := by
  have h := two_mul_sum_even_choose_mul_three_pow m
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  rw [hpow] at h
  have := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
    (show 2 * _ = 2 * ((2 * 2 ^ (m - 1) + 1) * 2 ^ (m - 1)) by rw [h]; ring)
  rwa [← hpow] at this

/-- Divided odd-index binomial sum for `1 ≤ m`. -/
theorem sum_odd_choose_mul_three_pow {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ (Finset.range (m + 1)).filter Odd, m.choose k * 3 ^ (m - k) =
      (2 ^ m - 1) * 2 ^ (m - 1) := by
  have h := two_mul_sum_odd_choose_mul_three_pow m
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  rw [hpow] at h
  have := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
    (show 2 * _ = 2 * ((2 * 2 ^ (m - 1) - 1) * 2 ^ (m - 1)) by rw [h]; ring)
  rwa [← hpow] at this

private def ySupport {m : ℕ} (p : SympVec m) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ p.1 i = 1 ∧ p.2 i = 1

private lemma dotProduct_eq_ySupport_card {m : ℕ} (p : SympVec m) :
    p.1 ⬝ᵥ p.2 = ((ySupport p).card : ZMod 2) := by
  rw [dotProduct, ySupport, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_cases_ic (p.1 i) with h1 | h1 <;>
    rcases zmod2_cases_ic (p.2 i) with h2 | h2 <;> simp [h1, h2]

private lemma card_ySupport_eq {m : ℕ} (Y : Finset (Fin m)) :
    (Finset.univ.filter fun p : SympVec m ↦ ySupport p = Y).card = 3 ^ (m - Y.card) := by
  classical
  let e : {p : SympVec m // ySupport p = Y} ≃
      ({i : Fin m // i ∉ Y} → {ab : ZMod 2 × ZMod 2 // ab ≠ (1, 1)}) :=
    { toFun := fun p i ↦ ⟨(p.1.1 i.1, p.1.2 i.1), fun hab ↦ by
        have hmem : i.1 ∈ ySupport p.1 := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, congrArg Prod.fst hab, congrArg Prod.snd hab⟩
        rw [p.2] at hmem
        exact i.2 hmem⟩
      invFun := fun g ↦
        ⟨(fun i ↦ if hi : i ∈ Y then 1 else (g ⟨i, hi⟩).1.1,
          fun i ↦ if hi : i ∈ Y then 1 else (g ⟨i, hi⟩).1.2), by
          ext i; simp only [ySupport, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ Y
          · simp [hi]
          · rw [dite_eq_right hi, dite_eq_right hi]
            simp only [hi, iff_false]
            rintro ⟨h1, h2⟩; exact (g ⟨i, hi⟩).2 (Prod.ext h1 h2)⟩
      left_inv := fun p ↦ Subtype.ext <| Prod.ext
        (funext fun i ↦ by
          dsimp only
          by_cases hi : i ∈ Y
          · rw [dite_eq_left hi]; exact (Finset.mem_filter.mp (p.2.symm ▸ hi)).2.1.symm
          · rw [dite_eq_right hi])
        (funext fun i ↦ by
          dsimp only
          by_cases hi : i ∈ Y
          · rw [dite_eq_left hi]; exact (Finset.mem_filter.mp (p.2.symm ▸ hi)).2.2.symm
          · rw [dite_eq_right hi])
      right_inv := fun g ↦
        funext fun i ↦ Subtype.ext <| Prod.ext (dite_eq_right i.2) (dite_eq_right i.2) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,
    show Fintype.card {ab : ZMod 2 × ZMod 2 // ab ≠ (1, 1)} = 3 by decide,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

private lemma card_ySupport_card_eq {m k : ℕ} :
    (Finset.univ.filter fun p : SympVec m ↦ (ySupport p).card = k).card =
      m.choose k * 3 ^ (m - k) := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun p : SympVec m ↦ (ySupport p).card = k)
    (t := Finset.powersetCard k (Finset.univ : Finset (Fin m))) (f := ySupport)
    (fun p hp ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hp).2⟩)
  rw [hfib]
  have hsum : ∀ Y ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
      (Finset.filter (fun p ↦ ySupport p = Y)
        (Finset.univ.filter fun p : SympVec m ↦ (ySupport p).card = k)).card = 3 ^ (m - k) := by
    intro Y hY
    rw [← (Finset.mem_powersetCard.mp hY).2, ← card_ySupport_eq Y]
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hp ↦ hp.2, fun hp ↦ ⟨congrArg Finset.card hp, hp⟩⟩
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

private lemma card_dotProduct_eq (m : ℕ) (r : ZMod 2) :
    (Finset.univ.filter fun p : SympVec m ↦ p.1 ⬝ᵥ p.2 = r).card =
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ ↦ ((k : ZMod 2) = r)),
        m.choose k * 3 ^ (m - k) := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun p : SympVec m ↦ p.1 ⬝ᵥ p.2 = r)
    (t := (Finset.range (m + 1)).filter fun k : ℕ ↦ (k : ZMod 2) = r)
    (f := fun p : SympVec m ↦ (ySupport p).card)
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (ySupport p))),
      by rw [← dotProduct_eq_ySupport_card]; exact (Finset.mem_filter.mp hp).2⟩)
  rw [h]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← card_ySupport_card_eq]
  congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hp ↦ hp.2, fun hp ↦ ⟨by rw [dotProduct_eq_ySupport_card, hp]; exact
    (Finset.mem_filter.mp hk).2, hp⟩⟩

private lemma card_piece_param {n : ℕ} (d : GenPurityData n) (c₁ c₂ r : ZMod 2)
    (S : Finset (SympVec n))
    (hS : ∀ w, w ∈ S ↔ ∃ ta ∈ d.tA, ∃ tb ∈ d.tB,
      sympOmega ta tb = r ∧ (c₁ • d.a + ta) + (c₂ • d.b + tb) = w) :
    S.card = (Finset.univ.filter fun p : SympVec (n - 1) ↦ p.1 ⬝ᵥ p.2 = r).card := by
  let e₀ : Module.Basis (Fin (n - 1)) (ZMod 2) d.tA :=
    Module.finBasisOfFinrankEq (ZMod 2) d.tA d.htA_dim
  obtain ⟨f₀, hef₀⟩ := exists_symp_dual_basis d.tA d.tB d.htB_dim (nondeg_tA_tB_ic d) e₀
  let φ : SympVec (n - 1) → SympVec n := fun p ↦
    (c₁ • d.a + ∑ i, p.1 i • (e₀ i).1) + (c₂ • d.b + ∑ i, p.2 i • (f₀ i).1)
  have hω : ∀ p : SympVec (n - 1),
      sympOmega (∑ i, p.1 i • (e₀ i).1) (∑ j, p.2 j • (f₀ j).1) = p.1 ⬝ᵥ p.2 := fun p ↦ by
    rw [sympOmega_sum_smul_ic, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hij ↦ by
      rw [hef₀, ite_eq_right hij.symm, mul_zero]) (fun h ↦ (h (Finset.mem_univ i)).elim),
      hef₀, ite_eq_left rfl, mul_one]
  symm
  refine Finset.card_bij (fun p _ ↦ φ p) ?_ ?_ ?_
  · intro p hp
    rw [hS]
    refine ⟨∑ i, p.1 i • (e₀ i).1, Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (e₀ i).2,
      ∑ i, p.2 i • (f₀ i).1, Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (f₀ i).2,
      by rw [hω p, (Finset.mem_filter.mp hp).2], rfl⟩
  · intro p₁ _ p₂ _ hp
    have hta1 : ∑ i, p₁.1 i • (e₀ i).1 ∈ d.tA :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (e₀ i).2
    have hta2 : ∑ i, p₂.1 i • (e₀ i).1 ∈ d.tA :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (e₀ i).2
    have htb1 : ∑ i, p₁.2 i • (f₀ i).1 ∈ d.tB :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (f₀ i).2
    have htb2 : ∑ i, p₂.2 i • (f₀ i).1 ∈ d.tB :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (f₀ i).2
    obtain ⟨_, _, hta, htb⟩ := d.decomp_unique hta1 hta2 htb1 htb2 hp
    have ha' : (∑ i, p₁.1 i • e₀ i) = ∑ i, p₂.1 i • e₀ i := Subtype.ext (by simpa using hta)
    have hb' : (∑ i, p₁.2 i • f₀ i) = ∑ i, p₂.2 i • f₀ i := Subtype.ext (by simpa using htb)
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simpa [Finsupp.single_apply] using congrArg (fun z ↦ e₀.repr z i) ha'
    · simpa [Finsupp.single_apply] using congrArg (fun z ↦ f₀.repr z i) hb'
  · intro w hw
    rw [hS] at hw
    rcases hw with ⟨ta, hta, tb, htb, hω_eq, rfl⟩
    let p : SympVec (n - 1) := (e₀.repr ⟨ta, hta⟩, f₀.repr ⟨tb, htb⟩)
    have hta_eq : ∑ i, p.1 i • (e₀ i).1 = ta := by
      simpa only [p, Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (e₀.sum_repr ⟨ta, hta⟩)
    have htb_eq : ∑ i, p.2 i • (f₀ i).1 = tb := by
      simpa only [p, Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (f₀.sum_repr ⟨tb, htb⟩)
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [← hω p, hta_eq, htb_eq, hω_eq]
    · simp [φ, hta_eq, htb_eq]

private lemma filter_zmod2_zero_eq_even (m : ℕ) :
    (Finset.range (m + 1)).filter (fun k : ℕ ↦ ((k : ZMod 2) = 0)) =
      (Finset.range (m + 1)).filter Even := by
  ext k; simp [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma filter_zmod2_one_eq_odd (m : ℕ) :
    (Finset.range (m + 1)).filter (fun k : ℕ ↦ ((k : ZMod 2) = 1)) =
      (Finset.range (m + 1)).filter Odd := by
  ext k
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  rw [Nat.odd_iff]
  constructor
  · intro hk
    have hval := congrArg ZMod.val hk
    rw [ZMod.val_natCast] at hval
    exact hval
  · intro hk
    rw [← Nat.mod_add_div k 2, hk, Nat.cast_add, Nat.cast_mul,
      show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul, add_zero, Nat.cast_one]

/-- Doubled piece cardinalities `(2^{n-1} ± 1) * 2^{n-1}` valid for all `1 ≤ n`. -/
theorem GenPurityData.two_mul_card_pieces {n : ℕ} (d : GenPurityData n) :
    2 * d.finsetPieceAntiIn.card = (2 ^ (n - 1) + 1) * 2 ^ (n - 1) ∧
    2 * d.finsetPieceAntiOut.card = (2 ^ (n - 1) - 1) * 2 ^ (n - 1) ∧
    2 * d.finsetPieceCommInOut.card = (2 ^ (n - 1) - 1) * 2 ^ (n - 1) ∧
    2 * d.finsetPieceCommOutIn.card = (2 ^ (n - 1) - 1) * 2 ^ (n - 1) := by
  have h1 := card_piece_param d 0 0 0 d.finsetPieceAntiIn fun w ↦ by
    simp [d.mem_pieceAntiIn_iff]
  have h2 := card_piece_param d 1 1 1 d.finsetPieceAntiOut fun w ↦ by
    simp [d.mem_pieceAntiOut_iff]
  have h3 := card_piece_param d 0 1 1 d.finsetPieceCommInOut fun w ↦ by
    simp [d.mem_pieceCommInOut_iff]
  have h4 := card_piece_param d 1 0 1 d.finsetPieceCommOutIn fun w ↦ by
    simp [d.mem_pieceCommOutIn_iff]
  rw [card_dotProduct_eq, filter_zmod2_zero_eq_even] at h1
  rw [card_dotProduct_eq, filter_zmod2_one_eq_odd] at h2 h3 h4
  rw [h1, h2, h3, h4]
  exact ⟨two_mul_sum_even_choose_mul_three_pow (n - 1),
    two_mul_sum_odd_choose_mul_three_pow (n - 1),
    two_mul_sum_odd_choose_mul_three_pow (n - 1),
    two_mul_sum_odd_choose_mul_three_pow (n - 1)⟩

/-- Exact real-valued piece cardinalities `(2^{n-1} ± 1) * 2^{n-2}` valid for all `1 ≤ n`
(including `n = 1` where `2^{n-2} = 1/2`). -/
theorem GenPurityData.card_pieces_real {n : ℕ} (d : GenPurityData n) :
    (d.finsetPieceAntiIn.card : ℝ) = ((2 : ℝ) ^ (n - 1) + 1) * (2 : ℝ) ^ ((n : ℤ) - 2) ∧
    (d.finsetPieceAntiOut.card : ℝ) = ((2 : ℝ) ^ (n - 1) - 1) * (2 : ℝ) ^ ((n : ℤ) - 2) ∧
    (d.finsetPieceCommInOut.card : ℝ) = ((2 : ℝ) ^ (n - 1) - 1) * (2 : ℝ) ^ ((n : ℤ) - 2) ∧
    (d.finsetPieceCommOutIn.card : ℝ) = ((2 : ℝ) ^ (n - 1) - 1) * (2 : ℝ) ^ ((n : ℤ) - 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := d.two_mul_card_pieces
  have hpos1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  have hpow : (2 : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 2) = (2 : ℝ) ^ (n - 1) := by
    have hexp : (1 : ℤ) + ((n : ℤ) - 2) = ((n - 1 : ℕ) : ℤ) := by have := d.hn; omega
    calc (2 : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 2)
        = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ ((n : ℤ) - 2) := by simp
      _ = (2 : ℝ) ^ ((1 : ℤ) + ((n : ℤ) - 2)) := (zpow_add₀ (by norm_num) 1 ((n : ℤ) - 2)).symm
      _ = (2 : ℝ) ^ (n - 1) := by rw [hexp, zpow_natCast]
  have h1R : (2 : ℝ) * (d.finsetPieceAntiIn.card : ℝ) =
      ((2 : ℝ) ^ (n - 1) + 1) * (2 : ℝ) ^ (n - 1) := by exact_mod_cast h1
  have h2R : (2 : ℝ) * (d.finsetPieceAntiOut.card : ℝ) =
      ((2 : ℝ) ^ (n - 1) - 1) * (2 : ℝ) ^ (n - 1) := by
    have h2' := congrArg (Nat.cast (R := ℝ)) h2
    simpa [Nat.cast_sub hpos1] using h2'
  have h3R : (2 : ℝ) * (d.finsetPieceCommInOut.card : ℝ) =
      ((2 : ℝ) ^ (n - 1) - 1) * (2 : ℝ) ^ (n - 1) := by
    have h3' := congrArg (Nat.cast (R := ℝ)) h3
    simpa [Nat.cast_sub hpos1] using h3'
  have h4R : (2 : ℝ) * (d.finsetPieceCommOutIn.card : ℝ) =
      ((2 : ℝ) ^ (n - 1) - 1) * (2 : ℝ) ^ (n - 1) := by
    have h4' := congrArg (Nat.cast (R := ℝ)) h4
    simpa [Nat.cast_sub hpos1] using h4'
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [show ((2 : ℝ) ^ (n - 1) + 1) * (2 : ℝ) ^ (n - 1) =
      2 * (((2 : ℝ) ^ (n - 1) + 1) * (2 : ℝ) ^ ((n : ℤ) - 2)) by rw [← hpow]; ring]
  · linarith [show ((2 : ℝ) ^ (n - 1) - 1) * (2 : ℝ) ^ (n - 1) =
      2 * (((2 : ℝ) ^ (n - 1) - 1) * (2 : ℝ) ^ ((n : ℤ) - 2)) by rw [← hpow]; ring]
  · linarith [show ((2 : ℝ) ^ (n - 1) - 1) * (2 : ℝ) ^ (n - 1) =
      2 * (((2 : ℝ) ^ (n - 1) - 1) * (2 : ℝ) ^ ((n : ℤ) - 2)) by rw [← hpow]; ring]
  · linarith [show ((2 : ℝ) ^ (n - 1) - 1) * (2 : ℝ) ^ (n - 1) =
      2 * (((2 : ℝ) ^ (n - 1) - 1) * (2 : ℝ) ^ ((n : ℤ) - 2)) by rw [← hpow]; ring]

/-- Exact `ℕ`-valued cardinalities of all four disjoint pieces of `J` for `n ≥ 2`. -/
theorem GenPurityData.card_pieces {n : ℕ} (d : GenPurityData n) (hn2 : 2 ≤ n) :
    d.finsetPieceAntiIn.card = (2 ^ (n - 1) + 1) * 2 ^ (n - 2) ∧
    d.finsetPieceAntiOut.card = (2 ^ (n - 1) - 1) * 2 ^ (n - 2) ∧
    d.finsetPieceCommInOut.card = (2 ^ (n - 1) - 1) * 2 ^ (n - 2) ∧
    d.finsetPieceCommOutIn.card = (2 ^ (n - 1) - 1) * 2 ^ (n - 2) := by
  have h1 := card_piece_param d 0 0 0 d.finsetPieceAntiIn fun w ↦ by
    simp [d.mem_pieceAntiIn_iff]
  have h2 := card_piece_param d 1 1 1 d.finsetPieceAntiOut fun w ↦ by
    simp [d.mem_pieceAntiOut_iff]
  have h3 := card_piece_param d 0 1 1 d.finsetPieceCommInOut fun w ↦ by
    simp [d.mem_pieceCommInOut_iff]
  have h4 := card_piece_param d 1 0 1 d.finsetPieceCommOutIn fun w ↦ by
    simp [d.mem_pieceCommOutIn_iff]
  rw [card_dotProduct_eq, filter_zmod2_zero_eq_even] at h1
  rw [card_dotProduct_eq, filter_zmod2_one_eq_odd] at h2 h3 h4
  have hm : 1 ≤ n - 1 := by omega
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hsub] using sum_even_choose_mul_three_pow hm
  · simpa [hsub] using sum_odd_choose_mul_three_pow hm
  · simpa [hsub] using sum_odd_choose_mul_three_pow hm
  · simpa [hsub] using sum_odd_choose_mul_three_pow hm

/-- Alternate combinatorial proof that $|J| = 2^{n-1}(2^n - 1)$ by summing the four piece
cardinalities. -/
theorem GenPurityData.card_finsetJ_of_pieces {n : ℕ} (d : GenPurityData n) :
    d.finsetJ.card = 2 ^ (n - 1) * (2 ^ n - 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := d.two_mul_card_pieces
  have hsum := d.card_finsetJ_eq_sum_pieces
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hn := d.hn; conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hpos1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  have hposn : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  zify [hposn]; zify [hpos1] at h1 h2 h3 h4; zify at hsum hpow; nlinarith

/-- Alternate form $|J| = (2^n + 1)(2^{n-1} - 1) + 1$ corresponding to `2^n + 1` maximal Abelian
fibers of `2^{n-1} - 1` non-identity elements plus the identity. -/
theorem GenPurityData.card_finsetJ_alt {n : ℕ} (d : GenPurityData n) :
    d.finsetJ.card = (2 ^ n + 1) * (2 ^ (n - 1) - 1) + 1 := by
  rw [d.card_finsetJ_of_pieces]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hn := d.hn; conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hpos1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  have hposn : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  zify [hpos1, hposn]; zify at hpow; nlinarith

/-- Cardinality $|J^\circ| = 2^{n-1}(2^n - 1) - 1$ for $J^\circ = J \setminus \{\mathbf{1}\}$. -/
theorem GenPurityData.card_finsetJCircle {n : ℕ} (d : GenPurityData n) :
    d.finsetJCircle.card = 2 ^ (n - 1) * (2 ^ n - 1) - 1 := by
  rw [d.finsetJCircle_def,
    Finset.card_erase_of_mem ((d.mem_finsetJ_iff 0).mpr d.zero_mem_setJ), d.card_finsetJ_of_pieces]

/-! ### 2. Main Purity Invariance Theorem -/

/-- Idempotent-projector form of Theorem 1: for any Hermitian
unit-trace idempotent `ρ` and any `d : GenPurityData n`, `bzInfo ρ d.finsetJ = 2 ^ (n - 1)`. -/
theorem GenPurityData.bzInfo_finsetJ_of_idempotent {n : ℕ} (d : GenPurityData n)
    {ρ : Matrix (PauliVec n) (PauliVec n) ℂ}
    (hH : ρ.IsHermitian) (htr : ρ.trace = 1) (hidem : ρ * ρ = ρ) :
    bzInfo ρ d.finsetJ = (2 ^ (n - 1) : ℝ) := by
  have hform := bzInfo_eq_subsetCommutant_formula_of_idempotent d.hn d.finsetJ hH htr hidem
  set E : Finset (SympVec n) := Finset.univ.erase 0
  set m : ℝ := (2 ^ (n - 1) : ℝ)
  have hm_pos : 0 < m := by positivity
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have h2n : (2 ^ n : ℝ) = 2 * m := by
    have hn' : n = (n - 1) + 1 := by have := d.hn; omega
    conv_lhs => rw [hn', pow_succ']
  have hcardJ : (d.finsetJ.card : ℝ) = m * (2 * m - 1) := by
    have hc := congrArg (Nat.cast (R := ℝ)) d.card_finsetJ
    have hposn : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.cast_mul, Nat.cast_sub hposn, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one] at hc
    rwa [h2n] at hc
  have hterm : ∀ P ∈ E,
      ((subsetCommutant d.finsetJ P).card : ℝ) * blochCoeff ρ P ^ 2 =
        m * (m * blochCoeff ρ P ^ 2 -
          if P ∈ d.finsetJ then blochCoeff ρ P ^ 2 else 0) := by
    intro P hPE
    have hP0 : P ≠ 0 := (Finset.mem_erase.mp hPE).1
    by_cases hPJ : P ∈ d.finsetJ
    · have hPJ' : P ∈ d.setJ := (d.mem_finsetJ_iff P).mp hPJ
      have hc := congrArg (Nat.cast (R := ℝ))
        (d.card_subsetCommutant_finsetJ_of_mem_setJ hPJ' hP0)
      have hpos1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
      rw [Nat.cast_mul, Nat.cast_sub hpos1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hc
      rw [hc, ite_eq_left hPJ]
      dsimp only [m]
      ring
    · have hPL : P ∈ d.setL := (d.mem_setL_iff P).mpr fun hs ↦ hPJ ((d.mem_finsetJ_iff P).mpr hs)
      have hc : (subsetCommutant d.finsetJ P).card = 2 ^ (n - 1) * 2 ^ (n - 1) := by
        rw [d.card_subsetCommutant_finsetJ_of_mem_setL hPL,
          show (4 : ℕ) = 2 * 2 by rfl, mul_pow]
      have hcR := congrArg (Nat.cast (R := ℝ)) hc
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcR
      rw [hcR, ite_eq_right hPJ]
      dsimp only [m]
      ring
  have hsum_tot : ∑ P ∈ E, blochCoeff ρ P ^ 2 = 2 * m - 1 := by
    rw [sum_blochCoeff_sq_of_idempotent hH htr hidem, h2n]
  have hfilt : E.filter (· ∈ d.finsetJ) = d.finsetJ.erase 0 := by
    ext P; simp [E, Finset.mem_erase, Finset.mem_filter, and_comm]
  have h0J : (0 : SympVec n) ∈ d.finsetJ := (d.mem_finsetJ_iff 0).mpr d.zero_mem_setJ
  have hsum_J : ∑ P ∈ E, (if P ∈ d.finsetJ then blochCoeff ρ P ^ 2 else 0) =
      bzInfo ρ d.finsetJ - 1 := by
    rw [← Finset.sum_filter, hfilt, bzInfo_apply]
    have hsplit := Finset.add_sum_erase d.finsetJ (fun P ↦ blochCoeff ρ P ^ 2) h0J
    rw [blochCoeff_zero htr, one_pow] at hsplit
    linarith
  have hsum_comm :
      ∑ P ∈ E, ((subsetCommutant d.finsetJ P).card : ℝ) * blochCoeff ρ P ^ 2 =
        m * (m * (2 * m - 1) - (bzInfo ρ d.finsetJ - 1)) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum_tot, hsum_J]
  change bzInfo ρ d.finsetJ =
      ((1 - m) / m) * (d.finsetJ.card : ℝ) +
        m⁻¹ * ∑ P ∈ E, ((subsetCommutant d.finsetJ P).card : ℝ) * blochCoeff ρ P ^ 2 at hform
  rw [hcardJ, hsum_comm, ← mul_assoc m⁻¹, inv_mul_cancel₀ hm_ne, one_mul] at hform
  have hsimp : ((1 - m) / m) * (m * (2 * m - 1)) = (1 - m) * (2 * m - 1) := by
    field_simp [hm_ne]
  rw [hsimp] at hform
  nlinarith

/-- **Theorem 1** (`\label{thm: invariance}`, `ExplicitConstruction.tex:158-160`):
for every $n \ge 1$, every Clifford-extended purity-invariant datum `d : GenPurityData n`, and
every unit pure state `ψ` (`‖ψ‖ = 1`), $I_\psi(J) = 2^{n-1}$. -/
theorem GenPurityData.bzInfo_finsetJ_pure {n : ℕ} (d : GenPurityData n)
    {ψ : EuclideanSpace ℂ (PauliVec n)} (hψ : ‖ψ‖ = 1) :
    bzInfo (pureStateDensity ψ) d.finsetJ = (2 ^ (n - 1) : ℝ) :=
  d.bzInfo_finsetJ_of_idempotent (pureStateDensity_isHermitian ψ)
    (isDensityMatrix_pureStateDensity hψ).trace (pureStateDensity_mul_self_of_norm_eq_one hψ)

/-- Every subset `d.finsetJ` (`d : GenPurityData n`) is an $n$-qubit purity invariant. -/
theorem GenPurityData.isPurityInvariant_finsetJ {n : ℕ} (d : GenPurityData n) :
    IsPurityInvariant d.finsetJ :=
  (isPurityInvariant_iff d.finsetJ).mpr ⟨(2 ^ (n - 1) : ℝ), fun _ hψ ↦ d.bzInfo_finsetJ_pure hψ⟩

/-- Canonical `(stdAX n, stdAZ n)` specialization of `PurityData.finsetJ = d.toGen.finsetJ`. -/
theorem PurityData.finsetJ_eq_toGen {n : ℕ} (d : PurityData n) : d.finsetJ = d.toGen.finsetJ := by
  ext w; rw [d.mem_finsetJ_iff, d.toGen.mem_finsetJ_iff]

/-- Canonical `(stdAX n, stdAZ n)` specialization of `PurityData.finsetL = d.toGen.finsetL`. -/
theorem PurityData.finsetL_eq_toGen {n : ℕ} (d : PurityData n) : d.finsetL = d.toGen.finsetL := by
  ext w; rw [d.mem_finsetL_iff, d.toGen.mem_finsetL_iff]

/-- **Theorem 1** for standard `PurityData n`:
$I_\psi(J) = 2^{n-1}$ for every unit pure state `‖ψ‖ = 1`. -/
theorem PurityData.bzInfo_finsetJ_pure {n : ℕ} (d : PurityData n)
    {ψ : EuclideanSpace ℂ (PauliVec n)} (hψ : ‖ψ‖ = 1) :
    bzInfo (pureStateDensity ψ) d.finsetJ = (2 ^ (n - 1) : ℝ) := by
  rw [d.finsetJ_eq_toGen]
  exact d.toGen.bzInfo_finsetJ_pure hψ

/-- Every standard subset `d.finsetJ` (`d : PurityData n`) is an $n$-qubit purity invariant. -/
theorem PurityData.isPurityInvariant_finsetJ {n : ℕ} (d : PurityData n) :
    IsPurityInvariant d.finsetJ := by
  rw [d.finsetJ_eq_toGen]
  exact d.toGen.isPurityInvariant_finsetJ

/-- Non-identity purity-invariant value $I_\psi(J^\circ) = 2^{n-1} - 1$ for unit pure states. -/
theorem GenPurityData.bzInfo_finsetJCircle_pure {n : ℕ} (d : GenPurityData n)
    {ψ : EuclideanSpace ℂ (PauliVec n)} (hψ : ‖ψ‖ = 1) :
    bzInfo (pureStateDensity ψ) d.finsetJCircle = (2 ^ (n - 1) : ℝ) - 1 := by
  have h0J : (0 : SympVec n) ∈ d.finsetJ := (d.mem_finsetJ_iff 0).mpr d.zero_mem_setJ
  have hsplit := Finset.add_sum_erase d.finsetJ
    (fun P ↦ blochCoeff (pureStateDensity ψ) P ^ 2) h0J
  rw [blochCoeff_zero (isDensityMatrix_pureStateDensity hψ).trace, one_pow,
    ← d.finsetJCircle_def, ← bzInfo_apply, ← bzInfo_apply, d.bzInfo_finsetJ_pure hψ] at hsplit
  linarith

/-- `d.finsetJCircle` is a purity invariant with constant value $2^{n-1} - 1$. -/
theorem GenPurityData.isPurityInvariant_finsetJCircle {n : ℕ} (d : GenPurityData n) :
    IsPurityInvariant d.finsetJCircle :=
  (isPurityInvariant_iff _).mpr ⟨(2 ^ (n - 1) : ℝ) - 1, fun _ hψ ↦ d.bzInfo_finsetJCircle_pure hψ⟩

/-- Complementary purity-invariant value $I_\psi(L) = 2^{n-1}$ (`ExplicitConstruction.tex:56`). -/
theorem GenPurityData.bzInfo_finsetL_pure {n : ℕ} (d : GenPurityData n)
    {ψ : EuclideanSpace ℂ (PauliVec n)} (hψ : ‖ψ‖ = 1) :
    bzInfo (pureStateDensity ψ) d.finsetL = (2 ^ (n - 1) : ℝ) := by
  have hcompl : d.finsetL = d.finsetJᶜ := by
    ext w; rw [d.mem_finsetL_iff, Finset.mem_compl, d.mem_finsetJ_iff]
  have hadd := bzInfo_add_compl (pureStateDensity ψ) d.finsetJ
  rw [← hcompl, d.bzInfo_finsetJ_pure hψ, bzInfo_univ_pure hψ] at hadd
  have h2n : (2 ^ n : ℝ) = 2 * (2 ^ (n - 1) : ℝ) := by
    have hn' : n = (n - 1) + 1 := by have := d.hn; omega
    conv_lhs => rw [hn', pow_succ']
  linarith

/-- The complementary set `d.finsetL` is also a purity invariant (`ExplicitConstruction.tex:56`). -/
theorem GenPurityData.isPurityInvariant_finsetL {n : ℕ} (d : GenPurityData n) :
    IsPurityInvariant d.finsetL :=
  (isPurityInvariant_iff _).mpr ⟨(2 ^ (n - 1) : ℝ), fun _ hψ ↦ d.bzInfo_finsetL_pure hψ⟩

/-! ### 3. Universal `PurityPair` Parameterization and Clifford Covariance -/

/-- The standard single-qubit Pauli operators `(pauliXi, pauliZi)` form a symplectic basis of
`SympVec n`. -/
theorem isSympBasis_std (n : ℕ) : IsSympBasis (pauliXi (n := n)) (pauliZi (n := n)) := by
  rw [isSympBasis_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp [sympOmega_def, pauliXi_eq]
  · simp [sympOmega_def, pauliZi_eq]
  · simp [sympOmega_def, pauliXi_eq, pauliZi_eq, Pi.single_apply, eq_comm]

/-- `phiZeroOne` vanishes at `0`. -/
@[simp]
theorem GenPurityData.phiZeroOne_zero {n : ℕ} (d : GenPurityData n) : d.phiZeroOne 0 = 0 :=
  (d.phiZeroOne_eq_zero_iff 0).mpr d.zero_mem_setJ

/-- `phiZeroOne` is homogeneous over `ZMod 2`. -/
theorem GenPurityData.phiZeroOne_smul {n : ℕ} (d : GenPurityData n) (c : ZMod 2) (w : SympVec n) :
    d.phiZeroOne (c • w) = c * d.phiZeroOne w := by
  rcases zmod2_cases_ic c with rfl | rfl <;> simp

private lemma phiZeroOne_sum_comm {n : ℕ} {ι : Type*} (d : GenPurityData n)
    (s : Finset ι) (g : ι → SympVec n)
    (hcomm : ∀ i ∈ s, ∀ j ∈ s, sympOmega (g i) (g j) = 0) :
    d.phiZeroOne (∑ i ∈ s, g i) = ∑ i ∈ s, d.phiZeroOne (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, d.phiZeroOne_add]
    have hω : sympOmega (g a) (∑ i ∈ s, g i) = 0 := by
      rw [sympOmega_sum_right_ic]
      exact Finset.sum_eq_zero fun i hi ↦
        hcomm a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
    rw [hω, add_zero, ih]
    exact fun i hi j hj ↦ hcomm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)

private lemma phiZeroOne_std_decomp {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    d.phiZeroOne w = w.1 ⬝ᵥ w.2 + (fun i ↦ d.phiZeroOne (pauliXi i)) ⬝ᵥ w.1 +
      (fun i ↦ d.phiZeroOne (pauliZi i)) ⬝ᵥ w.2 := by
  have hw : w = (∑ i : Fin n, w.1 i • pauliXi i) + (∑ i : Fin n, w.2 i • pauliZi i) := by
    ext k
    · simp only [Prod.fst_add, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, pauliXi_eq, pauliZi_eq, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj.symm])
        (fun h ↦ (h (Finset.mem_univ k)).elim)]
      simp
    · simp only [Prod.snd_add, Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, pauliXi_eq, pauliZi_eq, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj.symm])
        (fun h ↦ (h (Finset.mem_univ k)).elim)]
      simp
  have hx : d.phiZeroOne (∑ i : Fin n, w.1 i • pauliXi i) =
      (fun i ↦ d.phiZeroOne (pauliXi i)) ⬝ᵥ w.1 := by
    rw [phiZeroOne_sum_comm d Finset.univ _ fun i _ j _ ↦ by
      rw [sympOmega_smul_left, sympOmega_smul_right, (isSympBasis_std n).omega_ee i j]; simp]
    simp only [d.phiZeroOne_smul, dotProduct, mul_comm]
  have hz : d.phiZeroOne (∑ i : Fin n, w.2 i • pauliZi i) =
      (fun i ↦ d.phiZeroOne (pauliZi i)) ⬝ᵥ w.2 := by
    rw [phiZeroOne_sum_comm d Finset.univ _ fun i _ j _ ↦ by
      rw [sympOmega_smul_left, sympOmega_smul_right, (isSympBasis_std n).omega_ff i j]; simp]
    simp only [d.phiZeroOne_smul, dotProduct, mul_comm]
  have hω : sympOmega (∑ i : Fin n, w.1 i • pauliXi i) (∑ j : Fin n, w.2 j • pauliZi j) =
      w.1 ⬝ᵥ w.2 := by
    rw [sympOmega_sum_smul_ic, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by
      rw [(isSympBasis_std n).omega_ef i j, ite_eq_right hj.symm, mul_zero])
      (fun h ↦ (h (Finset.mem_univ i)).elim),
      (isSympBasis_std n).omega_ef i i, ite_eq_left rfl, mul_one]
  conv_lhs => rw [hw]
  rw [d.phiZeroOne_add, hx, hz, hω]
  ring

private lemma phiZeroOne_std_dot_eq_one {n : ℕ} (d : GenPurityData n) :
    (fun i ↦ d.phiZeroOne (pauliXi i)) ⬝ᵥ (fun i ↦ d.phiZeroOne (pauliZi i)) = 1 := by
  have hg := (d.gaussSum_eq_of_isSympBasis (isSympBasis_std n)).symm.trans d.gaussSum_eq
  set S : ℕ := ∑ i : Fin n, (d.phiZeroOne (pauliXi i) * d.phiZeroOne (pauliZi i)).val
  have hpow : (-1 : ℤ) ^ S = -1 := by
    have h2 : (2 ^ n : ℤ) ≠ 0 := by positivity
    exact mul_left_cancel₀ h2 (by linarith)
  have hcast : ((S : ZMod 2)) =
      (fun i ↦ d.phiZeroOne (pauliXi i)) ⬝ᵥ (fun i ↦ d.phiZeroOne (pauliZi i)) := by
    simp only [S, dotProduct, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ ZMod.natCast_zmod_val _
  rcases zmod2_cases_ic
      ((fun i ↦ d.phiZeroOne (pauliXi i)) ⬝ᵥ (fun i ↦ d.phiZeroOne (pauliZi i))) with h0 | h1
  · exfalso
    rw [← hcast, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd] at h0
    rw [h0.neg_one_pow] at hpow
    norm_num at hpow
  · exact h1

/-- Canonical `PurityPair n` extracted from any `d : GenPurityData n` by evaluating `d.phiZeroOne`
on the reference standard generators `(pauliXi, pauliZi)` (`App-ProofCounting.tex:26`). -/
noncomputable def GenPurityData.toPurityPair {n : ℕ} (d : GenPurityData n) : PurityPair n where
  u := fun i ↦ d.phiZeroOne (pauliXi i)
  v := fun i ↦ d.phiZeroOne (pauliZi i)
  huv := phiZeroOne_std_dot_eq_one d

/-- `d.toPurityPair` reproduces `d.phiZeroOne` identically on `SympVec n`. -/
theorem GenPurityData.phiZeroOne_toPurityPair {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    ((d.toPurityPair).toData d.hn).toGen.phiZeroOne w = d.phiZeroOne w := by
  rw [PurityPair.phiZeroOne_toData, phiZeroOne_std_decomp]
  rfl

/-- Every generalized purity-invariant set `d.setJ` already arises from `PurityData n` over the
fixed reference subgroups `(stdAX n, stdAZ n)` (`ExplicitConstruction.tex:63`,
`App-ProofCounting.tex:26`). -/
theorem GenPurityData.setJ_toPurityPair {n : ℕ} (d : GenPurityData n) :
    ((d.toPurityPair).toData d.hn).setJ = d.setJ := by
  ext w
  rw [PurityData.mem_setJ_iff, ← ((d.toPurityPair).toData d.hn).toGen.phiZeroOne_eq_zero_iff,
    ← d.phiZeroOne_eq_zero_iff, d.phiZeroOne_toPurityPair]

/-- Finset version of `GenPurityData.setJ_toPurityPair`:
`((d.toPurityPair).toData d.hn).finsetJ = d.finsetJ`. -/
theorem GenPurityData.finsetJ_toPurityPair {n : ℕ} (d : GenPurityData n) :
    ((d.toPurityPair).toData d.hn).finsetJ = d.finsetJ := by
  ext w
  rw [PurityData.mem_finsetJ_iff, d.mem_finsetJ_iff, ← PurityData.mem_setJ_iff,
    d.setJ_toPurityPair]

private lemma finrank_map_conjSympEquiv {n : ℕ} (U : cliffordGroup n)
    (M : Submodule (ZMod 2) (SympVec n)) :
    Module.finrank (ZMod 2) ↥(M.map (conjSympEquiv U).toLinearMap) = Module.finrank (ZMod 2) M := by
  let e : M ≃ₗ[ZMod 2] ↥(M.map (conjSympEquiv U).toLinearMap) :=
    { toFun := fun x ↦ ⟨conjSympEquiv U x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨(conjSympEquiv U).symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        have hxeq : (conjSympEquiv U).symm y.1 = x := by
          rw [← hxy]; exact (conjSympEquiv U).symm_apply_apply x
        exact hxeq ▸ hx⟩
      left_inv := fun x ↦ Subtype.ext ((conjSympEquiv U).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((conjSympEquiv U).apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add (conjSympEquiv U) x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (conjSympEquiv U) c x.1) }
  exact e.symm.finrank_eq

/-- Action of a Clifford unitary `U : cliffordGroup n` on generalized purity-invariant data
`d : GenPurityData n` by symplectic conjugation `conjSympEquiv U`. -/
noncomputable def GenPurityData.mapClifford {n : ℕ} (U : cliffordGroup n) (d : GenPurityData n) :
    GenPurityData n where
  hn := d.hn
  A := d.A.map (conjSympEquiv U).toLinearMap
  B := d.B.map (conjSympEquiv U).toLinearMap
  hA := by
    rw [isMaxAbelian_iff]
    refine ⟨(isAbelianSubgroup_iff _).mpr ?_, (finrank_map_conjSympEquiv U d.A).trans d.hA.finrank⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    simp only [LinearEquiv.coe_coe, conjSympEquiv_apply, sympOmega_sympAction]
    exact d.hA.abelian hu hv
  hB := by
    rw [isMaxAbelian_iff]
    refine ⟨(isAbelianSubgroup_iff _).mpr ?_, (finrank_map_conjSympEquiv U d.B).trans d.hB.finrank⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    simp only [LinearEquiv.coe_coe, conjSympEquiv_apply, sympOmega_sympAction]
    exact d.hB.abelian hu hv
  hAB := by
    rw [eq_bot_iff]
    rintro w ⟨⟨x, hxA, rfl⟩, ⟨y, hyB, hyx⟩⟩
    have hxy : x = y := (conjSympEquiv U).injective hyx.symm
    have hx0 : x ∈ (⊥ : Submodule (ZMod 2) (SympVec n)) := d.hAB ▸ ⟨hxA, hxy ▸ hyB⟩
    rw [Submodule.mem_bot] at hx0
    rw [hx0, map_zero]
    exact Submodule.zero_mem ⊥
  tA := d.tA.map (conjSympEquiv U).toLinearMap
  tB := d.tB.map (conjSympEquiv U).toLinearMap
  htA_le := Submodule.map_mono d.htA_le
  htB_le := Submodule.map_mono d.htB_le
  htA_dim := (finrank_map_conjSympEquiv U d.tA).trans d.htA_dim
  htB_dim := (finrank_map_conjSympEquiv U d.tB).trans d.htB_dim
  a := sympAction U d.a
  b := sympAction U d.b
  ha_mem := ⟨d.a, d.ha_mem, conjSympEquiv_apply U d.a⟩
  hb_mem := ⟨d.b, d.hb_mem, conjSympEquiv_apply U d.b⟩
  ha_not_mem := by
    rintro ⟨x, hx, hxa⟩
    rw [LinearEquiv.coe_coe, ← conjSympEquiv_apply U d.a] at hxa
    exact d.ha_not_mem ((conjSympEquiv U).injective hxa ▸ hx)
  hb_not_mem := by
    rintro ⟨x, hx, hxb⟩
    rw [LinearEquiv.coe_coe, ← conjSympEquiv_apply U d.b] at hxb
    exact d.hb_not_mem ((conjSympEquiv U).injective hxb ▸ hx)
  ha_comm := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [LinearEquiv.coe_coe, conjSympEquiv_apply, sympOmega_sympAction]
    exact d.ha_comm y hy
  hb_comm := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [LinearEquiv.coe_coe, conjSympEquiv_apply, sympOmega_sympAction]
    exact d.hb_comm x hx

/-- `phiZeroOne` is equivariant under `GenPurityData.mapClifford`. -/
theorem GenPurityData.phiZeroOne_mapClifford {n : ℕ} (U : cliffordGroup n) (d : GenPurityData n)
    (w : SympVec n) :
    (d.mapClifford U).phiZeroOne (sympAction U w) = d.phiZeroOne w := by
  obtain ⟨hta, htb, hw⟩ := d.decomp_spec w
  set q := d.decomp w
  have hwU : sympAction U w =
      (q.1 • (d.mapClifford U).a + sympAction U q.2.2.1) +
        (q.2.1 • (d.mapClifford U).b + sympAction U q.2.2.2) := by
    conv_lhs => rw [hw, ← conjSympEquiv_apply]
    simp only [map_add, map_smul, conjSympEquiv_apply, GenPurityData.mapClifford]
  have htaU : sympAction U q.2.2.1 ∈ (d.mapClifford U).tA := by
    dsimp [GenPurityData.mapClifford]
    exact Submodule.mem_map.mpr ⟨q.2.2.1, hta, conjSympEquiv_apply U _⟩
  have htbU : sympAction U q.2.2.2 ∈ (d.mapClifford U).tB := by
    dsimp [GenPurityData.mapClifford]
    exact Submodule.mem_map.mpr ⟨q.2.2.2, htb, conjSympEquiv_apply U _⟩
  rw [hwU, (d.mapClifford U).phiZeroOne_decomp htaU htbU]
  conv_rhs => rw [hw]
  rw [d.phiZeroOne_decomp hta htb]
  have hA : q.1 • (d.mapClifford U).a + sympAction U q.2.2.1 =
      sympAction U (q.1 • d.a + q.2.2.1) := by
    conv_rhs => rw [← conjSympEquiv_apply, map_add, map_smul]
    simp only [conjSympEquiv_apply, GenPurityData.mapClifford]
  have hB : q.2.1 • (d.mapClifford U).b + sympAction U q.2.2.2 =
      sympAction U (q.2.1 • d.b + q.2.2.2) := by
    conv_rhs => rw [← conjSympEquiv_apply, map_add, map_smul]
    simp only [conjSympEquiv_apply, GenPurityData.mapClifford]
  rw [hA, hB, sympOmega_sympAction]

/-- Clifford conjugation maps `d.finsetJ` to `(d.mapClifford U).finsetJ`. -/
theorem GenPurityData.finsetJ_mapClifford {n : ℕ} (U : cliffordGroup n) (d : GenPurityData n) :
    (d.mapClifford U).finsetJ = d.finsetJ.image (sympAction U) := by
  ext w
  simp only [GenPurityData.mem_finsetJ_iff, Finset.mem_image]
  constructor
  · intro hw
    refine ⟨sympAction U⁻¹ w, ?_, ?_⟩
    · rw [← d.phiZeroOne_eq_zero_iff, ← d.phiZeroOne_mapClifford U, ← sympAction_mul,
        mul_inv_cancel, sympAction_one]
      exact ((d.mapClifford U).phiZeroOne_eq_zero_iff w).mpr hw
    · rw [← sympAction_mul, mul_inv_cancel, sympAction_one]
  · rintro ⟨v, hv, rfl⟩
    rw [← (d.mapClifford U).phiZeroOne_eq_zero_iff, d.phiZeroOne_mapClifford U]
    exact (d.phiZeroOne_eq_zero_iff v).mpr hv

/-- Every generalized purity-invariant finset `d.finsetJ` is Clifford-conjugate to the canonical
purity-invariant finset `(canonicalPurityData d.hn).finsetJ`. -/
theorem GenPurityData.exists_clifford_image_canonical {n : ℕ} (d : GenPurityData n) :
    ∃ U : cliffordGroup n,
      d.finsetJ = ((canonicalPurityData d.hn).finsetJ).image (sympAction U) := by
  obtain ⟨U, _, _, htA, ha, htB, hb, _, _⟩ := exists_clifford_conj_genPurityData d
  have himg : d.finsetJ.image (sympAction U) = (canonicalPurityData d.hn).finsetJ := by
    ext w
    simp only [Finset.mem_image, d.mem_finsetJ_iff, PurityData.mem_finsetJ_iff]
    set c := (canonicalPurityData d.hn).toGen
    have hphi : ∀ v : SympVec n, c.phiZeroOne (sympAction U v) = d.phiZeroOne v := fun v ↦ by
      obtain ⟨hva, hvb, hv⟩ := d.decomp_spec v
      set q := d.decomp v
      have hva' : sympAction U q.2.2.1 ∈ c.tB := by
        rw [PurityData.toGen_tB, ← htA]; exact ⟨q.2.2.1, hva, conjSympEquiv_apply U _⟩
      have hvb' : sympAction U q.2.2.2 ∈ c.tA := by
        rw [PurityData.toGen_tA, ← htB]; exact ⟨q.2.2.2, hvb, conjSympEquiv_apply U _⟩
      have hvU : sympAction U v =
          (q.2.1 • c.a + sympAction U q.2.2.2) + (q.1 • c.b + sympAction U q.2.2.1) := by
        conv_lhs => rw [hv, ← conjSympEquiv_apply]
        simp only [c, map_add, map_smul, conjSympEquiv_apply, ha, hb,
          PurityData.toGen_a, PurityData.toGen_b]
        exact add_comm (_ : SympVec n) _
      rw [hvU, c.phiZeroOne_decomp hvb' hva']
      conv_rhs => rw [hv]
      rw [d.phiZeroOne_decomp hva hvb]
      have h1 : q.2.1 • c.a + sympAction U q.2.2.2 = sympAction U (q.2.1 • d.b + q.2.2.2) := by
        conv_rhs => rw [← conjSympEquiv_apply, map_add, map_smul]
        simp only [c, conjSympEquiv_apply, hb, PurityData.toGen_a]
      have h2 : q.1 • c.b + sympAction U q.2.2.1 = sympAction U (q.1 • d.a + q.2.2.1) := by
        conv_rhs => rw [← conjSympEquiv_apply, map_add, map_smul]
        simp only [c, conjSympEquiv_apply, ha, PurityData.toGen_b]
      rw [h1, h2, sympOmega_comm, sympOmega_sympAction]
      ring
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (c.phiZeroOne_eq_zero_iff _).mp ((hphi v).trans ((d.phiZeroOne_eq_zero_iff v).mpr hv))
    · intro hw
      refine ⟨sympAction U⁻¹ w, ?_, by rw [← sympAction_mul, mul_inv_cancel, sympAction_one]⟩
      apply (d.phiZeroOne_eq_zero_iff _).mp
      rw [← hphi, ← sympAction_mul, mul_inv_cancel, sympAction_one]
      exact (c.phiZeroOne_eq_zero_iff w).mpr hw
  refine ⟨U⁻¹, ?_⟩
  rw [← himg, Finset.image_image]
  ext v
  simp [Function.comp_def, ← sympAction_mul, sympAction_one]

/-- The family of purity-invariant finsets in `SympVec n` generated by `PurityData n`
(`ExplicitConstruction.tex:39`, Def. 1). -/
def purityFamilyFinsets (n : ℕ) : Set (Finset (SympVec n)) :=
  {S | ∃ d : PurityData n, S = d.finsetJ}

/-- Definitional membership characterization for `purityFamilyFinsets`. -/
@[simp]
theorem mem_purityFamilyFinsets_iff {n : ℕ} (S : Finset (SympVec n)) :
    S ∈ purityFamilyFinsets n ↔ ∃ d : PurityData n, S = d.finsetJ :=
  Iff.rfl

/-- The Clifford-extended family of purity-invariant finsets generated by `GenPurityData n`. -/
def genPurityFamilyFinsets (n : ℕ) : Set (Finset (SympVec n)) :=
  {S | ∃ d : GenPurityData n, S = d.finsetJ}

/-- Definitional membership characterization for `genPurityFamilyFinsets`. -/
@[simp]
theorem mem_genPurityFamilyFinsets_iff {n : ℕ} (S : Finset (SympVec n)) :
    S ∈ genPurityFamilyFinsets n ↔ ∃ d : GenPurityData n, S = d.finsetJ :=
  Iff.rfl

/-- Standard `PurityData n` and Clifford-extended `GenPurityData n` generate the exact same family
of subsets (`ExplicitConstruction.tex:63`, `App-ProofCounting.tex:26`). -/
theorem purityFamilyFinsets_eq_genPurityFamilyFinsets (n : ℕ) :
    purityFamilyFinsets n = genPurityFamilyFinsets n := by
  ext S
  simp only [mem_purityFamilyFinsets_iff, mem_genPurityFamilyFinsets_iff]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d.toGen, d.finsetJ_eq_toGen⟩
  · rintro ⟨d, rfl⟩
    exact ⟨(d.toPurityPair).toData d.hn, d.finsetJ_toPurityPair.symm⟩

/-- For `1 ≤ n`, `purityFamilyFinsets n` equals the range of `p ↦ (p.toData hn).finsetJ` over
`PurityPair n`. -/
theorem purityFamilyFinsets_eq_purityPair_range {n : ℕ} (hn : 1 ≤ n) :
    purityFamilyFinsets n = Set.range (fun p : PurityPair n ↦ (p.toData hn).finsetJ) := by
  rw [purityFamilyFinsets_eq_genPurityFamilyFinsets]
  ext S
  simp only [mem_genPurityFamilyFinsets_iff, Set.mem_range]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d.toPurityPair, d.finsetJ_toPurityPair⟩
  · rintro ⟨p, rfl⟩
    exact ⟨(p.toData hn).toGen, (p.toData hn).finsetJ_eq_toGen⟩

/-- **Lemma 6** (`\label{lm: Clifford covariance}`, `ExplicitConstruction.tex:180-182`,
`App-ProofCliffordInvariance.tex:3-9`): the family of purity invariants forms a single orbit under
Clifford conjugation of any reference subset `d₀.finsetJ`. -/
theorem purityFamilyFinsets_eq_cliffordOrbit {n : ℕ} (d₀ : GenPurityData n) :
    purityFamilyFinsets n =
      {S : Finset (SympVec n) | ∃ U : cliffordGroup n, S = d₀.finsetJ.image (sympAction U)} := by
  rw [purityFamilyFinsets_eq_genPurityFamilyFinsets]
  obtain ⟨U₀, hU₀⟩ := d₀.exists_clifford_image_canonical
  ext S
  simp only [mem_genPurityFamilyFinsets_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨U, hU⟩ := d.exists_clifford_image_canonical
    refine ⟨U * U₀⁻¹, ?_⟩
    have hd₀ : (canonicalPurityData d.hn).finsetJ = d₀.finsetJ.image (sympAction U₀⁻¹) := by
      have hc : canonicalPurityData d.hn = canonicalPurityData d₀.hn := rfl
      rw [hc, hU₀, Finset.image_image]
      ext v
      simp [Function.comp_def, ← sympAction_mul, sympAction_one]
    rw [hU, hd₀, Finset.image_image]
    ext v
    simp [Function.comp_def, sympAction_mul]
  · rintro ⟨U, rfl⟩
    exact ⟨d₀.mapClifford U, (d₀.finsetJ_mapClifford U).symm⟩

/-- Converse normalizer property (`App-ProofCliffordInvariance.tex:8`): for `n ≥ 2`, any unitary
`U ∈ U(2^n)` conjugating `hermPauliUnitary '' d.setJ` into `pauliGroup (Fin n)` must belong to
`cliffordGroup n` because `[J, J] = L` generates the full Pauli group. -/
theorem GenPurityData.mem_cliffordGroup_of_conj_setJ {n : ℕ} (d : GenPurityData n) (hn2 : 2 ≤ n)
    {U : unitaryGroup (PauliVec n) ℂ}
    (hJ : ∀ v ∈ d.setJ, U * hermPauliUnitary v * U⁻¹ ∈ pauliGroup (Fin n)) :
    U ∈ cliffordGroup n := by
  have hmod : ∀ k : ℕ, Complex.I ^ (k % 4) = Complex.I ^ k := fun k ↦ by
    have hp4 : (Complex.I : ℂ) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, hp4, one_pow, mul_one]
  have hIadd : ∀ r₁ r₂ : ZMod 4,
      Complex.I ^ r₁.val * Complex.I ^ r₂.val = Complex.I ^ (r₁ + r₂).val :=
    fun r₁ r₂ ↦ by rw [← pow_add, ZMod.val_add, hmod]
  have hUinv : (U⁻¹ : unitaryGroup (PauliVec n) ℂ).1 = U.1ᴴ := by
    have hUU : U.1 * U.1ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.2
    calc (U⁻¹ : unitaryGroup (PauliVec n) ℂ).1
        = (U⁻¹ : unitaryGroup (PauliVec n) ℂ).1 * (U.1 * U.1ᴴ) := by rw [hUU, Matrix.mul_one]
      _ = (U⁻¹ * U : unitaryGroup (PauliVec n) ℂ).1 * U.1ᴴ := by
          rw [Submonoid.coe_mul, Matrix.mul_assoc]
      _ = U.1ᴴ := by simp
  have hall : ∀ w : SympVec n, U * hermPauliUnitary w * U⁻¹ ∈ pauliGroup (Fin n) := by
    intro w
    by_cases hwJ : w ∈ d.setJ
    · exact hJ w hwJ
    · have hwL : w ∈ d.setL := (d.mem_setL_iff w).mpr hwJ
      rw [← d.setComm_setJ_setJ hn2, mem_setComm_iff] at hwL
      rcases hwL with ⟨u, hu, v, hv, _, rfl⟩
      have hmul_mem :
          (U * hermPauliUnitary u * U⁻¹) * (U * hermPauliUnitary v * U⁻¹) ∈ pauliGroup (Fin n) :=
        (pauliGroup (Fin n)).mul_mem (hJ u hu) (hJ v hv)
      obtain ⟨k, a, b, hkab⟩ := mem_pauliGroup_iff.mp hmul_mem
      obtain ⟨r, hr⟩ := hermPauli_mul_phase u v
      have hprod_mat :
          ((U * hermPauliUnitary u * U⁻¹) * (U * hermPauliUnitary v * U⁻¹)).1 =
            U.1 * (hermPauli u * hermPauli v) * U.1ᴴ := by
        have hgrp : (U * hermPauliUnitary u * U⁻¹) * (U * hermPauliUnitary v * U⁻¹) =
            U * (hermPauliUnitary u * hermPauliUnitary v) * U⁻¹ := by group
        rw [hgrp, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, hUinv,
          coe_hermPauliUnitary, coe_hermPauliUnitary]
      rw [mem_pauliGroup_iff]
      refine ⟨-r + k, a, b, ?_⟩
      change (U * hermPauliUnitary (u + v) * U⁻¹).1 = _
      have hw_eq : hermPauli (u + v) = (Complex.I ^ (-r).val) • (hermPauli u * hermPauli v) := by
        rw [hr, smul_smul, hIadd, neg_add_cancel, ZMod.val_zero, pow_zero, one_smul]
      rw [Submonoid.coe_mul, Submonoid.coe_mul, hUinv, coe_hermPauliUnitary, hw_eq, mul_smul_comm,
        smul_mul_assoc, ← hprod_mat, hkab, smul_smul, hIadd]
  rw [mem_cliffordGroup_iff_conj]
  intro P hP
  obtain ⟨r, a, b, hPmat⟩ := mem_pauliGroup_iff.mp hP
  set e : ZMod 4 := -((∑ i : Fin n, (a i * b i).val : ℕ) : ZMod 4)
  have hop : pauliOp a b = (Complex.I ^ e.val) • hermPauli (a, b) := by
    rw [hermPauli_def, pauliHermOp_eq_smul_pauliOp]
    have hnat : Complex.I ^ (∑ i : Fin n, (a i * b i).val) = Complex.I ^ (-e).val := by
      dsimp only [e]; rw [neg_neg, ZMod.val_natCast, hmod]
    rw [hnat, smul_smul, hIadd, add_neg_cancel, ZMod.val_zero, pow_zero, one_smul]
  obtain ⟨k, a', b', hconj⟩ := mem_pauliGroup_iff.mp (hall (a, b))
  rw [mem_pauliGroup_iff]
  refine ⟨r + e + k, a', b', ?_⟩
  change (U * P * U⁻¹).1 = _
  have hconj' : U.1 * hermPauli (a, b) * U.1ᴴ = (Complex.I ^ k.val) • pauliOp a' b' := by
    simpa [Submonoid.coe_mul, hUinv, coe_hermPauliUnitary] using hconj
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hUinv, hPmat, hop, smul_smul, hIadd, mul_smul_comm,
    smul_mul_assoc, hconj', smul_smul, hIadd]

/-! ### 4. Counting Invariants (`\label{thm: counting}`, `App-ProofCounting.tex:3-27`) -/

/-- Intersection identity $J \cap A = \tilde{A}$ (`App-ProofCounting.tex:24`). -/
theorem GenPurityData.setJ_inter_A {n : ℕ} (d : GenPurityData n) :
    d.setJ ∩ (d.A : Set (SympVec n)) = (d.tA : Set (SympVec n)) := by
  ext w
  simp only [Set.mem_inter_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨hwJ, hwA⟩
    rw [← d.span_tA_a] at hwA
    rcases Submodule.mem_sup.mp hwA with ⟨ta, hta, u, hu, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    have hdec : (c • d.a + ta) + ((0 : ZMod 2) • d.b + 0) = ta + c • d.a := by simp [add_comm]
    have hphi : d.phiZeroOne (ta + c • d.a) = c := by
      rw [← hdec, d.phiZeroOne_decomp hta d.tB.zero_mem]; simp
    have hc0 : c = 0 := hphi.symm.trans ((d.phiZeroOne_eq_zero_iff _).mpr hwJ)
    simpa [hc0] using hta
  · intro hta
    exact ⟨d.tA_subset_setJ.2 hta, d.htA_le hta⟩

/-- Intersection identity $J \cap B = \tilde{B}$ (`App-ProofCounting.tex:24`). -/
theorem GenPurityData.setJ_inter_B {n : ℕ} (d : GenPurityData n) :
    d.setJ ∩ (d.B : Set (SympVec n)) = (d.tB : Set (SympVec n)) := by
  ext w
  simp only [Set.mem_inter_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨hwJ, hwB⟩
    rw [← d.span_tB_b] at hwB
    rcases Submodule.mem_sup.mp hwB with ⟨tb, htb, u, hu, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    have hdec : ((0 : ZMod 2) • d.a + 0) + (c • d.b + tb) = tb + c • d.b := by simp [add_comm]
    have hphi : d.phiZeroOne (tb + c • d.b) = c := by
      rw [← hdec, d.phiZeroOne_decomp d.tA.zero_mem htb]; simp
    have hc0 : c = 0 := hphi.symm.trans ((d.phiZeroOne_eq_zero_iff _).mpr hwJ)
    simpa [hc0] using htb
  · intro htb
    refine ⟨?_, d.htB_le htb⟩
    rw [← d.phiZeroOne_eq_zero_iff]
    have hdec : ((0 : ZMod 2) • d.a + 0) + ((0 : ZMod 2) • d.b + w) = w := by simp
    rw [← hdec, d.phiZeroOne_decomp d.tA.zero_mem htb]; simp

/-- Distinct `PurityPair n` parameters generate distinct purity-invariant finsets `finsetJ`. -/
theorem PurityPair.finsetJ_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fun p : PurityPair n ↦ (p.toData hn).finsetJ) := by
  intro p q hpq
  dsimp only at hpq
  have hphi : ∀ w : SympVec n,
      (p.toData hn).toGen.phiZeroOne w = (q.toData hn).toGen.phiZeroOne w := fun w ↦ by
    have hmem : w ∈ (p.toData hn).finsetJ ↔ w ∈ (q.toData hn).finsetJ := by rw [hpq]
    rw [PurityData.mem_finsetJ_iff, PurityData.mem_finsetJ_iff,
      ← (p.toData hn).toGen.phiZeroOne_eq_zero_iff,
      ← (q.toData hn).toGen.phiZeroOne_eq_zero_iff] at hmem
    rcases zmod2_cases_ic ((p.toData hn).toGen.phiZeroOne w) with hp0 | hp1 <;>
      rcases zmod2_cases_ic ((q.toData hn).toGen.phiZeroOne w) with hq0 | hq1
    · rw [hp0, hq0]
    · exfalso; rw [hp0, hq1] at hmem; exact one_ne_zero (hmem.mp rfl)
    · exfalso; rw [hp1, hq0] at hmem; exact one_ne_zero (hmem.mpr rfl)
    · rw [hp1, hq1]
  have hu : p.u = q.u := funext fun i ↦ by
    have hi := hphi (pauliXi i)
    simpa [PurityPair.phiZeroOne_toData, pauliXi_eq] using hi
  have hv : p.v = q.v := funext fun i ↦ by
    have hi := hphi (pauliZi i)
    simpa [PurityPair.phiZeroOne_toData, pauliZi_eq] using hi
  cases p; cases q; cases hu; cases hv; rfl

/-- Ordered-basis product identity for codimension-1 subgroups (`App-ProofCounting.tex:12-16`):
$\prod_{i=0}^{n-2} (2^n - 2^i) = (2^n - 1) \prod_{i=0}^{n-2} (2^{n-1} - 2^i)$. -/
theorem prod_codim_one_count {n : ℕ} (hn : 1 ≤ n) :
    ∏ i ∈ Finset.range (n - 1), (2 ^ n - 2 ^ i) =
      (2 ^ n - 1) * ∏ i ∈ Finset.range (n - 1), (2 ^ (n - 1) - 2 ^ i) := by
  by_cases hn1 : n = 1
  · subst hn1; norm_num
  · set m := n - 2
    have hm1 : n - 1 = m + 1 := by omega
    have hn_eq : n = m + 2 := by omega
    rw [hm1, Finset.prod_range_succ', Finset.prod_range_succ]
    simp only [pow_zero]
    have hfac : ∀ j ∈ Finset.range m, 2 ^ n - 2 ^ (j + 1) = 2 * (2 ^ (m + 1) - 2 ^ j) := by
      intro j _
      have hpow1 : 2 ^ n = 2 * 2 ^ (m + 1) := by rw [hn_eq, pow_succ']
      have hpow2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
      rw [hpow1, hpow2, ← Nat.mul_sub_left_distrib]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hlast : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by rw [pow_succ']; omega
    rw [hlast]; ring

/-- Ordered-basis product identity for codimension-1 subgroups containing a fixed nonzero element
(`App-ProofCounting.tex:20-23`):
$\prod_{i=1}^{n-2} (2^n - 2^i) = (2^{n-1} - 1) \prod_{i=1}^{n-2} (2^{n-1} - 2^i)$ for $n \ge 2$. -/
theorem prod_codim_one_mem_count {n : ℕ} (hn2 : 2 ≤ n) :
    ∏ i ∈ Finset.Ico 1 (n - 1), (2 ^ n - 2 ^ i) =
      (2 ^ (n - 1) - 1) * ∏ i ∈ Finset.Ico 1 (n - 1), (2 ^ (n - 1) - 2 ^ i) := by
  have htot := prod_codim_one_count (n := n) (by omega)
  have hrange : ∀ f : ℕ → ℕ, ∏ i ∈ Finset.range (n - 1), f i =
      f 0 * ∏ i ∈ Finset.Ico 1 (n - 1), f i := fun f ↦ by
    have heq : Finset.range (n - 1) = insert 0 (Finset.Ico 1 (n - 1)) := by ext k; simp; omega
    rw [heq, Finset.prod_insert (by simp)]
  rw [hrange, hrange] at htot
  simp only [pow_zero] at htot
  have hpos : 0 < 2 ^ n - 1 := by
    have h4 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (Nat.succ_pos 1) hn2
    omega
  have hmul : (2 ^ n - 1) * ∏ i ∈ Finset.Ico 1 (n - 1), (2 ^ n - 2 ^ i) =
      (2 ^ n - 1) * ((2 ^ (n - 1) - 1) * ∏ i ∈ Finset.Ico 1 (n - 1), (2 ^ (n - 1) - 2 ^ i)) := by
    linarith
  exact mul_left_cancel₀ hpos.ne' hmul

private lemma card_dotProduct_eq_one {n : ℕ} {g : PauliVec n} (hg : g ≠ 0) :
    (Finset.univ.filter fun u : PauliVec n ↦ u ⬝ᵥ g = 1).card = 2 ^ (n - 1) := by
  classical
  have hne : ∃ i₀ : Fin n, g i₀ ≠ 0 := Function.ne_iff.mp hg
  obtain ⟨i₀, hi₀⟩ := hne
  have hgi₀ : g i₀ = 1 := (zmod2_cases_ic (g i₀)).resolve_left hi₀
  let e : {u : PauliVec n // u ⬝ᵥ g = 1} ≃ ({j : Fin n // j ≠ i₀} → ZMod 2) :=
    { toFun := fun u j ↦ u.1 j.1
      invFun := fun f ↦
        ⟨fun k ↦ if hk : k = i₀ then 1 + ∑ j : {j : Fin n // j ≠ i₀}, f j * g j.1 else f ⟨k, hk⟩,
         by
          rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          simp only [ ↓reduceDIte, hgi₀, mul_one]
          have hrest : ∑ x ∈ Finset.univ.erase i₀,
              (if hk : x = i₀ then 1 + ∑ j : {j : Fin n // j ≠ i₀}, f j * g j.1
                else f ⟨x, hk⟩) * g x =
              ∑ j : {j : Fin n // j ≠ i₀}, f j * g j.1 := by
            rw [Finset.sum_subtype (Finset.univ.erase i₀) (p := fun x ↦ x ≠ i₀)
              (fun x ↦ by simp [Finset.mem_erase])]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [dite_eq_right j.2]
          rw [hrest, add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
      left_inv := fun u ↦ Subtype.ext <| funext fun k ↦ by
        by_cases hk : k = i₀
        · subst hk
          simp only [↓reduceDIte]
          have hu1 := u.2
          rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hgi₀, mul_one] at hu1
          have hrest : ∑ x ∈ Finset.univ.erase k, u.1 x * g x =
              ∑ j : {j : Fin n // j ≠ k}, u.1 j.1 * g j.1 := by
            rw [Finset.sum_subtype (Finset.univ.erase k) (p := fun x ↦ x ≠ k)
              (fun x ↦ by simp [Finset.mem_erase])]
          rw [hrest] at hu1
          have hadd := congrArg (· + ∑ j : {j : Fin n // j ≠ k}, u.1 j.1 * g j.1) hu1
          simpa [add_assoc, CharTwo.add_self_eq_zero] using hadd.symm
        · simp only [hk, ↓reduceDIte]
      right_inv := fun f ↦ funext fun j ↦ by simp only [j.2, ↓reduceDIte] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, ZMod.card,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

private def pauliHyperplane {n : ℕ} (u : PauliVec n) : Submodule (ZMod 2) (PauliVec n) :=
  LinearMap.ker
    ({ toFun := fun x ↦ u ⬝ᵥ x
       map_add' := fun x y ↦ by simp [dotProduct_add]
       map_smul' := fun c x ↦ by simp [dotProduct_smul, smul_eq_mul] } :
      PauliVec n →ₗ[ZMod 2] ZMod 2)

private lemma mem_pauliHyperplane_iff {n : ℕ} (u x : PauliVec n) :
    x ∈ pauliHyperplane u ↔ u ⬝ᵥ x = 0 :=
  Iff.rfl

private lemma finrank_pauliHyperplane {n : ℕ} {u : PauliVec n} (hu : u ≠ 0) :
    Module.finrank (ZMod 2) (pauliHyperplane u) = n - 1 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  have hui₀ : u i₀ = 1 := (zmod2_cases_ic (u i₀)).resolve_left hi₀
  let f : PauliVec n →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ u ⬝ᵥ x
      map_add' := fun x y ↦ by simp [dotProduct_add]
      map_smul' := fun c x ↦ by simp [dotProduct_smul, smul_eq_mul] }
  have hsurj : Function.Surjective f := fun c ↦
    ⟨Pi.single i₀ c, by change u ⬝ᵥ Pi.single i₀ c = c; rw [dotProduct_single, hui₀, one_mul]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_pi, Fintype.card_fin] at hrank
  change Module.finrank (ZMod 2) (LinearMap.ker f) = n - 1
  omega

private lemma pauliHyperplane_injective (n : ℕ) :
    Function.Injective (pauliHyperplane (n := n)) := by
  intro u v huv
  ext i
  have hmem : Pi.single i (1 : ZMod 2) ∈ pauliHyperplane u ↔
      Pi.single i (1 : ZMod 2) ∈ pauliHyperplane v := by rw [huv]
  rw [mem_pauliHyperplane_iff, mem_pauliHyperplane_iff, dotProduct_single, dotProduct_single,
    mul_one, mul_one] at hmem
  rcases zmod2_cases_ic (u i) with hu0 | hu1 <;>
    rcases zmod2_cases_ic (v i) with hv0 | hv1 <;> simp_all

private lemma exists_pauliHyperplane_of_finrank {n : ℕ} (hn : 1 ≤ n)
    {W : Submodule (ZMod 2) (PauliVec n)} (hW : Module.finrank (ZMod 2) W = n - 1) :
    ∃ u : {u : PauliVec n // u ≠ 0}, pauliHyperplane u.1 = W := by
  have hq : Module.finrank (ZMod 2) (PauliVec n ⧸ W) = 1 := by
    have hsum := Submodule.finrank_quotient_add_finrank W
    rw [hW, Module.finrank_pi, Fintype.card_fin] at hsum
    omega
  let b : Module.Basis (Fin 1) (ZMod 2) (PauliVec n ⧸ W) :=
    Module.finBasisOfFinrankEq (ZMod 2) (PauliVec n ⧸ W) hq
  let ℓ : PauliVec n →ₗ[ZMod 2] ZMod 2 := (b.coord 0).comp W.mkQ
  let u : PauliVec n := fun i ↦ ℓ (Pi.single i 1)
  have hℓ : ∀ x : PauliVec n, ℓ x = u ⬝ᵥ x := fun x ↦ by
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
      ext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk.symm])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
      simp
    conv_lhs => rw [hx]
    rw [map_sum, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hker : pauliHyperplane u = W := by
    ext x
    rw [mem_pauliHyperplane_iff, ← hℓ x]
    change (b.coord 0) (W.mkQ x) = 0 ↔ x ∈ W
    have h0_iff : (b.coord 0) (W.mkQ x) = 0 ↔ W.mkQ x = 0 := by
      refine ⟨fun h0 ↦ b.repr.injective (Finsupp.ext fun j ↦ ?_), fun hx ↦ by rw [hx, map_zero]⟩
      fin_cases j; simpa [Module.Basis.coord_apply] using h0
    rw [h0_iff, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hu : u ≠ 0 := by
    intro hu0
    have htop : pauliHyperplane u = ⊤ := by
      ext x; simp [mem_pauliHyperplane_iff, hu0]
    rw [hker] at htop
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hW
    omega
  exact ⟨⟨u, hu⟩, hker⟩

private lemma finrank_comap_equiv {n : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (e : M ≃ₗ[ZMod 2] PauliVec n) (S : Submodule (ZMod 2) (PauliVec n)) :
    Module.finrank (ZMod 2) ↥(S.comap e.toLinearMap) = Module.finrank (ZMod 2) S := by
  let eS : ↥(S.comap e.toLinearMap) ≃ₗ[ZMod 2] S :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by simp [y.2]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul e c x.1) }
  exact eS.finrank_eq

/-- Number of `(n - 1)`-dimensional subgroups of a maximal Abelian subgroup `A` is `2^n - 1`
(`App-ProofCounting.tex:10-16`). -/
theorem ncard_codim_one_subgroups {n : ℕ} (hn : 1 ≤ n)
    {A : Submodule (ZMod 2) (SympVec n)} (hA : IsMaxAbelian A) :
    {W : Submodule (ZMod 2) A | Module.finrank (ZMod 2) W = n - 1}.ncard = 2 ^ n - 1 := by
  let e : A ≃ₗ[ZMod 2] PauliVec n := (Module.finBasisOfFinrankEq (ZMod 2) A hA.finrank).equivFun
  let Φ : {u : PauliVec n // u ≠ 0} → Submodule (ZMod 2) A :=
    fun u ↦ (pauliHyperplane u.1).comap e.toLinearMap
  have hrange : Set.range Φ = {W : Submodule (ZMod 2) A | Module.finrank (ZMod 2) W = n - 1} := by
    ext W; simp only [Set.mem_range, Set.mem_ofPred_eq]; constructor
    · rintro ⟨u, rfl⟩; rw [finrank_comap_equiv, finrank_pauliHyperplane u.2]
    · intro hW
      have hcomap : (W.map e.toLinearMap).comap e.toLinearMap = W := by ext x; simp
      obtain ⟨u, hu⟩ := exists_pauliHyperplane_of_finrank hn
        (by rw [← finrank_comap_equiv e, hcomap, hW])
      exact ⟨u, by dsimp only [Φ]; rw [hu, hcomap]⟩
  have hinj : Function.Injective Φ := fun u v huv ↦ Subtype.ext <| pauliHyperplane_injective n <| by
    have hmap := congrArg (Submodule.map e.toLinearMap) huv
    simpa only [Φ, Submodule.map_comap_eq_of_surjective e.surjective] using hmap
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Fintype.card_unique]

/-- Number of `(n - 1)`-dimensional subgroups of a maximal Abelian subgroup `A` avoiding a fixed
nonzero element `g ≠ 0` is `2 ^ (n - 1)` (`App-ProofCounting.tex:24`). -/
theorem ncard_codim_one_subgroups_notMem {n : ℕ} (hn : 1 ≤ n)
    {A : Submodule (ZMod 2) (SympVec n)} (hA : IsMaxAbelian A) {g : A} (hg : g ≠ 0) :
    {W : Submodule (ZMod 2) A | Module.finrank (ZMod 2) W = n - 1 ∧ g ∉ W}.ncard =
      2 ^ (n - 1) := by
  let e : A ≃ₗ[ZMod 2] PauliVec n := (Module.finBasisOfFinrankEq (ZMod 2) A hA.finrank).equivFun
  have hg₀ : e g ≠ 0 := fun h0 ↦ hg (e.injective (h0.trans (map_zero e).symm))
  let Φ : {u : PauliVec n // u ⬝ᵥ e g = 1} → Submodule (ZMod 2) A :=
    fun u ↦ (pauliHyperplane u.1).comap e.toLinearMap
  have hu_ne : ∀ u : {u : PauliVec n // u ⬝ᵥ e g = 1}, u.1 ≠ 0 := fun u hu0 ↦ by
    have := u.2; rw [hu0, zero_dotProduct] at this; exact zero_ne_one this
  have hrange : Set.range Φ =
      {W : Submodule (ZMod 2) A | Module.finrank (ZMod 2) W = n - 1 ∧ g ∉ W} := by
    ext W; simp only [Set.mem_range, Set.mem_ofPred_eq]; constructor
    · rintro ⟨u, rfl⟩
      refine ⟨by rw [finrank_comap_equiv, finrank_pauliHyperplane (hu_ne u)], ?_⟩
      change e g ∉ pauliHyperplane u.1
      rw [mem_pauliHyperplane_iff, u.2]; exact one_ne_zero
    · rintro ⟨hW, hgW⟩
      have hcomap : (W.map e.toLinearMap).comap e.toLinearMap = W := by ext x; simp
      obtain ⟨u, hu⟩ := exists_pauliHyperplane_of_finrank hn
        (by rw [← finrank_comap_equiv e, hcomap, hW])
      have hug1 : u.1 ⬝ᵥ e g = 1 :=
        (zmod2_cases_ic (u.1 ⬝ᵥ e g)).resolve_left fun h0 ↦
          hgW (by rw [← hcomap, ← hu]; exact (mem_pauliHyperplane_iff u.1 (e g)).mpr h0)
      exact ⟨⟨u.1, hug1⟩, by dsimp only [Φ]; rw [hu, hcomap]⟩
  have hinj : Function.Injective Φ := fun u v huv ↦ Subtype.ext <| pauliHyperplane_injective n <| by
    have hmap := congrArg (Submodule.map e.toLinearMap) huv
    simpa only [Φ, Submodule.map_comap_eq_of_surjective e.surjective] using hmap
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_subtype, card_dotProduct_eq_one hg₀]

/-- Number of `(n - 1)`-dimensional subgroups of a maximal Abelian subgroup `A` containing a fixed
nonzero element `g ≠ 0` is `2 ^ (n - 1) - 1` (`App-ProofCounting.tex:19-23`). -/
theorem ncard_codim_one_subgroups_mem {n : ℕ} (hn : 1 ≤ n)
    {A : Submodule (ZMod 2) (SympVec n)} (hA : IsMaxAbelian A) {g : A} (hg : g ≠ 0) :
    {W : Submodule (ZMod 2) A | Module.finrank (ZMod 2) W = n - 1 ∧ g ∈ W}.ncard =
      2 ^ (n - 1) - 1 := by
  set S_all := {W : Submodule (ZMod 2) A | Module.finrank (ZMod 2) W = n - 1}
  set S_in := {W : Submodule (ZMod 2) A | Module.finrank (ZMod 2) W = n - 1 ∧ g ∈ W}
  set S_out := {W : Submodule (ZMod 2) A | Module.finrank (ZMod 2) W = n - 1 ∧ g ∉ W}
  have hunion : S_in ∪ S_out = S_all := by
    ext W; simp only [S_in, S_out, S_all, Set.mem_union, Set.mem_ofPred_eq]
    by_cases h : g ∈ W <;> simp [h]
  have hdisj : Disjoint S_in S_out :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hfin_in : S_in.Finite := Set.toFinite S_in
  have hfin_out : S_out.Finite := Set.toFinite S_out
  have hadd : (S_in ∪ S_out).ncard = S_in.ncard + S_out.ncard :=
    Set.ncard_union_eq hdisj hfin_in hfin_out
  rw [hunion, ncard_codim_one_subgroups hn hA,
    ncard_codim_one_subgroups_notMem hn hA hg] at hadd
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  omega

/-- Exact cardinality of `PurityPair n`:
`Fintype.card (PurityPair n) = 2 ^ (n - 1) * (2 ^ n - 1)`. -/
theorem card_purityPair (n : ℕ) :
    Fintype.card (PurityPair n) = 2 ^ (n - 1) * (2 ^ n - 1) := by
  classical
  let e : PurityPair n ≃ {p : PauliVec n × PauliVec n // p.1 ⬝ᵥ p.2 = 1} :=
    { toFun := fun p ↦ ⟨(p.u, p.v), p.huv⟩
      invFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]
  set S := Finset.univ.filter fun p : PauliVec n × PauliVec n ↦ p.1 ⬝ᵥ p.2 = 1
  set T := Finset.univ.erase (0 : PauliVec n)
  have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (t := T) (f := Prod.fst)
    (fun p hp ↦ Finset.mem_erase.mpr
      ⟨fun h0 ↦ by
        have h01 := (Finset.mem_filter.mp hp).2
        rw [h0, zero_dotProduct] at h01
        exact zero_ne_one h01,
       Finset.mem_univ _⟩)
  rw [hfib]
  have hterm : ∀ u ∈ T, (S.filter (fun p ↦ p.1 = u)).card = 2 ^ (n - 1) := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    rw [← card_dotProduct_eq_one hu0]
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hdot : p.1 ⬝ᵥ p.2 = 1 := (Finset.mem_filter.mp hp'.1).2
      rw [hp'.2, dotProduct_comm] at hdot
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdot⟩
    · intro p₁ hp₁ p₂ hp₂ hv
      exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) hv
    · intro v hv
      have hv1 : u ⬝ᵥ v = 1 := by
        rw [dotProduct_comm]; exact (Finset.mem_filter.mp hv).2
      exact ⟨(u, v), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩, rfl⟩, rfl⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, mul_comm]

/-- **Theorem 2** (`\label{thm: counting}`, `ExplicitConstruction.tex:190-192`,
`App-ProofCounting.tex:3-27`): Finset cardinality of the distinct purity-invariant subsets $J$
equals $2^{n-1}(2^n - 1)$. -/
theorem card_purityFamilyFinsets {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.image (fun p : PurityPair n ↦ (p.toData hn).finsetJ)).card =
      2 ^ (n - 1) * (2 ^ n - 1) := by
  rw [Finset.card_image_of_injective _ (PurityPair.finsetJ_injective hn), Finset.card_univ,
    card_purityPair n]

/-- **Theorem 2**: `Set.ncard` of the family `purityFamilyFinsets n`
(equivalently `genPurityFamilyFinsets n`) equals $2^{n-1}(2^n - 1)$. -/
theorem ncard_purityFamilyFinsets {n : ℕ} (hn : 1 ≤ n) :
    (purityFamilyFinsets n).ncard = 2 ^ (n - 1) * (2 ^ n - 1) := by
  rw [purityFamilyFinsets_eq_purityPair_range hn,
    Set.ncard_range_of_injective (PurityPair.finsetJ_injective hn),
    Nat.card_eq_fintype_card, card_purityPair n]

/-- **Theorem 2**: for any reference purity-invariant datum
`d₀ : GenPurityData n`, there exist exactly $2^{n-1}(2^n - 1)$ distinct Clifford-conjugate subsets
of `d₀.finsetJ`. -/
theorem ncard_cliffordConjugate_finsetJ {n : ℕ} (d₀ : GenPurityData n) :
    {S : Finset (SympVec n) | ∃ U : cliffordGroup n,
      S = d₀.finsetJ.image (sympAction U)}.ncard = 2 ^ (n - 1) * (2 ^ n - 1) := by
  rw [← purityFamilyFinsets_eq_cliffordOrbit d₀, ncard_purityFamilyFinsets d₀.hn]

end Papers.arxiv_2607_24987
