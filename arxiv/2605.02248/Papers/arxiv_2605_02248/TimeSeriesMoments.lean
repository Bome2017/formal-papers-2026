module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A. Herman, Stephen Doro,
   "Statistics of a multi-factor function from its Fourier transform", arXiv:2605.02248,
   https://arxiv.org/abs/2605.02248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02248.FourierTransform

/-!
# Appendix A: Lagged $m$-th Order Moments and Nikias Polyspectra

Formalizes Appendix A (`\label{App:TimeSeries_mthOrderMoment_nDim}`, lines 1022–1071 of
`Statistics_multi-factor_fnc_from_Fourier_transform_arXiv.tex`) of Herman & Doro
(`arXiv:2605.02248`) under standard Lean axioms:

* **Lagged moments**: `laggedMoment`, base cases
  `laggedMoment_one`, `laggedMoment_two`, `laggedMoment_const`, `laggedMoment_zero_eq_rawMoment`.
* **Shifted Fourier expansions** (L1034): `charInverseDFT_charForwardDFT_add`,
  `apply_add_eq_sum_charForwardDFT`, `apply_add_eq_sum_forwardDFT`, `IsFourierPair.apply_add`.
* **Resonance index & bijection**:
  `resonanceIndex`, `resonanceIndex_multiFactor_apply`, `resonanceIndex_add_sum_eq_zero`,
  `resonanceTupleEquiv`, `sum_annihilating_eq_sum_resonanceIndex`.
* **Nikias polyspectra & zero-lag specialization**: `laggedMoment_eq_sum_charForwardDFT`,
  `laggedMoment_eq_sum_forwardDFT`, `laggedMoment_zero_eq_sum_forwardDFT`,
  `rawMoment_eq_sum_resonanceIndex_forwardDFT`, `rawMoment_eq_sum_annihilating_subtype_forwardDFT`.

## Formalization Notes
None in this section.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2605_02248

private lemma addChar_finset_sum_apply {G : Type*} [AddCommGroup G] {ι : Type*}
    (s : Finset ι) (j : ι → AddChar G ℂ) (x : G) :
    (∑ q ∈ s, j q) x = ∏ q ∈ s, (j q) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.add_apply, ih]

private lemma addChar_map_finset_sum {G : Type*} [AddCommGroup G] {ι : Type*}
    (χ : AddChar G ℂ) (s : Finset ι) (x : ι → G) :
    χ (∑ q ∈ s, x q) = ∏ q ∈ s, χ (x q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma star_addChar_apply_neg {G : Type*} [AddCommGroup G] [Finite G]
    (χ : AddChar G ℂ) (x : G) : star (χ x) = χ (-x) := by
  rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, RCLike.star_def]

/-! ### Lagged $m$-th Order Moments (`Def:mth-order_moment-timeSeries`) -/

section LaggedMoments

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The $n$-dimensional lagged $m$-th order moment
$r_m^{\boldsymbol{f}}(i_1, \ldots, i_{m-1}) =
|G|^{-1} \sum_{i \in G} f_i \prod_{q=1}^{m-1} f_{i + i_q}$ for $m \ge 1$. -/
noncomputable def laggedMoment (m : ℕ) (f : G → ℂ) (lags : Fin (m - 1) → G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ i : G, f i * ∏ q : Fin (m - 1), f (i + lags q)

theorem laggedMoment_def (m : ℕ) (f : G → ℂ) :
    laggedMoment m f = fun lags : Fin (m - 1) → G ↦
      (Fintype.card G : ℂ)⁻¹ * ∑ i : G, f i * ∏ q : Fin (m - 1), f (i + lags q) := by rfl

@[simp, grind =]
theorem laggedMoment_apply (m : ℕ) (f : G → ℂ) (lags : Fin (m - 1) → G) :
    laggedMoment m f lags =
      (Fintype.card G : ℂ)⁻¹ * ∑ i : G, f i * ∏ q : Fin (m - 1), f (i + lags q) := by rfl

/-- Base case $m = 1$: the first-order moment equals the population mean $\mu(\boldsymbol{f})$. -/
theorem laggedMoment_one (f : G → ℂ) (lags : Fin 0 → G) :
    laggedMoment 1 f lags = mean f := by simp [laggedMoment_apply, mean_def]

/-- Second-order autocorrelation $r_2^{\boldsymbol{f}}(i_1) =
|G|^{-1} \sum_{i \in G} f_i f_{i + i_1}$. -/
theorem laggedMoment_two (f : G → ℂ) (lag : G) :
    laggedMoment 2 f (fun _ : Fin 1 ↦ lag) =
      (Fintype.card G : ℂ)⁻¹ * ∑ i : G, f i * f (i + lag) := by simp [laggedMoment_apply]

/-- Lagged $m$-th order moment of a constant function equals $c^m$ for $m \ge 1$. -/
theorem laggedMoment_const {m : ℕ} (hm : 1 ≤ m) (c : ℂ) (lags : Fin (m - 1) → G) :
    laggedMoment m (fun _ : G ↦ c) lags = c ^ m := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
  simp [laggedMoment_apply, pow_succ', mul_left_comm]

/-- Zero-lag specialization: setting all lags to zero recovers `rawMoment m f` for $m \ge 1$. -/
theorem laggedMoment_zero_eq_rawMoment {m : ℕ} (hm : 1 ≤ m) (f : G → ℂ) :
    laggedMoment m f 0 = rawMoment m f := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
  simp [laggedMoment_apply, rawMoment_def, pow_succ']

end LaggedMoments

/-! ### Shifted Fourier Expansion -/

section ShiftedFourierExpansion

section
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Shifted inverse character DFT expansion at $i + \mathrm{lag}$. -/
theorem charInverseDFT_add_eq (fHat : AddChar G ℂ → ℂ) (i lag : G) :
    charInverseDFT fHat (i + lag) = ∑ j : AddChar G ℂ, fHat j * j (i + lag) := by
  rw [charInverseDFT_apply]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Shifted Fourier expansion of `charInverseDFT (charForwardDFT f)` at $i + \mathrm{lag}$. -/
theorem charInverseDFT_charForwardDFT_add (f : G → ℂ) (i lag : G) :
    charInverseDFT (charForwardDFT f) (i + lag) =
      ∑ j : AddChar G ℂ, charForwardDFT f j * j (i + lag) :=
  charInverseDFT_add_eq (charForwardDFT f) i lag

/-- Shifted Fourier expansion $f_{i + \mathrm{lag}} = \sum_{j \in \widehat{G}} \hat{f}_j
j(i + \mathrm{lag})$ via `charForwardDFT`. -/
theorem apply_add_eq_sum_charForwardDFT (f : G → ℂ) (i lag : G) :
    f (i + lag) = ∑ j : AddChar G ℂ, charForwardDFT f j * j (i + lag) := by
  conv_lhs => rw [← charInverseDFT_charForwardDFT f]
  exact charInverseDFT_charForwardDFT_add f i lag

/-- Shifted Fourier expansion for an arbitrary `IsCharFourierPair`. -/
theorem IsCharFourierPair.apply_add {f : G → ℂ} {fHat : AddChar G ℂ → ℂ}
    (hf : IsCharFourierPair f fHat) (i lag : G) :
    f (i + lag) = ∑ j : AddChar G ℂ, fHat j * j (i + lag) := by
  rw [(isCharFourierPair_iff f fHat).mp hf]; exact apply_add_eq_sum_charForwardDFT f i lag
end

section
variable {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]

/-- Shifted inverse multidimensional DFT expansion on `MultiFactorGroup N`. -/
theorem inverseDFT_add_eq (fHat : MultiFactorGroup N → ℂ) (i iq : MultiFactorGroup N) :
    inverseDFT fHat (i + iq) = ∑ jq : MultiFactorGroup N,
        fHat jq * ∏ ℓ : Fin n, ZMod.stdAddChar ((i ℓ + iq ℓ) * jq ℓ) := by
  rw [inverseDFT_apply]; refine Finset.sum_congr rfl fun jq _ ↦ ?_
  rw [dftMatrix_eq_multiFactorAddChar, star_addChar_apply_neg, neg_neg,
    multiFactorAddChar_apply, mul_comm]; rfl

/-- Shifted multidimensional Fourier expansion of $f_{i + i_q}$ via `forwardDFT`. -/
theorem apply_add_eq_sum_forwardDFT (f : MultiFactorGroup N → ℂ) (i iq : MultiFactorGroup N) :
    f (i + iq) = ∑ jq : MultiFactorGroup N,
        forwardDFT f jq * ∏ ℓ : Fin n, ZMod.stdAddChar ((i ℓ + iq ℓ) * jq ℓ) := by
  conv_lhs => rw [← inverseDFT_forwardDFT f]; exact inverseDFT_add_eq (forwardDFT f) i iq

/-- Shifted multidimensional Fourier expansion for any `IsFourierPair`. -/
theorem IsFourierPair.apply_add {f fHat : MultiFactorGroup N → ℂ}
    (hf : IsFourierPair f fHat) (i iq : MultiFactorGroup N) :
    f (i + iq) = ∑ jq : MultiFactorGroup N,
        fHat jq * ∏ ℓ : Fin n, ZMod.stdAddChar ((i ℓ + iq ℓ) * jq ℓ) := by
  rw [(isFourierPair_iff f fHat).mp hf]; exact apply_add_eq_sum_forwardDFT f i iq
end

end ShiftedFourierExpansion

/-! ### Resonance Index and Closure (`Eq:j_m_resonance`, `Eq:Resonance_condition`) -/

section ResonanceIndex

section
variable {G : Type*} [AddCommGroup G]

/-- The uniquely determined $m$-th frequency index $j_m = -\sum_{q=1}^{m-1} j_q$ closing the
resonance condition $\sum_{q=1}^m j_q = 0$. -/
def resonanceIndex {k : ℕ} (j : Fin k → G) : G := -∑ q : Fin k, j q

theorem resonanceIndex_def {k : ℕ} (j : Fin k → G) :
    resonanceIndex j = -∑ q : Fin k, j q := by rfl
theorem resonanceIndex_eq_sum_neg {k : ℕ} (j : Fin k → G) :
    resonanceIndex j = ∑ q : Fin k, -j q := by rw [resonanceIndex_def, Finset.sum_neg_distrib]
@[simp] theorem resonanceIndex_zero {k : ℕ} :
    resonanceIndex (0 : Fin k → G) = 0 := by simp [resonanceIndex_def]
theorem resonanceIndex_fin_zero (j : Fin 0 → G) :
    resonanceIndex j = 0 := by simp [resonanceIndex_def]
theorem resonanceIndex_fin_one (j : Fin 1 → G) :
    resonanceIndex j = -j 0 := by simp [resonanceIndex_def]
/-- Resonance closure (`Eq:Resonance_condition`):
$\left(\sum_{q=1}^{m-1} j_q\right) + j_m = 0$. -/
@[simp] theorem resonanceIndex_add_sum_eq_zero {k : ℕ} (j : Fin k → G) :
    (∑ q : Fin k, j q) + resonanceIndex j = 0 := by rw [resonanceIndex_def, add_neg_cancel]
/-- Resonance closure with the resonance index on the left. -/
@[simp] theorem sum_add_resonanceIndex_eq_zero {k : ℕ} (j : Fin k → G) :
    resonanceIndex j + ∑ q : Fin k, j q = 0 := by rw [resonanceIndex_def, neg_add_cancel]
theorem map_resonanceIndex {H : Type*} [AddCommGroup H] (φ : G →+ H) {k : ℕ} (j : Fin k → G) :
    φ (resonanceIndex j) = resonanceIndex (fun q ↦ φ (j q)) := by
  rw [resonanceIndex_def, resonanceIndex_def, map_neg, map_sum]
end

/-- Coordinatewise resonance formula (`Eq:j_m_resonance`) on `MultiFactorGroup N`. -/
@[simp, grind =]
theorem resonanceIndex_multiFactor_apply {n k : ℕ} {N : Fin n → ℕ}
    (j : Fin k → MultiFactorGroup N) (ℓ : Fin n) : resonanceIndex j ℓ = -∑ q : Fin k, j q ℓ := by
  rw [resonanceIndex_def, multiFactorGroup_neg_apply, Finset.sum_apply]

theorem resonanceIndex_multiFactor_eq_sum_neg {n k : ℕ} {N : Fin n → ℕ}
    (j : Fin k → MultiFactorGroup N) (ℓ : Fin n) : resonanceIndex j ℓ = ∑ q : Fin k, -j q ℓ := by
  rw [resonanceIndex_multiFactor_apply, Finset.sum_neg_distrib]

/-- Explicit DFT entry $\hat{f}_{j_m}$ at `resonanceIndex j` on `MultiFactorGroup N`. -/
theorem forwardDFT_resonanceIndex {n k : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]
    (f : MultiFactorGroup N → ℂ) (j : Fin k → MultiFactorGroup N) :
    forwardDFT f (resonanceIndex j) = (Fintype.card (MultiFactorGroup N) : ℂ)⁻¹ *
      ∑ i : MultiFactorGroup N, f i * ∏ ℓ : Fin n, ZMod.stdAddChar (-(i ℓ * (-∑ q, j q ℓ))) := by
  rw [forwardDFT_apply]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dftMatrix_apply, mul_comm]; congr 1; refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [resonanceIndex_multiFactor_apply, mul_comm (i ℓ)]

private lemma sum_fin_eq_sum_cast_succ {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 1 ≤ m)
    (g : Fin m → G) :
    ∑ s : Fin m, g s = ∑ t : Fin (m - 1 + 1), g (t.cast (Nat.sub_add_cancel hm)) :=
  (Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hm)) _ _ fun t ↦ by
    simp [finCongr_apply]).symm

/-- Canonical bijection between unrestricted $(m-1)$-tuples and annihilating $m$-tuples
$\sum_{q=1}^m j_q = 0$ via `resonanceIndex` for $m \ge 1$. -/
def resonanceTupleEquiv (G : Type*) [AddCommGroup G] {m : ℕ} (hm : 1 ≤ m) :
    (Fin (m - 1) → G) ≃ {j : Fin m → G // ∑ q : Fin m, j q = 0} where
  toFun j :=
    ⟨fun q : Fin m ↦
        Fin.snoc (α := fun _ ↦ G) j (resonanceIndex j) (q.cast (Nat.sub_add_cancel hm).symm),
      by
        rw [sum_fin_eq_sum_cast_succ hm]; simp_rw [Fin.cast_cast, Fin.cast_refl]
        rw [Fin.sum_univ_castSucc]; simp⟩
  invFun j q := j.1 (q.castSucc.cast (Nat.sub_add_cancel hm))
  left_inv j := by ext q; simp
  right_inv j := by
    ext p; dsimp only
    have hp : p = (p.cast (Nat.sub_add_cancel hm).symm).cast (Nat.sub_add_cancel hm) := by simp
    conv_rhs => rw [hp]
    generalize p.cast (Nat.sub_add_cancel hm).symm = r
    induction r using Fin.lastCases with
    | cast q => simp
    | last =>
      have hj := j.2; rw [sum_fin_eq_sum_cast_succ hm, Fin.sum_univ_castSucc] at hj
      simpa [resonanceIndex_def] using neg_eq_of_add_eq_zero_right hj

theorem resonanceTupleEquiv_apply_castSucc {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 1 ≤ m)
    (j : Fin (m - 1) → G) (q : Fin (m - 1)) :
    (resonanceTupleEquiv G hm j).1 (q.castSucc.cast (Nat.sub_add_cancel hm)) = j q := by
  simp [resonanceTupleEquiv]

theorem resonanceTupleEquiv_apply_last {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 1 ≤ m)
    (j : Fin (m - 1) → G) :
    (resonanceTupleEquiv G hm j).1 ((Fin.last (m - 1)).cast (Nat.sub_add_cancel hm)) =
      resonanceIndex j := by simp [resonanceTupleEquiv]

theorem resonanceTupleEquiv_symm_apply {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 1 ≤ m)
    (j : {j : Fin m → G // ∑ q : Fin m, j q = 0}) (q : Fin (m - 1)) :
    (resonanceTupleEquiv G hm).symm j q = j.1 (q.castSucc.cast (Nat.sub_add_cancel hm)) := by rfl

/-- Product over an annihilating $m$-tuple splits into the $(m-1)$-fold product times the
resonance-index factor. -/
theorem prod_resonanceTupleEquiv {G M : Type*} [AddCommGroup G] [CommMonoid M]
    {m : ℕ} (hm : 1 ≤ m) (F : G → M) (j : Fin (m - 1) → G) :
    ∏ q : Fin m, F ((resonanceTupleEquiv G hm j).1 q) =
      (∏ q : Fin (m - 1), F (j q)) * F (resonanceIndex j) := by
  have hprod : ∏ q : Fin m, F ((resonanceTupleEquiv G hm j).1 q) = ∏ r : Fin (m - 1 + 1),
      F ((resonanceTupleEquiv G hm j).1 (r.cast (Nat.sub_add_cancel hm))) :=
    (Fintype.prod_equiv (finCongr (Nat.sub_add_cancel hm)) _ _ fun _ ↦ rfl).symm
  rw [hprod, Fin.prod_univ_castSucc]
  simp [resonanceTupleEquiv_apply_castSucc, resonanceTupleEquiv_apply_last]

/-- Sum of $m$-fold products over annihilating tuples equals the $(m-1)$-fold resonance sum. -/
theorem sum_annihilating_eq_sum_resonanceIndex {G : Type*} [AddCommGroup G] [Fintype G]
    {m : ℕ} (hm : 1 ≤ m) [Fintype {j : Fin m → G // ∑ q : Fin m, j q = 0}] (F : G → ℂ) :
    ∑ j : {j : Fin m → G // ∑ q : Fin m, j q = 0}, ∏ q : Fin m, F (j.1 q) =
      ∑ j : Fin (m - 1) → G, (∏ q : Fin (m - 1), F (j q)) * F (resonanceIndex j) :=
  (Fintype.sum_equiv (resonanceTupleEquiv G hm) _ _
    fun j ↦ (prod_resonanceTupleEquiv hm F j).symm).symm

/-- Cardinality of the annihilating $m$-tuple locus is $|G|^{m - 1}$ for $m \ge 1$. -/
theorem card_annihilatingTuple {G : Type*} [AddCommGroup G] [Fintype G] {m : ℕ} (hm : 1 ≤ m)
    [Fintype {j : Fin m → G // ∑ q : Fin m, j q = 0}] :
    Fintype.card {j : Fin m → G // ∑ q : Fin m, j q = 0} = Fintype.card G ^ (m - 1) := by
  rw [← Fintype.card_congr (resonanceTupleEquiv G hm), Fintype.card_fun, Fintype.card_fin]

end ResonanceIndex

/-! ### Nikias Polyspectral Representation and Zero-Lag Specialization -/

section NikiasPolyspectra

section
variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma laggedMoment_succ_eq_sum_charForwardDFT (k : ℕ) (f : G → ℂ) (lags : Fin k → G) :
    laggedMoment (k + 1) f lags = ∑ j : Fin k → AddChar G ℂ,
        (∏ q : Fin k, charForwardDFT f (j q)) *
          charForwardDFT f (resonanceIndex j) * ∏ q : Fin k, (j q) (lags q) := by
  rw [laggedMoment_apply]
  change (Fintype.card G : ℂ)⁻¹ * ∑ i : G, f i * ∏ q : Fin k, f (i + lags q) = _
  have hterm (i : G) : f i * ∏ q : Fin k, f (i + lags q) = ∑ j : Fin k → AddChar G ℂ,
      (∏ q : Fin k, charForwardDFT f (j q)) * (f i * ∏ q : Fin k, (j q) i) *
        (∏ q : Fin k, (j q) (lags q)) := by
    have hprod : ∏ q : Fin k, f (i + lags q) =
        ∏ q : Fin k, ∑ χ : AddChar G ℂ, charForwardDFT f χ * ((χ i) * (χ (lags q))) := by
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [apply_add_eq_sum_charForwardDFT f i (lags q)]
      exact Finset.sum_congr rfl fun χ _ ↦ by rw [AddChar.map_add_eq_mul]
    rw [hprod, Fintype.prod_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.prod_mul_distrib]; ring
  simp_rw [hterm]; rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfactor : ∀ i : G,
      (∏ q : Fin k, charForwardDFT f (j q)) * (f i * ∏ q : Fin k, (j q) i) *
          (∏ q : Fin k, (j q) (lags q)) =
        ((∏ q : Fin k, charForwardDFT f (j q)) * (∏ q : Fin k, (j q) (lags q))) *
          ((resonanceIndex j) (-i) * f i) := by
    intro i
    have hres : (resonanceIndex j) (-i) = ∏ q : Fin k, (j q) i := by
      rw [resonanceIndex_def, AddChar.neg_apply, AddChar.map_neg_eq_inv,
        AddChar.map_neg_eq_inv, inv_inv, addChar_finset_sum_apply]
    rw [hres]; ring
  simp_rw [hfactor, ← Finset.mul_sum]; rw [charForwardDFT_apply]; ring

/-- Nikias $m$-th order lagged-moment representation (`Eq:Nikias_mth-order_moment`) on $G$. -/
theorem laggedMoment_eq_sum_charForwardDFT {m : ℕ} (hm : 1 ≤ m) (f : G → ℂ)
    (lags : Fin (m - 1) → G) :
    laggedMoment m f lags = ∑ j : Fin (m - 1) → AddChar G ℂ,
        (∏ q : Fin (m - 1), charForwardDFT f (j q)) *
          charForwardDFT f (resonanceIndex j) * ∏ q : Fin (m - 1), (j q) (lags q) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm) with ⟨k, rfl⟩
  exact laggedMoment_succ_eq_sum_charForwardDFT k f lags
/-- Nikias $m$-th order lagged-moment representation for an `IsCharFourierPair`. -/
theorem IsCharFourierPair.laggedMoment_eq_sum {m : ℕ} (hm : 1 ≤ m) {f : G → ℂ}
    {fHat : AddChar G ℂ → ℂ} (hf : IsCharFourierPair f fHat) (lags : Fin (m - 1) → G) :
    laggedMoment m f lags = ∑ j : Fin (m - 1) → AddChar G ℂ,
        (∏ q : Fin (m - 1), fHat (j q)) * fHat (resonanceIndex j) *
          ∏ q : Fin (m - 1), (j q) (lags q) := by
  rw [(isCharFourierPair_iff f fHat).mp hf]; exact laggedMoment_eq_sum_charForwardDFT hm f lags
/-- Zero-lag Nikias representation (`Eq:Nikias_mth-order_moment-zeroLags`) on $G$. -/
theorem laggedMoment_zero_eq_sum_charForwardDFT {m : ℕ} (hm : 1 ≤ m) (f : G → ℂ) :
    laggedMoment m f 0 = ∑ j : Fin (m - 1) → AddChar G ℂ,
        (∏ q : Fin (m - 1), charForwardDFT f (j q)) * charForwardDFT f (resonanceIndex j) := by
  rw [laggedMoment_eq_sum_charForwardDFT hm f 0]; exact Finset.sum_congr rfl fun j _ ↦ by simp
/-- Zero-lag Nikias representation for an `IsCharFourierPair`. -/
theorem IsCharFourierPair.laggedMoment_zero_eq_sum {m : ℕ} (hm : 1 ≤ m) {f : G → ℂ}
    {fHat : AddChar G ℂ → ℂ} (hf : IsCharFourierPair f fHat) :
    laggedMoment m f 0 = ∑ j : Fin (m - 1) → AddChar G ℂ,
        (∏ q : Fin (m - 1), fHat (j q)) * fHat (resonanceIndex j) := by
  rw [(isCharFourierPair_iff f fHat).mp hf]; exact laggedMoment_zero_eq_sum_charForwardDFT hm f
/-- Raw moment $\mu'_m(\boldsymbol{f})$ as an $(m-1)$-fold resonance sum over `AddChar G ℂ`. -/
theorem rawMoment_eq_sum_resonanceIndex_charForwardDFT {m : ℕ} (hm : 1 ≤ m) (f : G → ℂ) :
    rawMoment m f = ∑ j : Fin (m - 1) → AddChar G ℂ,
        (∏ q : Fin (m - 1), charForwardDFT f (j q)) * charForwardDFT f (resonanceIndex j) := by
  rw [← laggedMoment_zero_eq_rawMoment hm f]; exact laggedMoment_zero_eq_sum_charForwardDFT hm f
/-- Equivalence between the $(m-1)$-fold zero-lag sum and Theorem 3.1 on `AddChar G ℂ`. -/
theorem rawMoment_eq_sum_annihilating_charForwardDFT {m : ℕ} (hm : 1 ≤ m)
    [Fintype {j : Fin m → AddChar G ℂ // ∑ q : Fin m, j q = 0}] (f : G → ℂ) :
    rawMoment m f = ∑ j : {j : Fin m → AddChar G ℂ // ∑ q : Fin m, j q = 0},
        ∏ q : Fin m, charForwardDFT f (j.1 q) := by
  rw [rawMoment_eq_sum_resonanceIndex_charForwardDFT hm f,
    ← sum_annihilating_eq_sum_resonanceIndex hm (charForwardDFT f)]
end

section
variable {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]

/-- Nikias $n$-dimensional $m$-th order moment representation (`Eq:Nikias_mth-order_moment`) on
`MultiFactorGroup N` via `forwardDFT` and `resonanceIndex`. -/
theorem laggedMoment_eq_sum_forwardDFT {m : ℕ} (hm : 1 ≤ m)
    (f : MultiFactorGroup N → ℂ) (lags : Fin (m - 1) → MultiFactorGroup N) :
    laggedMoment m f lags = ∑ j : Fin (m - 1) → MultiFactorGroup N,
        (∏ q : Fin (m - 1), forwardDFT f (j q)) * forwardDFT f (resonanceIndex j) *
          ∏ ℓ : Fin n, ZMod.stdAddChar (∑ q : Fin (m - 1), lags q ℓ * j q ℓ) := by
  rw [laggedMoment_eq_sum_charForwardDFT hm f lags]
  let e : (Fin (m - 1) → MultiFactorGroup N) ≃
      (Fin (m - 1) → AddChar (MultiFactorGroup N) ℂ) :=
    ⟨fun j q ↦ multiFactorDualEquiv (j q), fun χ q ↦ multiFactorDualEquiv.symm (χ q),
      fun j ↦ funext fun q ↦ multiFactorDualEquiv.symm_apply_apply (j q),
      fun χ ↦ funext fun q ↦ multiFactorDualEquiv.apply_symm_apply (χ q)⟩
  symm; refine Fintype.sum_equiv e _ _ fun j ↦ ?_
  have hres : resonanceIndex (fun q ↦ multiFactorDualEquiv (j q)) =
      multiFactorDualEquiv (resonanceIndex j) := by
    rw [resonanceIndex_def, resonanceIndex_def, map_neg, map_sum]
  have hphase : ∏ ℓ : Fin n, ZMod.stdAddChar (∑ q : Fin (m - 1), lags q ℓ * j q ℓ) =
        ∏ q : Fin (m - 1), (multiFactorDualEquiv (j q)) (lags q) := by
    calc ∏ ℓ : Fin n, ZMod.stdAddChar (∑ q : Fin (m - 1), lags q ℓ * j q ℓ)
        = ∏ ℓ : Fin n, ∏ q : Fin (m - 1), ZMod.stdAddChar (lags q ℓ * j q ℓ) :=
            Finset.prod_congr rfl fun ℓ _ ↦
              addChar_map_finset_sum ZMod.stdAddChar Finset.univ fun q ↦ lags q ℓ * j q ℓ
      _ = ∏ q : Fin (m - 1), ∏ ℓ : Fin n, ZMod.stdAddChar (lags q ℓ * j q ℓ) := Finset.prod_comm
      _ = ∏ q : Fin (m - 1), (multiFactorDualEquiv (j q)) (lags q) :=
            Finset.prod_congr rfl fun q _ ↦ by
              rw [multiFactorDualEquiv_apply, multiFactorAddChar_apply]
  have hfprod : ∏ q : Fin (m - 1), forwardDFT f (j q) =
      ∏ q : Fin (m - 1), charForwardDFT f (multiFactorDualEquiv (j q)) :=
    Finset.prod_congr rfl fun q _ ↦ forwardDFT_eq_charForwardDFT f (j q)
  change (∏ q, forwardDFT f (j q)) * forwardDFT f (resonanceIndex j) * _ =
    (∏ q, charForwardDFT f (multiFactorDualEquiv (j q))) *
      charForwardDFT f (resonanceIndex fun q ↦ multiFactorDualEquiv (j q)) *
      ∏ q, (multiFactorDualEquiv (j q)) (lags q)
  rw [hfprod, hres, forwardDFT_eq_charForwardDFT f (resonanceIndex j), hphase]
/-- Nikias $n$-dimensional $m$-th order moment representation for any `IsFourierPair`. -/
theorem IsFourierPair.laggedMoment_eq_sum {m : ℕ} (hm : 1 ≤ m) {f fHat : MultiFactorGroup N → ℂ}
    (hf : IsFourierPair f fHat) (lags : Fin (m - 1) → MultiFactorGroup N) :
    laggedMoment m f lags = ∑ j : Fin (m - 1) → MultiFactorGroup N,
        (∏ q : Fin (m - 1), fHat (j q)) * fHat (resonanceIndex j) *
          ∏ ℓ : Fin n, ZMod.stdAddChar (∑ q : Fin (m - 1), lags q ℓ * j q ℓ) := by
  rw [(isFourierPair_iff f fHat).mp hf]; exact laggedMoment_eq_sum_forwardDFT hm f lags
/-- Zero-lag Nikias representation (`Eq:Nikias_mth-order_moment-zeroLags`) via `forwardDFT`. -/
theorem laggedMoment_zero_eq_sum_forwardDFT {m : ℕ} (hm : 1 ≤ m) (f : MultiFactorGroup N → ℂ) :
    laggedMoment m f 0 = ∑ j : Fin (m - 1) → MultiFactorGroup N,
        (∏ q : Fin (m - 1), forwardDFT f (j q)) * forwardDFT f (resonanceIndex j) := by
  rw [laggedMoment_eq_sum_forwardDFT hm f 0]; exact Finset.sum_congr rfl fun j _ ↦ by simp
/-- Zero-lag Nikias representation (`Eq:Nikias_mth-order_moment-zeroLags`) for `IsFourierPair`. -/
theorem IsFourierPair.laggedMoment_zero_eq_sum {m : ℕ} (hm : 1 ≤ m)
    {f fHat : MultiFactorGroup N → ℂ} (hf : IsFourierPair f fHat) :
    laggedMoment m f 0 = ∑ j : Fin (m - 1) → MultiFactorGroup N,
        (∏ q : Fin (m - 1), fHat (j q)) * fHat (resonanceIndex j) := by
  rw [(isFourierPair_iff f fHat).mp hf]; exact laggedMoment_zero_eq_sum_forwardDFT hm f
/-- Raw moment $\mu'_m(\boldsymbol{f})$ as an $(m-1)$-fold resonance sum on $G$. -/
theorem rawMoment_eq_sum_resonanceIndex_forwardDFT {m : ℕ} (hm : 1 ≤ m)
    (f : MultiFactorGroup N → ℂ) :
    rawMoment m f = ∑ j : Fin (m - 1) → MultiFactorGroup N,
        (∏ q : Fin (m - 1), forwardDFT f (j q)) * forwardDFT f (resonanceIndex j) := by
  rw [← laggedMoment_zero_eq_rawMoment hm f]; exact laggedMoment_zero_eq_sum_forwardDFT hm f
/-- Equivalence between the $(m-1)$-fold zero-lag sum and Theorem 3.1 on `MultiFactorGroup N`. -/
theorem rawMoment_eq_sum_annihilating_subtype_forwardDFT {m : ℕ} (hm : 1 ≤ m)
    (f : MultiFactorGroup N → ℂ) :
    rawMoment m f = ∑ j : {j : Fin m → MultiFactorGroup N // ∑ q : Fin m, j q = 0},
        ∏ q : Fin m, forwardDFT f (j.1 q) := by
  rw [rawMoment_eq_sum_resonanceIndex_forwardDFT hm f,
    ← sum_annihilating_eq_sum_resonanceIndex hm (forwardDFT f)]
/-- Raw moment $\mu'_m(\boldsymbol{f})$ as an $m$-fold annihilating sum for `IsFourierPair`. -/
theorem IsFourierPair.rawMoment_eq_sum_annihilating {m : ℕ} (hm : 1 ≤ m)
    {f fHat : MultiFactorGroup N → ℂ} (hf : IsFourierPair f fHat) :
    rawMoment m f = ∑ j : {j : Fin m → MultiFactorGroup N // ∑ q : Fin m, j q = 0},
        ∏ q : Fin m, fHat (j.1 q) := by
  rw [(isFourierPair_iff f fHat).mp hf]; exact rawMoment_eq_sum_annihilating_subtype_forwardDFT hm f
end

end NikiasPolyspectra

end Papers.arxiv_2605_02248
