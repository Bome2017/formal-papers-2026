module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giulia Cavicchioni, Eleonora Guerrini, and Julien Lavauzelle, "Locality for codes over integers",
arXiv:2604.26756 (v1), https://arxiv.org/abs/2604.26756. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2604_26756.LocalityDefs

/-!
# Product and Cartesian Power Families of Integer Codes

This module formalizes the Cartesian product and $m$-fold Cartesian power constructions from
Section 4 (`\label{sec:families}`, lines 696–718) of Giulia Cavicchioni, Eleonora Guerrini, and
Julien Lavauzelle, *Locality for codes over integers* (`arXiv:2604.26756v1`):
- Cartesian product integer codes `productCode` (`productWord`), their amplitude
  `amplitude_product`, cardinality `card_productCode`, multiplicative weighted distance
  `weightedDist_productWord`, minimum distance `minDist_productCode`, preservation of
  non-degeneracy `IsNondegenerate.productCode`, and locality bound `HasLocality.productCode`
  (§4, lines 701–709, Lemma 4.1);
- $m$-fold Cartesian power integer codes `powerCode` (`powerModuli`, `powerWord`), their amplitude
  `amplitude_powerModuli`, cardinality `card_powerCode`, minimum distance `minDist_powerCode`,
  preservation of non-degeneracy `IsNondegenerate.powerCode`, locality `HasLocality.powerCode`,
  constant information rate `infoRate_powerCode`, relative minimum distance `relDist_powerCode`,
  and vanishing relative minimum distance `tendsto_relDist_powerCode_zero` (§4, line 717);
- an unconditional non-vacuity witness `productCode_powerCode_nonvacuous` instantiated on the
  repetition code `repetitionCode ![2, 3, 5] 0`.

## Main declarations

- `Papers.arxiv_2604_26756.productWord`, `Papers.arxiv_2604_26756.productCode`,
  `Papers.arxiv_2604_26756.amplitude_product`, `Papers.arxiv_2604_26756.card_productCode`,
  `Papers.arxiv_2604_26756.weightedDist_productWord`,
  `Papers.arxiv_2604_26756.minDist_productCode`,
  `Papers.arxiv_2604_26756.IsNondegenerate.productCode`,
  `Papers.arxiv_2604_26756.HasLocality.productCode`
- `Papers.arxiv_2604_26756.powerModuli`, `Papers.arxiv_2604_26756.powerWord`,
  `Papers.arxiv_2604_26756.powerCode`, `Papers.arxiv_2604_26756.amplitude_powerModuli`,
  `Papers.arxiv_2604_26756.card_powerCode`, `Papers.arxiv_2604_26756.weightedDist_powerWord`,
  `Papers.arxiv_2604_26756.minDist_powerCode`,
  `Papers.arxiv_2604_26756.IsNondegenerate.powerCode`,
  `Papers.arxiv_2604_26756.HasLocality.powerCode`,
  `Papers.arxiv_2604_26756.infoRate_powerCode`,
  `Papers.arxiv_2604_26756.relDist_powerCode`,
  `Papers.arxiv_2604_26756.tendsto_relDist_powerCode_zero`,
  `Papers.arxiv_2604_26756.productCode_powerCode_nonvacuous`

## Source correspondence

- §4 paragraph "Product codes" (lines 701–705) and Lemma 4.1 (lines 707–709): `productCode`,
  `amplitude_product`, `card_productCode`, `minDist_productCode`, `HasLocality.productCode`
- §4 paragraph on $m$-fold Cartesian powers $\mathcal{C}^m$ (line 717): `powerCode`,
  `amplitude_powerModuli`, `card_powerCode`, `minDist_powerCode`, `HasLocality.powerCode`,
  `infoRate_powerCode`, `relDist_powerCode`, `tendsto_relDist_powerCode_zero`
-/

public section

open Function

namespace Papers.arxiv_2604_26756

/-! ### Section 4.1: Cartesian product codes -/

/-- Pairing two codewords `c : CodeSpace q` and `c' : CodeSpace q'` into a codeword in the sum
ambient space `CodeSpace (Sum.elim q q')`. -/
def productWord {ι ι' : Type*} {q : ι → ℕ} {q' : ι' → ℕ}
    (c : CodeSpace q) (c' : CodeSpace q') : CodeSpace (Sum.elim q q') :=
  Sum.rec c c'

theorem productWord_def {ι ι' : Type*} {q : ι → ℕ} {q' : ι' → ℕ}
    (c : CodeSpace q) (c' : CodeSpace q') : productWord c c' = Sum.rec c c' := by rfl

@[simp, grind =]
theorem productWord_inl {ι ι' : Type*} {q : ι → ℕ} {q' : ι' → ℕ}
    (c : CodeSpace q) (c' : CodeSpace q') (i : ι) : productWord c c' (Sum.inl i) = c i := by rfl

@[simp, grind =]
theorem productWord_inr {ι ι' : Type*} {q : ι → ℕ} {q' : ι' → ℕ}
    (c : CodeSpace q) (c' : CodeSpace q') (j : ι') : productWord c c' (Sum.inr j) = c' j := by rfl

@[simp, grind =]
theorem productWord_inj {ι ι' : Type*} {q : ι → ℕ} {q' : ι' → ℕ}
    {a b : CodeSpace q} {a' b' : CodeSpace q'} :
    productWord a a' = productWord b b' ↔ a = b ∧ a' = b' := by
  refine ⟨fun h ↦ ⟨funext (fun i ↦ ?_), funext (fun j ↦ ?_)⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · simpa using congr_fun h (Sum.inl i)
  · simpa using congr_fun h (Sum.inr j)

/-- The Cartesian product
$\mathcal{C} \times \mathcal{C}' = \{(c, c') \mid c \in \mathcal{C},\, c' \in \mathcal{C}'\}$
of two integer codes `C : Finset (CodeSpace q)` and `C' : Finset (CodeSpace q')`. -/
def productCode {ι ι' : Type*} [Fintype ι] [Fintype ι'] {q : ι → ℕ} {q' : ι' → ℕ}
    (C : Finset (CodeSpace q)) (C' : Finset (CodeSpace q')) :
    Finset (CodeSpace (Sum.elim q q')) :=
  (C ×ˢ C').image (fun p ↦ productWord p.1 p.2)

theorem productCode_def {ι ι' : Type*} [Fintype ι] [Fintype ι'] {q : ι → ℕ} {q' : ι' → ℕ}
    (C : Finset (CodeSpace q)) (C' : Finset (CodeSpace q')) :
    productCode C C' = (C ×ˢ C').image (fun p ↦ productWord p.1 p.2) := by rfl

@[simp, grind =]
theorem mem_productCode {ι ι' : Type*} [Fintype ι] [Fintype ι'] {q : ι → ℕ} {q' : ι' → ℕ}
    {C : Finset (CodeSpace q)} {C' : Finset (CodeSpace q')}
    {u : CodeSpace (Sum.elim q q')} :
    u ∈ productCode C C' ↔ ∃ c ∈ C, ∃ c' ∈ C', productWord c c' = u := by
  simp only [productCode, Finset.mem_image, Finset.mem_product, Prod.exists]; tauto

/-- The amplitude of the product ambient space `CodeSpace (Sum.elim q q')` is the product of the
amplitudes `amplitude q * amplitude q'`. -/
theorem amplitude_product {ι ι' : Type*} [Fintype ι] [Fintype ι'] (q : ι → ℕ) (q' : ι' → ℕ) :
    amplitude (Sum.elim q q') = amplitude q * amplitude q' := by
  simp [amplitude_def, Fintype.prod_sum_type]

/-- The cardinality of `productCode C C'` is `C.card * C'.card`. -/
theorem card_productCode {ι ι' : Type*} [Fintype ι] [Fintype ι'] {q : ι → ℕ} {q' : ι' → ℕ}
    (C : Finset (CodeSpace q)) (C' : Finset (CodeSpace q')) :
    (productCode C C').card = C.card * C'.card := by
  rw [productCode_def, Finset.card_image_of_injective, Finset.card_product]
  intro ⟨a, a'⟩ ⟨b, b'⟩ h
  obtain ⟨rfl, rfl⟩ := productWord_inj.mp h; rfl

/-- The weighted distance in the product space factors multiplicatively across the two components:
$D((a, a'), (b, b')) = D(a, b) \cdot D(a', b')$. -/
theorem weightedDist_productWord {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (q : ι → ℕ) (q' : ι' → ℕ) (a b : CodeSpace q) (a' b' : CodeSpace q') :
    weightedDist (Sum.elim q q') (productWord a a') (productWord b b') =
      weightedDist q a b * weightedDist q' a' b' := by
  classical
  simp only [weightedDist_eq_prod_ne, Finset.prod_filter, Fintype.prod_sum_type,
    Sum.elim_inl, Sum.elim_inr, productWord_inl, productWord_inr]

/-- The minimum weighted distance of `productCode C C'` is
$\min\{D(\mathcal{C}), D(\mathcal{C}')\}$. -/
theorem minDist_productCode {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {q : ι → ℕ} {q' : ι' → ℕ}
    {C : Finset (CodeSpace q)} {C' : Finset (CodeSpace q')}
    (hq : ∀ i, 1 ≤ q i) (hq' : ∀ j, 1 ≤ q' j) (hC : 2 ≤ C.card) (hC' : 2 ≤ C'.card) :
    minDist (Sum.elim q q') (productCode C C') = min (minDist q C) (minDist q' C') := by
  have hcard : 2 ≤ (productCode C C').card := by rw [card_productCode]; nlinarith
  apply le_antisymm
  · refine le_min ?_ ?_
    · obtain ⟨a, ha, b, hb, hab, heq⟩ := exists_mem_minDist hC
      obtain ⟨c', hc'⟩ := Finset.card_pos.mp (by omega : 0 < C'.card)
      have hu : productWord a c' ∈ productCode C C' := mem_productCode.mpr ⟨a, ha, c', hc', rfl⟩
      have hv : productWord b c' ∈ productCode C C' := mem_productCode.mpr ⟨b, hb, c', hc', rfl⟩
      have huv : productWord a c' ≠ productWord b c' := fun h ↦ hab (productWord_inj.mp h).1
      calc minDist (Sum.elim q q') (productCode C C')
          ≤ weightedDist (Sum.elim q q') (productWord a c') (productWord b c') :=
            minDist_le_weightedDist hu hv huv
        _ = weightedDist q a b * weightedDist q' c' c' := weightedDist_productWord q q' a b c' c'
        _ = minDist q C := by rw [weightedDist_self, mul_one, heq]
    · obtain ⟨a', ha', b', hb', hab', heq'⟩ := exists_mem_minDist hC'
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      have hu : productWord c a' ∈ productCode C C' := mem_productCode.mpr ⟨c, hc, a', ha', rfl⟩
      have hv : productWord c b' ∈ productCode C C' := mem_productCode.mpr ⟨c, hc, b', hb', rfl⟩
      have huv : productWord c a' ≠ productWord c b' := fun h ↦ hab' (productWord_inj.mp h).2
      calc minDist (Sum.elim q q') (productCode C C')
          ≤ weightedDist (Sum.elim q q') (productWord c a') (productWord c b') :=
            minDist_le_weightedDist hu hv huv
        _ = weightedDist q c c * weightedDist q' a' b' := weightedDist_productWord q q' c c a' b'
        _ = minDist q' C' := by rw [weightedDist_self, one_mul, heq']
  · rw [le_minDist_iff hcard]
    intro u hu v hv huv
    rcases mem_productCode.mp hu with ⟨a, ha, a', ha', rfl⟩
    rcases mem_productCode.mp hv with ⟨b, hb, b', hb', rfl⟩
    rw [weightedDist_productWord]
    have hne : a ≠ b ∨ a' ≠ b' := by
      by_contra h; push Not at h; exact huv (productWord_inj.mpr h)
    rcases hne with hab | hab'
    · have h1 : minDist q C ≤ weightedDist q a b := minDist_le_weightedDist ha hb hab
      have h2 : 1 ≤ weightedDist q' a' b' :=
        weightedDist_pos (fun j ↦ lt_of_lt_of_le Nat.zero_lt_one (hq' j)) a' b'
      exact (min_le_left _ _).trans ((mul_one _).symm.trans_le (Nat.mul_le_mul h1 h2))
    · have h1 : 1 ≤ weightedDist q a b :=
        weightedDist_pos (fun i ↦ lt_of_lt_of_le Nat.zero_lt_one (hq i)) a b
      have h2 : minDist q' C' ≤ weightedDist q' a' b' := minDist_le_weightedDist ha' hb' hab'
      exact (min_le_right _ _).trans ((one_mul _).symm.trans_le (Nat.mul_le_mul h1 h2))

/-- The Cartesian product of two non-degenerate integer codes is non-degenerate. -/
theorem IsNondegenerate.productCode {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {q : ι → ℕ} {q' : ι' → ℕ}
    {C : Finset (CodeSpace q)} {C' : Finset (CodeSpace q')}
    (hC : IsNondegenerate C) (hC' : IsNondegenerate C') :
    IsNondegenerate (productCode C C') := by
  rw [isNondegenerate_def] at hC hC' ⊢
  intro x
  rw [isInformationSet_iff_unique_recovery]
  intro u hu v hv hagree
  rcases mem_productCode.mp hu with ⟨a, ha, a', ha', rfl⟩
  rcases mem_productCode.mp hv with ⟨b, hb, b', hb', rfl⟩
  rcases x with i | j
  · have ha'b' : a' = b' := funext (fun j' ↦ by simpa using hagree (Sum.inr j') (by simp))
    have hab : a = b :=
      (isInformationSet_iff_unique_recovery C {i}ᶜ).mp (hC i) a ha b hb (fun i' hi' ↦ by
        have hmem : (Sum.inl i' : ι ⊕ ι') ∈ ({Sum.inl i}ᶜ : Finset (ι ⊕ ι')) := by
          simpa using Finset.mem_compl.mp hi'
        simpa using hagree (Sum.inl i') hmem)
    rw [hab, ha'b']
  · have hab : a = b := funext (fun i' ↦ by simpa using hagree (Sum.inl i') (by simp))
    have ha'b' : a' = b' :=
      (isInformationSet_iff_unique_recovery C' {j}ᶜ).mp (hC' j) a' ha' b' hb' (fun j' hj' ↦ by
        have hmem : (Sum.inr j' : ι ⊕ ι') ∈ ({Sum.inr j}ᶜ : Finset (ι ⊕ ι')) := by
          simpa using Finset.mem_compl.mp hj'
        simpa using hagree (Sum.inr j') hmem)
    rw [hab, ha'b']

private theorem IsHelperSet.productCode_inl {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {q : ι → ℕ} {q' : ι' → ℕ}
    {C : Finset (CodeSpace q)} (C' : Finset (CodeSpace q')) {i : ι} {S : Finset ι}
    (hS : IsHelperSet C i S) :
    IsHelperSet (productCode C C') (Sum.inl i) (S.map ⟨Sum.inl, Sum.inl_injective⟩) := by
  rw [isHelperSet_iff_unique_recovery] at hS ⊢
  refine ⟨by simpa using hS.1, fun u hu v hv hagree ↦ ?_⟩
  rcases mem_productCode.mp hu with ⟨a, ha, a', _, rfl⟩
  rcases mem_productCode.mp hv with ⟨b, hb, b', _, rfl⟩
  simpa using hS.2 a ha b hb (fun k hk ↦ by
    simpa using hagree (Sum.inl k) (Finset.mem_map_of_mem _ hk))

private theorem IsHelperSet.productCode_inr {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {q : ι → ℕ} {q' : ι' → ℕ}
    (C : Finset (CodeSpace q)) {C' : Finset (CodeSpace q')} {j : ι'} {S' : Finset ι'}
    (hS' : IsHelperSet C' j S') :
    IsHelperSet (productCode C C') (Sum.inr j) (S'.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  rw [isHelperSet_iff_unique_recovery] at hS' ⊢
  refine ⟨by simpa using hS'.1, fun u hu v hv hagree ↦ ?_⟩
  rcases mem_productCode.mp hu with ⟨a, _, a', ha', rfl⟩
  rcases mem_productCode.mp hv with ⟨b, _, b', hb', rfl⟩
  simpa using hS'.2 a' ha' b' hb' (fun k hk ↦ by
    simpa using hagree (Sum.inr k) (Finset.mem_map_of_mem _ hk))

/-- **Lemma 4.1**: If `C` has locality `r` and `C'` has locality `r'`, then their Cartesian product
`productCode C C'` has locality `max r r'`. -/
theorem HasLocality.productCode {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {q : ι → ℕ} {q' : ι' → ℕ}
    {C : Finset (CodeSpace q)} {C' : Finset (CodeSpace q')} {r r' : ℝ}
    (hq : ∀ i, 1 ≤ q i) (hq' : ∀ j, 1 ≤ q' j)
    (hr : HasLocality q C r) (hr' : HasLocality q' C' r') :
    HasLocality (Sum.elim q q') (productCode C C') (max r r') := by
  rw [hasLocality_def] at hr hr' ⊢
  have hq_sum : ∀ x : ι ⊕ ι', 1 ≤ Sum.elim q q' x := fun x ↦ by
    cases x with | inl i => exact hq i | inr j => exact hq' j
  refine ⟨lt_of_lt_of_le hr.1 (le_max_left r r'), fun x ↦ ?_⟩
  cases x with
  | inl i =>
    rcases (hasCoordLocality_def q C i r).mp (hr.2 i) with ⟨hr_pos, S, hS, hwt⟩
    have hloc : HasCoordLocality (Sum.elim q q')
        (Papers.arxiv_2604_26756.productCode C C') (Sum.inl i) r := by
      rw [hasCoordLocality_def]
      refine ⟨hr_pos, S.map ⟨Sum.inl, Sum.inl_injective⟩, hS.productCode_inl C', ?_⟩
      simpa [coordWeight_def] using hwt
    exact hloc.mono hq_sum (le_max_left r r')
  | inr j =>
    rcases (hasCoordLocality_def q' C' j r').mp (hr'.2 j) with ⟨hr'_pos, S', hS', hwt'⟩
    have hloc : HasCoordLocality (Sum.elim q q')
        (Papers.arxiv_2604_26756.productCode C C') (Sum.inr j) r' := by
      rw [hasCoordLocality_def]
      refine ⟨hr'_pos, S'.map ⟨Sum.inr, Sum.inr_injective⟩, hS'.productCode_inr C, ?_⟩
      simpa [coordWeight_def] using hwt'
    exact hloc.mono hq_sum (le_max_right r r')

/-! ### Section 4.2: $m$-fold Cartesian power codes $\mathcal{C}^m$ -/

/-- The $m$-fold Cartesian power modulus vector on `Fin m × ι`, assigning `q p.2` to each pair
`p = (k, i)`. -/
abbrev powerModuli (m : ℕ) {ι : Type*} (q : ι → ℕ) : Fin m × ι → ℕ := fun p ↦ q p.2

/-- Unfolding equation for `powerModuli`. -/
theorem powerModuli_def (m : ℕ) {ι : Type*} (q : ι → ℕ) :
    powerModuli m q = fun p ↦ q p.2 := by rfl

/-- Evaluation of `powerModuli m q` at a coordinate pair `p`. -/
theorem powerModuli_apply (m : ℕ) {ι : Type*} (q : ι → ℕ) (p : Fin m × ι) :
    powerModuli m q p = q p.2 := by rfl

/-- Flattening an $m$-tuple of codewords `f : Fin m → CodeSpace q` into a codeword in
`CodeSpace (powerModuli m q)`. -/
def powerWord {m : ℕ} {ι : Type*} {q : ι → ℕ}
    (f : Fin m → CodeSpace q) : CodeSpace (powerModuli m q) := fun p ↦ f p.1 p.2

theorem powerWord_def {m : ℕ} {ι : Type*} {q : ι → ℕ} (f : Fin m → CodeSpace q) :
    powerWord f = fun (p : Fin m × ι) ↦ f p.1 p.2 := by rfl

@[simp, grind =]
theorem powerWord_apply {m : ℕ} {ι : Type*} {q : ι → ℕ}
    (f : Fin m → CodeSpace q) (p : Fin m × ι) : powerWord f p = f p.1 p.2 := by rfl

@[simp, grind =]
theorem powerWord_inj {m : ℕ} {ι : Type*} {q : ι → ℕ} {f g : Fin m → CodeSpace q} :
    powerWord f = powerWord g ↔ f = g :=
  ⟨fun h ↦ funext (fun k ↦ funext (fun i ↦ congr_fun h (k, i))), by rintro rfl; rfl⟩

/-- The $m$-fold Cartesian power $\mathcal{C}^m$ of an integer code `C : Finset (CodeSpace q)`. -/
def powerCode (m : ℕ) {ι : Type*} [Fintype ι] {q : ι → ℕ}
    (C : Finset (CodeSpace q)) : Finset (CodeSpace (powerModuli m q)) :=
  (Fintype.piFinset (fun _ : Fin m ↦ C)).image (fun f p ↦ f p.1 p.2)

theorem powerCode_def (m : ℕ) {ι : Type*} [Fintype ι] {q : ι → ℕ}
    (C : Finset (CodeSpace q)) :
    powerCode m C =
      (Fintype.piFinset (fun _ : Fin m ↦ C)).image (fun f (p : Fin m × ι) ↦ f p.1 p.2) := by rfl

@[simp, grind =]
theorem mem_powerCode {m : ℕ} {ι : Type*} [Fintype ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} {u : CodeSpace (powerModuli m q)} :
    u ∈ powerCode m C ↔ ∃ f : Fin m → CodeSpace q, (∀ k, f k ∈ C) ∧ powerWord f = u := by
  simp [powerCode_def, powerWord_def]

/-- The amplitude of the $m$-fold power ambient space `CodeSpace (powerModuli m q)` is
`(amplitude q) ^ m`. -/
theorem amplitude_powerModuli (m : ℕ) {ι : Type*} [Fintype ι] (q : ι → ℕ) :
    amplitude (powerModuli m q) = amplitude q ^ m := by
  simp [amplitude_def, powerModuli, Fintype.prod_prod_type]

/-- The cardinality of the $m$-fold power code `powerCode m C` is `C.card ^ m`. -/
theorem card_powerCode (m : ℕ) {ι : Type*} [Fintype ι] {q : ι → ℕ}
    (C : Finset (CodeSpace q)) :
    (powerCode m C).card = C.card ^ m := by
  rw [powerCode_def, Finset.card_image_of_injective]
  · simp [Fintype.card_piFinset]
  · intro f g h; exact powerWord_inj.mp h

/-- The weighted distance between two $m$-fold power words factors as the product of blockwise
weighted distances: $D(f, g) = \prod_{k \in \mathrm{Fin}\ m} D(f_k, g_k)$. -/
theorem weightedDist_powerWord {m : ℕ} {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (f g : Fin m → CodeSpace q) :
    weightedDist (powerModuli m q) (powerWord f) (powerWord g) =
      ∏ k : Fin m, weightedDist q (f k) (g k) := by
  classical
  simp [weightedDist_eq_prod_ne, Finset.prod_filter, Fintype.prod_prod_type]

/-- For $m \ge 1$, the minimum weighted distance of the $m$-fold Cartesian power `powerCode m C`
equals `minDist q C`. -/
theorem minDist_powerCode {m : ℕ} {ι : Type*} [Fintype ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)}
    (hm : 1 ≤ m) (hq : ∀ i, 1 ≤ q i) (hC : 2 ≤ C.card) :
    minDist (powerModuli m q) (powerCode m C) = minDist q C := by
  have hcard : 2 ≤ (powerCode m C).card := by
    rw [card_powerCode]
    exact (pow_one 2).symm.trans_le
      ((Nat.pow_le_pow_right (by decide) hm).trans (Nat.pow_le_pow_left hC m))
  apply le_antisymm
  · obtain ⟨a, ha, b, hb, hab, heq⟩ := exists_mem_minDist hC
    let k₀ : Fin m := ⟨0, hm⟩
    let f : Fin m → CodeSpace q := fun _ ↦ a
    let g : Fin m → CodeSpace q := fun k ↦ if k = k₀ then b else a
    have hf : powerWord f ∈ powerCode m C := mem_powerCode.mpr ⟨f, fun _ ↦ ha, rfl⟩
    have hg : powerWord g ∈ powerCode m C :=
      mem_powerCode.mpr ⟨g, fun k ↦ by dsimp [g]; split_ifs <;> assumption, rfl⟩
    have hfg : powerWord f ≠ powerWord g := fun h ↦ by
      have hk₀ : f k₀ = g k₀ := congr_fun (powerWord_inj.mp h) k₀
      dsimp [f, g] at hk₀; exact hab hk₀
    calc minDist (powerModuli m q) (powerCode m C)
        ≤ weightedDist (powerModuli m q) (powerWord f) (powerWord g) :=
          minDist_le_weightedDist hf hg hfg
      _ = ∏ k : Fin m, weightedDist q (f k) (g k) := weightedDist_powerWord q f g
      _ = weightedDist q a b := by
          rw [Finset.prod_eq_single k₀]
          · dsimp [f, g]
          · intro k _ hk; simp [f, g, hk]
          · intro hk₀; exact (hk₀ (Finset.mem_univ k₀)).elim
      _ = minDist q C := heq
  · rw [le_minDist_iff hcard]
    intro u hu v hv huv
    rcases mem_powerCode.mp hu with ⟨f, hf, rfl⟩
    rcases mem_powerCode.mp hv with ⟨g, hg, rfl⟩
    have hfg : ∃ k : Fin m, f k ≠ g k := by
      by_contra h; push Not at h; exact huv (powerWord_inj.mpr (funext h))
    rcases hfg with ⟨k₀, hk₀⟩
    rw [weightedDist_powerWord]
    calc minDist q C
        ≤ weightedDist q (f k₀) (g k₀) := minDist_le_weightedDist (hf k₀) (hg k₀) hk₀
      _ ≤ ∏ k : Fin m, weightedDist q (f k) (g k) := by
          refine Finset.single_le_prod (f := fun k ↦ weightedDist q (f k) (g k))
            (fun k _ ↦ ?_) (Finset.mem_univ k₀)
          exact weightedDist_pos (fun i ↦ lt_of_lt_of_le Nat.zero_lt_one (hq i)) (f k) (g k)

/-- The $m$-fold Cartesian power of a non-degenerate integer code is non-degenerate. -/
theorem IsNondegenerate.powerCode {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)} (hC : IsNondegenerate C) :
    IsNondegenerate (powerCode m C) := by
  rw [isNondegenerate_def] at hC ⊢
  rintro ⟨k, i⟩
  rw [isInformationSet_iff_unique_recovery]
  intro u hu v hv hagree
  rcases mem_powerCode.mp hu with ⟨f, hf, rfl⟩
  rcases mem_powerCode.mp hv with ⟨g, hg, rfl⟩
  apply congrArg powerWord
  funext k'
  by_cases hk : k' = k
  · subst hk
    exact (isInformationSet_iff_unique_recovery C {i}ᶜ).mp (hC i) (f k') (hf k') (g k') (hg k')
      (fun j hj ↦ hagree (k', j) (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (fun h ↦
        Finset.notMem_singleton.mp (Finset.mem_compl.mp hj) (congrArg Prod.snd h)))))
  · funext j
    exact hagree (k', j) (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (fun h ↦
      hk (congrArg Prod.fst h))))

/-- If `C` has locality `r`, then its $m$-fold Cartesian power `powerCode m C` has locality `r`. -/
theorem HasLocality.powerCode {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)} {r : ℝ} (hr : HasLocality q C r) :
    HasLocality (powerModuli m q) (powerCode m C) r := by
  rw [hasLocality_def] at hr ⊢
  refine ⟨hr.1, fun ⟨k, i⟩ ↦ ?_⟩
  rcases (hasCoordLocality_def q C i r).mp (hr.2 i) with ⟨hr_pos, S, hS, hwt⟩
  rw [hasCoordLocality_def]
  refine ⟨hr_pos, S.map ⟨Prod.mk k, Prod.mk_right_injective k⟩, ?_, ?_⟩
  · rw [isHelperSet_iff_unique_recovery] at hS ⊢
    refine ⟨by simpa using hS.1, fun u hu v hv hagree ↦ ?_⟩
    rcases mem_powerCode.mp hu with ⟨f, hf, rfl⟩
    rcases mem_powerCode.mp hv with ⟨g, hg, rfl⟩
    exact hS.2 (f k) (hf k) (g k) (hg k) (fun j hj ↦ hagree (k, j) (Finset.mem_map_of_mem _ hj))
  · simpa [coordWeight_def] using hwt

/-- For $m \ge 1$, the information rate
$\log(|\mathcal{C}^m|) / \log(N(\mathcal{C}^m))$ of the $m$-fold power code is constant and equal to
$\log(|\mathcal{C}|) / \log(N(\mathcal{C}))$. -/
theorem infoRate_powerCode {m : ℕ} {ι : Type*} [Fintype ι]
    {q : ι → ℕ} (C : Finset (CodeSpace q)) (hm : 1 ≤ m) :
    Real.log ((powerCode m C).card : ℝ) / Real.log (amplitude (powerModuli m q) : ℝ) =
      Real.log (C.card : ℝ) / Real.log (amplitude q : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [card_powerCode, amplitude_powerModuli, Nat.cast_pow, Nat.cast_pow, Real.log_pow,
    Real.log_pow, mul_div_mul_left _ _ hm0]

/-- For $m \ge 1$, the relative minimum distance
$\log(D(\mathcal{C}^m)) / \log(N(\mathcal{C}^m))$ of the $m$-fold power code equals
$\log(D(\mathcal{C})) / (m \log(N(\mathcal{C})))$. -/
theorem relDist_powerCode {m : ℕ} {ι : Type*} [Fintype ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)}
    (hm : 1 ≤ m) (hq : ∀ i, 1 ≤ q i) (hC : 2 ≤ C.card) :
    Real.log (minDist (powerModuli m q) (powerCode m C) : ℝ) /
        Real.log (amplitude (powerModuli m q) : ℝ) =
      Real.log (minDist q C : ℝ) / ((m : ℝ) * Real.log (amplitude q : ℝ)) := by
  rw [minDist_powerCode hm hq hC, amplitude_powerModuli, Nat.cast_pow, Real.log_pow]

/-- As $m \to \infty$, the relative minimum distance
$\log(D(\mathcal{C}^m)) / \log(N(\mathcal{C}^m))$ of the $m$-fold Cartesian power family tends to
$0$. -/
theorem tendsto_relDist_powerCode_zero {ι : Type*} [Fintype ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)}
    (hq : ∀ i, 1 ≤ q i) (hC : 2 ≤ C.card) :
    Filter.Tendsto
      (fun m : ℕ ↦
        Real.log (minDist (powerModuli m q) (powerCode m C) : ℝ) /
          Real.log (amplitude (powerModuli m q) : ℝ))
      Filter.atTop (nhds 0) := by
  have hev :
      (fun m : ℕ ↦ (Real.log (minDist q C : ℝ) / Real.log (amplitude q : ℝ)) / (m : ℝ)) =ᶠ[
        Filter.atTop]
        fun m : ℕ ↦
          Real.log (minDist (powerModuli m q) (powerCode m C) : ℝ) /
            Real.log (amplitude (powerModuli m q) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [relDist_powerCode hm hq hC, div_div, mul_comm (m : ℝ)]
  exact (tendsto_const_div_atTop_nhds_zero_nat _).congr' hev

/-- Unconditional non-vacuity witness for product and $m$-fold Cartesian power codes on the
concrete repetition code `repetitionCode ![2, 3, 5] 0`: verifies non-degeneracy, cardinality at
least $2$, code locality $r = \log 3 / \log 2$, locality preservation for `productCode` and
`powerCode`, and vanishing relative minimum distance as $m \to \infty$. -/
theorem productCode_powerCode_nonvacuous :
    let q : Fin 3 → ℕ := ![2, 3, 5]
    let C := repetitionCode q 0
    let r : ℝ := Real.log 3 / Real.log 2
    IsNondegenerate C ∧ 2 ≤ C.card ∧ HasLocality q C r ∧
      IsNondegenerate (productCode C C) ∧
      HasLocality (Sum.elim q q) (productCode C C) r ∧
      (∀ m : ℕ, IsNondegenerate (powerCode m C) ∧ HasLocality (powerModuli m q) (powerCode m C) r) ∧
      Filter.Tendsto
        (fun m : ℕ ↦
          Real.log (minDist (powerModuli m q) (powerCode m C) : ℝ) /
            Real.log (amplitude (powerModuli m q) : ℝ))
        Filter.atTop (nhds 0) := by
  dsimp only
  let q : Fin 3 → ℕ := ![2, 3, 5]
  have hq0 : 2 ≤ q 0 := by decide
  have hq1 : ∀ i : Fin 3, 1 ≤ q i := fun i ↦ by fin_cases i <;> decide
  have hmono : StrictMono q := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [q]
  have hnondeg : IsNondegenerate (repetitionCode q 0) := isNondegenerate_repetitionCode hq0 hmono
  have hcard : (repetitionCode q 0).card = 2 := card_repetitionCode hq0 hmono
  have hC2 : 2 ≤ (repetitionCode q 0).card := by omega
  have hr : HasLocality q (repetitionCode q 0) (Real.log 3 / Real.log 2) := by
    simpa [q] using hasLocality_repetitionCode hq0 hmono
  refine ⟨hnondeg, hC2, hr, hnondeg.productCode hnondeg, ?_, ?_,
    tendsto_relDist_powerCode_zero hq1 hC2⟩
  · simpa [max_self] using hr.productCode hq1 hq1 hr
  · exact fun m ↦ ⟨hnondeg.powerCode, hr.powerCode⟩

end Papers.arxiv_2604_26756
