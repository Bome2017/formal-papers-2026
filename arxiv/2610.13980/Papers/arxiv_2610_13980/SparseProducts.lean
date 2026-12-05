module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Wang, Qingrui Yin, Aifa Wang, "The
   strong nonfinite basis property of $S_7$", arXiv:2610.13980,
   https://arxiv.org/abs/2610.13980. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13980.ProbabilityBound

import Papers.arxiv_2610_13980.S7

/-!
# Existence of Sparse Product-Realizing Families via Probabilistic Sampling

Formalization of Lemma 4.3 of
Lili Wang, Qingrui Yin, and Aifa Wang, *The strong nonfinite basis property of $S_7$*
(`arXiv:2610.13980`), constructing `iidPMF`, bounding the coverage and pairwise-intersection
failure probabilities via union bounds, and proving `exists_sparse_realizing_family` for every
finite semigroup `S` and gap parameter `n ≥ 1`.

## Main declarations

- `iidPMF`, `iidPMF_apply`, `mem_support_iidPMF_iff`: independent and identically distributed
  `M`-fold product `PMF` over `Fin M → α`.
- `exists_sparse_realizing_family`: for every finite semigroup `S` and `n ≥ 1`, existence of
  integers `N > K ≥ k ≥ 1`, `ℓ ≥ 0`, and a nonempty finite family `F` of `k`-to-`K`-element
  subsets of `Fin N` with pairwise intersections at most `ℓ`, `(2^n - 2) * ℓ < k`, realizing the
  full product of every assignment `ν : Fin N → S`.
- `exists_nontrivial_sparse_realizing_family`: concrete non-vacuity witness on the nontrivial
  finite semigroup `S7`.

## Source correspondence

- Specification file: `S7-strong-nonfinite-basis.tex`
- `\label{lem:cover}`, `\label{eq:all-pairs-failure}` (lines 608–681): `iidPMF`,
  `exists_sparse_realizing_family`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13980

universe u

open scoped BigOperators Pointwise ENNReal

/-! ### Sparse Realizing Families -/

section SparseCover

/-- Independent and identically distributed `M`-fold product `PMF` over `Fin M → α`. -/
noncomputable def iidPMF {α : Type*} (p : PMF α) : (M : ℕ) → PMF (Fin M → α)
  | 0 => PMF.pure (fun i ↦ Fin.elim0 i)
  | M + 1 => p.bind fun x ↦ (iidPMF p M).map (Fin.cons x)

/-- Product formula for `iidPMF`. -/
@[simp]
theorem iidPMF_apply {α : Type*} (p : PMF α) :
    ∀ (M : ℕ) (ω : Fin M → α), iidPMF p M ω = ∏ i : Fin M, p (ω i)
  | 0, ω => by
    have hsub : ω = fun i ↦ Fin.elim0 i := Subsingleton.elim _ _; subst hsub; simp [iidPMF]
  | M + 1, ω => by
    classical
    rw [iidPMF, PMF.bind_apply]
    have hinner : ∀ x : α, ((iidPMF p M).map (Fin.cons x)) ω =
        if x = ω 0 then iidPMF p M (Fin.tail ω) else 0 := fun x ↦ by
      rw [PMF.map_apply]
      by_cases hx : x = ω 0
      · subst hx; rw [ite_eq_left rfl, tsum_eq_single (Fin.tail ω)]
        · simp [Fin.cons_self_tail]
        · exact fun ω' hω' ↦ ite_eq_right fun h ↦ hω' (by simpa using (congrArg Fin.tail h).symm)
      · rw [ite_eq_right hx]
        exact tsum_eq_zero_iff.mpr fun ω' ↦
          ite_eq_right fun h ↦ hx (by simpa using (congrFun h 0).symm)
    simp only [hinner]
    rw [tsum_eq_single (ω 0)]
    · rw [ite_eq_left rfl, iidPMF_apply p M (Fin.tail ω), Fin.prod_univ_succ]; rfl
    · exact fun x hx ↦ by rw [ite_eq_right hx, mul_zero]

/-- Support characterization for `iidPMF`. -/
theorem mem_support_iidPMF_iff {α : Type*} (p : PMF α) (M : ℕ) (ω : Fin M → α) :
    ω ∈ (iidPMF p M).support ↔ ∀ i : Fin M, ω i ∈ p.support := by
  rw [PMF.mem_support_iff, iidPMF_apply]
  exact ⟨fun h i hi ↦ h (Finset.prod_eq_zero (Finset.mem_univ i) hi),
    fun h hp ↦ let ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp; h i hi⟩

private lemma toOuterMeasure_iidPMF_forall {α : Type*} (p : PMF α) (Bad : Set α) :
    ∀ M : ℕ, (iidPMF p M).toOuterMeasure {ω : Fin M → α | ∀ i : Fin M, ω i ∈ Bad} =
      (p.toOuterMeasure Bad) ^ M
  | 0 => by
    rw [show {ω : Fin 0 → α | ∀ i : Fin 0, ω i ∈ Bad} = Set.univ from by ext; simp, pow_zero]
    exact ((iidPMF p 0).toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  | M + 1 => by
    classical
    rw [iidPMF, PMF.toOuterMeasure_bind_apply]
    have hsub : ∀ x : α, ((iidPMF p M).map (Fin.cons x)).toOuterMeasure
        {ω : Fin (M + 1) → α | ∀ i, ω i ∈ Bad} =
        if x ∈ Bad then (p.toOuterMeasure Bad) ^ M else 0 := fun x ↦ by
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hx : x ∈ Bad
      · rw [ite_eq_left hx, show (@Fin.cons M (fun _ ↦ α) x) ⁻¹'
            {ω : Fin (M + 1) → α | ∀ i, ω i ∈ Bad} = {ω' : Fin M → α | ∀ i, ω' i ∈ Bad} from by
          ext ω'; simp [Fin.forall_fin_succ, hx], toOuterMeasure_iidPMF_forall p Bad M]
      · rw [ite_eq_right hx, show (@Fin.cons M (fun _ ↦ α) x) ⁻¹'
            {ω : Fin (M + 1) → α | ∀ i, ω i ∈ Bad} = ∅ from by
          ext ω'; simp [Fin.forall_fin_succ, hx], MeasureTheory.measure_empty]
    simp only [hsub]
    have hrew : (fun x : α ↦ p x * (if x ∈ Bad then (p.toOuterMeasure Bad) ^ M else 0)) =
        fun x : α ↦ Bad.indicator p x * (p.toOuterMeasure Bad) ^ M := by
      ext x; by_cases hx : x ∈ Bad <;> simp [hx]
    rw [tsum_congr (fun x ↦ congrFun hrew x), ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply,
      pow_succ']

private lemma toOuterMeasure_iidPMF_coord {α : Type*} (p : PMF α) :
    ∀ (M : ℕ) (j : Fin M) (S : Set α),
      (iidPMF p M).toOuterMeasure {ω : Fin M → α | ω j ∈ S} = p.toOuterMeasure S
  | 0, j, _ => Fin.elim0 j
  | M + 1, j, S => by
    classical
    rw [iidPMF, PMF.toOuterMeasure_bind_apply]
    refine Fin.cases ?_ ?_ j
    · have hterm : ∀ x : α, p x * ((iidPMF p M).map (@Fin.cons M (fun _ ↦ α) x)).toOuterMeasure
          {ω : Fin (M + 1) → α | ω 0 ∈ S} = S.indicator p x := fun x ↦ by
        rw [PMF.toOuterMeasure_map_apply]
        by_cases hx : x ∈ S
        · rw [show (@Fin.cons M (fun _ ↦ α) x) ⁻¹'
              {ω : Fin (M + 1) → α | ω 0 ∈ S} = Set.univ from by ext; simp [hx],
            ((iidPMF p M).toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _),
            mul_one, Set.indicator_of_mem hx]
        · rw [show (@Fin.cons M (fun _ ↦ α) x) ⁻¹'
              {ω : Fin (M + 1) → α | ω 0 ∈ S} = ∅ from by ext; simp [hx],
            MeasureTheory.measure_empty, mul_zero, Set.indicator_of_notMem hx]
      rw [tsum_congr hterm, ← PMF.toOuterMeasure_apply]
    · intro j'
      have hterm : ∀ x : α, ((iidPMF p M).map (@Fin.cons M (fun _ ↦ α) x)).toOuterMeasure
          {ω : Fin (M + 1) → α | ω j'.succ ∈ S} = p.toOuterMeasure S := fun x ↦ by
        rw [PMF.toOuterMeasure_map_apply, show (@Fin.cons M (fun _ ↦ α) x) ⁻¹'
            {ω : Fin (M + 1) → α | ω j'.succ ∈ S} = {ω' : Fin M → α | ω' j' ∈ S} from by
          ext; simp, toOuterMeasure_iidPMF_coord p M j' S]
      simp only [hterm, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private lemma toOuterMeasure_iidPMF_pair {α : Type*} (p : PMF α) :
    ∀ (M : ℕ) {j₁ j₂ : Fin M}, j₁ < j₂ → ∀ (R : Set (α × α)),
      (iidPMF p M).toOuterMeasure {ω : Fin M → α | (ω j₁, ω j₂) ∈ R} =
        ∑' E : α, p E * p.toOuterMeasure {F : α | (E, F) ∈ R}
  | 0, j₁, _, _, _ => Fin.elim0 j₁
  | M + 1, j₁, j₂, hj, R => by
    rw [iidPMF, PMF.toOuterMeasure_bind_apply]
    induction j₁ using Fin.cases with
    | zero =>
      cases j₂ using Fin.cases with
      | zero => exact (lt_irrefl 0 hj).elim
      | succ j₂' =>
        refine tsum_congr fun x ↦ ?_
        rw [PMF.toOuterMeasure_map_apply, show (@Fin.cons M (fun _ ↦ α) x) ⁻¹'
            {ω : Fin (M + 1) → α | (ω 0, ω j₂'.succ) ∈ R} =
            {ω' : Fin M → α | ω' j₂' ∈ {F : α | (x, F) ∈ R}} from by ext; simp,
          toOuterMeasure_iidPMF_coord p M j₂' {F : α | (x, F) ∈ R}]
    | succ j₁' =>
      cases j₂ using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hj).elim
      | succ j₂' =>
        have hterm : ∀ x : α, ((iidPMF p M).map (@Fin.cons M (fun _ ↦ α) x)).toOuterMeasure
            {ω : Fin (M + 1) → α | (ω j₁'.succ, ω j₂'.succ) ∈ R} =
            ∑' E : α, p E * p.toOuterMeasure {F : α | (E, F) ∈ R} := fun x ↦ by
          rw [PMF.toOuterMeasure_map_apply, show (@Fin.cons M (fun _ ↦ α) x) ⁻¹'
              {ω : Fin (M + 1) → α | (ω j₁'.succ, ω j₂'.succ) ∈ R} =
              {ω' : Fin M → α | (ω' j₁', ω' j₂') ∈ R} from by ext; simp,
            toOuterMeasure_iidPMF_pair p M (Fin.succ_lt_succ_iff.mp hj) R]
        simp only [hterm, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private lemma toOuterMeasure_biUnion_finset_le {α ι : Type*} (p : PMF α) (s : Finset ι)
    (A : ι → Set α) : p.toOuterMeasure (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, p.toOuterMeasure (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    exact le_trans (MeasureTheory.measure_union_le _ _) (add_le_add le_rfl ih)

private lemma toOuterMeasure_compl_add {α : Type*} (p : PMF α) (A : Set α) :
    p.toOuterMeasure A + p.toOuterMeasure Aᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  have hsum : (fun x : α ↦ A.indicator p x + Aᶜ.indicator p x) = p := by
    ext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [tsum_congr (fun x ↦ congrFun hsum x), p.tsum_coe]

private lemma choose_sub_mul_descFactorial {N s t : ℕ} (hts : t ≤ s) (hsN : s ≤ N) :
    (N - t).choose (s - t) * N.descFactorial t = N.choose s * s.descFactorial t := by
  have hpos : 0 < Nat.factorial (s - t) * Nat.factorial (N - s) := by positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  have hsub : (N - t) - (s - t) = N - s := by omega
  calc Nat.factorial (s - t) * Nat.factorial (N - s) *
        ((N - t).choose (s - t) * N.descFactorial t)
    _ = ((N - t).choose (s - t) * Nat.factorial (s - t) *
          Nat.factorial ((N - t) - (s - t))) * N.descFactorial t := by rw [hsub]; ring
    _ = Nat.factorial (N - t) * N.descFactorial t := by
        rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = Nat.factorial N := Nat.factorial_mul_descFactorial (le_trans hts hsN)
    _ = N.choose s * Nat.factorial s * Nat.factorial (N - s) :=
        (Nat.choose_mul_factorial_mul_factorial hsN).symm
    _ = N.choose s * (Nat.factorial (s - t) * s.descFactorial t) * Nat.factorial (N - s) := by
        rw [Nat.factorial_mul_descFactorial hts]
    _ = Nat.factorial (s - t) * Nat.factorial (N - s) * (N.choose s * s.descFactorial t) := by
        ring

private lemma powersetCardPMF_subset_prob {N s t : ℕ} (hts : t ≤ s) (hsN : s ≤ N)
    (h2t : 2 * t ≤ N) (hN1 : 1 ≤ N) {T : Finset (Fin N)} (hT : T.card = t) :
    ((powersetCardPMF N s hsN).toOuterMeasure {F : Finset (Fin N) | T ⊆ F}).toReal ≤
      (2 * (s : ℝ)) ^ t * ((N : ℝ) ^ t)⁻¹ := by
  classical
  let A := ((Finset.univ : Finset (Fin N)).powersetCard s).filter (fun F ↦ T ⊆ F)
  have hA_card : A.card = (N - t).choose (s - t) := by
    rw [← show (Finset.univ \ T : Finset (Fin N)).card = N - t from by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
          Fintype.card_fin, hT],
      ← Finset.card_powersetCard]
    refine Finset.card_bij (fun F _ ↦ F \ T) (fun F hF ↦ ?_) (fun F₁ h₁ F₂ h₂ heq ↦ ?_)
      (fun G hG ↦ ?_)
    · have hF' := Finset.mem_filter.mp hF
      exact Finset.mem_powersetCard.mpr ⟨fun _ hx ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩, by
        rw [Finset.card_sdiff_of_subset hF'.2, (Finset.mem_powersetCard.mp hF'.1).2, hT]⟩
    · rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₁).2,
        ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₂).2, heq]
    · have hG' := Finset.mem_powersetCard.mp hG
      have hdisj : Disjoint G T :=
        Finset.disjoint_left.mpr fun _ hx ↦ (Finset.mem_sdiff.mp (hG'.1 hx)).2
      exact ⟨G ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_union_of_disjoint hdisj, hG'.2, hT]; omega⟩,
        Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
  have hout : (powersetCardPMF N s hsN).toOuterMeasure {F : Finset (Fin N) | T ⊆ F} =
      ((A.card : ℕ) : ℝ≥0∞) * ((N.choose s : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_apply_fintype,
      ← Finset.sum_subset (Finset.subset_univ A) fun F _ hFA ↦ by
        by_cases hTF : T ⊆ F
        · rw [Set.indicator_of_mem hTF, powersetCardPMF_apply, ite_eq_right fun hc ↦ hFA
            (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩, hTF⟩)]
        · exact Set.indicator_of_notMem hTF _]
    rw [Finset.sum_congr rfl fun F hF ↦ by
      have hF' := Finset.mem_filter.mp hF
      rw [Set.indicator_of_mem hF'.2, powersetCardPMF_apply,
        ite_eq_left (Finset.mem_powersetCard.mp hF'.1).2], Finset.sum_const, nsmul_eq_mul]
  rw [hout, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    hA_card, ← div_eq_mul_inv]
  have hid : ((N - t).choose (s - t) : ℝ) * (N.descFactorial t : ℝ) =
      (s.descFactorial t : ℝ) * (N.choose s : ℝ) := by
    have h0 : ((N - t).choose (s - t) : ℝ) * (N.descFactorial t : ℝ) =
        (N.choose s : ℝ) * (s.descFactorial t : ℝ) := by
      exact_mod_cast choose_sub_mul_descFactorial hts hsN
    linarith
  have hratio := (div_eq_div_iff (by exact_mod_cast (Nat.choose_pos hsN).ne')
    (by exact_mod_cast (Nat.descFactorial_pos.mpr (le_trans hts hsN)).ne')).mpr hid
  have hden : (N : ℝ) ^ t / 2 ^ t ≤ (N.descFactorial t : ℝ) :=
    (div_le_iff₀' (by positivity)).mpr (by exact_mod_cast pow_le_two_pow_mul_descFactorial h2t)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [hratio]
  calc (s.descFactorial t : ℝ) / (N.descFactorial t : ℝ)
    _ ≤ (s : ℝ) ^ t / ((N : ℝ) ^ t / 2 ^ t) :=
        div_le_div₀ (by positivity) (by exact_mod_cast Nat.descFactorial_le_pow s t)
          (by positivity) hden
    _ = (2 * (s : ℝ)) ^ t * ((N : ℝ) ^ t)⁻¹ := by rw [mul_pow]; field_simp [hN_pos.ne']

private lemma sampleSubsetPMF_pair_inter_prob_le {k B N t : ℕ}
    (hKN : k + 2 * B ≤ N) (h2t : 2 * t ≤ N) (htk : t ≤ k) (hN1 : 1 ≤ N) :
    let p := sampleSubsetPMF k B N hKN; let K := k + 2 * B
    (∑' E : Finset (Fin N), p E * p.toOuterMeasure {F : Finset (Fin N) | t ≤ (E ∩ F).card}).toReal ≤
      (K.choose t : ℝ) * (2 * (K : ℝ)) ^ t * ((N : ℝ) ^ t)⁻¹ := by
  classical
  let p := sampleSubsetPMF k B N hKN; let K := k + 2 * B
  have hbound_E : ∀ E : Finset (Fin N), E.card ≤ K →
      (p.toOuterMeasure {F : Finset (Fin N) | t ≤ (E ∩ F).card}).toReal ≤
        (K.choose t : ℝ) * (2 * (K : ℝ)) ^ t * ((N : ℝ) ^ t)⁻¹ := fun E hEK ↦ by
    have hset : {F : Finset (Fin N) | t ≤ (E ∩ F).card} =
        ⋃ T ∈ E.powersetCard t, {F : Finset (Fin N) | T ⊆ F} := by
      ext F; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, exists_prop]
      exact ⟨fun h ↦ let ⟨T, hTF, hTc⟩ := Finset.exists_subset_card_eq h
          ⟨T, ⟨hTF.trans Finset.inter_subset_left, hTc⟩, hTF.trans Finset.inter_subset_right⟩,
        fun ⟨T, ⟨hTE, hTc⟩, hTF⟩ ↦ hTc ▸ Finset.card_le_card (Finset.subset_inter hTE hTF)⟩
    have hT_bound : ∀ T ∈ E.powersetCard t,
        (p.toOuterMeasure {F : Finset (Fin N) | T ⊆ F}).toReal ≤
          (2 * (K : ℝ)) ^ t * ((N : ℝ) ^ t)⁻¹ := fun T hT ↦ by
      have hTc : T.card = t := (Finset.mem_powersetCard.mp hT).2
      have hbind : p.toOuterMeasure {F : Finset (Fin N) | T ⊆ F} =
          ∑ s ∈ Finset.Icc k K, ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ *
            ((if hs : s ≤ N then powersetCardPMF N s hs else PMF.pure ∅).toOuterMeasure
              {F | T ⊆ F}) := by
        dsimp [p]; rw [sampleSubsetPMF_eq_bind, PMF.toOuterMeasure_bind_apply,
          tsum_eq_sum (s := Finset.Icc k K)]
        · exact Finset.sum_congr rfl fun s hs ↦ by
            rw [sizeSamplePMF_apply, ite_eq_left (Finset.mem_Icc.mp hs)]
        · exact fun s hs ↦ by
            rw [sizeSamplePMF_apply, ite_eq_right (Finset.mem_Icc.not.mp hs), zero_mul]
      rw [hbind, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top
        (ENNReal.inv_ne_top.mpr (by positivity)) (toOuterMeasure_ne_top _ _))]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      have hsum_le : (∑ s ∈ Finset.Icc k K, ((2 * B + 1 : ℕ) : ℝ)⁻¹ *
            ((if hs : s ≤ N then powersetCardPMF N s hs else PMF.pure ∅).toOuterMeasure
              {F | T ⊆ F}).toReal) ≤
          ∑ _s ∈ Finset.Icc k K,
            ((2 * B + 1 : ℕ) : ℝ)⁻¹ * ((2 * (K : ℝ)) ^ t * ((N : ℝ) ^ t)⁻¹) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hIcc := Finset.mem_Icc.mp hs
        rw [dite_eq_left (le_trans hIcc.2 hKN)]
        exact mul_le_mul_of_nonneg_left (le_trans
          (powersetCardPMF_subset_prob (le_trans htk hIcc.1) (le_trans hIcc.2 hKN) h2t hN1 hTc)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast (by omega : 2 * s ≤ 2 * K)) t) (by positivity))) (by positivity)
      have hcard_Icc : (Finset.Icc k K).card = 2 * B + 1 := by rw [Nat.card_Icc]; dsimp [K]; omega
      have hne_B : ((2 * B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      refine le_trans hsum_le ?_
      rw [Finset.sum_const, hcard_Icc, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne_B, one_mul]
    have htoReal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ toOuterMeasure_ne_top p _)
      (hset ▸ toOuterMeasure_biUnion_finset_le p (E.powersetCard t) _)
    rw [ENNReal.toReal_sum (fun _ _ ↦ toOuterMeasure_ne_top p _)] at htoReal
    have hsum_T := Finset.sum_le_sum hT_bound
    rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul] at hsum_T
    rw [← mul_assoc] at *
    exact le_trans (le_trans htoReal hsum_T) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_choose t hEK) (by positivity)) (by positivity))
  dsimp only
  rw [tsum_eq_sum (s := Finset.univ) (fun _ hx ↦ (hx (Finset.mem_univ _)).elim), ENNReal.toReal_sum
    (fun E _ ↦ ENNReal.mul_ne_top (p.apply_ne_top E) (toOuterMeasure_ne_top p _))]
  have hsum : (∑ E : Finset (Fin N),
        (p E * p.toOuterMeasure {F : Finset (Fin N) | t ≤ (E ∩ F).card}).toReal) ≤
      ∑ E : Finset (Fin N),
        (p E).toReal * ((K.choose t : ℝ) * (2 * (K : ℝ)) ^ t * ((N : ℝ) ^ t)⁻¹) := by
    refine Finset.sum_le_sum fun E _ ↦ ?_; rw [ENNReal.toReal_mul]
    by_cases hE0 : p E = 0
    · simp [hE0]
    · exact mul_le_mul_of_nonneg_left
        (hbound_E E ((mem_support_sampleSubsetPMF_iff k B N hKN E).mp hE0).2) ENNReal.toReal_nonneg
  rw [← Finset.sum_mul] at hsum
  have hsum_p : (∑ E : Finset (Fin N), (p E).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun E _ ↦ p.apply_ne_top E),
      show ∑ E : Finset (Fin N), p E = 1 from by rw [← p.tsum_coe]; exact
        (tsum_eq_sum (s := Finset.univ) fun _ hx ↦ (hx (Finset.mem_univ _)).elim).symm,
      ENNReal.toReal_one]
  rwa [hsum_p, one_mul] at hsum

private lemma coverage_failure_prob_le {S : Type u} [Semigroup S] [Finite S]
    [Nonempty S] {k N M : ℕ} (hk : 1 ≤ k) (hN : 4 * semilinearL S k * semilinearK S k ≤ N)
    (hN2 : 2 ≤ N) (hM : ((Real.log (Nat.card S : ℝ) + 2) / semilinearProbConst S k) *
      (N : ℝ) ^ (semilinearC S + 1) ≤ (M : ℝ)) :
    let hKN := semilinearK_le_of_four_mul hk hN
    let q := iidPMF (sampleSubsetPMF k (semilinearBound S) N hKN) M
    (q.toOuterMeasure {ω : Fin M → Finset (Fin N) |
      ∃ ν : Fin N → S, ∀ j : Fin M, ¬ RealizesFullProduct ν (ω j)}).toReal < 1 / 2 := by
  classical
  let _ := Fintype.ofFinite S
  let p := sampleSubsetPMF k (semilinearBound S) N (semilinearK_le_of_four_mul hk hN)
  let q := iidPMF p M; let c := semilinearProbConst S k; let C := semilinearC S; let r := Nat.card S
  let A : ℝ := (Real.log (r : ℝ) + 2) / c
  have hc_pos : 0 < c := semilinearProbConst_pos hk
  have hr_pos_r : (0 : ℝ) < r := by exact_mod_cast (Nat.card_pos : 1 ≤ r)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hnu_bound : ∀ ν : Fin N → S, (q.toOuterMeasure {ω | ∀ j : Fin M,
      ¬ RealizesFullProduct ν (ω j)}).toReal ≤ Real.exp (-(Real.log (r : ℝ) + 2) * (N : ℝ)) :=
    fun ν ↦ by
    have hfor := toOuterMeasure_iidPMF_forall p {E : Finset (Fin N) | ¬ RealizesFullProduct ν E} M
    change (q.toOuterMeasure {ω | ∀ j : Fin M, ω j ∈
        {E : Finset (Fin N) | ¬ RealizesFullProduct ν E}}).toReal ≤ _
    rw [hfor, ENNReal.toReal_pow]
    have hsum1 : (p.toOuterMeasure {E | RealizesFullProduct ν E}).toReal +
        (p.toOuterMeasure {E | ¬ RealizesFullProduct ν E}).toReal = 1 := by
      have hadd := toOuterMeasure_compl_add p {E : Finset (Fin N) | RealizesFullProduct ν E}
      change p.toOuterMeasure {E | RealizesFullProduct ν E} +
          p.toOuterMeasure {E | ¬ RealizesFullProduct ν E} = 1 at hadd
      rw [← ENNReal.toReal_add (toOuterMeasure_ne_top p _) (toOuterMeasure_ne_top p _), hadd,
        ENNReal.toReal_one]
    have hprob := realizesFullProduct_prob_ge hk hN ν
    have hexp_base : (p.toOuterMeasure {E | ¬ RealizesFullProduct ν E}).toReal ≤
        Real.exp (-(c * ((N : ℝ) ^ C)⁻¹)) := by
      have h1 := Real.add_one_le_exp (-(c * ((N : ℝ) ^ C)⁻¹)); linarith
    have hpow := pow_le_pow_left₀ ENNReal.toReal_nonneg hexp_base M
    rw [← Real.exp_nat_mul] at hpow
    refine le_trans hpow (Real.exp_le_exp.mpr ?_)
    have h1 : A * (N : ℝ) ^ (C + 1) * (c * ((N : ℝ) ^ C)⁻¹) =
        (Real.log (r : ℝ) + 2) * (N : ℝ) := by
      dsimp [A]; rw [pow_succ]; field_simp [hc_pos.ne', hN_pos.ne']
    have htarget : (Real.log (r : ℝ) + 2) * (N : ℝ) ≤ (M : ℝ) * (c * ((N : ℝ) ^ C)⁻¹) :=
      h1 ▸ mul_le_mul_of_nonneg_right hM (by positivity)
    linarith
  have hfail_eq : {ω : Fin M → Finset (Fin N) |
      ∃ ν : Fin N → S, ∀ j : Fin M, ¬ RealizesFullProduct ν (ω j)} =
      ⋃ ν ∈ (Finset.univ : Finset (Fin N → S)),
        {ω : Fin M → Finset (Fin N) | ∀ j : Fin M, ¬ RealizesFullProduct ν (ω j)} := by ext ω; simp
  have htoReal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ toOuterMeasure_ne_top q _)
    (hfail_eq ▸ toOuterMeasure_biUnion_finset_le q Finset.univ _)
  rw [ENNReal.toReal_sum (fun _ _ ↦ toOuterMeasure_ne_top q _)] at htoReal
  have hsum2 := Finset.sum_le_sum fun ν (_ : ν ∈ Finset.univ) ↦ hnu_bound ν
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.card_eq_fintype_card.symm, nsmul_eq_mul, Nat.cast_pow] at hsum2
  have hexp_r : (r : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log (r : ℝ)) := by
    conv_lhs => rw [← Real.exp_log hr_pos_r, ← Real.exp_nat_mul]
  have hexp_simp : (r : ℝ) ^ N * Real.exp (-(Real.log (r : ℝ) + 2) * (N : ℝ)) =
      Real.exp (-2 * (N : ℝ)) := by rw [hexp_r, ← Real.exp_add]; congr 1; ring
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 2
    rw [← Real.exp_nat_mul] at h2; norm_num at h2; exact h2
  have hexp_neg2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by positivity) (by norm_num; exact hexp2)
  have hle_neg2 : Real.exp (-2 * (N : ℝ)) ≤ Real.exp (-2 : ℝ) := by
    have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    exact Real.exp_le_exp.mpr (by linarith)
  exact lt_of_le_of_lt ((le_trans htoReal hsum2).trans_eq hexp_simp) (by linarith)

private lemma all_pairs_failure_prob_le {S : Type u} [Semigroup S] [Finite S]
    {k N M : ℕ} (hk : 1 ≤ k) (hN : 4 * semilinearL S k * semilinearK S k ≤ N)
    (h2t : 2 * (2 * semilinearC S + 3) ≤ N) (htk : 2 * semilinearC S + 3 ≤ k)
    (hM_ub : (M : ℝ) ≤ ((Real.log (Nat.card S : ℝ) + 2) / semilinearProbConst S k + 1) *
        (N : ℝ) ^ (semilinearC S + 1))
    (hN_gt : ((semilinearK S k).choose (2 * semilinearC S + 3) : ℝ) *
        (2 * (semilinearK S k : ℝ)) ^ (2 * semilinearC S + 3) *
        ((Real.log (Nat.card S : ℝ) + 2) / semilinearProbConst S k + 1) ^ 2 < (N : ℝ)) :
    let hKN := semilinearK_le_of_four_mul hk hN
    let q := iidPMF (sampleSubsetPMF k (semilinearBound S) N hKN) M
    (q.toOuterMeasure {ω : Fin M → Finset (Fin N) |
      ∃ j₁ j₂ : Fin M, j₁ < j₂ ∧ 2 * semilinearC S + 3 ≤ (ω j₁ ∩ ω j₂).card}).toReal < 1 / 2 := by
  classical
  let hKN := semilinearK_le_of_four_mul hk hN
  let p := sampleSubsetPMF k (semilinearBound S) N hKN; let q := iidPMF p M
  let C := semilinearC S; let t := 2 * C + 3; let K := semilinearK S k
  let b₀ : ℝ := (K.choose t : ℝ) * (2 * (K : ℝ)) ^ t
  let A : ℝ := (Real.log (Nat.card S : ℝ) + 2) / semilinearProbConst S k
  have hN1 := one_le_of_four_mul_semilinearL_mul_semilinearK hk hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  let pairs := (Finset.univ ×ˢ Finset.univ).filter fun x : Fin M × Fin M ↦ x.1 < x.2
  have hfail_eq :
      {ω : Fin M → Finset (Fin N) | ∃ j₁ j₂ : Fin M, j₁ < j₂ ∧ t ≤ (ω j₁ ∩ ω j₂).card} =
        ⋃ x ∈ pairs, {ω : Fin M → Finset (Fin N) | t ≤ (ω x.1 ∩ ω x.2).card} := by
    ext ω; simp [pairs]
  have hpairs_card : 2 * pairs.card ≤ M ^ 2 := by
    let swapPairs := pairs.image Prod.swap
    have hdisj : Disjoint pairs swapPairs := Finset.disjoint_left.mpr fun x hx hswap ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hswap
      exact lt_asymm (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    calc 2 * pairs.card = pairs.card + swapPairs.card := by
          rw [Finset.card_image_of_injective pairs Prod.swap_injective, two_mul]
      _ = (pairs ∪ swapPairs).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin M × Fin M)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = M ^ 2 := by simp [pow_two]
  have hpair_prob : ∀ x ∈ pairs,
      (q.toOuterMeasure {ω : Fin M → Finset (Fin N) | t ≤ (ω x.1 ∩ ω x.2).card}).toReal ≤
        b₀ * ((N : ℝ) ^ t)⁻¹ := fun x hx ↦ by
    have hpair := toOuterMeasure_iidPMF_pair p M (Finset.mem_filter.mp hx).2
      {P : Finset (Fin N) × Finset (Fin N) | t ≤ (P.1 ∩ P.2).card}
    change (q.toOuterMeasure {ω : Fin M → Finset (Fin N) |
        (ω x.1, ω x.2) ∈ {P : Finset (Fin N) × Finset (Fin N) |
          t ≤ (P.1 ∩ P.2).card}}).toReal ≤ _
    rw [hpair]; exact sampleSubsetPMF_pair_inter_prob_le hKN h2t htk hN1
  have htoReal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ toOuterMeasure_ne_top q _)
    (hfail_eq ▸ toOuterMeasure_biUnion_finset_le q pairs _)
  rw [ENNReal.toReal_sum (fun _ _ ↦ toOuterMeasure_ne_top q _)] at htoReal
  have hsum := Finset.sum_le_sum hpair_prob; rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hpairs_real : (pairs.card : ℝ) ≤ (M : ℝ) ^ 2 / 2 := by
    have h2 : 2 * (pairs.card : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast hpairs_card
    linarith
  have hM_sq : (M : ℝ) ^ 2 ≤ (A + 1) ^ 2 * ((N : ℝ) ^ (C + 1)) ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg M) hM_ub 2
  have hpow_t : ((N : ℝ) ^ (C + 1)) ^ 2 * ((N : ℝ) ^ t)⁻¹ = (N : ℝ)⁻¹ := by
    rw [← pow_mul, show t = 2 * (C + 1) + 1 by dsimp [t]; ring, pow_succ,
      show (C + 1) * 2 = 2 * (C + 1) by ring]
    field_simp [hN_pos.ne']
  calc (q.toOuterMeasure {ω | ∃ j₁ j₂ : Fin M, j₁ < j₂ ∧ t ≤ (ω j₁ ∩ ω j₂).card}).toReal
    _ ≤ (pairs.card : ℝ) * (b₀ * ((N : ℝ) ^ t)⁻¹) := le_trans htoReal hsum
    _ ≤ ((M : ℝ) ^ 2 / 2) * (b₀ * ((N : ℝ) ^ t)⁻¹) :=
        mul_le_mul_of_nonneg_right hpairs_real (by positivity)
    _ ≤ (((A + 1) ^ 2 * ((N : ℝ) ^ (C + 1)) ^ 2) / 2) * (b₀ * ((N : ℝ) ^ t)⁻¹) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM_sq (by norm_num)) (by positivity)
    _ = (b₀ * (A + 1) ^ 2) / (2 * (N : ℝ)) := by
        rw [show (((A + 1) ^ 2 * ((N : ℝ) ^ (C + 1)) ^ 2) / 2) * (b₀ * ((N : ℝ) ^ t)⁻¹) =
              (b₀ * (A + 1) ^ 2 / 2) * (((N : ℝ) ^ (C + 1)) ^ 2 * ((N : ℝ) ^ t)⁻¹) by ring,
          hpow_t]; ring
    _ < (N : ℝ) / (2 * (N : ℝ)) := div_lt_div_of_pos_right hN_gt (by positivity)
    _ = 1 / 2 := by field_simp [hN_pos.ne']

/-- **Sparse realizing families**: for every finite semigroup `S` and integer `n ≥ 1`, there
exist integers `N > K ≥ k ≥ 1`, `ℓ ≥ 0`, and a nonempty finite family `F` of `k`-to-`K`-element
subsets of `Fin N` with pairwise intersections at most `ℓ`, `(2^n - 2) * ℓ < k`, such that every
assignment `ν : Fin N → S` has some member `E ∈ F` realizing its full product. -/
theorem exists_sparse_realizing_family {S : Type u} [Semigroup S] [Finite S]
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ (N K k ℓ : ℕ) (F : Finset (Finset (Fin N))),
      K < N ∧ k ≤ K ∧ 1 ≤ k ∧ F.Nonempty ∧
      (∀ E ∈ F, k ≤ E.card ∧ E.card ≤ K) ∧
      ((∀ E ∈ F, ∀ E' ∈ F, E ≠ E' → (E ∩ E').card ≤ ℓ) ∧ (2 ^ n - 2) * ℓ < k) ∧
      (∀ ν : Fin N → S, ∃ E ∈ F, RealizesFullProduct ν E) := by
  by_cases hne : IsEmpty S
  · refine ⟨2, 1, 1, 0, {{0}}, by omega, by omega, by omega, ⟨{0}, by simp⟩,
      fun E hE ↦ by simp only [Finset.mem_singleton] at hE; subst hE; simp,
      ⟨fun E hE E' hE' hne' ↦ by
        simp only [Finset.mem_singleton] at hE hE'; subst hE; subst hE'; exact (hne' rfl).elim,
       by simp⟩,
      fun ν ↦ (IsEmpty.false (ν 0)).elim⟩
  · have : Nonempty S := not_isEmpty_iff.mp hne
    let B := semilinearBound S; let C := semilinearC S; let t := 2 * C + 3; let ℓ := t - 1
    let k := max t ((2 ^ n - 2) * (t - 1) + 1)
    let L := semilinearL S k; let K := semilinearK S k
    let c := semilinearProbConst S k; let r := Nat.card S
    have hk : 1 ≤ k := le_trans (by dsimp [t]; omega) (le_max_left _ _)
    have htk : t ≤ k := le_max_left _ _; have hc_pos : 0 < c := semilinearProbConst_pos hk
    have hlog_nn : 0 ≤ Real.log (r : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.card_pos : 1 ≤ r))
    let A : ℝ := (Real.log (r : ℝ) + 2) / c; have hA_pos : 0 < A := by positivity
    let b₀ : ℝ := (K.choose t : ℝ) * (2 * (K : ℝ)) ^ t
    let N₀ : ℕ := Nat.floor (b₀ * (A + 1) ^ 2) + 1
    let N : ℕ := max (4 * L * K) (max (2 * t) (max (K + 1) (max 2 N₀)))
    have hN4 : 4 * L * K ≤ N := le_max_left _ _
    have hN2t : 2 * t ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
    have hNK : K + 1 ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hN2 : 2 ≤ N := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hNN₀ : N₀ ≤ N := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hN_gt : b₀ * (A + 1) ^ 2 < (N : ℝ) := by
      have h1 : b₀ * (A + 1) ^ 2 < (N₀ : ℝ) := by push_cast [N₀]; exact Nat.lt_floor_add_one _
      exact lt_of_lt_of_le h1 (by exact_mod_cast hNN₀)
    let M : ℕ := Nat.ceil (A * (N : ℝ) ^ (C + 1))
    have hM_pos : 1 ≤ M := Nat.one_le_ceil_iff.mpr (by positivity)
    have hM_ub : (M : ℝ) ≤ (A + 1) * (N : ℝ) ^ (C + 1) := by
      have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ A * (N : ℝ) ^ (C + 1))
      have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (C + 1) :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N))
      nlinarith
    have hcov := coverage_failure_prob_le hk hN4 hN2 (Nat.le_ceil _)
    have hpair := all_pairs_failure_prob_le hk hN4 hN2t htk hM_ub hN_gt
    let hKN := semilinearK_le_of_four_mul hk hN4
    let p := sampleSubsetPMF k B N hKN; let q := iidPMF p M
    let FailCov : Set (Fin M → Finset (Fin N)) :=
      {ω | ∃ ν : Fin N → S, ∀ j : Fin M, ¬ RealizesFullProduct ν (ω j)}
    let FailPair : Set (Fin M → Finset (Fin N)) :=
      {ω | ∃ j₁ j₂ : Fin M, j₁ < j₂ ∧ t ≤ (ω j₁ ∩ ω j₂).card}
    have hlt_one : (q.toOuterMeasure (FailCov ∪ FailPair)).toReal < 1 := by
      have htoReal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top q _, toOuterMeasure_ne_top q _⟩)
        (MeasureTheory.measure_union_le FailCov FailPair)
      rw [ENNReal.toReal_add (toOuterMeasure_ne_top q _) (toOuterMeasure_ne_top q _)] at htoReal
      linarith
    have hne_one : q.toOuterMeasure (FailCov ∪ FailPair) ≠ 1 := fun heq ↦ by
      rw [heq, ENNReal.toReal_one] at hlt_one; exact lt_irrefl 1 hlt_one
    obtain ⟨ω, hω_supp, hω_not⟩ := Set.not_subset.mp
      (mt (q.toOuterMeasure_apply_eq_one_iff (FailCov ∪ FailPair)).mpr hne_one)
    classical
    refine ⟨N, K, k, ℓ, Finset.univ.image ω, by omega, by dsimp [K]; rw [semilinearK_def]; omega,
      hk, ⟨ω ⟨0, by omega⟩, Finset.mem_image_of_mem ω (Finset.mem_univ _)⟩, ?_, ?_, ?_⟩
    · intro E hE; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hE
      simpa [K, semilinearK_def] using (mem_support_sampleSubsetPMF_iff k B N hKN (ω j)).mp
        ((mem_support_iidPMF_iff p M ω).mp hω_supp j)
    · refine ⟨fun E hE E' hE' hEE' ↦ ?_, ?_⟩
      · obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hE
        obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hE'
        have hlt_t : (ω j₁ ∩ ω j₂).card < t := by
          rcases lt_or_gt_of_ne (fun h ↦ hEE' (congrArg ω h)) with h12 | h21
          · by_contra hge; exact hω_not (Or.inr ⟨j₁, j₂, h12, Nat.le_of_not_lt hge⟩)
          · by_contra hge; rw [Finset.inter_comm] at hge
            exact hω_not (Or.inr ⟨j₂, j₁, h21, Nat.le_of_not_lt hge⟩)
        dsimp [ℓ]; omega
      · rcases eq_or_lt_of_le hn with rfl | hn2
        · simpa [ℓ] using Nat.succ_le_iff.mp hk
        · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    · intro ν; by_contra hnone
      exact hω_not (Or.inl ⟨ν, fun j hreal ↦
        hnone ⟨ω j, Finset.mem_image_of_mem ω (Finset.mem_univ j), hreal⟩⟩)

end SparseCover

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness: the sparse-realizing family theorem applies to the nontrivial finite
semigroup `S7`, yielding for every `n ≥ 1` a nonempty sparse family realizing every full product. -/
theorem exists_nontrivial_sparse_realizing_family {n : ℕ} (hn : 1 ≤ n) :
    ∃ (S : Type) (_ : Semigroup S) (_ : Finite S) (_ : Nontrivial S)
      (N K k ℓ : ℕ) (F : Finset (Finset (Fin N))),
      K < N ∧ k ≤ K ∧ 1 ≤ k ∧ F.Nonempty ∧
      (∀ E ∈ F, k ≤ E.card ∧ E.card ≤ K) ∧
      ((∀ E ∈ F, ∀ E' ∈ F, E ≠ E' → (E ∩ E').card ≤ ℓ) ∧ (2 ^ n - 2) * ℓ < k) ∧
      (∀ ν : Fin N → S, ∃ E ∈ F, RealizesFullProduct ν E) := by
  obtain ⟨N, K, k, ℓ, F, h⟩ := exists_sparse_realizing_family (S := S7) hn
  exact ⟨S7, inferInstance, inferInstance, inferInstance, N, K, k, ℓ, F, h⟩

end Witnesses

end Papers.arxiv_2610_13980
