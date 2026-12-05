module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Meng, Bin Cheng, Jianan Li, Man-Hong
   Yung, "Weak Permanent Anti-Concentration for Random Gaussian Matrices in Boson Sampling",
   arXiv:2607.22088, https://arxiv.org/abs/2607.22088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22088.EndgameSetup
import Papers.arxiv_2607_22088.Preliminaries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Endgame Corollary and Iteration Step (`arXiv:2607.22088`)

Formalizes Corollary 6.2 (`many_complement_disjoint_heavy_minors`, `main.tex:865-871`),
positivity of `F_{j, N, λ}` (`measureReal_eventF_pos`), and the endgame iteration lemma
(`endgame_iteration`, `lemma:iteration`, `main.tex:880-958`).

## Main definitions

* `Papers.arxiv_2607_22088.cEndgameIter`: explicit universal iteration decay exponent `1 / 20`.

## Main results

* `Papers.arxiv_2607_22088.many_complement_disjoint_heavy_minors_row`,
  `Papers.arxiv_2607_22088.many_complement_disjoint_heavy_minors_inter`, and
  `Papers.arxiv_2607_22088.many_complement_disjoint_heavy_minors`: Corollary 6.2
  (`main.tex:865-871`), `Pr(F_{L, ⌊ε n / (10 L)⌋, λ} | E_{k, 1, λ}) ≥ 1 - 2 C exp(-c L)`.
* `Papers.arxiv_2607_22088.measureReal_eventF_pos`: `0 < Pr(F_{j, N, λ})` whenever
  `1 ≤ j < n` and `j * N ≤ n`.
* `Papers.arxiv_2607_22088.endgame_iteration_row`,
  `Papers.arxiv_2607_22088.endgame_iteration_inter`, and
  `Papers.arxiv_2607_22088.endgame_iteration`: Lemma `iteration` (`main.tex:880-958`),
  `Pr(F_{j - 1, ⌊N / 12⌋, λ' / n²} | F_{j, N, λ'}) ≥ 1 - n^{-cEndgameIter}` for `n ≥ N₀`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset Equiv Set
open TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_22088

/-! ### Corollary 6.2 (`main.tex:865-871`): Many complement-disjoint heavy minors -/

/-- Row-conditioned Corollary 6.2 (`main.tex:865-871`): given `M₀ ∈ E_{k, 1, λ}` and
`1 ≤ L`, `2 * L ≤ n - k`, setting `M := (n - k) / (2 * L)`, exposing `n - L - k` fresh rows
yields at least `M / 2` complement-disjoint `λ`-heavy `(n - L)`-minors with probability at least
`1 - 2 * CEndgameBase * exp(-cEndgameBase * L)`. -/
theorem many_complement_disjoint_heavy_minors_row {n k L : ℕ} (hL : 1 ≤ L) (hkL : k + 2 * L ≤ n)
    {lam : ℝ} {M₀ : Matrix (Fin k) (Fin n) ℂ} (hM₀ : M₀ ∈ eventEPrefix n k 1 lam) :
    1 - 2 * CEndgameBase * Real.exp (-cEndgameBase * L) ≤
      (Measure.pi fun _ : Fin (n - L - k) ↦ rowVector n).real
        {rows | appendRows (n - L - k) M₀ rows ∈
          (fun M₁ : Matrix (Fin (k + (n - L - k))) (Fin n) ℂ ↦
            Matrix.of fun i j ↦ M₁ ⟨i.val, by omega⟩ j) ⁻¹'
          eventFPrefix n L (((n - k) / (2 * L)) / 2) lam} := by
  classical
  have hcard_pos : 0 < heavyMinorCount M₀ k le_rfl lam := by
    have h1 : (1 : ℝ) ≤ (heavyMinorCount M₀ k le_rfl lam : ℝ) := mem_eventEPrefix_iff.mp hM₀
    exact_mod_cast (lt_of_lt_of_le zero_lt_one h1)
  rw [heavyMinorCount_eq] at hcard_pos
  obtain ⟨⟨A₀, hA₀_mem⟩, hA₀_filt⟩ := Finset.card_pos.mp hcard_pos
  have hA₀ : A₀.card = k := (Finset.mem_powersetCard.mp hA₀_mem).2
  have hheavy₀ : lam ≤ ‖minorPermanent M₀ k le_rfl A₀ hA₀‖ := (Finset.mem_filter.mp hA₀_filt).2
  have hAc_card : A₀ᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hA₀]
  let M : ℕ := (n - k) / (2 * L)
  have hM_pos : 1 ≤ M := Nat.div_pos (by omega) (by omega)
  let enumAc : Fin (n - k) ≃ ↥(A₀ᶜ) :=
    (finCongr hAc_card.symm).trans (A₀ᶜ).equivFin.symm
  let B : Fin M → Finset (Fin n) := fun i ↦
    (Finset.univ : Finset (Fin (2 * L))).image fun j ↦
      (enumAc ⟨i.val * (2 * L) + j.val, by
        have h1 : i.val * (2 * L) + (2 * L) ≤ M * (2 * L) := by
          have : i.val + 1 ≤ M := i.isLt
          nlinarith
        have h2 : M * (2 * L) ≤ n - k := Nat.div_mul_le_self (n - k) (2 * L)
        omega⟩).val
  have hB_card : ∀ i, (B i).card = 2 * L := by
    intro i
    dsimp only [B]
    rw [Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ heq
      have hinj := enumAc.injective (Subtype.ext heq)
      have hval := congrArg Fin.val hinj
      ext; dsimp only at hval; omega
  have hB_disj_A₀ : ∀ i, Disjoint A₀ (B i) := by
    intro i
    refine Finset.disjoint_right.mpr fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact Finset.mem_compl.mp (enumAc _).property
  have hB_pair : Pairwise fun i₁ i₂ ↦ Disjoint (B i₁) (B i₂) := by
    intro i₁ i₂ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j₂, _, heq⟩
    have hinj := enumAc.injective (Subtype.ext heq.symm)
    have hval := congrArg Fin.val hinj
    dsimp only at hval
    have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
    have heqi : i₁.val = i₂.val := by nlinarith
    exact hne (Fin.ext heqi)
  let R : ℕ := n - L - k
  let E : Fin M → Set (Fin R → Fin n → ℂ) := fun i ↦
    {rows | ∃ (A : Finset (Fin n)) (hA : A.card = k + R),
      (B i)ᶜ ⊆ A ∧ lam ≤ ‖minorPermanent (appendRows R M₀ rows) (k + R) le_rfl A hA‖}
  have hE_meas : ∀ i, MeasurableSet (E i) := by
    intro i
    have heq : E i =
        ⋃ A ∈ (Finset.powersetCard (k + R) (Finset.univ : Finset (Fin n))).filter
            (fun A ↦ (B i)ᶜ ⊆ A),
          {rows | ∃ hA : A.card = k + R,
            lam ≤ ‖minorPermanent (appendRows R M₀ rows) (k + R) le_rfl A hA‖} := by
      ext rows
      simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨A, hA, hBsub, hheavy⟩; exact ⟨A, ⟨hA, hBsub⟩, hA, hheavy⟩
      · rintro ⟨A, ⟨_, hBsub⟩, hA, hheavy⟩; exact ⟨A, hA, hBsub, hheavy⟩
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun A hA_mem ↦ ?_
    have hAcard : A.card = k + R :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA_mem).1).2
    have heq' : {rows : Fin R → Fin n → ℂ | ∃ h : A.card = k + R,
        lam ≤ ‖minorPermanent (appendRows R M₀ rows) (k + R) le_rfl A h‖} =
        {rows | lam ≤ ‖minorPermanent (appendRows R M₀ rows) (k + R) le_rfl A hAcard‖} := by
      ext rows; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hAcard, h⟩⟩
    rw [heq']
    exact measurableSet_le measurable_const
      (continuous_norm.measurable.comp
        ((measurable_minorPermanent (k + R) le_rfl A hAcard).comp
          ((measurable_appendRows k R n).comp (measurable_const.prodMk measurable_id))))
  have hE_prob : ∀ i, 1 - CEndgameBase * Real.exp (-cEndgameBase * L) ≤
      (Measure.pi fun _ : Fin R ↦ rowVector n).real (E i) := fun i ↦
    many_heavy_minors hL hkL M₀ A₀ hA₀ hheavy₀ (B i) (hB_card i) (hB_disj_A₀ i)
  have hfm := first_moment_lemma_card (μ := Measure.pi fun _ : Fin R ↦ rowVector n)
    hM_pos hE_meas (by norm_num : (0 : ℝ) < 1 / 2) hE_prob
  have hdiv : CEndgameBase * Real.exp (-cEndgameBase * L) / (1 / 2 : ℝ) =
      2 * CEndgameBase * Real.exp (-cEndgameBase * L) := by ring
  rw [hdiv] at hfm
  refine hfm.trans (measureReal_mono (fun rows hrows ↦ ?_) (measure_ne_top _ _))
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_eventFPrefix_iff] at hrows ⊢
  let Sgood := Finset.univ.filter fun i : Fin M ↦ rows ∈ E i
  have hgood_ge : M / 2 ≤ Sgood.card := by
    have hsplit : Sgood.card + (Finset.univ.filter fun i : Fin M ↦ rows ∉ E i).card = M := by
      simpa [Sgood] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun i : Fin M ↦ rows ∈ E i)
    have hcast : (Sgood.card : ℝ) +
        ((Finset.univ.filter fun i : Fin M ↦ rows ∉ E i).card : ℝ) = (M : ℝ) := by
      exact_mod_cast hsplit
    have hge : (M : ℝ) / 2 ≤ (Sgood.card : ℝ) := by linarith
    have hdiv_le : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
      have : (M / 2) * 2 ≤ M := Nat.div_mul_le_self M 2
      have h2 : ((M / 2 : ℕ) : ℝ) * 2 ≤ (M : ℝ) := by exact_mod_cast this
      linarith
    exact_mod_cast hdiv_le.trans hge
  let pick : Fin (M / 2) → Fin M := fun t ↦
    (Sgood.equivFin.symm ⟨t.val, lt_of_lt_of_le t.isLt hgood_ge⟩).val
  have hpick_mem : ∀ t, rows ∈ E (pick t) := fun t ↦
    (Finset.mem_filter.mp
      (Sgood.equivFin.symm ⟨t.val, lt_of_lt_of_le t.isLt hgood_ge⟩).property).2
  have hpick_inj : Function.Injective pick := fun t₁ t₂ heq ↦ by
    have h1 := Sgood.equivFin.symm.injective (Subtype.ext heq)
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have hkr_eq : k + R = n - L := by dsimp only [R]; omega
  refine ⟨fun t ↦ (hpick_mem t).choose, fun t ↦ hkr_eq ▸ (hpick_mem t).choose_spec.choose,
    fun t ↦ ?_, fun t₁ t₂ hne ↦ ?_⟩
  · have hheavy_t := (hpick_mem t).choose_spec.choose_spec.2
    have hperm_eq : minorPermanent
        (Matrix.of fun i j ↦ appendRows R M₀ rows ⟨i.val, by omega⟩ j) (n - L) le_rfl
        (hpick_mem t).choose (hkr_eq ▸ (hpick_mem t).choose_spec.choose) =
        minorPermanent (appendRows R M₀ rows) (k + R) le_rfl (hpick_mem t).choose
          (hpick_mem t).choose_spec.choose := by
      have hgen : ∀ (a b : ℕ) (hab : a = b) (M₁ : Matrix (Fin a) (Fin n) ℂ)
          (A : Finset (Fin n)) (ha : A.card = a),
          minorPermanent (Matrix.of fun (i : Fin b) j ↦ M₁ ⟨i.val, hab ▸ i.isLt⟩ j) b le_rfl A
            (hab ▸ ha) = minorPermanent M₁ a le_rfl A ha := by
        rintro a _ rfl M₁ A ha; rfl
      exact hgen (k + R) (n - L) hkr_eq (appendRows R M₀ rows) _ _
    rw [hperm_eq]
    exact hheavy_t
  · have hsub₁ : ((hpick_mem t₁).choose)ᶜ ⊆ B (pick t₁) := fun x hx ↦ by
      by_contra hxB
      exact (Finset.mem_compl.mp hx)
        ((hpick_mem t₁).choose_spec.choose_spec.1 (Finset.mem_compl.mpr hxB))
    have hsub₂ : ((hpick_mem t₂).choose)ᶜ ⊆ B (pick t₂) := fun x hx ↦ by
      by_contra hxB
      exact (Finset.mem_compl.mp hx)
        ((hpick_mem t₂).choose_spec.choose_spec.1 (Finset.mem_compl.mpr hxB))
    exact (hB_pair (fun h ↦ hne (hpick_inj h))).mono hsub₁ hsub₂

/-- Corollary (`main.tex:865-871`, Tao–Vu Corollary 6.2, joint form):
`Pr(E_{k, 1, λ} ∩ F_{L, ⌊ε n / (10 L)⌋, λ}) ≥ (1 - 2 C exp(-c L)) Pr(E_{k, 1, λ})`. -/
theorem many_complement_disjoint_heavy_minors_inter {n k L : ℕ} (hL : 1 ≤ L) (hkL : k + 2 * L ≤ n)
    {ε lam : ℝ} (hN_le : Nat.floor (ε * n / (10 * L)) ≤ ((n - k) / (2 * L)) / 2) :
    (1 - 2 * CEndgameBase * Real.exp (-cEndgameBase * L)) *
        (ginibreComplex n n).real (eventE n k (by omega) 1 lam) ≤
      (ginibreComplex n n).real
        (eventE n k (by omega) 1 lam ∩
          eventF n L (Nat.floor (ε * n / (10 * L))) lam) := by
  by_cases hp : 0 ≤ 1 - 2 * CEndgameBase * Real.exp (-cEndgameBase * L)
  · have hkr : k + (n - L - k) ≤ n := by omega
    let castMat : Matrix (Fin (k + (n - L - k))) (Fin n) ℂ → Matrix (Fin (n - L)) (Fin n) ℂ :=
      fun M₁ ↦ Matrix.of fun i j ↦ M₁ ⟨i.val, by omega⟩ j
    have hcast_meas : Measurable castMat :=
      (continuous_matrix fun i j ↦
        (continuous_apply j).comp
          (continuous_apply (⟨i.val, by omega⟩ : Fin (k + (n - L - k))))).measurable
    have hF_meas : MeasurableSet (eventFPrefix n L (((n - k) / (2 * L)) / 2) lam) :=
      measurableSet_eventFPrefix n L _ lam
    have hmonoF : eventF n L (((n - k) / (2 * L)) / 2) lam ⊆
        eventF n L (Nat.floor (ε * n / (10 * L))) lam := by
      intro M hM
      rw [mem_eventF_iff] at hM ⊢
      rcases hM with ⟨A, hcard, hheavy, hpair⟩
      let emb : Fin (Nat.floor (ε * n / (10 * L))) ↪ Fin (((n - k) / (2 * L)) / 2) :=
        Fin.castLEEmb hN_le
      exact ⟨fun i ↦ A (emb i), fun i ↦ hcard (emb i), fun i ↦ hheavy (emb i),
        fun i₁ i₂ hne ↦ hpair (fun h ↦ hne (emb.injective h))⟩
    have hF_pre : eventF n L (((n - k) / (2 * L)) / 2) lam =
        prefixMatrix (k + (n - L - k)) hkr ⁻¹'
          (castMat ⁻¹' eventFPrefix n L (((n - k) / (2 * L)) / 2) lam) := by
      ext M
      rw [eventF_eq_preimage_prefix]
      simp only [Set.mem_preimage]
      have hmat : castMat (prefixMatrix (k + (n - L - k)) hkr M) =
          prefixMatrix (n - L) (Nat.sub_le n L) M := by
        ext i j; simp [castMat, prefixMatrix_apply]
      rw [hmat]
    have hbound := measureReal_inter_ge_of_rows_bound (n := n) (k := k) (r := n - L - k) hkr
      (measurableSet_eventEPrefix n k 1 lam) (hF_meas.preimage hcast_meas) hp
      fun M₀ hM₀ ↦ many_complement_disjoint_heavy_minors_row hL hkL hM₀
    rw [← eventE_eq_preimage_prefix n k (by omega) 1 lam, ← hF_pre] at hbound
    exact hbound.trans
      (measureReal_mono (Set.inter_subset_inter_right _ hmonoF) (measure_ne_top _ _))
  · push Not at hp
    exact (mul_nonpos_of_nonpos_of_nonneg hp.le measureReal_nonneg).trans measureReal_nonneg

/-- Corollary (`main.tex:865-871`, Tao–Vu Corollary 6.2, conditional form):
`Pr(F_{L, ⌊ε n / (10 L)⌋, λ} | E_{k, 1, λ}) ≥ 1 - 2 C exp(-c L)`. -/
theorem many_complement_disjoint_heavy_minors {n k L : ℕ} (hk1 : 1 ≤ k) (hL : 1 ≤ L)
    (hkL : k + 2 * L ≤ n) {ε lam : ℝ}
    (hN_le : Nat.floor (ε * n / (10 * L)) ≤ ((n - k) / (2 * L)) / 2) :
    1 - 2 * CEndgameBase * Real.exp (-cEndgameBase * L) ≤
      ((ginibreComplex n n)[eventF n L (Nat.floor (ε * n / (10 * L))) lam |
        eventE n k (by omega) 1 lam]).toReal := by
  have hmain := many_complement_disjoint_heavy_minors_inter hL hkL hN_le (lam := lam)
  have hpos := measureReal_eventE_pos hk1 (by omega : k ≤ n) (N := 1) (lam := lam)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ n)).ne')
  rw [cond_apply (measurableSet_eventE n k (by omega) 1 lam),
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [measureReal_def] at hpos hmain
  rw [← div_eq_inv_mul, le_div_iff₀ hpos]
  exact hmain

/-! ### Positivity of `eventF` under the feasibility bound `j * N ≤ n` -/

/-- `Pr(F_{j, N, λ}) > 0` whenever `j < n` and `j * N ≤ n`. -/
theorem measureReal_eventF_pos {n j N : ℕ} (hjn : j < n) (hjN : j * N ≤ n)
    {lam : ℝ} : 0 < (ginibreComplex n n).real (eventF n j N lam) := by
  classical
  -- Construct `N` pairwise disjoint `j`-element complements `D t` in `Fin n`.
  let D : Fin N → Finset (Fin n) := fun t ↦
    (Finset.univ : Finset (Fin j)).image fun l ↦
      ⟨t.val * j + l.val, by
        have ht : t.val + 1 ≤ N := t.isLt
        have hl : l.val < j := l.isLt
        nlinarith⟩
  have hD_card : ∀ t, (D t).card = j := by
    intro t
    dsimp only [D]
    rw [Finset.card_image_of_injective]
    · simp
    · intro l₁ l₂ heq
      have hval := congrArg Fin.val heq
      ext; dsimp only at hval; omega
  have hD_pair : Pairwise fun t₁ t₂ ↦ Disjoint (D t₁) (D t₂) := by
    intro t₁ t₂ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    rcases Finset.mem_image.mp hx1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨l₂, _, heq⟩
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hl₁ := l₁.isLt; have hl₂ := l₂.isLt
    have ht : t₁.val = t₂.val := by nlinarith
    exact hne (Fin.ext ht)
  let A : Fin N → Finset (Fin n) := fun t ↦ (D t)ᶜ
  have hA_card : ∀ t, (A t).card = n - j := fun t ↦ by
    rw [Finset.card_compl, Fintype.card_fin, hD_card t]
  -- If ALL `(n - j)`-minors of `M` are `lam`-heavy, then `M ∈ eventF n j N lam`.
  have hsub : eventE n (n - j) (Nat.sub_le n j) (Nat.choose n (n - j) : ℝ) lam ⊆
      eventF n j N lam := by
    intro M hM
    rw [mem_eventE_iff] at hM
    have hcard_ge : Nat.choose n (n - j) ≤ heavyMinorCount M (n - j) (Nat.sub_le n j) lam := by
      exact_mod_cast hM
    rw [heavyMinorCount_eq] at hcard_ge
    let U := (Finset.powersetCard (n - j) (Finset.univ : Finset (Fin n))).attach
    have hU_card : U.card = Nat.choose n (n - j) := by
      simp [U]
    have hfilt_eq : (U.filter fun S ↦
        lam ≤ ‖minorPermanent M (n - j) (Nat.sub_le n j) S.val
          (Finset.mem_powersetCard.mp S.property).2‖) = U :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hU_card.symm ▸ hcard_ge)
    rw [mem_eventF_iff]
    refine ⟨A, hA_card, fun t ↦ ?_, fun t₁ t₂ hne ↦ by simpa [A] using hD_pair hne⟩
    have hmemU : (⟨A t, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA_card t⟩⟩ :
        {S // S ∈ Finset.powersetCard (n - j) (Finset.univ : Finset (Fin n))}) ∈ U :=
      Finset.mem_attach _ _
    rw [← hfilt_eq] at hmemU
    exact (Finset.mem_filter.mp hmemU).2
  have hE_pos := measureReal_eventE_pos (n := n) (k := n - j) (by omega) (Nat.sub_le n j)
    (N := (Nat.choose n (n - j) : ℝ)) (lam := lam) le_rfl
  exact lt_of_lt_of_le hE_pos (measureReal_mono hsub (measure_ne_top _ _))

/-! ### Helper lemmas for the endgame iteration (`lemma:iteration`, `main.tex:880-958`) -/

private theorem measure_pi_fintype_congr {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    (inst1 inst2 : Fintype ι) :
    @Measure.pi ι α inst1 _ μ = @Measure.pi ι α inst2 _ μ := by
  cases Subsingleton.elim inst1 inst2; rfl

/-- If two rows `x, x'` agree on all columns of `B`, then `minorPermanent` on `B` is unchanged. -/
private theorem minorPermanent_appendRow_eq_of_eqOn {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ)
    (x x' : Fin n → ℂ) (B : Finset (Fin n)) (hB : B.card = k + 1)
    (hagree : ∀ c ∈ B, x c = x' c) :
    minorPermanent (appendRow M₀ x) (k + 1) le_rfl B hB =
      minorPermanent (appendRow M₀ x') (k + 1) le_rfl B hB := by
  rw [minorPermanent_cofactor le_rfl (appendRow M₀ x) B hB,
    minorPermanent_cofactor le_rfl (appendRow M₀ x') B hB]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hrow : appendRow M₀ x ⟨k, Nat.lt_succ_self k⟩ y.val =
      appendRow M₀ x' ⟨k, Nat.lt_succ_self k⟩ y.val := by
    change appendRow M₀ x (Fin.last k) y.val = appendRow M₀ x' (Fin.last k) y.val
    rw [appendRow_last, appendRow_last, hagree y.val y.property]
  have hmp1 : minorPermanent (appendRow M₀ x) k (Nat.le_succ k) (B.erase y.val)
      (by rw [Finset.card_erase_of_mem y.property, hB]; simp) =
      minorPermanent M₀ k le_rfl (B.erase y.val)
        (by rw [Finset.card_erase_of_mem y.property, hB]; simp) := by
    simpa only [prefixMatrix_appendRow] using
      (minorPermanent_prefixMatrix (hk := le_rfl) (hk' := Nat.le_succ k) (appendRow M₀ x)
        (B.erase y.val) _).symm
  have hmp2 : minorPermanent (appendRow M₀ x') k (Nat.le_succ k) (B.erase y.val)
      (by rw [Finset.card_erase_of_mem y.property, hB]; simp) =
      minorPermanent M₀ k le_rfl (B.erase y.val)
        (by rw [Finset.card_erase_of_mem y.property, hB]; simp) := by
    simpa only [prefixMatrix_appendRow] using
      (minorPermanent_prefixMatrix (hk := le_rfl) (hk' := Nat.le_succ k) (appendRow M₀ x')
        (B.erase y.val) _).symm
  rw [hrow, hmp1, hmp2]

/-- Single-coordinate difference formula for `minorPermanent (appendRow M₀ x)`: if `x, x'` agree
on `B.erase c` for `c ∈ B`, then
`Per((appendRow M₀ x)_B) - Per((appendRow M₀ x')_B) = (x c - x' c) * Per((M₀)_{B \ {c}})`. -/
private theorem minorPermanent_appendRow_sub_single {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ)
    (x x' : Fin n → ℂ) (B : Finset (Fin n)) (hB : B.card = k + 1) {c : Fin n} (hc : c ∈ B)
    (hagree : ∀ j ∈ B, j ≠ c → x j = x' j) :
    minorPermanent (appendRow M₀ x) (k + 1) le_rfl B hB -
      minorPermanent (appendRow M₀ x') (k + 1) le_rfl B hB =
      (x c - x' c) * minorPermanent M₀ k le_rfl (B.erase c)
        (by rw [Finset.card_erase_of_mem hc, hB]; simp) := by
  have hBer : (B.erase c).card = k := by rw [Finset.card_erase_of_mem hc, hB]; simp
  have hc_not : c ∉ B.erase c := Finset.notMem_erase c B
  have hins_eq : insert c (B.erase c) = B := Finset.insert_erase hc
  have h1 : minorPermanent (appendRow M₀ x) (k + 1) le_rfl B hB =
      minorPermanent (appendRow M₀ x) (k + 1) le_rfl (insert c (B.erase c))
        (by rw [Finset.card_insert_of_notMem hc_not, hBer]) :=
    minorPermanent_congr (appendRow M₀ x) (k + 1) le_rfl hins_eq.symm hB _
  have h2 : minorPermanent (appendRow M₀ x') (k + 1) le_rfl B hB =
      minorPermanent (appendRow M₀ x') (k + 1) le_rfl (insert c (B.erase c))
        (by rw [Finset.card_insert_of_notMem hc_not, hBer]) :=
    minorPermanent_congr (appendRow M₀ x') (k + 1) le_rfl hins_eq.symm hB _
  rw [h1, h2, minorPermanent_appendRow_insert M₀ x (B.erase c) hBer hc_not,
    minorPermanent_appendRow_insert M₀ x' (B.erase c) hBer hc_not]
  have hsum :
      (∑ j : B.erase c, x j.val *
        minorPermanent M₀ k le_rfl ((insert c (B.erase c)).erase j.val)
          (by rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem j.property),
            Finset.card_insert_of_notMem hc_not, hBer]; simp)) =
      (∑ j : B.erase c, x' j.val *
        minorPermanent M₀ k le_rfl ((insert c (B.erase c)).erase j.val)
          (by rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem j.property),
            Finset.card_insert_of_notMem hc_not, hBer]; simp)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := Finset.mem_erase.mp j.property
    rw [hagree j.val hj.2 hj.1]
  rw [hsum]
  ring

/-- `1`-Lipschitz property of `t ↦ min (t / lam') 1` (scaled by `1 / lam'`). -/
private theorem abs_min_div_sub_min_div_le {lam' a b : ℝ} (hlam' : 0 < lam') :
    |min (a / lam') 1 - min (b / lam') 1| ≤ |a - b| / lam' := by
  have h1 : |min (a / lam') 1 - min (b / lam') 1| ≤ |a / lam' - b / lam'| := by
    rw [abs_le]
    constructor
    · have : a / lam' - b / lam' ≥ -|a / lam' - b / lam'| := neg_abs_le _
      rcases le_total (a / lam') 1 with ha | ha <;> rcases le_total (b / lam') 1 with hb | hb
      · rw [min_eq_left ha, min_eq_left hb]; linarith
      · rw [min_eq_left ha, min_eq_right hb]; linarith
      · rw [min_eq_right ha, min_eq_left hb]; linarith [abs_nonneg (a / lam' - b / lam')]
      · rw [min_eq_right ha, min_eq_right hb]; linarith [abs_nonneg (a / lam' - b / lam')]
    · have : a / lam' - b / lam' ≤ |a / lam' - b / lam'| := le_abs_self _
      rcases le_total (a / lam') 1 with ha | ha <;> rcases le_total (b / lam') 1 with hb | hb
      · rw [min_eq_left ha, min_eq_left hb]; linarith
      · rw [min_eq_left ha, min_eq_right hb]; linarith [abs_nonneg (a / lam' - b / lam')]
      · rw [min_eq_right ha, min_eq_left hb]; linarith
      · rw [min_eq_right ha, min_eq_right hb]; linarith [abs_nonneg (a / lam' - b / lam')]
  rw [← sub_div, abs_div, abs_of_pos hlam'] at h1
  exact h1

/-- Explicit elementary bound `n * exp(-n²) ≤ 2 / n³` for `n ≥ 1`. -/
private theorem nat_mul_exp_neg_sq_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.exp (-(n : ℝ) ^ 2) ≤ 2 / (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have hquad := Real.quadratic_le_exp_of_nonneg hsq_nn
  have hexp_ge : ((n : ℝ) ^ 2) ^ 2 / 2 ≤ Real.exp ((n : ℝ) ^ 2) := by linarith
  have hpos : (0 : ℝ) < ((n : ℝ) ^ 2) ^ 2 / 2 := by positivity
  rw [Real.exp_neg, ← div_eq_mul_inv]
  calc (n : ℝ) / Real.exp ((n : ℝ) ^ 2)
      ≤ (n : ℝ) / (((n : ℝ) ^ 2) ^ 2 / 2) := div_le_div_of_nonneg_left hn_pos.le hpos hexp_ge
    _ = 2 / (n : ℝ) ^ 3 := by field_simp [hn_pos.ne']

/-- Elementary numeric lower bound `4 / 11 + 1 / 1000 + 2 / n³ ≤ exp(-1)` for `n ≥ 13`. -/
private theorem four_div_eleven_add_le_exp_neg_one {n : ℕ} (hn : 13 ≤ n) :
    (4 : ℝ) / 11 + 1 / 1000 + 2 / (n : ℝ) ^ 3 ≤ Real.exp (-1) := by
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hinv : (2.7182818286 : ℝ)⁻¹ < Real.exp (-1) := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (Real.exp_pos 1) hexp1
  have hn3 : (2197 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have : (13 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n : ℝ) - 13)]
  have hdiv : 2 / (n : ℝ) ^ 3 ≤ 2 / (2197 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn3
  linarith

/-- Explicit universal decay exponent `1 / 20` for Lemma `iteration`. -/
def cEndgameIter : ℝ := 1 / 20

theorem cEndgameIter_eq : cEndgameIter = 1 / 20 := by rfl

theorem cEndgameIter_pos : 0 < cEndgameIter := by unfold cEndgameIter; norm_num

/-- Fiber bound for Case 2 of `endgame_iteration_row` (`main.tex:918-957`): conditioned on all
entries of row `n - j + 1` outside `H' := I'.image h`, the remaining coordinates yield fewer than
`N / 12` `λ' / n²`-heavy minors `B i` with probability at most
`2 exp(-n^{3/10} / 18000000) + n exp(-n²)`. -/
private theorem endgame_iteration_case2_fiber {n j N T : ℕ} (hn : 1024 ≤ n) (hT_ge2 : 2 ≤ T)
    (hT_le : (T : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10)) (hN_lb : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ))
    (hN_le_n : N ≤ n) {lam' : ℝ} (hlam' : 0 < lam')
    (M₀ : Matrix (Fin (n - j)) (Fin n) ℂ) (A : Fin N → Finset (Fin n))
    (hA_card : ∀ i, (A i).card = n - j)
    (hA_heavy : ∀ i, lam' ≤ ‖minorPermanent M₀ (n - j) le_rfl (A i) (hA_card i)‖)
    (h : Fin N → Fin n) (hh_notMem : ∀ i, h i ∉ A i) (hh_inj : Function.Injective h)
    (I' : Finset (Fin N)) (hI'_ge : (N : ℝ) / 4 ≤ (I'.card : ℝ)) (hI'_pos : 1 ≤ I'.card)
    (hI'_le_N : I'.card ≤ N)
    (hdeg : ∀ i₀ ∈ I', (I'.filter fun i ↦ ∃ hc : h i₀ ∈ insert (h i) (A i),
      lam' / (n : ℝ) ^ 2 ≤ ‖minorPermanent M₀ (n - j) le_rfl ((insert (h i) (A i)).erase (h i₀))
        (by rw [Finset.card_erase_of_mem hc, Finset.card_insert_of_notMem (hh_notMem i),
          hA_card i]; omega)‖).card ≤ 2 * T)
    (y : {c : Fin n // ¬ c ∈ I'.image h} → ℂ) :
    let H' : Finset (Fin n) := I'.image h
    let pH : Fin n → Prop := fun c ↦ c ∈ H'
    let μH : Measure ({c : Fin n // pH c} → ℂ) := Measure.pi fun _ ↦ properComplexGaussianScalar
    let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℂ) pH
    let B : Fin N → Finset (Fin n) := fun i ↦ insert (h i) (A i)
    have hB_card : ∀ i, (B i).card = n - j + 1 := fun i ↦ by
      rw [Finset.card_insert_of_notMem (hh_notMem i), hA_card i]
    μH.real {z : {c : Fin n // pH c} → ℂ |
      ¬ N / 12 ≤ (Finset.univ.filter fun i : Fin N ↦
        lam' / (n : ℝ) ^ 2 ≤ ‖minorPermanent (appendRow M₀ (eSplit.symm (z, y)))
          (n - j + 1) le_rfl (B i) (hB_card i)‖).card} ≤
      2 * Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 10)) / 18000000) +
        (n : ℝ) * Real.exp (-(n : ℝ) ^ 2) := by
  classical
  intro H' pH μH eSplit B hB_card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hI'_le_n : I'.card ≤ n := hI'_le_N.trans hN_le_n
  have hH'_card : H'.card = I'.card := Finset.card_image_of_injective I' hh_inj
  let lam2 : ℝ := lam' / (n : ℝ) ^ 2
  let comb : ({c : Fin n // pH c} → ℂ) → Fin n → ℂ := fun z ↦ eSplit.symm (z, y)
  have hcomb_meas : Measurable comb :=
    eSplit.symm.measurable.comp (measurable_id.prodMk measurable_const)
  have hcomb_mem : ∀ z c (hc : pH c), comb z c = z ⟨c, hc⟩ := fun z c hc ↦ by
    simp [comb, eSplit, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hc]
  have hcomb_notMem : ∀ z c (hc : ¬ pH c), comb z c = y ⟨c, hc⟩ := fun z c hc ↦ by
    simp [comb, eSplit, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hc]
  let trunc : ℂ → ℂ := fun w ↦ if ‖w‖ ≤ (n : ℝ) then w else 0
  have htrunc_meas : Measurable trunc :=
    Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      measurable_id measurable_const
  have htrunc_norm : ∀ w, ‖trunc w‖ ≤ (n : ℝ) := fun w ↦ by
    dsimp only [trunc]
    split_ifs with hw
    · exact hw
    · simp [hn_pos.le]
  let Yi : Fin N → ({c : Fin n // pH c} → ℂ) → ℝ := fun i z ↦
    min (‖minorPermanent (appendRow M₀ (comb z)) (n - j + 1) le_rfl (B i) (hB_card i)‖ / lam') 1
  let Y : ({c : Fin n // pH c} → ℂ) → ℝ := fun z ↦ ∑ i ∈ I', Yi i z
  let Ytilde : ({c : Fin n // pH c} → ℂ) → ℝ := fun z ↦ Y (fun c ↦ trunc (z c))
  have hYi_meas : ∀ i, Measurable (Yi i) := fun i ↦
    ((continuous_norm.measurable.comp
      ((measurable_minorPermanent (n - j + 1) le_rfl (B i) (hB_card i)).comp
        (measurable_appendRow.comp (measurable_const.prodMk hcomb_meas)))).div_const lam').min
      measurable_const
  have hY_meas : Measurable Y := Finset.measurable_sum I' fun i _ ↦ hYi_meas i
  have hYtilde_meas : Measurable Ytilde :=
    hY_meas.comp (measurable_pi_iff.mpr fun c ↦ htrunc_meas.comp (measurable_pi_apply c))
  have hYi_bounds : ∀ i z, 0 ≤ Yi i z ∧ Yi i z ≤ 1 := fun i z ↦
    ⟨le_min (div_nonneg (norm_nonneg _) hlam'.le) zero_le_one, min_le_right _ _⟩
  have hY_bounds : ∀ z, 0 ≤ Y z ∧ Y z ≤ (I'.card : ℝ) := fun z ↦
    ⟨Finset.sum_nonneg fun i _ ↦ (hYi_bounds i z).1, by
      calc Y z ≤ ∑ _ ∈ I', (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hYi_bounds i z).2
        _ = (I'.card : ℝ) := by simp⟩
  have hY_int : Integrable Y μH :=
    (integrable_const (I'.card : ℝ)).mono' hY_meas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hY_bounds z).1]; exact (hY_bounds z).2)
  have hYtilde_int : Integrable Ytilde μH :=
    (integrable_const (I'.card : ℝ)).mono' hYtilde_meas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hY_bounds _).1]; exact (hY_bounds _).2)
  -- 1. Expectation lower bound `𝔼[Y] ≥ |I'| * exp(-1)` via `large_parent_has_large_child_fiber`.
  have hEY_ge : (I'.card : ℝ) * Real.exp (-1) ≤ ∫ z, Y z ∂μH := by
    have hYi_int : ∀ i ∈ I', Integrable (Yi i) μH := fun i _ ↦
      (integrable_const (1 : ℝ)).mono' (hYi_meas i).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hYi_bounds i z).1]; exact (hYi_bounds i z).2)
    have hsum_int : ∫ z, Y z ∂μH = ∑ i ∈ I', ∫ z, Yi i z ∂μH := integral_finsetSum I' hYi_int
    rw [hsum_int]
    have hYi_ge : ∀ i ∈ I', Real.exp (-1) ≤ ∫ z, Yi i z ∂μH := by
      intro i hi
      let Ev : Set ({c : Fin n // pH c} → ℂ) :=
        {z | lam' ≤ ‖minorPermanent (appendRow M₀ (comb z)) (n - j + 1) le_rfl
          (B i) (hB_card i)‖}
      have hEv_meas : MeasurableSet Ev :=
        measurableSet_le measurable_const
          (continuous_norm.measurable.comp
            ((measurable_minorPermanent (n - j + 1) le_rfl (B i) (hB_card i)).comp
              (measurable_appendRow.comp (measurable_const.prodMk hcomb_meas))))
      have hEv_prob : Real.exp (-1) ≤ μH.real Ev := by
        let c₀ : {c : Fin n // pH c} := ⟨h i, Finset.mem_image_of_mem h hi⟩
        let qP : {c : Fin n // pH c} → Prop := fun c ↦ c = c₀
        let eOne := MeasurableEquiv.piEquivPiSubtypeProd
          (fun _ : {c : Fin n // pH c} ↦ ℂ) qP
        let μ1 : Measure ({c : {c : Fin n // pH c} // qP c} → ℂ) :=
          Measure.pi fun _ ↦ properComplexGaussianScalar
        let μ2 : Measure ({c : {c : Fin n // pH c} // ¬ qP c} → ℂ) :=
          Measure.pi fun _ ↦ properComplexGaussianScalar
        have hmp1 : MeasurePreserving eOne μH (μ1.prod μ2) := by
          have h1 := measurePreserving_piEquivPiSubtypeProd
            (μ := fun _ : {c : Fin n // pH c} ↦ properComplexGaussianScalar) qP
          simpa only [μH, μ1, μ2,
            measure_pi_fintype_congr
              (fun _ : {c : {c : Fin n // pH c} // qP c} ↦ properComplexGaussianScalar)
              (Subtype.fintype qP) inferInstance,
            measure_pi_fintype_congr
              (fun _ : {c : {c : Fin n // pH c} // ¬ qP c} ↦ properComplexGaussianScalar)
              (Subtype.fintype fun c ↦ ¬ qP c) inferInstance] using h1
        let c₀' : {c : {c : Fin n // pH c} // qP c} := ⟨c₀, rfl⟩
        have hmp_ev : MeasurePreserving
            (fun u : {c : {c : Fin n // pH c} // qP c} → ℂ ↦ u c₀')
            μ1 properComplexGaussianScalar :=
          measurePreserving_eval (fun _ ↦ properComplexGaussianScalar) c₀'
        have hS_meas : MeasurableSet (eOne.symm ⁻¹' Ev) := hEv_meas.preimage eOne.symm.measurable
        have heq_m : μH Ev = (μ2.prod μ1) (Prod.swap ⁻¹' (eOne.symm ⁻¹' Ev)) := by
          have hswap := MeasureTheory.Measure.measurePreserving_swap (μ := μ2) (ν := μ1)
          rw [hswap.measure_preimage hS_meas.nullMeasurableSet,
            ← hmp1.measure_preimage hS_meas.nullMeasurableSet]
          congr 1; ext z; simp [eOne]
        have hprod_ge : ENNReal.ofReal (Real.exp (-1)) ≤
            (μ2.prod μ1) (Prod.swap ⁻¹' (eOne.symm ⁻¹' Ev)) := by
          rw [Measure.prod_apply (hS_meas.preimage measurable_swap)]
          have hc : ENNReal.ofReal (Real.exp (-1)) =
              ∫⁻ _ : {c : {c : Fin n // pH c} // ¬ qP c} → ℂ,
                ENNReal.ofReal (Real.exp (-1)) ∂μ2 := by simp
          rw [hc]
          refine lintegral_mono fun z2 ↦ ?_
          let yFull : Fin n → ℂ := comb (eOne.symm (fun _ ↦ 0, z2))
          have hupd : ∀ u : {c : {c : Fin n // pH c} // qP c} → ℂ,
              comb (eOne.symm (u, z2)) = Function.update yFull (h i) (u c₀') := by
            intro u
            funext c
            by_cases hch : c = h i
            · subst hch
              have hcH : pH (h i) := Finset.mem_image_of_mem h hi
              rw [Function.update_self, hcomb_mem _ (h i) hcH]
              have heq_c : (⟨h i, hcH⟩ : {c : Fin n // pH c}) = c₀ := rfl
              simp [eOne, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
                qP, c₀', heq_c]
            · rw [Function.update_of_ne hch]
              dsimp only [yFull]
              by_cases hcH : pH c
              · rw [hcomb_mem _ c hcH, hcomb_mem _ c hcH]
                have hne_c : ¬ qP ⟨c, hcH⟩ := fun heq ↦ hch (congrArg Subtype.val heq)
                simp [eOne, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hne_c]
              · rw [hcomb_notMem _ c hcH, hcomb_notMem _ c hcH]
          have hfib := large_parent_has_large_child_fiber M₀ (A i) (hA_card i) (hh_notMem i) yFull
          have hsub_fib :
              (fun u : {c : {c : Fin n // pH c} // qP c} → ℂ ↦ u c₀') ⁻¹'
                {w : ℂ | ‖minorPermanent M₀ (n - j) le_rfl (A i) (hA_card i)‖ ≤
                  ‖minorPermanent (appendRow M₀ (Function.update yFull (h i) w))
                    (n - j + 1) le_rfl (insert (h i) (A i))
                    (by rw [Finset.card_insert_of_notMem (hh_notMem i), hA_card i])‖} ⊆
                Prod.mk z2 ⁻¹' (Prod.swap ⁻¹' (eOne.symm ⁻¹' Ev)) := by
            intro u hu
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.swap_prod_mk, Ev] at hu ⊢
            rw [hupd u]
            exact (hA_heavy i).trans hu
          have hmeas_fib : MeasurableSet
              {w : ℂ | ‖minorPermanent M₀ (n - j) le_rfl (A i) (hA_card i)‖ ≤
                ‖minorPermanent (appendRow M₀ (Function.update yFull (h i) w))
                  (n - j + 1) le_rfl (insert (h i) (A i))
                  (by rw [Finset.card_insert_of_notMem (hh_notMem i), hA_card i])‖} :=
            measurableSet_le measurable_const
              (continuous_norm.measurable.comp
                ((measurable_minorPermanent (n - j + 1) le_rfl _ _).comp
                  (measurable_appendRow.comp
                    (measurable_const.prodMk
                      (measurable_pi_iff.mpr fun c ↦ by
                        by_cases hch : c = h i
                        · subst hch
                          convert measurable_id using 1
                          funext w
                          exact Function.update_self (h i) w yFull
                        · convert measurable_const (a := yFull c) using 1
                          funext w
                          exact Function.update_of_ne hch w yFull)))))
          rw [measureReal_def] at hfib
          calc ENNReal.ofReal (Real.exp (-1))
              ≤ ENNReal.ofReal (properComplexGaussianScalar _).toReal :=
                ENNReal.ofReal_le_ofReal hfib
            _ = properComplexGaussianScalar _ := ENNReal.ofReal_toReal (measure_ne_top _ _)
            _ = μ1 ((fun u ↦ u c₀') ⁻¹' _) :=
                (hmp_ev.measure_preimage hmeas_fib.nullMeasurableSet).symm
            _ ≤ μ1 (Prod.mk z2 ⁻¹' (Prod.swap ⁻¹' (eOne.symm ⁻¹' Ev))) := measure_mono hsub_fib
        rw [measureReal_def, heq_m]
        have htr := ENNReal.toReal_mono (measure_ne_top _ _) hprod_ge
        rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at htr
      calc Real.exp (-1) ≤ μH.real Ev := hEv_prob
        _ = ∫ _ in Ev, (1 : ℝ) ∂μH := by rw [setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ z in Ev, Yi i z ∂μH := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              (hYi_int i hi).integrableOn hEv_meas fun z hz ↦ ?_
            have hdiv1 : (1 : ℝ) ≤
                ‖minorPermanent (appendRow M₀ (comb z)) (n - j + 1) le_rfl
                  (B i) (hB_card i)‖ / lam' :=
              (one_le_div hlam').mpr hz
            simp only [Yi, le_min_iff, le_refl, and_true]; exact hdiv1
        _ ≤ ∫ z, Yi i z ∂μH :=
            setIntegral_le_integral (hYi_int i hi) (ae_of_all _ fun z ↦ (hYi_bounds i z).1)
    calc (I'.card : ℝ) * Real.exp (-1)
        = ∑ _ ∈ I', Real.exp (-1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ I', ∫ z, Yi i z ∂μH := Finset.sum_le_sum hYi_ge
  -- 2. Truncation event `Etrunc := {z | ∀ c, ‖z c‖ ≤ n}` has `Pr(Etruncᶜ) ≤ n * exp(-n²)`.
  let Etrunc : Set ({c : Fin n // pH c} → ℂ) := {z | ∀ c, ‖z c‖ ≤ (n : ℝ)}
  have hEtrunc_meas : MeasurableSet Etrunc := by
    have heq : Etrunc = ⋂ c : {c : Fin n // pH c}, {z | ‖z c‖ ≤ (n : ℝ)} := by
      ext z; simp [Etrunc]
    rw [heq]
    exact MeasurableSet.iInter fun c ↦
      measurableSet_le (continuous_norm.measurable.comp (measurable_pi_apply c)) measurable_const
  have hEtrunc_compl : μH.real Etruncᶜ ≤ (n : ℝ) * Real.exp (-(n : ℝ) ^ 2) := by
    have hsub : Etruncᶜ ⊆
        ⋃ c ∈ (Finset.univ : Finset {c : Fin n // pH c}), {z | (n : ℝ) < ‖z c‖} := by
      intro z hz
      simp only [Etrunc, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hz
      rcases hz with ⟨c, hc⟩
      exact Set.mem_biUnion (Finset.mem_univ c) hc
    have hcoord : ∀ c : {c : Fin n // pH c},
        μH.real {z | (n : ℝ) < ‖z c‖} ≤ Real.exp (-(n : ℝ) ^ 2) := by
      intro c
      have hmp := measurePreserving_eval (fun _ : {c : Fin n // pH c} ↦
        properComplexGaussianScalar) c
      have hpre : {z : {c : Fin n // pH c} → ℂ | (n : ℝ) < ‖z c‖} =
          (fun z ↦ z c) ⁻¹' {w : ℂ | (n : ℝ) < ‖w‖} := rfl
      have hcompl_w : {w : ℂ | (n : ℝ) < ‖w‖} = {w : ℂ | ‖w - 0‖ ≤ (n : ℝ)}ᶜ := by
        ext w; simp
      have hm_le : MeasurableSet {w : ℂ | ‖w - 0‖ ≤ (n : ℝ)} :=
        measurableSet_le (continuous_norm.measurable.comp (measurable_id.sub measurable_const))
          measurable_const
      rw [hpre, measureReal_def,
        hmp.measure_preimage (hcompl_w ▸ hm_le.compl).nullMeasurableSet, ← measureReal_def,
        hcompl_w, measureReal_compl hm_le, probReal_univ, ← complexGaussian_zero_one,
        measureReal_norm_sub_le_complexGaussian 0 zero_lt_one hn_pos.le]
      simp
    calc μH.real Etruncᶜ
        ≤ μH.real (⋃ c ∈ (Finset.univ : Finset {c : Fin n // pH c}),
            {z | (n : ℝ) < ‖z c‖}) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ c : {c : Fin n // pH c}, μH.real {z | (n : ℝ) < ‖z c‖} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ : {c : Fin n // pH c}, Real.exp (-(n : ℝ) ^ 2) :=
          Finset.sum_le_sum fun c _ ↦ hcoord c
      _ = (H'.card : ℝ) * Real.exp (-(n : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ (n : ℝ) * Real.exp (-(n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (hH'_card ▸ hI'_le_n))
            (Real.exp_pos _).le
  have hYtilde_eq_on : ∀ z ∈ Etrunc, Ytilde z = Y z := fun z hz ↦ by
    have htr : (fun c ↦ trunc (z c)) = z := funext fun c ↦ by simp [trunc, hz c]
    simp [Ytilde, htr]
  have hEYtilde_ge : (I'.card : ℝ) * (Real.exp (-1) - (n : ℝ) * Real.exp (-(n : ℝ) ^ 2)) ≤
      ∫ z, Ytilde z ∂μH := by
    have hdiff : ∫ z, Y z ∂μH - ∫ z, Ytilde z ∂μH ≤
        (I'.card : ℝ) * ((n : ℝ) * Real.exp (-(n : ℝ) ^ 2)) := by
      rw [← integral_sub hY_int hYtilde_int]
      have hdom : ∀ z, Y z - Ytilde z ≤ Etruncᶜ.indicator (fun _ ↦ (I'.card : ℝ)) z := by
        intro z
        by_cases hz : z ∈ Etrunc
        · rw [hYtilde_eq_on z hz, sub_self, Set.indicator_of_notMem (by simp [hz])]
        · rw [Set.indicator_of_mem hz]
          linarith [(hY_bounds z).2, (hY_bounds (fun c ↦ trunc (z c))).1]
      calc ∫ z, (Y z - Ytilde z) ∂μH
          ≤ ∫ z, Etruncᶜ.indicator (fun _ ↦ (I'.card : ℝ)) z ∂μH :=
            integral_mono (hY_int.sub hYtilde_int)
              ((integrable_const _).indicator hEtrunc_meas.compl) hdom
        _ = (I'.card : ℝ) * μH.real Etruncᶜ := by
            rw [integral_indicator hEtrunc_meas.compl, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ (I'.card : ℝ) * ((n : ℝ) * Real.exp (-(n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hEtrunc_compl (Nat.cast_nonneg _)
    linarith
  -- 3. Bounded differences of `Ytilde` with `σ c = 3 * T`.
  have hbd : ∀ (c₀ : {c : Fin n // pH c}) (z z' : {c : Fin n // pH c} → ℂ),
      (∀ l, l ≠ c₀ → z l = z' l) → |Ytilde z - Ytilde z'| ≤ 3 * (T : ℝ) := by
    intro c₀ z z' hagree
    obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.mem_image.mp c₀.property
    let x : Fin n → ℂ := comb (fun c ↦ trunc (z c))
    let x' : Fin n → ℂ := comb (fun c ↦ trunc (z' c))
    have hx_agree : ∀ c : Fin n, c ≠ c₀.val → x c = x' c := by
      intro c hne
      dsimp only [x, x']
      by_cases hcH : pH c
      · rw [hcomb_mem _ c hcH, hcomb_mem _ c hcH]
        have hne' : (⟨c, hcH⟩ : {c : Fin n // pH c}) ≠ c₀ := fun h ↦ hne (congrArg Subtype.val h)
        rw [hagree ⟨c, hcH⟩ hne']
      · rw [hcomb_notMem _ c hcH, hcomb_notMem _ c hcH]
    have hx_diff : ‖x c₀.val - x' c₀.val‖ ≤ 2 * (n : ℝ) := by
      dsimp only [x, x']
      rw [hcomb_mem _ c₀.val c₀.property, hcomb_mem _ c₀.val c₀.property]
      calc ‖trunc (z c₀) - trunc (z' c₀)‖
          ≤ ‖trunc (z c₀)‖ + ‖trunc (z' c₀)‖ := norm_sub_le _ _
        _ ≤ (n : ℝ) + (n : ℝ) := add_le_add (htrunc_norm _) (htrunc_norm _)
        _ = 2 * (n : ℝ) := by ring
    let Hvy : Finset (Fin N) := I'.filter fun i ↦
      ∃ hc : h i₀ ∈ B i, lam2 ≤ ‖minorPermanent M₀ (n - j) le_rfl ((B i).erase (h i₀))
        (by rw [Finset.card_erase_of_mem hc, hB_card i]; omega)‖
    have hHvy_le : Hvy.card ≤ 2 * T := hdeg i₀ hi₀_mem
    have hterm : ∀ i ∈ I',
        |Yi i (fun c ↦ trunc (z c)) - Yi i (fun c ↦ trunc (z' c))| ≤
          if i ∈ Hvy then (1 : ℝ) else 2 / (n : ℝ) := by
      intro i hi
      split_ifs with hiH
      · rw [abs_le]; constructor <;> linarith [(hYi_bounds i (fun c ↦ trunc (z c))).1,
          (hYi_bounds i (fun c ↦ trunc (z c))).2,
          (hYi_bounds i (fun c ↦ trunc (z' c))).1,
          (hYi_bounds i (fun c ↦ trunc (z' c))).2]
      · by_cases hcB : c₀.val ∈ B i
        · have hnot_heavy : ¬ lam2 ≤ ‖minorPermanent M₀ (n - j) le_rfl ((B i).erase c₀.val)
              (by rw [Finset.card_erase_of_mem hcB, hB_card i]; omega)‖ := by
            intro hh
            apply hiH
            refine Finset.mem_filter.mpr ⟨hi, hi₀_eq.symm ▸ hcB, ?_⟩
            have hgen : ∀ (c₁ c₂ : Fin n) (heq : c₁ = c₂) (hc₁ : c₁ ∈ B i),
                ‖minorPermanent M₀ (n - j) le_rfl ((B i).erase c₁)
                  (by rw [Finset.card_erase_of_mem hc₁, hB_card i]; omega)‖ =
                ‖minorPermanent M₀ (n - j) le_rfl ((B i).erase c₂)
                  (by rw [Finset.card_erase_of_mem (heq ▸ hc₁), hB_card i]; omega)‖ := by
              rintro c₁ _ rfl _; rfl
            rw [hgen (h i₀) c₀.val hi₀_eq (hi₀_eq.symm ▸ hcB)]
            exact hh
          push Not at hnot_heavy
          have hsub_perm := minorPermanent_appendRow_sub_single M₀ x x' (B i) (hB_card i) hcB
            (fun c _ hcne ↦ hx_agree c hcne)
          have hnorm_diff :
              |‖minorPermanent (appendRow M₀ x) (n - j + 1) le_rfl (B i) (hB_card i)‖ -
                ‖minorPermanent (appendRow M₀ x') (n - j + 1) le_rfl (B i) (hB_card i)‖| ≤
              2 * lam' / (n : ℝ) := by
            calc |‖minorPermanent (appendRow M₀ x) (n - j + 1) le_rfl (B i) (hB_card i)‖ -
                  ‖minorPermanent (appendRow M₀ x') (n - j + 1) le_rfl (B i) (hB_card i)‖|
                ≤ ‖minorPermanent (appendRow M₀ x) (n - j + 1) le_rfl (B i) (hB_card i) -
                    minorPermanent (appendRow M₀ x') (n - j + 1) le_rfl (B i) (hB_card i)‖ :=
                  abs_norm_sub_norm_le _ _
              _ = ‖x c₀.val - x' c₀.val‖ *
                    ‖minorPermanent M₀ (n - j) le_rfl ((B i).erase c₀.val)
                      (by rw [Finset.card_erase_of_mem hcB, hB_card i]; omega)‖ := by
                  rw [hsub_perm, norm_mul]
              _ ≤ (2 * (n : ℝ)) * lam2 :=
                  mul_le_mul hx_diff hnot_heavy.le (norm_nonneg _) (by positivity)
              _ = 2 * lam' / (n : ℝ) := by dsimp only [lam2]; field_simp [hn_pos.ne']
          calc |Yi i (fun c ↦ trunc (z c)) - Yi i (fun c ↦ trunc (z' c))|
              ≤ |‖minorPermanent (appendRow M₀ x) (n - j + 1) le_rfl (B i) (hB_card i)‖ -
                  ‖minorPermanent (appendRow M₀ x') (n - j + 1) le_rfl (B i) (hB_card i)‖| /
                lam' := abs_min_div_sub_min_div_le hlam'
            _ ≤ (2 * lam' / (n : ℝ)) / lam' := div_le_div_of_nonneg_right hnorm_diff hlam'.le
            _ = 2 / (n : ℝ) := by field_simp [hlam'.ne', hn_pos.ne']
        · have heq_perm :
              minorPermanent (appendRow M₀ x) (n - j + 1) le_rfl (B i) (hB_card i) =
              minorPermanent (appendRow M₀ x') (n - j + 1) le_rfl (B i) (hB_card i) :=
            minorPermanent_appendRow_eq_of_eqOn M₀ x x' (B i) (hB_card i)
              fun c hc ↦ hx_agree c (fun h ↦ hcB (h ▸ hc))
          have : Yi i (fun c ↦ trunc (z c)) = Yi i (fun c ↦ trunc (z' c)) := by
            dsimp only [Yi]
            change min (‖minorPermanent (appendRow M₀ x) _ _ _ _‖ / lam') 1 =
              min (‖minorPermanent (appendRow M₀ x') _ _ _ _‖ / lam') 1
            rw [heq_perm]
          rw [this, sub_self, abs_zero]
          positivity
    calc |Ytilde z - Ytilde z'|
        = |∑ i ∈ I', (Yi i (fun c ↦ trunc (z c)) - Yi i (fun c ↦ trunc (z' c)))| := by
          simp only [Ytilde, Y, Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ I', |Yi i (fun c ↦ trunc (z c)) - Yi i (fun c ↦ trunc (z' c))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I', (if i ∈ Hvy then (1 : ℝ) else 2 / (n : ℝ)) := Finset.sum_le_sum hterm
      _ ≤ ∑ i ∈ I', ((if i ∈ Hvy then (1 : ℝ) else 0) + 2 / (n : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ by
            have h2n : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
            split_ifs <;> linarith
      _ = (Hvy.card : ℝ) + (I'.card : ℝ) * (2 / (n : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      _ ≤ 2 * (T : ℝ) + (n : ℝ) * (2 / (n : ℝ)) := by
          have h1 : (Hvy.card : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast hHvy_le
          have h2 : (I'.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hI'_le_n
          have h3 : (I'.card : ℝ) * (2 / (n : ℝ)) ≤ (n : ℝ) * (2 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
          linarith
      _ = 2 * (T : ℝ) + 2 := by field_simp [hn_pos.ne']
      _ ≤ 3 * (T : ℝ) := by
          have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge2
          linarith
  -- 4. Apply `mcdiarmid_inequality` to `Ytilde` with `α = |I'| / 1000`.
  let σ : {c : Fin n // pH c} → ℝ≥0 := fun _ ↦ ⟨3 * (T : ℝ), by positivity⟩
  have hmcd := mcdiarmid_inequality (P := μH) (X := fun c z ↦ z c)
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
    (fun c ↦ (measurable_pi_apply c).aemeasurable)
    Ytilde hYtilde_meas σ (fun c z z' hag ↦ hbd c z z' hag)
    (α := (I'.card : ℝ) / 1000) (by positivity)
  let BadMcd : Set ({c : Fin n // pH c} → ℂ) :=
    {z | (I'.card : ℝ) / 1000 ≤ |Ytilde z - ∫ z', Ytilde z' ∂μH|}
  have hBadMcd_le : μH.real BadMcd ≤
      2 * Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 10)) / 18000000) := by
    refine hmcd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hcard_pH : Fintype.card {c : Fin n // pH c} = I'.card := by
      simpa only [pH, Fintype.card_coe] using hH'_card
    have hsum_sig : ∑ c : {c : Fin n // pH c}, (σ c : ℝ) ^ 2 =
        (I'.card : ℝ) * (3 * (T : ℝ)) ^ 2 := by
      dsimp only [σ]
      rw [Finset.sum_const, Finset.card_univ, hcard_pH, nsmul_eq_mul]
      rfl
    rw [hsum_sig]
    have hI'_pos_r : (0 : ℝ) < (I'.card : ℝ) := by exact_mod_cast hI'_pos
    have hsimp : -2 * ((I'.card : ℝ) / 1000) ^ 2 / ((I'.card : ℝ) * (3 * (T : ℝ)) ^ 2) =
        -((I'.card : ℝ) / (4500000 * (T : ℝ) ^ 2)) := by
      field_simp [hI'_pos_r.ne', hT_pos.ne']; ring
    rw [hsimp, neg_div, neg_le_neg_iff]
    have hTsq_le : (T : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
      calc (T : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 :=
            pow_le_pow_left₀ hT_pos.le hT_le 2
        _ = (n : ℝ) ^ ((1 : ℝ) / 5) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hI'_lb : (n : ℝ) ^ ((1 : ℝ) / 2) / 4 ≤ (I'.card : ℝ) := by linarith
    have hpow_div : (n : ℝ) ^ ((3 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 5) =
        (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    calc (n : ℝ) ^ ((3 : ℝ) / 10) * (4500000 * (T : ℝ) ^ 2)
        ≤ (n : ℝ) ^ ((3 : ℝ) / 10) * (4500000 * (n : ℝ) ^ ((1 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTsq_le (by norm_num))
            (by positivity)
      _ = 4500000 * (n : ℝ) ^ ((1 : ℝ) / 2) := by linarith [hpow_div]
      _ ≤ (I'.card : ℝ) * 18000000 := by linarith
  -- 5. Outside `BadMcd ∪ Etruncᶜ`, `Y z ≥ N / 11` hence `≥ N / 12` heavy `B i`.
  have hbad_sub : {z : {c : Fin n // pH c} → ℂ |
      ¬ N / 12 ≤ (Finset.univ.filter fun i : Fin N ↦
        lam2 ≤ ‖minorPermanent (appendRow M₀ (comb z)) (n - j + 1) le_rfl
          (B i) (hB_card i)‖).card} ⊆ BadMcd ∪ Etruncᶜ := by
    intro z hz
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hz_tr : z ∈ Etrunc := not_not.mp hnot.2
    have hz_mcd : |Ytilde z - ∫ z', Ytilde z' ∂μH| < (I'.card : ℝ) / 1000 := not_le.mp hnot.1
    have hYz_ge : (N : ℝ) / 11 ≤ Y z := by
      have h1 : (∫ z', Ytilde z' ∂μH) - (I'.card : ℝ) / 1000 < Ytilde z := by
        linarith [(abs_lt.mp hz_mcd).1]
      rw [hYtilde_eq_on z hz_tr] at h1
      have hexp_b := four_div_eleven_add_le_exp_neg_one (by omega : 13 ≤ n)
      have htr_b := nat_mul_exp_neg_sq_le (by omega : 1 ≤ n)
      have hcoef : (4 : ℝ) / 11 ≤
          Real.exp (-1) - (n : ℝ) * Real.exp (-(n : ℝ) ^ 2) - 1 / 1000 := by linarith
      calc (N : ℝ) / 11 = (4 : ℝ) / 11 * ((N : ℝ) / 4) := by ring
        _ ≤ (4 : ℝ) / 11 * (I'.card : ℝ) := mul_le_mul_of_nonneg_left hI'_ge (by norm_num)
        _ ≤ (I'.card : ℝ) *
              (Real.exp (-1) - (n : ℝ) * Real.exp (-(n : ℝ) ^ 2) - 1 / 1000) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) I'.card]
        _ ≤ Y z := by linarith
    let Sheavy : Finset (Fin N) := I'.filter fun i ↦
      lam2 ≤ ‖minorPermanent (appendRow M₀ (comb z)) (n - j + 1) le_rfl (B i) (hB_card i)‖
    have hYz_le : Y z ≤ (Sheavy.card : ℝ) + (N : ℝ) / (n : ℝ) ^ 2 := by
      have hterm_le : ∀ i ∈ I',
          Yi i z ≤ (if i ∈ Sheavy then (1 : ℝ) else 1 / (n : ℝ) ^ 2) := by
        intro i hi
        split_ifs with hiS
        · exact (hYi_bounds i z).2
        · have hlt : ‖minorPermanent (appendRow M₀ (comb z)) (n - j + 1) le_rfl
              (B i) (hB_card i)‖ < lam2 := by
            by_contra hge; push Not at hge; exact hiS (Finset.mem_filter.mpr ⟨hi, hge⟩)
          have hdiv_le : ‖minorPermanent (appendRow M₀ (comb z)) (n - j + 1) le_rfl
              (B i) (hB_card i)‖ / lam' ≤ 1 / (n : ℝ) ^ 2 := by
            rw [div_le_div_iff₀ hlam' (sq_pos_of_pos hn_pos), one_mul]
            have := (le_div_iff₀ (sq_pos_of_pos hn_pos)).mp hlt.le
            linarith
          exact (min_le_left _ _).trans hdiv_le
      calc Y z ≤ ∑ i ∈ I', (if i ∈ Sheavy then (1 : ℝ) else 1 / (n : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm_le
        _ ≤ ∑ i ∈ I', ((if i ∈ Sheavy then (1 : ℝ) else 0) + 1 / (n : ℝ) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by
              have hsq : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
              split_ifs <;> linarith
        _ = (Sheavy.card : ℝ) + (I'.card : ℝ) / (n : ℝ) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div]
            congr 1
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
        _ ≤ (Sheavy.card : ℝ) + (N : ℝ) / (n : ℝ) ^ 2 := by
            have : (I'.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hI'_le_N
            linarith [div_le_div_of_nonneg_right this (sq_nonneg (n : ℝ))]
    have hN_12_le : ((N / 12 : ℕ) : ℝ) ≤ (Sheavy.card : ℝ) := by
      have hdiv12 : ((N / 12 : ℕ) : ℝ) ≤ (N : ℝ) / 12 := by
        have : (N / 12) * 12 ≤ N := Nat.div_mul_le_self N 12
        have h2 : ((N / 12 : ℕ) : ℝ) * 12 ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      have hn144 : (144 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 12 ≤ n)
        nlinarith
      have hdiv_sq : (N : ℝ) / (n : ℝ) ^ 2 ≤ (N : ℝ) / 144 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by norm_num) hn144
      linarith
    have hSheavy_le : Sheavy.card ≤ (Finset.univ.filter fun i : Fin N ↦
        lam2 ≤ ‖minorPermanent (appendRow M₀ (comb z)) (n - j + 1) le_rfl
          (B i) (hB_card i)‖).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    exact hz ((by exact_mod_cast hN_12_le : N / 12 ≤ Sheavy.card).trans hSheavy_le)
  calc μH.real {z | ¬ N / 12 ≤ (Finset.univ.filter fun i : Fin N ↦
        lam2 ≤ ‖minorPermanent (appendRow M₀ (comb z)) (n - j + 1) le_rfl
          (B i) (hB_card i)‖).card}
      ≤ μH.real (BadMcd ∪ Etruncᶜ) := measureReal_mono hbad_sub (measure_ne_top _ _)
    _ ≤ μH.real BadMcd + μH.real Etruncᶜ := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 10)) / 18000000) +
          (n : ℝ) * Real.exp (-(n : ℝ) ^ 2) := add_le_add hBadMcd_le hEtrunc_compl

/-- Row-conditioned endgame iteration (`lemma:iteration`, `main.tex:880-958`):
for fixed `M₀ ∈ F_{j, N, λ'}` with `1 < j < n`, `n ≥ 1024`, `N ≥ n^{1/2}`, and `λ' > 0`,
exposing row `n - j + 1` yields `F_{j - 1, N / 12, λ' / n²}` with failure probability at most
`6 / ⌊n^{1/10}⌋ + 2 exp(-n^{3/10} / 18000000) + n exp(-n²)`. -/
theorem endgame_iteration_row {n j N : ℕ} (hn : 1024 ≤ n) (hj1 : 1 < j) (hjn : j < n)
    (hN_lb : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ)) {lam' : ℝ} (hlam' : 0 < lam')
    {M₀ : Matrix (Fin (n - j)) (Fin n) ℂ} (hM₀ : M₀ ∈ eventFPrefix n j N lam') :
    let T : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))
    1 - (6 / (T : ℝ) + 2 * Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 10)) / 18000000) +
        (n : ℝ) * Real.exp (-(n : ℝ) ^ 2)) ≤
      (rowVector n).real
        {x | appendRow M₀ x ∈
          (fun M₁ : Matrix (Fin (n - j + 1)) (Fin n) ℂ ↦
            Matrix.of fun i c ↦ M₁ ⟨i.val, by omega⟩ c) ⁻¹'
          eventFPrefix n (j - 1) (N / 12) (lam' / (n : ℝ) ^ 2)} := by
  classical
  intro T
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hT_ge2 : 2 ≤ T := by
    have hpow2 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
      have h1024 : (2 : ℝ) ^ (10 : ℝ) ≤ (n : ℝ) := by norm_num; exact hn
      calc (2 : ℝ) = ((2 : ℝ) ^ (10 : ℝ)) ^ ((1 : ℝ) / 10) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) h1024 (by norm_num)
    exact Nat.le_floor hpow2
  have hT_le : (T : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := Nat.floor_le (by positivity)
  have hN_pos : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hn1 (by norm_num)
    exact_mod_cast h1.trans hN_lb
  rw [mem_eventFPrefix_iff] at hM₀
  rcases hM₀ with ⟨A, hA_card, hA_heavy, hA_disj⟩
  have hN_le_n : N ≤ n := by
    have hcard_bi : (Finset.univ.biUnion fun i : Fin N ↦ (A i)ᶜ).card =
        ∑ i : Fin N, (A i)ᶜ.card :=
      Finset.card_biUnion fun i₁ _ i₂ _ hne ↦ hA_disj hne
    have hAc : ∀ i : Fin N, (A i)ᶜ.card = j := fun i ↦ by
      rw [Finset.card_compl, Fintype.card_fin, hA_card i]; omega
    simp_rw [hAc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hcard_bi
    have hle : N * j ≤ n := by
      rw [← hcard_bi]
      exact (Finset.card_le_univ _).trans (by simp)
    nlinarith
  have hAc_nonempty : ∀ i : Fin N, (A i)ᶜ.Nonempty := fun i ↦ by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, hA_card i]; omega
  let h : Fin N → Fin n := fun i ↦ (A i)ᶜ.min' (hAc_nonempty i)
  have hh_mem_compl : ∀ i, h i ∈ (A i)ᶜ := fun i ↦ Finset.min'_mem _ (hAc_nonempty i)
  have hh_notMem : ∀ i, h i ∉ A i := fun i ↦ Finset.mem_compl.mp (hh_mem_compl i)
  have hh_inj : Function.Injective h := by
    intro i₁ i₂ heq
    by_contra hne
    exact Finset.disjoint_left.mp (hA_disj hne) (hh_mem_compl i₁) (heq ▸ hh_mem_compl i₂)
  let B : Fin N → Finset (Fin n) := fun i ↦ insert (h i) (A i)
  have hB_card : ∀ i, (B i).card = n - j + 1 := fun i ↦ by
    rw [Finset.card_insert_of_notMem (hh_notMem i), hA_card i]
  have hB_disj : Pairwise fun i₁ i₂ ↦ Disjoint (B i₁)ᶜ (B i₂)ᶜ := fun i₁ i₂ hne ↦
    (hA_disj hne).mono (Finset.compl_subset_compl.mpr (Finset.subset_insert _ _))
      (Finset.compl_subset_compl.mpr (Finset.subset_insert _ _))
  have hsub_eq : n - j + 1 = n - (j - 1) := by omega
  let lam2 : ℝ := lam' / (n : ℝ) ^ 2
  have hlam2_pos : 0 < lam2 := by positivity
  have hmem_target : ∀ x : Fin n → ℂ,
      N / 12 ≤ (Finset.univ.filter fun i : Fin N ↦
        lam2 ≤ ‖minorPermanent (appendRow M₀ x) (n - j + 1) le_rfl (B i) (hB_card i)‖).card →
      appendRow M₀ x ∈
        (fun M₁ : Matrix (Fin (n - j + 1)) (Fin n) ℂ ↦
          Matrix.of fun i c ↦ M₁ ⟨i.val, by omega⟩ c) ⁻¹'
        eventFPrefix n (j - 1) (N / 12) lam2 := by
    intro x hcnt
    simp only [Set.mem_preimage, mem_eventFPrefix_iff]
    let Sgood := Finset.univ.filter fun i : Fin N ↦
      lam2 ≤ ‖minorPermanent (appendRow M₀ x) (n - j + 1) le_rfl (B i) (hB_card i)‖
    let pick : Fin (N / 12) → Fin N := fun t ↦
      (Sgood.equivFin.symm ⟨t.val, lt_of_lt_of_le t.isLt hcnt⟩).val
    have hpick_inj : Function.Injective pick := fun t₁ t₂ heq ↦ by
      have h1 := Sgood.equivFin.symm.injective (Subtype.ext heq)
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    refine ⟨fun t ↦ B (pick t), fun t ↦ hsub_eq ▸ hB_card (pick t), fun t ↦ ?_,
      fun t₁ t₂ hne ↦ hB_disj (fun heq ↦ hne (hpick_inj heq))⟩
    have hheavy_t : lam2 ≤ ‖minorPermanent (appendRow M₀ x) (n - j + 1) le_rfl
        (B (pick t)) (hB_card (pick t))‖ :=
      (Finset.mem_filter.mp
        (Sgood.equivFin.symm ⟨t.val, lt_of_lt_of_le t.isLt hcnt⟩).property).2
    have hperm_eq : minorPermanent
        (Matrix.of fun i c ↦ appendRow M₀ x ⟨i.val, by omega⟩ c) (n - (j - 1)) le_rfl
        (B (pick t)) (hsub_eq ▸ hB_card (pick t)) =
        minorPermanent (appendRow M₀ x) (n - j + 1) le_rfl (B (pick t)) (hB_card (pick t)) := by
      have hgen : ∀ (a b : ℕ) (hab : a = b) (M₁ : Matrix (Fin a) (Fin n) ℂ)
          (S : Finset (Fin n)) (ha : S.card = a),
          minorPermanent (Matrix.of fun (i : Fin b) c ↦ M₁ ⟨i.val, hab ▸ i.isLt⟩ c) b le_rfl S
            (hab ▸ ha) = minorPermanent M₁ a le_rfl S ha := by
        rintro a _ rfl M₁ S ha; rfl
      exact hgen (n - j + 1) (n - (j - 1)) hsub_eq (appendRow M₀ x) _ _
    rw [hperm_eq]
    exact hheavy_t
  let parentCount : Fin N → ℕ := fun i ↦
    ((B i).attach.filter fun c ↦
      lam2 ≤ ‖minorPermanent M₀ (n - j) le_rfl ((B i).erase c.val)
        (by rw [Finset.card_erase_of_mem c.property, hB_card i]; simp)‖).card
  let GoodIdx : Finset (Fin N) := Finset.univ.filter fun i ↦ T ≤ parentCount i
  let BadIdx : Finset (Fin N) := Finset.univ.filter fun i ↦ parentCount i < T
  have hpart_card : GoodIdx.card + BadIdx.card = N := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun i ↦ T ≤ parentCount i)
    simpa only [GoodIdx, BadIdx, not_le, Finset.card_univ, Fintype.card_fin] using h1
  by_cases hcase : (N : ℝ) / 2 ≤ (GoodIdx.card : ℝ)
  · -- CASE 1: At least half of the `B i` are good.
    have hG_pos : 1 ≤ GoodIdx.card := by
      have : (1 : ℝ) / 2 ≤ (GoodIdx.card : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
        linarith
      by_contra h0
      have hcz : GoodIdx.card = 0 := by omega
      simp only [hcz, Nat.cast_zero] at this
      linarith
    let m : ℕ := GoodIdx.card
    let idxG : Fin m → Fin N := fun t ↦ (GoodIdx.equivFin.symm t).val
    let E : Fin m → Set (Fin n → ℂ) := fun t ↦
      {x | lam2 ≤ ‖minorPermanent (appendRow M₀ x) (n - j + 1) le_rfl
        (B (idxG t)) (hB_card (idxG t))‖}
    have hE_meas : ∀ t, MeasurableSet (E t) := fun t ↦
      measurableSet_le measurable_const
        (continuous_norm.measurable.comp
          ((measurable_minorPermanent (n - j + 1) le_rfl (B (idxG t)) (hB_card (idxG t))).comp
            (measurable_appendRow.comp (measurable_const.prodMk measurable_id))))
    have hE_prob : ∀ t, 1 - 1 / (T : ℝ) ≤ (rowVector n).real (E t) := by
      intro t
      let i := idxG t
      have hiG : T ≤ parentCount i := (Finset.mem_filter.mp (GoodIdx.equivFin.symm t).property).2
      let v : Fin n → ℂ := fun c ↦
        if hc : c ∈ B i then
          minorPermanent M₀ (n - j) le_rfl ((B i).erase c)
            (by rw [Finset.card_erase_of_mem hc, hB_card i]; simp)
        else 0
      have hdot : ∀ x : Fin n → ℂ,
          ∑ c : Fin n, x c * v c =
            minorPermanent (appendRow M₀ x) (n - j + 1) le_rfl (B i) (hB_card i) := by
        intro x
        rw [minorPermanent_cofactor le_rfl (appendRow M₀ x) (B i) (hB_card i)]
        have hsum_sub : ∑ c : Fin n, x c * v c = ∑ c ∈ B i, x c * v c := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hcB ↦ ?_
          simp [v, hcB]
        rw [hsum_sub, ← Finset.sum_attach (B i)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hrow : appendRow M₀ x ⟨n - j, Nat.lt_succ_self (n - j)⟩ y.val = x y.val :=
          appendRow_last M₀ x y.val
        have hmp : minorPermanent (appendRow M₀ x) (n - j) (Nat.le_succ (n - j))
            ((B i).erase y.val) (by rw [Finset.card_erase_of_mem y.property, hB_card i]; simp) =
            minorPermanent M₀ (n - j) le_rfl ((B i).erase y.val)
              (by rw [Finset.card_erase_of_mem y.property, hB_card i]; simp) := by
          simpa only [prefixMatrix_appendRow] using
            (minorPermanent_prefixMatrix (hk := le_rfl) (hk' := Nat.le_succ (n - j))
              (appendRow M₀ x) ((B i).erase y.val) _).symm
        simp only [v, dite_eq_left y.property, hrow, hmp]
      have hv_card : T ≤ (Finset.univ.filter fun c : Fin n ↦ lam2 ≤ ‖v c‖).card := by
        refine hiG.trans ?_
        refine Finset.card_le_card_of_injOn (fun c ↦ c.val) (fun c hc ↦ ?_)
          (fun c₁ _ c₂ _ heq ↦ Subtype.ext heq)
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        simpa only [v, dite_eq_left c.property] using hc.2
      have hlo := gaussian_littlewood_offord (by omega : 1 ≤ T) hlam2_pos v hv_card
        (r := 1) zero_lt_one
      simp only [one_pow, one_mul] at hlo
      have hcompl_sub : (E t)ᶜ ⊆ {x : Fin n → ℂ | ‖∑ c : Fin n, x c * v c‖ ≤ lam2} := by
        intro x hx
        simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
        rw [Set.mem_ofPred_eq, hdot x]
        exact hx.le
      have hcompl_le : (rowVector n).real (E t)ᶜ ≤ 1 / (T : ℝ) :=
        (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans hlo
      rw [measureReal_compl (hE_meas t), probReal_univ] at hcompl_le
      linarith
    have hfm := first_moment_lemma_card (μ := rowVector n) hG_pos hE_meas
      (by norm_num : (0 : ℝ) < 1 / 6) hE_prob
    have hdiv : (1 / (T : ℝ)) / (1 / 6 : ℝ) = 6 / (T : ℝ) := by ring
    rw [hdiv] at hfm
    have hle_rhs :
        1 - (6 / (T : ℝ) + 2 * Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 10)) / 18000000) +
          (n : ℝ) * Real.exp (-(n : ℝ) ^ 2)) ≤ 1 - 6 / (T : ℝ) := by
      have : 0 ≤ 2 * Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 10)) / 18000000) +
          (n : ℝ) * Real.exp (-(n : ℝ) ^ 2) := by positivity
      linarith
    refine hle_rhs.trans (hfm.trans (measureReal_mono (fun x hx ↦ ?_) (measure_ne_top _ _)))
    apply hmem_target x
    simp only [Set.mem_ofPred_eq] at hx
    have hsplit : (Finset.univ.filter fun t : Fin m ↦ x ∈ E t).card +
        (Finset.univ.filter fun t : Fin m ↦ x ∉ E t).card = m := by
      simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun t ↦ x ∈ E t)
    have hcast : ((Finset.univ.filter fun t : Fin m ↦ x ∈ E t).card : ℝ) +
        ((Finset.univ.filter fun t : Fin m ↦ x ∉ E t).card : ℝ) = (m : ℝ) := by
      exact_mod_cast hsplit
    have hge_m : (5 / 6 : ℝ) * (m : ℝ) ≤
        ((Finset.univ.filter fun t : Fin m ↦ x ∈ E t).card : ℝ) := by linarith
    have hdiv12 : ((N / 12 : ℕ) : ℝ) ≤ (N : ℝ) / 12 := by
      have : (N / 12) * 12 ≤ N := Nat.div_mul_le_self N 12
      have h2 : ((N / 12 : ℕ) : ℝ) * 12 ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    have hcard_le : (Finset.univ.filter fun t : Fin m ↦ x ∈ E t).card ≤
        (Finset.univ.filter fun i : Fin N ↦
          lam2 ≤ ‖minorPermanent (appendRow M₀ x) (n - j + 1) le_rfl (B i) (hB_card i)‖).card := by
      refine Finset.card_le_card_of_injOn idxG (fun t ht ↦ ?_) (fun t₁ _ t₂ _ heq ↦ by
        exact GoodIdx.equivFin.symm.injective (Subtype.ext heq))
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht
    have hfin_ge : ((N / 12 : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun t : Fin m ↦ x ∈ E t).card : ℝ) := by
      have hm_ge : (N : ℝ) / 2 ≤ (m : ℝ) := hcase
      linarith
    exact (by exact_mod_cast hfin_ge : N / 12 ≤ _).trans hcard_le
  · -- CASE 2: At least half of the `B i` are bad.
    push Not at hcase
    have hBad_ge : (N : ℝ) / 2 ≤ (BadIdx.card : ℝ) := by
      have hsum : (GoodIdx.card : ℝ) + (BadIdx.card : ℝ) = (N : ℝ) := by exact_mod_cast hpart_card
      linarith
    let edgePred : Fin N → Fin N → Prop := fun i i₀ ↦
      ∃ hc : h i₀ ∈ B i, lam2 ≤ ‖minorPermanent M₀ (n - j) le_rfl ((B i).erase (h i₀))
        (by rw [Finset.card_erase_of_mem hc, hB_card i]; omega)‖
    let deg : Fin N → ℕ := fun i₀ ↦ (BadIdx.filter fun i ↦ edgePred i i₀).card
    have hsum_deg : ∑ i₀ ∈ BadIdx, deg i₀ ≤ BadIdx.card * T := by
      have hswap : ∑ i₀ ∈ BadIdx, deg i₀ =
          ∑ i ∈ BadIdx, (BadIdx.filter fun i₀ ↦ edgePred i i₀).card := by
        simp_rw [deg, Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      calc ∑ i ∈ BadIdx, (BadIdx.filter fun i₀ ↦ edgePred i i₀).card
          ≤ ∑ i ∈ BadIdx, parentCount i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine Finset.card_le_card_of_injOn
              (fun i₀ ↦ if hc : h i₀ ∈ B i then ⟨h i₀, hc⟩
                else ⟨h i, Finset.mem_insert_self _ _⟩)
              (fun i₀ hi₀ ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
            · simp only [Finset.mem_coe, Finset.mem_filter] at hi₀
              rcases hi₀.2 with ⟨hc, hheavy⟩
              simp only [dite_eq_left hc, Finset.mem_coe, Finset.mem_filter, Finset.mem_attach,
                true_and]
              exact hheavy
            · simp only [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
              rcases hi₁.2 with ⟨hc₁, _⟩
              rcases hi₂.2 with ⟨hc₂, _⟩
              simp only [dite_eq_left hc₁, dite_eq_left hc₂] at heq
              exact hh_inj (congrArg Subtype.val heq)
        _ ≤ ∑ _ ∈ BadIdx, T := Finset.sum_le_sum fun i hi ↦ le_of_lt (Finset.mem_filter.mp hi).2
        _ = BadIdx.card * T := by rw [Finset.sum_const, smul_eq_mul]
    let I' : Finset (Fin N) := BadIdx.filter fun i₀ ↦ deg i₀ ≤ 2 * T
    have hI'_ge : (N : ℝ) / 4 ≤ (I'.card : ℝ) := by
      have hcomp_sum : (BadIdx \ I').card * (2 * T) ≤ ∑ i₀ ∈ BadIdx, deg i₀ := by
        calc (BadIdx \ I').card * (2 * T)
            = ∑ _ ∈ BadIdx \ I', 2 * T := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i₀ ∈ BadIdx \ I', deg i₀ := Finset.sum_le_sum fun i₀ hi₀ ↦ by
              have hmem := Finset.mem_sdiff.mp hi₀
              have hnot : ¬ deg i₀ ≤ 2 * T := fun hle ↦
                hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hle⟩)
              omega
          _ ≤ ∑ i₀ ∈ BadIdx, deg i₀ := Finset.sum_le_sum_of_subset Finset.sdiff_subset
      have hcard_sdiff : (BadIdx \ I').card = BadIdx.card - I'.card :=
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
      have hI'_le : I'.card ≤ BadIdx.card := Finset.card_filter_le _ _
      have h2 : (BadIdx.card - I'.card) * (2 * T) ≤ BadIdx.card * T :=
        hcard_sdiff ▸ hcomp_sum.trans hsum_deg
      have h2r : ((BadIdx.card : ℝ) - (I'.card : ℝ)) * (2 * (T : ℝ)) ≤
          (BadIdx.card : ℝ) * (T : ℝ) := by
        have hsub_cast : ((BadIdx.card - I'.card : ℕ) : ℝ) = (BadIdx.card : ℝ) - (I'.card : ℝ) :=
          Nat.cast_sub hI'_le
        rw [← hsub_cast]; exact_mod_cast h2
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
      nlinarith
    have hI'_pos : 1 ≤ I'.card := by
      have : (1 : ℝ) / 4 ≤ (I'.card : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
        linarith
      by_contra h0
      have hcz : I'.card = 0 := by omega
      simp only [hcz, Nat.cast_zero] at this
      linarith
    have hI'_le_N : I'.card ≤ N := (Finset.card_le_univ I').trans (by simp)
    have hdeg_I' : ∀ i₀ ∈ I', (I'.filter fun i ↦ ∃ hc : h i₀ ∈ insert (h i) (A i),
        lam' / (n : ℝ) ^ 2 ≤ ‖minorPermanent M₀ (n - j) le_rfl ((insert (h i) (A i)).erase (h i₀))
          (by rw [Finset.card_erase_of_mem hc, Finset.card_insert_of_notMem (hh_notMem i),
            hA_card i]; omega)‖).card ≤ 2 * T := fun i₀ hi₀ ↦
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
        (Finset.mem_filter.mp hi₀).2
    let H' : Finset (Fin n) := I'.image h
    let pH : Fin n → Prop := fun c ↦ c ∈ H'
    let μH : Measure ({c : Fin n // pH c} → ℂ) := Measure.pi fun _ ↦ properComplexGaussianScalar
    let μHc : Measure ({c : Fin n // ¬ pH c} → ℂ) := Measure.pi fun _ ↦ properComplexGaussianScalar
    let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℂ) pH
    have hmp_split : MeasurePreserving eSplit (rowVector n) (μH.prod μHc) := by
      have h1 := measurePreserving_piEquivPiSubtypeProd
        (μ := fun _ : Fin n ↦ properComplexGaussianScalar) pH
      simpa only [rowVector_eq, μH, μHc, eSplit,
        measure_pi_fintype_congr (fun _ : {c : Fin n // pH c} ↦ properComplexGaussianScalar)
          (Subtype.fintype pH) inferInstance,
        measure_pi_fintype_congr (fun _ : {c : Fin n // ¬ pH c} ↦ properComplexGaussianScalar)
          (Subtype.fintype fun c ↦ ¬ pH c) inferInstance] using h1
    let GoodRow : Set (Fin n → ℂ) :=
      {x | N / 12 ≤ (Finset.univ.filter fun i : Fin N ↦
        lam2 ≤ ‖minorPermanent (appendRow M₀ x) (n - j + 1) le_rfl (B i) (hB_card i)‖).card}
    have hGoodRow_meas : MeasurableSet GoodRow := by
      have hcnt_meas : Measurable (fun x : Fin n → ℂ ↦
          ∑ i : Fin N,
            ({x' : Fin n → ℂ |
              lam2 ≤ ‖minorPermanent (appendRow M₀ x') (n - j + 1) le_rfl
                (B i) (hB_card i)‖}).indicator (fun _ ↦ (1 : ℕ)) x) :=
        Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator
          (measurableSet_le measurable_const
            (continuous_norm.measurable.comp
              ((measurable_minorPermanent (n - j + 1) le_rfl (B i) (hB_card i)).comp
                (measurable_appendRow.comp (measurable_const.prodMk measurable_id)))))
      have heq : GoodRow = {x | N / 12 ≤
          ∑ i : Fin N,
            ({x' : Fin n → ℂ |
              lam2 ≤ ‖minorPermanent (appendRow M₀ x') (n - j + 1) le_rfl
                (B i) (hB_card i)‖}).indicator (fun _ ↦ (1 : ℕ)) x} := by
        ext x
        simp only [GoodRow, Set.mem_ofPred_eq, Set.indicator_apply, Finset.sum_boole, Nat.cast_id]
      rw [heq]
      exact measurableSet_le measurable_const hcnt_meas
    let err2 : ℝ := 2 * Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 10)) / 18000000) +
        (n : ℝ) * Real.exp (-(n : ℝ) ^ 2)
    have hfail_total : (rowVector n).real GoodRowᶜ ≤ err2 := by
      have hS_meas : MeasurableSet (eSplit.symm ⁻¹' GoodRowᶜ) :=
        hGoodRow_meas.compl.preimage eSplit.symm.measurable
      have hswap := MeasureTheory.Measure.measurePreserving_swap (μ := μHc) (ν := μH)
      have heq_m : rowVector n GoodRowᶜ =
          (μHc.prod μH) (Prod.swap ⁻¹' (eSplit.symm ⁻¹' GoodRowᶜ)) := by
        rw [hswap.measure_preimage hS_meas.nullMeasurableSet,
          ← hmp_split.measure_preimage hS_meas.nullMeasurableSet]
        congr 1; ext x; simp [eSplit]
      have hprod_le : (μHc.prod μH) (Prod.swap ⁻¹' (eSplit.symm ⁻¹' GoodRowᶜ)) ≤
          ENNReal.ofReal err2 := by
        rw [Measure.prod_apply (hS_meas.preimage measurable_swap)]
        have hc : ENNReal.ofReal err2 =
            ∫⁻ _ : {c : Fin n // ¬ pH c} → ℂ, ENNReal.ofReal err2 ∂μHc := by simp
        rw [hc]
        refine lintegral_mono fun y ↦ ?_
        have hf := endgame_iteration_case2_fiber hn hT_ge2 hT_le hN_lb hN_le_n hlam' M₀ A hA_card
          hA_heavy h hh_notMem hh_inj I' hI'_ge hI'_pos hI'_le_N hdeg_I' y
        dsimp only at hf
        rw [measureReal_def] at hf
        calc μH (Prod.mk y ⁻¹' (Prod.swap ⁻¹' (eSplit.symm ⁻¹' GoodRowᶜ)))
            = ENNReal.ofReal (μH {z | eSplit.symm (z, y) ∉ GoodRow}).toReal :=
              (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          _ ≤ ENNReal.ofReal err2 := ENNReal.ofReal_le_ofReal hf
      rw [measureReal_def, heq_m]
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at htr
    rw [measureReal_compl hGoodRow_meas, probReal_univ] at hfail_total
    have hle_rhs : 1 - (6 / (T : ℝ) +
        2 * Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 10)) / 18000000) +
        (n : ℝ) * Real.exp (-(n : ℝ) ^ 2)) ≤ (rowVector n).real GoodRow := by
      dsimp only [err2] at hfail_total
      have : 0 ≤ 6 / (T : ℝ) := by positivity
      linarith
    refine hle_rhs.trans (measureReal_mono (fun x hx ↦ ?_) (measure_ne_top _ _))
    exact hmem_target x hx

/-- Elementary threshold: for all sufficiently large `n`, the explicit iteration error bound is at
most `n^{-cEndgameIter}` (`n^{-1/20}`). -/
theorem exists_endgame_iter_threshold :
    ∃ N₀ : ℕ, 1024 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      6 / (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10)) : ℝ) +
        2 * Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 10)) / 18000000) +
        (n : ℝ) * Real.exp (-(n : ℝ) ^ 2) ≤ (n : ℝ) ^ (-cEndgameIter) := by
  -- Use `Filter.Tendsto` for `n^{1/20} → ∞` and `n^{1/4} → ∞`.
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 20)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 4)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (h1.eventually_ge_atTop 36)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (h2.eventually_ge_atTop 108000000)
  refine ⟨max 1024 (max N₁ N₂), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1024 : 1024 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow_neg_pos : 0 < (n : ℝ) ^ (-cEndgameIter) := Real.rpow_pos_of_pos hn_pos _
  -- Term 1: `6 / ⌊n^{1/10}⌋ ≤ (1 / 3) * n^{-1/20}`.
  have ht1 : 6 / (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10)) : ℝ) ≤
      (1 / 3) * (n : ℝ) ^ (-cEndgameIter) := by
    have hT_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
      have h1024 : (2 : ℝ) ^ (10 : ℝ) ≤ (n : ℝ) := by norm_num; exact hn1024
      calc (2 : ℝ) = ((2 : ℝ) ^ (10 : ℝ)) ^ ((1 : ℝ) / 10) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) h1024 (by norm_num)
    have hT_lb : (n : ℝ) ^ ((1 : ℝ) / 10) / 2 ≤ (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10)) : ℝ) := by
      have := Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / 10))
      linarith
    have hT_pos : 0 < (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10)) : ℝ) := by linarith
    calc 6 / (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10)) : ℝ)
        ≤ 6 / ((n : ℝ) ^ ((1 : ℝ) / 10) / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hT_lb
      _ = 12 / (n : ℝ) ^ ((1 : ℝ) / 10) := by ring
      _ ≤ (1 / 3) * (n : ℝ) ^ (-cEndgameIter) := by
          rw [cEndgameIter, Real.rpow_neg hn_pos.le, div_le_iff₀ (by positivity)]
          have hmul : (n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 20) =
              (n : ℝ) ^ ((1 : ℝ) / 10) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have hinv : ((n : ℝ) ^ ((1 : ℝ) / 20))⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 10) =
              (n : ℝ) ^ ((1 : ℝ) / 20) := by
            rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne', one_mul]
          have h36 := hN₁ n hn1
          nlinarith [hinv]
  -- Term 2: `2 * exp(-n^{3/10} / 18000000) ≤ (1 / 3) * n^{-1/20}` via `exp x ≥ x`.
  have ht2 : 2 * Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 10)) / 18000000) ≤
      (1 / 3) * (n : ℝ) ^ (-cEndgameIter) := by
    have hx_pos : 0 < (n : ℝ) ^ ((3 : ℝ) / 10) / 18000000 := by positivity
    have hexp : (n : ℝ) ^ ((3 : ℝ) / 10) / 18000000 ≤
        Real.exp ((n : ℝ) ^ ((3 : ℝ) / 10) / 18000000) := by
      linarith [Real.add_one_le_exp ((n : ℝ) ^ ((3 : ℝ) / 10) / 18000000)]
    have hinv : Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 10)) / 18000000) ≤
        18000000 / (n : ℝ) ^ ((3 : ℝ) / 10) := by
      rw [neg_div, Real.exp_neg]
      calc (Real.exp ((n : ℝ) ^ ((3 : ℝ) / 10) / 18000000))⁻¹
          ≤ ((n : ℝ) ^ ((3 : ℝ) / 10) / 18000000)⁻¹ := inv_anti₀ hx_pos hexp
        _ = 18000000 / (n : ℝ) ^ ((3 : ℝ) / 10) := by rw [inv_div]
    calc 2 * Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 10)) / 18000000)
        ≤ 2 * (18000000 / (n : ℝ) ^ ((3 : ℝ) / 10)) :=
          mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 36000000 / (n : ℝ) ^ ((3 : ℝ) / 10) := by ring
      _ ≤ (1 / 3) * (n : ℝ) ^ (-cEndgameIter) := by
          rw [cEndgameIter, Real.rpow_neg hn_pos.le, div_le_iff₀ (by positivity)]
          have hmul : (n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 4) =
              (n : ℝ) ^ ((3 : ℝ) / 10) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have hinv2 : ((n : ℝ) ^ ((1 : ℝ) / 20))⁻¹ * (n : ℝ) ^ ((3 : ℝ) / 10) =
              (n : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne', one_mul]
          have hbig := hN₂ n hn2
          nlinarith [hinv2]
  -- Term 3: `n * exp(-n²) ≤ 2 / n³ ≤ (1 / 3) * n^{-1/20}`.
  have ht3 : (n : ℝ) * Real.exp (-(n : ℝ) ^ 2) ≤ (1 / 3) * (n : ℝ) ^ (-cEndgameIter) := by
    refine (nat_mul_exp_neg_sq_le (by omega : 1 ≤ n)).trans ?_
    have hn_ge6 : (6 : ℝ) ≤ (n : ℝ) ^ ((59 : ℝ) / 20) := by
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hge1024 : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1024
      have hle : (n : ℝ) ≤ (n : ℝ) ^ ((59 : ℝ) / 20) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num : (1 : ℝ) ≤ 59 / 20)
      linarith
    rw [cEndgameIter, Real.rpow_neg hn_pos.le, div_le_iff₀ (by positivity)]
    have hmul : (n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((59 : ℝ) / 20) = (n : ℝ) ^ 3 := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hinv3 : ((n : ℝ) ^ ((1 : ℝ) / 20))⁻¹ * (n : ℝ) ^ 3 = (n : ℝ) ^ ((59 : ℝ) / 20) := by
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne', one_mul]
    nlinarith [hinv3]
  linarith

/-- Joint-event form of Lemma `iteration` (`main.tex:880-887`):
for `n ≥ N₀`, `1 < j < n`, `N ≥ n^{1/2}`, `λ' > 0`,
`(1 - n^{-cEndgameIter}) Pr(F_{j, N, λ'}) ≤ Pr(F_{j, N, λ'} ∩ F_{j - 1, N / 12, λ' / n²})`. -/
theorem endgame_iteration_inter :
    ∃ N₀ : ℕ, 1024 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∀ j N : ℕ, 1 < j → j < n → (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) →
        ∀ lam' : ℝ, 0 < lam' →
          (1 - (n : ℝ) ^ (-cEndgameIter)) * (ginibreComplex n n).real (eventF n j N lam') ≤
            (ginibreComplex n n).real
              (eventF n j N lam' ∩ eventF n (j - 1) (N / 12) (lam' / (n : ℝ) ^ 2)) := by
  obtain ⟨N₀, hN₀_1024, hN₀⟩ := exists_endgame_iter_threshold
  refine ⟨N₀, hN₀_1024, fun n hn j N hj1 hjn hN_lb lam' hlam' ↦ ?_⟩
  have h1024 : 1024 ≤ n := le_trans hN₀_1024 hn
  have herr := hN₀ n hn
  by_cases hp : 0 ≤ 1 - (n : ℝ) ^ (-cEndgameIter)
  · have hkr : n - j + 1 ≤ n := by omega
    let castMat : Matrix (Fin (n - j + 1)) (Fin n) ℂ → Matrix (Fin (n - (j - 1))) (Fin n) ℂ :=
      fun M₁ ↦ Matrix.of fun i c ↦ M₁ ⟨i.val, by omega⟩ c
    have hcast_meas : Measurable castMat :=
      (continuous_matrix fun i c ↦
        (continuous_apply c).comp
          (continuous_apply (⟨i.val, by omega⟩ : Fin (n - j + 1)))).measurable
    have hF_pre : eventF n (j - 1) (N / 12) (lam' / (n : ℝ) ^ 2) =
        prefixMatrix (n - j + 1) hkr ⁻¹'
          (castMat ⁻¹' eventFPrefix n (j - 1) (N / 12) (lam' / (n : ℝ) ^ 2)) := by
      ext M
      rw [eventF_eq_preimage_prefix]
      simp only [Set.mem_preimage]
      have hmat : castMat (prefixMatrix (n - j + 1) hkr M) =
          prefixMatrix (n - (j - 1)) (Nat.sub_le n (j - 1)) M := by
        ext i c; simp [castMat, prefixMatrix_apply]
      rw [hmat]
    have hbound := measureReal_inter_ge_of_row_bound (n := n) (k := n - j) hkr
      (measurableSet_eventFPrefix n j N lam')
      ((measurableSet_eventFPrefix n (j - 1) (N / 12) (lam' / (n : ℝ) ^ 2)).preimage hcast_meas)
      hp fun M₀ hM₀ ↦ by
        exact (by linarith : 1 - (n : ℝ) ^ (-cEndgameIter) ≤
          1 - (6 / (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10)) : ℝ) +
            2 * Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 10)) / 18000000) +
            (n : ℝ) * Real.exp (-(n : ℝ) ^ 2))).trans
          (endgame_iteration_row h1024 hj1 hjn hN_lb hlam' hM₀)
    have hE_eq : prefixMatrix (n - j) (Nat.le_of_succ_le hkr) ⁻¹' eventFPrefix n j N lam' =
        eventF n j N lam' := (eventF_eq_preimage_prefix n j N lam').symm
    rw [hE_eq, ← hF_pre] at hbound
    exact hbound
  · push Not at hp
    exact (mul_nonpos_of_nonpos_of_nonneg hp.le measureReal_nonneg).trans measureReal_nonneg

/-- Lemma (`iteration`, `main.tex:880-887`): conditional form
`Pr(F_{j - 1, ⌊N / 12⌋, λ' / n²} | F_{j, N, λ'}) ≥ 1 - n^{-cEndgameIter}` for all
`n ≥ N₀`, `1 < j < n`, `N ≥ n^{1/2}` with `j * N ≤ n`, and `λ' > 0`. -/
theorem endgame_iteration :
    ∃ N₀ : ℕ, 1024 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∀ j N : ℕ, 1 < j → j < n → (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) → j * N ≤ n →
        ∀ lam' : ℝ, 0 < lam' →
          1 - (n : ℝ) ^ (-cEndgameIter) ≤
            ((ginibreComplex n n)[eventF n (j - 1) (N / 12) (lam' / (n : ℝ) ^ 2) |
              eventF n j N lam']).toReal := by
  obtain ⟨N₀, hN₀_1024, hiter⟩ := endgame_iteration_inter
  refine ⟨N₀, hN₀_1024, fun n hn j N hj1 hjn hN_lb hjN lam' hlam' ↦ ?_⟩
  have hmain := hiter n hn j N hj1 hjn hN_lb lam' hlam'
  have hpos := measureReal_eventF_pos hjn hjN (lam := lam')
  rw [cond_apply (measurableSet_eventF n j N lam'), ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [measureReal_def] at hpos hmain
  rw [← div_eq_inv_mul, le_div_iff₀ hpos]
  exact hmain

end Papers.arxiv_2607_22088
