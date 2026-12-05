module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v2), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.Defs
public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Probability.EmpiricalProcess.Generalization

import TauCeti.Probability.Quantile

/-!
# VC Dimension and Empirical Process Bounds for Unions of Intervals

Formalization of the VC-dimension, uniform convergence, quantile $\varepsilon$-net, and
realizable Blumer–Ehrenfeucht–Haussler–Warmuth (BEHW) bounds used in Section 3.1
(`subsec:PACLearningUnions`) and Appendix D.1 (`subsubsec:setLearningCorrectness`) of
*Linear Regression with Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.12534».unionOfIntervalsClass`,
  `Papers.«arxiv-2602.12534».ordConnected_measurableSet_real`,
  `Papers.«arxiv-2602.12534».IsUnionOfIntervals.measurableSet`
- `Papers.«arxiv-2602.12534».hasVCDimLe_unionOfIntervalsClass`,
  `Papers.«arxiv-2602.12534».shatters_two_mul_unionOfIntervalsClass`,
  `Papers.«arxiv-2602.12534».not_hasVCDimLe_unionOfIntervalsClass_pred`,
  `Papers.«arxiv-2602.12534».not_hasVCDimLe_unionOfIntervalsClass_add_one`
- `Papers.«arxiv-2602.12534».exists_countable_approx_unionOfIntervalsClass`,
  `Papers.«arxiv-2602.12534».hasCountablePointwiseDense_indicatorClass_unionOfIntervalsClass`,
  `Papers.«arxiv-2602.12534».measureReal_sup_abs_empirical_sub_measureReal_unionOfIntervals_le`,
  `Papers.«arxiv-2602.12534».measureReal_forall_unionOfIntervals_abs_empirical_sub_le`
- `Papers.«arxiv-2602.12534».measureReal_forall_openInterval_disjoint_range_lt`,
  `Papers.«arxiv-2602.12534».measureReal_realizable_vc_le`

## Implementation notes

- In Appendix D.1 (`main.tex:1682`, `subsubsec:setLearningCorrectness`), the proof states
  $\mathrm{VC}(\mathcal{H}_k) = k + 1$. The exact VC dimension of unions of at most $k$ intervals
  in $\mathbb{R}$ is $2k$ (equal to $k + 1$ only for $k = 1$, and strictly larger $2k > k + 1$ for
  all $k \ge 2$). Both the upper bound $\mathrm{VC}(\mathcal{H}_k) \le 2k$ and an explicit
  shattering witness of size $2k$ are proved below.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped BigOperators ENNReal NNReal Topology Pointwise

namespace Papers.arxiv_2602_12534

/-! ### Section 1: VC Dimension and Uniform Convergence for Unions of Intervals -/

section UnionOfIntervalsVC

/-- The hypothesis class $\mathcal{S}_m$ of unions of at most $m$ intervals in $\mathbb{R}$. -/
def unionOfIntervalsClass (m : ℕ) : Set (Set ℝ) := {S : Set ℝ | IsUnionOfIntervals m S}

theorem unionOfIntervalsClass_def (m : ℕ) :
    unionOfIntervalsClass m = {S : Set ℝ | IsUnionOfIntervals m S} := rfl

@[simp, grind =]
theorem mem_unionOfIntervalsClass_iff {m : ℕ} {S : Set ℝ} :
    S ∈ unionOfIntervalsClass m ↔ IsUnionOfIntervals m S := Iff.rfl

/-- Every order-connected subset of $\mathbb{R}$ is Borel measurable. -/
theorem ordConnected_measurableSet_real {S : Set ℝ} (hS : S.OrdConnected) : MeasurableSet S :=
  (isPreconnected_iff_ordConnected.mpr hS).measurableSet

/-- Every union of at most $m$ intervals in $\mathbb{R}$ is Borel measurable. -/
theorem IsUnionOfIntervals.measurableSet {m : ℕ} {S : Set ℝ} (hS : IsUnionOfIntervals m S) :
    MeasurableSet S :=
  let ⟨_, hI, hEq⟩ := hS
  hEq ▸ MeasurableSet.iUnion fun i ↦ ordConnected_measurableSet_real (hI i)

/-- `unionOfIntervalsClass m` has VC dimension at most $2m$. -/
theorem hasVCDimLe_unionOfIntervalsClass (m : ℕ) :
    HasVCDimLe (unionOfIntervalsClass m) (2 * m) := by
  intro S hS hshat
  let f := S.orderEmbOfFin hS
  let idxEven (j : Fin (m + 1)) : Fin (2 * m + 1) :=
    ⟨2 * j.1, Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ j.2))⟩
  let T : Set ℝ := {x | ∃ j : Fin (m + 1), x = f (idxEven j)}
  have hTsub : T ⊆ (S : Set ℝ) := by
    rintro _ ⟨j, rfl⟩
    exact S.orderEmbOfFin_mem hS (idxEven j)
  obtain ⟨C, ⟨I, hI, hC_eq⟩, hEq⟩ := hshat hTsub
  have hmem (j : Fin (m + 1)) : f (idxEven j) ∈ ⋃ i, I i :=
    hC_eq ▸ ((Set.ext_iff.mp hEq _).mpr ⟨j, rfl⟩).2
  choose φ hφ using fun j : Fin (m + 1) ↦ mem_iUnion.mp (hmem j)
  obtain ⟨j₁, j₂, hjne, hjφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by simp)
  wlog hjlt : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ j₁ hjne.symm hjφ.symm (lt_of_le_of_ne (not_lt.mp hjlt) hjne.symm)
  let idxOdd : Fin (2 * m + 1) := ⟨2 * j₁.1 + 1, by
    have h1 : j₁.1 < j₂.1 := hjlt
    have h2 : j₂.1 ≤ m := Nat.le_of_lt_succ j₂.2
    exact Nat.succ_lt_succ (by nlinarith)⟩
  have hmid : f idxOdd ∈ (S : Set ℝ) ∩ C :=
    ⟨S.orderEmbOfFin_mem hS idxOdd, hC_eq.symm ▸ mem_iUnion.mpr ⟨φ j₁, (hI _).out (hφ j₁)
      (hjφ ▸ hφ j₂)
      ⟨(f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))).le,
       (f.strictMono (Fin.mk_lt_mk.mpr (by
         have h1 : j₁.1 < j₂.1 := hjlt
         exact Nat.succ_le_of_lt (by nlinarith)))).le⟩⟩⟩
  obtain ⟨_, hj'⟩ := (Set.ext_iff.mp hEq _).mp hmid
  have hval := congrArg Fin.val (f.injective hj')
  dsimp only [idxOdd, idxEven] at hval
  omega

/-- `unionOfIntervalsClass m` shatters $\{0, 1, \dots, 2m - 1\} \subset \mathbb{R}$.
In particular, $\mathrm{VC}(\mathcal{H}_m) = 2m$, correcting the claim
$\mathrm{VC}(\mathcal{H}_k) = k + 1$ at `main.tex:1682`. -/
theorem shatters_two_mul_unionOfIntervalsClass (m : ℕ) :
    ∃ S : Finset ℝ, S.card = 2 * m ∧ ShattersSet (unionOfIntervalsClass m) (S : Set ℝ) := by
  classical
  let S : ℕ → Finset ℝ := fun k ↦ (Finset.range (2 * k)).image (Nat.cast : ℕ → ℝ)
  have hcard (k : ℕ) : (S k).card = 2 * k :=
    (Finset.card_image_of_injective _ Nat.cast_injective).trans (Finset.card_range _)
  refine ⟨S m, hcard m, ?_⟩
  induction m with
  | zero =>
      intro T hT
      have hT0 : T = ∅ := Set.subset_empty_iff.mp (by simpa [S] using hT)
      refine ⟨∅, ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩, by simp [S, hT0]⟩
  | succ k ih =>
      intro T hT
      let Sm : Set ℝ := (S k : Set ℝ)
      let a : ℝ := (2 * k : ℕ)
      let b : ℝ := (2 * k + 1 : ℕ)
      have hS_eq : (S (k + 1) : Set ℝ) = Sm ∪ {a, b} := by
        ext x
        simp only [S, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
          Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Sm, a, b]
        constructor
        · rintro ⟨n, hn, rfl⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with h1 | rfl
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with h2 | rfl
            · exact Or.inl ⟨n, h2, rfl⟩
            · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (⟨n, hn, rfl⟩ | rfl | rfl)
          · exact ⟨n, by omega, rfl⟩
          · exact ⟨2 * k, by omega, rfl⟩
          · exact ⟨2 * k + 1, by omega, rfl⟩
      obtain ⟨C, ⟨I, hI, hC_eq⟩, hEq⟩ := ih (Set.inter_subset_right : T ∩ Sm ⊆ Sm)
      subst C
      let I' : Fin k → Set ℝ := fun i ↦ I i ∩ Set.Iic (a - 1)
      have hI' : ∀ i, (I' i).OrdConnected := fun i ↦ (hI i).inter Set.ordConnected_Iic
      have hSm_sub : Sm ⊆ Set.Iic (a - 1) := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_image] at hx
        obtain ⟨n, hn, rfl⟩ := hx
        rw [Finset.mem_range] at hn
        simp only [a, Nat.cast_mul, Nat.cast_ofNat, Set.mem_Iic]
        have : (n : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast hn
        linarith
      have ha_not : a ∉ Set.Iic (a - 1) := by simp
      have hb_not : b ∉ Set.Iic (a - 1) := by
        simp only [a, b, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Set.mem_Iic]; linarith
      let J : Set ℝ :=
        if a ∈ T then (if b ∈ T then Set.Icc a b else Set.Icc a a)
        else (if b ∈ T then Set.Icc b b else ∅)
      have hJ : J.OrdConnected := by
        dsimp [J]
        split_ifs <;>
          simp [Set.ordConnected_Icc, Set.ordConnected_singleton, Set.ordConnected_empty]
      have hab_lt : a < b := by dsimp [a, b]; push_cast; linarith
      have hSm_disj_J : Disjoint Sm J := by
        rw [Set.disjoint_left]
        intro x hxSm hxJ
        have hx_le := hSm_sub hxSm
        rw [Set.mem_Iic] at hx_le
        dsimp [J] at hxJ
        split_ifs at hxJ <;>
          simp only [Set.mem_Icc, Set.mem_empty_iff_false] at hxJ <;>
          · dsimp [a, b] at hx_le hxJ; push_cast at hx_le hxJ; linarith
      let I_ext : Fin (k + 1) → Set ℝ := fun j ↦ if hj : j.1 < k then I' ⟨j.1, hj⟩ else J
      refine ⟨(⋃ i, I' i) ∪ J, ⟨I_ext, fun j ↦ ?_, ?_⟩, ?_⟩
      · dsimp only [I_ext]
        split_ifs with hj
        · exact hI' _
        · exact hJ
      · ext x
        simp only [I_ext, Set.mem_union, Set.mem_iUnion]
        constructor
        · rintro (⟨i, hxi⟩ | hxJ)
          · exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, by simp [i.2, hxi]⟩
          · exact ⟨⟨k, Nat.lt_succ_self k⟩, by simp [hxJ]⟩
        · rintro ⟨j, hxj⟩
          split_ifs at hxj with hj
          · exact Or.inl ⟨⟨j.1, hj⟩, hxj⟩
          · exact Or.inr hxj
      · rw [hS_eq]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hxSm | rfl | rfl, hxI | hxJ⟩
          · have hx_in : x ∈ Sm ∩ ⋃ i, I i := ⟨hxSm, by
              rw [Set.mem_iUnion] at hxI ⊢
              obtain ⟨i, hxi⟩ := hxI
              exact ⟨i, hxi.1⟩⟩
            have hx_T : x ∈ T ∩ Sm := hEq ▸ hx_in
            exact hx_T.1
          · exact absurd hxJ (Set.disjoint_left.mp hSm_disj_J hxSm)
          · simp only [I', Set.mem_iUnion, Set.mem_inter_iff] at hxI
            obtain ⟨_, _, ha_le⟩ := hxI
            exact absurd ha_le ha_not
          · dsimp [J] at hxJ
            split_ifs at hxJ <;>
              simp only [Set.mem_Icc, Set.mem_empty_iff_false] at hxJ <;>
              first | assumption | linarith
          · simp only [I', Set.mem_iUnion, Set.mem_inter_iff] at hxI
            obtain ⟨_, _, hb_le⟩ := hxI
            exact absurd hb_le hb_not
          · dsimp [J] at hxJ
            split_ifs at hxJ <;>
              simp only [Set.mem_Icc, Set.mem_empty_iff_false] at hxJ <;>
              first | assumption | linarith
        · intro hxT
          have hxS := hT hxT
          rw [hS_eq] at hxS
          rcases hxS with hxSm | rfl | rfl
          · have hx_in : x ∈ T ∩ Sm := ⟨hxT, hxSm⟩
            rw [← hEq] at hx_in
            refine ⟨Or.inl hxSm, Or.inl ?_⟩
            obtain ⟨_, hxi_u⟩ := hx_in
            rw [Set.mem_iUnion] at hxi_u ⊢
            obtain ⟨i, hxi⟩ := hxi_u
            exact ⟨i, hxi, hSm_sub hxSm⟩
          · refine ⟨Or.inr (Or.inl rfl), Or.inr ?_⟩
            dsimp [J]; split_ifs <;> simp_all [hab_lt.le]
          · refine ⟨Or.inr (Or.inr rfl), Or.inr ?_⟩
            dsimp [J]; split_ifs <;> simp_all [hab_lt.le]

/-- `unionOfIntervalsClass m` does not have VC dimension $\le 2m - 1$ for any $m \ge 1$. -/
theorem not_hasVCDimLe_unionOfIntervalsClass_pred {m : ℕ} (hm : 1 ≤ m) :
    ¬ HasVCDimLe (unionOfIntervalsClass m) (2 * m - 1) := by
  intro hvc
  obtain ⟨S, hcard, hshat⟩ := shatters_two_mul_unionOfIntervalsClass m
  exact hvc S (by omega) hshat

/-- For $m \ge 2$, `unionOfIntervalsClass m` does not have VC dimension $\le m + 1$, refuting
$\mathrm{VC}(\mathcal{H}_k) = k + 1$ at `main.tex:1682`. -/
theorem not_hasVCDimLe_unionOfIntervalsClass_add_one {m : ℕ} (hm : 2 ≤ m) :
    ¬ HasVCDimLe (unionOfIntervalsClass m) (m + 1) :=
  fun hvc ↦ not_hasVCDimLe_unionOfIntervalsClass_pred (by omega) (hvc.mono_dim (by omega))

private def ratOpenIntervals : Set (Set ℝ) :=
  Set.range fun p : ℚ × ℚ ↦ Set.Ioo (p.1 : ℝ) (p.2 : ℝ)

private lemma exists_rat_left_approx {I : Set ℝ} (hne : I.Nonempty) :
    ∃ q : ℕ → ℚ, ∀ x : ℝ, ((∃ y ∈ I, y ≤ x) → ∀ᶠ k in atTop, (q k : ℝ) < x) ∧
      (¬ (∃ y ∈ I, y ≤ x) → ∀ᶠ k in atTop, x ≤ (q k : ℝ)) := by
  by_cases hbb : BddBelow I
  · let a := sInf I
    have hm {N k : ℕ} (hk : N ≤ k) : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    by_cases ha : a ∈ I
    · choose q h1 h2 using fun k : ℕ ↦
        exists_rat_btwn (sub_lt_self a (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
      refine ⟨q, fun x ↦ ⟨fun ⟨_, hy, hyx⟩ ↦ Eventually.of_forall fun k ↦
        (h2 k).trans_le ((csInf_le hbb hy).trans hyx), fun hnot ↦ ?_⟩⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge fun h ↦ hnot ⟨a, ha, h⟩))
      exact eventually_atTop.mpr ⟨N, fun k hk ↦ by linarith [h1 k, hm hk]⟩
    · choose q h1 h2 using fun k : ℕ ↦
        exists_rat_btwn (lt_add_of_pos_right a (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
      refine ⟨q, fun x ↦ ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hnot ↦ Eventually.of_forall fun k ↦
        (le_of_not_gt fun hax ↦ let ⟨y, hy, hya⟩ := exists_lt_of_csInf_lt hne hax
          hnot ⟨y, hy, hya.le⟩).trans (h1 k).le⟩⟩
      have hne_a : sInf I ≠ y := fun h ↦ ha (by dsimp [a]; rw [h]; exact hy)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt
        (sub_pos.mpr (((csInf_le hbb hy).lt_of_ne hne_a).trans_le hyx))
      exact eventually_atTop.mpr ⟨N, fun k hk ↦ by linarith [h2 k, hm hk]⟩
  · exact ⟨fun k ↦ -(k : ℚ), fun x ↦ ⟨fun _ ↦ let ⟨N, hN⟩ := exists_nat_gt (-x)
      eventually_atTop.mpr ⟨N, fun k hk ↦ by
        simpa [Rat.cast_neg, neg_lt] using hN.trans_le (by exact_mod_cast hk)⟩,
      fun hnot ↦ let ⟨y, hy, hyx⟩ := not_bddBelow_iff.mp hbb x; absurd ⟨y, hy, hyx.le⟩ hnot⟩⟩

private lemma exists_seq_ratOpenInterval_approx {I : Set ℝ} (hI : I.OrdConnected) :
    ∃ u : ℕ → Set ℝ, (∀ k, u k ∈ ratOpenIntervals) ∧ ∀ x, ∀ᶠ k in atTop, (x ∈ u k ↔ x ∈ I) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ Set.Ioo (1 : ℝ) 0, fun _ ↦ ⟨(1, 0), by norm_num⟩,
      fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num⟩
  obtain ⟨w, hw⟩ := hne
  obtain ⟨q, hq⟩ := exists_rat_left_approx ⟨w, hw⟩
  obtain ⟨r₀, hr₀⟩ := exists_rat_left_approx (⟨-w, by simpa using hw⟩ : (-I).Nonempty)
  refine ⟨fun k ↦ Set.Ioo (q k : ℝ) ((-r₀ k : ℚ) : ℝ), fun k ↦ ⟨(q k, -r₀ k), rfl⟩, fun x ↦ ?_⟩
  by_cases hx : x ∈ I
  · exact (((hq x).1 ⟨x, hx, le_rfl⟩).and ((hr₀ (-x)).1 ⟨-x, by simpa using hx, le_rfl⟩)).mono
      fun k ⟨h1, h2⟩ ↦ ⟨fun _ ↦ hx, fun _ ↦ ⟨h1, by simpa [Rat.cast_neg, lt_neg] using h2⟩⟩
  · have hnot_both : ¬ ((∃ y ∈ I, y ≤ x) ∧ (∃ z ∈ I, x ≤ z)) :=
      fun ⟨⟨y, hy, hyx⟩, ⟨z, hz, hxz⟩⟩ ↦ hx (hI.out hy hz ⟨hyx, hxz⟩)
    rcases not_and_or.mp hnot_both with hL | hR
    · exact ((hq x).2 hL).mono fun _ hk ↦ ⟨fun h ↦ absurd h.1 (not_lt.mpr hk), fun h ↦ absurd h hx⟩
    · exact ((hr₀ (-x)).2 fun ⟨w, hw, hwx⟩ ↦ hR ⟨-w, Set.mem_neg.mp hw, by linarith⟩).mono
        fun _ hk ↦ ⟨fun h ↦ absurd h.2 (not_lt.mpr (by simpa [Rat.cast_neg, neg_le] using hk)),
          fun h ↦ absurd h hx⟩

private def countableUnionOfIntervals (m : ℕ) : Set (Set ℝ) :=
  (fun J : Fin m → ↥ratOpenIntervals ↦ ⋃ i, (J i : Set ℝ)) '' Set.univ

private lemma countableUnionOfIntervals_spec (m : ℕ) :
    countableUnionOfIntervals m ⊆ unionOfIntervalsClass m ∧
      (countableUnionOfIntervals m).Countable :=
  ⟨by rintro _ ⟨J, _, rfl⟩; exact ⟨fun i ↦ (J i : Set ℝ), fun i ↦ by
        rcases (J i).2 with ⟨p, hp⟩; dsimp only; rw [← hp]; exact ordConnected_Ioo, rfl⟩,
    have : Countable ↥ratOpenIntervals := (Set.countable_range _).to_subtype
    Set.countable_univ.image _⟩

private lemma exists_seq_countableUnionOfIntervals_approx {m : ℕ} {S : Set ℝ}
    (hS : S ∈ unionOfIntervalsClass m) :
    ∃ u : ℕ → Set ℝ, (∀ k, u k ∈ countableUnionOfIntervals m) ∧
      ∀ x, ∀ᶠ k in atTop, (x ∈ u k ↔ x ∈ S) := by
  obtain ⟨I, hI, rfl⟩ := hS
  choose v hv_mem hv_ev using fun i : Fin m ↦ exists_seq_ratOpenInterval_approx (hI i)
  exact ⟨fun k ↦ ⋃ i, v i k, fun k ↦ ⟨fun i ↦ ⟨v i k, hv_mem i k⟩, mem_univ _, rfl⟩,
    fun x ↦ (Filter.eventually_all.mpr fun i ↦ hv_ev i x).mono fun k hk ↦ by
      simp only [mem_iUnion]; exact exists_congr fun i ↦ hk i⟩

/-- `unionOfIntervalsClass m` admits a countable pointwise-approximating subclass. -/
theorem exists_countable_approx_unionOfIntervalsClass (m : ℕ) :
    ∃ 𝒞₀ : Set (Set ℝ), 𝒞₀ ⊆ unionOfIntervalsClass m ∧ 𝒞₀.Countable ∧
      ∀ S ∈ unionOfIntervalsClass m,
        ∃ u : ℕ → Set ℝ, (∀ k, u k ∈ 𝒞₀) ∧ ∀ x, ∀ᶠ k in atTop, (x ∈ u k ↔ x ∈ S) :=
  ⟨countableUnionOfIntervals m, (countableUnionOfIntervals_spec m).1,
    (countableUnionOfIntervals_spec m).2, fun _ hS ↦ exists_seq_countableUnionOfIntervals_approx hS⟩

private lemma indicator_approx_countableUnionOfIntervals {m : ℕ} {f : ℝ → ℝ}
    (hf : f ∈ indicatorClass (unionOfIntervalsClass m)) :
    ∃ u : ℕ → ℝ → ℝ, (∀ k, u k ∈ indicatorClass (countableUnionOfIntervals m)) ∧
      ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (f x)) := by
  obtain ⟨S, hS, rfl⟩ := mem_indicatorClass_iff.mp hf
  obtain ⟨v, hv_mem, hv_ev⟩ := exists_seq_countableUnionOfIntervals_approx hS
  exact ⟨fun k ↦ (v k).indicator 1, fun k ↦ indicator_mem_indicatorClass (hv_mem k), fun x ↦
    tendsto_const_nhds.congr' ((hv_ev x).mono fun k hk ↦ by by_cases hx : x ∈ S <;> simp [hx, hk])⟩

/-- `indicatorClass (unionOfIntervalsClass m)` admits a countable pointwise-dense subclass. -/
theorem hasCountablePointwiseDense_indicatorClass_unionOfIntervalsClass (m : ℕ) :
    HasCountablePointwiseDense (indicatorClass (unionOfIntervalsClass m)) :=
  ⟨indicatorClass (countableUnionOfIntervals m),
    indicatorClass_mono (countableUnionOfIntervals_spec m).1,
    (countableUnionOfIntervals_spec m).2.indicatorClass,
    fun _ hf ↦ indicator_approx_countableUnionOfIntervals hf⟩

private lemma empiricalSupDiscrepancy_unionOfIntervals_eq (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (m n : ℕ) (x : Fin n → ℝ) :
    empiricalSupDiscrepancy μ (indicatorClass (unionOfIntervalsClass m)) x =
      empiricalSupDiscrepancy μ (indicatorClass (countableUnionOfIntervals m)) x :=
  empiricalSupDiscrepancy_eq_of_pointwiseDense μ
    (indicatorClass_mono (countableUnionOfIntervals_spec m).1)
    (fun _ hf ↦ measurable_of_mem_indicatorClass
      (fun _ hC ↦ IsUnionOfIntervals.measurableSet hC) hf)
    (C := 1) (fun _ hf z ↦ abs_le_one_of_mem_indicatorClass hf z)
    (fun _ hf ↦ indicator_approx_countableUnionOfIntervals hf) x

private lemma abs_empirical_sub_measureReal_le_empiricalSupDiscrepancy {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {𝒞 : Set (Set α)}
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → α) {C : Set α}
    (hC : C ∈ 𝒞) :
    |empiricalExpectation x (C.indicator (1 : α → ℝ)) - μ.real C| ≤
      empiricalSupDiscrepancy μ (indicatorClass 𝒞) x := by
  have hbdd : BddAbove
      ((fun f ↦ |empiricalExpectation x f - ∫ z, f z ∂μ|) '' indicatorClass 𝒞) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact (abs_empiricalExpectation_sub_integral_le_of_osc μ ((integrable_const (1 : ℝ)).mono'
      (measurable_of_mem_indicatorClass hmeas hf).aestronglyMeasurable
      (ae_of_all μ fun z ↦ (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf z)))
      (fun a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b) x).trans one_le_two
  simpa only [integral_indicator_one (hmeas C hC), Measure.real_def] using
    abs_sub_le_empiricalSupDiscrepancy hbdd (indicator_mem_indicatorClass hC)

/-- Non-asymptotic uniform discrepancy tail bound over `unionOfIntervalsClass m`. -/
theorem measureReal_sup_abs_empirical_sub_measureReal_unionOfIntervals_le (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {m n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → ℝ |
          2 * √(2 * ((2 * m : ℕ) * Real.log ((n : ℝ) + 1) + Real.log 2) / n) + t ≤
            empiricalSupDiscrepancy μ (indicatorClass (unionOfIntervalsClass m)) x} ≤
      Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  have hsp := countableUnionOfIntervals_spec m
  refine (measureReal_mono fun x hx ↦ ?_).trans
    (((hasVCDimLe_unionOfIntervalsClass m).mono_left hsp.1)
      |>.measureReal_empiricalSupDiscrepancy_indicatorClass_fin_ge_le μ hn hsp.2
        (fun _ hC ↦ IsUnionOfIntervals.measurableSet (hsp.1 hC)) ht)
  simpa only [Set.mem_ofPred_eq, empiricalSupDiscrepancy_unionOfIntervals_eq] using hx

/-- High-probability VC uniform convergence event on `unionOfIntervalsClass m`. -/
theorem measureReal_forall_unionOfIntervals_abs_empirical_sub_le (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {m n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      1 - Real.exp (-2 * (n : ℝ) * t ^ 2) ≤ (Measure.pi fun _ : Fin n ↦ μ).real E ∧
      ∀ x ∈ E, ∀ S : Set ℝ, IsUnionOfIntervals m S →
        |empiricalExpectation x (S.indicator (1 : ℝ → ℝ)) - μ.real S| ≤
          2 * √(2 * ((2 * m : ℕ) * Real.log ((n : ℝ) + 1) + Real.log 2) / n) + t := by
  have hsp := countableUnionOfIntervals_spec m
  let B : Set (Fin n → ℝ) := {x |
    2 * √(2 * ((2 * m : ℕ) * Real.log ((n : ℝ) + 1) + Real.log 2) / n) + t ≤
      empiricalSupDiscrepancy μ (indicatorClass (countableUnionOfIntervals m)) x}
  have hB : MeasurableSet B := measurableSet_le measurable_const (measurable_empiricalSupDiscrepancy
    μ hsp.2.indicatorClass fun _ hf ↦ measurable_of_mem_indicatorClass
      (fun _ hC ↦ IsUnionOfIntervals.measurableSet (hsp.1 hC)) hf)
  have hBc : (Measure.pi fun _ : Fin n ↦ μ).real B ≤ Real.exp (-2 * (n : ℝ) * t ^ 2) := by
    simpa [B, empiricalSupDiscrepancy_unionOfIntervals_eq] using
      measureReal_sup_abs_empirical_sub_measureReal_unionOfIntervals_le μ (m := m) hn ht
  refine ⟨Bᶜ, hB.compl, by rw [measureReal_compl hB, probReal_univ]; linarith, fun x hx S hS ↦
    (abs_empirical_sub_measureReal_le_empiricalSupDiscrepancy (𝒞 := unionOfIntervalsClass m) μ
      (fun _ hC ↦ IsUnionOfIntervals.measurableSet hC) hn x hS).trans ?_⟩
  rw [empiricalSupDiscrepancy_unionOfIntervals_eq]
  exact (not_le.mp hx).le

end UnionOfIntervalsVC

/-! ### Section 2: Quantile $\varepsilon$-Net and Realizable VC Bounds -/

section QuantileNetAndBEHW

private lemma measureReal_sdiff_of_subset {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {A B : Set α} (hAB : A ⊆ B) (hAm : MeasurableSet A) :
    μ.real (B \ A) = μ.real B - μ.real A := by
  have h := measureReal_union (μ := μ) (s₁ := B \ A) (s₂ := A)
    Set.disjoint_sdiff_left hAm (measure_ne_top μ _) (measure_ne_top μ _)
  rw [Set.sdiff_union_of_subset hAB] at h
  linarith

/-- **Quantile $\varepsilon$-net bound for sample-empty open intervals on $\mathbb{R}$**: with
probability $\ge 1 - \delta_0$ under $\mu^{\otimes n}$, every open interval `(a, b)`, `(-∞, b)`,
or `(a, ∞)` disjoint from `Set.range x` has $\mu$-measure strictly less than $\varepsilon_0$. -/
theorem measureReal_forall_openInterval_disjoint_range_lt (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {ε₀ δ₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1) {n : ℕ}
    (hprob : (12 / ε₀) * Real.exp (-(n : ℝ) * ε₀ / 2) ≤ δ₀) :
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ 1 - δ₀ ≤ (Measure.pi fun _ : Fin n ↦ μ).real E ∧
      ∀ x ∈ E, ∀ I : Set ℝ,
        ((∃ a b, I = Set.Ioo a b) ∨ (∃ b, I = Set.Iio b) ∨ (∃ a, I = Set.Ioi a)) →
        Disjoint I (Set.range x) → μ.real I < ε₀ := by
  classical
  let h : ℝ := ε₀ / 4
  have hh : 0 < h := by positivity
  let N : ℕ := Nat.ceil (4 / ε₀)
  let validR := (Finset.Ico 1 N).filter fun r ↦ ((r + 2 : ℕ) : ℝ) * h < 1
  let midSet : ℕ → Set ℝ := fun r ↦
    Set.Icc (μ.quantile ((r : ℝ) * h)) (μ.quantile (((r + 2 : ℕ) : ℝ) * h))
  let allSets : Finset (Set ℝ) := insert (Set.Iic (μ.quantile (ε₀ / 2)))
    (insert (Set.Ici (μ.quantile (1 - ε₀ / 2))) (validR.image midSet))
  have hall_meas : ∀ G ∈ allSets, MeasurableSet G := fun G hG ↦ by
    rcases Finset.mem_insert.mp hG with rfl | hG1; · exact measurableSet_Iic
    rcases Finset.mem_insert.mp hG1 with rfl | hG2; · exact measurableSet_Ici
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hG2; exact measurableSet_Icc
  have hall_mass : ∀ G ∈ allSets, ε₀ / 2 ≤ μ.real G := fun G hG ↦ by
    rcases Finset.mem_insert.mp hG with rfl | hG1
    · exact cdf_eq_real (μ := μ) _ ▸ Measure.le_cdf_quantile μ (by linarith)
    rcases Finset.mem_insert.mp hG1 with rfl | hG2
    · rw [show Set.Ici (μ.quantile (1 - ε₀ / 2)) = (Set.Iio (μ.quantile (1 - ε₀ / 2)))ᶜ by
          ext; simp, measureReal_compl measurableSet_Iio, probReal_univ]
      linarith [Measure.measureReal_Iio_quantile_le μ (t := 1 - ε₀ / 2) (by linarith)]
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hG2
    have hr_lt : ((r + 2 : ℕ) : ℝ) * h < 1 := (Finset.mem_filter.mp hr).2
    have hu0 : 0 < (r : ℝ) * h :=
      mul_pos (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1) hh
    have huv : (r : ℝ) * h ≤ ((r + 2 : ℕ) : ℝ) * h := by push_cast; nlinarith
    have hmq := Measure.monotoneOn_quantile μ ⟨hu0, huv.trans_lt hr_lt⟩
      ⟨hu0.trans_le huv, hr_lt⟩ huv
    rw [← show Set.Iic (μ.quantile (((r + 2 : ℕ) : ℝ) * h)) \
        Set.Iio (μ.quantile ((r : ℝ) * h)) = midSet r by
        ext z; simp only [Set.mem_sdiff, mem_Iic, mem_Iio, not_lt, midSet, mem_Icc]; tauto,
      measureReal_sdiff_of_subset μ (fun _ hz ↦ (Set.mem_Iio.mp hz).le.trans hmq)
        measurableSet_Iio]
    have hhi : ((r + 2 : ℕ) : ℝ) * h ≤ μ.real (Set.Iic _) :=
      cdf_eq_real (μ := μ) _ ▸ Measure.le_cdf_quantile μ hr_lt
    have hgap : ((r + 2 : ℕ) : ℝ) * h - (r : ℝ) * h = ε₀ / 2 := by push_cast; dsimp [h]; ring
    linarith [Measure.measureReal_Iio_quantile_le μ hu0]
  have hcard_le : (allSets.card : ℝ) ≤ 12 / ε₀ := by
    have h1N : 1 ≤ N := Nat.ceil_pos.mpr (by positivity)
    have hc : (allSets.card : ℝ) ≤ (N : ℝ) + 1 := by
      exact_mod_cast (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans
          ((Finset.card_filter_le _ _).trans_eq (Nat.card_Ico 1 N))) 1)) 1) |>.trans (by omega)
    have hN_lt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 / ε₀ by positivity)
    have h2 : (2 : ℝ) ≤ 8 / ε₀ := (le_div_iff₀ hε₀).mpr (by linarith)
    linarith [show 4 / ε₀ + 8 / ε₀ = 12 / ε₀ by ring]
  let badOf : Set ℝ → Set (Fin n → ℝ) := fun G ↦ {x | Disjoint G (Set.range x)}
  have hbad_eq (G : Set ℝ) : badOf G = Set.univ.pi (fun _ : Fin n ↦ Gᶜ) := by
    ext x
    simp only [badOf, mem_ofPred_eq, Set.disjoint_left, mem_range, not_exists, mem_univ_pi,
      mem_compl_iff]
    exact ⟨fun h i hi ↦ h hi i rfl, fun h _ hz i hi ↦ h i (hi ▸ hz)⟩
  let badUnion : Set (Fin n → ℝ) := ⋃ G ∈ allSets, badOf G
  have hbu_meas : MeasurableSet badUnion := Finset.measurableSet_biUnion allSets fun G hG ↦
    (hbad_eq G) ▸ MeasurableSet.univ_pi fun _ ↦ (hall_meas G hG).compl
  have hbu_prob : (Measure.pi fun _ : Fin n ↦ μ).real badUnion ≤ δ₀ := calc
    _ ≤ ∑ G ∈ allSets, (Measure.pi fun _ : Fin n ↦ μ).real (badOf G) :=
        measureReal_biUnion_finset_le allSets badOf
    _ ≤ ∑ _G ∈ allSets, Real.exp (-(n : ℝ) * ε₀ / 2) := Finset.sum_le_sum fun G hG ↦ by
        rw [hbad_eq, Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const,
          Finset.card_fin]
        simp_rw [← Measure.real_def, measureReal_compl (hall_meas G hG), probReal_univ]
        have hmassG := hall_mass G hG
        have hexp1 := Real.add_one_le_exp (-(ε₀ / 2))
        have hpow_eq : Real.exp (-(ε₀ / 2)) ^ n = Real.exp (-(n : ℝ) * ε₀ / 2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        exact (pow_le_pow_left₀ (by linarith [measureReal_le_one (μ := μ) (s := G)])
          (by linarith) n).trans_eq hpow_eq
    _ ≤ (12 / ε₀) * Real.exp (-(n : ℝ) * ε₀ / 2) := by
        simpa [Finset.sum_const] using mul_le_mul_of_nonneg_right hcard_le (Real.exp_nonneg _)
    _ ≤ δ₀ := hprob
  refine ⟨badUnionᶜ, hbu_meas.compl, by rw [measureReal_compl hbu_meas, probReal_univ]; linarith,
    fun x hx I hI hdisj ↦ ?_⟩
  by_contra! hge
  have hlt_q {u a : ℝ} (hu0 : 0 < u) (hu : u < μ.real (Set.Iio a)) : μ.quantile u < a := by
    by_contra! hle
    have := measureReal_mono (Set.Iio_subset_Iio hle) (measure_ne_top μ _)
    linarith [Measure.measureReal_Iio_quantile_le μ hu0]
  have hq_lt {u a : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hu : μ.real (Set.Iic a) < u) :
      a < μ.quantile u := (cdf_eq_real (μ := μ) _ ▸ (Measure.lt_quantile_iff μ hu0 hu1)).mpr hu
  obtain ⟨G, hG_mem, hGI⟩ : ∃ G ∈ allSets, G ⊆ I := by
    rcases hI with ⟨a, b, rfl⟩ | ⟨b, rfl⟩ | ⟨a, rfl⟩
    · have hab : a < b := by_contra fun hba ↦ by
        rw [Set.Ioo_eq_empty hba, measureReal_empty] at hge
        linarith
      let A := μ.real (Set.Iic a)
      let B := μ.real (Set.Iio b)
      let r := Nat.floor (A / h) + 1
      have hBA : B - A = μ.real (Set.Ioo a b) := by
        rw [show Set.Ioo a b = Set.Iio b \ Set.Iic a by ext; simp,
          measureReal_sdiff_of_subset μ (fun _ hz ↦ (Set.mem_Iic.mp hz).trans_lt hab)
            measurableSet_Iic]
      have hA_lt : A < (r : ℝ) * h :=
        (div_lt_iff₀ hh).mp (by dsimp [r]; push_cast; exact Nat.lt_floor_add_one _)
      have hrh_le : (r : ℝ) * h ≤ A + h := by
        have hfl : (r : ℝ) ≤ A / h + 1 := by
          dsimp [r]; push_cast
          linarith [Nat.floor_le (div_nonneg (measureReal_nonneg : 0 ≤ A) hh.le)]
        exact (mul_le_mul_of_nonneg_right hfl hh.le).trans_eq (by field_simp)
      have hr2h_lt : ((r + 2 : ℕ) : ℝ) * h < B := by
        have : ((r + 2 : ℕ) : ℝ) * h = (r : ℝ) * h + 2 * h := by push_cast; ring
        dsimp [h] at *; linarith
      have hr2h_1 : ((r + 2 : ℕ) : ℝ) * h < 1 := hr2h_lt.trans_le measureReal_le_one
      have h1 : (r : ℝ) * h < 1 :=
        (mul_le_mul_of_nonneg_right (by push_cast; linarith) hh.le).trans_lt hr2h_1
      have hr_N : r < N := by
        exact_mod_cast (by
          linarith [show (1 : ℝ) / h = 4 / ε₀ by dsimp [h]; ring, (lt_div_iff₀ hh).mpr h1] :
          (r : ℝ) < 4 / ε₀).trans_le (Nat.le_ceil _)
      exact ⟨midSet r, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_left 1 _, hr_N⟩, hr2h_1⟩))),
        fun _ hz ↦ ⟨(hq_lt (by positivity) h1 hA_lt).trans_le hz.1,
          hz.2.trans_lt (hlt_q (by positivity) hr2h_lt)⟩⟩
    · exact ⟨_, Finset.mem_insert_self _ _, fun _ hz ↦ hz.trans_lt (hlt_q (by linarith)
        (by linarith))⟩
    · rw [show Set.Ioi a = (Set.Iic a)ᶜ by ext; simp, measureReal_compl measurableSet_Iic,
        probReal_univ] at hge
      exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        fun _ hz ↦ (hq_lt (by linarith) (by linarith) (by linarith)).trans_le hz⟩
  exact hx (mem_iUnion₂.mpr ⟨G, hG_mem, hdisj.mono_left hGI⟩)

private def boolCoordSwap {α : Type*} {n : ℕ} (σ : Fin n → Bool)
    (p : (Fin n → α) × (Fin n → α)) : (Fin n → α) × (Fin n → α) :=
  (fun i ↦ if σ i then p.1 i else p.2 i, fun i ↦ if σ i then p.2 i else p.1 i)

private lemma mp_boolCoordSwap {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {n : ℕ} (σ : Fin n → Bool) :
    MeasurePreserving (boolCoordSwap (α := α) σ)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α (Fin n)
  let f (i : Fin n) : α × α → α × α := if σ i then id else Prod.swap
  rw [← show (e1 ∘ (fun (z : Fin n → α × α) i ↦ f i (z i)) ∘ e1.symm) = boolCoordSwap σ by
    ext p i <;> by_cases h : σ i <;> simp [e1, f, boolCoordSwap, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]]
  exact (measurePreserving_arrowProdEquivProdArrow α α (Fin n) (fun _ ↦ P) (fun _ ↦ P)).comp
    ((measurePreserving_pi _ _ fun i ↦ by
      by_cases h : σ i <;> simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]).comp
      (measurePreserving_arrowProdEquivProdArrow α α (Fin n) (fun _ ↦ P) (fun _ ↦ P)).symm)

private def swapHalfIdx (n : ℕ) (b : Bool) (i : Fin n) : Fin (2 * n) :=
  if b then ⟨i.1, by omega⟩ else ⟨n + i.1, by omega⟩

private lemma card_swap_avoiding_le {n : ℕ} (s : Finset (Fin (2 * n))) (k₀ : ℕ) :
    (let _ := Classical.decEq (Fin n → Bool)
     Finset.univ.filter fun σ : Fin n → Bool ↦
      (∀ i : Fin n, swapHalfIdx n (σ i) i ∉ s) ∧
      k₀ ≤ (Finset.univ.filter fun i : Fin n ↦ swapHalfIdx n (!σ i) i ∈ s).card).card ≤
      2 ^ (n - k₀) := by
  classical
  let good := Finset.univ.filter fun σ : Fin n → Bool ↦
    (∀ i : Fin n, swapHalfIdx n (σ i) i ∉ s) ∧
    k₀ ≤ (Finset.univ.filter fun i : Fin n ↦ swapHalfIdx n (!σ i) i ∈ s).card
  change good.card ≤ 2 ^ (n - k₀)
  rcases good.eq_empty_or_nonempty with hemp | ⟨σ₀, hσ₀⟩; · simp [hemp]
  let A := Finset.univ.filter fun i : Fin n ↦ swapHalfIdx n true i ∈ s ∨ swapHalfIdx n false i ∈ s
  have hkA : k₀ ≤ A.card := (Finset.mem_filter.mp hσ₀).2.2.trans (Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hm := (Finset.mem_filter.mp hi).2
      cases hsi : σ₀ i <;> [exact Or.inl (by simpa [hsi] using hm);
        exact Or.inr (by simpa [hsi] using hm)]⟩)
  have hinj : Set.InjOn (fun (σ : Fin n → Bool) (i : ↥(Finset.univ \ A)) ↦ σ i.1) good :=
    fun σ₁ h₁ σ₂ h₂ heq ↦ by
      ext i; by_cases hi : i ∈ A
      · have m₁ := ((Finset.mem_filter.mp h₁).2).1 i; have m₂ := ((Finset.mem_filter.mp h₂).2).1 i
        rcases (Finset.mem_filter.mp hi).2 with hl | hr <;>
          cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp_all [swapHalfIdx]
      · exact congrFun heq ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hcard_u : (Finset.univ : Finset (↥(Finset.univ \ A) → Bool)).card = 2 ^ (n - A.card) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    congr 1; simp [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  exact ((Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq
    hcard_u).trans (Nat.pow_le_pow_right zero_lt_two (Nat.sub_le_sub_left hkA n))

/-- **Blumer–Ehrenfeucht–Haussler–Warmuth (BEHW) realizable VC bound**: with probability at least
$1 - \delta$, every $C \in \mathcal{C}$ disjoint from `Set.range x` has $P(C) \le \varepsilon$. -/
theorem measureReal_realizable_vc_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d n : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    (happrox : ∃ 𝒞₀ : Set (Set α), 𝒞₀ ⊆ 𝒞 ∧ 𝒞₀.Countable ∧
      ∀ C ∈ 𝒞, ∃ u : ℕ → Set α, (∀ k, u k ∈ 𝒞₀) ∧ ∀ z, ∀ᶠ k in atTop, (z ∈ u k ↔ z ∈ C))
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hn_pos : 1 ≤ n)
    (hn_cheb : 8 ≤ (n : ℝ) * ε)
    (hn_exp : 2 * (((2 * n + 1 : ℕ) : ℝ) ^ d) * Real.exp (-(Real.log 2 / 2) * (n : ℝ) * ε) ≤ δ) :
    ∃ E : Set (Fin n → α), MeasurableSet E ∧ 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real E ∧
      ∀ x ∈ E, ∀ C ∈ 𝒞, Disjoint C (Set.range x) → P.real C ≤ ε := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  obtain ⟨𝒞₀, hsub, hcnt, hlim⟩ := happrox
  let 𝒞_bad : Set (Set α) := {C ∈ 𝒞₀ | ε < P.real C}
  have hcnt_bad : 𝒞_bad.Countable := hcnt.mono fun _ h ↦ h.1
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  have hdisj_meas (C : Set α) (hCm : MeasurableSet C) :
      MeasurableSet {x : Fin n → α | Disjoint C (Set.range x)} :=
    (MeasurableSet.univ_pi fun _ : Fin n ↦ hCm.compl).congr (by
      ext x; simp only [mem_ofPred_eq, Set.disjoint_left, mem_range, not_exists, mem_univ_pi,
        mem_compl_iff]; exact ⟨fun h _ hz i hi ↦ h i (hi ▸ hz), fun h i hi ↦ h hi i rfl⟩)
  let Bad : Set (Fin n → α) := ⋃ C ∈ 𝒞_bad, {x : Fin n → α | Disjoint C (Set.range x)}
  have hBad_meas : MeasurableSet Bad :=
    MeasurableSet.biUnion hcnt_bad fun C hC ↦ hdisj_meas C (hmeas C (hsub hC.1))
  let k₀ : ℕ := Nat.ceil ((n : ℝ) * ε / 2)
  have hk₀_le_n : k₀ ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hk₀_ge : (n : ℝ) * ε / 2 ≤ (k₀ : ℝ) := Nat.le_ceil _
  have hcount_meas (C : Set α) (hCm : MeasurableSet C) : MeasurableSet {y : Fin n → α |
      k₀ ≤ (Finset.univ.filter fun i : Fin n ↦ y i ∈ C).card} := by
    rw [show {y : Fin n → α | k₀ ≤ (Finset.univ.filter fun i : Fin n ↦ y i ∈ C).card} =
        {y | k₀ ≤ ∑ i : Fin n, if y i ∈ C then (1 : ℕ) else 0} by
      ext y; rw [mem_ofPred_eq, mem_ofPred_eq, Finset.card_filter]]
    exact measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦
      Measurable.ite (hCm.preimage (measurable_pi_apply i)) measurable_const measurable_const)
  let DoubleBad : Set ((Fin n → α) × (Fin n → α)) := ⋃ C ∈ 𝒞_bad,
    {p | Disjoint C (Set.range p.1) ∧ k₀ ≤ (Finset.univ.filter fun i : Fin n ↦ p.2 i ∈ C).card}
  have hDB_meas : MeasurableSet DoubleBad := MeasurableSet.biUnion hcnt_bad fun C hC ↦
    let hCm := hmeas C (hsub hC.1)
    ((hdisj_meas C hCm).prod (hcount_meas C hCm)).congr (by ext p; simp [Set.mem_prod])
  have hcheb (C : Set α) (hC : C ∈ 𝒞_bad) : (1 / 2 : ℝ) ≤ Pn.real {y : Fin n → α |
      k₀ ≤ (Finset.univ.filter fun i : Fin n ↦ y i ∈ C).card} := by
    have hCm := hmeas C (hsub hC.1)
    let f : α → ℝ := C.indicator (1 : α → ℝ)
    have hf_mem : MemLp f 2 P := MemLp.of_bound (measurable_one.indicator hCm).aestronglyMeasurable
      1 (ae_of_all P fun z ↦ by dsimp [f]; by_cases hz : z ∈ C <;> simp [hz])
    have hf_int : ∫ z, f z ∂P = P.real C := by rw [integral_indicator_one hCm, Measure.real_def]
    have hvar_pi : Var[fun y : Fin n → α ↦ empiricalExpectation y f; Pn] ≤ P.real C / n := by
      rw [variance_empiricalExpectation_pi (κ := Fin n) (P := P) hf_mem, Fintype.card_fin]
      refine div_le_div_of_nonneg_right
        ((variance_le_expectation_sq (μ := P) hf_mem.aestronglyMeasurable).trans_eq ?_)
        (Nat.cast_nonneg n)
      change ∫ z, f z ^ 2 ∂P = P.real C
      rw [show (fun z ↦ f z ^ 2) = f by ext z; dsimp [f]; by_cases hz : z ∈ C <;> simp [hz], hf_int]
    have hmem_emp : MemLp (fun y : Fin n → α ↦ empiricalExpectation y f) 2 Pn :=
      memLp_empiricalExpectation (fun i ↦ measurable_pi_apply i)
        (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq) hf_mem
    have hmean : ∫ y : Fin n → α, empiricalExpectation y f ∂Pn = P.real C := by
      rw [integral_empiricalExpectation_pi (hf_mem.integrable one_le_two), hf_int]
    let failY : Set (Fin n → α) := {y | (Finset.univ.filter fun i : Fin n ↦ y i ∈ C).card < k₀}
    have hfail_sub : failY ⊆ {y : Fin n → α |
        P.real C / 2 ≤ |empiricalExpectation y f - ∫ z, empiricalExpectation z f ∂Pn|} :=
      fun y hy ↦ by
        have hemp_eq : empiricalExpectation y f =
            (n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ y i ∈ C).card : ℝ) := by
          rw [empiricalExpectation_def, Fintype.card_fin, Finset.card_filter, Nat.cast_sum]
          exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
            dsimp [f]; by_cases hi : y i ∈ C <;> simp [hi])
        have hemp_lt : empiricalExpectation y f < ε / 2 := (hemp_eq ▸ mul_lt_mul_of_pos_left
          (Nat.lt_ceil.mp hy) (inv_pos.mpr (Nat.cast_pos.mpr hn_pos))).trans_eq (by field_simp)
        rw [mem_ofPred_eq, hmean, abs_of_neg (by linarith [hC.2])]; linarith [hC.2]
    have hp_pos : 0 < P.real C := hε.trans hC.2
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hfail_sub).trans
      (meas_ge_le_variance_div_sq hmem_emp (half_pos hp_pos)))
    rw [← Measure.real_def,
      ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hreal
    have hvar_le : Var[fun y : Fin n → α ↦ empiricalExpectation y f; Pn] / (P.real C / 2) ^ 2 ≤
        1 / 2 := (div_le_div_of_nonneg_right hvar_pi (sq_nonneg _)).trans
      ((show (P.real C / n) / (P.real C / 2) ^ 2 = 4 / ((n : ℝ) * P.real C) by
        field_simp [hp_pos.ne', (Nat.cast_pos.mpr hn_pos).ne']; ring).trans_le
        ((div_le_div_of_nonneg_left (by norm_num) (mul_pos (Nat.cast_pos.mpr hn_pos) hε)
          (mul_le_mul_of_nonneg_left hC.2.le (by positivity))).trans
            ((div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hn_pos) hε)).mpr (by linarith))))
    rw [← show failYᶜ = {y : Fin n → α |
        k₀ ≤ (Finset.univ.filter fun i : Fin n ↦ y i ∈ C).card} by ext y; simp [failY],
      measureReal_compl ((hcount_meas C hCm).compl.congr (by ext y; simp [failY])),
      probReal_univ]; linarith
  have hlower : (1 / 2 : ℝ) * Pn.real Bad ≤ (Pn.prod Pn).real DoubleBad := by
    have hpt : ∀ x : Fin n → α, Bad.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) x ≤
        ∫⁻ y : Fin n → α, DoubleBad.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂Pn := fun x ↦ by
      by_cases hx : x ∈ Bad
      · obtain ⟨C, hC_bad, hdisj⟩ := mem_iUnion₂.mp hx
        have hhalf : (1 / 2 : ℝ≥0∞) ≤
            Pn {y : Fin n → α | k₀ ≤ (Finset.univ.filter fun i : Fin n ↦ y i ∈ C).card} := by
          simpa [Measure.real_def, ENNReal.ofReal_div_of_pos zero_lt_two] using
            ENNReal.ofReal_le_ofReal (hcheb C hC_bad)
        have hsub_y : {y : Fin n → α | k₀ ≤ (Finset.univ.filter fun i : Fin n ↦ y i ∈ C).card} ⊆
            {y : Fin n → α | (x, y) ∈ DoubleBad} :=
          fun y hy ↦ mem_iUnion₂.mpr ⟨C, hC_bad, hdisj, hy⟩
        have h_ind_eq : (fun y : Fin n → α ↦ DoubleBad.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
            {y : Fin n → α | (x, y) ∈ DoubleBad}.indicator (fun _ ↦ 1) := by
          ext y; by_cases hy : (x, y) ∈ DoubleBad <;> simp [hy]
        rw [indicator_of_mem hx, h_ind_eq]
        change 1 / 2 ≤ ∫⁻ y : Fin n → α,
          ((fun y : Fin n → α ↦ (x, y)) ⁻¹' DoubleBad).indicator (fun _ ↦ 1) y ∂Pn
        rw [lintegral_indicator_const (hDB_meas.preimage measurable_prodMk_left), one_mul]
        exact hhalf.trans (measure_mono hsub_y)
      · simp [hx]
    have hlint := lintegral_mono (μ := Pn) hpt
    have hprod_eq : (Pn.prod Pn) DoubleBad =
        ∫⁻ a : Fin n → α, ∫⁻ y : Fin n → α, DoubleBad.indicator (fun _ ↦ 1) (a, y) ∂Pn ∂Pn := by
      rw [← one_mul ((Pn.prod Pn) DoubleBad), ← lintegral_indicator_const hDB_meas]
      exact lintegral_prod (DoubleBad.indicator (fun _ ↦ (1 : ℝ≥0∞)))
        (measurable_const.indicator hDB_meas).aemeasurable
    rw [lintegral_indicator hBad_meas, setLIntegral_const, ← hprod_eq] at hlint
    have hreal := ENNReal.toReal_mono (measure_ne_top (Pn.prod Pn) DoubleBad) hlint
    rwa [ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
      show ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 by norm_num] at hreal
  have hupper : (Pn.prod Pn).real DoubleBad ≤
      (((2 * n + 1 : ℕ) : ℝ) ^ d) * Real.exp (-(Real.log 2 / 2) * (n : ℝ) * ε) := by
    let join : (Fin n → α) × (Fin n → α) → Fin (2 * n) → α := fun p k ↦
      if hk : k.1 < n then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - n, by omega⟩
    have hsum_pt (p : (Fin n → α) × (Fin n → α)) :
        (∑ σ : Fin n → Bool, DoubleBad.indicator (fun _ ↦ (1 : ℝ≥0∞)) (boolCoordSwap σ p)) ≤
          (((2 * n + 1 : ℕ) : ℝ≥0∞) ^ d) * (2 : ℝ≥0∞) ^ (n - k₀) := by
      let z := join p
      let sigSet := Finset.univ.filter fun σ ↦ boolCoordSwap σ p ∈ DoubleBad
      have hsum_eq : (∑ σ : Fin n → Bool,
          DoubleBad.indicator (fun _ ↦ (1 : ℝ≥0∞)) (boolCoordSwap σ p)) =
            (sigSet.card : ℝ≥0∞) := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun σ _ ↦ by
          by_cases h : boolCoordSwap σ p ∈ DoubleBad <;> simp [h]
      have hsig_sub : sigSet ⊆ (tupleTrace 𝒞 z).biUnion fun s ↦ Finset.univ.filter fun σ ↦
          (∀ i : Fin n, swapHalfIdx n (σ i) i ∉ s) ∧
          k₀ ≤ (Finset.univ.filter fun i : Fin n ↦ swapHalfIdx n (!σ i) i ∈ s).card :=
        fun σ hσ ↦ by
          obtain ⟨C, hC_bad, hdisj, hcard⟩ := mem_iUnion₂.mp (Finset.mem_filter.mp hσ).2
          let s := Finset.univ.filter fun j : Fin (2 * n) ↦ z j ∈ C
          refine Finset.mem_biUnion.mpr ⟨s, filter_mem_tupleTrace (hsub hC_bad.1) z,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hms ↦ ?_,
              hcard.trans (Finset.card_le_card fun i hi ↦ ?_)⟩⟩
          · have hz : z (swapHalfIdx n (σ i) i) = (boolCoordSwap σ p).1 i := by
              cases hsi : σ i <;> simp [z, join, swapHalfIdx, boolCoordSwap, hsi]
            exact Set.disjoint_left.mp hdisj (hz ▸ (Finset.mem_filter.mp hms).2) ⟨i, rfl⟩
          · have hz : z (swapHalfIdx n (!σ i) i) = (boolCoordSwap σ p).2 i := by
              cases hsi : σ i <;> simp [z, join, swapHalfIdx, boolCoordSwap, hsi]
            simpa [s, hz] using (Finset.mem_filter.mp hi).2
      rw [hsum_eq]
      exact_mod_cast (Finset.card_le_card hsig_sub).trans (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun s _ ↦ card_swap_avoiding_le s k₀).trans (by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact Nat.mul_le_mul_right _ (by simpa using hvc.card_tupleTrace_le_add_one_pow z))))
    have hlint_sum : (2 : ℝ≥0∞) ^ n * (Pn.prod Pn) DoubleBad ≤
        (((2 * n + 1 : ℕ) : ℝ≥0∞) ^ d) * (2 : ℝ≥0∞) ^ (n - k₀) := by
      have hterm (σ : Fin n → Bool) :
          ∫⁻ p, DoubleBad.indicator (fun _ ↦ (1 : ℝ≥0∞)) (boolCoordSwap σ p) ∂(Pn.prod Pn) =
          (Pn.prod Pn) DoubleBad := by
        rw [← lintegral_map (measurable_const.indicator hDB_meas) (mp_boolCoordSwap P σ).measurable,
          (mp_boolCoordSwap P σ).map_eq, lintegral_indicator hDB_meas, setLIntegral_one]
      have h1 := ((lintegral_finsetSum Finset.univ fun σ _ ↦
        (measurable_const.indicator hDB_meas).comp (mp_boolCoordSwap P σ).measurable).symm.trans_le
        ((lintegral_mono (μ := Pn.prod Pn) hsum_pt).trans_eq (by
          rw [lintegral_const, measure_univ, mul_one])))
      simpa [hterm, Finset.sum_const, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul] using h1
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (ENNReal.pow_ne_top (by simp))) hlint_sum
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ← Measure.real_def] at hreal
    have hpow : (2 : ℝ) ^ (n - k₀) / (2 : ℝ) ^ n = ((2 : ℝ) ^ k₀)⁻¹ := by
      rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ (n - k₀) * (2 : ℝ) ^ k₀ by
        rw [← pow_add, Nat.sub_add_cancel hk₀_le_n],
        div_mul_eq_div_div, div_self (pow_ne_zero _ two_ne_zero), one_div]
    have hexp_k : ((2 : ℝ) ^ k₀)⁻¹ ≤ Real.exp (-(Real.log 2 / 2) * (n : ℝ) * ε) := by
      rw [show (2 : ℝ) ^ k₀ = Real.exp ((k₀ : ℝ) * Real.log 2) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm], ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by have := Real.log_nonneg one_le_two; nlinarith)
    exact ((le_div_iff₀' (pow_pos zero_lt_two n)).mpr hreal).trans (by
      rw [mul_div_assoc, hpow]; exact mul_le_mul_of_nonneg_left hexp_k (by positivity))
  have hbad_le : Pn.real Bad ≤ δ := by linarith
  refine ⟨Badᶜ, hBad_meas.compl, by rw [measureReal_compl hBad_meas, probReal_univ]; linarith,
    fun x hx C hC hdisj ↦ ?_⟩
  by_contra! hgt
  obtain ⟨u, hu_mem, hu_ev⟩ := hlim C hC
  have hdisj_ev : ∀ᶠ k in atTop, Disjoint (u k) (Set.range x) :=
    (Filter.eventually_all.mpr fun i ↦ hu_ev (x i)).mono fun k hk ↦
      Set.disjoint_left.mpr fun _ hzu ⟨i, hix⟩ ↦
        Set.disjoint_left.mp hdisj ((hk i).mp (hix ▸ hzu)) ⟨i, rfl⟩
  have htend : Tendsto (fun k ↦ P.real (u k)) atTop (𝓝 (P.real C)) := by
    have hint_eq (S : Set α) (hS : MeasurableSet S) :
        P.real S = ∫ z, S.indicator (1 : α → ℝ) z ∂P := by
      rw [integral_indicator_one hS, Measure.real_def]
    simp_rw [hint_eq _ (hmeas _ (hsub (hu_mem _))), hint_eq C (hmeas C hC)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (measurable_one.indicator (hmeas _ (hsub (hu_mem k)))).aestronglyMeasurable)
      (integrable_const 1) (fun k ↦ ae_of_all P fun z ↦ by by_cases hz : z ∈ u k <;> simp [hz])
      (ae_of_all P fun z ↦ tendsto_const_nhds.congr' ((hu_ev z).mono fun k hk ↦ by
        by_cases hz : z ∈ C <;> simp [hz, hk]))
  obtain ⟨k, hk_disj, hk_mass⟩ := (hdisj_ev.and (htend.eventually (Ioi_mem_nhds hgt))).exists
  exact hx (mem_iUnion₂.mpr ⟨u k, ⟨hu_mem k, hk_mass⟩, hk_disj⟩)

end QuantileNetAndBEHW

end Papers.arxiv_2602_12534

end
