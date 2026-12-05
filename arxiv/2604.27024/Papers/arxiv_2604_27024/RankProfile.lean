module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madina Bazarova, Faruk Alpay,
   "Finite-Horizon First-Order Rank Profiles of Regular Languages", arXiv:2604.27024,
   https://arxiv.org/abs/2604.27024. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27024.ExactWord
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Lattice
import Mathlib.Data.List.TFAE

/-!
# Finite-Horizon Rank Profiles, Boundedness Theorems, Separators, and Refined Profiles

This module formalizes Section 3 (rank profiles, maximal obstruction, finite-horizon saturation,
monotonicity, complement invariance, and automaton defect form), Theorem 4.4 (universal
logarithmic upper bound), Section 5 (bounded profile and bounded separator theorems), and the
structural results of Section 9 (rank-size Pareto profiles, fragment profiles, and separator
defects) of Madina Bazarova and Faruk Alpay, *Finite-Horizon First-Order Rank Profiles of Regular
Languages* (`arXiv:2604.27024`).

## Main definitions

* `Papers.arxiv_2604_27024.foDistance`: first-order rank distance `δ_FO(u, v)`.
* `Papers.arxiv_2604_27024.rankProfile`: finite-horizon first-order rank profile `ρ_L(n)`
  (Definition 3.1, `def:rank-profile`).
* `Papers.arxiv_2604_27024.automatonDefect`: finite-horizon recognizer defect `Def_{q, n}^{α, F}`
  (Section 3.1).
* `Papers.arxiv_2604_27024.separatorProfile`: finite-horizon separator profile `σ_{K, H}(n)`
  (Definition 5.2, `def:separator-profile`).
* `Papers.arxiv_2604_27024.rankSizeFeasible`, `Papers.arxiv_2604_27024.sizeProfile`,
  `Papers.arxiv_2604_27024.paretoFrontier`: Section 9.1 rank-size Pareto profile.
* `Papers.arxiv_2604_27024.fragmentProfileSem`,
  `Papers.arxiv_2604_27024.fragmentProfileSyn`,
  `Papers.arxiv_2604_27024.fragmentProfileBool`: Section 9.2 fragment profiles.
* `Papers.arxiv_2604_27024.separatorDefect`: Section 9.3 separator defect `Def_{q, n}^{K, H}`.

## Main results

* `Papers.arxiv_2604_27024.rankProfile_eq_sSup_foDistance`: Proposition 3.2
  (`prop:max-obstruction`).
* `Papers.arxiv_2604_27024.rankProfile_le_tfae`: Proposition 3.3 (`prop:saturation`).
* `Papers.arxiv_2604_27024.rankProfile_mono`, `Papers.arxiv_2604_27024.rankProfile_compl`:
  monotonicity and complement invariance (Section 3).
* `Papers.arxiv_2604_27024.rankProfile_eq_sInf_automatonDefect_empty`,
  `Papers.arxiv_2604_27024.rankProfile_le_iff_ker_subset`: Section 3.1 defect and kernel forms.
* `Papers.arxiv_2604_27024.rankProfile_le_clog_add_four`,
  `Papers.arxiv_2604_27024.rankProfile_le_ceil_logb_add_four`: Theorem 4.4 (`thm:upper`).
* `Papers.arxiv_2604_27024.iSup_rankProfile_eq_iInf_quantifierRank`,
  `Papers.arxiv_2604_27024.iSup_rankProfile_lt_top_iff_foDefinable`: Theorem 5.1 (`thm:bounded`).
* `Papers.arxiv_2604_27024.iSup_separatorProfile_eq_iInf_quantifierRank`,
  `Papers.arxiv_2604_27024.iSup_separatorProfile_lt_top_iff_foSeparable`: Theorem 5.3
  (`thm:separator`).
* `Papers.arxiv_2604_27024.fragmentProfiles_eq_rankProfile_univ`: equality of semantic,
  syntactic, and Boolean profiles for full `FO[<]` (Section 9.2).
-/

public section

open FirstOrder Language Structure
open Cslib.Logic

namespace Papers.arxiv_2604_27024

universe u

section RankProfile

variable {α : Type u}

/-- First-order rank distance `δ_FO(u, v) = min {q ∈ ℕ : u ≢_q v}` between two words. -/
noncomputable def foDistance (u v : List α) : ℕ :=
  sInf {q : ℕ | ¬ foEquiv q u v}

/-- Distinct words are separated at quantifier rank at most `⌈log₂ |u|⌉ + 4`. -/
theorem not_foEquiv_of_ne {u v : List α} (hne : u ≠ v) :
    ¬ foEquiv (Nat.clog 2 u.length + 4) u v := by
  intro heq
  have hqr := quantifierRank_exactWordSentence_le_of_length_le (w := u) (n := u.length) le_rfl
  have hiff := heq.mem_language_iff hqr
  rw [mem_language_exactWordSentence_iff, mem_language_exactWordSentence_iff] at hiff
  exact hne (hiff.1 rfl).symm

/-- For distinct words `u ≠ v`, the set `{q | ¬ foEquiv q u v}` is nonempty. -/
theorem foDistance_set_nonempty {u v : List α} (hne : u ≠ v) :
    {q : ℕ | ¬ foEquiv q u v}.Nonempty :=
  ⟨Nat.clog 2 u.length + 4, not_foEquiv_of_ne hne⟩

/-- For distinct words `u ≠ v`, `u ≢_q v` iff `δ_FO(u, v) ≤ q`. -/
theorem not_foEquiv_iff_foDistance_le {u v : List α} (hne : u ≠ v) {q : ℕ} :
    ¬ foEquiv q u v ↔ foDistance u v ≤ q := by
  constructor
  · intro h
    exact Nat.sInf_le h
  · intro hle heq
    have hmem : ¬ foEquiv (foDistance u v) u v := Nat.sInf_mem (foDistance_set_nonempty hne)
    exact hmem (foEquiv_of_le hle heq)

/-- Symmetry of first-order rank distance. -/
theorem foDistance_symm (u v : List α) : foDistance u v = foDistance v u := by
  simp only [foDistance]
  congr 1
  ext q
  exact not_congr ⟨foEquiv_symm, foEquiv_symm⟩

/-- Upper bound `δ_FO(u, v) ≤ ⌈log₂ n⌉ + 4` whenever `u ≠ v` and `|u| ≤ n`. -/
theorem foDistance_le_clog_add_four {u v : List α} (hne : u ≠ v) {n : ℕ} (hu : u.length ≤ n) :
    foDistance u v ≤ Nat.clog 2 n + 4 := by
  refine (Nat.sInf_le (not_foEquiv_of_ne hne)).trans ?_
  have hmono : Nat.clog 2 u.length ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hu
  omega

/-- Definition 3.1 (`def:rank-profile`): the finite-horizon first-order rank profile `ρ_L(n)`. -/
noncomputable def rankProfile (L : _root_.Language α) (n : ℕ) : ℕ :=
  sInf {q : ℕ | ∀ u v : List α, u.length ≤ n → v.length ≤ n → u ∈ L → v ∉ L → ¬ foEquiv q u v}

/-- The defining set of `rankProfile L n` always contains `⌈log₂ n⌉ + 4`. -/
theorem mem_rankProfile_set_clog_add_four (L : _root_.Language α) (n : ℕ) :
    ∀ u v : List α, u.length ≤ n → v.length ≤ n → u ∈ L → v ∉ L →
      ¬ foEquiv (Nat.clog 2 n + 4) u v := by
  intro u v hu _ huL hvL
  have hne : u ≠ v := fun h => hvL (h ▸ huL)
  exact (not_foEquiv_iff_foDistance_le hne).2 (foDistance_le_clog_add_four hne hu)

/-- The defining set of `rankProfile L n` is nonempty for every language `L` and horizon `n`. -/
theorem rankProfile_set_nonempty (L : _root_.Language α) (n : ℕ) :
    {q : ℕ | ∀ u v : List α, u.length ≤ n → v.length ≤ n → u ∈ L → v ∉ L →
      ¬ foEquiv q u v}.Nonempty :=
  ⟨Nat.clog 2 n + 4, mem_rankProfile_set_clog_add_four L n⟩

/-- Characterization of `ρ_L(n) ≤ q`: rank `q` separates all accepted/rejected pairs of length
at most `n`. -/
theorem rankProfile_le_iff (L : _root_.Language α) (n q : ℕ) :
    rankProfile L n ≤ q ↔
      ∀ u v : List α, u.length ≤ n → v.length ≤ n → u ∈ L → v ∉ L → ¬ foEquiv q u v := by
  constructor
  · intro hle u v hu hv huL hvL heq
    exact Nat.sInf_mem (rankProfile_set_nonempty L n) u v hu hv huL hvL (foEquiv_of_le hle heq)
  · intro h
    exact Nat.sInf_le h

/-- If `L ∩ Σ^{≤ n} = ∅`, then `ρ_L(n) = 0` (Definition 3.1). -/
theorem rankProfile_eq_zero_of_empty {L : _root_.Language α} {n : ℕ}
    (h : ∀ w : List α, w.length ≤ n → w ∉ L) : rankProfile L n = 0 :=
  Nat.le_zero.1 ((rankProfile_le_iff L n 0).2 fun u _ hu _ huL _ => absurd huL (h u hu))

/-- If `Σ^{≤ n} ⊆ L`, then `ρ_L(n) = 0` (Definition 3.1). -/
theorem rankProfile_eq_zero_of_all {L : _root_.Language α} {n : ℕ}
    (h : ∀ w : List α, w.length ≤ n → w ∈ L) : rankProfile L n = 0 :=
  Nat.le_zero.1 ((rankProfile_le_iff L n 0).2 fun _ v _ hv _ hvL => absurd (h v hv) hvL)

/-- Monotonicity of the rank profile: `n₁ ≤ n₂ → ρ_L(n₁) ≤ ρ_L(n₂)` (Section 3). -/
theorem rankProfile_mono (L : _root_.Language α) : Monotone (rankProfile L) := by
  intro n₁ n₂ hle
  refine (rankProfile_le_iff L n₁ (rankProfile L n₂)).2 fun u v hu hv huL hvL => ?_
  exact (rankProfile_le_iff L n₂ (rankProfile L n₂)).1 le_rfl u v (hu.trans hle) (hv.trans hle)
    huL hvL

/-- Complement invariance of the rank profile: `ρ_{Σ* \ L}(n) = ρ_L(n)` (Section 3). -/
theorem rankProfile_compl (L : _root_.Language α) (n : ℕ) :
    rankProfile Lᶜ n = rankProfile L n := by
  refine le_antisymm ?_ ?_
  · refine (rankProfile_le_iff Lᶜ n (rankProfile L n)).2 fun u v hu hv huL hvL heq => ?_
    have hvL' : v ∈ L := not_not.1 hvL
    exact (rankProfile_le_iff L n (rankProfile L n)).1 le_rfl v u hv hu hvL' huL (foEquiv_symm heq)
  · refine (rankProfile_le_iff L n (rankProfile Lᶜ n)).2 fun u v hu hv huL hvL heq => ?_
    have huL' : u ∉ Lᶜ := fun h => h huL
    exact (rankProfile_le_iff Lᶜ n (rankProfile Lᶜ n)).1 le_rfl v u hv hu hvL huL'
      (foEquiv_symm heq)

/-- Proposition 3.2 (`prop:max-obstruction`): `ρ_L(n)` equals the maximum first-order rank
distance `δ_FO(u, v)` over all accepted/rejected pairs `(u, v)` of length at most `n` (with
maximum `0` if the set of pairs is empty). -/
theorem rankProfile_eq_sSup_foDistance (L : _root_.Language α) (n : ℕ) :
    rankProfile L n =
      sSup {d : ℕ | ∃ u v : List α, u.length ≤ n ∧ v.length ≤ n ∧ u ∈ L ∧ v ∉ L ∧
        d = foDistance u v} := by
  set S : Set ℕ :=
    {d : ℕ | ∃ u v : List α, u.length ≤ n ∧ v.length ≤ n ∧ u ∈ L ∧ v ∉ L ∧ d = foDistance u v}
  have hbdd : BddAbove S := by
    refine ⟨Nat.clog 2 n + 4, ?_⟩
    rintro d ⟨u, v, hu, _, huL, hvL, rfl⟩
    exact foDistance_le_clog_add_four (fun h : u = v => hvL (h ▸ huL)) hu
  refine le_antisymm ?_ ?_
  · refine (rankProfile_le_iff L n (sSup S)).2 fun u v hu hv huL hvL => ?_
    have hne : u ≠ v := fun h => hvL (h ▸ huL)
    exact (not_foEquiv_iff_foDistance_le hne).2
      (le_csSup hbdd ⟨u, v, hu, hv, huL, hvL, rfl⟩)
  · by_cases hS : S.Nonempty
    · refine csSup_le hS ?_
      rintro d ⟨u, v, hu, hv, huL, hvL, rfl⟩
      have hne : u ≠ v := fun h => hvL (h ▸ huL)
      exact (not_foEquiv_iff_foDistance_le hne).1
        ((rankProfile_le_iff L n (rankProfile L n)).1 le_rfl u v hu hv huL hvL)
    · rw [Set.not_nonempty_iff_eq_empty.1 hS, csSup_empty]
      exact Nat.zero_le _

/-- Proposition 3.3 (`prop:saturation`): finite-horizon saturation characterization of
`ρ_L(n) ≤ q`. -/
theorem rankProfile_le_tfae [Finite α] (L : _root_.Language α) (n q : ℕ) :
    List.TFAE
      [rankProfile L n ≤ q,
       ∀ u v : List α, u.length ≤ n → v.length ≤ n → foEquiv q u v → (u ∈ L ↔ v ∈ L),
       ∃ φ : (WordMSO.wordLanguage α).Sentence,
         FO.quantifierRank φ ≤ q ∧
           ∀ w : List α, w.length ≤ n → (w ∈ WordMSO.WordFO.language φ ↔ w ∈ L)] := by
  tfae_have 1 → 2 := by
    intro hle u v hu hv heq
    have hsep := (rankProfile_le_iff L n q).1 hle
    constructor
    · intro huL
      by_contra hvL
      exact hsep u v hu hv huL hvL heq
    · intro hvL
      by_contra huL
      exact hsep v u hv hu hvL huL (foEquiv_symm heq)
  tfae_have 2 → 3 := by
    intro hsat
    let S : Set (FO.RankType (WordMSO.wordLanguage α) q 0) :=
      {T | ∃ u ∈ L, u.length ≤ n ∧ WordMSO.wordRankType q u Fin.elim0 = T}
    let φ : (WordMSO.wordLanguage α).Sentence :=
      BoundedFormula.iSup fun T : S => FO.hintikka T.1
    refine ⟨φ, FO.quantifierRank_iSup_le fun T => FO.quantifierRank_hintikka_le T.1, ?_⟩
    intro w hw
    let : (WordMSO.wordLanguage α).Structure (Fin w.length) := WordMSO.wordStructure w
    change BoundedFormula.Realize φ default default ↔ w ∈ L
    rw [Subsingleton.elim (default : Fin 0 → Fin w.length) Fin.elim0]
    simp only [φ, BoundedFormula.realize_iSup, Subtype.exists]
    constructor
    · rintro ⟨T, ⟨u, huL, hu, rfl⟩, hreal⟩
      have hty : WordMSO.wordRankType q w Fin.elim0 = WordMSO.wordRankType q u Fin.elim0 := by
        rw [WordMSO.wordRankType_eq_rankType q w Fin.elim0]
        exact (@FO.realize_hintikka (WordMSO.wordLanguage α) (Fin w.length)
          (WordMSO.wordStructure w) _ q 0 (WordMSO.wordRankType q u Fin.elim0) Fin.elim0).1 hreal
      exact (hsat w u hw hu (foEquiv_iff_wordRankType_eq.2 hty)).2 huL
    · intro hwL
      refine ⟨WordMSO.wordRankType q w Fin.elim0, ⟨w, hwL, hw, rfl⟩, ?_⟩
      refine (@FO.realize_hintikka (WordMSO.wordLanguage α) (Fin w.length)
        (WordMSO.wordStructure w) _ q 0 (WordMSO.wordRankType q w Fin.elim0) Fin.elim0).2 ?_
      exact (WordMSO.wordRankType_eq_rankType q w Fin.elim0).symm
  tfae_have 3 → 1 := by
    rintro ⟨φ, hqr, hclass⟩
    refine (rankProfile_le_iff L n q).2 fun u v hu hv huL hvL heq => ?_
    have huφ : u ∈ WordMSO.WordFO.language φ := (hclass u hu).2 huL
    have hvφ : v ∈ WordMSO.WordFO.language φ := (heq.mem_language_iff hqr).1 huφ
    exact hvL ((hclass v hv).1 hvφ)
  tfae_finish

/-- Proposition 3.3 (`prop:saturation`, (i) ↔ (ii)): `ρ_L(n) ≤ q` iff `L ∩ Σ^{≤ n}` is saturated
under `≡_q`. -/
theorem rankProfile_le_iff_saturated [Finite α] (L : _root_.Language α) (n q : ℕ) :
    rankProfile L n ≤ q ↔
      ∀ u v : List α, u.length ≤ n → v.length ≤ n → foEquiv q u v → (u ∈ L ↔ v ∈ L) :=
  (rankProfile_le_tfae L n q).out 1 2

/-- Proposition 3.3 (`prop:saturation`, (i) ↔ (iii)): `ρ_L(n) ≤ q` iff an `FO[<]` sentence of
rank at most `q` classifies `L` on `Σ^{≤ n}`. -/
theorem rankProfile_le_iff_exists_sentence [Finite α] (L : _root_.Language α) (n q : ℕ) :
    rankProfile L n ≤ q ↔
      ∃ φ : (WordMSO.wordLanguage α).Sentence,
        FO.quantifierRank φ ≤ q ∧
          ∀ w : List α, w.length ≤ n → (w ∈ WordMSO.WordFO.language φ ↔ w ∈ L) :=
  (rankProfile_le_tfae L n q).out 1 3

/-- Theorem 4.4 (`thm:upper`): universal logarithmic upper bound `ρ_L(n) ≤ ⌈log₂ n⌉ + 4`
for every language `L` and horizon `n`. -/
theorem rankProfile_le_clog_add_four (L : _root_.Language α) (n : ℕ) :
    rankProfile L n ≤ Nat.clog 2 n + 4 :=
  (rankProfile_le_iff L n (Nat.clog 2 n + 4)).2 (mem_rankProfile_set_clog_add_four L n)

/-- Bridge between `Nat.clog 2 n` and `⌈Real.logb 2 n⌉₊` for `n ≥ 1`. -/
theorem clog_two_eq_natCeil_logb {n : ℕ} (hn : 1 ≤ n) :
    Nat.clog 2 n = ⌈Real.logb 2 (n : ℝ)⌉₊ := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1lt2 : (1 : ℝ) < 2 := by norm_num
  refine le_antisymm ?_ ?_
  · rw [Nat.clog_le_iff_le_pow (by omega)]
    have hceil : Real.logb 2 (n : ℝ) ≤ (⌈Real.logb 2 (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (⌈Real.logb 2 (n : ℝ)⌉₊ : ℝ) := by
      calc
        (n : ℝ) = (2 : ℝ) ^ Real.logb 2 (n : ℝ) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hn0).symm
        _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 (n : ℝ)⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
    rw [Real.rpow_natCast] at hpow
    exact_mod_cast hpow
  · refine Nat.ceil_le.2 ?_
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by
      exact_mod_cast Nat.le_pow_clog (show 1 < 2 by omega) n
    calc
      Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 n)) :=
        Real.logb_le_logb_of_le h1lt2 hn0 hpow
      _ = (Nat.clog 2 n : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one h1lt2, mul_one]

/-- Theorem 4.4 (`thm:upper`, real-logarithm form): for every `n ≥ 1`,
`ρ_L(n) ≤ ⌈log₂ n⌉ + 4`. -/
theorem rankProfile_le_ceil_logb_add_four (L : _root_.Language α) {n : ℕ} (hn : 1 ≤ n) :
    rankProfile L n ≤ ⌈Real.logb 2 (n : ℝ)⌉₊ + 4 := by
  rw [← clog_two_eq_natCeil_logb hn]
  exact rankProfile_le_clog_add_four L n

/-- Section 3.1: the finite-horizon automaton defect `Def_{q, n}^{α, F}` for a monoid recognizer
`αhom : FreeMonoid α →* M` with accepting set `F ⊆ M`. -/
def automatonDefect {M : Type*} [Monoid M] (αhom : FreeMonoid α →* M) (F : Set M)
    (q n : ℕ) : Set (M × M) :=
  {p | p.1 ∈ F ∧ p.2 ∉ F ∧
    ∃ u v : List α, u.length ≤ n ∧ v.length ≤ n ∧
      αhom (FreeMonoid.ofList u) = p.1 ∧ αhom (FreeMonoid.ofList v) = p.2 ∧ foEquiv q u v}

/-- Section 3.1: `ρ_L(n) = min {q | Def_{q, n}^{α, F} = ∅}` for any recognizer `(αhom, F)` of
`L`. -/
theorem rankProfile_eq_sInf_automatonDefect_empty {M : Type*} [Monoid M]
    (αhom : FreeMonoid α →* M) (F : Set M) {L : _root_.Language α}
    (hL : (αhom ∘ FreeMonoid.ofList) ⁻¹' F = L) (n : ℕ) :
    rankProfile L n = sInf {q : ℕ | automatonDefect αhom F q n = ∅} := by
  have hset : {q : ℕ | ∀ u v : List α, u.length ≤ n → v.length ≤ n → u ∈ L → v ∉ L →
      ¬ foEquiv q u v} = {q : ℕ | automatonDefect αhom F q n = ∅} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.eq_empty_iff_forall_notMem, automatonDefect, Prod.forall]
    constructor
    · rintro h m₀ m₁ ⟨hm₀, hm₁, u, v, hu, hv, rfl, rfl, heq⟩
      have huL : u ∈ L := by rw [← hL]; exact hm₀
      have hvL : v ∉ L := by rw [← hL]; exact hm₁
      exact h u v hu hv huL hvL heq
    · intro h u v hu hv huL hvL heq
      have hm₀ : αhom (FreeMonoid.ofList u) ∈ F := by rw [← hL] at huL; exact huL
      have hm₁ : αhom (FreeMonoid.ofList v) ∉ F := by rw [← hL] at hvL; exact hvL
      exact h _ _ ⟨hm₀, hm₁, u, v, hu, hv, rfl, rfl, heq⟩
  rw [rankProfile, hset]

/-- Section 3.1 (kernel inclusion form): `ρ_L(n) ≤ q` iff `Ker(π_q) ∩ (Σ^{≤ n} × Σ^{≤ n})` is
contained in the kernel of the accepting indicator `1_F ∘ αhom`. -/
theorem rankProfile_le_iff_ker_subset [Finite α] {M : Type*} [Monoid M]
    (αhom : FreeMonoid α →* M) (F : Set M) {L : _root_.Language α}
    (hL : (αhom ∘ FreeMonoid.ofList) ⁻¹' F = L) (n q : ℕ) :
    rankProfile L n ≤ q ↔
      ∀ u v : List α, u.length ≤ n → v.length ≤ n →
        (foEquivCon α q).mk' (FreeMonoid.ofList u) = (foEquivCon α q).mk' (FreeMonoid.ofList v) →
          (αhom (FreeMonoid.ofList u) ∈ F ↔ αhom (FreeMonoid.ofList v) ∈ F) := by
  rw [rankProfile_le_iff_saturated]
  refine forall_congr' fun u => forall_congr' fun v =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [foEquivCon_mk'_eq_iff, ← hL]
  rfl

end RankProfile

section BoundedAndSeparator

variable {α : Type u}

/-- Theorem 5.1 (`thm:bounded`, exact `ℕ∞` equality): the supremum of the finite-horizon rank
profile equals the minimum quantifier rank of a global `FO[<]` definition of `L` (and `⊤` when `L`
is not `FO[<]`-definable). -/
theorem iSup_rankProfile_eq_iInf_quantifierRank [Finite α] (L : _root_.Language α) :
    (⨆ n : ℕ, (rankProfile L n : ℕ∞)) =
      ⨅ (φ : (WordMSO.wordLanguage α).Sentence) (_ : WordMSO.WordFO.language φ = L),
        (FO.quantifierRank φ : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n => le_iInf fun φ => le_iInf fun hφ => ?_
    have hle : rankProfile L n ≤ FO.quantifierRank φ :=
      (rankProfile_le_iff_exists_sentence L n (FO.quantifierRank φ)).2
        ⟨φ, le_rfl, fun w _ => by rw [hφ]⟩
    exact_mod_cast hle
  · cases htop : (⨆ n : ℕ, (rankProfile L n : ℕ∞)) with
    | top => exact le_top
    | coe q =>
      have hq : ∀ n : ℕ, rankProfile L n ≤ q := fun n => by
        have hle : (rankProfile L n : ℕ∞) ≤ (q : ℕ∞) :=
          htop ▸ le_iSup (fun m => (rankProfile L m : ℕ∞)) n
        exact_mod_cast hle
      have hsat : ∀ u v : List α, foEquiv q u v → (u ∈ L ↔ v ∈ L) := by
        intro u v heq
        exact (rankProfile_le_iff_saturated L (max u.length v.length) q).1
          (hq (max u.length v.length)) u v (le_max_left _ _) (le_max_right _ _) heq
      let S : Set (FO.RankType (WordMSO.wordLanguage α) q 0) :=
        {T | ∃ u ∈ L, WordMSO.wordRankType q u Fin.elim0 = T}
      let φ : (WordMSO.wordLanguage α).Sentence :=
        BoundedFormula.iSup fun T : S => FO.hintikka T.1
      have hφ_lang : WordMSO.WordFO.language φ = L := by
        ext w
        let : (WordMSO.wordLanguage α).Structure (Fin w.length) := WordMSO.wordStructure w
        change BoundedFormula.Realize φ default default ↔ w ∈ L
        rw [Subsingleton.elim (default : Fin 0 → Fin w.length) Fin.elim0]
        simp only [φ, BoundedFormula.realize_iSup, Subtype.exists]
        constructor
        · rintro ⟨T, ⟨u, huL, rfl⟩, hreal⟩
          have hty : WordMSO.wordRankType q w Fin.elim0 = WordMSO.wordRankType q u Fin.elim0 := by
            rw [WordMSO.wordRankType_eq_rankType q w Fin.elim0]
            exact (@FO.realize_hintikka (WordMSO.wordLanguage α) (Fin w.length)
              (WordMSO.wordStructure w) _ q 0 (WordMSO.wordRankType q u Fin.elim0) Fin.elim0).1
                hreal
          exact (hsat w u (foEquiv_iff_wordRankType_eq.2 hty)).2 huL
        · intro hwL
          refine ⟨WordMSO.wordRankType q w Fin.elim0, ⟨w, hwL, rfl⟩, ?_⟩
          refine (@FO.realize_hintikka (WordMSO.wordLanguage α) (Fin w.length)
            (WordMSO.wordStructure w) _ q 0 (WordMSO.wordRankType q w Fin.elim0) Fin.elim0).2 ?_
          exact (WordMSO.wordRankType_eq_rankType q w Fin.elim0).symm
      have hφ_qr : FO.quantifierRank φ ≤ q :=
        FO.quantifierRank_iSup_le fun T => FO.quantifierRank_hintikka_le T.1
      exact (iInf₂_le φ hφ_lang).trans (by exact_mod_cast hφ_qr)

/-- Theorem 5.1 (`thm:bounded`, boundedness equivalence): `sup_n ρ_L(n) < ∞` iff `L` is
`FO[<]`-definable. -/
theorem iSup_rankProfile_lt_top_iff_foDefinable [Finite α] (L : _root_.Language α) :
    (⨆ n : ℕ, (rankProfile L n : ℕ∞)) < ⊤ ↔ WordMSO.FODefinable L := by
  rw [iSup_rankProfile_eq_iInf_quantifierRank, WordMSO.foDefinable_iff_exists_sentence]
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have htop : (⨅ (φ : (WordMSO.wordLanguage α).Sentence)
        (_ : WordMSO.WordFO.language φ = L), (FO.quantifierRank φ : ℕ∞)) = ⊤ :=
      le_antisymm le_top (le_iInf fun φ => le_iInf fun hφ => absurd hφ (hno φ))
    exact hlt.ne htop
  · rintro ⟨φ, hφ⟩
    exact lt_of_le_of_lt (iInf₂_le φ hφ) (ENat.natCast_lt_top _)

/-- Boundedness of `rankProfile L` as an explicit natural-number bound is equivalent to
`FO[<]`-definability (Theorem 5.1). -/
theorem exists_bound_rankProfile_iff_foDefinable [Finite α] (L : _root_.Language α) :
    (∃ B : ℕ, ∀ n : ℕ, rankProfile L n ≤ B) ↔ WordMSO.FODefinable L := by
  rw [← iSup_rankProfile_lt_top_iff_foDefinable]
  constructor
  · rintro ⟨B, hB⟩
    have hle : (⨆ n : ℕ, (rankProfile L n : ℕ∞)) ≤ (B : ℕ∞) :=
      iSup_le fun n => by exact_mod_cast hB n
    exact lt_of_le_of_lt hle (ENat.natCast_lt_top B)
  · intro hlt
    cases h : (⨆ n : ℕ, (rankProfile L n : ℕ∞)) with
    | top => exact absurd h hlt.ne
    | coe B =>
      refine ⟨B, fun n => ?_⟩
      have hle : (rankProfile L n : ℕ∞) ≤ (B : ℕ∞) :=
        h ▸ le_iSup (fun m => (rankProfile L m : ℕ∞)) n
      exact_mod_cast hle

/-- Definition 5.2 (`def:separator-profile`): the finite-horizon separator profile `σ_{K, H}(n)`
of two languages `K, H ⊆ Σ*`. -/
noncomputable def separatorProfile (K H : _root_.Language α) (n : ℕ) : ℕ :=
  sInf {q : ℕ | ∀ u ∈ K, ∀ v ∈ H, u.length ≤ n → v.length ≤ n → ¬ foEquiv q u v}

/-- For disjoint `K` and `H`, the defining set of `separatorProfile K H n` is nonempty. -/
theorem separatorProfile_set_nonempty {K H : _root_.Language α} (hdisj : Disjoint K H) (n : ℕ) :
    {q : ℕ | ∀ u ∈ K, ∀ v ∈ H, u.length ≤ n → v.length ≤ n → ¬ foEquiv q u v}.Nonempty := by
  refine ⟨Nat.clog 2 n + 4, fun u huK v hvH hu _ => ?_⟩
  have hne : u ≠ v := fun h => Set.disjoint_left.1 hdisj huK (h ▸ hvH)
  exact (not_foEquiv_iff_foDistance_le hne).2 (foDistance_le_clog_add_four hne hu)

/-- Characterization of `σ_{K, H}(n) ≤ q` for disjoint `K, H`. -/
theorem separatorProfile_le_iff {K H : _root_.Language α} (hdisj : Disjoint K H) (n q : ℕ) :
    separatorProfile K H n ≤ q ↔
      ∀ u ∈ K, ∀ v ∈ H, u.length ≤ n → v.length ≤ n → ¬ foEquiv q u v := by
  constructor
  · intro hle u huK v hvH hu hv heq
    exact Nat.sInf_mem (separatorProfile_set_nonempty hdisj n) u huK v hvH hu hv
      (foEquiv_of_le hle heq)
  · intro h
    exact Nat.sInf_le h

/-- Monotonicity of `separatorProfile` for disjoint `K, H`. -/
theorem separatorProfile_mono {K H : _root_.Language α} (hdisj : Disjoint K H) :
    Monotone (separatorProfile K H) := by
  intro n₁ n₂ hle
  refine (separatorProfile_le_iff hdisj n₁ (separatorProfile K H n₂)).2
    fun u huK v hvH hu hv => ?_
  exact (separatorProfile_le_iff hdisj n₂ (separatorProfile K H n₂)).1 le_rfl
    u huK v hvH (hu.trans hle) (hv.trans hle)

/-- `σ_{K, Kᶜ}(n) = ρ_K(n)`. -/
theorem separatorProfile_compl_eq_rankProfile (L : _root_.Language α) (n : ℕ) :
    separatorProfile L Lᶜ n = rankProfile L n := by
  refine le_antisymm ?_ ?_
  · refine (separatorProfile_le_iff disjoint_compl_right n (rankProfile L n)).2
      fun u huL v hvL hu hv => ?_
    exact (rankProfile_le_iff L n (rankProfile L n)).1 le_rfl u v hu hv huL hvL
  · refine (rankProfile_le_iff L n (separatorProfile L Lᶜ n)).2 fun u v hu hv huL hvL => ?_
    exact (separatorProfile_le_iff disjoint_compl_right n (separatorProfile L Lᶜ n)).1 le_rfl
      u huL v hvL hu hv

/-- Two languages `K, H` are `FO[<]`-separable if there is an `FO[<]` sentence `ψ` containing `K`
and disjoint from `H` (Theorem 5.3). -/
def FOSeparable (K H : _root_.Language α) : Prop :=
  ∃ ψ : (WordMSO.wordLanguage α).Sentence,
    K ≤ WordMSO.WordFO.language ψ ∧ Disjoint H (WordMSO.WordFO.language ψ)

/-- Semantic characterization of `FO[<]`-separability (Definition / Theorem 5.3). -/
theorem foSeparable_iff {K H : _root_.Language α} :
    FOSeparable K H ↔
      ∃ ψ : (WordMSO.wordLanguage α).Sentence,
        K ≤ WordMSO.WordFO.language ψ ∧ Disjoint H (WordMSO.WordFO.language ψ) := by
  rfl

/-- Any two `FO[<]`-separable languages are necessarily disjoint. -/
theorem FOSeparable.disjoint {K H : _root_.Language α} (h : FOSeparable K H) : Disjoint K H := by
  obtain ⟨_, hK, hH⟩ := h
  exact (hH.mono_right hK).symm

/-- Theorem 5.3 (`thm:separator`, exact `ℕ∞` equality): for disjoint `K, H`, the supremum of
`σ_{K, H}(n)` equals the minimum quantifier rank of an `FO[<]` separator of `K` and `H` (and `⊤`
if none exists). -/
theorem iSup_separatorProfile_eq_iInf_quantifierRank [Finite α]
    {K H : _root_.Language α} (hdisj : Disjoint K H) :
    (⨆ n : ℕ, (separatorProfile K H n : ℕ∞)) =
      ⨅ (ψ : (WordMSO.wordLanguage α).Sentence)
        (_ : K ≤ WordMSO.WordFO.language ψ ∧ Disjoint H (WordMSO.WordFO.language ψ)),
        (FO.quantifierRank ψ : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n => le_iInf fun ψ => le_iInf fun ⟨hK, hH⟩ => ?_
    have hle : separatorProfile K H n ≤ FO.quantifierRank ψ := by
      refine (separatorProfile_le_iff hdisj n (FO.quantifierRank ψ)).2
        fun u huK v hvH _ _ heq => ?_
      have huψ : u ∈ WordMSO.WordFO.language ψ := hK huK
      have hvψ : v ∈ WordMSO.WordFO.language ψ := (heq.mem_language_iff le_rfl).1 huψ
      exact Set.disjoint_left.1 hH hvH hvψ
    exact_mod_cast hle
  · cases htop : (⨆ n : ℕ, (separatorProfile K H n : ℕ∞)) with
    | top => exact le_top
    | coe q =>
      have hq : ∀ n : ℕ, separatorProfile K H n ≤ q := fun n => by
        have hle : (separatorProfile K H n : ℕ∞) ≤ (q : ℕ∞) :=
          htop ▸ le_iSup (fun m => (separatorProfile K H m : ℕ∞)) n
        exact_mod_cast hle
      have hsep : ∀ u ∈ K, ∀ v ∈ H, ¬ foEquiv q u v := by
        intro u huK v hvH
        exact (separatorProfile_le_iff hdisj (max u.length v.length) q).1
          (hq (max u.length v.length)) u huK v hvH (le_max_left _ _) (le_max_right _ _)
      let S : Set (FO.RankType (WordMSO.wordLanguage α) q 0) :=
        {T | ∃ u ∈ K, WordMSO.wordRankType q u Fin.elim0 = T}
      let ψ : (WordMSO.wordLanguage α).Sentence :=
        BoundedFormula.iSup fun T : S => FO.hintikka T.1
      have hψ_K : K ≤ WordMSO.WordFO.language ψ := by
        intro w hwK
        let : (WordMSO.wordLanguage α).Structure (Fin w.length) := WordMSO.wordStructure w
        change BoundedFormula.Realize ψ default default
        rw [Subsingleton.elim (default : Fin 0 → Fin w.length) Fin.elim0]
        simp only [ψ, BoundedFormula.realize_iSup, Subtype.exists]
        refine ⟨WordMSO.wordRankType q w Fin.elim0, ⟨w, hwK, rfl⟩, ?_⟩
        refine (@FO.realize_hintikka (WordMSO.wordLanguage α) (Fin w.length)
          (WordMSO.wordStructure w) _ q 0 (WordMSO.wordRankType q w Fin.elim0) Fin.elim0).2 ?_
        exact (WordMSO.wordRankType_eq_rankType q w Fin.elim0).symm
      have hψ_H : Disjoint H (WordMSO.WordFO.language ψ) := by
        refine Set.disjoint_left.2 fun v hvH hvψ => ?_
        let : (WordMSO.wordLanguage α).Structure (Fin v.length) := WordMSO.wordStructure v
        change BoundedFormula.Realize ψ default default at hvψ
        rw [Subsingleton.elim (default : Fin 0 → Fin v.length) Fin.elim0] at hvψ
        simp only [ψ, BoundedFormula.realize_iSup, Subtype.exists] at hvψ
        obtain ⟨T, ⟨u, huK, rfl⟩, hreal⟩ := hvψ
        have hty : WordMSO.wordRankType q v Fin.elim0 = WordMSO.wordRankType q u Fin.elim0 := by
          rw [WordMSO.wordRankType_eq_rankType q v Fin.elim0]
          exact (@FO.realize_hintikka (WordMSO.wordLanguage α) (Fin v.length)
            (WordMSO.wordStructure v) _ q 0 (WordMSO.wordRankType q u Fin.elim0) Fin.elim0).1
              hreal
        exact hsep u huK v hvH (foEquiv_symm (foEquiv_iff_wordRankType_eq.2 hty))
      have hψ_qr : FO.quantifierRank ψ ≤ q :=
        FO.quantifierRank_iSup_le fun T => FO.quantifierRank_hintikka_le T.1
      exact (iInf₂_le ψ ⟨hψ_K, hψ_H⟩).trans (by exact_mod_cast hψ_qr)

/-- Theorem 5.3 (`thm:separator`, boundedness equivalence): for disjoint `K, H`,
`sup_n σ_{K, H}(n) < ∞` iff `K` and `H` are `FO[<]`-separable. -/
theorem iSup_separatorProfile_lt_top_iff_foSeparable [Finite α]
    {K H : _root_.Language α} (hdisj : Disjoint K H) :
    (⨆ n : ℕ, (separatorProfile K H n : ℕ∞)) < ⊤ ↔ FOSeparable K H := by
  rw [iSup_separatorProfile_eq_iInf_quantifierRank hdisj, FOSeparable]
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have htop : (⨅ (ψ : (WordMSO.wordLanguage α).Sentence)
        (_ : K ≤ WordMSO.WordFO.language ψ ∧ Disjoint H (WordMSO.WordFO.language ψ)),
        (FO.quantifierRank ψ : ℕ∞)) = ⊤ :=
      le_antisymm le_top (le_iInf fun ψ => le_iInf fun ⟨hK, hH⟩ => absurd hH (hno ψ hK))
    exact hlt.ne htop
  · rintro ⟨ψ, hK, hH⟩
    exact lt_of_le_of_lt (iInf₂_le ψ ⟨hK, hH⟩) (ENat.natCast_lt_top _)

end BoundedAndSeparator

section FurtherDirections

variable {α : Type u}

/-- Section 9.1: the finite-horizon rank-size feasible set `𝒫_L(n)` of pairs `(q, s)` achievable
by an `FO[<]` sentence classifying `L` on `Σ^{≤ n}`. -/
def rankSizeFeasible (L : _root_.Language α) (n : ℕ) : Set (ℕ × ℕ) :=
  {p | ∃ φ : (WordMSO.wordLanguage α).Sentence,
    FO.quantifierRank φ ≤ p.1 ∧ formulaSize φ ≤ p.2 ∧
      ∀ w : List α, w.length ≤ n → (w ∈ WordMSO.WordFO.language φ ↔ w ∈ L)}

/-- Section 9.1: the finite-horizon size profile `s_L(n)`. -/
noncomputable def sizeProfile (L : _root_.Language α) (n : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ q : ℕ, (q, s) ∈ rankSizeFeasible L n}

/-- Section 9.1: the Pareto frontier `Min 𝒫_L(n)` of minimal rank-size pairs. -/
def paretoFrontier (L : _root_.Language α) (n : ℕ) : Set (ℕ × ℕ) :=
  {p ∈ rankSizeFeasible L n |
    ¬ ∃ p' ∈ rankSizeFeasible L n, p'.1 ≤ p.1 ∧ p'.2 ≤ p.2 ∧ p' ≠ p}

/-- Section 9.1: the rank profile is the rank projection of `𝒫_L(n)`. -/
theorem rankProfile_eq_sInf_rankSizeFeasible [Finite α] (L : _root_.Language α) (n : ℕ) :
    rankProfile L n = sInf {q : ℕ | ∃ s : ℕ, (q, s) ∈ rankSizeFeasible L n} := by
  have hmem : ∀ q : ℕ, (∃ s : ℕ, (q, s) ∈ rankSizeFeasible L n) ↔ rankProfile L n ≤ q := by
    intro q
    rw [rankProfile_le_iff_exists_sentence L n q]
    constructor
    · rintro ⟨_, φ, hqr, _, hclass⟩
      exact ⟨φ, hqr, hclass⟩
    · rintro ⟨φ, hqr, hclass⟩
      exact ⟨formulaSize φ, φ, hqr, le_rfl, hclass⟩
  have hne : {q : ℕ | ∃ s : ℕ, (q, s) ∈ rankSizeFeasible L n}.Nonempty :=
    ⟨rankProfile L n, (hmem (rankProfile L n)).2 le_rfl⟩
  refine le_antisymm ?_ ?_
  · exact (hmem _).1 (Nat.sInf_mem hne)
  · exact Nat.sInf_le ((hmem (rankProfile L n)).2 le_rfl)

/-- Every feasible rank-size pair `(q, s) ∈ 𝒫_L(n)` satisfies `ρ_L(n) ≤ q` (Section 9.1). -/
theorem rankProfile_le_of_mem_rankSizeFeasible [Finite α] {L : _root_.Language α} {n q s : ℕ}
    (hp : (q, s) ∈ rankSizeFeasible L n) : rankProfile L n ≤ q := by
  obtain ⟨φ, hqr, _, hclass⟩ := hp
  exact (rankProfile_le_iff_exists_sentence L n q).2 ⟨φ, hqr, hclass⟩

/-- Section 9.1: for `|Σ| ≥ 2` and `n ≥ 1`, the exact-word disjunction yields a feasible pair
`(⌈log₂ n⌉ + 4, 488 n^2 |Σ|^n) ∈ 𝒫_L(n)`. -/
theorem horizonClassifier_mem_rankSizeFeasible [Fintype α] (hcard : 2 ≤ Fintype.card α)
    (L : _root_.Language α) {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n + 4, 488 * n ^ 2 * (Fintype.card α) ^ n) ∈ rankSizeFeasible L n :=
  ⟨horizonClassifierSentence L n,
    quantifierRank_horizonClassifierSentence_le L n,
    formulaSize_horizonClassifierSentence_le_exp hcard L hn,
    fun _ hw => mem_language_horizonClassifierSentence_iff L n hw⟩

/-- Section 9.2: fragment rank-`q` equivalence `u ≡_q^𝓕 v`. -/
def fragmentEquiv (𝓕 : Set ((WordMSO.wordLanguage α).Sentence)) (q : ℕ) (u v : List α) : Prop :=
  ∀ φ ∈ 𝓕, FO.quantifierRank φ ≤ q →
    (u ∈ WordMSO.WordFO.language φ ↔ v ∈ WordMSO.WordFO.language φ)

/-- Section 9.2: semantic fragment profile `ρ_L^{𝓕, sem}(n)` (in `ℕ∞`). -/
noncomputable def fragmentProfileSem (𝓕 : Set ((WordMSO.wordLanguage α).Sentence))
    (L : _root_.Language α) (n : ℕ) : ℕ∞ :=
  ⨅ (q : ℕ) (_ : ∀ u v : List α, u.length ≤ n → v.length ≤ n →
    fragmentEquiv 𝓕 q u v → (u ∈ L ↔ v ∈ L)), (q : ℕ∞)

/-- Section 9.2: syntactic fragment profile `ρ_L^{𝓕, syn}(n)` (in `ℕ∞`). -/
noncomputable def fragmentProfileSyn (𝓕 : Set ((WordMSO.wordLanguage α).Sentence))
    (L : _root_.Language α) (n : ℕ) : ℕ∞ :=
  ⨅ (q : ℕ) (_ : ∃ φ ∈ 𝓕, FO.quantifierRank φ ≤ q ∧
    ∀ w : List α, w.length ≤ n → (w ∈ WordMSO.WordFO.language φ ↔ w ∈ L)), (q : ℕ∞)

/-- Section 9.2: Boolean-combination fragment profile `ρ_L^{𝓕, bool}(n)` (in `ℕ∞`). -/
noncomputable def fragmentProfileBool (𝓕 : Set ((WordMSO.wordLanguage α).Sentence))
    (L : _root_.Language α) (n : ℕ) : ℕ∞ :=
  ⨅ (q : ℕ) (_ : ∃ C : Set (List α),
    (∀ u v : List α, fragmentEquiv 𝓕 q u v → (u ∈ C ↔ v ∈ C)) ∧
    ∀ w : List α, w.length ≤ n → (w ∈ L ↔ w ∈ C)), (q : ℕ∞)

/-- Section 9.2: for full `FO[<]` (`𝓕 = Set.univ`), all three fragment profiles coincide with the
rank profile `ρ_L(n)`. -/
theorem fragmentProfiles_eq_rankProfile_univ [Finite α] (L : _root_.Language α) (n : ℕ) :
    fragmentProfileSem Set.univ L n = (rankProfile L n : ℕ∞) ∧
      fragmentProfileSyn Set.univ L n = (rankProfile L n : ℕ∞) ∧
      fragmentProfileBool Set.univ L n = (rankProfile L n : ℕ∞) := by
  have hfeq : ∀ q u v, fragmentEquiv (α := α) Set.univ q u v ↔ foEquiv q u v := fun _ _ _ => by
    simp [fragmentEquiv, foEquiv_iff]
  have hsem : fragmentProfileSem Set.univ L n = (rankProfile L n : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · refine iInf₂_le (rankProfile L n) ?_
      intro u v hu hv heq
      exact (rankProfile_le_iff_saturated L n (rankProfile L n)).1 le_rfl u v hu hv
        ((hfeq _ u v).1 heq)
    · refine le_iInf fun q => le_iInf fun hsat => ?_
      have hle : rankProfile L n ≤ q :=
        (rankProfile_le_iff_saturated L n q).2 fun u v hu hv heq =>
          hsat u v hu hv ((hfeq _ u v).2 heq)
      exact_mod_cast hle
  have hsyn : fragmentProfileSyn Set.univ L n = (rankProfile L n : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨φ, hqr, hclass⟩ := (rankProfile_le_iff_exists_sentence L n (rankProfile L n)).1 le_rfl
      exact iInf₂_le (rankProfile L n) ⟨φ, Set.mem_univ φ, hqr, hclass⟩
    · refine le_iInf fun q => le_iInf fun ⟨φ, _, hqr, hclass⟩ => ?_
      have hle : rankProfile L n ≤ q :=
        (rankProfile_le_iff_exists_sentence L n q).2 ⟨φ, hqr, hclass⟩
      exact_mod_cast hle
  have hbool : fragmentProfileBool Set.univ L n = (rankProfile L n : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨φ, hqr, hclass⟩ := (rankProfile_le_iff_exists_sentence L n (rankProfile L n)).1 le_rfl
      refine iInf₂_le (rankProfile L n)
        ⟨WordMSO.WordFO.language φ, ?_, fun w hw => (hclass w hw).symm⟩
      intro u v heq
      exact ((hfeq _ u v).1 heq).mem_language_iff hqr
    · refine le_iInf fun q => le_iInf fun ⟨C, hCsat, hCeq⟩ => ?_
      have hle : rankProfile L n ≤ q :=
        (rankProfile_le_iff_saturated L n q).2 fun u v hu hv heq => by
          rw [hCeq u hu, hCeq v hv]
          exact hCsat u v ((hfeq _ u v).2 heq)
      exact_mod_cast hle
  exact ⟨hsem, hsyn, hbool⟩

/-- Section 9.3: the finite-horizon separator defect `Def_{q, n}^{K, H}` for a common monoid
recognizer `αhom : FreeMonoid α →* M` with disjoint accepting sets `F_K, F_H ⊆ M`. -/
def separatorDefect {M : Type*} [Monoid M] (αhom : FreeMonoid α →* M) (F_K F_H : Set M)
    (q n : ℕ) : Set (M × M) :=
  {p | p.1 ∈ F_K ∧ p.2 ∈ F_H ∧
    ∃ u v : List α, u.length ≤ n ∧ v.length ≤ n ∧
      αhom (FreeMonoid.ofList u) = p.1 ∧ αhom (FreeMonoid.ofList v) = p.2 ∧ foEquiv q u v}

/-- Section 9.3: `σ_{K, H}(n) = min {q | Def_{q, n}^{K, H} = ∅}` for a common recognizer. -/
theorem separatorProfile_eq_sInf_separatorDefect_empty {M : Type*} [Monoid M]
    (αhom : FreeMonoid α →* M) {F_K F_H : Set M} {K H : _root_.Language α}
    (hK : (αhom ∘ FreeMonoid.ofList) ⁻¹' F_K = K)
    (hH : (αhom ∘ FreeMonoid.ofList) ⁻¹' F_H = H) (n : ℕ) :
    separatorProfile K H n = sInf {q : ℕ | separatorDefect αhom F_K F_H q n = ∅} := by
  have hset : {q : ℕ | ∀ u ∈ K, ∀ v ∈ H, u.length ≤ n → v.length ≤ n → ¬ foEquiv q u v} =
      {q : ℕ | separatorDefect αhom F_K F_H q n = ∅} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.eq_empty_iff_forall_notMem, separatorDefect, Prod.forall]
    constructor
    · rintro h mK mH ⟨hmK, hmH, u, v, hu, hv, rfl, rfl, heq⟩
      have huK : u ∈ K := by rw [← hK]; exact hmK
      have hvH : v ∈ H := by rw [← hH]; exact hmH
      exact h u huK v hvH hu hv heq
    · intro h u huK v hvH hu hv heq
      have hmK : αhom (FreeMonoid.ofList u) ∈ F_K := by rw [← hK] at huK; exact huK
      have hmH : αhom (FreeMonoid.ofList v) ∈ F_H := by rw [← hH] at hvH; exact hvH
      exact h _ _ ⟨hmK, hmH, u, v, hu, hv, rfl, rfl, heq⟩
  rw [separatorProfile, hset]

/-- Section 9.3: if `σ_{K, H}` is unbounded, then for every `q` there exist `u ∈ K` and `v ∈ H`
with `u ≡_q v`. -/
theorem exists_foEquiv_of_separatorProfile_unbounded {K H : _root_.Language α}
    (hdisj : Disjoint K H) (hunb : (⨆ n : ℕ, (separatorProfile K H n : ℕ∞)) = ⊤) (q : ℕ) :
    ∃ u ∈ K, ∃ v ∈ H, foEquiv q u v := by
  by_contra hno
  push Not at hno
  have hle : ∀ n : ℕ, (separatorProfile K H n : ℕ∞) ≤ (q : ℕ∞) := fun n => by
    have hq : separatorProfile K H n ≤ q :=
      (separatorProfile_le_iff hdisj n q).2 fun u huK v hvH _ _ => hno u huK v hvH
    exact_mod_cast hq
  have htop : (⊤ : ℕ∞) ≤ (q : ℕ∞) := hunb ▸ iSup_le hle
  exact (ENat.natCast_lt_top q).not_ge htop

end FurtherDirections

end Papers.arxiv_2604_27024
