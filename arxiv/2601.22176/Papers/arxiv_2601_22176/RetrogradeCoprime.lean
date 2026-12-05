module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Tardón, Pablo Martín-Santamaría,
   "Proliferating series by Jean Barraqué: a study and classification in mathematical terms",
   arXiv:2601.22176 (v1), https://arxiv.org/abs/2601.22176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22176.Defs
public import Papers.arxiv_2601_22176.PrimesInversion
public import Papers.arxiv_2601_22176.GeneralizedTransposition
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Retrogradation Proliferating Permutations for Coprime Transpositions

Formalization of Section 4.4.3 of Tardón and Martín-Santamaría (`arXiv:2601.22176v1`),
characterizing all obtainable cycle structures of retrogradation proliferating permutations `ppR t`
when `gcd(n, t) = 1`, using only standard Lean axioms:

* Bridge between `ppR t` with `gcd(n, t) = 1` on normalized series and generalized proliferating
  permutations `genPP γ s` for any `n`-cycle `γ : GenTransposition n`, preserving both
  `fullCycleType` and individual cycle lengths (in particular, the central cycle length when `n` is
  odd).
* Base cases `n = 1` and `n = 2`.
* Necessity of Condition 1 (`μ.card ≤ n / 2 + 1`), Condition 2 (parity of the number of
  even-length cycles according to `n % 4`), and non-triviality of the central cycle for odd `n ≥ 3`,
  proved inductively via the even→odd and odd→even transitions of `GeneralizedTransposition.lean`.
* Sufficiency and the strengthened central-cycle theorem: every multiset `μ` satisfying
  `IsRCoprimeStructure n μ` is realized by `genPP γ s` (and hence by `ppR t` on a normalized
  series), and for odd `n ≥ 3` any cycle of length `c ≥ 2` in `μ` can be placed as the central
  cycle.
-/

namespace Papers.arxiv_2601_22176

public section

open Equiv Equiv.Perm

/-! ### Private auxiliary lemmas -/

private theorem minimalPeriod_permCongr {α β : Type*} (e : α ≃ β) (σ : Perm α) (x : α) :
    Function.minimalPeriod (e.permCongr σ) (e x) = Function.minimalPeriod σ x := by
  classical
  have hiter : ∀ k : ℕ, ((e.permCongr σ : β → β)^[k]) (e x) = e ((σ : α → α)^[k] x) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp
  have hper : ∀ k : ℕ, Function.IsPeriodicPt (e.permCongr σ : β → β) k (e x) ↔
      Function.IsPeriodicPt (σ : α → α) k x := by
    intro k
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
    exact e.injective.eq_iff
  have hmem : e x ∈ Function.periodicPts (e.permCongr σ : β → β) ↔
      x ∈ Function.periodicPts (σ : α → α) := by
    simp only [Function.mem_periodicPts, hper]
  simp only [Function.minimalPeriod]
  by_cases h1 : e x ∈ Function.periodicPts (e.permCongr σ : β → β)
  · have h2 : x ∈ Function.periodicPts (σ : α → α) := hmem.mp h1
    simp only [h1, h2, ↓reduceDIte]
    apply le_antisymm
    · exact Nat.find_min' h1 (by simpa [hper] using Nat.find_spec h2)
    · exact Nat.find_min' h2 (by simpa [hper] using Nat.find_spec h1)
  · have h2 : x ∉ Function.periodicPts (σ : α → α) := fun h => h1 (hmem.mpr h)
    simp only [h1, h2, ↓reduceDIte]

private theorem exists_permCongr_of_fullCycleType_eq {α : Type*} [Fintype α] [DecidableEq α]
    {γ₁ γ₂ : Perm α} (h : γ₁.fullCycleType = γ₂.fullCycleType) :
    ∃ e : Perm α, e.permCongr γ₁ = γ₂ := by
  have hct : γ₁.cycleType = γ₂.cycleType := by
    rw [← Equiv.Perm.filter_fullCycleType_eq_cycleType,
      ← Equiv.Perm.filter_fullCycleType_eq_cycleType, h]
  obtain ⟨e, he⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr hct)
  refine ⟨e, Equiv.ext fun x => ?_⟩
  have hx := Equiv.congr_fun he x
  simpa [Equiv.permCongr_apply, Equiv.Perm.inv_def] using hx

private theorem exists_minimalPeriod_eq_of_mem_fullCycleType {α : Type*} [Fintype α]
    [DecidableEq α] {σ : Perm α} {k : ℕ} (hk : k ∈ σ.fullCycleType) :
    ∃ x : α, Function.minimalPeriod σ x = k := by
  have : Fintype (Quotient (SameCycle.setoid σ)) := Fintype.ofFinite _
  let f : Quotient (SameCycle.setoid σ) → ℕ := fun q => Function.minimalPeriod σ q.out
  have hf : ∀ y, f (Quotient.mk (SameCycle.setoid σ) y) = Function.minimalPeriod σ y := by
    intro y
    exact (Quotient.exact (Quotient.out_eq (Quotient.mk (SameCycle.setoid σ) y))).minimalPeriod_eq
  rw [Equiv.Perm.fullCycleType_eq_map_univ σ (Equiv.refl _) hf] at hk
  obtain ⟨q, _, hq⟩ := Multiset.mem_map.mp hk
  exact ⟨q.out, hq⟩

private theorem mem_erase_of_not_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Perm α} {a b : α} (h : ¬ σ.SameCycle a b) :
    Function.minimalPeriod σ b ∈ σ.fullCycleType.erase (Function.minimalPeriod σ a) := by
  have ha : Function.minimalPeriod σ a ∈ σ.fullCycleType := minimalPeriod_mem_fullCycleType σ a
  have hb_pos : 0 < Function.minimalPeriod σ b :=
    Equiv.Perm.pos_of_mem_fullCycleType (minimalPeriod_mem_fullCycleType σ b)
  by_contra hnot
  have hmerge := congrArg Multiset.sum (fullCycleType_swap_mul_of_not_sameCycle h)
  rw [Equiv.Perm.sum_fullCycleType, Multiset.sum_cons, Multiset.erase_of_notMem hnot] at hmerge
  have hsum : Fintype.card α =
      Function.minimalPeriod σ a + (σ.fullCycleType.erase (Function.minimalPeriod σ a)).sum := by
    conv_lhs => rw [← Equiv.Perm.sum_fullCycleType σ, ← Multiset.cons_erase ha, Multiset.sum_cons]
  omega

private theorem card_filter_even_cons (a : ℕ) (r : Multiset ℕ) :
    ((a ::ₘ r).filter Even).card = (r.filter Even).card + if Even a then 1 else 0 := by
  rw [Multiset.filter_cons]
  split_ifs <;> simp

private theorem even_card_filter_even_cons_erase_succ {μ : Multiset ℕ} {L : ℕ} (hL : L ∈ μ) :
    Even (((L + 1) ::ₘ (μ.erase L)).filter Even).card ↔ ¬ Even (μ.filter Even).card := by
  set r := μ.erase L
  have hμ : μ = L ::ₘ r := (Multiset.cons_erase hL).symm
  rw [hμ, card_filter_even_cons, card_filter_even_cons]
  by_cases hEv : Even L
  · have hNot : ¬ Even (L + 1) := by rcases hEv with ⟨k, rfl⟩; intro ⟨m, hm⟩; omega
    simp only [hEv, hNot, ↓reduceIte, add_zero]
    rw [Nat.even_add_one]
    exact not_not.symm
  · have hEv' : Even (L + 1) := by
      rcases Nat.even_or_odd L with h | ⟨k, rfl⟩
      · exact absurd h hEv
      · exact ⟨k + 1, by omega⟩
    simp only [hEv, hEv', ↓reduceIte, add_zero]
    exact Nat.even_add_one

private theorem even_card_filter_even_replace_two (r : Multiset ℕ) {a b c : ℕ}
    (hodd : Odd (a + b + c)) :
    Even ((c ::ₘ r).filter Even).card ↔ Even ((a ::ₘ b ::ₘ r).filter Even).card := by
  rw [card_filter_even_cons, card_filter_even_cons, card_filter_even_cons]
  set m := (r.filter Even).card
  rcases Nat.even_or_odd a with ha | ha <;>
  rcases Nat.even_or_odd b with hb | hb <;>
  rcases Nat.even_or_odd c with hc | hc
  · exfalso
    rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; rcases hc with ⟨z, rfl⟩
    rcases hodd with ⟨w, hw⟩; omega
  · have hnc : ¬ Even c := Nat.not_even_iff_odd.mpr hc
    simp only [ha, hb, hnc, ↓reduceIte, add_zero, add_assoc]
    change Even m ↔ Even (m + 2)
    simp [Nat.even_add]
  · have hnb : ¬ Even b := Nat.not_even_iff_odd.mpr hb
    simp [ha, hnb, hc]
  · exfalso
    rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; rcases hc with ⟨z, rfl⟩
    rcases hodd with ⟨w, hw⟩; omega
  · have hna : ¬ Even a := Nat.not_even_iff_odd.mpr ha
    simp [hna, hb, hc]
  · exfalso
    rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; rcases hc with ⟨z, rfl⟩
    rcases hodd with ⟨w, hw⟩; omega
  · exfalso
    rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; rcases hc with ⟨z, rfl⟩
    rcases hodd with ⟨w, hw⟩; omega
  · have hna : ¬ Even a := Nat.not_even_iff_odd.mpr ha
    have hnb : ¬ Even b := Nat.not_even_iff_odd.mpr hb
    have hnc : ¬ Even c := Nat.not_even_iff_odd.mpr hc
    simp [hna, hnb, hnc]

private theorem exists_mem_two_le_of_isRCoprimeStructure {n : ℕ} (hn3 : 3 ≤ n) {μ : Multiset ℕ}
    (hμ : IsRCoprimeStructure n μ) :
    ∃ c ∈ μ, 2 ≤ c := by
  rw [isRCoprimeStructure_iff, isPartitionOf_iff] at hμ
  rcases hμ with ⟨⟨hsum, hpos⟩, hcard, _⟩
  by_contra hall
  push Not at hall
  have hones : ∀ x ∈ μ, x = 1 := fun x hx => by
    have h1 := hpos x hx
    have h2 := hall x hx
    omega
  have hsum_eq : ∀ s : Multiset ℕ, (∀ x ∈ s, x = 1) → s.sum = s.card := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.sum_cons, Multiset.card_cons]
      rw [hs a (Multiset.mem_cons_self _ _),
        ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))]
      omega
  have hμ_eq := hsum_eq μ hones
  omega

private theorem ne_self_of_fullCycleType_singleton {n : ℕ} (hn : 2 ≤ n)
    {γ : GenTransposition n} (hγ : γ.fullCycleType = {n}) (a : Fin n) :
    γ a ≠ a := by
  intro hfix
  have h1 : Function.minimalPeriod γ a = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
  have hmem := minimalPeriod_mem_fullCycleType γ a
  rw [h1, hγ, Multiset.mem_singleton] at hmem
  omega

/-! ### Bridge between `ppR t` (`gcd(n, t) = 1`) and single-cycle `genPP` -/

/-- When `gcd(n, t) = 1`, the modular transposition `transposePerm t` is a single `n`-cycle. -/
theorem transposePerm_fullCycleType_of_gcd_one {n : ℕ} [NeZero n] {t : ZMod n}
    (hcop : Nat.gcd n t.val = 1) :
    (transposePerm t).fullCycleType = {n} := by
  rw [fullCycleType_transposePerm, hcop, Nat.div_one, Multiset.replicate_one]

/-- For any `t : ZMod n` with `gcd(n, t) = 1`, any `n`-cycle `γ : GenTransposition n`, and any
position `i : Fin n`, the pairs `(fullCycleType, minimalPeriod at position i)` realizable by
`genPP γ s` coincide with those realizable by `ppR t` on normalized series. -/
theorem obtainable_genPP_cycle_with_period_iff_ppR {n : ℕ} [NeZero n] {t : ZMod n}
    (hcop : Nat.gcd n t.val = 1) {γ : GenTransposition n} (hγ : γ.fullCycleType = {n})
    (i : Fin n) (μ : Multiset ℕ) (c : ℕ) :
    (∃ s : FinSeries n,
      (genPP γ s).fullCycleType = μ ∧ Function.minimalPeriod (genPP γ s) (s i) = c) ↔
      ∃ s : Series n, IsNormalizedSeries s ∧
        (ppR t s).fullCycleType = μ ∧ Function.minimalPeriod (ppR t s) (s i) = c := by
  let φ : ZMod n ≃ Fin n := (ZMod.finEquiv n).symm.toEquiv
  let γ₀ : GenTransposition n := φ.permCongr (transposePerm t)
  have hγ₀ : γ₀.fullCycleType = {n} := by
    rw [Equiv.Perm.fullCycleType_permCongr, transposePerm_fullCycleType_of_gcd_one hcop]
  obtain ⟨e, he⟩ := exists_permCongr_of_fullCycleType_eq (hγ.trans hγ₀.symm)
  constructor
  · rintro ⟨s, hft, hmp⟩
    let s₁ : Series n := (s.trans e).trans φ.symm
    have hs₁_eq : s₁.trans φ = s.trans e := Equiv.ext fun x => by simp [s₁]
    have hpp₁ : φ.permCongr (ppR t s₁) = e.permCongr (genPP γ s) := by
      rw [permCongr_ppR_eq_genPP, hs₁_eq]
      change genPP γ₀ (s.trans e) = e.permCongr (genPP γ s)
      rw [← he, ← permCongr_genPP]
    have hft₁ : (ppR t s₁).fullCycleType = μ := by
      rw [← Equiv.Perm.fullCycleType_permCongr (e := φ), hpp₁,
        Equiv.Perm.fullCycleType_permCongr, hft]
    have hmp₁ : Function.minimalPeriod (ppR t s₁) (s₁ i) = c := by
      rw [← minimalPeriod_permCongr φ (ppR t s₁) (s₁ i), hpp₁]
      have hi : φ (s₁ i) = e (s i) := by simp [s₁]
      rw [hi, minimalPeriod_permCongr e (genPP γ s) (s i), hmp]
    let s₂ : Series n := primeSeries (-(s₁ 0)) s₁
    refine ⟨s₂, ?_, ?_, ?_⟩
    · rw [isNormalizedSeries_iff]
      simp [s₂]
    · rw [fullCycleType_ppR_primeSeries, hft₁]
    · have hconj : ppR t s₂ = (transposePerm (-(s₁ 0))).permCongr (ppR t s₁) := by
        rw [ppR_shift_conj]
        exact Equiv.ext fun x => by simp [Equiv.Perm.inv_def]
      have hs₂i : s₂ i = transposePerm (-(s₁ 0)) (s₁ i) := by simp [s₂]
      rw [hconj, hs₂i, minimalPeriod_permCongr, hmp₁]
  · rintro ⟨s, _, hft, hmp⟩
    let s₁ : FinSeries n := (s.trans φ).trans e.symm
    have hconj : e.permCongr (genPP γ s₁) = φ.permCongr (ppR t s) := by
      rw [permCongr_genPP, he, permCongr_ppR_eq_genPP]
      change genPP γ₀ (s₁.trans e) = genPP γ₀ (s.trans φ)
      congr 1
      exact Equiv.ext fun x => by simp [s₁]
    refine ⟨s₁, ?_, ?_⟩
    · rw [← Equiv.Perm.fullCycleType_permCongr (e := e), hconj,
        Equiv.Perm.fullCycleType_permCongr, hft]
    · rw [← minimalPeriod_permCongr e (genPP γ s₁) (s₁ i), hconj]
      have hi : e (s₁ i) = φ (s i) := by simp [s₁]
      rw [hi, minimalPeriod_permCongr φ (ppR t s) (s i), hmp]

/-- For any `t : ZMod n` with `gcd(n, t) = 1` and any `n`-cycle `γ : GenTransposition n`, the
obtainable full cycle types of `genPP γ` coincide with those of `ppR t` on normalized series. -/
theorem obtainable_fullCycleType_genPP_cycle_iff_ppR {n : ℕ} [NeZero n] {t : ZMod n}
    (hcop : Nat.gcd n t.val = 1) {γ : GenTransposition n} (hγ : γ.fullCycleType = {n})
    (μ : Multiset ℕ) :
    (∃ s : FinSeries n, (genPP γ s).fullCycleType = μ) ↔
      ∃ s : Series n, IsNormalizedSeries s ∧ (ppR t s).fullCycleType = μ := by
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨s', hnorm, hft, _⟩ :=
      (obtainable_genPP_cycle_with_period_iff_ppR hcop hγ i₀ μ
        (Function.minimalPeriod (genPP γ s) (s i₀))).mp ⟨s, hs, rfl⟩
    exact ⟨s', hnorm, hft⟩
  · rintro ⟨s, hnorm, hs⟩
    obtain ⟨s', hft, _⟩ :=
      (obtainable_genPP_cycle_with_period_iff_ppR hcop hγ i₀ μ
        (Function.minimalPeriod (ppR t s) (s i₀))).mpr ⟨s, hnorm, hs, rfl⟩
    exact ⟨s', hft⟩

/-! ### Base cases `n = 1` and `n = 2` -/

private theorem perm_fin_two_eq_swap_of_ne_one {σ : Perm (Fin 2)} (hσ : σ ≠ 1) :
    σ = Equiv.swap 0 1 := by
  have h0 : σ 0 = 1 := by
    by_contra h
    have h00 : σ 0 = 0 := by
      have hv := (σ 0).isLt
      have hne : (σ 0).val ≠ 1 := fun hv1 => h (Fin.ext hv1)
      exact Fin.ext (by omega)
    have h11 : σ 1 = 1 := by
      have hne : σ 1 ≠ σ 0 := fun heq => absurd (σ.injective heq) (by decide)
      rw [h00] at hne
      have hv := (σ 1).isLt
      have hne0 : (σ 1).val ≠ 0 := fun hv0 => hne (Fin.ext hv0)
      exact Fin.ext (by omega)
    apply hσ
    ext x
    fin_cases x
    · simp [h00]
    · simp [h11]
  have h1 : σ 1 = 0 := by
    have hne : σ 1 ≠ σ 0 := fun heq => absurd (σ.injective heq) (by decide)
    rw [h0] at hne
    have hv := (σ 1).isLt
    have hne1 : (σ 1).val ≠ 1 := fun hv1 => hne (Fin.ext hv1)
    exact Fin.ext (by omega)
  ext x
  fin_cases x
  · simp [h0]
  · simp [h1]

/-- Base case `n = 2`: for any 2-cycle `γ` and any 2-note series `s`, `genPP γ s` is the identity
permutation with full cycle type `{1, 1}`. -/
theorem genPP_two_of_cycle {γ : GenTransposition 2} (hγ : γ.fullCycleType = {2})
    (s : FinSeries 2) :
    genPP γ s = 1 ∧ (genPP γ s).fullCycleType = {1, 1} := by
  have hγ_ne : γ ≠ 1 := fun h => by
    have h0 := ne_self_of_fullCycleType_singleton (by omega) hγ 0
    rw [h] at h0
    exact h0 rfl
  have hm_ne : finMirror s ≠ 1 := by
    intro h
    have h0 : finMirror s (s 0) = s 0 := by simpa using Equiv.congr_fun h (s 0)
    rw [finMirror_apply_series] at h0
    exact absurd (s.injective h0) (by decide)
  have h1 : genPP γ s = 1 := by
    rw [genPP_def, perm_fin_two_eq_swap_of_ne_one hγ_ne, perm_fin_two_eq_swap_of_ne_one hm_ne,
      Equiv.swap_mul_self]
  refine ⟨h1, ?_⟩
  rw [h1, Equiv.Perm.fullCycleType_one, Fintype.card_fin]
  rfl

/-- For `n = 1`, the unique multiset satisfying `IsRCoprimeStructure 1` is `{1}`. -/
theorem isRCoprimeStructure_one_iff (μ : Multiset ℕ) :
    IsRCoprimeStructure 1 μ ↔ μ = {1} := by
  rw [isRCoprimeStructure_iff, isPartitionOf_iff]
  constructor
  · rintro ⟨⟨hsum, hpos⟩, _, _⟩
    have hne : μ ≠ 0 := by
      intro h0
      rw [h0] at hsum
      simp at hsum
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
    have hc_pos := hpos c hc
    have hsum' : c + (μ.erase c).sum = 1 := by
      rw [← Multiset.sum_cons, Multiset.cons_erase hc, hsum]
    have hc1 : c = 1 := by omega
    have hr0 : (μ.erase c).sum = 0 := by omega
    have hrem : μ.erase c = 0 := by
      by_contra hrne
      obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero hrne
      have hd_pos := hpos d (Multiset.mem_of_mem_erase hd)
      have hle : d ≤ (μ.erase c).sum := Multiset.le_sum_of_mem hd
      omega
    rw [← Multiset.cons_erase hc, hrem, hc1]
    rfl
  · rintro rfl
    refine ⟨⟨by simp, by simp⟩, by simp, ?_⟩
    have hfilt : ({1} : Multiset ℕ).filter Even = 0 := by simp
    simp [hfilt]

/-- For `n = 2`, the unique multiset satisfying `IsRCoprimeStructure 2` is `{1, 1}`. -/
theorem isRCoprimeStructure_two_iff (μ : Multiset ℕ) :
    IsRCoprimeStructure 2 μ ↔ μ = {1, 1} := by
  rw [isRCoprimeStructure_iff, isPartitionOf_iff]
  constructor
  · rintro ⟨⟨hsum, hpos⟩, _, heven⟩
    have hEv : Even (μ.filter Even).card := heven.mpr (Or.inr rfl)
    have hne : μ ≠ 0 := by
      intro h0
      rw [h0] at hsum
      simp at hsum
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
    have hc_pos := hpos c hc
    have hsum' : c + (μ.erase c).sum = 2 := by
      rw [← Multiset.sum_cons, Multiset.cons_erase hc, hsum]
    have hc_ne2 : c ≠ 2 := by
      intro hc2
      have hr0 : (μ.erase c).sum = 0 := by omega
      have hrem : μ.erase c = 0 := by
        by_contra hrne
        obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero hrne
        have hd_pos := hpos d (Multiset.mem_of_mem_erase hd)
        have hle : d ≤ (μ.erase c).sum := Multiset.le_sum_of_mem hd
        omega
      have hμ2 : μ = {2} := by
        rw [← Multiset.cons_erase hc, hrem, hc2]
        rfl
      rw [hμ2] at hEv
      have hcard1 : (({2} : Multiset ℕ).filter Even).card = 1 := by
        rw [Multiset.filter_singleton]
        simp
      rw [hcard1] at hEv
      exact absurd hEv (by decide)
    have hc1 : c = 1 := by omega
    have hr1 : (μ.erase c).sum = 1 := by omega
    have hrne : μ.erase c ≠ 0 := by
      intro h0
      rw [h0] at hr1
      simp at hr1
    obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero hrne
    have hd_pos := hpos d (Multiset.mem_of_mem_erase hd)
    have hsum'' : d + ((μ.erase c).erase d).sum = 1 := by
      rw [← Multiset.sum_cons, Multiset.cons_erase hd, hr1]
    have hd1 : d = 1 := by omega
    have hr2_0 : ((μ.erase c).erase d).sum = 0 := by omega
    have hrem2 : (μ.erase c).erase d = 0 := by
      by_contra hne2
      obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hne2
      have he_pos := hpos e (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase he))
      have hle : e ≤ ((μ.erase c).erase d).sum := Multiset.le_sum_of_mem he
      omega
    rw [← Multiset.cons_erase hc, ← Multiset.cons_erase hd, hrem2, hc1, hd1]
    rfl
  · rintro rfl
    refine ⟨⟨by simp, ?_⟩, by simp, ?_⟩
    · intro c hc
      simp at hc
      omega
    · have hfilt : ({1, 1} : Multiset ℕ).filter Even = 0 := by
        change ((1 ::ₘ 1 ::ₘ 0 : Multiset ℕ).filter Even) = 0
        simp
      rw [hfilt]
      simp

/-! ### Necessity: Condition 1, Condition 2, and central cycle non-triviality -/

/-- Condition 1: for any `n ≥ 1`, any `n`-cycle `γ`, and any `n`-note series `s`,
`genPP γ s` has at most `n / 2 + 1` cycles. -/
theorem card_fullCycleType_genPP_le_of_cycle {n : ℕ} (hn : 1 ≤ n)
    {γ : GenTransposition n} (hγ : γ.fullCycleType = {n}) (s : FinSeries n) :
    (genPP γ s).fullCycleType.card ≤ n / 2 + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      rw [(genPP_one γ s).2]
      simp
    · have hn1 : 1 ≤ n := by omega
      rcases Nat.even_or_odd n with hn_even | hn_odd
      · let mid : Fin (n + 1) := ⟨n / 2, by omega⟩
        have hne : γ (s mid) ≠ s mid :=
          ne_self_of_fullCycleType_singleton (by omega) hγ (s mid)
        obtain ⟨b', hb'⟩ := (finSuccAboveEquiv (s mid)).surjective ⟨γ (s mid), hne⟩
        have hγa : γ (s mid) = (s mid).succAbove b' := congrArg Subtype.val hb'.symm
        obtain ⟨hft, _, _⟩ := fullCycleType_genPP_of_even_ne hn_even s hγa
        set σ' := genPP (deleteElem γ (s mid)) (removeCenterSeries hn_even s)
        have hih : σ'.fullCycleType.card ≤ n / 2 + 1 :=
          ih hn1 (deleteElem_isCycle_of_isCycle hn1 hγ (s mid)) (removeCenterSeries hn_even s)
        have hmem := minimalPeriod_mem_fullCycleType σ' b'
        have hcard_eq : (genPP γ s).fullCycleType.card = σ'.fullCycleType.card := by
          rw [hft, Multiset.card_cons, Multiset.card_erase_of_mem hmem, Nat.pred_eq_sub_one]
          have hpos : 0 < σ'.fullCycleType.card :=
            Multiset.card_pos.mpr fun h0 => by simp [h0] at hmem
          omega
        rcases hn_even with ⟨k, rfl⟩
        omega
      · let a : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
        have hne : γ a ≠ a := ne_self_of_fullCycleType_singleton (by omega) hγ a
        obtain ⟨s', c', _, _, hcases⟩ := fullCycleType_genPP_of_odd_cases hn_odd γ s a
        set σ' := genPP (deleteElem γ a) s'
        have hih : σ'.fullCycleType.card ≤ n / 2 + 1 :=
          ih hn1 (deleteElem_isCycle_of_isCycle hn1 hγ a) s'
        rcases hcases with ⟨hfix, _⟩ | ⟨b', _, _, hsub⟩
        · exact absurd hfix hne
        · rcases hsub with ⟨_, r, _, hft⟩ | ⟨hnot, hft⟩
          · have hmem := minimalPeriod_mem_fullCycleType σ' c'
            have hcard_eq : (genPP γ s).fullCycleType.card = σ'.fullCycleType.card + 1 := by
              rw [hft, Multiset.card_cons, Multiset.card_cons, Multiset.card_erase_of_mem hmem,
                Nat.pred_eq_sub_one]
              have hpos : 0 < σ'.fullCycleType.card :=
                Multiset.card_pos.mpr fun h0 => by simp [h0] at hmem
              omega
            rcases hn_odd with ⟨k, rfl⟩
            omega
          · have hmem1 := minimalPeriod_mem_fullCycleType σ' c'
            have hmem2 := mem_erase_of_not_sameCycle hnot
            have hcard_le : (genPP γ s).fullCycleType.card ≤ σ'.fullCycleType.card := by
              rw [hft, Multiset.card_cons, Multiset.card_erase_of_mem hmem2,
                Multiset.card_erase_of_mem hmem1, Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]
              have hpos : 0 < σ'.fullCycleType.card :=
                Multiset.card_pos.mpr fun h0 => by simp [h0] at hmem1
              omega
            omega

/-- Condition 2: for any `n ≥ 1`, any `n`-cycle `γ`, and any `n`-note series `s`,
the number of even-length cycles of `genPP γ s` is even if and only if `n % 4 = 1` or
`n % 4 = 2`. -/
theorem even_card_filter_even_fullCycleType_genPP_iff_of_cycle {n : ℕ} (hn : 1 ≤ n)
    {γ : GenTransposition n} (hγ : γ.fullCycleType = {n}) (s : FinSeries n) :
    Even ((genPP γ s).fullCycleType.filter Even).card ↔ n % 4 = 1 ∨ n % 4 = 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      rw [(genPP_one γ s).2]
      have hfilt : ({1} : Multiset ℕ).filter Even = 0 := by simp
      simp [hfilt]
    · have hn1 : 1 ≤ n := by omega
      rcases Nat.even_or_odd n with hn_even | hn_odd
      · let mid : Fin (n + 1) := ⟨n / 2, by omega⟩
        have hne : γ (s mid) ≠ s mid :=
          ne_self_of_fullCycleType_singleton (by omega) hγ (s mid)
        obtain ⟨b', hb'⟩ := (finSuccAboveEquiv (s mid)).surjective ⟨γ (s mid), hne⟩
        have hγa : γ (s mid) = (s mid).succAbove b' := congrArg Subtype.val hb'.symm
        obtain ⟨hft, _, _⟩ := fullCycleType_genPP_of_even_ne hn_even s hγa
        set σ' := genPP (deleteElem γ (s mid)) (removeCenterSeries hn_even s)
        have hih := ih hn1 (deleteElem_isCycle_of_isCycle hn1 hγ (s mid))
          (removeCenterSeries hn_even s)
        have hmem := minimalPeriod_mem_fullCycleType σ' b'
        rw [hft, even_card_filter_even_cons_erase_succ hmem, hih]
        rcases hn_even with ⟨k, rfl⟩
        omega
      · let a : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
        have hne : γ a ≠ a := ne_self_of_fullCycleType_singleton (by omega) hγ a
        obtain ⟨s', c', _, _, hcases⟩ := fullCycleType_genPP_of_odd_cases hn_odd γ s a
        set σ' := genPP (deleteElem γ a) s'
        have hih := ih hn1 (deleteElem_isCycle_of_isCycle hn1 hγ a) s'
        have hmod : (n % 4 = 1 ∨ n % 4 = 2) ↔ ((n + 1) % 4 = 1 ∨ (n + 1) % 4 = 2) := by
          rcases hn_odd with ⟨k, rfl⟩
          omega
        rw [← hmod, ← hih]
        rcases hcases with ⟨hfix, _⟩ | ⟨b', _, _, hsub⟩
        · exact absurd hfix hne
        · rcases hsub with ⟨_, r, hr, hft⟩ | ⟨hnot, hft⟩
          · have hmem := minimalPeriod_mem_fullCycleType σ' c'
            have hodd : Odd ((r + 1) + (Function.minimalPeriod σ' c' - r) +
                Function.minimalPeriod σ' c') :=
              ⟨Function.minimalPeriod σ' c', by omega⟩
            rw [hft, ← even_card_filter_even_replace_two _ hodd, Multiset.cons_erase hmem]
          · have hmem1 := minimalPeriod_mem_fullCycleType σ' c'
            have hmem2 := mem_erase_of_not_sameCycle hnot
            set L₁ := Function.minimalPeriod σ' c'
            set L₂ := Function.minimalPeriod σ' b'
            have hodd : Odd (L₁ + L₂ + (L₁ + L₂ + 1)) := ⟨L₁ + L₂, by omega⟩
            rw [hft, even_card_filter_even_replace_two _ hodd, Multiset.cons_erase hmem2,
              Multiset.cons_erase hmem1]

/-- For odd `n ≥ 3` and any `n`-cycle `γ`, the central note of any series `s` lies in a cycle
of `genPP γ s` of length at least `2`. -/
theorem two_le_minimalPeriod_center_of_cycle {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    {γ : GenTransposition n} (hγ : γ.fullCycleType = {n}) (s : FinSeries n) :
    2 ≤ Function.minimalPeriod (genPP γ s) (s ⟨n / 2, by omega⟩) := by
  let mid : Fin n := ⟨n / 2, by omega⟩
  have hrev : Fin.rev mid = mid := by
    rcases hn with ⟨k, rfl⟩
    exact Fin.ext (by simp [mid, Fin.val_rev]; omega)
  have hne : genPP γ s (s mid) ≠ s mid := by
    rw [genPP_apply_series, hrev]
    exact ne_self_of_fullCycleType_singleton (by omega) hγ (s mid)
  have hne1 : Function.minimalPeriod (genPP γ s) (s mid) ≠ 1 :=
    fun h1 => hne (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
  have hpos : 0 < Function.minimalPeriod (genPP γ s) (s mid) :=
    Equiv.Perm.pos_of_mem_fullCycleType (minimalPeriod_mem_fullCycleType (genPP γ s) (s mid))
  change 2 ≤ Function.minimalPeriod (genPP γ s) (s mid)
  omega

/-- Every full cycle type realized by `genPP γ s` for an `n`-cycle `γ` (`n ≥ 1`) satisfies
`IsRCoprimeStructure n`. -/
theorem isRCoprimeStructure_fullCycleType_genPP_of_cycle {n : ℕ} (hn : 1 ≤ n)
    {γ : GenTransposition n} (hγ : γ.fullCycleType = {n}) (s : FinSeries n) :
    IsRCoprimeStructure n (genPP γ s).fullCycleType := by
  rw [isRCoprimeStructure_iff]
  refine ⟨?_, card_fullCycleType_genPP_le_of_cycle hn hγ s,
    even_card_filter_even_fullCycleType_genPP_iff_of_cycle hn hγ s⟩
  simpa [Fintype.card_fin] using isPartitionOf_fullCycleType (genPP γ s)

/-- Necessity for `ppR t` with `gcd(n, t) = 1`: the full cycle type of `ppR t s` satisfies
`IsRCoprimeStructure n`. -/
theorem isRCoprimeStructure_fullCycleType_ppR {n : ℕ} [NeZero n] {t : ZMod n}
    (hcop : Nat.gcd n t.val = 1) (s : Series n) :
    IsRCoprimeStructure n (ppR t s).fullCycleType := by
  rw [fullCycleType_ppR_eq_genPP]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hγ : ((ZMod.finEquiv n).symm.toEquiv.permCongr (transposePerm t)).fullCycleType = {n} := by
    rw [Equiv.Perm.fullCycleType_permCongr, transposePerm_fullCycleType_of_gcd_one hcop]
  exact isRCoprimeStructure_fullCycleType_genPP_of_cycle hn hγ _

/-! ### Sufficiency and the strengthened central-cycle theorem -/

private theorem swap_zero_one_fullCycleType :
    (Equiv.swap (0 : Fin 2) 1).fullCycleType = {2} := by
  have hall : ∀ y : Fin 2, (Equiv.swap (0 : Fin 2) 1).SameCycle 0 y := by
    intro y
    fin_cases y
    · exact .rfl
    · exact ⟨1, by simp⟩
  rw [Equiv.Perm.fullCycleType_of_forall_sameCycle _ hall, Fintype.card_fin]

/-- Strengthened inductive characterization: for every `n ≥ 1` and every multiset
`μ` satisfying `IsRCoprimeStructure n μ`, there exist an `n`-cycle `γ` and a series `s` realizing
`(genPP γ s).fullCycleType = μ`; moreover, when `n ≥ 3` is odd, any cycle length `c ∈ μ` with
`2 ≤ c` can be chosen as the length of the central cycle of `genPP γ s`. -/
theorem exists_genPP_fullCycleType_and_center_of_isRCoprimeStructure {n : ℕ} (hn : 1 ≤ n)
    {μ : Multiset ℕ} (hμ : IsRCoprimeStructure n μ) :
    (Even n →
      ∃ (γ : GenTransposition n) (s : FinSeries n),
        γ.fullCycleType = {n} ∧ (genPP γ s).fullCycleType = μ) ∧
    (Odd n →
      (n = 1 →
        ∃ (γ : GenTransposition n) (s : FinSeries n),
          γ.fullCycleType = {n} ∧ (genPP γ s).fullCycleType = μ) ∧
      (3 ≤ n → ∀ c ∈ μ, 2 ≤ c →
        ∃ (γ : GenTransposition n) (s : FinSeries n),
          γ.fullCycleType = {n} ∧
          (genPP γ s).fullCycleType = μ ∧
          Function.minimalPeriod (genPP γ s) (s ⟨n / 2, by omega⟩) = c)) := by
  induction n generalizing μ with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨fun hev => absurd hev (by decide), fun _ => ⟨fun _ => ?_, fun h3 => by omega⟩⟩
      rw [(isRCoprimeStructure_one_iff μ).mp hμ]
      refine ⟨1, 1, ?_, (genPP_one 1 1).2⟩
      rw [Equiv.Perm.fullCycleType_one, Fintype.card_fin]
      simp
    · by_cases hn1 : n = 1
      · subst hn1
        refine ⟨fun _ => ?_, fun hodd => absurd hodd (by decide)⟩
        rw [(isRCoprimeStructure_two_iff μ).mp hμ]
        exact ⟨Equiv.swap 0 1, 1, swap_zero_one_fullCycleType,
          (genPP_two_of_cycle swap_zero_one_fullCycleType 1).2⟩
      · have hn2 : 2 ≤ n := by omega
        rcases Nat.even_or_odd n with hn_even | hn_odd
        · have hodd_succ : Odd (n + 1) := hn_even.add_one
          refine ⟨fun hev => absurd hodd_succ (Nat.not_odd_iff_even.mpr hev), fun _ =>
            ⟨fun h1 => by omega, fun _ c hc hc2 => ?_⟩⟩
          -- Even `n` → Odd `n + 1`: decrement the chosen cycle `c ≥ 2` by `1`.
          set τ : Multiset ℕ := (c - 1) ::ₘ (μ.erase c)
          have hτ : IsRCoprimeStructure n τ := by
            have hμ' := hμ
            rw [isRCoprimeStructure_iff, isPartitionOf_iff] at hμ'
            rcases hμ' with ⟨⟨hsum, hpos⟩, hcard, heven⟩
            rw [isRCoprimeStructure_iff, isPartitionOf_iff]
            refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
            · have hsum' : c + (μ.erase c).sum = n + 1 := by
                rw [← Multiset.sum_cons, Multiset.cons_erase hc, hsum]
              rw [Multiset.sum_cons]
              omega
            · intro x hx
              rw [Multiset.mem_cons] at hx
              rcases hx with rfl | hx'
              · omega
              · exact hpos x (Multiset.mem_of_mem_erase hx')
            · have hcard_τ : τ.card = μ.card := by
                rw [Multiset.card_cons, Multiset.card_erase_of_mem hc, Nat.pred_eq_sub_one]
                have hpos_card : 0 < μ.card :=
                  Multiset.card_pos.mpr fun h0 => by simp [h0] at hc
                omega
              rcases hn_even with ⟨k, rfl⟩
              omega
            · have hc1_mem : c - 1 ∈ τ := Multiset.mem_cons_self _ _
              have hμ_eq : μ = ((c - 1) + 1) ::ₘ (τ.erase (c - 1)) := by
                rw [Nat.sub_add_cancel (by omega), Multiset.erase_cons_head, Multiset.cons_erase hc]
              have hflip := even_card_filter_even_cons_erase_succ hc1_mem
              rw [← hμ_eq, heven] at hflip
              have hmod : ¬ ((n + 1) % 4 = 1 ∨ (n + 1) % 4 = 2) ↔
                  (n % 4 = 1 ∨ n % 4 = 2) := by
                rcases hn_even with ⟨k, rfl⟩
                omega
              rw [← hmod]
              exact (not_iff_comm.mp hflip.symm).symm
          obtain ⟨γ', s', hγ', hft'⟩ := (ih (by omega) hτ).1 hn_even
          have hc1_mem : c - 1 ∈ (genPP γ' s').fullCycleType := by
            rw [hft']
            exact Multiset.mem_cons_self _ _
          obtain ⟨b', hb'⟩ := exists_minimalPeriod_eq_of_mem_fullCycleType hc1_mem
          let a : Fin (n + 1) := Fin.last n
          let b : Fin (n + 1) := a.succAbove b'
          let γ : GenTransposition (n + 1) := insertElem γ' a b
          have hγ : γ.fullCycleType = {n + 1} :=
            insertElem_isCycle_of_isCycle hγ' (a.succAbove_ne b')
          obtain ⟨s, hs_mid, hs_gen⟩ :=
            exists_finSeries_genPP_insertElem_of_even hn_even γ' s' a b
          have hmid_eq : (⟨(n + 1) / 2, by omega⟩ : Fin (n + 1)) = ⟨n / 2, by omega⟩ := by
            apply Fin.ext
            rcases hn_even with ⟨k, rfl⟩
            simp only
            omega
          refine ⟨γ, s, hγ, ?_, ?_⟩
          · rw [hs_gen, fullCycleType_swap_mul_extendFixed, hb', hft',
              Nat.sub_add_cancel (by omega), Multiset.erase_cons_head, Multiset.cons_erase hc]
          · rw [hmid_eq, hs_mid, hs_gen, minimalPeriod_swap_mul_extendFixed, hb',
              Nat.sub_add_cancel (by omega)]
        · have heven_succ : Even (n + 1) := hn_odd.add_one
          have hn3 : 3 ≤ n := by
            rcases hn_odd with ⟨k, rfl⟩
            omega
          refine ⟨fun _ => ?_, fun hodd => absurd heven_succ (Nat.not_even_iff_odd.mpr hodd)⟩
          have hμ' := hμ
          rw [isRCoprimeStructure_iff, isPartitionOf_iff] at hμ'
          rcases hμ' with ⟨⟨hsum, hpos⟩, hcard, heven⟩
          have hne : μ ≠ 0 := by
            intro h0
            rw [h0] at hsum
            simp at hsum
          have hcard_pos : 1 ≤ μ.card := Multiset.card_pos.mpr hne
          by_cases hcard1 : μ.card = 1
          · -- Subcase `μ.card = 1`: `μ = {n + 1}`, obtained by merging `{n - 1, 1}`.
            obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hcard1
            have hx_eq : x = n + 1 := by
              rw [hx, Multiset.sum_singleton] at hsum
              exact hsum
            have hμ_sing : μ = {n + 1} := by rw [hx, hx_eq]
            have hn_mod : n % 4 = 3 := by
              have hfilt : (μ.filter Even).card = 1 := by
                rw [hμ_sing, Multiset.filter_singleton]
                simp [heven_succ]
              have hnot_ev : ¬ Even (μ.filter Even).card := by
                rw [hfilt]
                decide
              have hnot_mod : ¬ ((n + 1) % 4 = 1 ∨ (n + 1) % 4 = 2) := fun h =>
                hnot_ev (heven.mpr h)
              rcases hn_odd with ⟨k, rfl⟩
              omega
            set τ : Multiset ℕ := (n - 1) ::ₘ {1}
            have hτ : IsRCoprimeStructure n τ := by
              rw [isRCoprimeStructure_iff, isPartitionOf_iff]
              refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
              · rw [Multiset.sum_cons, Multiset.sum_singleton]
                omega
              · intro y hy
                simp only [τ, Multiset.mem_cons, Multiset.mem_singleton] at hy
                rcases hy with rfl | rfl <;> omega
              · simp only [τ, Multiset.card_cons, Multiset.card_singleton]
                omega
              · have hev_sub : Even (n - 1) := by
                  rcases hn_odd with ⟨k, rfl⟩
                  exact ⟨k, by omega⟩
                have hfilt : (τ.filter Even).card = 1 := by
                  rw [card_filter_even_cons]
                  have h1 : ({1} : Multiset ℕ).filter Even = 0 := by simp
                  simp [h1, hev_sub]
                rw [hfilt]
                constructor
                · intro h
                  exact absurd h (by decide)
                · intro h
                  omega
            have hn1_mem : n - 1 ∈ τ := Multiset.mem_cons_self _ _
            obtain ⟨γ', s', hγ', hft', hmp'⟩ :=
              ((ih (by omega) hτ).2 hn_odd).2 hn3 (n - 1) hn1_mem (by omega)
            set σ' := genPP γ' s'
            let c' : Fin n := s' ⟨n / 2, by omega⟩
            have h1_mem : 1 ∈ σ'.fullCycleType := by
              rw [hft']
              exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self 1)
            obtain ⟨b', hb'⟩ := exists_minimalPeriod_eq_of_mem_fullCycleType h1_mem
            have hnot_sc : ¬ σ'.SameCycle c' b' := by
              intro hsc
              have heq := hsc.minimalPeriod_eq
              change Function.minimalPeriod σ' c' = Function.minimalPeriod σ' b' at heq
              rw [hmp', hb'] at heq
              omega
            let a : Fin (n + 1) := Fin.last n
            let b : Fin (n + 1) := a.succAbove b'
            let γ : GenTransposition (n + 1) := insertElem γ' a b
            have hγ : γ.fullCycleType = {n + 1} :=
              insertElem_isCycle_of_isCycle hγ' (a.succAbove_ne b')
            obtain ⟨s, _, hs_gen⟩ := exists_finSeries_genPP_insertElem_of_odd hn_odd γ' s' a b
            refine ⟨γ, s, hγ, ?_⟩
            rw [hs_gen, fullCycleType_swap_mul_extendFixed_mul_swap_of_not_sameCycle hnot_sc,
              hmp', hb', hft', Multiset.erase_cons_head, Multiset.erase_singleton, hμ_sing]
            have hadd : n - 1 + 1 + 1 = n + 1 := by omega
            rw [hadd]
            rfl
          · -- Subcase `1 < μ.card`: split the central cycle of length `c₁ + c₂ - 1` into `c₁, c₂`.
            obtain ⟨c₁, hc₁, hc₁2⟩ := exists_mem_two_le_of_isRCoprimeStructure (by omega) hμ
            have herase_ne : μ.erase c₁ ≠ 0 := by
              intro h0
              have hc := Multiset.card_erase_of_mem hc₁
              rw [h0, Multiset.card_zero, Nat.pred_eq_sub_one] at hc
              omega
            obtain ⟨c₂, hc₂⟩ := Multiset.exists_mem_of_ne_zero herase_ne
            have hc₂_pos : 0 < c₂ := hpos c₂ (Multiset.mem_of_mem_erase hc₂)
            set r := (μ.erase c₁).erase c₂
            have hμ_eq : μ = c₁ ::ₘ c₂ ::ₘ r := by
              rw [Multiset.cons_erase hc₂, Multiset.cons_erase hc₁]
            set L := c₁ + c₂ - 1
            set τ : Multiset ℕ := L ::ₘ r
            have hτ : IsRCoprimeStructure n τ := by
              rw [isRCoprimeStructure_iff, isPartitionOf_iff]
              refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
              · rw [hμ_eq, Multiset.sum_cons, Multiset.sum_cons] at hsum
                rw [Multiset.sum_cons]
                omega
              · intro y hy
                rw [Multiset.mem_cons] at hy
                rcases hy with rfl | hy'
                · omega
                · exact hpos y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy'))
              · rw [hμ_eq, Multiset.card_cons, Multiset.card_cons] at hcard
                rw [Multiset.card_cons]
                rcases hn_odd with ⟨k, rfl⟩
                omega
              · have hodd_sum : Odd (c₁ + c₂ + L) := ⟨c₁ + c₂ - 1, by omega⟩
                rw [even_card_filter_even_replace_two r hodd_sum, ← hμ_eq, heven]
                rcases hn_odd with ⟨k, rfl⟩
                omega
            have hL_mem : L ∈ τ := Multiset.mem_cons_self _ _
            obtain ⟨γ', s', hγ', hft', hmp'⟩ :=
              ((ih (by omega) hτ).2 hn_odd).2 hn3 L hL_mem (by omega)
            set σ' := genPP γ' s'
            let c' : Fin n := s' ⟨n / 2, by omega⟩
            let r_idx := c₁ - 1
            have hr_lt : r_idx < Function.minimalPeriod σ' c' := by
              change r_idx < Function.minimalPeriod (genPP γ' s') (s' ⟨n / 2, by omega⟩)
              rw [hmp']
              omega
            let b' : Fin n := (σ' ^ (r_idx + 1)) c'
            let a : Fin (n + 1) := Fin.last n
            let b : Fin (n + 1) := a.succAbove b'
            let γ : GenTransposition (n + 1) := insertElem γ' a b
            have hγ : γ.fullCycleType = {n + 1} :=
              insertElem_isCycle_of_isCycle hγ' (a.succAbove_ne b')
            obtain ⟨s, _, hs_gen⟩ := exists_finSeries_genPP_insertElem_of_odd hn_odd γ' s' a b
            refine ⟨γ, s, hγ, ?_⟩
            rw [hs_gen,
              fullCycleType_swap_mul_extendFixed_mul_swap_of_pow_eq (b' := b') (c' := c')
                hr_lt rfl,
              hmp', hft', Multiset.erase_cons_head, hμ_eq]
            have hr1 : r_idx + 1 = c₁ := by omega
            have hr2 : L - r_idx = c₂ := by omega
            rw [hr1, hr2]

/-! ### Main theorems for `ppR` with `gcd(n, t) = 1` -/

/-- Main classification theorem for retrogradation with coprime transposition:
when `gcd(n, t) = 1`, a multiset `μ` is the full cycle type of `ppR t s` for some normalized
`n`-note series `s` if and only if `μ` satisfies `IsRCoprimeStructure n μ`. -/
theorem obtainable_fullCycleType_ppR_coprime_iff {n : ℕ} [NeZero n] {t : ZMod n}
    (hcop : Nat.gcd n t.val = 1) (μ : Multiset ℕ) :
    (∃ s : Series n, IsNormalizedSeries s ∧ (ppR t s).fullCycleType = μ) ↔
      IsRCoprimeStructure n μ := by
  constructor
  · rintro ⟨s, _, rfl⟩
    exact isRCoprimeStructure_fullCycleType_ppR hcop s
  · intro hμ
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hmain := exists_genPP_fullCycleType_and_center_of_isRCoprimeStructure hn hμ
    rcases Nat.even_or_odd n with hn_even | hn_odd
    · obtain ⟨γ, s, hγ, hft⟩ := hmain.1 hn_even
      exact (obtainable_fullCycleType_genPP_cycle_iff_ppR hcop hγ μ).mp ⟨s, hft⟩
    · by_cases hn1 : n = 1
      · obtain ⟨γ, s, hγ, hft⟩ := (hmain.2 hn_odd).1 hn1
        exact (obtainable_fullCycleType_genPP_cycle_iff_ppR hcop hγ μ).mp ⟨s, hft⟩
      · have hn3 : 3 ≤ n := by
          rcases hn_odd with ⟨k, rfl⟩
          omega
        obtain ⟨c, hc, hc2⟩ := exists_mem_two_le_of_isRCoprimeStructure hn3 hμ
        obtain ⟨γ, s, hγ, hft, _⟩ := (hmain.2 hn_odd).2 hn3 c hc hc2
        exact (obtainable_fullCycleType_genPP_cycle_iff_ppR hcop hγ μ).mp ⟨s, hft⟩

/-- Unnormalized corollary: when `gcd(n, t) = 1`, a multiset `μ` is the full cycle type of
`ppR t s` for some (not necessarily normalized) `n`-note series `s` if and only if `μ` satisfies
`IsRCoprimeStructure n μ`. -/
theorem exists_series_fullCycleType_ppR_coprime_iff {n : ℕ} [NeZero n] {t : ZMod n}
    (hcop : Nat.gcd n t.val = 1) (μ : Multiset ℕ) :
    (∃ s : Series n, (ppR t s).fullCycleType = μ) ↔ IsRCoprimeStructure n μ := by
  rw [obtainable_fullCycleType_ppR_iff_normalized, obtainable_fullCycleType_ppR_coprime_iff hcop]

/-- Strengthened central-cycle theorem for `ppR t` with `gcd(n, t) = 1`:
when `n ≥ 3` is odd and `μ` satisfies `IsRCoprimeStructure n μ`, for every cycle length `c ∈ μ`
with `2 ≤ c`, there exists a normalized series `s` such that `(ppR t s).fullCycleType = μ` and
the central note `s ⟨n / 2, _⟩` lies in a cycle of `ppR t s` of length `c`. -/
theorem exists_normalized_ppR_coprime_with_central_cycle {n : ℕ} [NeZero n] (hn : Odd n)
    (hn3 : 3 ≤ n) {t : ZMod n} (hcop : Nat.gcd n t.val = 1) {μ : Multiset ℕ}
    (hμ : IsRCoprimeStructure n μ) {c : ℕ} (hc : c ∈ μ) (hc2 : 2 ≤ c) :
    ∃ s : Series n, IsNormalizedSeries s ∧
      (ppR t s).fullCycleType = μ ∧
      Function.minimalPeriod (ppR t s) (s ⟨n / 2, by omega⟩) = c := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨γ, s, hγ, hft, hmp⟩ :=
    ((exists_genPP_fullCycleType_and_center_of_isRCoprimeStructure hn1 hμ).2 hn).2 hn3 c hc hc2
  exact (obtainable_genPP_cycle_with_period_iff_ppR hcop hγ ⟨n / 2, by omega⟩ μ c).mp
    ⟨s, hft, hmp⟩

/-- For odd `n ≥ 3` and `gcd(n, t) = 1`, the central note of any series `s` lies in a cycle of
`ppR t s` of length at least `2`. -/
theorem two_le_minimalPeriod_center_ppR_coprime {n : ℕ} [NeZero n] (hn : Odd n) (hn3 : 3 ≤ n)
    {t : ZMod n} (hcop : Nat.gcd n t.val = 1) (s : Series n) :
    2 ≤ Function.minimalPeriod (ppR t s) (s ⟨n / 2, by omega⟩) := by
  set φ : ZMod n ≃ Fin n := (ZMod.finEquiv n).symm.toEquiv
  have hγ : (φ.permCongr (transposePerm t)).fullCycleType = {n} := by
    rw [Equiv.Perm.fullCycleType_permCongr, transposePerm_fullCycleType_of_gcd_one hcop]
  have hmp : Function.minimalPeriod (ppR t s) (s ⟨n / 2, by omega⟩) =
      Function.minimalPeriod
        (genPP (φ.permCongr (transposePerm t)) (s.trans φ))
        ((s.trans φ) ⟨n / 2, by omega⟩) := by
    rw [← permCongr_ppR_eq_genPP]
    exact (minimalPeriod_permCongr φ (ppR t s) (s ⟨n / 2, by omega⟩)).symm
  rw [hmp]
  exact two_le_minimalPeriod_center_of_cycle hn hn3 hγ (s.trans φ)

end

end Papers.arxiv_2601_22176
