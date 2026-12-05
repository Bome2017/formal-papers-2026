module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel de Carvalho, "On the Kolmogorov
   Superposition Theorem and Regular Means", arXiv:2601.09659, https://arxiv.org/abs/2601.09659.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09659.DyadicBisymmetry

import PaperLib.Analysis.QuasiArithmeticMean.WeightedMidpoint
import Mathlib.Tactic.FinCases

/-!
# Kolmogorov's Characterization of Regular Means (Corollary 3)

This module completes the proof of Corollary 3 (`\label{KLATC}`, Equation `\label{KLATC2}`) of
Miguel de Carvalho, *On the Kolmogorov Superposition Theorem and Regular Means*
(`arXiv:2601.09659`), establishing unconditionally under standard Lean axioms that every family
`M n : (Fin n → ℝ) → ℝ` satisfying Kolmogorov's four axioms A1–A4 on a nontrivial interval
`Ω ⊆ ℝ` (`Ω.OrdConnected`, `∃ a ∈ Ω, ∃ b ∈ Ω, a < b`) has the quasi-arithmetic form
`M n x = regularMean Ω g n x` for a continuous strictly increasing regular generator `g : ℝ → ℝ`.

## Main declarations

* `exists_regularGenerator_eq_of_isRegularMeanAxioms`: **Corollary 3**, existence of a
  continuous strictly increasing generator `g` on `Ω` such
  that `M n x = g⁻¹(n⁻¹ ∑ᵢ g(xᵢ))` for all `n ≥ 1` and `x ∈ Ω^n`.
* `Papers.arxiv_2601_09659.exists_regularMeanCharacterization_log_witness`: unconditional joint
  non-vacuity witness instantiating `exists_regularGenerator_eq_of_isRegularMeanAxioms` on
  `Ω = (0, ∞)` and `M = regularMean (Set.Ioi (0 : ℝ)) Real.log`.

## Source correspondence

* Section 2.1, Corollary 3 (`\label{KLATC}`, Equation `\label{KLATC2}`) and Section 4.2
  (`Proof of Corollary~\ref{KLATC}`): `exists_regularGenerator_eq_of_isRegularMeanAxioms`,
  `exists_regularMeanCharacterization_log_witness`.

## Formalization notes

In Section 4.2, the paper derives Corollary 3 from Corollary 2, which fails for
`n ≥ 2` (see `Papers/arxiv_2601_09659/Errata.lean` and `Papers/arxiv_2601_09659/README.md`). Here
`exists_regularGenerator_eq_of_isRegularMeanAxioms` establishes Corollary 3 directly and
unconditionally from axioms A1–A4 via Kolmogorov's 1930 bisymmetry construction and
`MeasureTheory.wqmGlobalMidGen`.
-/

public section

namespace Papers.arxiv_2601_09659

open Filter Finset Set
open scoped Topology

/-- Closure of `Ω` under any regular mean `M n` (`n ≥ 1`) via monotonicity and idempotence. -/
private lemma regularMeanAxioms_mem {Ω : Set ℝ} (hΩ : Ω.OrdConnected)
    {M : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hM : IsRegularMeanAxioms Ω M)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ tupleDomain Ω n) :
    M n x ∈ Ω := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  let xMin := Finset.univ.inf' hne x
  let xMax := Finset.univ.sup' hne x
  have hxMin_mem : xMin ∈ Ω := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne x
    dsimp [xMin]
    rw [hi₀]
    exact mem_tupleDomain_iff.mp hx i₀
  have hxMax_mem : xMax ∈ Ω := by
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' hne x
    dsimp [xMax]
    rw [hi₁]
    exact mem_tupleDomain_iff.mp hx i₁
  have hxMin_le : xMin ≤ M n x := by
    by_cases heq : (fun _ : Fin n ↦ xMin) = x
    · rw [← heq, hM.idempotent hn hxMin_mem]
    · have hex : ∃ i : Fin n, xMin < x i := by
        by_contra! hall
        apply heq
        ext i
        exact le_antisymm (Finset.inf'_le x (Finset.mem_univ i)) (hall i)
      have hlt := hM.strictMono_coord n
        (mem_tupleDomain_iff.mpr fun _ ↦ hxMin_mem) hx
        (fun i ↦ Finset.inf'_le x (Finset.mem_univ i)) hex
      rw [hM.idempotent hn hxMin_mem] at hlt
      exact hlt.le
  have hle_xMax : M n x ≤ xMax := by
    by_cases heq : x = fun _ : Fin n ↦ xMax
    · rw [heq, hM.idempotent hn hxMax_mem]
    · have hex : ∃ i : Fin n, x i < xMax := by
        by_contra! hall
        apply heq
        ext i
        exact le_antisymm (Finset.le_sup' x (Finset.mem_univ i)) (hall i)
      have hlt := hM.strictMono_coord n hx
        (mem_tupleDomain_iff.mpr fun _ ↦ hxMax_mem)
        (fun i ↦ Finset.le_sup' x (Finset.mem_univ i)) hex
      rw [hM.idempotent hn hxMax_mem] at hlt
      exact hlt.le
  exact hΩ.out hxMin_mem hxMax_mem ⟨hxMin_le, hle_xMax⟩

/-- Repeated bisymmetry on `2^(r+1)` tuples with first half `u` and second half `v`:
`M (2^(r+1)) (u, ..., u, v, ..., v) = binMean M u v`. -/
private lemma m_two_pow_half_const {Ω : Set ℝ} (hΩ : Ω.OrdConnected)
    {M : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hM : IsRegularMeanAxioms Ω M)
    {u v : ℝ} (hu : u ∈ Ω) (hv : v ∈ Ω) (r : ℕ) :
    M (2 ^ (r + 1)) (fun i : Fin (2 ^ (r + 1)) ↦ if i.1 < 2 ^ r then u else v) =
      binMean M u v := by
  let w := binMean M u v
  have hw_mem : w ∈ Ω := binMean_mem hΩ hM hu hv
  induction r with
  | zero =>
    have heq_fin2 : (fun i : Fin (2 ^ 1) ↦ if i.1 < 2 ^ 0 then u else v) = ![u, v] := by
      ext i; fin_cases i <;> rfl
    rw [heq_fin2]
    simp [binMean_def]
  | succ r ihr =>
    let z_r : Fin (2 ^ (r + 2)) → ℝ := fun i ↦ if i.1 < 2 ^ (r + 1) then u else v
    have hpow2 : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := pow_succ' 2 (r + 1)
    have hpow1 : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
    let permMid : Equiv.Perm (Fin (2 ^ (r + 2))) :=
      { toFun := fun i ↦
          if h1 : 2 ^ r ≤ i.1 ∧ i.1 < 2 ^ (r + 1) then
            ⟨i.1 + 2 ^ r, by
              have hi : i.1 < 2 * 2 ^ (r + 1) := by simpa only [hpow2] using i.2
              simp only [hpow2]; omega⟩
          else if h2 : 2 ^ (r + 1) ≤ i.1 ∧ i.1 < 2 ^ (r + 1) + 2 ^ r then
            ⟨i.1 - 2 ^ r, by
              have hi : i.1 < 2 * 2 ^ (r + 1) := by simpa only [hpow2] using i.2
              simp only [hpow2]; omega⟩
          else i
        invFun := fun i ↦
          if h1 : 2 ^ r ≤ i.1 ∧ i.1 < 2 ^ (r + 1) then
            ⟨i.1 + 2 ^ r, by
              have hi : i.1 < 2 * 2 ^ (r + 1) := by simpa only [hpow2] using i.2
              simp only [hpow2]; omega⟩
          else if h2 : 2 ^ (r + 1) ≤ i.1 ∧ i.1 < 2 ^ (r + 1) + 2 ^ r then
            ⟨i.1 - 2 ^ r, by
              have hi : i.1 < 2 * 2 ^ (r + 1) := by simpa only [hpow2] using i.2
              simp only [hpow2]; omega⟩
          else i
        left_inv := by
          rintro ⟨m, hi_lt⟩
          ext; dsimp
          simp only [apply_dite Fin.val, hpow2, hpow1] at hi_lt ⊢
          split_ifs <;> omega
        right_inv := by
          rintro ⟨m, hi_lt⟩
          ext; dsimp
          simp only [apply_dite Fin.val, hpow2, hpow1] at hi_lt ⊢
          split_ifs <;> omega }
    let z_alt : Fin (2 ^ (r + 2)) → ℝ :=
      fun i ↦ if (i.1 / 2 ^ r) % 2 = 0 then u else v
    have hz_alt_mem : z_alt ∈ tupleDomain Ω (2 ^ (r + 2)) :=
      mem_tupleDomain_iff.mpr fun i ↦ by
        dsimp [z_alt]; split_ifs <;> [exact hu; exact hv]
    have hcomp_perm : z_alt ∘ permMid = z_r := by
      ext ⟨m, hi_lt⟩
      simp only [Function.comp_apply, z_alt, z_r, permMid, Equiv.coe_fn_mk]
      have hi : m < 2 * (2 * 2 ^ r) := by simpa only [hpow2, hpow1] using hi_lt
      rcases lt_or_ge m (2 ^ r) with hm0 | hm0
      · have h1 : ¬ (2 ^ r ≤ m ∧ m < 2 ^ (r + 1)) := by rw [hpow1]; omega
        have h2 : ¬ (2 ^ (r + 1) ≤ m ∧ m < 2 ^ (r + 1) + 2 ^ r) := by rw [hpow1]; omega
        have hq : m / 2 ^ r = 0 := Nat.div_eq_of_lt hm0
        have hlt : m < 2 ^ (r + 1) := by rw [hpow1]; omega
        rw [dite_eq_right h1, dite_eq_right h2, ite_eq_left (by rw [hq]),
          ite_eq_left hlt]
      · rcases lt_or_ge m (2 * 2 ^ r) with hm1 | hm1
        · have h1 : 2 ^ r ≤ m ∧ m < 2 ^ (r + 1) := ⟨hm0, by rw [hpow1]; omega⟩
          have hq : (m + 2 ^ r) / 2 ^ r = 2 := by
            rw [Nat.div_eq_iff (Nat.two_pow_pos r)]; omega
          have hlt : m < 2 ^ (r + 1) := by rw [hpow1]; omega
          rw [dite_eq_left h1, ite_eq_left (by rw [hq]), ite_eq_left hlt]
        · rcases lt_or_ge m (2 * 2 ^ r + 2 ^ r) with hm2 | hm2
          · have h1 : ¬ (2 ^ r ≤ m ∧ m < 2 ^ (r + 1)) := by rw [hpow1]; omega
            have h2 : 2 ^ (r + 1) ≤ m ∧ m < 2 ^ (r + 1) + 2 ^ r := by rw [hpow1]; omega
            have hq : (m - 2 ^ r) / 2 ^ r = 1 := by
              rw [Nat.div_eq_iff (Nat.two_pow_pos r)]; omega
            have hlt : ¬ (m < 2 ^ (r + 1)) := by rw [hpow1]; omega
            rw [dite_eq_right h1, dite_eq_left h2, ite_eq_right (by rw [hq]; decide),
              ite_eq_right hlt]
          · have h1 : ¬ (2 ^ r ≤ m ∧ m < 2 ^ (r + 1)) := by rw [hpow1]; omega
            have h2 : ¬ (2 ^ (r + 1) ≤ m ∧ m < 2 ^ (r + 1) + 2 ^ r) := by rw [hpow1]; omega
            have hq : m / 2 ^ r = 3 := by
              rw [Nat.div_eq_iff (Nat.two_pow_pos r)]; omega
            have hlt : ¬ (m < 2 ^ (r + 1)) := by rw [hpow1]; omega
            rw [dite_eq_right h1, dite_eq_right h2, ite_eq_right (by rw [hq]; decide),
              ite_eq_right hlt]
    have hpow_le : 2 ^ (r + 1) ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have htake_alt : takePrefix hpow_le z_alt =
        fun i : Fin (2 ^ (r + 1)) ↦ if i.1 < 2 ^ r then u else v := by
      ext j
      rw [takePrefix_apply]
      dsimp [z_alt]
      have hj : j.1 < 2 * 2 ^ r := by simpa only [hpow1] using j.2
      rcases lt_or_ge j.1 (2 ^ r) with hlt | hge
      · have hq : j.1 / 2 ^ r = 0 := Nat.div_eq_of_lt hlt
        simp [hq, hlt]
      · have hq : j.1 / 2 ^ r = 1 := by
          rw [Nat.div_eq_iff (Nat.two_pow_pos r)]; omega
        simp [hq, not_lt.mpr hge]
    have hassoc_alt := hM.associative (n := 2 ^ (r + 2)) (n₀ := 2 ^ (r + 1))
      Nat.one_le_two_pow hpow_le hz_alt_mem
    rw [htake_alt, ihr] at hassoc_alt
    have hswapR_inv : ∀ i : Fin (2 ^ (r + 2)),
        ((i.1 + 2 ^ (r + 1)) % 2 ^ (r + 2) + 2 ^ (r + 1)) % 2 ^ (r + 2) = i.1 := by
      rintro ⟨m, hi_lt⟩
      simp only [hpow2] at hi_lt ⊢
      rcases lt_or_ge m (2 ^ (r + 1)) with hlt | hge
      · have h1 : (m + 2 ^ (r + 1)) % (2 * 2 ^ (r + 1)) = m + 2 ^ (r + 1) :=
          Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have : m + 2 ^ (r + 1) + 2 ^ (r + 1) = m + 2 * 2 ^ (r + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
      · have h1 : (m + 2 ^ (r + 1)) % (2 * 2 ^ (r + 1)) = m - 2 ^ (r + 1) := by
          have : m + 2 ^ (r + 1) = (m - 2 ^ (r + 1)) + 2 * 2 ^ (r + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have : m - 2 ^ (r + 1) + 2 ^ (r + 1) = m := by omega
        rw [this]
        exact Nat.mod_eq_of_lt hi_lt
    let swapR : Equiv.Perm (Fin (2 ^ (r + 2))) :=
      { toFun := fun i ↦ ⟨(i.1 + 2 ^ (r + 1)) % 2 ^ (r + 2), Nat.mod_lt _ (by positivity)⟩
        invFun := fun i ↦ ⟨(i.1 + 2 ^ (r + 1)) % 2 ^ (r + 2), Nat.mod_lt _ (by positivity)⟩
        left_inv := fun i ↦ Fin.ext (hswapR_inv i)
        right_inv := fun i ↦ Fin.ext (hswapR_inv i) }
    let z_second : Fin (2 ^ (r + 2)) → ℝ := fun i ↦ if i.1 < 2 ^ (r + 1) then z_alt i else w
    have hz_second_mem : z_second ∈ tupleDomain Ω (2 ^ (r + 2)) :=
      mem_tupleDomain_iff.mpr fun i ↦ by
        dsimp [z_second]; split_ifs <;> [exact mem_tupleDomain_iff.mp hz_alt_mem i; exact hw_mem]
    have hswapR_eq : (replacePrefix (2 ^ (r + 1)) w z_alt) ∘ swapR = z_second := by
      ext ⟨m, hi_lt⟩
      rw [Function.comp_apply, replacePrefix_apply]
      dsimp [z_second, swapR, z_alt]
      simp only [hpow2] at hi_lt ⊢
      rcases lt_or_ge m (2 ^ (r + 1)) with hlt | hge
      · have h1 : (m + 2 ^ (r + 1)) % (2 * 2 ^ (r + 1)) = m + 2 ^ (r + 1) :=
          Nat.mod_eq_of_lt (by omega)
        have hnot : ¬ m + 2 ^ (r + 1) < 2 ^ (r + 1) := by omega
        simp only [h1, hnot, ↓reduceIte, hlt]
        have hdiv : (m + 2 ^ (r + 1)) / 2 ^ r = m / 2 ^ r + 2 := by
          rw [hpow1, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r)]
        simp [hdiv]
      · have h1 : (m + 2 ^ (r + 1)) % (2 * 2 ^ (r + 1)) = m - 2 ^ (r + 1) := by
          have : m + 2 ^ (r + 1) = (m - 2 ^ (r + 1)) + 2 * 2 ^ (r + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hlt' : m - 2 ^ (r + 1) < 2 ^ (r + 1) := by omega
        simp only [h1, hlt', ↓reduceIte, not_lt.mpr hge]
    have hrep_w_mem :
        replacePrefix (2 ^ (r + 1)) w z_alt ∈ tupleDomain Ω (2 ^ (r + 2)) :=
      mem_tupleDomain_iff.mpr fun i ↦ by
        rw [replacePrefix_apply]
        split_ifs
        · exact hw_mem
        · exact mem_tupleDomain_iff.mp hz_alt_mem i
    have htake_second : takePrefix hpow_le z_second =
        fun i : Fin (2 ^ (r + 1)) ↦ if i.1 < 2 ^ r then u else v := by
      ext j
      rw [takePrefix_apply]
      simp only [z_second, j.2, ↓reduceIte]
      exact congrFun htake_alt j
    have hrep_second_eq :
        replacePrefix (2 ^ (r + 1)) w z_second = fun _ : Fin (2 ^ (r + 2)) ↦ w := by
      ext i; rw [replacePrefix_apply]; dsimp [z_second]; split_ifs <;> rfl
    have hassoc_second := hM.associative (n := 2 ^ (r + 2)) (n₀ := 2 ^ (r + 1))
      Nat.one_le_two_pow hpow_le hz_second_mem
    rw [htake_second, ihr, hrep_second_eq,
      hM.idempotent Nat.one_le_two_pow hw_mem] at hassoc_second
    calc
      M (2 ^ (r + 1 + 1)) (fun i ↦ if i.1 < 2 ^ (r + 1) then u else v)
          = M (2 ^ (r + 2)) z_r := rfl
      _ = M (2 ^ (r + 2)) (z_alt ∘ permMid) := by rw [hcomp_perm]
      _ = M (2 ^ (r + 2)) z_alt := hM.symmetric (2 ^ (r + 2)) permMid hz_alt_mem
      _ = M (2 ^ (r + 2)) (replacePrefix (2 ^ (r + 1)) w z_alt) := hassoc_alt.symm
      _ = M (2 ^ (r + 2)) ((replacePrefix (2 ^ (r + 1)) w z_alt) ∘ swapR) :=
          (hM.symmetric (2 ^ (r + 2)) swapR hrep_w_mem).symm
      _ = M (2 ^ (r + 2)) z_second := by rw [hswapR_eq]
      _ = w := hassoc_second.symm

/-- Midpoint identity of `MeasureTheory.wqmGlobalMidGen (binMean M) a₀ b₀` on `Ω`. -/
private lemma gGlobal_binMean_mid {Ω : Set ℝ} (hΩ : Ω.OrdConnected)
    {M : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hM : IsRegularMeanAxioms Ω M)
    {a₀ b₀ : ℝ} (ha₀ : a₀ ∈ Ω) (hb₀ : b₀ ∈ Ω) (ha₀b₀ : a₀ < b₀)
    {u v : ℝ} (hu : u ∈ Ω) (hv : v ∈ Ω) :
    MeasureTheory.wqmGlobalMidGen (binMean M) a₀ b₀ (binMean M u v) =
      (MeasureTheory.wqmGlobalMidGen (binMean M) a₀ b₀ u +
        MeasureTheory.wqmGlobalMidGen (binMean M) a₀ b₀ v) / 2 :=
  MeasureTheory.wqmGlobalMidGen_mid hΩ.convex (binMean_continuousOn hM)
    (fun _ hz ↦ ⟨fun _ hx₁ _ hx₂ hlt ↦ binMean_strictMono_left hM hx₁ hx₂ hz hlt,
      fun _ hy₁ _ hy₂ hlt ↦ binMean_strictMono_right hM hz hy₁ hy₂ hlt⟩)
    (fun _ hx ↦ binMean_self hM hx) (fun _ hx _ hy ↦ binMean_comm hM hx hy)
    (fun _ hx _ hy _ hu' _ hv' ↦ binMean_medial hΩ hM hx hy hu' hv') ha₀ hb₀ ha₀b₀ hu hv

/-- Power-of-two linearizing identity on `Ω`:
`gGlobal (M (2^k) x) = 2^{-k} ∑ i, gGlobal (x i)` for `x ∈ tupleDomain Ω (2^k)`. -/
private lemma gGlobal_pow_two_mean {Ω : Set ℝ} (hΩ : Ω.OrdConnected)
    {M : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hM : IsRegularMeanAxioms Ω M)
    {a₀ b₀ : ℝ} (ha₀ : a₀ ∈ Ω) (hb₀ : b₀ ∈ Ω) (ha₀b₀ : a₀ < b₀) (k : ℕ) :
    ∀ {x : Fin (2 ^ k) → ℝ}, x ∈ tupleDomain Ω (2 ^ k) →
      MeasureTheory.wqmGlobalMidGen (binMean M) a₀ b₀ (M (2 ^ k) x) =
        ((2 : ℝ) ^ k)⁻¹ *
          ∑ i : Fin (2 ^ k), MeasureTheory.wqmGlobalMidGen (binMean M) a₀ b₀ (x i) := by
  let gGlobal := MeasureTheory.wqmGlobalMidGen (binMean M) a₀ b₀
  have hmid : ∀ {u v : ℝ}, u ∈ Ω → v ∈ Ω →
      gGlobal (binMean M u v) = (gGlobal u + gGlobal v) / 2 :=
    fun hu hv ↦ gGlobal_binMean_mid hΩ hM ha₀ hb₀ ha₀b₀ hu hv
  induction k with
  | zero =>
    intro x hx
    have hx_const : x = fun _ : Fin (2 ^ 0) ↦ x 0 := by ext i; fin_cases i; rfl
    rw [hx_const, hM.idempotent Nat.one_le_two_pow (mem_tupleDomain_iff.mp hx 0)]
    simp
  | succ k ih =>
    intro x hx
    have hpowk : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hpowk_le : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    let leftHalf : Fin (2 ^ k) → ℝ :=
      fun j ↦ x ⟨j.1, by have hj := j.2; simp only [hpowk]; omega⟩
    let rightHalf : Fin (2 ^ k) → ℝ :=
      fun j ↦ x ⟨2 ^ k + j.1, by have hj := j.2; simp only [hpowk]; omega⟩
    have hleft_mem : leftHalf ∈ tupleDomain Ω (2 ^ k) :=
      mem_tupleDomain_iff.mpr fun j ↦
        mem_tupleDomain_iff.mp hx ⟨j.1, by have hj := j.2; simp only [hpowk]; omega⟩
    have hright_mem : rightHalf ∈ tupleDomain Ω (2 ^ k) :=
      mem_tupleDomain_iff.mpr fun j ↦
        mem_tupleDomain_iff.mp hx ⟨2 ^ k + j.1, by have hj := j.2; simp only [hpowk]; omega⟩
    set m₁ := M (2 ^ k) leftHalf
    set m₂ := M (2 ^ k) rightHalf
    have hm₁_mem : m₁ ∈ Ω := regularMeanAxioms_mem hΩ hM Nat.one_le_two_pow hleft_mem
    have hm₂_mem : m₂ ∈ Ω := regularMeanAxioms_mem hΩ hM Nat.one_le_two_pow hright_mem
    have hstep1 : M (2 ^ (k + 1)) (replacePrefix (2 ^ k) m₁ x) = M (2 ^ (k + 1)) x := by
      have htake : takePrefix hpowk_le x = leftHalf := by
        ext j; rfl
      have hassoc := hM.associative (n := 2 ^ (k + 1)) (n₀ := 2 ^ k) Nat.one_le_two_pow
        hpowk_le hx
      rwa [htake] at hassoc
    have hswapHalves_inv : ∀ i : Fin (2 ^ (k + 1)),
        ((i.1 + 2 ^ k) % 2 ^ (k + 1) + 2 ^ k) % 2 ^ (k + 1) = i.1 := by
      rintro ⟨m, hi_lt⟩
      simp only [hpowk] at hi_lt ⊢
      rcases lt_or_ge m (2 ^ k) with hlt | hge
      · have h1 : (m + 2 ^ k) % (2 * 2 ^ k) = m + 2 ^ k := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have : m + 2 ^ k + 2 ^ k = m + 2 * 2 ^ k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
      · have h1 : (m + 2 ^ k) % (2 * 2 ^ k) = m - 2 ^ k := by
          have : m + 2 ^ k = (m - 2 ^ k) + 2 * 2 ^ k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have : m - 2 ^ k + 2 ^ k = m := by omega
        rw [this]
        exact Nat.mod_eq_of_lt hi_lt
    let swapHalves : Equiv.Perm (Fin (2 ^ (k + 1))) :=
      { toFun := fun i ↦ ⟨(i.1 + 2 ^ k) % 2 ^ (k + 1), Nat.mod_lt _ (by positivity)⟩
        invFun := fun i ↦ ⟨(i.1 + 2 ^ k) % 2 ^ (k + 1), Nat.mod_lt _ (by positivity)⟩
        left_inv := fun i ↦ Fin.ext (hswapHalves_inv i)
        right_inv := fun i ↦ Fin.ext (hswapHalves_inv i) }
    let y₁ : Fin (2 ^ (k + 1)) → ℝ :=
      fun i ↦ if h : i.1 < 2 ^ k then rightHalf ⟨i.1, h⟩ else m₁
    have hy₁_mem : y₁ ∈ tupleDomain Ω (2 ^ (k + 1)) :=
      mem_tupleDomain_iff.mpr fun i ↦ by
        dsimp [y₁]; split_ifs with hlt
        · exact mem_tupleDomain_iff.mp hright_mem ⟨i.1, hlt⟩
        · exact hm₁_mem
    have hswap1 : ((replacePrefix (2 ^ k) m₁ x) ∘ swapHalves) = y₁ := by
      ext ⟨m, hi_lt⟩
      rw [Function.comp_apply, replacePrefix_apply]
      dsimp [y₁, swapHalves, rightHalf]
      simp only [hpowk] at hi_lt ⊢
      rcases lt_or_ge m (2 ^ k) with hlt | hge
      · have hmod : (m + 2 ^ k) % (2 * 2 ^ k) = m + 2 ^ k := Nat.mod_eq_of_lt (by omega)
        have hnot : ¬ m + 2 ^ k < 2 ^ k := by omega
        simp only [hmod, hnot, ↓reduceIte, hlt, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      · have hmod : (m + 2 ^ k) % (2 * 2 ^ k) = m - 2 ^ k := by
          have : m + 2 ^ k = (m - 2 ^ k) + 2 * 2 ^ k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hlt' : m - 2 ^ k < 2 ^ k := by omega
        have hnot' : ¬ m < 2 ^ k := not_lt.mpr hge
        simp only [hmod, hlt', ↓reduceIte, hnot', ↓reduceDIte]
    have hrep_mem : replacePrefix (2 ^ k) m₁ x ∈ tupleDomain Ω (2 ^ (k + 1)) :=
      mem_tupleDomain_iff.mpr fun i ↦ by
        rw [replacePrefix_apply]
        split_ifs <;> [exact hm₁_mem; exact mem_tupleDomain_iff.mp hx i]
    have hstep2 : M (2 ^ (k + 1)) y₁ = M (2 ^ (k + 1)) x := by
      rw [← hswap1, hM.symmetric (2 ^ (k + 1)) swapHalves hrep_mem, hstep1]
    have hstep3 : M (2 ^ (k + 1)) (replacePrefix (2 ^ k) m₂ y₁) = M (2 ^ (k + 1)) x := by
      have htake : takePrefix hpowk_le y₁ = rightHalf := by
        ext j; rw [takePrefix_apply]; simp only [y₁, j.2, ↓reduceDIte]
      have hassoc := hM.associative (n := 2 ^ (k + 1)) (n₀ := 2 ^ k) Nat.one_le_two_pow
        hpowk_le hy₁_mem
      rw [htake] at hassoc
      change M (2 ^ (k + 1)) (replacePrefix (2 ^ k) m₂ y₁) = M (2 ^ (k + 1)) y₁ at hassoc
      rw [hassoc, hstep2]
    let w := binMean M m₂ m₁
    have htwo_pow_eq : M (2 ^ (k + 1)) (replacePrefix (2 ^ k) m₂ y₁) = w := by
      have heq_fn : replacePrefix (2 ^ k) m₂ y₁ =
          fun i : Fin (2 ^ (k + 1)) ↦ if i.1 < 2 ^ k then m₂ else m₁ := by
        ext i; rw [replacePrefix_apply]; dsimp [y₁]; split_ifs <;> rfl
      rw [heq_fn]
      exact m_two_pow_half_const hΩ hM hm₂_mem hm₁_mem k
    rw [← hstep3, htwo_pow_eq]
    dsimp [w]
    change gGlobal (binMean M m₂ m₁) =
      ((2 : ℝ) ^ (k + 1))⁻¹ * ∑ i : Fin (2 ^ (k + 1)), gGlobal (x i)
    rw [hmid hm₂_mem hm₁_mem, add_comm]
    dsimp [m₁, m₂]
    have ih' : ∀ {y : Fin (2 ^ k) → ℝ}, y ∈ tupleDomain Ω (2 ^ k) →
        gGlobal (M (2 ^ k) y) = ((2 : ℝ) ^ k)⁻¹ * ∑ i : Fin (2 ^ k), gGlobal (y i) :=
      fun hy ↦ ih hy
    rw [ih' hleft_mem, ih' hright_mem]
    have hsum_split : ∑ i : Fin (2 ^ (k + 1)), gGlobal (x i) =
        (∑ j : Fin (2 ^ k), gGlobal (leftHalf j)) +
        (∑ j : Fin (2 ^ k), gGlobal (rightHalf j)) := by
      have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ']; omega
      rw [← Equiv.sum_comp (finCongr h2k.symm), Fin.sum_univ_add]
      rfl
    rw [hsum_split, pow_succ']
    ring

/-- **Kolmogorov's characterization of regular means**: for any nontrivial interval `Ω ⊆ ℝ`
(`Ω.OrdConnected`, `∃ a ∈ Ω, ∃ b ∈ Ω, a < b`) and any family `M n : (Fin n → ℝ) → ℝ` satisfying
Kolmogorov's four axioms A1–A4 (`IsRegularMeanAxioms Ω M`), there exists a continuous strictly
increasing regular generator `g : ℝ → ℝ` on `Ω` such that `M n x = regularMean Ω g n x` for all
`n ≥ 1` and `x ∈ tupleDomain Ω n`. -/
theorem exists_regularGenerator_eq_of_isRegularMeanAxioms {Ω : Set ℝ} (hΩ : Ω.OrdConnected)
    (hnt : ∃ a ∈ Ω, ∃ b ∈ Ω, a < b) {M : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hM : IsRegularMeanAxioms Ω M) :
    ∃ g : ℝ → ℝ, IsRegularGenerator Ω g ∧ StrictMonoOn g Ω ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {x : Fin n → ℝ}, x ∈ tupleDomain Ω n →
        M n x = regularMean Ω g n x := by
  rcases hnt with ⟨a₀, ha₀, b₀, hb₀, ha₀b₀⟩
  let gGlobal : ℝ → ℝ := MeasureTheory.wqmGlobalMidGen (binMean M) a₀ b₀
  have hΩ_conv : Convex ℝ Ω := hΩ.convex
  have hbin_cont : ContinuousOn (fun p : ℝ × ℝ ↦ binMean M p.1 p.2) (Ω ×ˢ Ω) :=
    binMean_continuousOn hM
  have hbin_mono : ∀ z ∈ Ω,
      StrictMonoOn (fun x ↦ binMean M x z) Ω ∧ StrictMonoOn (fun y ↦ binMean M z y) Ω :=
    fun _ hz ↦ ⟨fun _ hx₁ _ hx₂ hlt ↦ binMean_strictMono_left hM hx₁ hx₂ hz hlt,
      fun _ hy₁ _ hy₂ hlt ↦ binMean_strictMono_right hM hz hy₁ hy₂ hlt⟩
  have hbin_idem : ∀ x ∈ Ω, binMean M x x = x := fun _ hx ↦ binMean_self hM hx
  have hbin_symm : ∀ x ∈ Ω, ∀ y ∈ Ω, binMean M x y = binMean M y x :=
    fun _ hx _ hy ↦ binMean_comm hM hx hy
  have hbin_bisymm : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ u ∈ Ω, ∀ v ∈ Ω,
      binMean M (binMean M x y) (binMean M u v) = binMean M (binMean M x u) (binMean M y v) :=
    fun _ hx _ hy _ hu _ hv ↦ binMean_medial hΩ hM hx hy hu hv
  have hgGlobal_mono : StrictMonoOn gGlobal Ω :=
    MeasureTheory.wqmGlobalMidGen_strictMonoOn hΩ_conv hbin_cont hbin_mono hbin_idem hbin_symm
      hbin_bisymm ha₀ hb₀ ha₀b₀
  have hgGlobal_cont : ContinuousOn gGlobal Ω :=
    MeasureTheory.wqmGlobalMidGen_continuousOn hΩ_conv hbin_cont hbin_mono hbin_idem hbin_symm
      hbin_bisymm ha₀ hb₀ ha₀b₀
  have hgGlobal_gen : IsRegularGenerator Ω gGlobal :=
    IsRegularGenerator.mk' hΩ ⟨a₀, ha₀⟩ hgGlobal_cont (Or.inl hgGlobal_mono)
  refine ⟨gGlobal, hgGlobal_gen, hgGlobal_mono, fun {n} hn {x} hx ↦ ?_⟩
  set m := M n x
  have hm_mem : m ∈ Ω := regularMeanAxioms_mem hΩ hM hn hx
  rw [eq_comm, regularMean_eq_iff hgGlobal_gen hn hx hm_mem]
  obtain ⟨k, hk⟩ := exists_nat_gt n
  have hn_le_pow : n ≤ 2 ^ k := (hk.trans Nat.lt_two_pow_self).le
  let y : Fin (2 ^ k) → ℝ := fun i ↦ if h : i.1 < n then x ⟨i.1, h⟩ else m
  have hy_mem : y ∈ tupleDomain Ω (2 ^ k) :=
    mem_tupleDomain_iff.mpr fun i ↦ by
      dsimp [y]; split_ifs <;> [exact mem_tupleDomain_iff.mp hx _; exact hm_mem]
  have hMy : M (2 ^ k) y = m := by
    have htake : takePrefix hn_le_pow y = x := by
      ext j; rw [takePrefix_apply]; simp only [y, j.2, ↓reduceDIte]
    have hrep : replacePrefix n m y = fun _ : Fin (2 ^ k) ↦ m := by
      ext i; rw [replacePrefix_apply]; dsimp [y]; split_ifs <;> rfl
    have hassoc := hM.associative (n := 2 ^ k) (n₀ := n) hn hn_le_pow hy_mem
    rw [htake] at hassoc
    change M (2 ^ k) (replacePrefix n m y) = M (2 ^ k) y at hassoc
    rw [hrep, hM.idempotent Nat.one_le_two_pow hm_mem] at hassoc
    exact hassoc.symm
  have hpow := gGlobal_pow_two_mean hΩ hM ha₀ hb₀ ha₀b₀ k hy_mem
  rw [hMy] at hpow
  have hsum_y : ∑ i : Fin (2 ^ k), gGlobal (y i) =
      (∑ j : Fin n, gGlobal (x j)) + ((2 ^ k - n : ℕ) : ℝ) * gGlobal m := by
    let emb : Fin n → Fin (2 ^ k) := fun j ↦ ⟨j.1, Nat.lt_of_lt_of_le j.2 hn_le_pow⟩
    have hemb_inj : Function.Injective emb := fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 ^ k) ↦ i.1 < n)
      (fun i ↦ gGlobal (y i))).symm
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < n),
        gGlobal (y i) = ∑ j : Fin n, gGlobal (x j) := by
      symm
      refine Finset.sum_nbij emb
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h ↦ hemb_inj h)
        (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ ↦ by simp only [emb, y, j.2, ↓reduceDIte])
    have hcard_not : (Finset.univ.filter (fun i : Fin (2 ^ k) ↦ ¬ i.1 < n)).card = 2 ^ k - n := by
      have hcard_lt : (Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < n)).card = n := by
        have hce : (Finset.univ : Finset (Fin n)).card =
            (Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < n)).card :=
          Finset.card_nbij emb
            (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
            (fun _ _ _ _ h ↦ hemb_inj h)
            (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [← hce, Finset.card_fin]
      have htot := Finset.card_filter_add_card_filter_not (fun i : Fin (2 ^ k) ↦ i.1 < n)
        (s := (Finset.univ : Finset (Fin (2 ^ k))))
      rw [Finset.card_univ, Fintype.card_fin, hcard_lt] at htot
      omega
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ ¬ i.1 < n),
        gGlobal (y i) = ((2 ^ k - n : ℕ) : ℝ) * gGlobal m := by
      calc
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ ¬ i.1 < n), gGlobal (y i)
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ ¬ i.1 < n), gGlobal m := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [y, (Finset.mem_filter.mp hi).2, ↓reduceDIte]
        _ = ((2 ^ k - n : ℕ) : ℝ) * gGlobal m := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_not]
    rw [hsplit, h1, h2]
  change gGlobal m = ((2 : ℝ) ^ k)⁻¹ * ∑ i : Fin (2 ^ k), gGlobal (y i) at hpow
  rw [hsum_y] at hpow
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul, inv_mul_eq_div,
    eq_div_iff hn_pos.ne']
  rw [inv_mul_eq_div, eq_div_iff h2k_pos.ne'] at hpow
  have hcast : ((2 ^ k - n : ℕ) : ℝ) = (2 : ℝ) ^ k - (n : ℝ) := by
    rw [Nat.cast_sub hn_le_pow]
    push_cast
    rfl
  rw [hcast] at hpow
  linarith

/-- Non-degenerate joint-hypothesis witness for
`exists_regularGenerator_eq_of_isRegularMeanAxioms`: on the nontrivial open interval
`Ω = (0, ∞)`, the geometric mean `regularMean (Set.Ioi (0 : ℝ)) Real.log` satisfies all
hypotheses and the representation conclusion. -/
theorem exists_regularMeanCharacterization_log_witness :
    (Set.Ioi (0 : ℝ)).OrdConnected ∧
      (∃ a ∈ Set.Ioi (0 : ℝ), ∃ b ∈ Set.Ioi (0 : ℝ), a < b) ∧
      IsRegularMeanAxioms (Set.Ioi (0 : ℝ)) (regularMean (Set.Ioi (0 : ℝ)) Real.log) ∧
      ∃ g : ℝ → ℝ, IsRegularGenerator (Set.Ioi (0 : ℝ)) g ∧
        StrictMonoOn g (Set.Ioi (0 : ℝ)) ∧
        ∀ {n : ℕ}, 1 ≤ n → ∀ {x : Fin n → ℝ}, x ∈ tupleDomain (Set.Ioi (0 : ℝ)) n →
          regularMean (Set.Ioi (0 : ℝ)) Real.log n x =
            regularMean (Set.Ioi (0 : ℝ)) g n x := by
  have hnt : ∃ a ∈ Set.Ioi (0 : ℝ), ∃ b ∈ Set.Ioi (0 : ℝ), a < b :=
    ⟨1, zero_lt_one, 2, zero_lt_two, one_lt_two⟩
  have hM : IsRegularMeanAxioms (Set.Ioi (0 : ℝ)) (regularMean (Set.Ioi (0 : ℝ)) Real.log) :=
    isRegularMeanAxioms_regularMean isRegularGenerator_log
  exact ⟨Set.ordConnected_Ioi, hnt, hM,
    exists_regularGenerator_eq_of_isRegularMeanAxioms Set.ordConnected_Ioi hnt hM⟩

end Papers.arxiv_2601_09659
