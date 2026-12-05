module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "Generalized Zeckendorf
   expansions of the 2nd order", arXiv:2609.06795, https://arxiv.org/abs/2609.06795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06795.TransitionGraph

import Mathlib.Data.Finset.Prod

/-!
# Circuit Roots and Multi-Circuit Transitions (`h ≤ g`)

This module formalizes the circuit-structure and circuit-root lemmas of Section 4.3 of Sungkon
Chang, "Generalized Zeckendorf expansions of the 2nd order" (`arXiv:2609.06795`): long and short
circuits in `Γ_G` when `h ≤ g` (`lem:gamma-length`, `lem:long-short-circuits-0`,
`lem:long-short-circuits`) and circuit roots with suffix-invariance (`lem:circuit-roots`).

## Main declarations

* `Papers.arxiv_2609_06795.longCircuitLen`, `Papers.arxiv_2609_06795.shortCircuitLen`:
  lengths `g^2 + h + g` and `(g + 1) * h` of long and short circuits when `h ≤ g`.
* `Papers.arxiv_2609_06795.gamma_length_bounds`: `lem:gamma-length` ruling out long circuits
  when `h ≤ g` and `h * G 0`-edges when `g ≤ h - 1`.
* `Papers.arxiv_2609_06795.longCircuit_iterate_eq`,
  `Papers.arxiv_2609_06795.shortCircuit_iterate_eq`,
  `Papers.arxiv_2609_06795.longCircuit_suffix_cases`,
  `Papers.arxiv_2609_06795.shortCircuit_suffix_cases`,
  `Papers.arxiv_2609_06795.long_short_circuits_summary`: `lem:long-short-circuits-0` and
  `lem:long-short-circuits`.
* `Papers.arxiv_2609_06795.circuitRoot`, `Papers.arxiv_2609_06795.circuitRoot_spec`,
  `Papers.arxiv_2609_06795.circuitHorizon`,
  `Papers.arxiv_2609_06795.circuit_roots_invariance`: circuit root and `lem:circuit-roots`.

## Source correspondence

* `Zec-Expansions-2nd-Order-6-arXiv.tex` (`arXiv:2609.06795`):
  * `lem:gamma-length` (`gamma_length_bounds`)
  * `lem:long-short-circuits-0` (`longCircuit_iterate_eq`, `shortCircuit_iterate_eq`,
    `longCircuit_suffix_cases`, `shortCircuit_suffix_cases`)
  * `lem:long-short-circuits` (`long_short_circuits_summary`)
  * `lem:circuit-roots` (`circuitRoot`, `circuitRoot_spec`, `circuit_roots_invariance`)

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2609_06795

/-! ### Conjugation of `lub (Eo g h)` via `HSeq`, path-count formulas, and padded prefixes -/

/-- Length `m₁ = g^2 + h + g` of a long circuit in `Γ_G` when `h ≤ g`. -/
def longCircuitLen (g h : ℕ) : ℕ :=
  g ^ 2 + h + g

/-- Unfolding equation for `longCircuitLen`. -/
theorem longCircuitLen_def (g h : ℕ) : longCircuitLen g h = g ^ 2 + h + g := by
  rfl

/-- Length `m₂ = (g + 1) * h` of a short circuit in `Γ_G` when `h ≤ g`. -/
def shortCircuitLen (g h : ℕ) : ℕ :=
  (g + 1) * h

/-- Unfolding equation for `shortCircuitLen`. -/
theorem shortCircuitLen_def (g h : ℕ) : shortCircuitLen g h = (g + 1) * h := by
  rfl

/-- `HSeq g h 2` equals `longCircuitLen g h = g^2 + h + g`. -/
theorem HSeq_two_eq_longCircuitLen (g h : ℕ) : HSeq g h 2 = longCircuitLen g h := by
  rw [HSeq_add_two, HSeq_one, HSeq_zero, longCircuitLen_def]
  ring

private theorem shiftLeft_iterate_lub_eo {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {ε : ℕ →₀ ℕ}
    (hε : ε ∈ Eo g h) :
    ∀ m : ℕ, shiftLeft ((lub (Eo g h))^[m] ε) = (lub (E g h))^[m] (shiftLeft ε)
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      shiftLeft_lub_eo hg hh (iterate_lub_eo_mem hg hh hε m),
      shiftLeft_iterate_lub_eo hg hh hε m]

private theorem evalSeq_HSeq_shiftLeft_iterate_lub_eo {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h) (m : ℕ) :
    evalSeq (HSeq g h) (shiftLeft ((lub (Eo g h))^[m] ε)) =
      evalSeq (HSeq g h) (shiftLeft ε) + m := by
  rw [shiftLeft_iterate_lub_eo hg hh hε m,
    evalSeq_HSeq_iterate_lub_of_mem hg hh (shiftLeft_mem_e_of_eo hε) m]

/-- Algebraic characterization of `lub (Eo g h)` iterates via `evalSeq (HSeq g h)` on
`shiftLeft`. -/
theorem iterate_lub_eo_eq_iff_evalH {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {ε τ : ℕ →₀ ℕ} (hε : ε ∈ Eo g h) (hτ : τ ∈ Eo g h) (m : ℕ) :
    (lub (Eo g h))^[m] ε = τ ↔
      evalSeq (HSeq g h) (shiftLeft τ) = evalSeq (HSeq g h) (shiftLeft ε) + m := by
  refine ⟨fun h ↦ by rw [← h, evalSeq_HSeq_shiftLeft_iterate_lub_eo hg hh hε m], fun hev ↦ ?_⟩
  have hm_eo : (lub (Eo g h))^[m] ε ∈ Eo g h := iterate_lub_eo_mem hg hh hε m
  have hinjH := (isFundamentalSeq_def.mp (isFundamentalSeq_HSeq hg hh)).injOn
  have hsh_eq : shiftLeft ((lub (Eo g h))^[m] ε) = shiftLeft τ :=
    hinjH (shiftLeft_mem_e_of_eo hm_eo) (shiftLeft_mem_e_of_eo hτ)
      ((evalSeq_HSeq_shiftLeft_iterate_lub_eo hg hh hε m).trans hev.symm)
  exact (shiftLeft_bijOn_eo hg hh).injOn hm_eo hτ hsh_eq

/-- Exact evaluation formula for `countG2 (pathOfIterateLubEo hg hh hε n)` via `recSeq g h 0 1`. -/
theorem countG2_pathOfIterateLubEo_eq {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h) (n : ℕ) :
    evalSeq (recSeq g h 0 1) ((lub (Eo g h))^[n] ε) =
      evalSeq (recSeq g h 0 1) ε + countG2 (pathOfIterateLubEo hg hh hε n) := by
  have hev := evalSeq_iterate_lub_eo hg hh (isRecurrenceSeq_recSeq g h 0 1) hε n
  rw [pathWeight_eq, recSeq_zero, recSeq_one] at hev
  simpa using hev

/-- Exact evaluation formula for `h * countHG1 (pathOfIterateLubEo hg hh hε n)` via
`recSeq g h 1 0`. -/
theorem mul_countHG1_pathOfIterateLubEo_eq {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h) (n : ℕ) :
    evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[n] ε) =
      evalSeq (recSeq g h 1 0) ε + h * countHG1 (pathOfIterateLubEo hg hh hε n) := by
  have hev := evalSeq_iterate_lub_eo hg hh (isRecurrenceSeq_recSeq g h 1 0) hε n
  rw [pathWeight_eq, recSeq_zero, recSeq_one] at hev
  simpa using hev

@[simp]
theorem countG2_pathOfIterateLubEo_zero {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h) :
    countG2 (pathOfIterateLubEo hg hh hε 0) = 0 := by
  have hev := countG2_pathOfIterateLubEo_eq hg hh hε 0
  have hit0 : evalSeq (recSeq g h 0 1) ((lub (Eo g h))^[0] ε) = evalSeq (recSeq g h 0 1) ε := rfl
  rw [hit0] at hev
  omega

@[simp]
theorem countHG1_pathOfIterateLubEo_zero {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h) :
    countHG1 (pathOfIterateLubEo hg hh hε 0) = 0 := by
  have hev := mul_countHG1_pathOfIterateLubEo_eq hg hh hε 0
  have hit0 : evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[0] ε) = evalSeq (recSeq g h 1 0) ε := rfl
  rw [hit0] at hev
  exact (mul_eq_zero.mp (by omega : h * countHG1 (pathOfIterateLubEo hg hh hε 0) = 0)).resolve_left
    hh.ne'

/-- Step recurrence for `countG2` and `countHG1` on `pathOfIterateLubEo`. -/
theorem counts_pathOfIterateLubEo_succ {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h) (n : ℕ) :
    (shiftLeft ((lub (Eo g h))^[n] ε) ∈ Em g h →
      countG2 (pathOfIterateLubEo hg hh hε (n + 1)) =
        countG2 (pathOfIterateLubEo hg hh hε n) ∧
      countHG1 (pathOfIterateLubEo hg hh hε (n + 1)) =
        countHG1 (pathOfIterateLubEo hg hh hε n) + 1) ∧
    (shiftLeft ((lub (Eo g h))^[n] ε) ∉ Em g h →
      countG2 (pathOfIterateLubEo hg hh hε (n + 1)) =
        countG2 (pathOfIterateLubEo hg hh hε n) + 1 ∧
      countHG1 (pathOfIterateLubEo hg hh hε (n + 1)) =
        countHG1 (pathOfIterateLubEo hg hh hε n)) := by
  have hτ : (lub (Eo g h))^[n] ε ∈ Eo g h := iterate_lub_eo_mem hg hh hε n
  have hg2_n := countG2_pathOfIterateLubEo_eq hg hh hε n
  have hg2_s := countG2_pathOfIterateLubEo_eq hg hh hε (n + 1)
  have hhg1_n := mul_countHG1_pathOfIterateLubEo_eq hg hh hε n
  have hhg1_s := mul_countHG1_pathOfIterateLubEo_eq hg hh hε (n + 1)
  have hit01 : evalSeq (recSeq g h 0 1) ((lub (Eo g h))^[n + 1] ε) =
      evalSeq (recSeq g h 0 1) (lub (Eo g h) ((lub (Eo g h))^[n] ε)) :=
    congrArg _ (Function.iterate_succ_apply' _ n ε)
  have hit10 : evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[n + 1] ε) =
      evalSeq (recSeq g h 1 0) (lub (Eo g h) ((lub (Eo g h))^[n] ε)) :=
    congrArg _ (Function.iterate_succ_apply' _ n ε)
  rw [hit01] at hg2_s
  rw [hit10] at hhg1_s
  refine ⟨fun hEm ↦ ?_, fun hNotEm ↦ ?_⟩
  · have step01 := evalSeq_lub_eo_of_em hg hh (isRecurrenceSeq_recSeq g h 0 1) hτ hEm
    have step10 := evalSeq_lub_eo_of_em hg hh (isRecurrenceSeq_recSeq g h 1 0) hτ hEm
    simp only [recSeq_zero, mul_zero, zero_add, mul_one] at step01 step10
    refine ⟨by omega, Nat.eq_of_mul_eq_mul_left hh ?_⟩
    rw [Nat.mul_add, mul_one]
    omega
  · have hEp : shiftLeft ((lub (Eo g h))^[n] ε) ∈ Ep g h :=
      (mem_e_iff.mp (shiftLeft_mem_e_of_eo hτ)).resolve_right hNotEm
    have step01 := evalSeq_lub_eo_of_ep hg hh (isRecurrenceSeq_recSeq g h 0 1) hτ hEp
    have step10 := evalSeq_lub_eo_of_ep hg hh (isRecurrenceSeq_recSeq g h 1 0) hτ hEp
    simp only [recSeq_one, zero_add] at step01 step10
    refine ⟨by omega, Nat.eq_of_mul_eq_mul_left hh ?_⟩
    omega

/-- Equal `Em`-transition flags step-by-step imply equal `countG2` and `countHG1` path counts. -/
theorem path_counts_eq_of_step_indep {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {ε₁ ε₂ : ℕ →₀ ℕ} (hε₁ : ε₁ ∈ Eo g h) (hε₂ : ε₂ ∈ Eo g h)
    {N : ℕ} (hind : ∀ k < N,
      shiftLeft ((lub (Eo g h))^[k] ε₁) ∈ Em g h ↔
        shiftLeft ((lub (Eo g h))^[k] ε₂) ∈ Em g h) :
    ∀ n ≤ N,
      countG2 (pathOfIterateLubEo hg hh hε₁ n) = countG2 (pathOfIterateLubEo hg hh hε₂ n) ∧
      countHG1 (pathOfIterateLubEo hg hh hε₁ n) = countHG1 (pathOfIterateLubEo hg hh hε₂ n)
  | 0, _ => ⟨(countG2_pathOfIterateLubEo_zero hg hh hε₁).trans
      (countG2_pathOfIterateLubEo_zero hg hh hε₂).symm,
      (countHG1_pathOfIterateLubEo_zero hg hh hε₁).trans
      (countHG1_pathOfIterateLubEo_zero hg hh hε₂).symm⟩
  | n + 1, hn => by
    obtain ⟨ih1, ih2⟩ := path_counts_eq_of_step_indep hg hh hε₁ hε₂ hind n (by omega)
    have s1 := counts_pathOfIterateLubEo_succ hg hh hε₁ n
    have s2 := counts_pathOfIterateLubEo_succ hg hh hε₂ n
    have hiff := hind n (by omega)
    by_cases h1 : shiftLeft ((lub (Eo g h))^[n] ε₁) ∈ Em g h
    · obtain ⟨g2_1, hg1_1⟩ := s1.1 h1
      obtain ⟨g2_2, hg1_2⟩ := s2.1 (hiff.mp h1)
      omega
    · obtain ⟨g2_1, hg1_1⟩ := s1.2 h1
      obtain ⟨g2_2, hg1_2⟩ := s2.2 (mt hiff.mpr h1)
      omega

/-- Additivity of `countHG1` across concatenated `lub (Eo g h)` iterate segments. -/
theorem pathOfIterateLubEo_add_counts {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h) (a b : ℕ) :
    countHG1 (pathOfIterateLubEo hg hh hε (a + b)) =
      countHG1 (pathOfIterateLubEo hg hh hε a) +
        countHG1 (pathOfIterateLubEo hg hh (iterate_lub_eo_mem hg hh hε a) b) := by
  have h1 := mul_countHG1_pathOfIterateLubEo_eq hg hh hε (a + b)
  have h2 := mul_countHG1_pathOfIterateLubEo_eq hg hh hε a
  have h3 := mul_countHG1_pathOfIterateLubEo_eq hg hh (iterate_lub_eo_mem hg hh hε a) b
  have hit : (lub (Eo g h))^[a + b] ε = (lub (Eo g h))^[b] ((lub (Eo g h))^[a] ε) := by
    rw [Nat.add_comm a b, Function.iterate_add_apply]
  have hev_eq : evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[a + b] ε) =
      evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[b] ((lub (Eo g h))^[a] ε)) :=
    congrArg _ hit
  rw [hev_eq, h3, h2] at h1
  exact Nat.eq_of_mul_eq_mul_left hh (by rw [Nat.mul_add]; omega)

private def padToLen (n : ℕ) (η : ℕ →₀ ℕ) : List ℕ :=
  toList η ++ List.replicate (n - ord η) 0

private theorem isEpList_rep_zero {g h : ℕ} (hg : 0 < g) :
    ∀ k : ℕ, IsEpList g h (List.replicate k 0)
  | 0 => .nil
  | k + 1 => by
    rw [List.replicate_succ']
    exact .snoc_single (isEpList_rep_zero hg k) hg

private theorem isEList_concat_ep {g h : ℕ} {u v : List ℕ}
    (hu : IsEList g h u) (hv : IsEpList g h v) : IsEList g h (u ++ v) := by
  rw [isEList_def] at hu ⊢
  rcases hu with hEp | ⟨u', rfl, hu'⟩
  · exact .inl (hEp.concat hv)
  · exact .inr ⟨u' ++ v, rfl, hu'.concat hv⟩

private theorem isEList_padToLen {g h n : ℕ} (hg : 0 < g) {η : ℕ →₀ ℕ} (hη : η ∈ E g h) :
    IsEList g h (padToLen n η) := by
  have hto : IsEList g h (toList η) := by
    rcases mem_e_iff.mp hη with hEp | hEm
    · exact (isEList_def g h _).mpr (.inl (mem_ep_def.mp hEp).2.2)
    · rcases mem_em_def.mp hEm with ⟨_, _, h0, hsh⟩
      have hcons := toList_cons_shiftLeft (ε := η) (fun hz ↦ by simp [hz] at h0; omega)
      rw [h0] at hcons
      exact (isEList_def g h _).mpr (.inr ⟨_, hcons, (mem_ep_def.mp hsh).2.2⟩)
  exact isEList_concat_ep hto (isEpList_rep_zero hg _)

private theorem padToLen_spec {n : ℕ} {η : ℕ →₀ ℕ} (hord : ord η ≤ n) :
    (padToLen n η).length = n ∧ ofList (padToLen n η) = η := by
  refine ⟨by simp [padToLen, length_toList]; omega, ?_⟩
  rw [padToLen, ofList_append_replicate_zero, ofList_toList]

/-- Prepending `0` to any tuple in `E g h` lands in `Ep g h`. -/
theorem prependList_zero_mem_ep {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {u : ℕ →₀ ℕ} (hu : u ∈ E g h) : prependList [0] u ∈ Ep g h := by
  rcases e_cases_left hu with hEp | ⟨v, hv, rfl⟩
  · exact prependList_mem_ep (isEpList_cons_single hg .nil) hEp
  · rw [← prependList_append]
    exact prependList_mem_ep (isEpList_cons_pair hh .nil) hv

/-- Prepending `[0, 0, 0]` to `w ∈ Ep g h` lands in `Eo g h`. -/
theorem prependList_three_zeros_mem_eo {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) : prependList [0, 0, 0] w ∈ Eo g h := by
  rw [show [0, 0, 0] = [0] ++ [0, 0] from rfl, prependList_append]
  exact prependList_zero_mem_eo hg hh
    (mem_e_iff.mpr (.inl (prependList_mem_ep (isEpList_rep_zero hg 2) hw)))

/-- Prepending `[0, 0, 0, g]` to `w ∈ Ep g h` lands in `Eo g h`. -/
theorem prependList_three_zeros_g_mem_eo {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) : prependList [0, 0, 0, g] w ∈ Eo g h := by
  rw [show [0, 0, 0, g] = [0] ++ [0, 0, g] from rfl, prependList_append]
  exact prependList_zero_mem_eo hg hh (mem_e_iff.mpr (.inl (prependList_mem_ep
    (isEpList_cons_single hg (isEpList_cons_pair hh .nil)) hw)))

private theorem iterate_lub_eo_zeros_lt {g h n k : ℕ} (hg : 0 < g) (hh : 0 < h)
    (hk : k < HSeq g h n) {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) :
    (lub (Eo g h))^[k] (prependList (List.replicate (n + 1) 0) w) =
      prependList (0 :: padToLen n ((lub (E g h))^[k] 0)) w := by
  let η := (lub (E g h))^[k] 0
  have hηE : η ∈ E g h := iterate_lub_e_mem hg hh (zero_mem_e hg hh) k
  have hη_ev : evalSeq (HSeq g h) η = k := evalSeq_HSeq_iterate_lub hg hh k
  have hord : ord η ≤ n := (evalSeq_HSeq_lt_iff_ord_le hg hh hηE).mp (hη_ev ▸ hk)
  obtain ⟨hlen, hof⟩ := padToLen_spec hord
  let p := padToLen n η
  have hpE : IsEList g h p := isEList_padToLen hg hηE
  have hsrc_eo : prependList (List.replicate (n + 1) 0) w ∈ Eo g h := by
    rw [List.replicate_succ, show 0 :: List.replicate n 0 = [0] ++ List.replicate n 0 from rfl,
      prependList_append]
    exact prependList_zero_mem_eo hg hh
      (mem_e_iff.mpr (.inl (prependList_mem_ep (isEpList_rep_zero hg n) hw)))
  have hdst_eo : prependList (0 :: p) w ∈ Eo g h := by
    rw [show (0 :: p) = [0] ++ p from rfl, prependList_append]
    exact prependList_zero_mem_eo hg hh (prependList_mem_e_of_isEList hpE hw)
  rw [iterate_lub_eo_eq_iff_evalH hg hh hsrc_eo hdst_eo k]
  rw [List.replicate_succ, shiftLeft_prependList_cons, shiftLeft_prependList_cons,
    evalSeq_prependList, evalSeq_prependList, hlen, List.length_replicate,
    hof, hη_ev, show ofList (List.replicate n 0) = 0 by
      simpa using ofList_append_replicate_zero [] n,
    evalSeq_zero, zero_add]
  ring

/-! ### `lem:gamma-length`, `lem:long-short-circuits-0`, and `lem:long-short-circuits` -/

/-- `lem:gamma-length`: for any colliding pair `ε < δ` in `E g h` with transition path `γ`,
`countHG1 γ < g` when `h ≤ g` (so `γ` cannot contain a long circuit, which has `g` edges of
weight `h * G 0`) and `countHG1 γ = 0` when `g ≤ h - 1`. -/
theorem gamma_length_bounds {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : InHClass g h G) {ε δ : ℕ →₀ ℕ} (hε : ε ∈ E g h) (hδ : δ ∈ E g h)
    (hlt : toColex ε < toColex δ) (heq : evalSeq G ε = evalSeq G δ)
    {γ : GammaPath g h (pair23 ε) (pair23 δ)} (hm_pos : 0 < countG2 γ)
    (hw_eq : pathWeight g h G γ = evalSeq G (tailTuple δ) - evalSeq G (tailTuple ε)) :
    (h ≤ g → countHG1 γ < g) ∧ (g ≤ h - 1 → countHG1 γ = 0) := by
  have hb := ell_bounds hg hh hG hε hδ hlt heq hm_pos hw_eq
  refine ⟨fun hle ↦ ?_, fun hle ↦ (hb.2.2.2.2.2.2.2 hle).1⟩
  have hlt_mul := (hb.2.2.2.2.2.2.1 hle).2.2.2.2.1
  have := Nat.le_mul_of_pos_right (countHG1 γ) hh
  omega

/-- Full long-circuit transition formula (`lem:long-short-circuits-0`, part 1): iterating
`lub (Eo g h)` `g^2 + h + g` times on `prependList [0, 0, 0] w` (`w ∈ Ep g h`) yields
`prependList [0, 0, 0] (lub (E g h) w)`, avoiding the short-circuit wrap `(g, h - 1) → (0, 0)`
throughout when `h ≤ g`, with exact edge counts `countG2 = g^2 + h` and `countHG1 = g`. -/
theorem longCircuit_iterate_eq {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {w : ℕ →₀ ℕ}
    (hw : w ∈ Ep g h) :
    let ε := prependList [0, 0, 0] w
    let m₁ := longCircuitLen g h
    ε ∈ Eo g h ∧
      (lub (Eo g h))^[m₁] ε = prependList [0, 0, 0] (lub (E g h) w) ∧
      countG2 (pathOfIterateLubEo hg hh (prependList_three_zeros_mem_eo hg hh hw) m₁) =
        g ^ 2 + h ∧
      countHG1 (pathOfIterateLubEo hg hh (prependList_three_zeros_mem_eo hg hh hw) m₁) = g ∧
      (h ≤ g → ∀ k < m₁,
        pair23 ((lub (Eo g h))^[k] ε) = (g, h - 1) →
          pair23 ((lub (Eo g h))^[k + 1] ε) ≠ (0, 0)) := by
  intro ε m₁
  have hε : ε ∈ Eo g h := prependList_three_zeros_mem_eo hg hh hw
  have hlub_w : lub (E g h) w ∈ E g h := lub_mem (e_subset_nnb g h) (e_infinite hg hh) w
  have hτ : prependList [0, 0, 0] (lub (E g h) w) ∈ Eo g h := by
    rw [show [0, 0, 0] = [0, 0] ++ [0] from rfl, prependList_append,
      show [0, 0] = [0] ++ [0] from rfl, prependList_append]
    exact prependList_zero_mem_eo hg hh (mem_e_iff.mpr (.inl
      (prependList_mem_ep (isEpList_cons_single hg .nil)
        (prependList_zero_mem_ep hg hh hlub_w))))
  have hit : (lub (Eo g h))^[m₁] ε = prependList [0, 0, 0] (lub (E g h) w) := by
    rw [iterate_lub_eo_eq_iff_evalH hg hh hε hτ m₁]
    have hsh1 : shiftLeft (prependList [0, 0, 0] (lub (E g h) w)) =
        prependList (List.replicate 2 0) (lub (E g h) w) := by simp
    have hsh2 : shiftLeft ε = prependList (List.replicate 2 0) w := by simp [ε]
    rw [hsh1, hsh2, ← add_gn_prepend_zeros hg hh
      (by rw [HSeq_def]; exact isRecurrenceSeq_recSeq g h 1 (g + 1)) hw,
      HSeq_two_eq_longCircuitLen, add_comm]
  have hdiff_G : ∀ a b : ℕ,
      evalSeq (recSeq g h a b) (prependList [0, 0, 0] (lub (E g h) w)) =
        recSeq g h a b 3 + evalSeq (recSeq g h a b) ε := fun a b ↦ by
    have hadd := add_gn_prepend_zeros (n := 3) hg hh (isRecurrenceSeq_recSeq g h a b) hw
    simpa [ε, List.replicate] using hadd.symm
  have hev01 := countG2_pathOfIterateLubEo_eq hg hh hε m₁
  have hlhs01 : evalSeq (recSeq g h 0 1) ((lub (Eo g h))^[m₁] ε) =
      evalSeq (recSeq g h 0 1) (prependList [0, 0, 0] (lub (E g h) w)) := congrArg _ hit
  rw [hlhs01, hdiff_G 0 1] at hev01
  have hg2_eq : countG2 (pathOfIterateLubEo hg hh hε m₁) = g ^ 2 + h := by
    have hrec : recSeq g h 0 1 3 = g ^ 2 + h := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, recSeq_add_two,
        show (1 : ℕ) + 1 = 0 + 2 from rfl, recSeq_add_two, recSeq_one, recSeq_zero]
      ring
    rw [hrec] at hev01
    omega
  have hev10 := mul_countHG1_pathOfIterateLubEo_eq hg hh hε m₁
  have hlhs10 : evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[m₁] ε) =
      evalSeq (recSeq g h 1 0) (prependList [0, 0, 0] (lub (E g h) w)) := congrArg _ hit
  rw [hlhs10, hdiff_G 1 0] at hev10
  have hhg1_eq : countHG1 (pathOfIterateLubEo hg hh hε m₁) = g := by
    have hrec : recSeq g h 1 0 3 = h * g := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, recSeq_add_two,
        show (1 : ℕ) + 1 = 0 + 2 from rfl, recSeq_add_two, recSeq_one, recSeq_zero]
      ring
    rw [hrec] at hev10
    exact Nat.eq_of_mul_eq_mul_left hh (by omega)
  refine ⟨hε, hit, hg2_eq, hhg1_eq, fun hle k hk hp hdst ↦ ?_⟩
  have hk_H : k < HSeq g h 2 := by rwa [HSeq_two_eq_longCircuitLen]
  have hk_eq := iterate_lub_eo_zeros_lt (n := 2) hg hh hk_H hw
  have hk_eo : (lub (Eo g h))^[k] ε ∈ Eo g h := iterate_lub_eo_mem hg hh hε k
  rw [Function.iterate_succ_apply'] at hdst
  rcases (pair23_lub_eo_eq_zero_iff hg hh hle hk_eo hp).mp hdst with ⟨u, _, hu_eq⟩
  have h3_lhs : ((lub (Eo g h))^[k] ε) 3 = w 0 := by
    have hlen : (padToLen 2 ((lub (E g h))^[k] 0)).length = 2 :=
      (padToLen_spec ((evalSeq_HSeq_lt_iff_ord_le hg hh
        (iterate_lub_e_mem hg hh (zero_mem_e hg hh) k)).mp
        (by rw [evalSeq_HSeq_iterate_lub hg hh k]; exact hk_H))).1
    change ((lub (Eo g h))^[k] (prependList (List.replicate 3 0) w)) 3 = w 0
    rw [hk_eq, prependList_apply]
    simp [hlen]
  have h3_rhs : ((lub (Eo g h))^[k] ε) 3 = g := by rw [hu_eq]; simp
  have hw0_lt : w 0 < g := by
    rcases ep_cases_left hw with rfl | ⟨c, hc, _, _, rfl⟩ | ⟨c, hc, _, _, rfl⟩ <;> simp <;> omega
  omega

/-- Explicit four-case description of `(lub (Eo g h))^[longCircuitLen g h] (prependList [0,0,0] w)`
from `lem:long-short-circuits-0` (first list). -/
theorem longCircuit_suffix_cases {g h : ℕ} (hg : 0 < g) (hh : 0 < h) :
    let m₁ := longCircuitLen g h
    (∀ c, c + 1 < g → ∀ u ∈ Ep g h,
      (lub (Eo g h))^[m₁] (prependList [0, 0, 0, c] u) =
        prependList [0, 0, 0, c + 1] u) ∧
    (∀ u ∈ Ep g h,
      (lub (Eo g h))^[m₁] (prependList [0, 0, 0, g - 1] u) =
        prependList [0, 0, 0, g] u) ∧
    (∀ c, c + 1 < h → ∀ u ∈ Ep g h,
      (lub (Eo g h))^[m₁] (prependList [0, 0, 0, c, g] u) =
        prependList [0, 0, 0, c + 1, g] u) ∧
    (∀ u ∈ Ep g h,
      (lub (Eo g h))^[m₁] (prependList [0, 0, 0, h - 1, g] u) =
        prependList [0, 0, 0, 0, 0] (lub (E g h) u)) := by
  intro m₁
  refine ⟨fun c hc u hu ↦ ?_, fun u hu ↦ ?_, fun c hc u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have hw : prependList [c] u ∈ Ep g h :=
      prependList_mem_ep (isEpList_cons_single (by omega) .nil) hu
    rw [show [0, 0, 0, c] = [0, 0, 0] ++ [c] from rfl, prependList_append,
      (longCircuit_iterate_eq hg hh hw).2.1, lub_e_prepend_single hg hh (by omega) hu,
      ← prependList_append]; rfl
  · have hw : prependList [g - 1] u ∈ Ep g h :=
      prependList_mem_ep (isEpList_cons_single (by omega) .nil) hu
    rw [show [0, 0, 0, g - 1] = [0, 0, 0] ++ [g - 1] from rfl, prependList_append,
      (longCircuit_iterate_eq hg hh hw).2.1, lub_e_prepend_single hg hh (by omega) hu,
      show g - 1 + 1 = g by omega, ← prependList_append]; rfl
  · have hw : prependList [c, g] u ∈ Ep g h :=
      prependList_mem_ep (isEpList_cons_pair (by omega) .nil) hu
    rw [show [0, 0, 0, c, g] = [0, 0, 0] ++ [c, g] from rfl, prependList_append,
      (longCircuit_iterate_eq hg hh hw).2.1, lub_e_prepend_pair_lt hg hh hc hu,
      ← prependList_append]; rfl
  · have hw : prependList [h - 1, g] u ∈ Ep g h :=
      prependList_mem_ep (isEpList_cons_pair (by omega) .nil) hu
    rw [show [0, 0, 0, h - 1, g] = [0, 0, 0] ++ [h - 1, g] from rfl, prependList_append,
      (longCircuit_iterate_eq hg hh hw).2.1, lub_e_prepend_pair_max hg hh hu,
      ← prependList_append]; rfl

private theorem evalSeq_cons_three (G : ℕ → ℕ) (a b c : ℕ) (w : ℕ →₀ ℕ) :
    evalSeq G (prependList [a, b, c] w) =
      a * G 0 + b * G 1 + c * G 2 + evalSeq (fun j ↦ G (j + 3)) w := by
  rw [show [a, b, c] = [a] ++ ([b] ++ [c]) from rfl, prependList_append, prependList_append,
    evalSeq_cons, evalSeq_cons, evalSeq_cons]
  ring

private theorem shortCircuit_step_eq {g h k : ℕ} (hg : 0 < g) (hh : 0 < h) (hle : h ≤ g)
    (hk : k < shortCircuitLen g h) {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) :
    ∃ b c : ℕ, b ≤ g ∧ c < h ∧
      padToLen 2 ((lub (E g h))^[k] 0) = [b, c] ∧
      (lub (Eo g h))^[k] (prependList [0, 0, 0, g] w) = prependList [0, b, c, g] w := by
  let η := (lub (E g h))^[k] 0
  have hηE : η ∈ E g h := iterate_lub_e_mem hg hh (zero_mem_e hg hh) k
  have hη_ev : evalSeq (HSeq g h) η = k := evalSeq_HSeq_iterate_lub hg hh k
  have hk_lt_H2 : k < HSeq g h 2 := by
    rw [HSeq_two_eq_longCircuitLen, longCircuitLen_def]
    have hk' := hk; rw [shortCircuitLen_def] at hk'
    nlinarith
  have hord : ord η ≤ 2 := (evalSeq_HSeq_lt_iff_ord_le hg hh hηE).mp (hη_ev ▸ hk_lt_H2)
  obtain ⟨hlen, hof⟩ := padToLen_spec hord
  let b := η 0
  let c := η 1
  have hp_eq : padToLen 2 η = [b, c] := by
    refine List.ext_getElem (by simp [hlen]) fun i h1 _ ↦ ?_
    have hi : i = 0 ∨ i = 1 := by simp [hlen] at h1; omega
    rcases hi with rfl | rfl
    · have h0 := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) hof
      simpa [ofList_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] using h0
    · have h1' := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) hof
      simpa [ofList_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] using h1'
  have hk_ev : b * 1 + c * (g + 1) = k := by
    rw [← hη_ev, evalSeq_eq_sum_range hord, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, HSeq_zero, HSeq_one]
  have hc_lt : c < h := by
    by_contra hge
    have hk' := hk; rw [shortCircuitLen_def] at hk'
    have hmul : h * (g + 1) ≤ c * (g + 1) := Nat.mul_le_mul_right _ (Nat.le_of_not_lt hge)
    nlinarith
  have hb_le : b ≤ g := by
    have h0 := mem_nnb_iff.mp (mem_e_mem_nnb hηE) 0
    rw [baseBound_def, max_eq_left (by omega)] at h0
    dsimp [b]; omega
  have hbcg_E : IsEList g h [b, c, g] := by
    have hcg : IsEpList g h [c, g] := isEpList_cons_pair hc_lt .nil
    rcases lt_or_eq_of_le hb_le with hblt | hbeq
    · exact (isEList_def g h _).mpr (.inl (isEpList_cons_single hblt hcg))
    · rw [hbeq]; exact (isEList_def g h _).mpr (.inr ⟨[c, g], rfl, hcg⟩)
  have hsrc_eo : prependList [0, 0, 0, g] w ∈ Eo g h := prependList_three_zeros_g_mem_eo hg hh hw
  have hdst_eo : prependList [0, b, c, g] w ∈ Eo g h := by
    rw [show [0, b, c, g] = [0] ++ [b, c, g] from rfl, prependList_append]
    exact prependList_zero_mem_eo hg hh (prependList_mem_e_of_isEList hbcg_E hw)
  refine ⟨b, c, hb_le, hc_lt, hp_eq, ?_⟩
  rw [iterate_lub_eo_eq_iff_evalH hg hh hsrc_eo hdst_eo k,
    show [0, b, c, g] = 0 :: [b, c, g] from rfl,
    show [0, 0, 0, g] = 0 :: [0, 0, g] from rfl,
    shiftLeft_prependList_cons, shiftLeft_prependList_cons,
    evalSeq_cons_three, evalSeq_cons_three, HSeq_zero, HSeq_one]
  omega

/-- Full short-circuit transition formula (`lem:long-short-circuits-0`, part 2): iterating
`lub (Eo g h)` `(g + 1) * h` times on `prependList [0, 0, 0, g] w` (`w ∈ Ep g h`, `h ≤ g`) yields
`prependList [0, 0, 0, 0] (lub (E g h) w)`, ending with the wrap edge `(g, h - 1) → (0, 0)`,
with exact edge counts `countG2 = g * h` and `countHG1 = h`. -/
theorem shortCircuit_iterate_eq {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hle : h ≤ g)
    {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) :
    let δ := prependList [0, 0, 0, g] w
    let m₂ := shortCircuitLen g h
    δ ∈ Eo g h ∧
      (lub (Eo g h))^[m₂] δ = prependList [0, 0, 0, 0] (lub (E g h) w) ∧
      pair23 ((lub (Eo g h))^[m₂ - 1] δ) = (g, h - 1) ∧
      pair23 ((lub (Eo g h))^[m₂] δ) = (0, 0) ∧
      countG2 (pathOfIterateLubEo hg hh (prependList_three_zeros_g_mem_eo hg hh hw) m₂) =
        g * h ∧
      countHG1 (pathOfIterateLubEo hg hh (prependList_three_zeros_g_mem_eo hg hh hw) m₂) = h := by
  intro δ m₂
  have hδ : δ ∈ Eo g h := prependList_three_zeros_g_mem_eo hg hh hw
  have hlub_w : lub (E g h) w ∈ E g h := lub_mem (e_subset_nnb g h) (e_infinite hg hh) w
  have hμ : prependList [0, 0, 0, 0] (lub (E g h) w) ∈ Eo g h := by
    rw [show [0, 0, 0, 0] = [0, 0, 0] ++ [0] from rfl, prependList_append]
    exact prependList_three_zeros_mem_eo hg hh (prependList_zero_mem_ep hg hh hlub_w)
  have hH3 : HSeq g h 3 = g * HSeq g h 2 + m₂ := by
    dsimp only [m₂]
    rw [show (3 : ℕ) = 1 + 2 from rfl, HSeq_add_two, HSeq_one, shortCircuitLen_def]; ring
  have hit : (lub (Eo g h))^[m₂] δ = prependList [0, 0, 0, 0] (lub (E g h) w) := by
    rw [iterate_lub_eo_eq_iff_evalH hg hh hδ hμ m₂]
    have hsh1 : shiftLeft (prependList [0, 0, 0, 0] (lub (E g h) w)) =
        prependList (List.replicate 3 0) (lub (E g h) w) := by simp
    have hsh2 : shiftLeft δ = prependList [0, 0, g] w := by simp [δ]
    rw [hsh1, hsh2, ← add_gn_prepend_zeros (n := 3) hg hh
      (by rw [HSeq_def]; exact isRecurrenceSeq_recSeq g h 1 (g + 1)) hw, hH3,
      evalSeq_cons_three]
    have hrep3 : prependList (List.replicate 3 0) w = prependList [0, 0, 0] w := rfl
    rw [hrep3, evalSeq_cons_three]
    ring
  have hm2_pos : 0 < m₂ := by
    dsimp only [m₂]; rw [shortCircuitLen_def]; exact Nat.mul_pos (by omega) hh
  obtain ⟨b, c, hb_le, hc_lt, _, hprev⟩ :=
    shortCircuit_step_eq (k := m₂ - 1) hg hh hle (by omega) hw
  have hprev_val : b + c * (g + 1) = m₂ - 1 := by
    have heq := (iterate_lub_eo_eq_iff_evalH hg hh hδ
      (iterate_lub_eo_mem hg hh hδ (m₂ - 1)) (m₂ - 1)).mp rfl
    rw [hprev, show δ = prependList [0, 0, 0, g] w from rfl,
      show [0, b, c, g] = 0 :: [b, c, g] from rfl,
      show [0, 0, 0, g] = 0 :: [0, 0, g] from rfl,
      shiftLeft_prependList_cons, shiftLeft_prependList_cons,
      evalSeq_cons_three, evalSeq_cons_three, HSeq_zero, HSeq_one] at heq
    omega
  have hbc_eq : b = g ∧ c = h - 1 := by
    dsimp only [m₂] at hprev_val
    rw [shortCircuitLen_def] at hprev_val
    have hmax : (h - 1) * (g + 1) + g = (g + 1) * h - 1 := by
      cases h with
      | zero => omega
      | succ h' =>
        rw [Nat.add_sub_cancel, show (g + 1) * (h' + 1) = (h' * (g + 1) + g) + 1 by ring,
          Nat.add_sub_cancel]
    have hc_le : c ≤ h - 1 := by omega
    have hc_ge : h - 1 ≤ c := by
      by_contra hlt
      have hle1 : (c + 1) * (g + 1) ≤ (h - 1) * (g + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hle1
      omega
    have hc_eq : c = h - 1 := le_antisymm hc_le hc_ge
    subst c
    exact ⟨by omega, rfl⟩
  have hp_prev : pair23 ((lub (Eo g h))^[m₂ - 1] δ) = (g, h - 1) := by
    change pair23 ((lub (Eo g h))^[m₂ - 1] (prependList [0, 0, 0, g] w)) = (g, h - 1)
    rw [hprev, hbc_eq.1, hbc_eq.2]
    simp [pair23_apply]
  have hp_end : pair23 ((lub (Eo g h))^[m₂] δ) = (0, 0) := by
    rw [hit]
    simp [pair23_apply]
  have hdiff_G : ∀ a' b' : ℕ,
      evalSeq (recSeq g h a' b') (prependList [0, 0, 0, 0] (lub (E g h) w)) =
        h * recSeq g h a' b' 2 + evalSeq (recSeq g h a' b') δ := fun a' b' ↦ by
    let G := recSeq g h a' b'
    have hadd := add_gn_prepend_zeros (n := 4) hg hh (isRecurrenceSeq_recSeq g h a' b') hw
    have hrep4 : prependList (List.replicate 4 0) = prependList [0, 0, 0, 0] := rfl
    rw [hrep4] at hadd
    have hev_μ : evalSeq G (prependList [0, 0, 0, 0] (lub (E g h) w)) =
        G 4 + evalSeq G (prependList [0, 0, 0, 0] w) := hadd.symm
    have hev_δ : evalSeq G δ = g * G 3 + evalSeq G (prependList [0, 0, 0, 0] w) := by
      dsimp [δ]
      rw [show [0, 0, 0, g] = [0] ++ [0, 0, g] from rfl,
        show [0, 0, 0, 0] = [0] ++ [0, 0, 0] from rfl,
        prependList_append, prependList_append, evalSeq_cons, evalSeq_cons,
        evalSeq_cons_three, evalSeq_cons_three]
      ring
    have hG4 : G 4 = g * G 3 + h * G 2 := recSeq_add_two g h a' b' 2
    dsimp only [G] at hev_μ hev_δ hG4
    omega
  have hev01 := countG2_pathOfIterateLubEo_eq hg hh hδ m₂
  have hlhs01 : evalSeq (recSeq g h 0 1) ((lub (Eo g h))^[m₂] δ) =
      evalSeq (recSeq g h 0 1) (prependList [0, 0, 0, 0] (lub (E g h) w)) := congrArg _ hit
  rw [hlhs01, hdiff_G 0 1] at hev01
  have hg2_eq : countG2 (pathOfIterateLubEo hg hh hδ m₂) = g * h := by
    have hrec : recSeq g h 0 1 2 = g := by
      rw [show (2 : ℕ) = 0 + 2 from rfl, recSeq_add_two, recSeq_one, recSeq_zero]; ring
    rw [hrec] at hev01
    nlinarith
  have hev10 := mul_countHG1_pathOfIterateLubEo_eq hg hh hδ m₂
  have hlhs10 : evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[m₂] δ) =
      evalSeq (recSeq g h 1 0) (prependList [0, 0, 0, 0] (lub (E g h) w)) := congrArg _ hit
  rw [hlhs10, hdiff_G 1 0] at hev10
  have hhg1_eq : countHG1 (pathOfIterateLubEo hg hh hδ m₂) = h := by
    have hrec : recSeq g h 1 0 2 = h := by
      rw [show (2 : ℕ) = 0 + 2 from rfl, recSeq_add_two, recSeq_one, recSeq_zero]; ring
    rw [hrec] at hev10
    exact Nat.eq_of_mul_eq_mul_left hh (by nlinarith)
  exact ⟨hδ, hit, hp_prev, hp_end, hg2_eq, hhg1_eq⟩

/-- Explicit four-case description of
`(lub (Eo g h))^[shortCircuitLen g h] (prependList [0,0,0,g] w)` from
`lem:long-short-circuits-0` (second list). -/
theorem shortCircuit_suffix_cases {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hle : h ≤ g) :
    let m₂ := shortCircuitLen g h
    (∀ c, c + 1 < g → ∀ u ∈ Ep g h,
      (lub (Eo g h))^[m₂] (prependList [0, 0, 0, g, c] u) =
        prependList [0, 0, 0, 0, c + 1] u) ∧
    (∀ u ∈ Ep g h,
      (lub (Eo g h))^[m₂] (prependList [0, 0, 0, g, g - 1] u) =
        prependList [0, 0, 0, 0, g] u) ∧
    (∀ c, c + 1 < h → ∀ u ∈ Ep g h,
      (lub (Eo g h))^[m₂] (prependList [0, 0, 0, g, c, g] u) =
        prependList [0, 0, 0, 0, c + 1, g] u) ∧
    (∀ u ∈ Ep g h,
      (lub (Eo g h))^[m₂] (prependList [0, 0, 0, g, h - 1, g] u) =
        prependList [0, 0, 0, 0, 0, 0] (lub (E g h) u)) := by
  intro m₂
  refine ⟨fun c hc u hu ↦ ?_, fun u hu ↦ ?_, fun c hc u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have hw : prependList [c] u ∈ Ep g h :=
      prependList_mem_ep (isEpList_cons_single (by omega) .nil) hu
    rw [show [0, 0, 0, g, c] = [0, 0, 0, g] ++ [c] from rfl, prependList_append,
      (shortCircuit_iterate_eq hg hh hle hw).2.1, lub_e_prepend_single hg hh (by omega) hu,
      ← prependList_append]; rfl
  · have hw : prependList [g - 1] u ∈ Ep g h :=
      prependList_mem_ep (isEpList_cons_single (by omega) .nil) hu
    rw [show [0, 0, 0, g, g - 1] = [0, 0, 0, g] ++ [g - 1] from rfl, prependList_append,
      (shortCircuit_iterate_eq hg hh hle hw).2.1, lub_e_prepend_single hg hh (by omega) hu,
      show g - 1 + 1 = g by omega, ← prependList_append]; rfl
  · have hw : prependList [c, g] u ∈ Ep g h :=
      prependList_mem_ep (isEpList_cons_pair (by omega) .nil) hu
    rw [show [0, 0, 0, g, c, g] = [0, 0, 0, g] ++ [c, g] from rfl, prependList_append,
      (shortCircuit_iterate_eq hg hh hle hw).2.1, lub_e_prepend_pair_lt hg hh hc hu,
      ← prependList_append]; rfl
  · have hw : prependList [h - 1, g] u ∈ Ep g h :=
      prependList_mem_ep (isEpList_cons_pair (by omega) .nil) hu
    rw [show [0, 0, 0, g, h - 1, g] = [0, 0, 0, g] ++ [h - 1, g] from rfl, prependList_append,
      (shortCircuit_iterate_eq hg hh hle hw).2.1, lub_e_prepend_pair_max hg hh hu,
      ← prependList_append]; rfl

/-- `lem:long-short-circuits`: multi-circuit transitions of length `m₂ + m₁`, `2 * m₁ + m₂`,
and `2 * m₁` depending on whether `w` begins with the single-entry block `[g - 1]` (in
particular whenever `w 0 ≠ g - 1`). -/
theorem long_short_circuits_summary {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hle : h ≤ g) :
    let m₁ := longCircuitLen g h
    let m₂ := shortCircuitLen g h
    (∀ w ∈ Ep g h,
      (lub (Eo g h))^[m₂ + m₁] (prependList [0, 0, 0, g] w) =
        prependList [0, 0, 0] (lub (E g h) (prependList [0] (lub (E g h) w)))) ∧
    (∀ u ∈ Ep g h,
      (lub (Eo g h))^[2 * m₁ + m₂] (prependList [0, 0, 0, g - 1] u) =
        prependList [0, 0, 0] (lub (E g h) (prependList [0] (lub (E g h) u)))) ∧
    (∀ w ∈ Ep g h, ¬ (∃ u ∈ Ep g h, w = prependList [g - 1] u) →
      lub (E g h) w ∈ Ep g h ∧
      (lub (Eo g h))^[2 * m₁] (prependList [0, 0, 0] w) =
        prependList [0, 0, 0] (lub (E g h) (lub (E g h) w))) ∧
    (∀ w ∈ Ep g h, w 0 ≠ g - 1 →
      lub (E g h) w ∈ Ep g h ∧
      (lub (Eo g h))^[2 * m₁] (prependList [0, 0, 0] w) =
        prependList [0, 0, 0] (lub (E g h) (lub (E g h) w))) := by
  intro m₁ m₂
  have hnot_g1 : ∀ w ∈ Ep g h, ¬ (∃ u ∈ Ep g h, w = prependList [g - 1] u) →
      lub (E g h) w ∈ Ep g h ∧
      (lub (Eo g h))^[2 * m₁] (prependList [0, 0, 0] w) =
        prependList [0, 0, 0] (lub (E g h) (lub (E g h) w)) := fun w hw hne ↦ by
    have hlub_ep : lub (E g h) w ∈ Ep g h := by
      rcases ep_cases_left hw with rfl | ⟨c, hc, v, hv, rfl⟩ | ⟨c, hc, v, hv, rfl⟩
      · have hg1 : 1 < g := by
          by_contra hg_le
          have hg_eq : g = 1 := by omega
          exact hne ⟨0, zero_mem_ep hg hh, by rw [hg_eq]; ext k; cases k <;> simp⟩
        rw [lub_e_zero hg hh]
        exact mem_ep_single hg hh hg1
      · have hc_ne : c ≠ g - 1 := fun hce ↦ hne ⟨v, hv, by rw [hce]⟩
        rw [lub_e_prepend_single hg hh hc hv]
        exact prependList_mem_ep (isEpList_cons_single (by omega) .nil) hv
      · rcases Nat.lt_or_eq_of_le (by omega : c ≤ h - 1) with hlt | rfl
        · rw [lub_e_prepend_pair_lt hg hh (by omega) hv]
          exact prependList_mem_ep (isEpList_cons_pair (by omega) .nil) hv
        · rw [lub_e_prepend_pair_max hg hh hv, show [0, 0] = [0] ++ [0] from rfl,
            prependList_append]
          exact prependList_mem_ep (isEpList_cons_single hg .nil)
            (prependList_zero_mem_ep hg hh (lub_mem (e_subset_nnb g h) (e_infinite hg hh) v))
    refine ⟨hlub_ep, ?_⟩
    rw [show 2 * m₁ = m₁ + m₁ from Nat.two_mul m₁, Function.iterate_add_apply,
      (longCircuit_iterate_eq hg hh hw).2.1, (longCircuit_iterate_eq hg hh hlub_ep).2.1]
  refine ⟨fun w hw ↦ ?_, fun u hu ↦ ?_, hnot_g1, fun w hw hne ↦
    hnot_g1 w hw fun ⟨_, _, heq⟩ ↦ hne (by simpa using congrArg (· 0) heq)⟩
  · have hlub_w : lub (E g h) w ∈ E g h := lub_mem (e_subset_nnb g h) (e_infinite hg hh) w
    have hw' : prependList [0] (lub (E g h) w) ∈ Ep g h := prependList_zero_mem_ep hg hh hlub_w
    rw [Nat.add_comm m₂ m₁, Function.iterate_add_apply,
      (shortCircuit_iterate_eq hg hh hle hw).2.1,
      show [0, 0, 0, 0] = [0, 0, 0] ++ [0] from rfl, prependList_append,
      (longCircuit_iterate_eq hg hh hw').2.1]
  · have hlub_u : lub (E g h) u ∈ E g h := lub_mem (e_subset_nnb g h) (e_infinite hg hh) u
    have hu' : prependList [0] (lub (E g h) u) ∈ Ep g h := prependList_zero_mem_ep hg hh hlub_u
    rw [show 2 * m₁ + m₂ = m₁ + (m₂ + m₁) by ring,
      Nat.add_comm m₁ (m₂ + m₁), Function.iterate_add_apply,
      (longCircuit_suffix_cases hg hh).2.1 u hu,
      Nat.add_comm m₂ m₁, Function.iterate_add_apply,
      (shortCircuit_iterate_eq hg hh hle hu).2.1,
      show [0, 0, 0, 0] = [0, 0, 0] ++ [0] from rfl, prependList_append,
      (longCircuit_iterate_eq hg hh hu').2.1]

/-! ### Circuit roots and suffix-invariance (`lem:circuit-roots`) -/

/-- Circuit root of `ε ∈ Eo g h`: obtained by replacing the second and third entries `(ε 1, ε 2)`
with `(0, 0)`, i.e., `prependList [0, 0, 0] (shiftLeft^[3] ε)`. -/
noncomputable def circuitRoot (ε : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  prependList [0, 0, 0] (shiftLeft (shiftLeft (shiftLeft ε)))

/-- Unfolding equation for `circuitRoot`. -/
theorem circuitRoot_def (ε : ℕ →₀ ℕ) :
    circuitRoot ε = prependList [0, 0, 0] (shiftLeft (shiftLeft (shiftLeft ε))) := by
  rfl

private theorem circuitRoot_apply_lt (ε : ℕ →₀ ℕ) {k : ℕ} (hk : k < 3) :
    circuitRoot ε k = 0 := by
  rw [circuitRoot_def, prependList_apply]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp

private theorem circuitRoot_apply_add_three (ε : ℕ →₀ ℕ) (k : ℕ) :
    circuitRoot ε (k + 3) = ε (k + 3) := by
  rw [circuitRoot_def, prependList_apply]
  simp [shiftLeft_apply, Nat.add_assoc]

/-- When `h ≤ g` and `ε ∈ Eo g h`, `circuitRoot ε` is the largest tuple `τ ∈ Eo g h` with
`τ ≤ ε` and `pair23 τ = (0, 0)`. -/
theorem circuitRoot_spec {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hle : h ≤ g)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h) :
    circuitRoot ε ∈ Eo g h ∧
      pair23 (circuitRoot ε) = (0, 0) ∧
      toColex (circuitRoot ε) ≤ toColex ε ∧
      (∀ τ ∈ Eo g h, pair23 τ = (0, 0) → toColex τ ≤ toColex ε →
        toColex τ ≤ toColex (circuitRoot ε)) ∧
      ((∃ u, IsSemiProperBlock g h u ∧ ∃ w ∈ Ep g h,
          circuitRoot ε = prependList ([0, 0, 0] ++ u) w ∧
          ∃ s < longCircuitLen g h, (lub (Eo g h))^[s] (circuitRoot ε) = ε) ∨
        (∃ w ∈ Ep g h, circuitRoot ε = prependList [0, 0, 0, g] w ∧
          ∃ s < shortCircuitLen g h, (lub (Eo g h))^[s] (circuitRoot ε) = ε)) := by
  let s₃ := shiftLeft (shiftLeft (shiftLeft ε))
  have hs1 : shiftLeft ε ∈ E g h := shiftLeft_mem_e_of_eo hε
  have hs2 : shiftLeft (shiftLeft ε) ∈ E g h := shiftLeft_mem_e hs1
  have hs3 : s₃ ∈ E g h := shiftLeft_mem_e hs2
  have hcr_eo : circuitRoot ε ∈ Eo g h := by
    rw [circuitRoot_def, show [0, 0, 0] = [0, 0] ++ [0] from rfl, prependList_append,
      show [0, 0] = [0] ++ [0] from rfl, prependList_append]
    exact prependList_zero_mem_eo hg hh (mem_e_iff.mpr (.inl
      (prependList_mem_ep (isEpList_cons_single hg .nil)
        (prependList_zero_mem_ep hg hh hs3))))
  have hp23 : pair23 (circuitRoot ε) = (0, 0) := by
    rw [pair23_apply, circuitRoot_apply_lt ε (by omega), circuitRoot_apply_lt ε (by omega)]
  have hcr_eq_of_zero : ∀ {τ : ℕ →₀ ℕ}, τ 0 = 0 → τ 1 = 0 → τ 2 = 0 →
      (∀ k, τ (k + 3) = ε (k + 3)) → τ = circuitRoot ε := fun {τ} h0 h1 h2 hge ↦ by
    ext k
    rcases k with _ | _ | _ | k
    · rw [h0, circuitRoot_apply_lt ε (by omega)]
    · rw [h1, circuitRoot_apply_lt ε (by omega)]
    · rw [h2, circuitRoot_apply_lt ε (by omega)]
    · rw [hge k, circuitRoot_apply_add_three]
  have hle_cr : toColex (circuitRoot ε) ≤ toColex ε := by
    by_cases h12 : ε 1 = 0 ∧ ε 2 = 0
    · rw [← hcr_eq_of_zero (mem_eo_iff.mp hε).2 h12.1 h12.2 (fun _ ↦ rfl)]
    · refine le_of_lt ?_
      by_cases h2 : ε 2 = 0
      · have h1 : 0 < ε 1 := by omega
        refine toColex_lt_iff.mpr ⟨1, by rw [circuitRoot_apply_lt ε (by omega)]; exact h1,
          fun k hk ↦ ?_⟩
        rcases k with _ | _ | _ | k
        · omega
        · omega
        · rw [circuitRoot_apply_lt ε (by omega), h2]
        · exact circuitRoot_apply_add_three ε k
      · refine toColex_lt_iff.mpr ⟨2,
          by rw [circuitRoot_apply_lt ε (by omega)]; exact Nat.pos_of_ne_zero h2,
          fun k hk ↦ ?_⟩
        rcases k with _ | _ | _ | k <;> [omega; omega; omega;
          exact circuitRoot_apply_add_three ε k]
  have hmax : ∀ τ ∈ Eo g h, pair23 τ = (0, 0) → toColex τ ≤ toColex ε →
      toColex τ ≤ toColex (circuitRoot ε) := fun τ hτ hpτ hτle ↦ by
    have hτ0 : τ 0 = 0 := (mem_eo_iff.mp hτ).2
    have hτ1 : τ 1 = 0 := by simpa [pair23_apply] using congrArg Prod.fst hpτ
    have hτ2 : τ 2 = 0 := by simpa [pair23_apply] using congrArg Prod.snd hpτ
    rcases eq_or_lt_of_le hτle with hτeq | hτlt
    · have hτe : τ = ε := toColex.injective hτeq
      subst τ
      rw [← hcr_eq_of_zero hτ0 hτ1 hτ2 (fun _ ↦ rfl)]
    · rcases toColex_lt_iff.mp hτlt with ⟨m, hm, hgt⟩
      by_cases hm3 : m < 3
      · rw [hcr_eq_of_zero hτ0 hτ1 hτ2 (fun k ↦ hgt (k + 3) (by omega))]
      · refine le_of_lt (toColex_lt_iff.mpr ⟨m, ?_, fun k hk ↦ ?_⟩)
        · rw [show m = (m - 3) + 3 by omega, circuitRoot_apply_add_three]
          simpa [show (m - 3) + 3 = m by omega] using hm
        · rw [show k = (k - 3) + 3 by omega, circuitRoot_apply_add_three]
          simpa [show (k - 3) + 3 = k by omega] using hgt k hk
  have hε_sh : shiftLeft ε = prependList [ε 1, ε 2] s₃ := by
    ext k; rcases k with _ | _ | k <;> simp [s₃, shiftLeft_apply]
  have hcr_sh : shiftLeft (circuitRoot ε) = prependList [0, 0] s₃ := by
    rw [circuitRoot_def, show [0, 0, 0] = 0 :: [0, 0] from rfl, shiftLeft_prependList_cons]
  have h1_le_g : ε 1 ≤ g := by
    have := mem_nnb_iff.mp (mem_e_mem_nnb hs1) 0
    rw [baseBound_def, max_eq_left (by omega), shiftLeft_apply, zero_add] at this
    omega
  have hev_step : (lub (Eo g h))^[ε 1 * 1 + ε 2 * (g + 1)] (circuitRoot ε) = ε := by
    rw [iterate_lub_eo_eq_iff_evalH hg hh hcr_eo hε (ε 1 * 1 + ε 2 * (g + 1)),
      hε_sh, hcr_sh,
      show [ε 1, ε 2] = [ε 1] ++ [ε 2] from rfl, prependList_append,
      evalSeq_cons, evalSeq_cons,
      show [0, 0] = [0] ++ [0] from rfl, prependList_append,
      evalSeq_cons, evalSeq_cons, HSeq_zero, HSeq_one]
    ring
  refine ⟨hcr_eo, hp23, hle_cr, hmax, ?_⟩
  rcases e_cases_left hs3 with hs3_ep | ⟨w, hw, hs3_eq⟩
  · have hu_split : ∃ u, IsSemiProperBlock g h u ∧ ∃ w ∈ Ep g h, s₃ = prependList u w := by
      rcases ep_cases_left hs3_ep with h0 | ⟨c, hc, w, hw, heq⟩ | ⟨c, hc, w, hw, heq⟩
      · refine ⟨[0], (isSemiProperBlock_def g h [0]).mpr ⟨hg, hh, .inl ⟨0, hg, rfl⟩⟩,
          0, zero_mem_ep hg hh, ?_⟩
        rw [h0]; ext k; cases k <;> simp
      · exact ⟨[c], (isSemiProperBlock_def g h [c]).mpr ⟨hg, hh, .inl ⟨c, hc, rfl⟩⟩,
          w, hw, heq⟩
      · exact ⟨[c, g], (isSemiProperBlock_def g h [c, g]).mpr ⟨hg, hh, .inr ⟨c, hc, rfl⟩⟩,
          w, hw, heq⟩
    rcases hu_split with ⟨u, hu, w, hw, hs3_eq⟩
    have hcr_form : circuitRoot ε = prependList ([0, 0, 0] ++ u) w := by
      rw [circuitRoot_def, show shiftLeft (shiftLeft (shiftLeft ε)) = s₃ from rfl,
        hs3_eq, prependList_append]
    have hep0_lt : ∀ {v : ℕ →₀ ℕ}, v ∈ Ep g h → v 0 < g := fun {v} hv ↦ by
      rcases ep_cases_left hv with rfl | ⟨c, hc, _, _, rfl⟩ | ⟨c, hc, _, _, rfl⟩ <;>
        simp <;> omega
    have hs_lt : ε 1 * 1 + ε 2 * (g + 1) < longCircuitLen g h := by
      rw [longCircuitLen_def]
      have h10 : shiftLeft ε 0 = ε 1 := shiftLeft_apply ε 0
      have h11 : shiftLeft ε 1 = ε 2 := shiftLeft_apply ε 1
      rw [← h10, ← h11]
      rcases e_cases_left hs1 with hs1_ep | ⟨w', hw', heq1⟩
      · rcases ep_cases_left hs1_ep with h0 | ⟨a, ha, v', hv', heq1⟩ | ⟨c, hc, v', _, heq1⟩
        · rw [h0]; simp; omega
        · have hv0 := hep0_lt hv'
          have hp0 : (prependList [a] v') 0 = a := by simp
          have hp1 : (prependList [a] v') 1 = v' 0 := by simp
          rw [heq1, hp0, hp1]; nlinarith
        · have hp0 : (prependList [c, g] v') 0 = c := by simp
          have hp1 : (prependList [c, g] v') 1 = g := by simp
          rw [heq1, hp0, hp1]; nlinarith
      · have hw0 := hep0_lt hw'
        have hp0 : (prependList [g] w') 0 = g := by simp
        have hp1 : (prependList [g] w') 1 = w' 0 := by simp
        rw [heq1, hp0, hp1]; nlinarith
    exact .inl ⟨u, hu, w, hw, hcr_form, ε 1 * 1 + ε 2 * (g + 1), hs_lt, hev_step⟩
  · have hcr_form : circuitRoot ε = prependList [0, 0, 0, g] w := by
      rw [circuitRoot_def, show shiftLeft (shiftLeft (shiftLeft ε)) = s₃ from rfl,
        hs3_eq, ← prependList_append]; rfl
    have hs3_em : s₃ ∈ Em g h := hs3_eq ▸ prependList_mem_em hw
    have h2_lt_h : ε 2 < h := by
      rcases e_cases_left hs2 with hs2_ep | ⟨v', hv', heq2⟩
      · rcases ep_cases_left hs2_ep with h0 | ⟨_, _, v', hv', heq2⟩ | ⟨c, hc, _, _, heq2⟩
        · have h30_z : s₃ 0 = 0 := by simp [s₃, h0]
          have h30_g : s₃ 0 = g := by simp [hs3_eq]
          omega
        · have hv'_eq : s₃ = v' := by simp [s₃, heq2]
          exact absurd (hv'_eq ▸ hv') (Set.disjoint_right.mp (ep_disjoint_em g h) hs3_em)
        · have h2c : ε 2 = c := by simpa [shiftLeft_apply] using congrArg (· 0) heq2
          omega
      · have hv'_eq : s₃ = v' := by simp [s₃, heq2]
        exact absurd (hv'_eq ▸ hv') (Set.disjoint_right.mp (ep_disjoint_em g h) hs3_em)
    have hs_lt : ε 1 * 1 + ε 2 * (g + 1) < shortCircuitLen g h := by
      rw [shortCircuitLen_def]
      nlinarith
    exact .inr ⟨w, hw, hcr_form, ε 1 * 1 + ε 2 * (g + 1), hs_lt, hev_step⟩

/-- First-entry admissibility criterion for `Finsupp.single 0 t + η ∈ E g h` when `η ∈ Eo g h`:
`t ≤ g` when `shiftLeft η ∈ Ep g h`, and `t < h` when `shiftLeft η ∈ Em g h`. -/
theorem single_add_mem_e_iff_of_eo {g h : ℕ} (hg : 0 < g)
    {η : ℕ →₀ ℕ} (hη : η ∈ Eo g h) (t : ℕ) :
    (shiftLeft η ∈ Ep g h → (Finsupp.single 0 t + η ∈ E g h ↔ t ≤ g)) ∧
    (shiftLeft η ∈ Em g h → (Finsupp.single 0 t + η ∈ E g h ↔ t < h)) := by
  have hη0 : η 0 = 0 := (mem_eo_iff.mp hη).2
  have hadd_eq : Finsupp.single 0 t + η = prependList [t] (shiftLeft η) := by
    ext k; cases k with
    | zero => simp [hη0]
    | succ k => simp [shiftLeft_apply]
  rw [hadd_eq]
  refine ⟨fun hEp ↦ ⟨fun hmem ↦ ?_, fun ht ↦ ?_⟩, fun hEm ↦ ?_⟩
  · rcases e_cases_left hmem with h1 | ⟨_, _, heq⟩
    · rcases ep_cases_left h1 with h0 | ⟨c, hc, _, _, heq⟩ | ⟨c, _, v, hv, heq⟩
      · have : t = 0 := by simpa using congrArg (· 0) h0
        omega
      · have : t = c := by simpa using congrArg (· 0) heq
        omega
      · have hsh : shiftLeft η = prependList [g] v := by
          simpa only [shiftLeft_prependList_cons, prependList_nil] using congrArg shiftLeft heq
        exact absurd hEp (Set.disjoint_right.mp (ep_disjoint_em g h)
          (hsh ▸ prependList_mem_em hv))
    · have : t = g := by simpa using congrArg (· 0) heq
      omega
  · rcases lt_or_eq_of_le ht with hlt | rfl
    · exact mem_e_iff.mpr (.inl (prependList_mem_ep (isEpList_cons_single hlt .nil) hEp))
    · exact mem_e_iff.mpr (.inr (prependList_mem_em hEp))
  · rcases e_cases_left (shiftLeft_mem_e_of_eo hη) with hEp | ⟨w, hw, hsh_eq⟩
    · exact absurd hEp (Set.disjoint_right.mp (ep_disjoint_em g h) hEm)
    · rw [hsh_eq, ← prependList_append, show [t] ++ [g] = [t, g] from rfl]
      refine ⟨fun hmem ↦ ?_, fun ht ↦
        mem_e_iff.mpr (.inl (prependList_mem_ep (isEpList_cons_pair ht .nil) hw))⟩
      rcases e_cases_left hmem with h1 | ⟨v, hv, heq⟩
      · rcases ep_cases_left h1 with h0 | ⟨c, _, v, hv, heq⟩ | ⟨c, hc, _, _, heq⟩
        · have : g = 0 := by simpa using congrArg (· 1) h0
          omega
        · have hv_eq : v = prependList [g] w := by
            simpa only [shiftLeft_prependList_cons, prependList_nil] using
              (congrArg shiftLeft heq).symm
          exact absurd hv (Set.disjoint_right.mp (ep_disjoint_em g h)
            (hv_eq ▸ prependList_mem_em hw))
        · have : t = c := by simpa using congrArg (· 0) heq
          omega
      · have hv_eq : v = prependList [g] w := by
          simpa only [shiftLeft_prependList_cons, prependList_nil] using
            (congrArg shiftLeft heq).symm
        exact absurd hv (Set.disjoint_right.mp (ep_disjoint_em g h)
          (hv_eq ▸ prependList_mem_em hw))

private theorem long_block_step_indep {g h k : ℕ} (hg : 0 < g) (hh : 0 < h) (hle : h ≤ g)
    (hk : k < longCircuitLen g h) {z₁ z₂ : ℕ →₀ ℕ} (hz₁ : z₁ ∈ Ep g h) (hz₂ : z₂ ∈ Ep g h) :
    pair23 ((lub (Eo g h))^[k] (prependList [0, 0, 0] z₁)) =
      pair23 ((lub (Eo g h))^[k] (prependList [0, 0, 0] z₂)) ∧
    (shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0, 0] z₁)) ∈ Em g h ↔
      shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0, 0] z₂)) ∈ Em g h) := by
  have hk_H : k < HSeq g h 2 := by rwa [HSeq_two_eq_longCircuitLen]
  let η := (lub (E g h))^[k] 0
  have hηE : η ∈ E g h := iterate_lub_e_mem hg hh (zero_mem_e hg hh) k
  have hord : ord η ≤ 2 := (evalSeq_HSeq_lt_iff_ord_le hg hh hηE).mp
    (by dsimp [η]; rw [evalSeq_HSeq_iterate_lub hg hh k]; exact hk_H)
  obtain ⟨hlen, hof⟩ := padToLen_spec hord
  let b := η 0
  let c := η 1
  have hp_eq : padToLen 2 η = [b, c] := by
    refine List.ext_getElem (by simp [hlen]) fun i h1 _ ↦ ?_
    rcases (by simp [hlen] at h1; omega : i = 0 ∨ i = 1) with rfl | rfl
    · simpa [ofList_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] using
        congrArg (fun f : ℕ →₀ ℕ ↦ f 0) hof
    · simpa [ofList_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] using
        congrArg (fun f : ℕ →₀ ℕ ↦ f 1) hof
  have hp_eq' : padToLen 2 ((lub (E g h))^[k] 0) = [b, c] := hp_eq
  have heq1 : (lub (Eo g h))^[k] (prependList [0, 0, 0] z₁) = prependList [0, b, c] z₁ := by
    have hit := iterate_lub_eo_zeros_lt (n := 2) hg hh hk_H hz₁
    rw [hp_eq'] at hit
    exact hit
  have heq2 : (lub (Eo g h))^[k] (prependList [0, 0, 0] z₂) = prependList [0, b, c] z₂ := by
    have hit := iterate_lub_eo_zeros_lt (n := 2) hg hh hk_H hz₂
    rw [hp_eq'] at hit
    exact hit
  rw [heq1, heq2]
  have hem_iff : ∀ {z : ℕ →₀ ℕ}, z ∈ Ep g h →
      (shiftLeft (prependList [0, b, c] z) ∈ Em g h ↔ b = g) := fun {z} hz ↦ by
    rw [show [0, b, c] = 0 :: [b, c] from rfl, shiftLeft_prependList_cons]
    refine ⟨fun hEm ↦ ?_, fun hbg ↦ ?_⟩
    · rcases mem_em_def.mp hEm with ⟨_, _, h0, _⟩
      simpa using h0
    · have hη_bc : prependList [g, c] 0 ∈ E g h := by
        rw [prependList_zero]
        have hof' : ofList [b, c] = η := by rwa [hp_eq] at hof
        have hbc_eq : [g, c] = [b, c] := by rw [hbg]
        rw [hbc_eq, hof']
        exact hηE
      have hc_lt : c < g := by
        rcases e_cases_left hη_bc with hEp | ⟨v, hv, heq⟩
        · rcases ep_cases_left hEp with h0 | ⟨a, ha, _, _, heq⟩ | ⟨a, ha, _, _, heq⟩
          · have : g = 0 := by simpa using congrArg (· 0) h0
            omega
          · have : g = a := by simpa using congrArg (· 0) heq
            omega
          · have : g = a := by simpa using congrArg (· 0) heq
            omega
        · have hvc : v 0 = c := by
            have := congrArg (· 1) heq
            simpa using this.symm
          rw [← hvc]
          rcases ep_cases_left hv with rfl | ⟨a, ha, _, _, rfl⟩ | ⟨a, ha, _, _, rfl⟩ <;>
            simp <;> omega
      rw [hbg, show [g, c] = [g] ++ [c] from rfl, prependList_append]
      exact prependList_mem_em (prependList_mem_ep (isEpList_cons_single hc_lt .nil) hz)
  exact ⟨by simp [pair23_apply], (hem_iff hz₁).trans (hem_iff hz₂).symm⟩

private theorem short_block_step_indep {g h k : ℕ} (hg : 0 < g) (hh : 0 < h) (hle : h ≤ g)
    (hk : k < shortCircuitLen g h) {z₁ z₂ : ℕ →₀ ℕ} (hz₁ : z₁ ∈ Ep g h) (hz₂ : z₂ ∈ Ep g h) :
    pair23 ((lub (Eo g h))^[k] (prependList [0, 0, 0, g] z₁)) =
      pair23 ((lub (Eo g h))^[k] (prependList [0, 0, 0, g] z₂)) ∧
    (shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0, 0, g] z₁)) ∈ Em g h ↔
      shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0, 0, g] z₂)) ∈ Em g h) := by
  obtain ⟨b₁, c₁, _, hc₁, hp₁, heq₁⟩ := shortCircuit_step_eq hg hh hle hk hz₁
  obtain ⟨b₂, c₂, _, _, hp₂, heq₂⟩ := shortCircuit_step_eq hg hh hle hk hz₂
  have hbc : [b₁, c₁] = [b₂, c₂] := hp₁.symm.trans hp₂
  have hb_eq : b₂ = b₁ := (List.cons.inj hbc).1.symm
  have hc_eq : c₂ = c₁ := (List.cons.inj (List.cons.inj hbc).2).1.symm
  rw [heq₁, heq₂, hb_eq, hc_eq]
  have hem_iff : ∀ {z : ℕ →₀ ℕ}, z ∈ Ep g h →
      (shiftLeft (prependList [0, b₁, c₁, g] z) ∈ Em g h ↔ b₁ = g) := fun {z} hz ↦ by
    rw [show [0, b₁, c₁, g] = 0 :: [b₁, c₁, g] from rfl, shiftLeft_prependList_cons]
    refine ⟨fun hEm ↦ ?_, fun hbg ↦ ?_⟩
    · rcases mem_em_def.mp hEm with ⟨_, _, h0, _⟩
      simpa using h0
    · rw [hbg, show [g, c₁, g] = [g] ++ [c₁, g] from rfl, prependList_append]
      exact prependList_mem_em (prependList_mem_ep (isEpList_cons_pair hc₁ .nil) hz)
  exact ⟨by simp [pair23_apply], (hem_iff hz₁).trans (hem_iff hz₂).symm⟩

/-- Minimal circuit-horizon length in `lem:circuit-roots` for a circuit root
`prependList ([0, 0, 0] ++ u) w` (`IsSemiProperBlock g h u` or `u = [g]`):
`shortCircuitLen g h + longCircuitLen g h` if `u = [g]`,
`2 * longCircuitLen g h + shortCircuitLen g h` if `u = [g - 1]`, and
`2 * longCircuitLen g h` otherwise. -/
def circuitHorizon (g h : ℕ) (u : List ℕ) : ℕ :=
  if u = [g] then shortCircuitLen g h + longCircuitLen g h
  else if u = [g - 1] then 2 * longCircuitLen g h + shortCircuitLen g h
  else 2 * longCircuitLen g h

/-- Unfolding equation for `circuitHorizon`. -/
theorem circuitHorizon_def (g h : ℕ) (u : List ℕ) :
    circuitHorizon g h u =
      if u = [g] then shortCircuitLen g h + longCircuitLen g h
      else if u = [g - 1] then 2 * longCircuitLen g h + shortCircuitLen g h
      else 2 * longCircuitLen g h := by
  rfl

private theorem isEpList_of_semiProperBlock {g h : ℕ} {u : List ℕ}
    (hu : IsSemiProperBlock g h u) : IsEpList g h u := by
  rcases (isSemiProperBlock_def g h u).mp hu with ⟨_, _, ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩⟩
  · exact isEpList_cons_single hc .nil
  · exact isEpList_cons_pair hc .nil

/-- Membership in `Eo g h` for any circuit root `prependList ([0, 0, 0] ++ u) w` with
`IsSemiProperBlock g h u ∨ u = [g]` and `w ∈ Ep g h`. -/
theorem root_mem_eo_of_block {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {u : List ℕ} (hu : IsSemiProperBlock g h u ∨ u = [g])
    {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) :
    prependList ([0, 0, 0] ++ u) w ∈ Eo g h := by
  rcases hu with hsp | rfl
  · rw [prependList_append]
    exact prependList_three_zeros_mem_eo hg hh
      (prependList_mem_ep (isEpList_of_semiProperBlock hsp) hw)
  · exact prependList_three_zeros_g_mem_eo hg hh hw

private theorem not_prepend_g_sub_one_of_ne {g h : ℕ} {u : List ℕ}
    (hsp : IsSemiProperBlock g h u) (hne : u ≠ [g - 1]) {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) :
    ¬ ∃ u' ∈ Ep g h, prependList u w = prependList [g - 1] u' := by
  rintro ⟨u', hu', heq⟩
  rcases (isSemiProperBlock_def g h u).mp hsp with ⟨_, _, ⟨c, _, rfl⟩ | ⟨c, _, rfl⟩⟩
  · have hcg : c = g - 1 := by simpa using congrArg (· 0) heq
    exact hne (by rw [hcg])
  · have hu'_eq : prependList [g] w = u' := by
      simpa only [shiftLeft_prependList_cons, prependList_nil] using congrArg shiftLeft heq
    exact Set.disjoint_left.mp (ep_disjoint_em g h) (hu'_eq ▸ hu') (prependList_mem_em hw)

/-- `lem:circuit-roots`: for every circuit root `rᵢ = prependList ([0, 0, 0] ++ u) wᵢ`
(`IsSemiProperBlock g h u ∨ u = [g]`, `w₁, w₂ ∈ Ep g h`) when `h ≤ g`, the traced `Γ_G`
vertices `pair23`, first-entry block flags `Em`/`Ep`, first-entry extension admissibility, and
edge counts `countG2`/`countHG1` agree across `0 ≤ k ≤ circuitHorizon g h u`; moreover any
segment starting at offset `s` (`s < m₂` if `u = [g]`, `s < m₁` otherwise) with `countHG1 < g`
stays strictly inside `circuitHorizon g h u`. -/
theorem circuit_roots_invariance {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hle : h ≤ g)
    {u : List ℕ} (hu : IsSemiProperBlock g h u ∨ u = [g])
    {w₁ w₂ : ℕ →₀ ℕ} (hw₁ : w₁ ∈ Ep g h) (hw₂ : w₂ ∈ Ep g h) :
    let r₁ := prependList ([0, 0, 0] ++ u) w₁
    let r₂ := prependList ([0, 0, 0] ++ u) w₂
    let N := circuitHorizon g h u
    r₁ ∈ Eo g h ∧ r₂ ∈ Eo g h ∧
    (∀ k ≤ N,
      pair23 ((lub (Eo g h))^[k] r₁) = pair23 ((lub (Eo g h))^[k] r₂) ∧
      (shiftLeft ((lub (Eo g h))^[k] r₁) ∈ Em g h ↔
        shiftLeft ((lub (Eo g h))^[k] r₂) ∈ Em g h) ∧
      (shiftLeft ((lub (Eo g h))^[k] r₁) ∈ Ep g h ↔
        shiftLeft ((lub (Eo g h))^[k] r₂) ∈ Ep g h) ∧
      (∀ t : ℕ, Finsupp.single 0 t + (lub (Eo g h))^[k] r₁ ∈ E g h ↔
        Finsupp.single 0 t + (lub (Eo g h))^[k] r₂ ∈ E g h)) ∧
    (∀ n ≤ N,
      countG2 (pathOfIterateLubEo hg hh (root_mem_eo_of_block hg hh hu hw₁) n) =
        countG2 (pathOfIterateLubEo hg hh (root_mem_eo_of_block hg hh hu hw₂) n) ∧
      countHG1 (pathOfIterateLubEo hg hh (root_mem_eo_of_block hg hh hu hw₁) n) =
        countHG1 (pathOfIterateLubEo hg hh (root_mem_eo_of_block hg hh hu hw₂) n)) ∧
    (∀ s n : ℕ,
      s < (if u = [g] then shortCircuitLen g h else longCircuitLen g h) →
      countHG1 (pathOfIterateLubEo hg hh
        (iterate_lub_eo_mem hg hh (root_mem_eo_of_block hg hh hu hw₁) s) n) < g →
      s + n < N) := by
  intro r₁ r₂ N
  let m₁ := longCircuitLen g h
  let m₂ := shortCircuitLen g h
  have hr₁ : r₁ ∈ Eo g h := root_mem_eo_of_block hg hh hu hw₁
  have hr₂ : r₂ ∈ Eo g h := root_mem_eo_of_block hg hh hu hw₂
  have hprefix : ∃ P : ℕ, N = P + m₁ ∧
      (if u = [g] then m₂ else m₁) ≤ P ∧
      (∃ z₁ ∈ Ep g h, ∃ z₂ ∈ Ep g h,
        (lub (Eo g h))^[P] r₁ = prependList [0, 0, 0] z₁ ∧
        (lub (Eo g h))^[P] r₂ = prependList [0, 0, 0] z₂ ∧
        ∀ k < P,
          pair23 ((lub (Eo g h))^[k] r₁) = pair23 ((lub (Eo g h))^[k] r₂) ∧
          (shiftLeft ((lub (Eo g h))^[k] r₁) ∈ Em g h ↔
            shiftLeft ((lub (Eo g h))^[k] r₂) ∈ Em g h)) := by
    by_cases hug : u = [g]
    · subst u
      have hN : N = m₂ + m₁ := by simp [N, circuitHorizon_def, m₁, m₂]
      have hz₁ : prependList [0] (lub (E g h) w₁) ∈ Ep g h :=
        prependList_zero_mem_ep hg hh (lub_mem (e_subset_nnb g h) (e_infinite hg hh) w₁)
      have hz₂ : prependList [0] (lub (E g h) w₂) ∈ Ep g h :=
        prependList_zero_mem_ep hg hh (lub_mem (e_subset_nnb g h) (e_infinite hg hh) w₂)
      refine ⟨m₂, hN, by simp, _, hz₁, _, hz₂, ?_, ?_, fun k hk ↦
        short_block_step_indep hg hh hle hk hw₁ hw₂⟩
      · rw [← prependList_append]
        exact (shortCircuit_iterate_eq hg hh hle hw₁).2.1
      · rw [← prependList_append]
        exact (shortCircuit_iterate_eq hg hh hle hw₂).2.1
    · have hsp : IsSemiProperBlock g h u := hu.resolve_right hug
      by_cases hug1 : u = [g - 1]
      · subst u
        have hN : N = (m₁ + m₂) + m₁ := by
          simp only [N, circuitHorizon_def, hug, ↓reduceIte, m₁, m₂]; ring
        have hz₁ : prependList [0] (lub (E g h) w₁) ∈ Ep g h :=
          prependList_zero_mem_ep hg hh (lub_mem (e_subset_nnb g h) (e_infinite hg hh) w₁)
        have hz₂ : prependList [0] (lub (E g h) w₂) ∈ Ep g h :=
          prependList_zero_mem_ep hg hh (lub_mem (e_subset_nnb g h) (e_infinite hg hh) w₂)
        have hm1_1 : (lub (Eo g h))^[m₁] r₁ = prependList [0, 0, 0, g] w₁ :=
          (longCircuit_suffix_cases hg hh).2.1 w₁ hw₁
        have hm1_2 : (lub (Eo g h))^[m₁] r₂ = prependList [0, 0, 0, g] w₂ :=
          (longCircuit_suffix_cases hg hh).2.1 w₂ hw₂
        refine ⟨m₁ + m₂, hN, by simp [hug], _, hz₁, _, hz₂, ?_, ?_, fun k hk ↦ ?_⟩
        · rw [Nat.add_comm m₁ m₂, Function.iterate_add_apply, hm1_1, ← prependList_append]
          exact (shortCircuit_iterate_eq hg hh hle hw₁).2.1
        · rw [Nat.add_comm m₁ m₂, Function.iterate_add_apply, hm1_2, ← prependList_append]
          exact (shortCircuit_iterate_eq hg hh hle hw₂).2.1
        · by_cases hlt1 : k < m₁
          · have hpw₁ : prependList [g - 1] w₁ ∈ Ep g h :=
              prependList_mem_ep (isEpList_of_semiProperBlock hsp) hw₁
            have hpw₂ : prependList [g - 1] w₂ ∈ Ep g h :=
              prependList_mem_ep (isEpList_of_semiProperBlock hsp) hw₂
            have hr1_eq : r₁ = prependList [0, 0, 0] (prependList [g - 1] w₁) :=
              prependList_append [0, 0, 0] [g - 1] w₁
            have hr2_eq : r₂ = prependList [0, 0, 0] (prependList [g - 1] w₂) :=
              prependList_append [0, 0, 0] [g - 1] w₂
            rw [hr1_eq, hr2_eq]
            exact long_block_step_indep hg hh hle hlt1 hpw₁ hpw₂
          · have hk_sub : k - m₁ < m₂ := by omega
            have hsplit : k = (k - m₁) + m₁ := by omega
            have hr1_k : (lub (Eo g h))^[k] r₁ =
                (lub (Eo g h))^[k - m₁] (prependList [0, 0, 0, g] w₁) := by
              conv_lhs => rw [hsplit, Function.iterate_add_apply, hm1_1]
            have hr2_k : (lub (Eo g h))^[k] r₂ =
                (lub (Eo g h))^[k - m₁] (prependList [0, 0, 0, g] w₂) := by
              conv_lhs => rw [hsplit, Function.iterate_add_apply, hm1_2]
            rw [hr1_k, hr2_k]
            exact short_block_step_indep hg hh hle hk_sub hw₁ hw₂
      · have hN : N = m₁ + m₁ := by
          simp only [N, circuitHorizon_def, hug, hug1, ↓reduceIte, m₁]
          exact Nat.two_mul m₁
        have huw₁ : prependList u w₁ ∈ Ep g h :=
          prependList_mem_ep (isEpList_of_semiProperBlock hsp) hw₁
        have huw₂ : prependList u w₂ ∈ Ep g h :=
          prependList_mem_ep (isEpList_of_semiProperBlock hsp) hw₂
        have hz₁ : lub (E g h) (prependList u w₁) ∈ Ep g h :=
          ((long_short_circuits_summary hg hh hle).2.2.1 _ huw₁
            (not_prepend_g_sub_one_of_ne hsp hug1 hw₁)).1
        have hz₂ : lub (E g h) (prependList u w₂) ∈ Ep g h :=
          ((long_short_circuits_summary hg hh hle).2.2.1 _ huw₂
            (not_prepend_g_sub_one_of_ne hsp hug1 hw₂)).1
        have hr1_eq : r₁ = prependList [0, 0, 0] (prependList u w₁) :=
          prependList_append [0, 0, 0] u w₁
        have hr2_eq : r₂ = prependList [0, 0, 0] (prependList u w₂) :=
          prependList_append [0, 0, 0] u w₂
        refine ⟨m₁, hN, by simp [hug], _, hz₁, _, hz₂, ?_, ?_, fun k hk ↦ ?_⟩
        · rw [hr1_eq]; exact (longCircuit_iterate_eq hg hh huw₁).2.1
        · rw [hr2_eq]; exact (longCircuit_iterate_eq hg hh huw₂).2.1
        · rw [hr1_eq, hr2_eq]; exact long_block_step_indep hg hh hle hk huw₁ huw₂
  rcases hprefix with ⟨P, hN_eq, hs_ub, z₁, hz₁, z₂, hz₂, hP₁, hP₂, hindP⟩
  have hstep_le : ∀ k ≤ N,
      pair23 ((lub (Eo g h))^[k] r₁) = pair23 ((lub (Eo g h))^[k] r₂) ∧
      (shiftLeft ((lub (Eo g h))^[k] r₁) ∈ Em g h ↔
        shiftLeft ((lub (Eo g h))^[k] r₂) ∈ Em g h) := fun k hk ↦ by
    by_cases hkP : k < P
    · exact hindP k hkP
    · by_cases hkN : k < N
      · have hk_sub : k - P < m₁ := by omega
        have hsplit : k = (k - P) + P := by omega
        have hstep := long_block_step_indep hg hh hle hk_sub hz₁ hz₂
        have heq₁ : (lub (Eo g h))^[k] r₁ =
            (lub (Eo g h))^[k - P] (prependList [0, 0, 0] z₁) := by
          conv_lhs => rw [hsplit, Function.iterate_add_apply, hP₁]
        have heq₂ : (lub (Eo g h))^[k] r₂ =
            (lub (Eo g h))^[k - P] (prependList [0, 0, 0] z₂) := by
          conv_lhs => rw [hsplit, Function.iterate_add_apply, hP₂]
        rwa [heq₁, heq₂]
      · have hk_eq : k = P + m₁ := by omega
        have hend₁ : (lub (Eo g h))^[k] r₁ = prependList [0, 0, 0] (lub (E g h) z₁) := by
          rw [hk_eq, Nat.add_comm P m₁, Function.iterate_add_apply, hP₁]
          exact (longCircuit_iterate_eq hg hh hz₁).2.1
        have hend₂ : (lub (Eo g h))^[k] r₂ = prependList [0, 0, 0] (lub (E g h) z₂) := by
          rw [hk_eq, Nat.add_comm P m₁, Function.iterate_add_apply, hP₂]
          exact (longCircuit_iterate_eq hg hh hz₂).2.1
        rw [hend₁, hend₂]
        have hnot_em : ∀ q : ℕ →₀ ℕ, shiftLeft (prependList [0, 0, 0] q) ∉ Em g h := by
          intro q hEm
          rcases mem_em_def.mp hEm with ⟨_, _, h0, _⟩
          simp at h0; omega
        exact ⟨by simp [pair23_apply],
          ⟨fun h ↦ absurd h (hnot_em _), fun h ↦ absurd h (hnot_em _)⟩⟩
  have hfull_k : ∀ k ≤ N,
      pair23 ((lub (Eo g h))^[k] r₁) = pair23 ((lub (Eo g h))^[k] r₂) ∧
      (shiftLeft ((lub (Eo g h))^[k] r₁) ∈ Em g h ↔
        shiftLeft ((lub (Eo g h))^[k] r₂) ∈ Em g h) ∧
      (shiftLeft ((lub (Eo g h))^[k] r₁) ∈ Ep g h ↔
        shiftLeft ((lub (Eo g h))^[k] r₂) ∈ Ep g h) ∧
      (∀ t : ℕ, Finsupp.single 0 t + (lub (Eo g h))^[k] r₁ ∈ E g h ↔
        Finsupp.single 0 t + (lub (Eo g h))^[k] r₂ ∈ E g h) := fun k hk ↦ by
    obtain ⟨hp, hem⟩ := hstep_le k hk
    have hk₁_eo : (lub (Eo g h))^[k] r₁ ∈ Eo g h := iterate_lub_eo_mem hg hh hr₁ k
    have hk₂_eo : (lub (Eo g h))^[k] r₂ ∈ Eo g h := iterate_lub_eo_mem hg hh hr₂ k
    have hep : shiftLeft ((lub (Eo g h))^[k] r₁) ∈ Ep g h ↔
        shiftLeft ((lub (Eo g h))^[k] r₂) ∈ Ep g h := by
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · have hnot1 : shiftLeft ((lub (Eo g h))^[k] r₁) ∉ Em g h :=
          Set.disjoint_left.mp (ep_disjoint_em g h) h1
        exact (mem_e_iff.mp (shiftLeft_mem_e_of_eo hk₂_eo)).resolve_right (mt hem.mpr hnot1)
      · have hnot2 : shiftLeft ((lub (Eo g h))^[k] r₂) ∉ Em g h :=
          Set.disjoint_left.mp (ep_disjoint_em g h) h2
        exact (mem_e_iff.mp (shiftLeft_mem_e_of_eo hk₁_eo)).resolve_right (mt hem.mp hnot2)
    refine ⟨hp, hem, hep, fun t ↦ ?_⟩
    have hs₁ := single_add_mem_e_iff_of_eo hg hk₁_eo t
    have hs₂ := single_add_mem_e_iff_of_eo hg hk₂_eo t
    rcases mem_e_iff.mp (shiftLeft_mem_e_of_eo hk₁_eo) with h1_ep | h1_em
    · rw [hs₁.1 h1_ep, hs₂.1 (hep.mp h1_ep)]
    · rw [hs₁.2 h1_em, hs₂.2 (hem.mp h1_em)]
  refine ⟨hr₁, hr₂, hfull_k, path_counts_eq_of_step_indep hg hh hr₁ hr₂
    (fun k hk ↦ (hstep_le k hk.le).2), fun s n hs_lt hcnt_lt ↦ ?_⟩
  by_contra hge
  have hsP : s < P := lt_of_lt_of_le hs_lt hs_ub
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = (P - s) + (m₁ + q) := ⟨s + n - (P + m₁), by omega⟩
  have hs_eo : (lub (Eo g h))^[s] r₁ ∈ Eo g h := iterate_lub_eo_mem hg hh hr₁ s
  have hadd1 := pathOfIterateLubEo_add_counts hg hh hs_eo (P - s) (m₁ + q)
  have hadd2 := pathOfIterateLubEo_add_counts hg hh
    (iterate_lub_eo_mem hg hh hs_eo (P - s)) m₁ q
  have hPs_eq : (lub (Eo g h))^[P - s] ((lub (Eo g h))^[s] r₁) = prependList [0, 0, 0] z₁ := by
    rw [← Function.iterate_add_apply, show P - s + s = P by omega, hP₁]
  have hcnt_m1 : countHG1 (pathOfIterateLubEo hg hh
      (iterate_lub_eo_mem hg hh hs_eo (P - s)) m₁) = g := by
    have hmul := mul_countHG1_pathOfIterateLubEo_eq hg hh
      (iterate_lub_eo_mem hg hh hs_eo (P - s)) m₁
    have hmul_z := mul_countHG1_pathOfIterateLubEo_eq hg hh
      (prependList_three_zeros_mem_eo hg hh hz₁) m₁
    rw [(longCircuit_iterate_eq hg hh hz₁).2.2.2.1] at hmul_z
    have hlhs : evalSeq (recSeq g h 1 0)
        ((lub (Eo g h))^[m₁] ((lub (Eo g h))^[P - s] ((lub (Eo g h))^[s] r₁))) =
        evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[m₁] (prependList [0, 0, 0] z₁)) :=
      congrArg (fun x ↦ evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[m₁] x)) hPs_eq
    have hrhs : evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[P - s] ((lub (Eo g h))^[s] r₁)) =
        evalSeq (recSeq g h 1 0) (prependList [0, 0, 0] z₁) :=
      congrArg _ hPs_eq
    rw [hlhs, hrhs, hmul_z] at hmul
    exact Nat.eq_of_mul_eq_mul_left hh (by omega)
  rw [hadd1, hadd2, hcnt_m1] at hcnt_lt
  omega

end Papers.arxiv_2609_06795
