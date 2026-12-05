module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Myles Nichols, "Surjectivity of the
   Enots Wolley Sequence", arXiv:2609.18054, https://arxiv.org/abs/2609.18054. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18054.Setup
public import Papers.arxiv_2609_18054.AnalyticEstimates
public import Papers.arxiv_2609_18054.TargetDynamics
public import Papers.arxiv_2609_18054.Recurrence
public import Papers.arxiv_2609_18054.Exceptions
public import Mathlib.Data.Finset.Max

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PrimeFin

/-!
# Admissible Prime Exchanges and Weighted Exchange Multigraph

Formalizes the source-protected outside prime, admissible prime exchanges, historical properness
and `kappa`-preservation of exchange destinations, and the weighted exchange multigraph with its
double-counting identity and injective incoming edge coding for the Enots--Wolley sequence
`ewSeq` (`arXiv:2609.18054`).

## Main declarations
- Protected outside prime: `sourceProtectedPrime`, `sourceProtectedPrime_def`,
  `sourceProtectedPrime_eq_min'_of_isTFree`, `sourceProtectedPrime_eq_min'_of_not_isTFree`,
  `sourceProtectedPrime_eq_min'_of_isTFull`, `sourceProtectedPrime_prime`,
  `sourceProtectedPrime_mem_primeSupport`, `sourceProtectedPrime_dvd`,
  `sourceProtectedPrime_not_mem_T`, `sourceProtectedPrime_not_dvd_lagTwo`,
  `sourceProtectedPrime_dvd_pred_of_isTFree`, `sourceProtectedPrime_not_dvd_pred_of_isTFull`.
- Admissible prime exchanges: `exchangeCofactor`, `exchangeCofactor_def`, `exchangeExclusion`,
  `exchangeExclusion_def`, `exchangeDest`, `exchangeDest_def`, `IsAdmissibleExchange`,
  `isAdmissibleExchange_def`, `ewSeq_eq_targetPart_mul_exchangeCofactor_mul`,
  `exchangeCofactor_pos`, `coprime_exchangeCofactor_rad`,
  `not_dvd_exchangeCofactor_of_isGoodSource`, `sourceProtectedPrime_dvd_exchangeCofactor`,
  `isAdmissibleExchange_factorization`, `three_halves_mul_lt_inserted`,
  `inserted_not_mem_T`, `inserted_ne_removed`, `inserted_not_dvd_ewSeq`.
- Historical properness of exchange destinations: `exchange_admissible`,
  `exchange_admissible_of_episode`.
- Weighted exchange multigraph: `exchangeEdgeWeight`, `exchangeEdgeWeight_def`,
  `exchangeEdgeWeight_nonneg`, `exchangeEdgeWeight_pos`, `exchangeEdges`, `exchangeEdges_def`,
  `mem_exchangeEdges_iff`, `edgeDest`, `edgeDest_def`, `outgoingWeight`, `outgoingWeight_def`,
  `incomingWeight`, `incomingWeight_def`, `sum_outgoingWeight_eq_sum_incomingWeight`,
  `card_image_ewSeq_isTProper_eq_properCount`, `outgoingWeight_eq_sum`,
  `card_eligibleRemovedPrimes_ge`, `card_eligibleRemovedPrimes_le`,
  `card_primeCountOpen_sub_omega_le_admissible`, `injOn_edgeCoding_of_edgeDest_eq`,
  `exchange_interval_iff_reverse`, `incomingWeight_le_triple_sum`.

## Source correspondence
- `05-prime-exchange.tex`:
  - `\label{def:source-protected-prime}`: `sourceProtectedPrime` and its properties.
  - `\label{def:prime-exchange}`: `exchangeCofactor`, `exchangeExclusion`, `exchangeDest`,
    `IsAdmissibleExchange`, and factorization/exclusion lemmas.
  - `\label{lem:exchange-admissible}`: `exchange_admissible`,
    `exchange_admissible_of_episode`.
  - `\label{def:exchange-multigraph}`: `exchangeEdgeWeight`,
    `exchangeEdges`, `edgeDest`, `outgoingWeight`, `incomingWeight`,
    `sum_outgoingWeight_eq_sum_incomingWeight`, `injOn_edgeCoding_of_edgeDest_eq`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_18054

open Finset

/-! ### Protected Outside Prime of a Source -/

section SourceProtectedPrime

/-- The protected outside prime `h_f` of `ewSeq i`: the smallest prime in
`primeSupport (ewSeq i) ∩ primeSupport (ewSeq (i - 1))` when `ewSeq (i - 1)` is `T`-free, and the
smallest prime in `primeSupport (ewSeq i) \ primeSupport (ewSeq (i - 1))` otherwise (returning `0`
if the relevant support set is empty). -/
noncomputable def sourceProtectedPrime (T : Finset ℕ) (i : ℕ) : ℕ :=
  if IsTFree T (ewSeq (i - 1)) then
    let s := primeSupport (ewSeq i) ∩ primeSupport (ewSeq (i - 1))
    if h : s.Nonempty then s.min' h else 0
  else
    let s := primeSupport (ewSeq i) \ primeSupport (ewSeq (i - 1))
    if h : s.Nonempty then s.min' h else 0

/-- Definitional unfolding of `sourceProtectedPrime`. -/
theorem sourceProtectedPrime_def (T : Finset ℕ) (i : ℕ) :
    sourceProtectedPrime T i =
      if IsTFree T (ewSeq (i - 1)) then
        let s := primeSupport (ewSeq i) ∩ primeSupport (ewSeq (i - 1))
        if h : s.Nonempty then s.min' h else 0
      else
        let s := primeSupport (ewSeq i) \ primeSupport (ewSeq (i - 1))
        if h : s.Nonempty then s.min' h else 0 := by
  rfl

/-- When `i ≥ 3` and `ewSeq (i - 1)` is `T`-free, `sourceProtectedPrime T i` is the minimum of
`primeSupport (ewSeq i) ∩ primeSupport (ewSeq (i - 1))`. -/
theorem sourceProtectedPrime_eq_min'_of_isTFree {T : Finset ℕ} {i : ℕ} (hi : 3 ≤ i)
    (hfree : IsTFree T (ewSeq (i - 1))) :
    sourceProtectedPrime T i =
      (primeSupport (ewSeq i) ∩ primeSupport (ewSeq (i - 1))).min'
        (ewSeq_isLocallyAdmissible hi).1 := by
  rw [sourceProtectedPrime_def, ite_eq_left_iff.mpr (fun h ↦ absurd hfree h)]
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd (ewSeq_isLocallyAdmissible hi).1 h

/-- When `i ≥ 3` and `ewSeq (i - 1)` is not `T`-free, `sourceProtectedPrime T i` is the minimum
of `primeSupport (ewSeq i) \ primeSupport (ewSeq (i - 1))`. -/
theorem sourceProtectedPrime_eq_min'_of_not_isTFree {T : Finset ℕ} {i : ℕ} (hi : 3 ≤ i)
    (hnfree : ¬ IsTFree T (ewSeq (i - 1))) :
    sourceProtectedPrime T i =
      (primeSupport (ewSeq i) \ primeSupport (ewSeq (i - 1))).min'
        (ewSeq_isLocallyAdmissible hi).2.2 := by
  rw [sourceProtectedPrime_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnfree)]
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd (ewSeq_isLocallyAdmissible hi).2.2 h

/-- When `T` is nonempty, `i ≥ 3`, and `ewSeq (i - 1)` is `T`-full, `sourceProtectedPrime T i`
is the minimum of `primeSupport (ewSeq i) \ primeSupport (ewSeq (i - 1))`. -/
theorem sourceProtectedPrime_eq_min'_of_isTFull {T : Finset ℕ} (hT : T.Nonempty) {i : ℕ}
    (hi : 3 ≤ i) (hfull : IsTFull T (ewSeq (i - 1))) :
    sourceProtectedPrime T i =
      (primeSupport (ewSeq i) \ primeSupport (ewSeq (i - 1))).min'
        (ewSeq_isLocallyAdmissible hi).2.2 :=
  sourceProtectedPrime_eq_min'_of_not_isTFree hi (not_isTFree_of_isTFull hT hfull)

/-- When `i ≥ 3` and `ewSeq (i - 1)` is `T`-free, `sourceProtectedPrime T i` lies in
`primeSupport (ewSeq i) ∩ primeSupport (ewSeq (i - 1))`. -/
theorem sourceProtectedPrime_mem_inter_of_isTFree {T : Finset ℕ} {i : ℕ} (hi : 3 ≤ i)
    (hfree : IsTFree T (ewSeq (i - 1))) :
    sourceProtectedPrime T i ∈ primeSupport (ewSeq i) ∩ primeSupport (ewSeq (i - 1)) := by
  rw [sourceProtectedPrime_eq_min'_of_isTFree hi hfree]
  exact Finset.min'_mem _ _

/-- When `i ≥ 3` and `ewSeq (i - 1)` is not `T`-free, `sourceProtectedPrime T i` lies in
`primeSupport (ewSeq i) \ primeSupport (ewSeq (i - 1))`. -/
theorem sourceProtectedPrime_mem_sdiff_of_not_isTFree {T : Finset ℕ} {i : ℕ} (hi : 3 ≤ i)
    (hnfree : ¬ IsTFree T (ewSeq (i - 1))) :
    sourceProtectedPrime T i ∈ primeSupport (ewSeq i) \ primeSupport (ewSeq (i - 1)) := by
  rw [sourceProtectedPrime_eq_min'_of_not_isTFree hi hnfree]
  exact Finset.min'_mem _ _

/-- When `T` is nonempty, `i ≥ 3`, and `ewSeq (i - 1)` is `T`-full, `sourceProtectedPrime T i`
lies in `primeSupport (ewSeq i) \ primeSupport (ewSeq (i - 1))`. -/
theorem sourceProtectedPrime_mem_sdiff_of_isTFull {T : Finset ℕ} (hT : T.Nonempty) {i : ℕ}
    (hi : 3 ≤ i) (hfull : IsTFull T (ewSeq (i - 1))) :
    sourceProtectedPrime T i ∈ primeSupport (ewSeq i) \ primeSupport (ewSeq (i - 1)) :=
  sourceProtectedPrime_mem_sdiff_of_not_isTFree hi (not_isTFree_of_isTFull hT hfull)

/-- For `i ≥ 3`, `sourceProtectedPrime T i` belongs to `primeSupport (ewSeq i)`. -/
theorem sourceProtectedPrime_mem_primeSupport {T : Finset ℕ} {i : ℕ} (hi : 3 ≤ i) :
    sourceProtectedPrime T i ∈ primeSupport (ewSeq i) := by
  by_cases hfree : IsTFree T (ewSeq (i - 1))
  · exact (Finset.mem_inter.mp (sourceProtectedPrime_mem_inter_of_isTFree hi hfree)).1
  · exact (Finset.mem_sdiff.mp (sourceProtectedPrime_mem_sdiff_of_not_isTFree hi hfree)).1

/-- For `i ≥ 3`, `sourceProtectedPrime T i` is prime. -/
theorem sourceProtectedPrime_prime {T : Finset ℕ} {i : ℕ} (hi : 3 ≤ i) :
    (sourceProtectedPrime T i).Prime :=
  (mem_primeSupport.mp (sourceProtectedPrime_mem_primeSupport hi)).1

/-- For `i ≥ 3`, `sourceProtectedPrime T i` divides `ewSeq i`. -/
theorem sourceProtectedPrime_dvd {T : Finset ℕ} {i : ℕ} (hi : 3 ≤ i) :
    sourceProtectedPrime T i ∣ ewSeq i :=
  (mem_primeSupport.mp (sourceProtectedPrime_mem_primeSupport hi)).2.1

/-- For `i ≥ 3`, `sourceProtectedPrime T i` does not divide the lag-two mask `ewSeq (i - 2)`. -/
theorem sourceProtectedPrime_not_dvd_lagTwo {T : Finset ℕ} {i : ℕ} (hi : 3 ≤ i) :
    ¬ sourceProtectedPrime T i ∣ ewSeq (i - 2) := by
  intro hdvd
  have hlag := (ewSeq_isLocallyAdmissible hi).2.1
  have hmem := mem_primeSupport.mpr
    ⟨sourceProtectedPrime_prime hi, hdvd, ewSeq_ne_zero (by omega)⟩
  exact isLagTwoDisjoint_iff.mp hlag _ (sourceProtectedPrime_mem_primeSupport hi) hmem

/-- If `i ≥ 3` and `ewSeq (i - 1)` is either `T`-free or `T`-full, then `sourceProtectedPrime T i`
is not in `T`. -/
theorem sourceProtectedPrime_not_mem_T {T : Finset ℕ} {i : ℕ} (hi : 3 ≤ i)
    (hpred : IsTFree T (ewSeq (i - 1)) ∨ IsTFull T (ewSeq (i - 1))) :
    sourceProtectedPrime T i ∉ T := by
  by_cases hfree : IsTFree T (ewSeq (i - 1))
  · have hmem := (Finset.mem_inter.mp (sourceProtectedPrime_mem_inter_of_isTFree hi hfree)).2
    exact isTFree_iff.mp hfree _ hmem
  · have hfull : IsTFull T (ewSeq (i - 1)) := hpred.resolve_left hfree
    have hnot := (Finset.mem_sdiff.mp (sourceProtectedPrime_mem_sdiff_of_not_isTFree hi hfree)).2
    exact fun hTmem ↦ hnot (hfull hTmem)

/-- When `i ≥ 3` and `ewSeq (i - 1)` is `T`-free, `sourceProtectedPrime T i` divides
`ewSeq (i - 1)`. -/
theorem sourceProtectedPrime_dvd_pred_of_isTFree {T : Finset ℕ} {i : ℕ} (hi : 3 ≤ i)
    (hfree : IsTFree T (ewSeq (i - 1))) :
    sourceProtectedPrime T i ∣ ewSeq (i - 1) := by
  have hmem := (Finset.mem_inter.mp (sourceProtectedPrime_mem_inter_of_isTFree hi hfree)).2
  exact (mem_primeSupport.mp hmem).2.1

/-- When `T` is nonempty, `i ≥ 3`, and `ewSeq (i - 1)` is `T`-full, `sourceProtectedPrime T i`
does not divide `ewSeq (i - 1)`. -/
theorem sourceProtectedPrime_not_dvd_pred_of_isTFull {T : Finset ℕ} (hT : T.Nonempty) {i : ℕ}
    (hi : 3 ≤ i) (hfull : IsTFull T (ewSeq (i - 1))) :
    ¬ sourceProtectedPrime T i ∣ ewSeq (i - 1) := by
  intro hdvd
  have hnot := (Finset.mem_sdiff.mp (sourceProtectedPrime_mem_sdiff_of_isTFull hT hi hfull)).2
  exact hnot
    (mem_primeSupport.mpr ⟨sourceProtectedPrime_prime hi, hdvd, ewSeq_ne_zero (by omega)⟩)

/-- Minimality of `sourceProtectedPrime T i` in the `T`-free predecessor case. -/
theorem sourceProtectedPrime_le_of_isTFree {T : Finset ℕ} {i p : ℕ} (hi : 3 ≤ i)
    (hfree : IsTFree T (ewSeq (i - 1)))
    (hp : p ∈ primeSupport (ewSeq i) ∩ primeSupport (ewSeq (i - 1))) :
    sourceProtectedPrime T i ≤ p := by
  rw [sourceProtectedPrime_eq_min'_of_isTFree hi hfree]
  exact Finset.min'_le _ _ hp

/-- Minimality of `sourceProtectedPrime T i` when `ewSeq (i - 1)` is not `T`-free. -/
theorem sourceProtectedPrime_le_of_not_isTFree {T : Finset ℕ} {i p : ℕ} (hi : 3 ≤ i)
    (hnfree : ¬ IsTFree T (ewSeq (i - 1)))
    (hp : p ∈ primeSupport (ewSeq i) \ primeSupport (ewSeq (i - 1))) :
    sourceProtectedPrime T i ≤ p := by
  rw [sourceProtectedPrime_eq_min'_of_not_isTFree hi hnfree]
  exact Finset.min'_le _ _ hp

/-- Minimality of `sourceProtectedPrime T i` in the `T`-full predecessor case (`T` nonempty). -/
theorem sourceProtectedPrime_le_of_isTFull {T : Finset ℕ} (hT : T.Nonempty) {i p : ℕ} (hi : 3 ≤ i)
    (hfull : IsTFull T (ewSeq (i - 1)))
    (hp : p ∈ primeSupport (ewSeq i) \ primeSupport (ewSeq (i - 1))) :
    sourceProtectedPrime T i ≤ p :=
  sourceProtectedPrime_le_of_not_isTFree hi (not_isTFree_of_isTFull hT hfull) hp

end SourceProtectedPrime

/-! ### Admissible Prime Exchanges -/

section AdmissiblePrimeExchange

/-- The outside cofactor `d = f / (targetPart T f * r)` obtained by stripping the target part and
removed prime `r` from `f`. -/
def exchangeCofactor (T : Finset ℕ) (f r : ℕ) : ℕ :=
  f / (targetPart T f * r)

/-- Definitional unfolding of `exchangeCofactor`. -/
theorem exchangeCofactor_def (T : Finset ℕ) (f r : ℕ) :
    exchangeCofactor T f r = f / (targetPart T f * r) := by
  rfl

/-- The exchange exclusion product `E_{f, r} = ewSeq (i - 2) * d` at source index `i` and
removed prime `r`. -/
noncomputable def exchangeExclusion (T : Finset ℕ) (i r : ℕ) : ℕ :=
  ewSeq (i - 2) * exchangeCofactor T (ewSeq i) r

/-- Definitional unfolding of `exchangeExclusion`. -/
theorem exchangeExclusion_def (T : Finset ℕ) (i r : ℕ) :
    exchangeExclusion T i r = ewSeq (i - 2) * exchangeCofactor T (ewSeq i) r := by
  rfl

/-- The exchange destination `w = t * d * ℓ`. -/
def exchangeDest (t d ℓ : ℕ) : ℕ :=
  t * d * ℓ

/-- Definitional unfolding of `exchangeDest`. -/
theorem exchangeDest_def (t d ℓ : ℕ) : exchangeDest t d ℓ = t * d * ℓ := by
  rfl

/-- Predicate expressing that `(i, r, t, ℓ)` is an admissible prime exchange from the `T`-full
good source `ewSeq i` (with cutoffs `Y`, `K` and target primes `p`, `q`), removing prime `r > Y`
(`r ≠ sourceProtectedPrime T i`), replacing `targetPart T (ewSeq i)` by `t ∈ {p, q}`, and
inserting prime `ℓ` in `(3 c r / (4 t), c r / t)` not dividing `exchangeExclusion T i r`. -/
def IsAdmissibleExchange (T : Finset ℕ) (p q : ℕ) (Y K : ℝ) (i r t ℓ : ℕ) : Prop :=
  3 ≤ i ∧ IsTFull T (ewSeq i) ∧ IsGoodSource T Y K (ewSeq i) ∧
    r.Prime ∧ Y < (r : ℝ) ∧ r ∣ ewSeq i ∧ r ≠ sourceProtectedPrime T i ∧
    (t = p ∨ t = q) ∧ ℓ.Prime ∧
    3 * (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (4 * (t : ℝ)) < (ℓ : ℝ) ∧
    (ℓ : ℝ) < (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ) ∧
    ¬ ℓ ∣ exchangeExclusion T i r

/-- Definitional unfolding of `IsAdmissibleExchange`. -/
theorem isAdmissibleExchange_def (T : Finset ℕ) (p q : ℕ) (Y K : ℝ) (i r t ℓ : ℕ) :
    IsAdmissibleExchange T p q Y K i r t ℓ ↔
      3 ≤ i ∧ IsTFull T (ewSeq i) ∧ IsGoodSource T Y K (ewSeq i) ∧
        r.Prime ∧ Y < (r : ℝ) ∧ r ∣ ewSeq i ∧ r ≠ sourceProtectedPrime T i ∧
        (t = p ∨ t = q) ∧ ℓ.Prime ∧
        3 * (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (4 * (t : ℝ)) < (ℓ : ℝ) ∧
        (ℓ : ℝ) < (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ) ∧
        ¬ ℓ ∣ exchangeExclusion T i r :=
  Iff.rfl

private theorem prime_dvd_prod_pow_iff {q : ℕ} (hq : q.Prime) (S : Finset ℕ) (f : ℕ → ℕ) :
    q ∣ ∏ s ∈ S, s ^ f s → ∃ s ∈ S, q ∣ s ^ f s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro h
    simp only [Finset.prod_empty] at h
    exact absurd h hq.not_dvd_one
  | insert a S ha ih =>
    intro h
    rw [Finset.prod_insert ha] at h
    rcases hq.dvd_mul.mp h with hqa | hqS
    · exact ⟨a, Finset.mem_insert_self a S, hqa⟩
    · obtain ⟨s, hsS, hqs⟩ := ih hqS
      exact ⟨s, Finset.mem_insert_of_mem hsS, hqs⟩

private theorem primeSupport_targetPart_subset {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    (n : ℕ) : primeSupport (targetPart T n) ⊆ T := by
  intro q hq
  rcases mem_primeSupport_of_ne_zero (targetPart_pos T n).ne' |>.mp hq with ⟨hq_pr, hqdvd⟩
  rw [targetPart_def] at hqdvd
  obtain ⟨s, hsT, hqs⟩ := prime_dvd_prod_pow_iff hq_pr T (fun s ↦ n.factorization s) hqdvd
  have hqs' : q ∣ s := hq_pr.dvd_of_dvd_pow hqs
  rwa [(Nat.dvd_prime (hT s hsT)).mp hqs' |>.resolve_left hq_pr.ne_one]

private theorem not_dvd_targetPart_of_not_mem {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {n q : ℕ} (hq : q.Prime) (hqT : q ∉ T) : ¬ q ∣ targetPart T n := by
  intro hdvd
  have hmem := mem_primeSupport_of_ne_zero (targetPart_pos T n).ne' |>.mpr ⟨hq, hdvd⟩
  exact hqT (primeSupport_targetPart_subset hT n hmem)

private theorem coprime_targetPart_of_gt {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {Y : ℝ} (hTY : ∀ s ∈ T, (s : ℝ) ≤ Y) {n r : ℕ} (hr : r.Prime) (hrY : Y < (r : ℝ)) :
    Nat.Coprime (targetPart T n) r := by
  have hrT : r ∉ T := fun hmem ↦ not_le_of_gt hrY (hTY r hmem)
  exact (hr.coprime_iff_not_dvd.mpr (not_dvd_targetPart_of_not_mem hT hr hrT)).symm

/-- Source factorization `ewSeq i = targetPart T (ewSeq i) * exchangeCofactor T (ewSeq i) r * r`
whenever `r > Y` is a prime divisor of `ewSeq i` and all target primes satisfy `s ≤ Y`. -/
theorem ewSeq_eq_targetPart_mul_exchangeCofactor_mul {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {Y : ℝ} (hTY : ∀ s ∈ T, (s : ℝ) ≤ Y) {i r : ℕ} (hi : 3 ≤ i)
    (hr : r.Prime) (hrY : Y < (r : ℝ)) (hr_dvd : r ∣ ewSeq i) :
    ewSeq i = targetPart T (ewSeq i) * exchangeCofactor T (ewSeq i) r * r := by
  have hf0 : ewSeq i ≠ 0 := ewSeq_ne_zero (by omega)
  have hcop : Nat.Coprime (targetPart T (ewSeq i)) r :=
    coprime_targetPart_of_gt hT hTY hr hrY
  have hcr_dvd : targetPart T (ewSeq i) * r ∣ ewSeq i :=
    hcop.mul_dvd_of_dvd_of_dvd (targetPart_dvd hf0) hr_dvd
  rw [exchangeCofactor_def]
  calc ewSeq i = targetPart T (ewSeq i) * r * (ewSeq i / (targetPart T (ewSeq i) * r)) :=
        (Nat.mul_div_cancel' hcr_dvd).symm
    _ = targetPart T (ewSeq i) * (ewSeq i / (targetPart T (ewSeq i) * r)) * r := by ring

/-- The exchange cofactor `exchangeCofactor T (ewSeq i) r` is at least `1`. -/
theorem exchangeCofactor_pos {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {Y : ℝ} (hTY : ∀ s ∈ T, (s : ℝ) ≤ Y) {i r : ℕ} (hi : 3 ≤ i)
    (hr : r.Prime) (hrY : Y < (r : ℝ)) (hr_dvd : r ∣ ewSeq i) :
    1 ≤ exchangeCofactor T (ewSeq i) r := by
  have hf0 : ewSeq i ≠ 0 := ewSeq_ne_zero (by omega)
  have heq := ewSeq_eq_targetPart_mul_exchangeCofactor_mul hT hTY hi hr hrY hr_dvd
  by_contra h0
  have hd0 : exchangeCofactor T (ewSeq i) r = 0 := by omega
  rw [hd0, mul_zero, zero_mul] at heq
  exact hf0 heq

/-- The exchange cofactor `exchangeCofactor T (ewSeq i) r` is coprime to `rad T`. -/
theorem coprime_exchangeCofactor_rad {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {Y : ℝ} (hTY : ∀ s ∈ T, (s : ℝ) ≤ Y) {i r : ℕ} (hi : 3 ≤ i)
    (hr : r.Prime) (hrY : Y < (r : ℝ)) (hr_dvd : r ∣ ewSeq i) :
    Nat.Coprime (exchangeCofactor T (ewSeq i) r) (rad T) := by
  have hf0 : ewSeq i ≠ 0 := ewSeq_ne_zero (by omega)
  have heq := ewSeq_eq_targetPart_mul_exchangeCofactor_mul hT hTY hi hr hrY hr_dvd
  have hc_pos : 0 < targetPart T (ewSeq i) := targetPart_pos T (ewSeq i)
  have hdiv : exchangeCofactor T (ewSeq i) r * r = ewSeq i / targetPart T (ewSeq i) := by
    apply Nat.mul_left_cancel hc_pos
    calc targetPart T (ewSeq i) * (exchangeCofactor T (ewSeq i) r * r)
        = targetPart T (ewSeq i) * exchangeCofactor T (ewSeq i) r * r := by ring
      _ = ewSeq i := heq.symm
      _ = targetPart T (ewSeq i) * (ewSeq i / targetPart T (ewSeq i)) :=
          (Nat.mul_div_cancel' (targetPart_dvd hf0)).symm
  have hd_dvd : exchangeCofactor T (ewSeq i) r ∣ ewSeq i / targetPart T (ewSeq i) :=
    ⟨r, hdiv.symm⟩
  exact (coprime_div_targetPart_rad hT hf0).coprime_dvd_left hd_dvd

/-- For a good source `ewSeq i`, the removed prime `r > Y` does not divide the exchange cofactor
`exchangeCofactor T (ewSeq i) r`. -/
theorem not_dvd_exchangeCofactor_of_isGoodSource {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {Y K : ℝ} (hTY : ∀ s ∈ T, (s : ℝ) ≤ Y) {i r : ℕ} (hi : 3 ≤ i)
    (hgood : IsGoodSource T Y K (ewSeq i)) (hr : r.Prime) (hrY : Y < (r : ℝ))
    (hr_dvd : r ∣ ewSeq i) :
    ¬ r ∣ exchangeCofactor T (ewSeq i) r := by
  intro hrd
  have heq := ewSeq_eq_targetPart_mul_exchangeCofactor_mul hT hTY hi hr hrY hr_dvd
  have hr2 : r ^ 2 ∣ ewSeq i := by
    rw [heq, sq]
    rcases hrd with ⟨k, hk⟩
    exact ⟨targetPart T (ewSeq i) * k, by rw [hk]; ring⟩
  exact hgood.2.1 r hr hrY hr2

/-- When `ewSeq (i - 1)` is `T`-free or `T`-full and `r ≠ sourceProtectedPrime T i`, the
protected outside prime divides `exchangeCofactor T (ewSeq i) r`. -/
theorem sourceProtectedPrime_dvd_exchangeCofactor {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {Y : ℝ} (hTY : ∀ s ∈ T, (s : ℝ) ≤ Y) {i r : ℕ}
    (hpred : IsTFree T (ewSeq (i - 1)) ∨ IsTFull T (ewSeq (i - 1)))
    (hi : 3 ≤ i) (hr : r.Prime) (hrY : Y < (r : ℝ)) (hr_dvd : r ∣ ewSeq i)
    (hr_ne : r ≠ sourceProtectedPrime T i) :
    sourceProtectedPrime T i ∣ exchangeCofactor T (ewSeq i) r := by
  have hh_pr : (sourceProtectedPrime T i).Prime := sourceProtectedPrime_prime hi
  have hh_dvd : sourceProtectedPrime T i ∣ ewSeq i := sourceProtectedPrime_dvd hi
  have hh_not_T : sourceProtectedPrime T i ∉ T := sourceProtectedPrime_not_mem_T hi hpred
  have hh_not_c : ¬ sourceProtectedPrime T i ∣ targetPart T (ewSeq i) :=
    not_dvd_targetPart_of_not_mem hT hh_pr hh_not_T
  have hh_not_r : ¬ sourceProtectedPrime T i ∣ r := fun h ↦
    hr_ne ((Nat.dvd_prime hr).mp h |>.resolve_left hh_pr.ne_one).symm
  rw [ewSeq_eq_targetPart_mul_exchangeCofactor_mul hT hTY hi hr hrY hr_dvd] at hh_dvd
  rcases hh_pr.dvd_mul.mp hh_dvd with hcd | hhr
  · rcases hh_pr.dvd_mul.mp hcd with hhc | hhd
    · exact absurd hhc hh_not_c
    · exact hhd
  · exact absurd hhr hh_not_r

/-- Combined factorization properties of an admissible prime exchange. -/
theorem isAdmissibleExchange_factorization {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {p q i r t ℓ : ℕ} {Y K : ℝ} (hTY : ∀ s ∈ T, (s : ℝ) ≤ Y)
    (hpred : IsTFree T (ewSeq (i - 1)) ∨ IsTFull T (ewSeq (i - 1)))
    (hadm : IsAdmissibleExchange T p q Y K i r t ℓ) :
    ewSeq i = targetPart T (ewSeq i) * exchangeCofactor T (ewSeq i) r * r ∧
      1 ≤ exchangeCofactor T (ewSeq i) r ∧
      Nat.Coprime (exchangeCofactor T (ewSeq i) r) (rad T) ∧
      ¬ r ∣ exchangeCofactor T (ewSeq i) r ∧
      sourceProtectedPrime T i ∣ exchangeCofactor T (ewSeq i) r := by
  rcases hadm with ⟨hi, _, hgood, hr, hrY, hr_dvd, hr_ne, _⟩
  exact ⟨ewSeq_eq_targetPart_mul_exchangeCofactor_mul hT hTY hi hr hrY hr_dvd,
    exchangeCofactor_pos hT hTY hi hr hrY hr_dvd,
    coprime_exchangeCofactor_rad hT hTY hi hr hrY hr_dvd,
    not_dvd_exchangeCofactor_of_isGoodSource hT hTY hi hgood hr hrY hr_dvd,
    sourceProtectedPrime_dvd_exchangeCofactor hT hTY hpred hi hr hrY hr_dvd hr_ne⟩

/-- In an admissible prime exchange with target primes `s ≤ Y`, the exclusion product
`exchangeExclusion T i r` is nonzero. -/
theorem exchangeExclusion_ne_zero {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {p q : ℕ} {Y K : ℝ} (hTY : ∀ s ∈ T, (s : ℝ) ≤ Y) {i r t ℓ : ℕ}
    (hadm : IsAdmissibleExchange T p q Y K i r t ℓ) :
    exchangeExclusion T i r ≠ 0 := by
  rcases hadm with ⟨hi, _, _, hr, hrY, hr_dvd, _⟩
  rw [exchangeExclusion_def]
  have ha0 : ewSeq (i - 2) ≠ 0 := ewSeq_ne_zero (by omega)
  have hd1 : 1 ≤ exchangeCofactor T (ewSeq i) r :=
    exchangeCofactor_pos hT hTY hi hr hrY hr_dvd
  exact Nat.mul_ne_zero ha0 (by omega)

/-- Upper bound `exchangeExclusion T i r ≤ ewSeq (i - 2) * ewSeq i`. -/
theorem exchangeExclusion_le_mul (T : Finset ℕ) (i r : ℕ) :
    exchangeExclusion T i r ≤ ewSeq (i - 2) * ewSeq i := by
  rw [exchangeExclusion_def, exchangeCofactor_def]
  exact Nat.mul_le_mul_left _ (Nat.div_le_self _ _)

/-- For a `T`-full integer `f` with `p, q ∈ T`, `p < q`, and `t ∈ {p, q}`, we have
`2 * t ≤ targetPart T f`. -/
theorem two_mul_le_targetPart_of_isTFull {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {p q : ℕ} (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p < q) {f t : ℕ}
    (hfull : IsTFull T f) (ht : t = p ∨ t = q) :
    2 * t ≤ targetPart T f := by
  have hc_supp : primeSupport (targetPart T f) = T := primeSupport_targetPart_of_isTFull hT hfull
  have hc0 : targetPart T f ≠ 0 := (targetPart_pos T f).ne'
  have hp_mem : p ∈ primeSupport (targetPart T f) := by rw [hc_supp]; exact hpT
  have hq_mem : q ∈ primeSupport (targetPart T f) := by rw [hc_supp]; exact hqT
  have hp_dvd : p ∣ targetPart T f := (mem_primeSupport_of_ne_zero hc0).mp hp_mem |>.2
  have hq_dvd : q ∣ targetPart T f := (mem_primeSupport_of_ne_zero hc0).mp hq_mem |>.2
  have hpq_dvd : p * q ∣ targetPart T f :=
    ((Nat.coprime_primes (hT p hpT) (hT q hqT)).mpr hpq.ne).mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  have hpq_le : p * q ≤ targetPart T f := Nat.le_of_dvd (targetPart_pos T f) hpq_dvd
  have h2p : 2 ≤ p := (hT p hpT).two_le
  have h2q : 2 ≤ q := (hT q hqT).two_le
  rcases ht with htp | htq
  · subst htp
    have h1 : 2 * t ≤ q * t := Nat.mul_le_mul_right t h2q
    have h2 : q * t = t * q := mul_comm q t
    omega
  · subst htq
    have h1 : 2 * t ≤ p * t := Nat.mul_le_mul_right t h2p
    omega

/-- Every admissible inserted prime `ℓ` satisfies `(3 / 2) * r < ℓ`. -/
theorem three_halves_mul_lt_inserted {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {p q : ℕ} (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p < q) {Y K : ℝ} {i r t ℓ : ℕ}
    (hadm : IsAdmissibleExchange T p q Y K i r t ℓ) :
    (3 / 2 : ℝ) * (r : ℝ) < (ℓ : ℝ) := by
  rcases hadm with ⟨_, hfull, _, hr, _, _, _, ht, _, hℓ_lo, _⟩
  have ht_pr : t.Prime := ht.elim (fun h ↦ h ▸ hT p hpT) (fun h ↦ h ▸ hT q hqT)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pr.pos
  have h2tc : (2 : ℝ) * (t : ℝ) ≤ (targetPart T (ewSeq i) : ℝ) := by
    exact_mod_cast two_mul_le_targetPart_of_isTFull hT hpT hqT hpq hfull ht
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hlo : (3 / 2 : ℝ) * (r : ℝ) ≤
      3 * (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (4 * (t : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  exact lt_of_le_of_lt hlo hℓ_lo

/-- Every admissible inserted prime `ℓ` satisfies `Y < ℓ` and `r < ℓ`. -/
theorem lt_inserted_of_isAdmissibleExchange {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {p q : ℕ} (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p < q) {Y K : ℝ} {i r t ℓ : ℕ}
    (hadm : IsAdmissibleExchange T p q Y K i r t ℓ) :
    Y < (ℓ : ℝ) ∧ r < ℓ := by
  have h32 := three_halves_mul_lt_inserted hT hpT hqT hpq hadm
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hadm.2.2.2.1.pos
  have hr_lt_32 : (r : ℝ) < (3 / 2 : ℝ) * (r : ℝ) := by linarith
  have hr_lt_ℓ : (r : ℝ) < (ℓ : ℝ) := lt_trans hr_lt_32 h32
  have hY_lt_r : Y < (r : ℝ) := hadm.2.2.2.2.1
  exact ⟨lt_trans hY_lt_r hr_lt_ℓ, by exact_mod_cast hr_lt_ℓ⟩

/-- Every admissible inserted prime `ℓ` is not in `T`. -/
theorem inserted_not_mem_T {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {p q : ℕ} (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p < q) {Y K : ℝ}
    (hTY : ∀ s ∈ T, (s : ℝ) ≤ Y) {i r t ℓ : ℕ}
    (hadm : IsAdmissibleExchange T p q Y K i r t ℓ) :
    ℓ ∉ T := by
  have hYℓ := (lt_inserted_of_isAdmissibleExchange hT hpT hqT hpq hadm).1
  exact fun hmem ↦ not_le_of_gt hYℓ (hTY ℓ hmem)

/-- Every admissible inserted prime `ℓ` differs from the removed prime `r`. -/
theorem inserted_ne_removed {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {p q : ℕ} (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p < q) {Y K : ℝ} {i r t ℓ : ℕ}
    (hadm : IsAdmissibleExchange T p q Y K i r t ℓ) :
    ℓ ≠ r :=
  (lt_inserted_of_isAdmissibleExchange hT hpT hqT hpq hadm).2.ne'

/-- Every admissible inserted prime `ℓ` does not divide `ewSeq i`. -/
theorem inserted_not_dvd_ewSeq {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {p q : ℕ} (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p < q) {Y K : ℝ}
    (hTY : ∀ s ∈ T, (s : ℝ) ≤ Y) {i r t ℓ : ℕ}
    (hadm : IsAdmissibleExchange T p q Y K i r t ℓ) :
    ¬ ℓ ∣ ewSeq i := by
  have hℓT := inserted_not_mem_T hT hpT hqT hpq hTY hadm
  have hℓr := inserted_ne_removed hT hpT hqT hpq hadm
  rcases hadm with ⟨hi, _, _, hr, hrY, hr_dvd, _, _, hℓ_pr, _, _, hℓ_nexcl⟩
  have hℓ_not_c : ¬ ℓ ∣ targetPart T (ewSeq i) := not_dvd_targetPart_of_not_mem hT hℓ_pr hℓT
  have hℓ_not_d : ¬ ℓ ∣ exchangeCofactor T (ewSeq i) r := fun hd ↦ by
    apply hℓ_nexcl
    rw [exchangeExclusion_def]
    exact dvd_mul_of_dvd_right hd _
  have hℓ_not_r : ¬ ℓ ∣ r := fun hd ↦
    hℓr ((Nat.dvd_prime hr).mp hd |>.resolve_left hℓ_pr.ne_one)
  rw [ewSeq_eq_targetPart_mul_exchangeCofactor_mul hT hTY hi hr hrY hr_dvd]
  intro hdvd
  rcases hℓ_pr.dvd_mul.mp hdvd with hcd | hlr
  · rcases hℓ_pr.dvd_mul.mp hcd with hlc | hld
    · exact hℓ_not_c hlc
    · exact hℓ_not_d hld
  · exact hℓ_not_r hlr

end AdmissiblePrimeExchange

/-! ### Historical Properness and `kappa`-Preservation of Exchange Destinations -/

section ExchangeAdmissible

private lemma targetPart_exchangeDest_eq_aux {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {p q : ℕ} (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p < q) {Y K : ℝ}
    (hTY : ∀ s ∈ T, (s : ℝ) ≤ Y) {i r t ℓ : ℕ}
    (hadm : IsAdmissibleExchange T p q Y K i r t ℓ) :
    let w := exchangeDest t (exchangeCofactor T (ewSeq i) r) ℓ
    targetPart T w = t ∧ IsTProper T w := by
  have hℓ_not_T := inserted_not_mem_T hT hpT hqT hpq hTY hadm
  rcases hadm with ⟨hi, _, _, hr, hrY, hr_dvd, _, ht, hℓ_pr, _⟩
  set d := exchangeCofactor T (ewSeq i) r
  set w := exchangeDest t d ℓ
  have htT : t ∈ T := ht.elim (fun h ↦ h ▸ hpT) (fun h ↦ h ▸ hqT)
  have ht_pr : t.Prime := hT t htT
  have hd1 : 1 ≤ d := exchangeCofactor_pos hT hTY hi hr hrY hr_dvd
  have hd_cop : Nat.Coprime d (rad T) := coprime_exchangeCofactor_rad hT hTY hi hr hrY hr_dvd
  have hℓ_not_rad : ¬ ℓ ∣ rad T := fun hdvd ↦ by
    have hmem := mem_primeSupport_of_ne_zero (rad_pos_of_prime hT).ne' |>.mpr ⟨hℓ_pr, hdvd⟩
    rw [primeSupport_rad_of_prime hT] at hmem
    exact hℓ_not_T hmem
  have hℓ_cop : Nat.Coprime ℓ (rad T) := hℓ_pr.coprime_iff_not_dvd.mpr hℓ_not_rad
  have hdl_cop : Nat.Coprime (d * ℓ) (rad T) := hd_cop.mul_left hℓ_cop
  have ht_supp : primeSupport t ⊆ T := by
    intro s hs
    rcases mem_primeSupport_of_ne_zero ht_pr.ne_zero |>.mp hs with ⟨hs_pr, hst⟩
    rwa [(Nat.dvd_prime ht_pr).mp hst |>.resolve_left hs_pr.ne_one]
  have hdl0 : d * ℓ ≠ 0 := Nat.mul_ne_zero (by omega) hℓ_pr.ne_zero
  have hw_eq : w = t * (d * ℓ) := by dsimp only [w]; rw [exchangeDest_def]; ring
  have htp : targetPart T w = t := by
    rw [hw_eq]
    exact targetPart_mul_of_coprime_rad hT ht_supp ht_pr.ne_zero hdl0 hdl_cop
  have hw0 : w ≠ 0 := by rw [hw_eq]; exact Nat.mul_ne_zero ht_pr.ne_zero hdl0
  have hprop : IsTProper T w := by
    have ht_mem : t ∈ primeSupport w :=
      mem_primeSupport_of_ne_zero hw0 |>.mpr ⟨ht_pr, by rw [hw_eq]; exact dvd_mul_right _ _⟩
    refine ⟨⟨t, Finset.mem_inter.mpr ⟨ht_mem, htT⟩⟩, ?_⟩
    obtain ⟨t', ht'T, ht'ne⟩ : ∃ t' ∈ T, t' ≠ t := by
      rcases ht with rfl | rfl
      · exact ⟨q, hqT, hpq.ne'⟩
      · exact ⟨p, hpT, hpq.ne⟩
    intro hsub
    have ht'_dvd : t' ∣ w := (mem_primeSupport.mp (hsub ht'T)).2.1
    have ht'_pr : t'.Prime := hT t' ht'T
    rw [hw_eq] at ht'_dvd
    rcases ht'_pr.dvd_mul.mp ht'_dvd with ht't | ht'dl
    · exact ht'ne ((Nat.dvd_prime ht_pr).mp ht't |>.resolve_left ht'_pr.ne_one)
    · have ht'_rad : t' ∣ rad T := Finset.dvd_prod_of_mem _ ht'T
      have hgcd := Nat.dvd_gcd ht'dl ht'_rad
      rw [hdl_cop] at hgcd
      exact ht'_pr.not_dvd_one hgcd
  exact ⟨htp, hprop⟩

/-- Every destination `w = t * d * ℓ` of an admissible prime exchange from a `T`-full good source
`ewSeq i` (with `ewSeq (i - 1)` either `T`-free or `T`-full) satisfies `targetPart T w = t`, is
`T`-proper, is locally admissible at `i`, lies in `(3/4 * ewSeq i, ewSeq i)` and hence occurred
earlier in `ewSeq`, and preserves `kappa Y`. -/
theorem exchange_admissible {T : Finset ℕ} {p q : ℕ} {Y K : ℝ} {i r t ℓ : ℕ}
    (hT : ∀ s ∈ T, s.Prime) (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p < q)
    (hTY : ∀ s ∈ T, (s : ℝ) ≤ Y)
    (hpred : IsTFree T (ewSeq (i - 1)) ∨ IsTFull T (ewSeq (i - 1)))
    (hadm : IsAdmissibleExchange T p q Y K i r t ℓ) :
    let w := exchangeDest t (exchangeCofactor T (ewSeq i) r) ℓ
    targetPart T w = t ∧ IsTProper T w ∧
      IsLocallyAdmissible (ewSeq (i - 1)) (ewSeq (i - 2)) w ∧
      (3 / 4 : ℝ) * (ewSeq i : ℝ) < (w : ℝ) ∧ w < ewSeq i ∧
      (∃ j, 1 ≤ j ∧ j < i ∧ ewSeq j = w) ∧
      kappa Y w = kappa Y (ewSeq i) := by
  have hT_ne : T.Nonempty := ⟨p, hpT⟩
  have ⟨htp, hprop⟩ := targetPart_exchangeDest_eq_aux hT hpT hqT hpq hTY hadm
  have ⟨hℓY, _⟩ := lt_inserted_of_isAdmissibleExchange hT hpT hqT hpq hadm
  have ⟨hf_eq, hd1, _, hrd, hhd⟩ := isAdmissibleExchange_factorization hT hTY hpred hadm
  rcases hadm with ⟨hi, hfull, _, hr, hrY, _, _, ht, hℓ_pr, hℓ_lo, hℓ_hi, hℓ_nexcl⟩
  set c := targetPart T (ewSeq i)
  set d := exchangeCofactor T (ewSeq i) r
  set w := exchangeDest t d ℓ
  have htT : t ∈ T := ht.elim (fun h ↦ h ▸ hpT) (fun h ↦ h ▸ hqT)
  have ht_pr : t.Prime := hT t htT
  have hw_eq : w = t * d * ℓ := exchangeDest_def t d ℓ
  have hw0 : w ≠ 0 := by
    rw [hw_eq]
    exact Nat.mul_ne_zero (Nat.mul_ne_zero ht_pr.ne_zero (by omega)) hℓ_pr.ne_zero
  have h_pr : (sourceProtectedPrime T i).Prime := sourceProtectedPrime_prime hi
  have ht_mem_w : t ∈ primeSupport w :=
    mem_primeSupport_of_ne_zero hw0 |>.mpr
      ⟨ht_pr, by rw [hw_eq]; exact dvd_mul_of_dvd_left (dvd_mul_right t d) ℓ⟩
  have hh_mem_w : sourceProtectedPrime T i ∈ primeSupport w :=
    mem_primeSupport_of_ne_zero hw0 |>.mpr
      ⟨h_pr, by rw [hw_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hhd t) ℓ⟩
  have hadm_i := ewSeq_isLocallyAdmissible hi
  have hw_adm : IsLocallyAdmissible (ewSeq (i - 1)) (ewSeq (i - 2)) w := by
    have hov : IsOverlap (ewSeq (i - 1)) w := by
      rcases hpred with hfree | hfull_pred
      · have hh_mem_prev : sourceProtectedPrime T i ∈ primeSupport (ewSeq (i - 1)) :=
          (Finset.mem_inter.mp (sourceProtectedPrime_mem_inter_of_isTFree hi hfree)).2
        exact ⟨sourceProtectedPrime T i, Finset.mem_inter.mpr ⟨hh_mem_w, hh_mem_prev⟩⟩
      · exact ⟨t, Finset.mem_inter.mpr ⟨ht_mem_w, hfull_pred htT⟩⟩
    have hlag : IsLagTwoDisjoint (ewSeq (i - 2)) w := by
      rw [isLagTwoDisjoint_iff]
      intro u hu hu_lag
      rcases mem_primeSupport_of_ne_zero hw0 |>.mp hu with ⟨hu_pr, hu_dvd⟩
      rw [hw_eq] at hu_dvd
      have hlag_i := isLagTwoDisjoint_iff.mp hadm_i.2.1
      rcases hu_pr.dvd_mul.mp hu_dvd with hutd | huℓ
      · rcases hu_pr.dvd_mul.mp hutd with hut | hud
        · have hueq : u = t := (Nat.dvd_prime ht_pr).mp hut |>.resolve_left hu_pr.ne_one
          exact hlag_i u (hueq ▸ hfull htT) hu_lag
        · have hu_dvd_f : u ∣ ewSeq i :=
            dvd_trans hud (by rw [hf_eq]; exact dvd_mul_of_dvd_left (dvd_mul_left d c) r)
          have hu_mem_f : u ∈ primeSupport (ewSeq i) :=
            mem_primeSupport_of_ne_zero (ewSeq_ne_zero (by omega)) |>.mpr ⟨hu_pr, hu_dvd_f⟩
          exact hlag_i u hu_mem_f hu_lag
      · have hueq : u = ℓ := (Nat.dvd_prime hℓ_pr).mp huℓ |>.resolve_left hu_pr.ne_one
        apply hℓ_nexcl
        rw [exchangeExclusion_def, ← hueq]
        exact dvd_mul_of_dvd_left (mem_primeSupport.mp hu_lag).2.1 d
    have hnov : IsNovel (ewSeq (i - 1)) w := by
      rcases hpred with hfree | hfull_pred
      · exact ⟨t, Finset.mem_sdiff.mpr ⟨ht_mem_w, fun hmem ↦ isTFree_iff.mp hfree t hmem htT⟩⟩
      · have hh_not_prev : sourceProtectedPrime T i ∉ primeSupport (ewSeq (i - 1)) :=
          (Finset.mem_sdiff.mp (sourceProtectedPrime_mem_sdiff_of_isTFull hT_ne hi hfull_pred)).2
        exact ⟨sourceProtectedPrime T i, Finset.mem_sdiff.mpr ⟨hh_mem_w, hh_not_prev⟩⟩
    exact ⟨hov, hlag, hnov⟩
  have htd_pos : (0 : ℝ) < (t : ℝ) * (d : ℝ) :=
    mul_pos (Nat.cast_pos.mpr ht_pr.pos) (Nat.cast_pos.mpr hd1)
  have h34_lt : (3 / 4 : ℝ) * (ewSeq i : ℝ) < (w : ℝ) := by
    have hfR : (ewSeq i : ℝ) = (c : ℝ) * (d : ℝ) * (r : ℝ) := by exact_mod_cast hf_eq
    have hwR : (w : ℝ) = (t : ℝ) * (d : ℝ) * (ℓ : ℝ) := by exact_mod_cast hw_eq
    have h1 := mul_lt_mul_of_pos_left hℓ_lo htd_pos
    have h_lhs : (t : ℝ) * (d : ℝ) * (3 * (c : ℝ) * (r : ℝ) / (4 * (t : ℝ))) =
        (3 / 4 : ℝ) * ((c : ℝ) * (d : ℝ) * (r : ℝ)) := by
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pr.ne_zero
      field_simp
    linarith
  have hw_lt_R : (w : ℝ) < (ewSeq i : ℝ) := by
    have hfR : (ewSeq i : ℝ) = (c : ℝ) * (d : ℝ) * (r : ℝ) := by exact_mod_cast hf_eq
    have hwR : (w : ℝ) = (t : ℝ) * (d : ℝ) * (ℓ : ℝ) := by exact_mod_cast hw_eq
    have h1 := mul_lt_mul_of_pos_left hℓ_hi htd_pos
    have h_rhs : (t : ℝ) * (d : ℝ) * ((c : ℝ) * (r : ℝ) / (t : ℝ)) =
        (c : ℝ) * (d : ℝ) * (r : ℝ) := by
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pr.ne_zero
      field_simp
    linarith
  have hw_lt : w < ewSeq i := by exact_mod_cast hw_lt_R
  have hex_j := exists_index_lt_of_lt_ewSeq_of_isLocallyAdmissible hi hw_adm hw_lt
  have hℓ_not_d : ¬ ℓ ∣ d := fun hd ↦ by
    apply hℓ_nexcl
    rw [exchangeExclusion_def]
    exact dvd_mul_of_dvd_right hd _
  have hcY : ∀ s ∈ primeSupport c, (s : ℝ) ≤ Y := fun s hs ↦ by
    rw [primeSupport_targetPart_of_isTFull hT hfull] at hs
    exact hTY s hs
  have hkappa : kappa Y w = kappa Y (ewSeq i) := by
    rw [hw_eq, hf_eq]
    exact kappa_exchange_eq (targetPart_pos T (ewSeq i)).ne' (by omega) hcY
      ht_pr (hTY t htT) hr hrY hrd hℓ_pr hℓY hℓ_not_d
  exact ⟨htp, hprop, hw_adm, h34_lt, hw_lt, hex_j, hkappa⟩

/-- Post-cutoff episode wrapper for `exchange_admissible`, supplying the predecessor trichotomy
hypothesis from `isTFree_or_isTFull_pred_of_isTFull_gt`. -/
theorem exchange_admissible_of_episode {T : Finset ℕ} {p q n₀ m i r t ℓ : ℕ} {Y K : ℝ}
    (hT : ∀ s ∈ T, s.Prime) (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p < q)
    (hTY : ∀ s ∈ T, (s : ℝ) ≤ Y)
    (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1)
    (hstart : StartsTCoveredEpisode T (m + 1)) (hmi : m < i)
    (hadm : IsAdmissibleExchange T p q Y K i r t ℓ) :
    let w := exchangeDest t (exchangeCofactor T (ewSeq i) r) ℓ
    targetPart T w = t ∧ IsTProper T w ∧
      IsLocallyAdmissible (ewSeq (i - 1)) (ewSeq (i - 2)) w ∧
      (3 / 4 : ℝ) * (ewSeq i : ℝ) < (w : ℝ) ∧ w < ewSeq i ∧
      (∃ j, 1 ≤ j ∧ j < i ∧ ewSeq j = w) ∧
      kappa Y w = kappa Y (ewSeq i) := by
  have hcard : 2 ≤ T.card := Finset.one_lt_card.mpr ⟨p, hpT, q, hqT, hpq.ne⟩
  have hpred :=
    (isTFree_or_isTFull_pred_of_isTFull_gt hcard hcut hm hstart hmi hadm.2.1).2
  exact exchange_admissible hT hpT hqT hpq hTY hpred hadm

end ExchangeAdmissible

/-! ### Weighted Exchange Multigraph -/

section WeightedExchangeMultigraph

/-- Edge weight `wt(f, r, t, ℓ) = log r / (targetPart T f * r * kappa Y f)` in the weighted
exchange multigraph. -/
noncomputable def exchangeEdgeWeight (T : Finset ℕ) (Y : ℝ) (f r : ℕ) : ℝ :=
  Real.log (r : ℝ) / ((targetPart T f : ℝ) * (r : ℝ) * (kappa Y f : ℝ))

/-- Definitional unfolding of `exchangeEdgeWeight`. -/
theorem exchangeEdgeWeight_def (T : Finset ℕ) (Y : ℝ) (f r : ℕ) :
    exchangeEdgeWeight T Y f r =
      Real.log (r : ℝ) / ((targetPart T f : ℝ) * (r : ℝ) * (kappa Y f : ℝ)) := by
  rfl

/-- `exchangeEdgeWeight T Y f r` is always nonnegative. -/
theorem exchangeEdgeWeight_nonneg (T : Finset ℕ) (Y : ℝ) (f r : ℕ) :
    0 ≤ exchangeEdgeWeight T Y f r := by
  rw [exchangeEdgeWeight_def]
  have hlog : 0 ≤ Real.log (r : ℝ) := by
    rcases r with _ | _ | k
    · simp
    · simp
    · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))
  positivity

/-- For `r` prime and `1 ≤ kappa Y f`, `exchangeEdgeWeight T Y f r` is strictly positive. -/
theorem exchangeEdgeWeight_pos {T : Finset ℕ} {Y : ℝ} {f r : ℕ} (hr : r.Prime)
    (hk : 1 ≤ kappa Y f) :
    0 < exchangeEdgeWeight T Y f r := by
  rw [exchangeEdgeWeight_def]
  have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr.one_lt
  have hlog : 0 < Real.log (r : ℝ) := Real.log_pos hr1
  have hc : (0 : ℝ) < (targetPart T f : ℝ) := Nat.cast_pos.mpr (targetPart_pos T f)
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hk0 : (0 : ℝ) < (kappa Y f : ℝ) := Nat.cast_pos.mpr hk
  positivity

/-- The finite set of admissible prime-exchange edges `(i, r, t, ℓ)` at proper-record index `N`
(with `X = p * ewSeq N` and `Y = cutoffY X`). -/
noncomputable def exchangeEdges (T : Finset ℕ) (p q m N : ℕ) :
    Finset (ℕ × ℕ × ℕ × ℕ) :=
  let X := (p : ℝ) * (ewSeq N : ℝ)
  let Y := cutoffY X
  (goodSourceIndices T p m N).biUnion fun i ↦
    ((primeSupport (ewSeq i)).filter
        (fun (r : ℕ) ↦ Y < (r : ℝ) ∧ r ≠ sourceProtectedPrime T i)).biUnion fun r ↦
      ({p, q} : Finset ℕ).biUnion fun t ↦
        ((Finset.Icc 1 ⌊(targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ)⌋₊).filter
          (fun (ℓ : ℕ) ↦ ℓ.Prime ∧
            3 * (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (4 * (t : ℝ)) < (ℓ : ℝ) ∧
            (ℓ : ℝ) < (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ) ∧
            ¬ ℓ ∣ exchangeExclusion T i r)).image fun ℓ ↦ (i, r, t, ℓ)

/-- Definitional unfolding of `exchangeEdges`. -/
theorem exchangeEdges_def (T : Finset ℕ) (p q m N : ℕ) :
    exchangeEdges T p q m N =
      let X := (p : ℝ) * (ewSeq N : ℝ)
      let Y := cutoffY X
      (goodSourceIndices T p m N).biUnion fun i ↦
        ((primeSupport (ewSeq i)).filter
            (fun (r : ℕ) ↦ Y < (r : ℝ) ∧ r ≠ sourceProtectedPrime T i)).biUnion fun r ↦
          ({p, q} : Finset ℕ).biUnion fun t ↦
            ((Finset.Icc 1 ⌊(targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ)⌋₊).filter
              (fun (ℓ : ℕ) ↦ ℓ.Prime ∧
                3 * (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (4 * (t : ℝ)) < (ℓ : ℝ) ∧
                (ℓ : ℝ) < (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ) ∧
                ¬ ℓ ∣ exchangeExclusion T i r)).image fun ℓ ↦ (i, r, t, ℓ) := by
  rfl

/-- Every good source `ewSeq i` has index `3 ≤ i`. -/
theorem three_le_of_isGoodSource {T : Finset ℕ} {Y K : ℝ} {i : ℕ}
    (hgood : IsGoodSource T Y K (ewSeq i)) : 3 ≤ i := by
  have hk4 : 4 ≤ kappa Y (ewSeq i) := hgood.2.2
  have hcard : 4 ≤ (primeSupport (ewSeq i)).card :=
    le_trans hk4 (omega_eq_card_primeSupport (ewSeq i) ▸ kappa_le_omega Y (ewSeq i))
  by_contra hi3
  have hi2 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi2 with rfl | rfl | rfl
  · simp [primeSupport_def] at hcard
  · simp [ewSeq_one, primeSupport_def] at hcard
  · have h2 : primeSupport 2 = {2} := by
      ext p
      rw [mem_primeSupport_of_ne_zero (by norm_num), Finset.mem_singleton]
      exact ⟨fun ⟨hp, hd⟩ ↦ (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one,
        fun h ↦ h.symm ▸ ⟨Nat.prime_two, dvd_refl 2⟩⟩
    rw [ewSeq_two, h2] at hcard
    simp at hcard

/-- Membership characterization for `exchangeEdges`. -/
theorem mem_exchangeEdges_iff (T : Finset ℕ) (p q m N i r t ℓ : ℕ) :
    (i, r, t, ℓ) ∈ exchangeEdges T p q m N ↔
      i ∈ goodSourceIndices T p m N ∧
        IsAdmissibleExchange T p q (cutoffY ((p : ℝ) * (ewSeq N : ℝ)))
          (cutoffK ((p : ℝ) * (ewSeq N : ℝ))) i r t ℓ := by
  rw [exchangeEdges_def, isAdmissibleExchange_def]
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', r', ⟨hr'_supp, hr'Y, hr'ne⟩, t', ht', ℓ',
      ⟨⟨_, _⟩, hℓ'_pr, hℓ'_lo, hℓ'_hi, hℓ'_nex⟩, rfl, rfl, rfl, rfl⟩
    have hi_mem := mem_goodSourceIndices_iff.mp hi'
    have hi3 : 3 ≤ i' := three_le_of_isGoodSource hi_mem.2.2.2
    have hr'_mem := mem_primeSupport.mp hr'_supp
    exact ⟨hi', hi3, hi_mem.2.2.1, hi_mem.2.2.2, hr'_mem.1, hr'Y, hr'_mem.2.1, hr'ne,
      ht', hℓ'_pr, hℓ'_lo, hℓ'_hi, hℓ'_nex⟩
  · rintro ⟨hi', hi3, _, _, hr_pr, hrY, hr_dvd, hr_ne, ht, hℓ_pr, hℓ_lo, hℓ_hi, hℓ_nex⟩
    have hr_supp : r ∈ primeSupport (ewSeq i) :=
      mem_primeSupport.mpr ⟨hr_pr, hr_dvd, ewSeq_ne_zero (by omega)⟩
    have hℓ_le : ℓ ≤ ⌊(targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ)⌋₊ :=
      Nat.le_floor hℓ_hi.le
    exact ⟨i, hi', r, ⟨hr_supp, hrY, hr_ne⟩, t, ht, ℓ,
      ⟨⟨hℓ_pr.one_le, hℓ_le⟩, hℓ_pr, hℓ_lo, hℓ_hi, hℓ_nex⟩, rfl, rfl, rfl, rfl⟩

/-- Destination vertex `edgeDest T e` of an exchange edge `e = (i, r, t, ℓ)`. -/
noncomputable def edgeDest (T : Finset ℕ) (e : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  exchangeDest e.2.2.1 (exchangeCofactor T (ewSeq e.1) e.2.1) e.2.2.2

/-- Definitional unfolding of `edgeDest`. -/
theorem edgeDest_def (T : Finset ℕ) (e : ℕ × ℕ × ℕ × ℕ) :
    edgeDest T e = exchangeDest e.2.2.1 (exchangeCofactor T (ewSeq e.1) e.2.1) e.2.2.2 := by
  rfl

/-- Total outgoing edge weight `out(a_i)` leaving source index `i` in
`exchangeEdges T p q m N`. -/
noncomputable def outgoingWeight (T : Finset ℕ) (p q m N i : ℕ) : ℝ :=
  ∑ e ∈ (exchangeEdges T p q m N).filter (fun e ↦ e.1 = i),
    exchangeEdgeWeight T (cutoffY ((p : ℝ) * (ewSeq N : ℝ))) (ewSeq e.1) e.2.1

/-- Definitional unfolding of `outgoingWeight`. -/
theorem outgoingWeight_def (T : Finset ℕ) (p q m N i : ℕ) :
    outgoingWeight T p q m N i =
      ∑ e ∈ (exchangeEdges T p q m N).filter (fun e ↦ e.1 = i),
        exchangeEdgeWeight T (cutoffY ((p : ℝ) * (ewSeq N : ℝ))) (ewSeq e.1) e.2.1 := by
  rfl

/-- Total incoming edge weight `in(w)` entering proper value `w` in `exchangeEdges T p q m N`. -/
noncomputable def incomingWeight (T : Finset ℕ) (p q m N w : ℕ) : ℝ :=
  ∑ e ∈ (exchangeEdges T p q m N).filter (fun e ↦ edgeDest T e = w),
    exchangeEdgeWeight T (cutoffY ((p : ℝ) * (ewSeq N : ℝ))) (ewSeq e.1) e.2.1

/-- Definitional unfolding of `incomingWeight`. -/
theorem incomingWeight_def (T : Finset ℕ) (p q m N w : ℕ) :
    incomingWeight T p q m N w =
      ∑ e ∈ (exchangeEdges T p q m N).filter (fun e ↦ edgeDest T e = w),
        exchangeEdgeWeight T (cutoffY ((p : ℝ) * (ewSeq N : ℝ))) (ewSeq e.1) e.2.1 := by
  rfl

/-- Sum of `outgoingWeight` over good source indices equals the total weight of all edges in
`exchangeEdges T p q m N`. -/
theorem sum_outgoingWeight_eq_sum_exchangeEdges (T : Finset ℕ) (p q m N : ℕ) :
    ∑ i ∈ goodSourceIndices T p m N, outgoingWeight T p q m N i =
      ∑ e ∈ exchangeEdges T p q m N,
        exchangeEdgeWeight T (cutoffY ((p : ℝ) * (ewSeq N : ℝ))) (ewSeq e.1) e.2.1 := by
  simp_rw [outgoingWeight_def]
  refine Finset.sum_fiberwise_of_maps_to (fun e he ↦ ?_) _
  rcases e with ⟨i, r, t, ℓ⟩
  exact ((mem_exchangeEdges_iff T p q m N i r t ℓ).mp he).1

/-- Sum of `incomingWeight` over proper values selected by index `N` equals the total weight of
all edges in `exchangeEdges T p q m N`. -/
theorem sum_incomingWeight_eq_sum_exchangeEdges {T : Finset ℕ} {p q n₀ m N : ℕ}
    (hT : ∀ s ∈ T, s.Prime) (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p < q)
    (hTY : ∀ s ∈ T, (s : ℝ) ≤ cutoffY ((p : ℝ) * (ewSeq N : ℝ)))
    (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1)
    (hstart : StartsTCoveredEpisode T (m + 1)) :
    ∑ w ∈ ((Finset.Icc 1 N).filter (fun j ↦ IsTProper T (ewSeq j))).image ewSeq,
        incomingWeight T p q m N w =
      ∑ e ∈ exchangeEdges T p q m N,
        exchangeEdgeWeight T (cutoffY ((p : ℝ) * (ewSeq N : ℝ))) (ewSeq e.1) e.2.1 := by
  simp_rw [incomingWeight_def]
  refine Finset.sum_fiberwise_of_maps_to (fun e he ↦ ?_) _
  rcases e with ⟨i, r, t, ℓ⟩
  obtain ⟨hi_mem, hadm⟩ := (mem_exchangeEdges_iff T p q m N i r t ℓ).mp he
  have hmi : m < i := (mem_goodSourceIndices_iff.mp hi_mem).1
  have hiN : i ≤ N := (mem_goodSourceIndices_iff.mp hi_mem).2.1
  have hres := exchange_admissible_of_episode hT hpT hqT hpq hTY hcut hm hstart hmi hadm
  obtain ⟨j, hj1, hji, hj_eq⟩ := hres.2.2.2.2.2.1
  have hj_prop : IsTProper T (ewSeq j) := by
    rw [hj_eq]
    exact hres.2.1
  rw [edgeDest_def]
  exact Finset.mem_image.mpr
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, le_trans hji.le hiN⟩, hj_prop⟩, hj_eq⟩

/-- Exact double-counting identity for the weighted exchange multigraph: total outgoing weight
over good sources equals total incoming weight over proper values selected by index `N`. -/
theorem sum_outgoingWeight_eq_sum_incomingWeight {T : Finset ℕ} {p q n₀ m N : ℕ}
    (hT : ∀ s ∈ T, s.Prime) (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p < q)
    (hTY : ∀ s ∈ T, (s : ℝ) ≤ cutoffY ((p : ℝ) * (ewSeq N : ℝ)))
    (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1)
    (hstart : StartsTCoveredEpisode T (m + 1)) :
    ∑ i ∈ goodSourceIndices T p m N, outgoingWeight T p q m N i =
      ∑ w ∈ ((Finset.Icc 1 N).filter (fun j ↦ IsTProper T (ewSeq j))).image ewSeq,
        incomingWeight T p q m N w :=
  (sum_outgoingWeight_eq_sum_exchangeEdges T p q m N).trans
    (sum_incomingWeight_eq_sum_exchangeEdges hT hpT hqT hpq hTY hcut hm hstart).symm

/-- The number of distinct `T`-proper values selected among indices `1..N` equals
`properCount T N`. -/
theorem card_image_ewSeq_isTProper_eq_properCount (T : Finset ℕ) (N : ℕ) :
    (((Finset.Icc 1 N).filter (fun j ↦ IsTProper T (ewSeq j))).image ewSeq).card =
      properCount T N := by
  rw [Finset.card_image_of_injOn, properCount_def]
  intro j₁ hj₁ j₂ hj₂ heq
  have hj1 : 1 ≤ j₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).1).1
  have hj2 : 1 ≤ j₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).1).1
  exact ewSeq_injective hj1 hj2 heq

/-- Decomposition of `outgoingWeight T p q m N i` as an explicit nested sum over eligible removed
primes `r`, target primes `t ∈ {p, q}`, and admissible inserted primes `ℓ`. -/
theorem outgoingWeight_eq_sum {T : Finset ℕ} {p q m N i : ℕ}
    (hi : i ∈ goodSourceIndices T p m N) :
    let Y := cutoffY ((p : ℝ) * (ewSeq N : ℝ))
    outgoingWeight T p q m N i =
      ∑ r ∈ (primeSupport (ewSeq i)).filter
          (fun (r : ℕ) ↦ Y < (r : ℝ) ∧ r ≠ sourceProtectedPrime T i),
        ∑ t ∈ ({p, q} : Finset ℕ),
          (((Finset.Icc 1 ⌊(targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ)⌋₊).filter
            (fun (ℓ : ℕ) ↦ ℓ.Prime ∧
              3 * (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (4 * (t : ℝ)) < (ℓ : ℝ) ∧
              (ℓ : ℝ) < (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ) ∧
              ¬ ℓ ∣ exchangeExclusion T i r)).card : ℝ) *
            exchangeEdgeWeight T Y (ewSeq i) r := by
  classical
  set Y := cutoffY ((p : ℝ) * (ewSeq N : ℝ))
  let R : Finset ℕ := (primeSupport (ewSeq i)).filter
    (fun (r : ℕ) ↦ Y < (r : ℝ) ∧ r ≠ sourceProtectedPrime T i)
  let L : ℕ → ℕ → Finset ℕ := fun r t ↦
    (Finset.Icc 1 ⌊(targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ)⌋₊).filter
      (fun (ℓ : ℕ) ↦ ℓ.Prime ∧
        3 * (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (4 * (t : ℝ)) < (ℓ : ℝ) ∧
        (ℓ : ℝ) < (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ) ∧
        ¬ ℓ ∣ exchangeExclusion T i r)
  have hfilt : (exchangeEdges T p q m N).filter (fun e ↦ e.1 = i) =
      R.biUnion fun r ↦ ({p, q} : Finset ℕ).biUnion fun t ↦
        (L r t).image fun ℓ ↦ (i, r, t, ℓ) := by
    ext ⟨i', r, t, ℓ⟩
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨he, rfl⟩
      rw [mem_exchangeEdges_iff, isAdmissibleExchange_def] at he
      rcases he.2 with ⟨hi3, _, _, hr_pr, hrY, hr_dvd, hr_ne, ht, hℓ_pr, hℓ_lo, hℓ_hi, hℓ_nex⟩
      have hr_supp : r ∈ primeSupport (ewSeq i') :=
        mem_primeSupport.mpr ⟨hr_pr, hr_dvd, ewSeq_ne_zero (by omega)⟩
      refine ⟨r, Finset.mem_filter.mpr ⟨hr_supp, hrY, hr_ne⟩, t, ht, ℓ, ?_, rfl, rfl, rfl, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hℓ_pr.one_le, Nat.le_floor hℓ_hi.le⟩, hℓ_pr, hℓ_lo, hℓ_hi, hℓ_nex⟩
    · rintro ⟨r', hr', t', ht', ℓ', hℓ', rfl, rfl, rfl, rfl⟩
      have hR' := Finset.mem_filter.mp hr'
      have hL' := Finset.mem_filter.mp hℓ'
      refine ⟨(mem_exchangeEdges_iff T p q m N i r' t' ℓ').mpr ?_, rfl⟩
      rw [isAdmissibleExchange_def]
      have hi_mem := mem_goodSourceIndices_iff.mp hi
      have hi3 : 3 ≤ i := three_le_of_isGoodSource hi_mem.2.2.2
      have hr'_mem := mem_primeSupport.mp hR'.1
      exact ⟨hi, hi3, hi_mem.2.2.1, hi_mem.2.2.2, hr'_mem.1, hR'.2.1, hr'_mem.2.1, hR'.2.2,
        ht', hL'.2.1, hL'.2.2.1, hL'.2.2.2.1, hL'.2.2.2.2⟩
  rw [outgoingWeight_def, hfilt]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_image]
      · simp [L, Y]
      · intro ℓ₁ _ ℓ₂ _ heq
        exact congrArg (fun x : ℕ × ℕ × ℕ × ℕ ↦ x.2.2.2) heq
    · intro t₁ _ t₂ _ htne
      refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
      rcases Finset.mem_image.mp he₁ with ⟨ℓ₁, _, heq1⟩
      rcases Finset.mem_image.mp he₂ with ⟨ℓ₂, _, heq2⟩
      exact htne (congrArg (fun x : ℕ × ℕ × ℕ × ℕ ↦ x.2.2.1) (heq1.trans heq2.symm))
  · intro r₁ _ r₂ _ hrne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    rcases Finset.mem_biUnion.mp he₁ with ⟨t₁, _, ht₁⟩
    rcases Finset.mem_biUnion.mp he₂ with ⟨t₂, _, ht₂⟩
    rcases Finset.mem_image.mp ht₁ with ⟨ℓ₁, _, heq1⟩
    rcases Finset.mem_image.mp ht₂ with ⟨ℓ₂, _, heq2⟩
    exact hrne (congrArg (fun x : ℕ × ℕ × ℕ × ℕ ↦ x.2.1) (heq1.trans heq2.symm))

/-- Lower bound on the number of eligible removed primes `m_f ≥ κ_Y(f) - 1`. -/
theorem card_eligibleRemovedPrimes_ge (T : Finset ℕ) (Y : ℝ) (i : ℕ) :
    kappa Y (ewSeq i) - 1 ≤
      ((primeSupport (ewSeq i)).filter
        (fun (r : ℕ) ↦ Y < (r : ℝ) ∧ r ≠ sourceProtectedPrime T i)).card := by
  classical
  have hfilt : (primeSupport (ewSeq i)).filter
        (fun (r : ℕ) ↦ Y < (r : ℝ) ∧ r ≠ sourceProtectedPrime T i) =
      ((primeSupport (ewSeq i)).filter (fun (r : ℕ) ↦ Y < (r : ℝ))).erase
        (sourceProtectedPrime T i) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hfilt, kappa_def]
  exact Finset.pred_card_le_card_erase

/-- Upper bound on the number of eligible removed primes `m_f ≤ κ_Y(f)`. -/
theorem card_eligibleRemovedPrimes_le (T : Finset ℕ) (Y : ℝ) (i : ℕ) :
    ((primeSupport (ewSeq i)).filter
        (fun (r : ℕ) ↦ Y < (r : ℝ) ∧ r ≠ sourceProtectedPrime T i)).card ≤
      kappa Y (ewSeq i) := by
  classical
  rw [kappa_def]
  refine Finset.card_le_card fun r hr ↦ ?_
  rcases Finset.mem_filter.mp hr with ⟨hr_supp, hrY, _⟩
  exact Finset.mem_filter.mpr ⟨hr_supp, hrY⟩

/-- Lower bound on the number of admissible inserted primes in `(3 c r / (4 t), c r / t)` via
`primeCountOpen` minus `omega (exchangeExclusion T i r)`. -/
theorem card_primeCountOpen_sub_omega_le_admissible {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {Y : ℝ} (hTY : ∀ s ∈ T, (s : ℝ) ≤ Y) {i r t : ℕ}
    (hi : 3 ≤ i) (hr : r.Prime) (hrY : Y < (r : ℝ)) (hr_dvd : r ∣ ewSeq i) :
    let A := 3 * (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (4 * (t : ℝ))
    let B := (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ)
    primeCountOpen A B - omega (exchangeExclusion T i r) ≤
      ((Finset.Icc 1 ⌊B⌋₊).filter
        (fun (ℓ : ℕ) ↦ ℓ.Prime ∧ A < (ℓ : ℝ) ∧ (ℓ : ℝ) < B ∧
          ¬ ℓ ∣ exchangeExclusion T i r)).card := by
  classical
  dsimp only
  set A := 3 * (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (4 * (t : ℝ))
  set B := (targetPart T (ewSeq i) : ℝ) * (r : ℝ) / (t : ℝ)
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  rw [primeCountOpen_eq_card hA0]
  set S_all := (Finset.Icc 1 ⌊B⌋₊).filter (fun (ℓ : ℕ) ↦ ℓ.Prime ∧ A < (ℓ : ℝ) ∧ (ℓ : ℝ) < B)
  set S_adm := (Finset.Icc 1 ⌊B⌋₊).filter
    (fun (ℓ : ℕ) ↦ ℓ.Prime ∧ A < (ℓ : ℝ) ∧ (ℓ : ℝ) < B ∧ ¬ ℓ ∣ exchangeExclusion T i r)
  have hE0 : exchangeExclusion T i r ≠ 0 := by
    rw [exchangeExclusion_def]
    exact Nat.mul_ne_zero (ewSeq_ne_zero (by omega))
      (Nat.ne_of_gt (exchangeCofactor_pos hT hTY hi hr hrY hr_dvd))
  have hsub_adm : S_adm ⊆ S_all := by
    intro ℓ hℓ
    rcases Finset.mem_filter.mp hℓ with ⟨h1, h2, h3, h4, _⟩
    exact Finset.mem_filter.mpr ⟨h1, h2, h3, h4⟩
  have hsdiff_sub : S_all \ S_adm ⊆ primeSupport (exchangeExclusion T i r) := by
    intro ℓ hℓ
    rcases Finset.mem_sdiff.mp hℓ with ⟨h_all, h_not⟩
    rcases Finset.mem_filter.mp h_all with ⟨h1, h2, h3, h4⟩
    have hdvd : ℓ ∣ exchangeExclusion T i r := by
      by_contra hndvd
      exact h_not (Finset.mem_filter.mpr ⟨h1, h2, h3, h4, hndvd⟩)
    exact mem_primeSupport_of_ne_zero hE0 |>.mpr ⟨h2, hdvd⟩
  have hsdiff_le : (S_all \ S_adm).card ≤ omega (exchangeExclusion T i r) := by
    rw [omega_eq_card_primeSupport]
    exact Finset.card_le_card hsdiff_sub
  have hsum := Finset.card_sdiff_add_card_eq_card hsub_adm
  omega

/-- Incoming edge coding injectivity: for any fixed destination `w`, the map
`e = (i, r, t, ℓ) ↦ (ℓ, targetPart T (ewSeq i), r)` is injective on edges in
`exchangeEdges T p q m N` with `edgeDest T e = w`. -/
theorem injOn_edgeCoding_of_edgeDest_eq {T : Finset ℕ} {p q m N : ℕ}
    (hT : ∀ s ∈ T, s.Prime) (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p < q)
    (hTY : ∀ s ∈ T, (s : ℝ) ≤ cutoffY ((p : ℝ) * (ewSeq N : ℝ))) (w : ℕ) :
    Set.InjOn (fun e : ℕ × ℕ × ℕ × ℕ ↦ (e.2.2.2, targetPart T (ewSeq e.1), e.2.1))
      ((exchangeEdges T p q m N).filter (fun e ↦ edgeDest T e = w) : Set (ℕ × ℕ × ℕ × ℕ)) := by
  rintro ⟨i₁, r₁, t₁, ℓ₁⟩ he₁ ⟨i₂, r₂, t₂, ℓ₂⟩ he₂ hcod
  have hf₁ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
  have hf₂ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
  have hadm₁ := ((mem_exchangeEdges_iff T p q m N i₁ r₁ t₁ ℓ₁).mp hf₁.1).2
  have hadm₂ := ((mem_exchangeEdges_iff T p q m N i₂ r₂ t₂ ℓ₂).mp hf₂.1).2
  have hw₁ : edgeDest T (i₁, r₁, t₁, ℓ₁) = w := hf₁.2
  have hw₂ : edgeDest T (i₂, r₂, t₂, ℓ₂) = w := hf₂.2
  dsimp only at hcod
  have hℓ : ℓ₁ = ℓ₂ := congrArg Prod.fst hcod
  have hc : targetPart T (ewSeq i₁) = targetPart T (ewSeq i₂) :=
    congrArg (fun x ↦ x.2.1) hcod
  have hr : r₁ = r₂ := congrArg (fun x ↦ x.2.2) hcod
  have ht₁_eq : targetPart T w = t₁ := by
    rw [← hw₁, edgeDest_def]
    exact (targetPart_exchangeDest_eq_aux hT hpT hqT hpq hTY hadm₁).1
  have ht₂_eq : targetPart T w = t₂ := by
    rw [← hw₂, edgeDest_def]
    exact (targetPart_exchangeDest_eq_aux hT hpT hqT hpq hTY hadm₂).1
  have ht : t₁ = t₂ := ht₁_eq.symm.trans ht₂_eq
  rw [isAdmissibleExchange_def] at hadm₁ hadm₂
  have ht₁_pr : t₁.Prime :=
    hadm₁.2.2.2.2.2.2.2.1.elim (fun h ↦ h ▸ hT p hpT) (fun h ↦ h ▸ hT q hqT)
  have hℓ₁_pr : ℓ₁.Prime := hadm₁.2.2.2.2.2.2.2.2.1
  have hd_eq : exchangeCofactor T (ewSeq i₁) r₁ = exchangeCofactor T (ewSeq i₂) r₂ := by
    have hdest : exchangeDest t₁ (exchangeCofactor T (ewSeq i₁) r₁) ℓ₁ =
        exchangeDest t₂ (exchangeCofactor T (ewSeq i₂) r₂) ℓ₂ := by
      simpa [edgeDest_def] using hw₁.trans hw₂.symm
    rw [exchangeDest_def, exchangeDest_def, ← ht, ← hℓ] at hdest
    exact Nat.mul_left_cancel ht₁_pr.pos (Nat.mul_right_cancel hℓ₁_pr.pos hdest)
  have hf_eq : ewSeq i₁ = ewSeq i₂ := by
    have hf₁' := ewSeq_eq_targetPart_mul_exchangeCofactor_mul hT hTY hadm₁.1
      hadm₁.2.2.2.1 hadm₁.2.2.2.2.1 hadm₁.2.2.2.2.2.1
    have hf₂' := ewSeq_eq_targetPart_mul_exchangeCofactor_mul hT hTY hadm₂.1
      hadm₂.2.2.2.1 hadm₂.2.2.2.2.1 hadm₂.2.2.2.2.2.1
    rw [hf₁', hf₂', hc, hd_eq, hr]
  have hi1_3 : 3 ≤ i₁ := hadm₁.1
  have hi2_3 : 3 ≤ i₂ := hadm₂.1
  have hi : i₁ = i₂ :=
    ewSeq_injective (show 1 ≤ i₁ by omega) (show 1 ≤ i₂ by omega) hf_eq
  simp [hi, hr, ht, hℓ]

/-- Reversal of the exchange interval `(3 c r / (4 t), c r / t)` into the incoming interval
`(t ℓ / c, 4 t ℓ / (3 c))` for `r`. -/
theorem exchange_interval_iff_reverse {c t r ℓ : ℝ} (hc : 0 < c) (ht : 0 < t) :
    (3 * c * r / (4 * t) < ℓ ∧ ℓ < c * r / t) ↔
      (t * ℓ / c < r ∧ r < 4 * t * ℓ / (3 * c)) := by
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · rw [div_lt_iff₀ hc]
      have h1 := (lt_div_iff₀ ht).mp hhi
      linarith
    · rw [lt_div_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ (by positivity)).mp hlo
      linarith
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]
      have h1 := (lt_div_iff₀ (by positivity)).mp hhi
      linarith
    · rw [lt_div_iff₀ ht]
      have h1 := (div_lt_iff₀ hc).mp hlo
      linarith

/-- Enlarged incoming sum upper bound `(ES)` at any destination `w`. -/
theorem incomingWeight_le_triple_sum {T : Finset ℕ} {p q n₀ m N : ℕ}
    (hT : ∀ s ∈ T, s.Prime) (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p < q)
    (hTY : ∀ s ∈ T, (s : ℝ) ≤ cutoffY ((p : ℝ) * (ewSeq N : ℝ)))
    (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1)
    (hstart : StartsTCoveredEpisode T (m + 1)) (w : ℕ) :
    let X := (p : ℝ) * (ewSeq N : ℝ)
    let Y := cutoffY X
    let K := cutoffK X
    incomingWeight T p q m N w ≤
      (1 / (kappa Y w : ℝ)) *
        ∑ ℓ ∈ (primeSupport w).filter (fun (ℓ : ℕ) ↦ Y < (ℓ : ℝ)),
          ∑ c ∈ (Finset.Icc 1 ⌊K⌋₊).filter (fun c ↦ 1 ≤ c ∧ c.primeFactors = T),
            ∑ r ∈ (Finset.Icc 1 ⌊4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ))⌋₊).filter
                (fun (r : ℕ) ↦ r.Prime ∧
                  (targetPart T w : ℝ) * (ℓ : ℝ) / (c : ℝ) < (r : ℝ) ∧
                  (r : ℝ) < 4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ))),
              Real.log (r : ℝ) / ((c : ℝ) * (r : ℝ)) := by
  classical
  set X := (p : ℝ) * (ewSeq N : ℝ)
  set Y := cutoffY X
  set K := cutoffK X
  set S_in := (exchangeEdges T p q m N).filter (fun e ↦ edgeDest T e = w)
  let code : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun e ↦ (e.2.2.2, targetPart T (ewSeq e.1), e.2.1)
  let L_set : Finset ℕ := (primeSupport w).filter (fun (ℓ : ℕ) ↦ Y < (ℓ : ℝ))
  let C_set : Finset ℕ := (Finset.Icc 1 ⌊K⌋₊).filter (fun c ↦ 1 ≤ c ∧ c.primeFactors = T)
  let R_set : ℕ → ℕ → Finset ℕ := fun ℓ c ↦
    (Finset.Icc 1 ⌊4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ))⌋₊).filter
      (fun (r : ℕ) ↦ r.Prime ∧
        (targetPart T w : ℝ) * (ℓ : ℝ) / (c : ℝ) < (r : ℝ) ∧
        (r : ℝ) < 4 * (targetPart T w : ℝ) * (ℓ : ℝ) / (3 * (c : ℝ)))
  let Box : Finset (ℕ × ℕ × ℕ) :=
    L_set.biUnion fun ℓ ↦ C_set.biUnion fun c ↦ (R_set ℓ c).image fun r ↦ (ℓ, c, r)
  have hsum_box :
      ∑ x ∈ Box, (Real.log (x.2.2 : ℝ) / ((x.2.1 : ℝ) * (x.2.2 : ℝ))) =
        ∑ ℓ ∈ L_set, ∑ c ∈ C_set, ∑ r ∈ R_set ℓ c,
          Real.log (r : ℝ) / ((c : ℝ) * (r : ℝ)) := by
    dsimp only [Box]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_image]
        intro r₁ _ r₂ _ heq
        exact congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.2) heq
      · intro c₁ _ c₂ _ hcne
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        rcases Finset.mem_image.mp hx₁ with ⟨r₁, _, heq1⟩
        rcases Finset.mem_image.mp hx₂ with ⟨r₂, _, heq2⟩
        exact hcne (congrArg (fun y : ℕ × ℕ × ℕ ↦ y.2.1) (heq1.trans heq2.symm))
    · intro ℓ₁ _ ℓ₂ _ hℓne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rcases Finset.mem_biUnion.mp hx₁ with ⟨c₁, _, hc₁⟩
      rcases Finset.mem_biUnion.mp hx₂ with ⟨c₂, _, hc₂⟩
      rcases Finset.mem_image.mp hc₁ with ⟨r₁, _, heq1⟩
      rcases Finset.mem_image.mp hc₂ with ⟨r₂, _, heq2⟩
      exact hℓne (congrArg Prod.fst (heq1.trans heq2.symm))
  have h_nn_box : ∀ x : ℕ × ℕ × ℕ, 0 ≤ Real.log (x.2.2 : ℝ) / ((x.2.1 : ℝ) * (x.2.2 : ℝ)) := by
    intro ⟨_, c, r⟩
    have hlog : 0 ≤ Real.log (r : ℝ) := by
      rcases r with _ | _ | k
      · simp
      · simp
      · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))
    positivity
  rcases S_in.eq_empty_or_nonempty with h_empty | h_ne
  · rw [incomingWeight_def]
    change ∑ e ∈ S_in, exchangeEdgeWeight T Y (ewSeq e.1) e.2.1 ≤ _
    rw [h_empty, Finset.sum_empty]
    change _ ≤ (1 / (kappa Y w : ℝ)) *
      ∑ ℓ ∈ L_set, ∑ c ∈ C_set, ∑ r ∈ R_set ℓ c, Real.log (r : ℝ) / ((c : ℝ) * (r : ℝ))
    rw [← hsum_box]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ h_nn_box x)
  · obtain ⟨e₀, he₀⟩ := h_ne
    have he₀_filt := Finset.mem_filter.mp he₀
    rcases e₀ with ⟨i₀, r₀, t₀, ℓ₀⟩
    obtain ⟨hi₀_mem, hadm₀⟩ := (mem_exchangeEdges_iff T p q m N i₀ r₀ t₀ ℓ₀).mp he₀_filt.1
    have hmi₀ : m < i₀ := (mem_goodSourceIndices_iff.mp hi₀_mem).1
    have hres₀ := exchange_admissible_of_episode hT hpT hqT hpq hTY hcut hm hstart hmi₀ hadm₀
    have hk_w : kappa Y w = kappa Y (ewSeq i₀) := by
      rw [← he₀_filt.2, edgeDest_def]
      exact hres₀.2.2.2.2.2.2
    have hkw_ge4 : 4 ≤ kappa Y w := by
      rw [hk_w]
      exact (isAdmissibleExchange_def T p q Y K i₀ r₀ t₀ ℓ₀).mp hadm₀ |>.2.2.1.2.2
    have hkw_pos : (0 : ℝ) < (kappa Y w : ℝ) := by exact_mod_cast (by omega : 0 < kappa Y w)
    have hmaps : ∀ e ∈ S_in, code e ∈ Box := by
      rintro ⟨i, r, t, ℓ⟩ he
      have he_filt := Finset.mem_filter.mp he
      obtain ⟨hi_mem, hadm⟩ := (mem_exchangeEdges_iff T p q m N i r t ℓ).mp he_filt.1
      have hmi : m < i := (mem_goodSourceIndices_iff.mp hi_mem).1
      have hres := exchange_admissible_of_episode hT hpT hqT hpq hTY hcut hm hstart hmi hadm
      have hℓY := (lt_inserted_of_isAdmissibleExchange hT hpT hqT hpq hadm).1
      have hadm' := (isAdmissibleExchange_def T p q Y K i r t ℓ).mp hadm
      have hdest : exchangeDest t (exchangeCofactor T (ewSeq i) r) ℓ = w := by
        simpa [edgeDest_def] using he_filt.2
      have hℓ_mem_w : ℓ ∈ L_set := by
        refine Finset.mem_filter.mpr ⟨?_, hℓY⟩
        have hw2 : 2 ≤ w := two_le_of_isTProper (hdest ▸ hres.2.1)
        have hw0 : w ≠ 0 := by omega
        refine mem_primeSupport_of_ne_zero hw0 |>.mpr ⟨hadm'.2.2.2.2.2.2.2.2.1, ?_⟩
        rw [← hdest, exchangeDest_def]
        exact dvd_mul_left ℓ _
      have hc_mem : targetPart T (ewSeq i) ∈ C_set := by
        have hc_ftp := targetPart_mem_fullTargetParts hT hadm'.2.1
        have hc_le_K : targetPart T (ewSeq i) ≤ ⌊K⌋₊ := Nat.le_floor hadm'.2.2.1.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc_ftp.1, hc_le_K⟩, hc_ftp⟩
      have ht_eq : targetPart T w = t := by rw [← hdest]; exact hres.1
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr
        (hadm'.2.2.2.2.2.2.2.1.elim (fun h ↦ h ▸ (hT p hpT).pos) (fun h ↦ h ▸ (hT q hqT).pos))
      have hrev := (exchange_interval_iff_reverse
        (Nat.cast_pos.mpr (targetPart_pos T (ewSeq i))) ht_pos).mp
        ⟨hadm'.2.2.2.2.2.2.2.2.2.1, hadm'.2.2.2.2.2.2.2.2.2.2.1⟩
      rw [← ht_eq] at hrev
      have hr_mem : r ∈ R_set ℓ (targetPart T (ewSeq i)) :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hadm'.2.2.2.1.one_le, Nat.le_floor hrev.2.le⟩,
            hadm'.2.2.2.1, hrev.1, hrev.2⟩
      dsimp only [Box, code]
      exact Finset.mem_biUnion.mpr ⟨ℓ, hℓ_mem_w, Finset.mem_biUnion.mpr
        ⟨targetPart T (ewSeq i), hc_mem, Finset.mem_image.mpr ⟨r, hr_mem, rfl⟩⟩⟩
    have h_wt_eq : ∀ e ∈ S_in,
        exchangeEdgeWeight T Y (ewSeq e.1) e.2.1 =
          (1 / (kappa Y w : ℝ)) *
            (Real.log ((code e).2.2 : ℝ) / (((code e).2.1 : ℝ) * ((code e).2.2 : ℝ))) := by
      rintro ⟨i, r, t, ℓ⟩ he
      have he_filt := Finset.mem_filter.mp he
      obtain ⟨hi_mem, hadm⟩ := (mem_exchangeEdges_iff T p q m N i r t ℓ).mp he_filt.1
      have hmi : m < i := (mem_goodSourceIndices_iff.mp hi_mem).1
      have hres := exchange_admissible_of_episode hT hpT hqT hpq hTY hcut hm hstart hmi hadm
      have hk_eq : kappa Y (ewSeq i) = kappa Y w := by
        rw [← he_filt.2, edgeDest_def]
        exact hres.2.2.2.2.2.2.symm
      rw [exchangeEdgeWeight_def, hk_eq]
      dsimp only [code]
      ring
    rw [incomingWeight_def]
    change ∑ e ∈ S_in, exchangeEdgeWeight T Y (ewSeq e.1) e.2.1 ≤
      (1 / (kappa Y w : ℝ)) *
        ∑ ℓ ∈ L_set, ∑ c ∈ C_set, ∑ r ∈ R_set ℓ c, Real.log (r : ℝ) / ((c : ℝ) * (r : ℝ))
    rw [Finset.sum_congr rfl h_wt_eq, ← Finset.mul_sum, ← hsum_box]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_image (f := fun x : ℕ × ℕ × ℕ ↦
        Real.log (x.2.2 : ℝ) / ((x.2.1 : ℝ) * (x.2.2 : ℝ)))
      (injOn_edgeCoding_of_edgeDest_eq hT hpT hqT hpq hTY w)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
      (fun x _ _ ↦ h_nn_box x)

end WeightedExchangeMultigraph

end Papers.arxiv_2609_18054
