module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Williamson, "Secret Sharing at
   the Shannon Ceiling", arXiv:2608.17047, https://arxiv.org/abs/2608.17047. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17047.Certificate
public import Cslib.Probability.PMF
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity, Asymptotic, Alphabet-Size, and Bit-Length Consequences

This module formalizes Section 7 (Corollary 2 `cor:complexity`, alphabet-size bounds
`(eq:alphabet-total)`–`(eq:alphabet-max)`, and binary bit-length bounds), the abstract's
`Fin n` formulation for all multiples `n ≥ 9` of `3`, the direct corollary for
`Cslib.Crypto.Protocols.SecretSharing.AccessScheme`, and concrete non-vacuity witnesses
for Christopher Williamson, *Secret Sharing at the Shannon Ceiling* (`arXiv:2608.17047`).

## Main results

* `Papers.arxiv_2608_17047.helper_shareEntropy_ge`: `H(h_s) ≥ H(S)` for every helper `h_s`.
* `Papers.arxiv_2608_17047.total_share_entropy_sum_ge`,
  `Papers.arxiv_2608_17047.exists_shareEntropy_ge`: per-scheme total and maximum share
  entropy lower bounds `(k(k+2)) H(S)` and `((k+1)/2) H(S)`.
* `Papers.arxiv_2608_17047.totalComplexity_matchingSelector_ge`,
  `Papers.arxiv_2608_17047.maxComplexity_matchingSelector_ge`: **Corollary 2**
  (`cor:complexity`), `τ(Γ_k) ≥ k(k+2) = n²/9 + 2n/3` and `σ(Γ_k) ≥ (k+1)/2 = n/6 + 1/2`.
* `Papers.arxiv_2608_17047.totalComplexity_isBigO`,
  `Papers.arxiv_2608_17047.maxComplexity_isBigO`: `τ(Γ_k) = Ω(n²)` and `σ(Γ_k) = Ω(n)`.
* `Papers.arxiv_2608_17047.exists_accessStructure_fin_shannon_ceiling`: explicit `Fin n`
  access structure for every `n ≥ 9` divisible by `3`.
* `Papers.arxiv_2608_17047.alphabet_total_ratio_ge`,
  `Papers.arxiv_2608_17047.alphabet_max_ratio_ge`: alphabet-size lower bounds
  `(eq:alphabet-total)` and `(eq:alphabet-max)`.
* `Papers.arxiv_2608_17047.bitlength_total_ge`,
  `Papers.arxiv_2608_17047.bitlength_max_ge`,
  `Papers.arxiv_2608_17047.binary_total_length_ge`,
  `Papers.arxiv_2608_17047.binary_max_length_ge`: bit-length analogues.
* `Papers.arxiv_2608_17047.accessScheme_matchingSelector_bounds`: direct corollary for
  `Cslib.Crypto.Protocols.SecretSharing.AccessScheme`.
* `Papers.arxiv_2608_17047.matchingSelector_nonvacuous`: concrete intended-domain
  non-vacuity witness for every `k ≥ 3`.
-/

public section

namespace Papers.arxiv_2608_17047

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability.PMF
open Asymptotics Filter

section PerSchemeBounds

variable {k : ℕ} {Secret : Type*} {Share : Participant k → Type*}
variable [Finite Secret] [∀ a, Finite (Share a)]

/-- The all-`X` coalition `X = X_{0:k-1}` is unauthorized because it contains no helper. -/
theorem not_authorized_setXAll (k : ℕ) : ¬ (matchingSelectorAccess k).authorized (setXAll k) := by
  rw [matchingSelectorAccess_authorized_iff]
  rintro ⟨s, hs, _⟩
  exact h_notMem_xRange s hs

/-- Adjoining any helper `h_s` to `X` produces an authorized coalition in `Γ_k`. -/
theorem authorized_insert_h_setXAll [NeZero k] (s : ZMod k) :
    (matchingSelectorAccess k).authorized (insert (Participant.h s) (setXAll k)) := by
  rw [matchingSelectorAccess_authorized_iff]
  exact ⟨s, Finset.mem_insert_self _ _,
    fun i ↦ Or.inr (Finset.mem_insert_of_mem (X_mem_setXAll (i + s)))⟩

/-- Every helper share satisfies `H(h_s) ≥ H(S)` (proof of Corollary 2). -/
theorem helper_shareEntropy_ge [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) (s : ZMod k) :
    sch.secretEntropy ≤ sch.shareEntropy (.h s) :=
  sch.dealer_shareEntropy_ge (not_authorized_setXAll k) (authorized_insert_h_setXAll s)

/-- Total share entropy lower bound for any perfect scheme realizing `Γ_k` (`k ≥ 3`):
`∑_{a ∈ P_k} H(a) ≥ k (k + 2) H(S)`. -/
theorem total_share_entropy_sum_ge (hk : 3 ≤ k) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) :
    (k : ℝ) * ((k : ℝ) + 2) * sch.secretEntropy ≤ ∑ a : Participant k, sch.shareEntropy a := by
  rw [Participant.sum_eq]
  have hXY := charged_share_entropy_sum_ge hk sch
  have hh : (k : ℝ) * sch.secretEntropy ≤ ∑ s : ZMod k, sch.shareEntropy (.h s) := by
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (ZMod k))) ↦
      helper_shareEntropy_ge sch s
    simpa only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] using hsum
  linarith

/-- Normalized total share entropy lower bound: `τ(Π) ≥ k (k + 2)`. -/
theorem normalizedTotalEntropy_ge (hk : 3 ≤ k) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) :
    (k : ℝ) * ((k : ℝ) + 2) ≤ sch.normalizedTotalEntropy :=
  (sch.le_normalizedTotalEntropy_iff _).mpr (total_share_entropy_sum_ge hk sch)

/-- Maximum share entropy lower bound (existential form): some participant has
`H(Z_a) ≥ ((k + 1) / 2) H(S)`. -/
theorem exists_shareEntropy_ge (hk : 3 ≤ k) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) :
    ∃ a : Participant k, ((k : ℝ) + 1) / 2 * sch.secretEntropy ≤ sch.shareEntropy a := by
  by_contra h
  push Not at h
  have hX (i : ZMod k) : sch.shareEntropy (.X i) < ((k : ℝ) + 1) / 2 * sch.secretEntropy :=
    h (.X i)
  have hY (i : ZMod k) : sch.shareEntropy (.Y i) < ((k : ℝ) + 1) / 2 * sch.secretEntropy :=
    h (.Y i)
  have hsum :
      ∑ i : ZMod k, (sch.shareEntropy (.X i) + sch.shareEntropy (.Y i)) <
        ∑ _i : ZMod k, (((k : ℝ) + 1) * sch.secretEntropy) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    linarith [hX i, hY i]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  have hge := charged_share_entropy_sum_ge hk sch
  linarith

/-- Normalized maximum share entropy lower bound: `σ(Π) ≥ (k + 1) / 2`. -/
theorem normalizedMaxEntropy_ge (hk : 3 ≤ k) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) :
    ((k : ℝ) + 1) / 2 ≤ sch.normalizedMaxEntropy := by
  rw [sch.le_normalizedMaxEntropy_iff]
  obtain ⟨a, ha⟩ := exists_shareEntropy_ge hk sch
  exact ha.trans (Finset.le_sup' (f := fun b : Participant k ↦ sch.shareEntropy b)
    (Finset.mem_univ a))

end PerSchemeBounds

section CorollaryComplexity

universe u v

/-- **Corollary 2** (`cor:complexity`, total share complexity): for `k ≥ 3`,
`τ(Γ_k) ≥ k (k + 2)`. -/
theorem totalComplexity_matchingSelector_ge {k : ℕ} (hk : 3 ≤ k) [NeZero k] :
    (k : ℝ) * ((k : ℝ) + 2) ≤ totalComplexity.{u, v} (matchingSelectorAccess k) :=
  le_totalComplexity (matchingSelectorAccess k) (not_authorized_empty k) fun _ _ _ _ sch ↦
    normalizedTotalEntropy_ge hk sch

/-- **Corollary 2** (`cor:complexity`, in terms of `n = 3k`):
`τ(Γ_k) ≥ n² / 9 + 2n / 3`. -/
theorem totalComplexity_matchingSelector_ge_n {k : ℕ} (hk : 3 ≤ k) [NeZero k] :
    ((3 * k : ℕ) : ℝ) ^ 2 / 9 + 2 * ((3 * k : ℕ) : ℝ) / 3 ≤
      totalComplexity.{u, v} (matchingSelectorAccess k) := by
  have h := totalComplexity_matchingSelector_ge.{u, v} hk
  have heq : ((3 * k : ℕ) : ℝ) ^ 2 / 9 + 2 * ((3 * k : ℕ) : ℝ) / 3 =
      (k : ℝ) * ((k : ℝ) + 2) := by
    push_cast; ring
  rwa [heq]

/-- **Corollary 2** (`cor:complexity`, maximum share complexity): for `k ≥ 3`,
`σ(Γ_k) ≥ (k + 1) / 2`. -/
theorem maxComplexity_matchingSelector_ge {k : ℕ} (hk : 3 ≤ k) [NeZero k] :
    ((k : ℝ) + 1) / 2 ≤ maxComplexity.{u, v} (matchingSelectorAccess k) :=
  le_maxComplexity (matchingSelectorAccess k) (not_authorized_empty k) fun _ _ _ _ sch ↦
    normalizedMaxEntropy_ge hk sch

/-- **Corollary 2** (`cor:complexity`, in terms of `n = 3k`):
`σ(Γ_k) ≥ n / 6 + 1 / 2`. -/
theorem maxComplexity_matchingSelector_ge_n {k : ℕ} (hk : 3 ≤ k) [NeZero k] :
    ((3 * k : ℕ) : ℝ) / 6 + 1 / 2 ≤
      maxComplexity.{u, v} (matchingSelectorAccess k) := by
  have h := maxComplexity_matchingSelector_ge.{u, v} hk
  have heq : ((3 * k : ℕ) : ℝ) / 6 + 1 / 2 = ((k : ℝ) + 1) / 2 := by
    push_cast; ring
  rwa [heq]

/-- Asymptotic total share complexity from Corollary 2 (`cor:complexity`):
`τ(Γ_k) = Ω(n²)` where `n = 3(k + 3)`. -/
theorem totalComplexity_isBigO :
    (fun k : ℕ ↦ ((3 * (k + 3) : ℕ) : ℝ) ^ 2) =O[atTop]
      (fun k : ℕ ↦ totalComplexity.{u, v} (matchingSelectorAccess (k + 3))) := by
  refine IsBigO.of_bound 9 (Eventually.of_forall fun k ↦ ?_)
  have hge := totalComplexity_matchingSelector_ge_n.{u, v} (k := k + 3) (by omega)
  have hnn : (0 : ℝ) ≤ ((3 * (k + 3) : ℕ) : ℝ) ^ 2 := by positivity
  have hpos : (0 : ℝ) ≤ totalComplexity.{u, v} (matchingSelectorAccess (k + 3)) := by
    have h0 : (0 : ℝ) ≤ ((3 * (k + 3) : ℕ) : ℝ) ^ 2 / 9 + 2 * ((3 * (k + 3) : ℕ) : ℝ) / 3 := by
      positivity
    linarith [h0, hge]
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hpos]
  have hlin : (0 : ℝ) ≤ ((3 * (k + 3) : ℕ) : ℝ) := by positivity
  linarith [hge, hlin]

/-- Asymptotic maximum share complexity from Corollary 2 (`cor:complexity`):
`σ(Γ_k) = Ω(n)` where `n = 3(k + 3)`. -/
theorem maxComplexity_isBigO :
    (fun k : ℕ ↦ ((3 * (k + 3) : ℕ) : ℝ)) =O[atTop]
      (fun k : ℕ ↦ maxComplexity.{u, v} (matchingSelectorAccess (k + 3))) := by
  refine IsBigO.of_bound 6 (Eventually.of_forall fun k ↦ ?_)
  have hge := maxComplexity_matchingSelector_ge_n.{u, v} (k := k + 3) (by omega)
  have hnn : (0 : ℝ) ≤ ((3 * (k + 3) : ℕ) : ℝ) := by positivity
  have hpos : (0 : ℝ) ≤ maxComplexity.{u, v} (matchingSelectorAccess (k + 3)) := by
    linarith [hge, hnn]
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hpos]
  linarith [hge]

end CorollaryComplexity

section AbstractFinForm

/-- **Abstract headline theorem on `Fin n`**: for every `n ≥ 9` that is a multiple of `3`, there
is an explicit nontrivial access structure `Γ` on `Fin n` such that every perfect secret-sharing
scheme realizing `Γ` satisfies `∑_{a : Fin n} H(Z_a) ≥ (n² / 9 + 2n / 3) H(S)` and
`∃ a : Fin n, H(Z_a) ≥ (n / 6 + 1 / 2) H(S)`. -/
theorem exists_accessStructure_fin_shannon_ceiling (n : ℕ) (hn : 9 ≤ n) (hdiv : 3 ∣ n) :
    ∃ Γ : AccessStructure (Fin n),
      ¬ Γ.authorized ∅ ∧
      ∀ {Secret : Type*} {Share : Fin n → Type*} [Finite Secret] [∀ a, Finite (Share a)]
        (sch : PerfectScheme Γ Secret Share),
        (((n : ℝ) ^ 2 / 9 + 2 * (n : ℝ) / 3) * sch.secretEntropy ≤
          ∑ a : Fin n, sch.shareEntropy a) ∧
        (∃ a : Fin n, ((n : ℝ) / 6 + 1 / 2) * sch.secretEntropy ≤ sch.shareEntropy a) := by
  obtain ⟨k, rfl⟩ := hdiv
  have hk : 3 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  let e : Participant k ≃ Fin (3 * k) := Participant.equivFin k
  let Γ : AccessStructure (Fin (3 * k)) :=
    { authorized := fun A ↦ (matchingSelectorAccess k).authorized (A.map e.symm.toEmbedding)
      mono := fun _ _ hAB hA ↦
        (matchingSelectorAccess k).mono (Finset.map_subset_map.mpr hAB) hA }
  have hacc :
      ({ authorized := fun A ↦ Γ.authorized (A.map e.toEmbedding)
         mono := fun _ _ hAB hA ↦ Γ.mono (Finset.map_subset_map.mpr hAB) hA } :
          AccessStructure (Participant k)) =
        matchingSelectorAccess k := by
    ext A
    have hmap : (A.map e.toEmbedding).map e.symm.toEmbedding = A := by
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        simpa only [Equiv.symm_apply_apply] using hy
      · intro hx
        exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
    simp only [Γ, hmap]
  refine ⟨Γ, by simpa only [Γ, Finset.map_empty] using not_authorized_empty k, ?_⟩
  intro Secret Share _ _ sch
  let sch' : PerfectScheme (matchingSelectorAccess k) Secret (fun p ↦ Share (e p)) :=
    (sch.relabelParty e).castAccess hacc
  have hS : sch'.secretEntropy = sch.secretEntropy := by
    rw [PerfectScheme.secretEntropy_castAccess, PerfectScheme.secretEntropy_relabelParty]
  have hZ (p : Participant k) : sch'.shareEntropy p = sch.shareEntropy (e p) := by
    rw [PerfectScheme.shareEntropy_castAccess, PerfectScheme.shareEntropy_relabelParty]
  constructor
  · have htot := total_share_entropy_sum_ge hk sch'
    rw [hS] at htot
    have hsum : ∑ p : Participant k, sch'.shareEntropy p = ∑ a : Fin (3 * k), sch.shareEntropy a :=
      Fintype.sum_equiv e (fun p ↦ sch'.shareEntropy p) (fun a ↦ sch.shareEntropy a) hZ
    rw [hsum] at htot
    have heq : ((3 * k : ℕ) : ℝ) ^ 2 / 9 + 2 * ((3 * k : ℕ) : ℝ) / 3 =
        (k : ℝ) * ((k : ℝ) + 2) := by
      push_cast; ring
    rwa [heq]
  · obtain ⟨p, hp⟩ := exists_shareEntropy_ge hk sch'
    rw [hS, hZ p] at hp
    refine ⟨e p, ?_⟩
    have heq : ((3 * k : ℕ) : ℝ) / 6 + 1 / 2 = ((k : ℝ) + 1) / 2 := by
      push_cast; ring
    rwa [heq]

end AbstractFinForm

section AlphabetAndBitLengthBounds

variable {k : ℕ} {Secret : Type*} {Share : Participant k → Type*}
variable [Fintype Secret] [Nontrivial Secret] [∀ a, Fintype (Share a)]

/-- **Alphabet-size total bound** `(eq:alphabet-total)`: if the secret is uniform on a finite
nontrivial alphabet `Secret` and participant `a`'s share lies in a finite alphabet `Share a`, then
`(∑_{a ∈ P_k} log₂ |Share a|) / log₂ |Secret| ≥ k (k + 2)`. -/
theorem alphabet_total_ratio_ge (hk : 3 ≤ k) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (hunif : sch.joint.map Prod.fst = uniformOfFintype Secret) :
    (k : ℝ) * ((k : ℝ) + 2) ≤
      (∑ a : Participant k, Real.logb 2 (Fintype.card (Share a))) /
        Real.logb 2 (Fintype.card Secret) := by
  have hS := sch.secretEntropy_eq_logb_card hunif
  calc (k : ℝ) * ((k : ℝ) + 2)
    _ ≤ sch.normalizedTotalEntropy := normalizedTotalEntropy_ge hk sch
    _ ≤ (∑ a : Participant k, Real.logb 2 (Fintype.card (Share a))) / sch.secretEntropy :=
      sch.normalizedTotalEntropy_le_div _ fun a ↦ sch.shareEntropy_le_logb_card a
    _ = (∑ a : Participant k, Real.logb 2 (Fintype.card (Share a))) /
          Real.logb 2 (Fintype.card Secret) := by rw [hS]

/-- **Alphabet-size maximum bound** `(eq:alphabet-max)`: if the secret is uniform on a finite
nontrivial alphabet `Secret` and participant `a`'s share lies in a finite alphabet `Share a`, then
`(max_{a ∈ P_k} log₂ |Share a|) / log₂ |Secret| ≥ (k + 1) / 2`. -/
theorem alphabet_max_ratio_ge (hk : 3 ≤ k) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (hunif : sch.joint.map Prod.fst = uniformOfFintype Secret) :
    ((k : ℝ) + 1) / 2 ≤
      (Finset.univ.sup' Finset.univ_nonempty fun a : Participant k ↦
        Real.logb 2 (Fintype.card (Share a))) /
        Real.logb 2 (Fintype.card Secret) := by
  have hS := sch.secretEntropy_eq_logb_card hunif
  calc ((k : ℝ) + 1) / 2
    _ ≤ sch.normalizedMaxEntropy := normalizedMaxEntropy_ge hk sch
    _ ≤ (Finset.univ.sup' Finset.univ_nonempty fun a : Participant k ↦
          Real.logb 2 (Fintype.card (Share a))) / sch.secretEntropy :=
      sch.normalizedMaxEntropy_le_div _ fun a ↦ sch.shareEntropy_le_logb_card a
    _ = (Finset.univ.sup' Finset.univ_nonempty fun a : Participant k ↦
          Real.logb 2 (Fintype.card (Share a))) /
          Real.logb 2 (Fintype.card Secret) := by rw [hS]

/-- **Bit-length total bound** (Section 7): if `|Secret| = 2^m` (`m ≥ 1`) with uniform secret
and `ℓ_a = ⌈log₂ |Share a|⌉`, then `∑_{a ∈ P_k} ℓ_a ≥ k (k + 2) m`. -/
theorem bitlength_total_ge (hk : 3 ≤ k) [NeZero k] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card Secret = 2 ^ m)
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (hunif : sch.joint.map Prod.fst = uniformOfFintype Secret) :
    k * (k + 2) * m ≤
      ∑ a : Participant k, Nat.ceil (Real.logb 2 (Fintype.card (Share a))) := by
  have hlog : Real.logb 2 (Fintype.card Secret) = (m : ℝ) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hrat := alphabet_total_ratio_ge hk sch hunif
  rw [hlog] at hrat
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hreal : (k : ℝ) * ((k : ℝ) + 2) * (m : ℝ) ≤
      ∑ a : Participant k, Real.logb 2 (Fintype.card (Share a)) :=
    (le_div_iff₀ hm_pos).mp hrat
  have hceil :
      (∑ a : Participant k, Real.logb 2 (Fintype.card (Share a))) ≤
        ((∑ a : Participant k, Nat.ceil (Real.logb 2 (Fintype.card (Share a))) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun a _ ↦ Nat.le_ceil _
  have hle : ((k * (k + 2) * m : ℕ) : ℝ) ≤
      ((∑ a : Participant k, Nat.ceil (Real.logb 2 (Fintype.card (Share a))) : ℕ) : ℝ) := by
    have hcast : ((k * (k + 2) * m : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 2) * (m : ℝ) := by
      push_cast; ring
    linarith
  exact_mod_cast hle

/-- **Bit-length maximum bound** (Section 7): if `|Secret| = 2^m` (`m ≥ 1`) with uniform secret
and `ℓ_a = ⌈log₂ |Share a|⌉`, then `max_{a ∈ P_k} ℓ_a ≥ ((k + 1) / 2) m`. -/
theorem bitlength_max_ge (hk : 3 ≤ k) [NeZero k] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card Secret = 2 ^ m)
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (hunif : sch.joint.map Prod.fst = uniformOfFintype Secret) :
    ((k : ℝ) + 1) / 2 * (m : ℝ) ≤
      ((Finset.univ.sup' Finset.univ_nonempty fun a : Participant k ↦
        Nat.ceil (Real.logb 2 (Fintype.card (Share a))) : ℕ) : ℝ) := by
  have hlog : Real.logb 2 (Fintype.card Secret) = (m : ℝ) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hrat := alphabet_max_ratio_ge hk sch hunif
  rw [hlog] at hrat
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hreal : ((k : ℝ) + 1) / 2 * (m : ℝ) ≤
      Finset.univ.sup' Finset.univ_nonempty fun a : Participant k ↦
        Real.logb 2 (Fintype.card (Share a)) :=
    (le_div_iff₀ hm_pos).mp hrat
  refine hreal.trans (Finset.sup'_le _ _ fun a _ ↦ ?_)
  exact (Nat.le_ceil _).trans (by
    exact_mod_cast Finset.le_sup'
      (f := fun b : Participant k ↦ Nat.ceil (Real.logb 2 (Fintype.card (Share b))))
      (Finset.mem_univ a))

end AlphabetAndBitLengthBounds

section BinaryStrings

/-- Fixed-length binary-string total bit-length lower bound (Section 7): for a uniform `m`-bit
secret (`m ≥ 1`) and `ℓ_a`-bit shares, `∑_{a ∈ P_k} ℓ_a ≥ k (k + 2) m`. -/
theorem binary_total_length_ge {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) [NeZero k]
    {ℓ : Participant k → ℕ}
    (sch : PerfectScheme (matchingSelectorAccess k) (Fin m → Bool) (fun a ↦ Fin (ℓ a) → Bool))
    (hunif : sch.joint.map Prod.fst = uniformOfFintype (Fin m → Bool)) :
    k * (k + 2) * m ≤ ∑ a : Participant k, ℓ a := by
  have : Nontrivial (Fin m → Bool) := by
    refine ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ ?_⟩⟩
    have h0 := congrFun h ⟨0, by omega⟩
    cases h0
  have hcardS : Fintype.card (Fin m → Bool) = 2 ^ m := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hceil (a : Participant k) :
      Nat.ceil (Real.logb 2 (Fintype.card (Fin (ℓ a) → Bool))) = ℓ a := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, Nat.ceil_natCast]
  simpa only [hceil] using bitlength_total_ge hk hm hcardS sch hunif

/-- Fixed-length binary-string maximum bit-length lower bound (Section 7): for a uniform `m`-bit
secret (`m ≥ 1`) and `ℓ_a`-bit shares, `max_{a ∈ P_k} ℓ_a ≥ ((k + 1) / 2) m`. -/
theorem binary_max_length_ge {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) [NeZero k]
    {ℓ : Participant k → ℕ}
    (sch : PerfectScheme (matchingSelectorAccess k) (Fin m → Bool) (fun a ↦ Fin (ℓ a) → Bool))
    (hunif : sch.joint.map Prod.fst = uniformOfFintype (Fin m → Bool)) :
    ((k : ℝ) + 1) / 2 * (m : ℝ) ≤
      ((Finset.univ.sup' Finset.univ_nonempty ℓ : ℕ) : ℝ) := by
  have : Nontrivial (Fin m → Bool) := by
    refine ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ ?_⟩⟩
    have h0 := congrFun h ⟨0, by omega⟩
    cases h0
  have hcardS : Fintype.card (Fin m → Bool) = 2 ^ m := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hceil (a : Participant k) :
      Nat.ceil (Real.logb 2 (Fintype.card (Fin (ℓ a) → Bool))) = ℓ a := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, Nat.ceil_natCast]
  simpa only [hceil] using bitlength_max_ge hk hm hcardS sch hunif

end BinaryStrings

section CslibAccessSchemeCorollaryAndWitness

/-- Direct bridge to `Cslib.Crypto.Protocols.SecretSharing.AccessScheme`: any `AccessScheme`
realizing `matchingSelectorAccess k` (`k ≥ 3`), under any allowed key source `K ∈ scheme.sources`
and any positive-entropy secret prior `secretDist`, satisfies the charged-share, total-share, and
maximum-share Shannon lower bounds. -/
theorem accessScheme_matchingSelector_bounds {k : ℕ} (hk : 3 ≤ k) [NeZero k]
    {Secret Key : Type*} {Share : Participant k → Type*}
    [Finite Secret] [∀ a, Finite (Share a)]
    (scheme : AccessScheme Secret Key (Participant k) Share)
    (hacc : scheme.access = matchingSelectorAccess k)
    {K : PMF Key} (hK : K ∈ scheme.sources)
    (secretDist : PMF Secret) (hpos : 0 < entropy secretDist) :
    let sch : PerfectScheme (matchingSelectorAccess k) Secret Share :=
      (PerfectScheme.ofAccessScheme scheme hK secretDist hpos).castAccess hacc
    ((k : ℝ) * ((k : ℝ) + 1) * sch.secretEntropy ≤
        ∑ i : ZMod k, (sch.shareEntropy (.X i) + sch.shareEntropy (.Y i))) ∧
      ((k : ℝ) * ((k : ℝ) + 2) ≤ sch.normalizedTotalEntropy) ∧
      (((k : ℝ) + 1) / 2 ≤ sch.normalizedMaxEntropy) := by
  intro sch
  exact ⟨charged_share_entropy_sum_ge hk sch,
    normalizedTotalEntropy_ge hk sch,
    normalizedMaxEntropy_ge hk sch⟩

/-- Joint intended-domain non-vacuity witness: for every `k ≥ 3`, `genericUniformAccessScheme`
over `ZMod 2` with a uniform 1-bit secret realizes `matchingSelectorAccess k` as a concrete
`PerfectScheme` with `H(S) = 1 > 0` satisfying Theorem 1 and Corollary 2. -/
theorem matchingSelector_nonvacuous (k : ℕ) (hk : 3 ≤ k) [NeZero k] :
    ∃ sch : PerfectScheme (matchingSelectorAccess k) (ZMod 2)
        (GenericShare (matchingSelectorAccess k) (ZMod 2)),
      sch.secretEntropy = 1 ∧
      (k : ℝ) * ((k : ℝ) + 2) ≤ ∑ a : Participant k, sch.shareEntropy a ∧
      ∃ a : Participant k, ((k : ℝ) + 1) / 2 ≤ sch.shareEntropy a := by
  let scheme := genericUniformAccessScheme (matchingSelectorAccess k) (ZMod 2)
    (not_authorized_empty k)
  have hK : uniformOfFintype (GenericKey (matchingSelectorAccess k) (ZMod 2)) ∈
      scheme.sources :=
    Set.mem_singleton _
  have hent : entropy (uniformOfFintype (ZMod 2)) = 1 := by
    rw [entropy_uniform, ZMod.card, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  have hpos : 0 < entropy (uniformOfFintype (ZMod 2)) := by rw [hent]; norm_num
  let sch : PerfectScheme (matchingSelectorAccess k) (ZMod 2)
      (GenericShare (matchingSelectorAccess k) (ZMod 2)) :=
    (PerfectScheme.ofAccessScheme scheme hK (uniformOfFintype (ZMod 2)) hpos).castAccess
      (genericUniformAccessScheme_access (matchingSelectorAccess k) (ZMod 2)
        (not_authorized_empty k))
  have hS : sch.secretEntropy = 1 := by
    rw [PerfectScheme.secretEntropy_castAccess, PerfectScheme.secretEntropy_ofAccessScheme, hent]
  have htot := total_share_entropy_sum_ge hk sch
  rw [hS, mul_one] at htot
  obtain ⟨a, ha⟩ := exists_shareEntropy_ge hk sch
  rw [hS, mul_one] at ha
  exact ⟨sch, hS, htot, a, ha⟩

end CslibAccessSchemeCorollaryAndWitness

end Papers.arxiv_2608_17047
