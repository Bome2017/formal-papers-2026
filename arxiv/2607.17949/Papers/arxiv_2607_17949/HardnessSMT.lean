module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Fernandez Abad, Sophie Klumper,
   Guido Schäfer, "Beyond Stability: Improved Efficiency Guarantees for $α$-Stable Matchings",
   arXiv:2607.17949, https://arxiv.org/abs/2607.17949. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
public import Papers.arxiv_2607_17949.SMT
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2607_17949.GadgetSMT

/-!
# `NP`-Completeness of `Min-Cost-SMT`

Unconditional proof under standard Lean axioms that `Min-Cost-SMT` is `NP`-complete (Manlove et al.
2002), used as the source problem for Theorem 2 (`thm:maxweight_NPhard`) in Section 5 of *Beyond
Stability: Improved Efficiency Guarantees for $\alpha$-Stable Matchings* (`arXiv:2607.17949`,
`main.tex:565-570`).

## Main results

* `polyTimeReducible_ExactThreeSAT_MinCostSMT`: `ExactThreeSAT ≤ₚ MinCostSMT`.
* `MinCostSMT_npHard`: `MinCostSMT` is `NP`-hard.
* `MinCostSMT_npComplete`: `MinCostSMT` is `NP`-complete.
-/

public section

namespace Papers.arxiv_2607_17949

open Cslib.Complexity Cslib.Logic.PL Finset Turing.MultiTapeTM

namespace ExactThreeSATToMinCostSMT

private theorem div_lt_of_lt_mul_left {a b c : ℕ} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (mul_comm b c ▸ h)

private theorem div_mul_add_mod (i L : ℕ) : i / L * L + i % L = i := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod i L

private theorem mul_right_add_div {x y L : ℕ} (hL : 0 < L) (hy : y < L) :
    (x * L + y) / L = x := by
  rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt hy, add_zero]

private theorem mul_right_add_mod {x y L : ℕ} (hy : y < L) :
    (x * L + y) % L = y := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]

private theorem rightTierEntry_of_var_lit {v m r k i : ℕ} {lits : List (ℕ × Bool)}
    (hr : r < v) (hk : k < 3 * m) (hlit : (lits.getD k (0, true)).1 = r) :
    rightTierEntry v m lits (r * (3 * m + 2) + k) i =
      if (lits.getD k (0, true)).2 = true then
        if i = r * (3 * m + 2) + k then 0
        else if i = v * (3 * m + 2) + k then 1
        else if i = r * (3 * m + 2) + prevSlot (3 * m + 2) k then 2
        else if v * (3 * m + 2) + 3 * m ≤ i then 3 else 4
      else
        if i = r * (3 * m + 2) + prevSlot (3 * m + 2) k then 0
        else if i = v * (3 * m + 2) + k then 1
        else if i = r * (3 * m + 2) + k then 2
        else if v * (3 * m + 2) + 3 * m ≤ i then 3 else 4 := by
  have hL0 : 0 < 3 * m + 2 := by omega
  have hkL : k < 3 * m + 2 := by omega
  have hjV : r * (3 * m + 2) + k < v * (3 * m + 2) := by
    have hmul : (r + 1) * (3 * m + 2) ≤ v * (3 * m + 2) := Nat.mul_le_mul_right _ hr
    nlinarith
  rw [rightTierEntry_of_var hjV]
  dsimp only
  rw [mul_right_add_div hL0 hkL, mul_right_add_mod hkL]
  simp only [hk, hlit, and_self, ↓reduceIte]

/-- Forward direction: a satisfying assignment `τ` for a well-formed 3-CNF gives a stable matching
of `buildInstance` with weight `≤ 2 * D + 8 * N₀`. -/
private theorem buildInstance_mem_of_sat {v m : ℕ} {lits : List (ℕ × Bool)}
    (hlits_var : ∀ k < 3 * m, (lits.getD k (0, true)).1 < v)
    (τ : ℕ → Bool)
    (hsat : ∀ c < m, ∃ s < 3, τ (lits.getD (3 * c + s) (0, true)).1 =
      (lits.getD (3 * c + s) (0, true)).2) :
    buildInstance v m lits ∈ MinCostSMT := by
  classical
  let L := 3 * m + 2
  let V := v * L
  let N₀ := V + 3 * m
  let D := 8 * N₀ + 1
  let N := N₀ + D
  have hL2 : 2 ≤ L := by omega
  have hL0 : 0 < L := by omega
  have hlen : (buildInstance v m lits).smt.leftTier.length = N :=
    buildInstance_leftTier_length v m lits
  let sStar : ℕ → ℕ := fun c => if h : c < m then (hsat c h).choose else 0
  have hsStar_lt : ∀ c < m, sStar c < 3 := fun c hc => by
    simp only [sStar, hc, ↓reduceDIte]
    exact (hsat c hc).choose_spec.1
  have hsStar_sat : ∀ c < m, τ (lits.getD (3 * c + sStar c) (0, true)).1 =
      (lits.getD (3 * c + sStar c) (0, true)).2 := fun c hc => by
    simp only [sStar, hc, ↓reduceDIte]
    exact (hsat c hc).choose_spec.2
  let clauseMap : ℕ → ℕ → ℕ := fun s0 s =>
    if s = s0 then 0 else if s = 0 then s0 else s
  have hclauseMap_lt : ∀ {s0 s}, s0 < 3 → s < 3 → clauseMap s0 s < 3 := by
    intro s0 s hs0 hs; dsimp only [clauseMap]; split_ifs <;> omega
  have hclauseMap_inv : ∀ {s0 s}, s0 < 3 → s < 3 → clauseMap s0 (clauseMap s0 s) = s := by
    intro s0 s hs0 hs; dsimp only [clauseMap]; split_ifs <;> omega
  let f : ℕ → ℕ := fun i =>
    if i < V then
      let r := i / L
      let k := i % L
      if τ r then r * L + k else r * L + nextSlot L k
    else if i < N₀ then
      let k := i - V
      V + 3 * (k / 3) + clauseMap (sStar (k / 3)) (k % 3)
    else i
  let g : ℕ → ℕ := fun j =>
    if j < V then
      let r := j / L
      let k := j % L
      if τ r then r * L + k else r * L + prevSlot L k
    else if j < N₀ then
      let k := j - V
      V + 3 * (k / 3) + clauseMap (sStar (k / 3)) (k % 3)
    else j
  have hf_lt : ∀ i < N, f i < N := by
    intro i hi
    dsimp only [f]
    split_ifs with h1 h2 h3
    · rw [div_mul_add_mod]; exact hi
    · have hr : i / L < v := div_lt_of_lt_mul_left h1
      have hns : nextSlot L (i % L) < L := nextSlot_lt hL0
      have hmul : (i / L + 1) * L ≤ v * L := Nat.mul_le_mul_right L hr
      have : i / L * L + nextSlot L (i % L) < V := by dsimp only [V]; nlinarith
      omega
    · have hc : (i - V) / 3 < m := by omega
      have hs : (i - V) % 3 < 3 := by omega
      have hcm := hclauseMap_lt (hsStar_lt _ hc) hs
      omega
    · exact hi
  have hg_lt : ∀ j < N, g j < N := by
    intro j hj
    dsimp only [g]
    split_ifs with h1 h2 h3
    · rw [div_mul_add_mod]; exact hj
    · have hr : j / L < v := div_lt_of_lt_mul_left h1
      have hps : prevSlot L (j % L) < L := prevSlot_lt hL0 (Nat.mod_lt j hL0)
      have hmul : (j / L + 1) * L ≤ v * L := Nat.mul_le_mul_right L hr
      have : j / L * L + prevSlot L (j % L) < V := by dsimp only [V]; nlinarith
      omega
    · have hc : (j - V) / 3 < m := by omega
      have hs : (j - V) % 3 < 3 := by omega
      have hcm := hclauseMap_lt (hsStar_lt _ hc) hs
      omega
    · exact hj
  have hgf : ∀ i < N, g (f i) = i := by
    intro i _
    by_cases h1 : i < V
    · have hr : i / L < v := div_lt_of_lt_mul_left h1
      have hk : i % L < L := Nat.mod_lt i hL0
      have hdivmod : i / L * L + i % L = i := div_mul_add_mod i L
      cases hτ : τ (i / L) with
      | true =>
        have hfi : f i = i := by simp only [f, h1, ↓reduceIte, hτ]; exact hdivmod
        rw [hfi]; simp only [g, h1, ↓reduceIte, hτ]; exact hdivmod
      | false =>
        have hns : nextSlot L (i % L) < L := nextSlot_lt hL0
        have hfi : f i = i / L * L + nextSlot L (i % L) := by
          simp only [f, h1, ↓reduceIte, hτ]; rfl
        have hfi_lt : f i < V := by
          have hmul : (i / L + 1) * L ≤ v * L := Nat.mul_le_mul_right L hr
          rw [hfi]; dsimp only [V]; nlinarith
        have hdiv : (i / L * L + nextSlot L (i % L)) / L = i / L := mul_right_add_div hL0 hns
        have hmod : (i / L * L + nextSlot L (i % L)) % L = nextSlot L (i % L) :=
          mul_right_add_mod hns
        rw [hfi]
        simp only [g, hfi ▸ hfi_lt, ↓reduceIte, hdiv, hmod, hτ, Bool.false_eq_true,
          prevSlot_nextSlot hL2 hk]
        exact hdivmod
    · by_cases h2 : i < N₀
      · have hc : (i - V) / 3 < m := by omega
        have hs : (i - V) % 3 < 3 := by omega
        have hcm : clauseMap (sStar ((i - V) / 3)) ((i - V) % 3) < 3 :=
          hclauseMap_lt (hsStar_lt _ hc) hs
        have hfi : f i = V + 3 * ((i - V) / 3) +
            clauseMap (sStar ((i - V) / 3)) ((i - V) % 3) := by
          simp only [f, h1, h2, ↓reduceIte]
        have hfi_ge : ¬ f i < V := by rw [hfi]; omega
        have hfi_lt : f i < N₀ := by rw [hfi]; omega
        have hsub : f i - V = 3 * ((i - V) / 3) +
            clauseMap (sStar ((i - V) / 3)) ((i - V) % 3) := by
          rw [hfi]; omega
        have hdiv3 : (f i - V) / 3 = (i - V) / 3 := by rw [hsub]; omega
        have hmod3 : (f i - V) % 3 = clauseMap (sStar ((i - V) / 3)) ((i - V) % 3) := by
          rw [hsub]; omega
        simp only [g, hfi_ge, hfi_lt, ↓reduceIte, hdiv3, hmod3,
          hclauseMap_inv (hsStar_lt _ hc) hs]
        omega
      · have hfi : f i = i := by simp only [f, h1, h2, ↓reduceIte]
        rw [hfi]; simp only [g, h1, h2, ↓reduceIte]
  have hfg : ∀ j < N, f (g j) = j := by
    intro j _
    by_cases h1 : j < V
    · have hr : j / L < v := div_lt_of_lt_mul_left h1
      have hk : j % L < L := Nat.mod_lt j hL0
      have hdivmod : j / L * L + j % L = j := div_mul_add_mod j L
      cases hτ : τ (j / L) with
      | true =>
        have hgj : g j = j := by simp only [g, h1, ↓reduceIte, hτ]; exact hdivmod
        rw [hgj]; simp only [f, h1, ↓reduceIte, hτ]; exact hdivmod
      | false =>
        have hps : prevSlot L (j % L) < L := prevSlot_lt hL0 hk
        have hgj : g j = j / L * L + prevSlot L (j % L) := by
          simp only [g, h1, ↓reduceIte, hτ]; rfl
        have hgj_lt : g j < V := by
          have hmul : (j / L + 1) * L ≤ v * L := Nat.mul_le_mul_right L hr
          rw [hgj]; dsimp only [V]; nlinarith
        have hdiv : (j / L * L + prevSlot L (j % L)) / L = j / L := mul_right_add_div hL0 hps
        have hmod : (j / L * L + prevSlot L (j % L)) % L = prevSlot L (j % L) :=
          mul_right_add_mod hps
        rw [hgj]
        simp only [f, hgj ▸ hgj_lt, ↓reduceIte, hdiv, hmod, hτ, Bool.false_eq_true,
          nextSlot_prevSlot hL2 hk]
        exact hdivmod
    · by_cases h2 : j < N₀
      · have hc : (j - V) / 3 < m := by omega
        have hs : (j - V) % 3 < 3 := by omega
        have hcm : clauseMap (sStar ((j - V) / 3)) ((j - V) % 3) < 3 :=
          hclauseMap_lt (hsStar_lt _ hc) hs
        have hgj : g j = V + 3 * ((j - V) / 3) +
            clauseMap (sStar ((j - V) / 3)) ((j - V) % 3) := by
          simp only [g, h1, h2, ↓reduceIte]
        have hgj_ge : ¬ g j < V := by rw [hgj]; omega
        have hgj_lt : g j < N₀ := by rw [hgj]; omega
        have hsub : g j - V = 3 * ((j - V) / 3) +
            clauseMap (sStar ((j - V) / 3)) ((j - V) % 3) := by
          rw [hgj]; omega
        have hdiv3 : (g j - V) / 3 = (j - V) / 3 := by rw [hsub]; omega
        have hmod3 : (g j - V) % 3 = clauseMap (sStar ((j - V) / 3)) ((j - V) % 3) := by
          rw [hsub]; omega
        simp only [f, hgj_ge, hgj_lt, ↓reduceIte, hdiv3, hmod3,
          hclauseMap_inv (hsStar_lt _ hc) hs]
        omega
      · have hgj : g j = j := by simp only [g, h1, h2, ↓reduceIte]
        rw [hgj]; simp only [f, h1, h2, ↓reduceIte]
  let σ : Equiv.Perm (Fin (buildInstance v m lits).smt.leftTier.length) := {
    toFun := fun i =>
      ⟨f i.val, lt_of_lt_of_eq (hf_lt i.val (lt_of_lt_of_eq i.isLt hlen)) hlen.symm⟩
    invFun := fun j =>
      ⟨g j.val, lt_of_lt_of_eq (hg_lt j.val (lt_of_lt_of_eq j.isLt hlen)) hlen.symm⟩
    left_inv := fun i => Fin.ext (hgf i.val (lt_of_lt_of_eq i.isLt hlen))
    right_inv := fun j => Fin.ext (hfg j.val (lt_of_lt_of_eq j.isLt hlen))
  }
  have hwf := buildInstance_isWellFormed v m lits
  rw [mem_MinCostSMT_iff]
  refine ⟨hwf, by rw [buildInstance_K]; positivity, σ, ?_, ?_⟩
  · rw [(buildInstance v m lits).smt.isStablePerm_iff_tier hwf]
    intro i j ⟨hl, hr⟩
    rw [buildInstance_leftTierAt v m lits i.isLt j.isLt,
        buildInstance_leftTierAt v m lits i.isLt (σ i).isLt] at hl
    rw [buildInstance_rightTierAt v m lits j.isLt i.isLt,
        buildInstance_rightTierAt v m lits j.isLt (σ.symm j).isLt] at hr
    change leftTierEntry v m lits i.val j.val < leftTierEntry v m lits i.val (f i.val) at hl
    change rightTierEntry v m lits j.val i.val < rightTierEntry v m lits j.val (g j.val) at hr
    by_cases hi1 : i.val < V
    · have h0 : leftTierEntry v m lits i.val (f i.val) = 0 := by
        rw [leftTierEntry_of_var hi1]
        dsimp only [f, L]; simp only [hi1, ↓reduceIte]
        cases τ (i.val / (3 * m + 2)) <;> simp
      omega
    · by_cases hi2 : i.val < N₀
      · let k := i.val - V
        let c := k / 3
        let s := k % 3
        have hk3m : k < 3 * m := by omega
        have hc : c < m := by omega
        have hs : s < 3 := by omega
        have hcm_eq : f i.val = V + 3 * c + clauseMap (sStar c) s := by
          simp only [f, hi1, hi2, ↓reduceIte, k, c, s]
        by_cases hchosen : s = sStar c
        · have hfi0 : f i.val = V + 3 * c := by
            rw [hcm_eq]; simp [clauseMap, hchosen]
          have hr_lt : (lits.getD k (0, true)).1 < v := hlits_var k hk3m
          have hkL : k < L := by omega
          have hq_ltV : (lits.getD k (0, true)).1 * L + k < V := by
            have hmul : ((lits.getD k (0, true)).1 + 1) * L ≤ v * L :=
              Nat.mul_le_mul_right L hr_lt
            dsimp only [V]; nlinarith
          have htier_fi : leftTierEntry v m lits i.val (f i.val) = 2 := by
            rw [hfi0, leftTierEntry_of_clause hi1 hi2]
            change (if V + 3 * c = V + 3 * c + 1 ∨ V + 3 * c = V + 3 * c + 2 then 0
              else if V + 3 * c = (lits.getD k (0, true)).1 * L + k then 1
              else if V + 3 * c = V + 3 * c then 2
              else if N₀ ≤ V + 3 * c then 3 else 4) = 2
            split_ifs <;> omega
          rw [htier_fi] at hl
          by_cases hjz : j.val = V + 3 * c + 1 ∨ j.val = V + 3 * c + 2
          · have hj1 : ¬ j.val < V := by omega
            have hj2 : j.val < N₀ := by omega
            have hgj_in : V + 3 * ((j.val - V) / 3) ≤ g j.val ∧
                g j.val < V + 3 * ((j.val - V) / 3) + 3 := by
              have hdivj : (j.val - V) / 3 = c := by omega
              have hmodj : (j.val - V) % 3 < 3 := by omega
              have hcm := hclauseMap_lt (hsStar_lt c hc) hmodj
              simp only [g, hj1, hj2, ↓reduceIte, hdivj]; omega
            have h0 : rightTierEntry v m lits j.val (g j.val) = 0 := by
              rw [rightTierEntry_of_clause hj1 hj2]
              change (if V + 3 * ((j.val - V) / 3) ≤ g j.val ∧
                g j.val < V + 3 * ((j.val - V) / 3) + 3 then 0 else _) = 0
              simp only [hgj_in.1, hgj_in.2, and_self, ↓reduceIte]
            omega
          · have hjq : j.val = (lits.getD k (0, true)).1 * L + k := by
              rw [leftTierEntry_of_clause hi1 hi2] at hl
              change (if j.val = V + 3 * c + 1 ∨ j.val = V + 3 * c + 2 then 0
                else if j.val = (lits.getD k (0, true)).1 * L + k then 1
                else if j.val = V + 3 * c then 2
                else if N₀ ≤ j.val then 3 else 4) < 2 at hl
              split_ifs at hl <;> omega
            have hjdiv : j.val / L = (lits.getD k (0, true)).1 := by
              rw [hjq]; exact mul_right_add_div hL0 hkL
            have hjmod : j.val % L = k := by
              rw [hjq]; exact mul_right_add_mod hkL
            have hsat_k : τ (lits.getD k (0, true)).1 = (lits.getD k (0, true)).2 := by
              have hk_eq : k = 3 * c + sStar c := by omega
              rw [hk_eq]; exact hsStar_sat c hc
            have h0 : rightTierEntry v m lits j.val (g j.val) = 0 := by
              have hjV : j.val < V := hjq ▸ hq_ltV
              have hgj_eq : g j.val =
                  if τ (lits.getD k (0, true)).1 then (lits.getD k (0, true)).1 * L + k
                  else (lits.getD k (0, true)).1 * L + prevSlot L k := by
                dsimp only [g]
                simp only [hjV, ↓reduceIte, hjdiv, hjmod]
              rw [hgj_eq, hjq]
              change rightTierEntry v m lits ((lits.getD k (0, true)).1 * (3 * m + 2) + k) _ = 0
              rw [rightTierEntry_of_var_lit hr_lt hk3m rfl]
              cases hpol : (lits.getD k (0, true)).2 with
              | true =>
                rw [hpol] at hsat_k
                simp only [hsat_k, L, ↓reduceIte]
              | false =>
                rw [hpol] at hsat_k
                simp only [hsat_k, Bool.false_eq_true, L, ↓reduceIte]
            omega
        · have hcm_pos : clauseMap (sStar c) s = 1 ∨ clauseMap (sStar c) s = 2 := by
            have hs0 : sStar c < 3 := hsStar_lt c hc
            have hne : s ≠ sStar c := hchosen
            dsimp only [clauseMap]
            split_ifs <;> omega
          have h0 : leftTierEntry v m lits i.val (f i.val) = 0 := by
            rw [leftTierEntry_of_clause hi1 hi2, hcm_eq]
            change (if V + 3 * c + clauseMap (sStar c) s = V + 3 * c + 1 ∨
              V + 3 * c + clauseMap (sStar c) s = V + 3 * c + 2 then 0 else _) = 0
            rcases hcm_pos with h | h <;> simp [h]
          omega
      · have h0 : leftTierEntry v m lits i.val (f i.val) = 0 := by
          rw [leftTierEntry_of_filler (by dsimp only [N₀, V, L] at hi2; omega)]
          simp only [f, hi1, hi2, ↓reduceIte]
        omega
  · rw [SMTData.matchingWeight_eq_sum, buildInstance_K, Nat.cast_le]
    have hsplit : ∑ i : Fin (buildInstance v m lits).smt.leftTier.length,
        ((buildInstance v m lits).smt.leftCost i.val (σ i).val +
         (buildInstance v m lits).smt.rightCost (σ i).val i.val) ≤
        ∑ i : Fin (buildInstance v m lits).smt.leftTier.length,
          if i.val < N₀ then 8 else 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with hi0
      · have hfi_ltN : f i.val < N := hf_lt i.val (lt_of_lt_of_eq i.isLt hlen)
        have hfi_lt : f i.val < (buildInstance v m lits).smt.leftTier.length :=
          lt_of_lt_of_eq hfi_ltN hlen.symm
        have hlc : (buildInstance v m lits).smt.leftCost i.val (f i.val) ≤ 4 := by
          rw [SMTData.leftCost_eq, buildInstance_leftTierAt v m lits i.isLt hfi_lt,
            buildInstance_leftRow v m lits i.isLt]
          by_cases hi1 : i.val < V
          · have h0 : leftTierEntry v m lits i.val (f i.val) = 0 := by
              rw [leftTierEntry_of_var hi1]
              dsimp only [f, L]; simp only [hi1, ↓reduceIte]
              cases τ (i.val / (3 * m + 2)) <;> simp
            rw [h0]
            exact (cost_le_of_filter_subset (B := 0) _ 0 ∅ (by simp)
              (fun _ _ h => absurd h (Nat.not_lt_zero _))).trans (by decide)
          · let k := i.val - V
            let c := k / 3
            let s := k % 3
            let r := (lits.getD k (0, true)).1
            have hle2 : leftTierEntry v m lits i.val (f i.val) ≤ 2 := by
              have hcm_lt := hclauseMap_lt (hsStar_lt c (by omega)) (show s < 3 by omega)
              have hfi_eq : f i.val = V + 3 * c + clauseMap (sStar c) s := by
                simp only [f, hi1, hi0, ↓reduceIte, k, c, s]
              rw [leftTierEntry_of_clause hi1 hi0, hfi_eq]
              change (if V + 3 * c + clauseMap (sStar c) s = V + 3 * c + 1 ∨
                  V + 3 * c + clauseMap (sStar c) s = V + 3 * c + 2 then 0
                else if V + 3 * c + clauseMap (sStar c) s = r * L + k then 1
                else if V + 3 * c + clauseMap (sStar c) s = V + 3 * c then 2
                else if N₀ ≤ V + 3 * c + clauseMap (sStar c) s then 3 else 4) ≤ 2
              split_ifs <;> omega
            refine cost_le_of_filter_subset (B := 3) _ _
              {V + 3 * c + 1, V + 3 * c + 2, r * L + k} (by
                calc ({V + 3 * c + 1, V + 3 * c + 2, r * L + k} : Finset ℕ).card
                    ≤ ({V + 3 * c + 2, r * L + k} : Finset ℕ).card + 1 := Finset.card_insert_le ..
                  _ ≤ ({r * L + k} : Finset ℕ).card + 1 + 1 := by
                    have := Finset.card_insert_le (V + 3 * c + 2) {r * L + k}; omega
                  _ = 3 := by simp) ?_
            intro j _ hjlt
            have hjlt2 : leftTierEntry v m lits i.val j < 2 := lt_of_lt_of_le hjlt hle2
            rw [leftTierEntry_of_clause hi1 hi0] at hjlt2
            change (if j = V + 3 * c + 1 ∨ j = V + 3 * c + 2 then 0
              else if j = r * L + k then 1
              else if j = V + 3 * c then 2
              else if N₀ ≤ j then 3 else 4) < 2 at hjlt2
            split_ifs at hjlt2 with ha hb
            · rcases ha with h | h <;> simp [h]
            · simp [hb]
            · omega
            · omega
            · omega
        have hrc : (buildInstance v m lits).smt.rightCost (f i.val) i.val ≤ 4 := by
          rw [SMTData.rightCost_eq, buildInstance_rightTierAt v m lits hfi_lt i.isLt,
            buildInstance_rightRow v m lits hfi_lt]
          by_cases hi1 : i.val < V
          · have hr : i.val / L < v := div_lt_of_lt_mul_left hi1
            have hfi_ltV : f i.val < V := by
              dsimp only [f]; simp only [hi1, ↓reduceIte]
              split_ifs
              · rw [div_mul_add_mod]; exact hi1
              · have hns := nextSlot_lt hL0 (k := i.val % L)
                have hmul : (i.val / L + 1) * L ≤ v * L := Nat.mul_le_mul_right L hr
                dsimp only [V]; nlinarith
            let r' := f i.val / L
            let k' := f i.val % L
            have hgi : g (f i.val) = i.val := hgf i.val (lt_of_lt_of_eq i.isLt hlen)
            have hi_eq : i.val = r' * L + k' ∨ i.val = r' * L + prevSlot L k' := by
              rw [← hgi]
              simp only [g, hfi_ltV, ↓reduceIte, r', k']
              cases τ r' <;> simp
            by_cases hlit : k' < 3 * m ∧ (lits.getD k' (0, true)).1 = r'
            · have hr' : r' < v := div_lt_of_lt_mul_left hfi_ltV
              have hfi_eq : f i.val = r' * (3 * m + 2) + k' := (div_mul_add_mod (f i.val) L).symm
              have hle2 : rightTierEntry v m lits (f i.val) i.val ≤ 2 := by
                rw [hfi_eq, rightTierEntry_of_var_lit hr' hlit.1 hlit.2]
                dsimp only [L] at hi_eq
                rcases hi_eq with h' | h' <;> (rw [h']; split_ifs <;> omega)
              refine cost_le_of_filter_subset (B := 3) _ _
                {r' * L + k', V + k', r' * L + prevSlot L k'} (by
                  calc ({r' * L + k', V + k', r' * L + prevSlot L k'} : Finset ℕ).card
                      ≤ ({V + k', r' * L + prevSlot L k'} : Finset ℕ).card + 1 :=
                        Finset.card_insert_le ..
                    _ ≤ ({r' * L + prevSlot L k'} : Finset ℕ).card + 1 + 1 := by
                      have := Finset.card_insert_le (V + k') {r' * L + prevSlot L k'}; omega
                    _ = 3 := by simp) ?_
              intro x _ hxlt
              have hxlt2 : rightTierEntry v m lits (f i.val) x < 2 := lt_of_lt_of_le hxlt hle2
              rw [hfi_eq, rightTierEntry_of_var_lit hr' hlit.1 hlit.2] at hxlt2
              by_cases h1 : x = r' * L + k'
              · simp [h1]
              by_cases h2 : x = V + k'
              · simp [h2]
              by_cases h3 : x = r' * L + prevSlot L k'
              · simp [h3]
              exfalso
              dsimp only [V, L] at h1 h2 h3
              split_ifs at hxlt2 <;> omega
            · have h0 : rightTierEntry v m lits (f i.val) i.val = 0 := by
                rw [rightTierEntry_of_var hfi_ltV]
                change (if k' < 3 * m ∧ (lits.getD k' (0, true)).1 = r' then _
                  else if i.val = r' * L + k' ∨ i.val = r' * L + prevSlot L k' then 0
                  else _) = 0
                simp only [hlit, hi_eq, ↓reduceIte]
              rw [h0]
              exact (cost_le_of_filter_subset (B := 0) _ 0 ∅ (by simp)
                (fun _ _ h => absurd h (Nat.not_lt_zero _))).trans (by decide)
          · have hfi_geV : ¬ f i.val < V := by
              simp only [f, hi1, hi0, ↓reduceIte]; omega
            have hfi_ltN0 : f i.val < N₀ := by
              have hc : (i.val - V) / 3 < m := by omega
              have hcm := hclauseMap_lt (hsStar_lt _ hc) (show (i.val - V) % 3 < 3 by omega)
              simp only [f, hi1, hi0, ↓reduceIte]; omega
            have hdiv_eq : (f i.val - V) / 3 = (i.val - V) / 3 := by
              have hc : (i.val - V) / 3 < m := by omega
              have hcm := hclauseMap_lt (hsStar_lt _ hc) (show (i.val - V) % 3 < 3 by omega)
              simp only [f, hi1, hi0, ↓reduceIte]; omega
            have h0 : rightTierEntry v m lits (f i.val) i.val = 0 := by
              rw [rightTierEntry_of_clause hfi_geV hfi_ltN0]
              change (if V + 3 * ((f i.val - V) / 3) ≤ i.val ∧
                i.val < V + 3 * ((f i.val - V) / 3) + 3 then 0 else _) = 0
              rw [hdiv_eq]
              split_ifs <;> omega
            rw [h0]
            exact (cost_le_of_filter_subset (B := 0) _ 0 ∅ (by simp)
              (fun _ _ h => absurd h (Nat.not_lt_zero _))).trans (by decide)
        change (buildInstance v m lits).smt.leftCost i.val (f i.val) +
            (buildInstance v m lits).smt.rightCost (f i.val) i.val ≤ 8
        omega
      · have hfi : f i.val = i.val := by
          simp only [f, show ¬ i.val < V by omega, hi0, ↓reduceIte]
        have ⟨hlc, hrc⟩ := buildInstance_filler_costs v m lits
          (by dsimp only [N₀, V, L] at hi0; omega) i.isLt
        change (buildInstance v m lits).smt.leftCost i.val (f i.val) +
            (buildInstance v m lits).smt.rightCost (f i.val) i.val ≤ 2
        rw [hfi, hlc, hrc]
    have hsum_ite : ∑ i : Fin (buildInstance v m lits).smt.leftTier.length,
        (if i.val < N₀ then (8 : ℕ) else 2) = 2 * D + 8 * N₀ := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hcard1 : (Finset.univ.filter
          fun i : Fin (buildInstance v m lits).smt.leftTier.length => i.val < N₀).card = N₀ := by
        refine (Finset.card_bij (fun i _ => i.val) (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr hi)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, lt_of_lt_of_eq (by have := Finset.mem_range.mp hk; omega) hlen.symm⟩,
            by simp [Finset.mem_range.mp hk], rfl⟩)).trans (Finset.card_range N₀)
      have hcard2 : (Finset.univ.filter
          fun i : Fin (buildInstance v m lits).smt.leftTier.length => ¬ i.val < N₀).card = D := by
        refine (Finset.card_bij (fun i _ => i.val - N₀)
          (fun i hi => Finset.mem_range.mpr (by
            have h1 := (Finset.mem_filter.mp hi).2
            have h2 : i.val < N := lt_of_lt_of_eq i.isLt hlen
            omega))
          (fun a ha b hb h => Fin.ext (by
            have h1 := (Finset.mem_filter.mp ha).2
            have h2 := (Finset.mem_filter.mp hb).2; omega))
          (fun k hk => ⟨⟨N₀ + k, lt_of_lt_of_eq
            (by have := Finset.mem_range.mp hk; omega) hlen.symm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            by dsimp only; omega⟩)).trans (Finset.card_range D)
      rw [show (Finset.univ.filter
          fun i : Fin (buildInstance v m lits).smt.leftTier.length => i.val < N₀).card = N₀ by
        convert hcard1]
      rw [show (Finset.univ.filter
          fun i : Fin (buildInstance v m lits).smt.leftTier.length => ¬ i.val < N₀).card = D by
        convert hcard2]
      omega
    exact hsplit.trans hsum_ite.le

/-- Backward direction: a stable matching of `buildInstance` with weight `≤ 2 * D + 8 * N₀` yields
a satisfying assignment for the reindexed literals `lits`. -/
private theorem sat_of_buildInstance_mem {v m : ℕ} {lits : List (ℕ × Bool)}
    (hlits_var : ∀ k < 3 * m, (lits.getD k (0, true)).1 < v)
    (hmem : buildInstance v m lits ∈ MinCostSMT) :
    ∃ τ : ℕ → Bool, ∀ c < m, ∃ s < 3,
      τ (lits.getD (3 * c + s) (0, true)).1 = (lits.getD (3 * c + s) (0, true)).2 := by
  let L := 3 * m + 2
  let V := v * L
  let N₀ := V + 3 * m
  let D := 8 * N₀ + 1
  let N := N₀ + D
  have hL2 : 2 ≤ L := by omega
  have hL0 : 0 < L := by omega
  have hlen : (buildInstance v m lits).smt.leftTier.length = N :=
    buildInstance_leftTier_length v m lits
  have hrange_eq : List.range (buildInstance v m lits).smt.leftTier.length = List.range (N₀ + D) :=
    congrArg List.range hlen
  obtain ⟨hwf, _, σ, hstab, hwt⟩ := (mem_MinCostSMT_iff).mp hmem
  rw [(buildInstance v m lits).smt.isStablePerm_iff_tier hwf] at hstab
  have hwt_nat : (buildInstance v m lits).smt.matchingWeight σ ≤ 2 * D + 8 * N₀ := by
    rw [buildInstance_K, Nat.cast_le] at hwt
    exact hwt
  have hfiller : ∀ t : Fin (buildInstance v m lits).smt.leftTier.length,
      N₀ ≤ t.val → σ t = t := by
    intro t ht
    by_contra hne
    have hne_val : (σ t).val ≠ t.val := fun h => hne (Fin.ext h)
    have hsym_ne : (σ.symm t).val ≠ t.val := fun h => hne (by
      have h1 : σ.symm t = t := Fin.ext h
      exact (Equiv.symm_apply_eq σ).mp h1 |>.symm)
    refine hstab t t ⟨?_, ?_⟩
    · rw [buildInstance_leftTierAt v m lits t.isLt t.isLt,
          buildInstance_leftTierAt v m lits t.isLt (σ t).isLt,
          leftTierEntry_of_filler ht, leftTierEntry_of_filler ht]
      simp [hne_val]
    · rw [buildInstance_rightTierAt v m lits t.isLt t.isLt,
          buildInstance_rightTierAt v m lits t.isLt (σ.symm t).isLt,
          rightTierEntry_of_filler ht, rightTierEntry_of_filler ht]
      simp [hsym_ne]
  have horig : ∀ i : Fin (buildInstance v m lits).smt.leftTier.length,
      i.val < N₀ → (σ i).val < N₀ := by
    intro i hi
    by_contra hge
    push Not at hge
    have heq := hfiller (σ i) hge
    have : i.val = (σ i).val := congrArg Fin.val (σ.injective heq.symm)
    omega
  have hcost_bound : ∀ i : Fin (buildInstance v m lits).smt.leftTier.length, i.val < N₀ →
      (buildInstance v m lits).smt.leftCost i.val (σ i).val ≤ 8 * N₀ ∧
      (buildInstance v m lits).smt.rightCost (σ i).val i.val ≤ 8 * N₀ := by
    intro i₀ hi₀
    let Sfill := Finset.univ.filter fun t : Fin (buildInstance v m lits).smt.leftTier.length =>
      N₀ ≤ t.val
    have hfill_sum : ∑ t ∈ Sfill,
        ((buildInstance v m lits).smt.leftCost t.val (σ t).val +
         (buildInstance v m lits).smt.rightCost (σ t).val t.val) = 2 * D := by
      have hterm : ∀ t ∈ Sfill,
          (buildInstance v m lits).smt.leftCost t.val (σ t).val +
            (buildInstance v m lits).smt.rightCost (σ t).val t.val = 2 := by
        intro t ht
        have ht0 : N₀ ≤ t.val := (Finset.mem_filter.mp ht).2
        rw [hfiller t ht0]
        have ⟨h1, h2⟩ := buildInstance_filler_costs v m lits ht0 t.isLt
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      have hcard : Sfill.card = D := by
        refine (Finset.card_bij (fun t _ => t.val - N₀)
          (fun t ht => Finset.mem_range.mpr (by
            have h1 := (Finset.mem_filter.mp ht).2
            have h2 : t.val < N := lt_of_lt_of_eq t.isLt hlen
            omega))
          (fun a ha b hb h => Fin.ext (by
            have h1 := (Finset.mem_filter.mp ha).2
            have h2 := (Finset.mem_filter.mp hb).2; omega))
          (fun k hk => ⟨⟨N₀ + k, lt_of_lt_of_eq
            (by have := Finset.mem_range.mp hk; omega) hlen.symm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            by dsimp only; omega⟩)).trans (Finset.card_range D)
      rw [hcard, mul_comm]
    have hi₀_not : i₀ ∉ Sfill := by
      simp only [Sfill, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hsum_le : ∑ t ∈ insert i₀ Sfill,
        ((buildInstance v m lits).smt.leftCost t.val (σ t).val +
         (buildInstance v m lits).smt.rightCost (σ t).val t.val) ≤
        (buildInstance v m lits).smt.matchingWeight σ := by
      rw [SMTData.matchingWeight_eq_sum]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_insert hi₀_not, hfill_sum] at hsum_le
    omega
  have hleft_accept : ∀ i : Fin (buildInstance v m lits).smt.leftTier.length, i.val < N₀ →
      (i.val < V → leftTierEntry v m lits i.val (σ i).val = 0) := by
    intro i hi hiV
    have hlc := (hcost_bound i hi).1
    rw [SMTData.leftCost_eq, buildInstance_leftTierAt v m lits i.isLt (σ i).isLt,
      buildInstance_leftRow v m lits i.isLt, hrange_eq] at hlc
    by_contra hne
    have hge2 : 2 ≤ leftTierEntry v m lits i.val (σ i).val := by
      have hσ0 := horig i hi
      rw [leftTierEntry_of_var hiV] at hne ⊢
      dsimp only [N₀, V, L] at hσ0 ⊢
      split_ifs at hne ⊢ <;> omega
    have hfill_lt : ∀ k, N₀ ≤ k → k < N₀ + D →
        leftTierEntry v m lits i.val k < leftTierEntry v m lits i.val (σ i).val := by
      intro k hk1 _
      have h1 : leftTierEntry v m lits i.val k = 1 := by
        have hr : i.val / L < v := div_lt_of_lt_mul_left hiV
        have hns := nextSlot_lt hL0 (k := i.val % L)
        have hmul : (i.val / L + 1) * L ≤ v * L := Nat.mul_le_mul_right L hr
        rw [leftTierEntry_of_var hiV]
        have hdiv := div_mul_add_mod i.val L
        change (if k = i.val / L * L + i.val % L ∨ k = i.val / L * L + nextSlot L (i.val % L) then 0
          else if N₀ ≤ k then 1 else 2) = 1
        have hnot : ¬ (k = i.val / L * L + i.val % L ∨
            k = i.val / L * L + nextSlot L (i.val % L)) := by
          rintro (h | h)
          · omega
          · dsimp only [N₀, V] at hk1; nlinarith
        simp [hnot, hk1]
      omega
    have hbig := cost_ge_of_fillers_lt (fun j => leftTierEntry v m lits i.val j)
      (leftTierEntry v m lits i.val (σ i).val) hfill_lt
    omega
  have hclause_woman : ∀ j : Fin (buildInstance v m lits).smt.leftTier.length,
      V ≤ j.val → j.val < N₀ →
      V + 3 * ((j.val - V) / 3) ≤ (σ.symm j).val ∧
      (σ.symm j).val < V + 3 * ((j.val - V) / 3) + 3 := by
    intro j hjV hj0
    have hsym_orig : (σ.symm j).val < N₀ := by
      by_contra hge
      push Not at hge
      have := hfiller (σ.symm j) hge
      rw [Equiv.apply_symm_apply] at this
      have : j.val = (σ.symm j).val := congrArg Fin.val this
      omega
    have hrc := (hcost_bound (σ.symm j) hsym_orig).2
    rw [Equiv.apply_symm_apply] at hrc
    rw [SMTData.rightCost_eq, buildInstance_rightTierAt v m lits j.isLt (σ.symm j).isLt,
      buildInstance_rightRow v m lits j.isLt, hrange_eq] at hrc
    by_contra hbad
    have hj1 : ¬ j.val < V := by omega
    have hge2 : 2 ≤ rightTierEntry v m lits j.val (σ.symm j).val := by
      rw [rightTierEntry_of_clause hj1 hj0]
      change 2 ≤ if V + 3 * ((j.val - V) / 3) ≤ (σ.symm j).val ∧
          (σ.symm j).val < V + 3 * ((j.val - V) / 3) + 3 then 0
        else if N₀ ≤ (σ.symm j).val then 1 else 2
      split_ifs <;> omega
    have hfill_lt : ∀ k, N₀ ≤ k → k < N₀ + D →
        rightTierEntry v m lits j.val k < rightTierEntry v m lits j.val (σ.symm j).val := by
      intro k hk1 _
      have h1 : rightTierEntry v m lits j.val k = 1 := by
        rw [rightTierEntry_of_clause hj1 hj0]
        change (if V + 3 * ((j.val - V) / 3) ≤ k ∧ k < V + 3 * ((j.val - V) / 3) + 3 then 0
          else if N₀ ≤ k then 1 else 2) = 1
        split_ifs <;> omega
      omega
    have hbig := cost_ge_of_fillers_lt (fun x => rightTierEntry v m lits j.val x)
      (rightTierEntry v m lits j.val (σ.symm j).val) hfill_lt
    omega
  let idxV : ∀ (r : ℕ), r < v → ∀ (k : ℕ), k < L →
      Fin (buildInstance v m lits).smt.leftTier.length := fun r hr k hk =>
    ⟨r * L + k, lt_of_lt_of_eq (by
      have hmul : (r + 1) * L ≤ v * L := Nat.mul_le_mul_right L hr
      dsimp only [N, N₀, V]; nlinarith) hlen.symm⟩
  have hvar_match : ∀ r (hr : r < v), ∀ k (hk : k < L),
      (σ (idxV r hr k hk)).val = r * L + k ∨
      (σ (idxV r hr k hk)).val = r * L + nextSlot L k := by
    intro r hr k hk
    have hidxV : (idxV r hr k hk).val < V := by
      have hmul : (r + 1) * L ≤ v * L := Nat.mul_le_mul_right L hr
      change r * L + k < v * L; nlinarith
    have h0 := hleft_accept (idxV r hr k hk) (by omega) hidxV
    have hdiv : (idxV r hr k hk).val / L = r := mul_right_add_div hL0 hk
    have hmod : (idxV r hr k hk).val % L = k := mul_right_add_mod hk
    rw [leftTierEntry_of_var hidxV] at h0
    change (if (σ (idxV r hr k hk)).val = (idxV r hr k hk).val / L * L + (idxV r hr k hk).val % L ∨
        (σ (idxV r hr k hk)).val =
          (idxV r hr k hk).val / L * L + nextSlot L ((idxV r hr k hk).val % L) then 0
      else if N₀ ≤ (σ (idxV r hr k hk)).val then 1 else 2) = 0 at h0
    rw [hdiv, hmod] at h0
    by_cases hor : (σ (idxV r hr k hk)).val = r * L + k ∨
        (σ (idxV r hr k hk)).val = r * L + nextSlot L k
    · exact hor
    · exfalso
      simp only [hor, ↓reduceIte] at h0
      split_ifs at h0
  let τ : ℕ → Bool := fun r =>
    if hr : r < v then decide ((σ (idxV r hr 0 hL0)).val = r * L + 0) else false
  have hring_true : ∀ r (hr : r < v), τ r = true → ∀ k (hk : k < L),
      (σ (idxV r hr k hk)).val = r * L + k := by
    intro r hr hτ
    have h0 : (σ (idxV r hr 0 hL0)).val = r * L + 0 := by
      simp only [τ, hr, ↓reduceDIte, decide_eq_true_eq] at hτ; exact hτ
    have hstep : ∀ k (hk : k < L),
        (σ (idxV r hr (nextSlot L k) (nextSlot_lt hL0))).val = r * L + nextSlot L k →
        (σ (idxV r hr k hk)).val = r * L + k := by
      intro k hk hnext
      rcases hvar_match r hr k hk with h | h
      · exact h
      · exfalso
        have heq : σ (idxV r hr k hk) = σ (idxV r hr (nextSlot L k) (nextSlot_lt hL0)) :=
          Fin.ext (h.trans hnext.symm)
        have hidx_eq := congrArg Fin.val (σ.injective heq)
        change r * L + k = r * L + nextSlot L k at hidx_eq
        exact nextSlot_ne_self (k := k) hL2 (by omega)
    have hdown : ∀ d ≤ L, ∀ k (hk : k < L), L - k = d → (σ (idxV r hr k hk)).val = r * L + k := by
      intro d
      induction d with
      | zero => intro _ k hk h; omega
      | succ d ih =>
        intro hd k hk hdk
        by_cases hkL : k + 1 < L
        · have hns : nextSlot L k = k + 1 := by simp [nextSlot_eq, hkL]
          refine hstep k hk ?_
          have hrec := ih (by omega) (k + 1) hkL (by omega)
          simpa [idxV, hns] using hrec
        · have hns : nextSlot L k = 0 := by simp [nextSlot_eq, hkL]
          refine hstep k hk ?_
          simpa [idxV, hns] using h0
    intro k hk
    exact hdown (L - k) (by omega) k hk rfl
  have hring_false : ∀ r (hr : r < v), τ r = false → ∀ k (hk : k < L),
      (σ (idxV r hr k hk)).val = r * L + nextSlot L k := by
    intro r hr hτ
    have h0_ne : (σ (idxV r hr 0 hL0)).val ≠ r * L + 0 := by
      simp only [τ, hr, ↓reduceDIte, decide_eq_false_iff_not] at hτ; exact hτ
    have h0 : (σ (idxV r hr 0 hL0)).val = r * L + nextSlot L 0 :=
      (hvar_match r hr 0 hL0).resolve_left h0_ne
    intro k hk
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hk' : k < L := by omega
      have hprev := ih hk'
      have hns : nextSlot L k = k + 1 := by simp [nextSlot_eq, hk]
      rw [hns] at hprev
      rcases hvar_match r hr (k + 1) hk with h | h
      · exfalso
        have heq : σ (idxV r hr (k + 1) hk) = σ (idxV r hr k hk') := Fin.ext (h.trans hprev.symm)
        have hidx_eq := congrArg Fin.val (σ.injective heq)
        change r * L + (k + 1) = r * L + k at hidx_eq
        omega
      · exact h
  refine ⟨τ, fun c hc => ?_⟩
  let wc : Fin (buildInstance v m lits).smt.leftTier.length :=
    ⟨V + 3 * c, lt_of_lt_of_eq (by omega) hlen.symm⟩
  have hwc_in := hclause_woman wc (by change V ≤ V + 3 * c; omega)
    (by change V + 3 * c < N₀; omega)
  have hdiv_wc : (wc.val - V) / 3 = c := by change (V + 3 * c - V) / 3 = c; omega
  rw [hdiv_wc] at hwc_in
  let a := σ.symm wc
  let s := a.val - (V + 3 * c)
  have hs_lt : s < 3 := by omega
  have ha_val : a.val = V + (3 * c + s) := by omega
  refine ⟨s, hs_lt, ?_⟩
  let k := 3 * c + s
  have hk3m : k < 3 * m := by omega
  have hkL : k < L := by omega
  let r := (lits.getD k (0, true)).1
  have hr : r < v := hlits_var k hk3m
  let q := idxV r hr k hkL
  have hrlk_ltV : r * L + k < V := by
    have hmul : (r + 1) * L ≤ v * L := Nat.mul_le_mul_right L hr
    dsimp only [V]; nlinarith
  have hl_lt : (buildInstance v m lits).smt.leftTierAt a.val q.val <
      (buildInstance v m lits).smt.leftTierAt a.val (σ a).val := by
    rw [buildInstance_leftTierAt v m lits a.isLt q.isLt,
        buildInstance_leftTierAt v m lits a.isLt (σ a).isLt]
    have hσa : (σ a).val = V + 3 * c := by
      have : σ a = wc := Equiv.apply_symm_apply σ wc
      rw [this]
    rw [hσa]
    have ha1 : ¬ a.val < V := by omega
    have ha2 : a.val < N₀ := by omega
    have ha_sub : a.val - V = k := by omega
    have ha_div : k / 3 = c := by omega
    have hq_val : q.val = r * L + k := rfl
    have h1 : leftTierEntry v m lits a.val q.val = 1 := by
      rw [leftTierEntry_of_clause ha1 ha2]
      change (if q.val = V + 3 * ((a.val - V) / 3) + 1 ∨
          q.val = V + 3 * ((a.val - V) / 3) + 2 then 0
        else if q.val = (lits.getD (a.val - V) (0, true)).1 * L + (a.val - V) then 1
        else if q.val = V + 3 * ((a.val - V) / 3) then 2
        else if N₀ ≤ q.val then 3 else 4) = 1
      rw [ha_sub, ha_div, hq_val]
      change (if r * L + k = V + 3 * c + 1 ∨ r * L + k = V + 3 * c + 2 then 0
        else if r * L + k = r * L + k then 1 else _) = 1
      split_ifs <;> omega
    have h2 : leftTierEntry v m lits a.val (V + 3 * c) = 2 := by
      rw [leftTierEntry_of_clause ha1 ha2]
      change (if V + 3 * c = V + 3 * ((a.val - V) / 3) + 1 ∨
          V + 3 * c = V + 3 * ((a.val - V) / 3) + 2 then 0
        else if V + 3 * c = (lits.getD (a.val - V) (0, true)).1 * L + (a.val - V) then 1
        else if V + 3 * c = V + 3 * ((a.val - V) / 3) then 2
        else if N₀ ≤ V + 3 * c then 3 else 4) = 2
      rw [ha_sub, ha_div]
      change (if V + 3 * c = V + 3 * c + 1 ∨ V + 3 * c = V + 3 * c + 2 then 0
        else if V + 3 * c = r * L + k then 1
        else if V + 3 * c = V + 3 * c then 2 else _) = 2
      split_ifs <;> omega
    omega
  have hnot_hr : ¬ (buildInstance v m lits).smt.rightTierAt q.val a.val <
      (buildInstance v m lits).smt.rightTierAt q.val (σ.symm q).val :=
    fun hr_lt => hstab a q ⟨hl_lt, hr_lt⟩
  rw [buildInstance_rightTierAt v m lits q.isLt a.isLt,
      buildInstance_rightTierAt v m lits q.isLt (σ.symm q).isLt] at hnot_hr
  have ha_ne_pTrue : a.val ≠ r * (3 * m + 2) + k := by
    dsimp only [L] at hrlk_ltV; omega
  have ha_ne_pFalse : a.val ≠ r * (3 * m + 2) + prevSlot (3 * m + 2) k := by
    have hps := prevSlot_lt hL0 hkL
    have hmul : (r + 1) * L ≤ v * L := Nat.mul_le_mul_right L hr
    dsimp only [V, L] at ha_val hps hmul; nlinarith
  have hq_tier_a : rightTierEntry v m lits q.val a.val = 1 := by
    change rightTierEntry v m lits (r * (3 * m + 2) + k) a.val = 1
    rw [rightTierEntry_of_var_lit hr hk3m rfl]
    have ha_eq : a.val = v * (3 * m + 2) + k := ha_val
    cases (lits.getD k (0, true)).2 with
    | true =>
      simp only [↓reduceIte, ha_ne_pTrue]
      simp only [ha_eq, ↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ha_ne_pFalse]
      simp only [ha_eq, ↓reduceIte]
  rw [hq_tier_a] at hnot_hr
  cases hτr : τ r with
  | true =>
    have hσq : (σ.symm q).val = r * (3 * m + 2) + k := by
      have h1 : σ q = q := Fin.ext (hring_true r hr hτr k hkL)
      exact congrArg Fin.val ((Equiv.symm_apply_eq σ).mpr h1.symm)
    cases hpol : (lits.getD k (0, true)).2 with
    | true => rfl
    | false =>
      exfalso
      have hq_tier_m : rightTierEntry v m lits q.val (σ.symm q).val = 2 := by
        rw [hσq]
        change rightTierEntry v m lits (r * (3 * m + 2) + k) (r * (3 * m + 2) + k) = 2
        rw [rightTierEntry_of_var_lit hr hk3m rfl, hpol]
        have hne1 : r * (3 * m + 2) + k ≠ r * (3 * m + 2) + prevSlot (3 * m + 2) k := fun h =>
          prevSlot_ne_self (L := 3 * m + 2) (k := k) hL2 (by omega)
        have hne2 : r * (3 * m + 2) + k ≠ v * (3 * m + 2) + k := by
          dsimp only [V, L] at hrlk_ltV; omega
        simp only [Bool.false_eq_true, ↓reduceIte, hne1, hne2]
      omega
  | false =>
    have hσq : (σ.symm q).val = r * (3 * m + 2) + prevSlot (3 * m + 2) k := by
      have hprev := hring_false r hr hτr (prevSlot L k) (prevSlot_lt hL0 hkL)
      rw [nextSlot_prevSlot hL2 hkL] at hprev
      have h1 : σ (idxV r hr (prevSlot L k) (prevSlot_lt hL0 hkL)) = q := Fin.ext hprev
      exact congrArg Fin.val ((Equiv.symm_apply_eq σ).mpr h1.symm)
    cases hpol : (lits.getD k (0, true)).2 with
    | false => rfl
    | true =>
      exfalso
      have hq_tier_m : rightTierEntry v m lits q.val (σ.symm q).val = 2 := by
        rw [hσq]
        change rightTierEntry v m lits (r * (3 * m + 2) + k)
          (r * (3 * m + 2) + prevSlot (3 * m + 2) k) = 2
        rw [rightTierEntry_of_var_lit hr hk3m rfl, hpol]
        have hne1 : r * (3 * m + 2) + prevSlot (3 * m + 2) k ≠ r * (3 * m + 2) + k := fun h =>
          prevSlot_ne_self (L := 3 * m + 2) (k := k) hL2 (by omega)
        have hne2 : r * (3 * m + 2) + prevSlot (3 * m + 2) k ≠ v * (3 * m + 2) + k := by
          have hps := prevSlot_lt hL0 hkL
          have hmul : (r + 1) * L ≤ v * L := Nat.mul_le_mul_right L hr
          dsimp only [L] at hps hmul; nlinarith
        simp only [↓reduceIte, hne1, hne2]
      omega

private theorem flatMap_id_length {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3) :
    (φ.flatMap id).length = 3 * φ.length := by
  induction φ with
  | nil => simp
  | cons cl cls ih =>
    have hcl : cl.length = 3 := h3 cl (List.mem_cons_self ..)
    have hcls := ih fun d hd => h3 d (List.mem_cons_of_mem cl hd)
    simp only [List.flatMap_cons, id_eq, List.length_append, List.length_cons, hcl, hcls]
    omega

private theorem flatMap_id_getD {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3)
    {c s : ℕ} (hc : c < φ.length) (hs : s < 3) :
    (φ.flatMap id).getD (3 * c + s) (0, true) = (φ.getD c []).getD s (0, true) := by
  induction φ generalizing c with
  | nil => simp at hc
  | cons cl cls ih =>
    have hcl : cl.length = 3 := h3 cl (List.mem_cons_self ..)
    have hcls : ∀ d ∈ cls, d.length = 3 := fun d hd => h3 d (List.mem_cons_of_mem cl hd)
    cases c with
    | zero =>
      simp only [List.flatMap_cons, id_eq, Nat.mul_zero, zero_add, List.getD_cons_zero]
      rw [List.getD_eq_getElem _ _ (by simp [hcl]; omega),
          List.getElem_append_left (by omega),
          List.getD_eq_getElem _ _ (by omega)]
    | succ c =>
      simp only [List.flatMap_cons, id_eq, List.getD_cons_succ]
      have hidx : 3 * (c + 1) + s = cl.length + (3 * c + s) := by omega
      have hlen_cls : (cls.flatMap id).length = 3 * cls.length := flatMap_id_length hcls
      have hc' : c < cls.length := by simpa using hc
      rw [hidx, List.getD_eq_getElem _ _ (by rw [List.length_append, hlen_cls]; omega),
          List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [← List.getD_eq_getElem _ _ (by rw [hlen_cls]; omega)]
      exact ih hcls hc'

/-- **Correctness of the reduction**: `reduce φ ∈ MinCostSMT ↔ φ ∈ ExactThreeSAT`. -/
private theorem reduce_mem_iff (φ : CNF ℕ) : reduce φ ∈ MinCostSMT ↔ φ ∈ ExactThreeSAT := by
  rw [reduce_eq]
  by_cases hempty : φ.isEmpty = true
  · have hφ : φ = [] := List.isEmpty_iff.mp hempty
    subst hφ
    simp only [List.isEmpty_nil, ↓reduceIte, trivialYes_mem, true_iff]
    exact ⟨(fun _ h => nomatch h), ⟨fun _ => false, rfl⟩⟩
  · have hempty_f : φ.isEmpty = false := Bool.eq_false_iff.mpr hempty
    simp only [hempty_f, Bool.false_eq_true, ↓reduceIte]
    by_cases hall3 : (φ.all fun c => c.length == 3) = true
    · simp only [hall3, ↓reduceIte]
      have h3 : ∀ c ∈ φ, c.length = 3 := by
        simpa [List.all_eq_true, beq_iff_eq] using hall3
      let rawVars := φ.flatMap fun c => c.map Prod.fst
      let vars := rawVars.eraseDupsBy (fun a b => decide (a = b))
      let lits := (φ.flatMap id).map fun lit => (vars.idxOf lit.1, lit.2)
      have hmem_vars : ∀ cl ∈ φ, ∀ lit ∈ cl, lit.1 ∈ vars := by
        intro cl hcl lit hlit
        have hraw : lit.1 ∈ rawVars :=
          List.mem_flatMap.mpr ⟨cl, hcl, List.mem_map.mpr ⟨lit, hlit, rfl⟩⟩
        exact (List.mem_eraseDupsBy_eq (a := lit.1) (l := rawVars)).mpr hraw
      have hlits_getD : ∀ c < φ.length, ∀ s < 3,
          lits.getD (3 * c + s) (0, true) =
            (vars.idxOf ((φ.getD c []).getD s (0, true)).1,
             ((φ.getD c []).getD s (0, true)).2) := by
        intro c hc s hs
        have hidx : 3 * c + s < (φ.flatMap id).length := by rw [flatMap_id_length h3]; omega
        have hidx' : 3 * c + s < lits.length := by
          dsimp only [lits]; rw [List.length_map]; exact hidx
        have h1 : lits.getD (3 * c + s) (0, true) =
            (vars.idxOf ((φ.flatMap id).getD (3 * c + s) (0, true)).1,
             ((φ.flatMap id).getD (3 * c + s) (0, true)).2) := by
          rw [List.getD_eq_getElem _ _ hidx', List.getD_eq_getElem _ _ hidx]
          simp only [lits, List.getElem_map]
        rw [h1, flatMap_id_getD h3 hc hs]
      have hlits_var : ∀ k < 3 * φ.length, (lits.getD k (0, true)).1 < vars.length := by
        intro k hk
        have hc : k / 3 < φ.length := by omega
        have hs : k % 3 < 3 := by omega
        have hk_eq : k = 3 * (k / 3) + k % 3 := by omega
        rw [hk_eq, hlits_getD (k / 3) hc (k % 3) hs]
        have hcl_mem : φ[k / 3] ∈ φ := List.getElem_mem hc
        have hcl_len : φ[k / 3].length = 3 := h3 _ hcl_mem
        rw [List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ (by omega)]
        exact List.idxOf_lt_length_iff.mpr (hmem_vars _ hcl_mem _ (List.getElem_mem _))
      constructor
      · intro hmem
        obtain ⟨τ, hτ⟩ := sat_of_buildInstance_mem hlits_var hmem
        refine ⟨h3, fun x => τ (vars.idxOf x), ?_⟩
        rw [CNF.eval_eq_true_iff]
        intro cl hcl
        obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hcl
        obtain ⟨s, hs, hsat_s⟩ := hτ c hc
        rw [hlits_getD c hc s hs, List.getD_eq_getElem _ _ hc] at hsat_s
        rw [Clause.eval_eq_true_iff]
        have hcl_len : φ[c].length = 3 := h3 _ (List.getElem_mem hc)
        refine ⟨φ[c].getD s (0, true), ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        · exact hsat_s
      · rintro ⟨_, σ, hσ⟩
        rw [CNF.eval_eq_true_iff] at hσ
        let τ : ℕ → Bool := fun r => σ (vars.getD r 0)
        refine buildInstance_mem_of_sat hlits_var τ fun c hc => ?_
        have hcl_mem : φ[c] ∈ φ := List.getElem_mem hc
        have hcl_len : φ[c].length = 3 := h3 _ hcl_mem
        obtain ⟨lit, hlit_mem, hlit_eval⟩ := (Clause.eval_eq_true_iff σ _).mp (hσ _ hcl_mem)
        obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hlit_mem
        refine ⟨s, by omega, ?_⟩
        rw [hlits_getD c hc s (by omega), List.getD_eq_getElem _ _ hc,
            List.getD_eq_getElem _ _ (by omega)]
        have hvar_mem : φ[c][s].1 ∈ vars := hmem_vars _ hcl_mem _ (List.getElem_mem _)
        have hidx_lt : vars.idxOf φ[c][s].1 < vars.length := List.idxOf_lt_length_iff.mpr hvar_mem
        simp only [τ, List.getD_eq_getElem _ _ hidx_lt, List.getElem_idxOf hidx_lt]
        simpa [Literal.eval, beq_iff_eq] using hlit_eval
    · have hall3_f : (φ.all fun c => c.length == 3) = false := Bool.eq_false_iff.mpr hall3
      simp only [hall3_f, Bool.false_eq_true, ↓reduceIte, trivialNo_notMem, false_iff]
      rintro ⟨h3, _⟩
      have : (φ.all fun c => c.length == 3) = true := by
        simpa [List.all_eq_true, beq_iff_eq] using h3
      exact hall3 this

end ExactThreeSATToMinCostSMT

/-- `ExactThreeSAT` reduces to `MinCostSMT` in polynomial time. -/
theorem polyTimeReducible_ExactThreeSAT_MinCostSMT :
    PolyTimeReducible encCNF encMinCostSMTInstance ExactThreeSAT MinCostSMT :=
  ⟨ExactThreeSATToMinCostSMT.reduce, ExactThreeSATToMinCostSMT.computableInPolyTime_reduce,
    fun φ => (ExactThreeSATToMinCostSMT.reduce_mem_iff φ).symm⟩

/-- **`Min-Cost-SMT` is `NP`-hard** (Manlove et al. 2002, `main.tex:565-570`). -/
theorem MinCostSMT_npHard : NPHard encMinCostSMTInstance MinCostSMT :=
  ExactThreeSAT_npHard.trans polyTimeReducible_ExactThreeSAT_MinCostSMT

/-- **`Min-Cost-SMT` is `NP`-complete** (Manlove et al. 2002, `main.tex:565-570`). -/
theorem MinCostSMT_npComplete : NPComplete encMinCostSMTInstance MinCostSMT :=
  ⟨MinCostSMT_mem_NP, MinCostSMT_npHard⟩

end Papers.arxiv_2607_17949
