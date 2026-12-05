module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Soumya Nalli, Karthikeya Polisetty,
   Jayalal Sarma, "On Condensation of Block Sensitivity, Certificate Complexity and the
   $\mathsf{AND}$ (and $\mathsf{OR}$) Decision Tree Complexity", arXiv:2602.01042,
   https://arxiv.org/abs/2602.01042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01042.CheatSheetRestriction
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repaired Corollary 4.3 and Theorem 1.2 ($\mathsf{D}_\wedge$ and $\mathsf{D}_\vee$)

This module proves the repaired Corollary 4.3 using the cheat sheet $(f')_{CS}$ of
$f' = \bigvee_{i=1}^n \bigwedge_{j=1}^n x[i,j]$ (`Cslib.BitString.tribes n n`), establishes
**Theorem 1.2** from `arXiv:2602.01042` showing incondensability of both $\mathsf{D}_\wedge$ and
$\mathsf{D}_\vee$ at every target complexity $k \ge 2$, and includes concrete non-vacuity
witnesses.

## Main definitions

* `Papers.arxiv_2602_01042.csCellFlipEquiv`: coordinate involution complementing cheat-sheet cell
  labels.
* `Papers.arxiv_2602_01042.tribesOrAndCheatSheet`: cheat sheet of
  $f' = \bigvee_{i=1}^n \bigwedge_{j=1}^n x[i,j]$ with active-low cell encoding, repairing
  Corollary 4.3.

## Main results

* `Papers.arxiv_2602_01042.oneComplexity_tribesOrAndCheatSheet_ge`,
  `Papers.arxiv_2602_01042.orComplexity_tribesOrAndCheatSheet_ge`, and
  `Papers.arxiv_2602_01042.decisionTree_complexity_tribesOrAndCheatSheet_restrict_le`:
  repaired Corollary 4.3 for $\mathsf{D}_\vee$.
* `Papers.arxiv_2602_01042.exists_incondensable_andComplexity` and
  `Papers.arxiv_2602_01042.exists_incondensable_orComplexity`: **Theorem 1.2**, giving for every
  $k \ge 2$ a Boolean function $f : \mathrm{BooleanFunction}\ N$ with exact
  $\mathsf{D}_\wedge(f) = k$ (resp. $\mathsf{D}_\vee(f) = k$) such that every restriction leaving
  at most $C_0 k$ free variables satisfies
  $\mathsf{D}(f_\rho) \le 400000 (C_0 + 1) (\lfloor k^{3/4} \rfloor + 1)
    (\lceil \log_2 k \rceil + 1)^2$.
-/

public section

namespace Papers.arxiv_2602_01042

open Cslib Cslib.BitString Cslib.DecisionTree Finset

/-! ## Repaired Corollary 4.3: Cheat Sheet for $f' = \bigvee_{i=1}^n \bigwedge_{j=1}^n x[i,j]$ -/

/-- Cell-label involution reindexing cheat-sheet cell `ℓ` to `fun a ↦ !ℓ a`. -/
@[expose] def csCellFlipEquiv (n c : ℕ) : CheatSheetIdx n c ≃ CheatSheetIdx n c where
  toFun
    | Sum.inl p => Sum.inl p
    | Sum.inr (ℓ, a, s, isCol, k) => Sum.inr (fun i ↦ !ℓ i, a, s, isCol, k)
  invFun
    | Sum.inl p => Sum.inl p
    | Sum.inr (ℓ, a, s, isCol, k) => Sum.inr (fun i ↦ !ℓ i, a, s, isCol, k)
  left_inv idx := by
    cases idx with
    | inl p => rfl
    | inr p =>
      rcases p with ⟨ℓ, a, s, isCol, k⟩
      simp only [Sum.inr.injEq, Prod.mk.injEq, and_true]
      funext i; exact Bool.not_not (ℓ i)
  right_inv idx := by
    cases idx with
    | inl p => rfl
    | inr p =>
      rcases p with ⟨ℓ, a, s, isCol, k⟩
      simp only [Sum.inr.injEq, Prod.mk.injEq, and_true]
      funext i; exact Bool.not_not (ℓ i)

/-- **Repaired Corollary 4.3 construction**: cheat sheet $(f')_{CS}$ of
$f' = \bigvee_{i=1}^n \bigwedge_{j=1}^n x[i,j]$ (`Cslib.BitString.tribes n n`), obtained from
$(\mathsf{TRIBES}_n)_{CS}$ by complementing input and cell bits (active-low encoding) and
reindexing cell labels `ℓ ↦ !ℓ`. -/
@[expose] noncomputable def tribesOrAndCheatSheet (n c : ℕ) :
    (CheatSheetIdx n c → Bool) → Bool :=
  fun z ↦ tribesCheatSheet n c (fun idx ↦ !z (csCellFlipEquiv n c idx))

/-- **Repaired Corollary 4.3 (`1`-depth lower bound)**:
$\mathsf{D}_1((f')_{CS}) \ge n^2 - n$ for all $n \ge 2$, $c \ge 1$ with $n^2 < 2^c$. -/
theorem oneComplexity_tribesOrAndCheatSheet_ge {n c : ℕ} (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hpow : n ^ 2 < 2 ^ c) :
    n ^ 2 - n ≤ oneComplexity (tribesOrAndCheatSheet n c) := by
  let g : (CheatSheetIdx n c → Bool) → Bool :=
    fun y ↦ tribesCheatSheet n c (y ∘ (csCellFlipEquiv n c).symm)
  have heq : tribesOrAndCheatSheet n c = fun z ↦ g (fun i ↦ !z i) := by
    funext z; rfl
  rw [heq, oneComplexity_comp_not g]
  change n ^ 2 - n ≤ zeroComplexity (fun y ↦ tribesCheatSheet n c (y ∘ (csCellFlipEquiv n c).symm))
  rw [zeroComplexity_comp_equiv]
  exact zeroComplexity_tribesCheatSheet_ge hn hc hpow

/-- **Repaired Corollary 4.3 (`OR`-decision-tree lower bound)**:
$\mathsf{D}_\vee((f')_{CS}) \ge n^2 - n$ for all $n \ge 2$, $c \ge 1$ with $n^2 < 2^c$. -/
theorem orComplexity_tribesOrAndCheatSheet_ge {n c : ℕ} (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hpow : n ^ 2 < 2 ^ c) :
    n ^ 2 - n ≤ OrDecisionTree.complexity (tribesOrAndCheatSheet n c) :=
  (oneComplexity_tribesOrAndCheatSheet_ge hn hc hpow).trans (oneComplexity_le_orComplexity _)

private def flipCellPartial {n c : ℕ} (ρ : PartialAssignment (CheatSheetIdx n c)) :
    PartialAssignment (CheatSheetIdx n c) :=
  fun idx ↦ (ρ (csCellFlipEquiv n c idx)).map (!·)

private theorem card_free_flipCellPartial {n c : ℕ}
    (ρ : PartialAssignment (CheatSheetIdx n c)) :
    (flipCellPartial ρ).free.card = ρ.free.card := by
  refine Finset.card_bij (fun idx _ ↦ csCellFlipEquiv n c idx) ?_ ?_ ?_
  · intro idx hidx
    simp only [PartialAssignment.mem_free, flipCellPartial, Option.map_eq_none_iff] at hidx ⊢
    exact hidx
  · intro a _ b _ h
    exact (csCellFlipEquiv n c).injective h
  · intro j hj
    refine ⟨(csCellFlipEquiv n c).symm j, ?_, (csCellFlipEquiv n c).apply_symm_apply j⟩
    simp only [PartialAssignment.mem_free, flipCellPartial, Equiv.apply_symm_apply,
      Option.map_eq_none_iff] at hj ⊢
    exact hj

/-- **Repaired Corollary 4.3 (restriction upper bound)**: $(f')_{CS}$ satisfies the exact same
Göös–Newman–Riazanov–Sokolov restriction upper bound as $(\mathsf{TRIBES}_n)_{CS}$. -/
theorem decisionTree_complexity_tribesOrAndCheatSheet_restrict_le {n c t : ℕ}
    (ht : 1 ≤ t) (htn : t ≤ n) (ρ : PartialAssignment (CheatSheetIdx n c)) :
    DecisionTree.complexity (tribesOrAndCheatSheet n c ∘ ρ.fill) ≤
      (ρ.free.card / t + c * n) * (2 * Nat.clog 2 n + 1) +
        c * (2 * t * (c + 1) * n + 4 * n * (2 * c + 1)) +
        2 * (c * (2 * Nat.clog 2 n * n) + c * n) := by
  let h : (CheatSheetIdx n c → Bool) → Bool :=
    fun y ↦ (tribesCheatSheet n c ∘ (flipCellPartial ρ).fill) (y ∘ (csCellFlipEquiv n c).symm)
  have heq : tribesOrAndCheatSheet n c ∘ ρ.fill = fun z ↦ h (fun i ↦ !z i) := by
    funext z
    simp only [Function.comp_apply, tribesOrAndCheatSheet, h]
    congr 1
    funext idx
    simp only [PartialAssignment.fill, flipCellPartial]
    have heq_e : (csCellFlipEquiv n c).symm idx = csCellFlipEquiv n c idx := rfl
    cases hρ : ρ (csCellFlipEquiv n c idx) with
    | none => simp [heq_e]
    | some b => simp
  rw [heq, decisionTree_complexity_comp_not h]
  change DecisionTree.complexity
      (fun y ↦ (tribesCheatSheet n c ∘ (flipCellPartial ρ).fill) (y ∘ (csCellFlipEquiv n c).symm)) ≤
    _
  rw [decisionTree_complexity_comp_equiv, ← card_free_flipCellPartial ρ]
  exact decisionTree_complexity_tribesCheatSheet_restrict_le ht htn (flipCellPartial ρ)

/-! ## Theorem 1.2: Incondensability of $\mathsf{D}_\wedge$ and $\mathsf{D}_\vee$ -/

/-- `Nat.sqrt (Nat.sqrt (k ^ 3))` is the integer floor `⌊k^{3/4}⌋`: its fourth power is
at most `k ^ 3`. -/
theorem fourth_pow_sqrt_sqrt_cube_le (k : ℕ) :
    (Nat.sqrt (Nat.sqrt (k ^ 3))) ^ 4 ≤ k ^ 3 := by
  have h1 : (Nat.sqrt (Nat.sqrt (k ^ 3))) ^ 2 ≤ Nat.sqrt (k ^ 3) := by
    rw [sq]; exact Nat.sqrt_le _
  have h2 : (Nat.sqrt (k ^ 3)) ^ 2 ≤ k ^ 3 := by
    rw [sq]; exact Nat.sqrt_le _
  calc (Nat.sqrt (Nat.sqrt (k ^ 3))) ^ 4
      = ((Nat.sqrt (Nat.sqrt (k ^ 3))) ^ 2) ^ 2 := by ring
    _ ≤ (Nat.sqrt (k ^ 3)) ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ k ^ 3 := h2

/-- `(Nat.sqrt (Nat.sqrt (k ^ 3)) + 1) ^ 4` strictly dominates `k ^ 3`. -/
theorem cube_lt_fourth_pow_succ_sqrt_sqrt (k : ℕ) :
    k ^ 3 < (Nat.sqrt (Nat.sqrt (k ^ 3)) + 1) ^ 4 := by
  have h1 : Nat.sqrt (k ^ 3) + 1 ≤ (Nat.sqrt (Nat.sqrt (k ^ 3)) + 1) ^ 2 := by
    have hlt := Nat.lt_succ_sqrt (Nat.sqrt (k ^ 3))
    simp only [Nat.succ_eq_add_one] at hlt
    rw [sq]
    exact hlt
  have h2 : k ^ 3 < (Nat.sqrt (k ^ 3) + 1) ^ 2 := by
    have hlt := Nat.lt_succ_sqrt (k ^ 3)
    simp only [Nat.succ_eq_add_one] at hlt
    rw [sq]
    exact hlt
  calc k ^ 3 < (Nat.sqrt (k ^ 3) + 1) ^ 2 := h2
    _ ≤ ((Nat.sqrt (Nat.sqrt (k ^ 3)) + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = (Nat.sqrt (Nat.sqrt (k ^ 3)) + 1) ^ 4 := by ring

/-- Shared arithmetic reduction bounding the GNRS restriction expression by
`400000 * (C₀ + 1) * (⌊k^{3/4}⌋ + 1) * (⌈log₂ k⌉ + 1)^2`. -/
private theorem gnrs_arith_bound {k C₀ K : ℕ} (hk : 2 ≤ k) (hK : K ≤ C₀ * k) :
    let n := Nat.sqrt k + 3
    let c := 10 * Nat.clog 2 (n ^ 2)
    let t := Nat.sqrt n
    (K / t + c * n) * (2 * Nat.clog 2 n + 1) +
      c * (2 * t * (c + 1) * n + 4 * n * (2 * c + 1)) +
      2 * (c * (2 * Nat.clog 2 n * n) + c * n) ≤
    400000 * (C₀ + 1) * (Nat.sqrt (Nat.sqrt (k ^ 3)) + 1) * (Nat.clog 2 k + 1) ^ 2 := by
  intro n c t
  let s := Nat.sqrt k
  let q := Nat.sqrt (Nat.sqrt (k ^ 3)) + 1
  let L := Nat.clog 2 k + 1
  have hs_ge : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_sq : s ^ 2 ≤ k := by rw [sq]; exact Nat.sqrt_le k
  have hk_lt : k < (s + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt k; simp only [Nat.succ_eq_add_one] at this; rw [sq]; exact this
  have hn_ge : 4 ≤ n := by omega
  have hn_le_4s : n ≤ 4 * s := by omega
  have ht_ge : 2 ≤ t := Nat.le_sqrt.mpr (by omega)
  have ht_sq : t ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
  have hn_lt_t : n < (t + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt n; simp only [Nat.succ_eq_add_one] at this; rw [sq]; exact this
  have hn_le_4t2 : n ≤ 4 * t ^ 2 := by
    have : (t + 1) ^ 2 ≤ (2 * t) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h4 : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
    omega
  have hk_le_n2 : k ≤ n ^ 2 := by
    have : (s + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hq4 : k ^ 3 < q ^ 4 := cube_lt_fourth_pow_succ_sqrt_sqrt k
  have htn_le : t * n ≤ 8 * q := by
    have h4 : (t * n) ^ 4 < (8 * q) ^ 4 := by
      have h1 : t ^ 4 ≤ n ^ 2 := by
        calc t ^ 4 = (t ^ 2) ^ 2 := by ring
          _ ≤ n ^ 2 := Nat.pow_le_pow_left ht_sq 2
      have h2 : n ^ 6 ≤ 4096 * k ^ 3 := by
        calc n ^ 6 ≤ (4 * s) ^ 6 := Nat.pow_le_pow_left hn_le_4s 6
          _ = 4096 * (s ^ 2) ^ 3 := by ring
          _ ≤ 4096 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs_sq 3)
      calc (t * n) ^ 4 = t ^ 4 * n ^ 4 := by ring
        _ ≤ n ^ 2 * n ^ 4 := Nat.mul_le_mul_right _ h1
        _ = n ^ 6 := by ring
        _ ≤ 4096 * k ^ 3 := h2
        _ < 4096 * q ^ 4 := Nat.mul_lt_mul_of_pos_left hq4 (by decide)
        _ = (8 * q) ^ 4 := by ring
    exact le_of_lt (lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) h4)
  have hn_le_8q : n ≤ 8 * q := by
    calc n = 1 * n := (one_mul n).symm
      _ ≤ t * n := Nat.mul_le_mul_right n (by omega)
      _ ≤ 8 * q := htn_le
  have hkt_le : k / t ≤ 2 * q := by
    have h4 : (k / t) ^ 4 < (2 * q) ^ 4 := by
      have h16 : k ≤ 16 * t ^ 4 := by
        calc k ≤ n ^ 2 := hk_le_n2
          _ ≤ (4 * t ^ 2) ^ 2 := Nat.pow_le_pow_left hn_le_4t2 2
          _ = 16 * t ^ 4 := by ring
      have hmul : k * (k / t) ^ 4 ≤ 16 * k ^ 4 := by
        calc k * (k / t) ^ 4 ≤ (16 * t ^ 4) * (k / t) ^ 4 := Nat.mul_le_mul_right _ h16
          _ = 16 * (t * (k / t)) ^ 4 := by ring
          _ ≤ 16 * k ^ 4 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.mul_div_le k t) 4)
      have hle16 : (k / t) ^ 4 ≤ 16 * k ^ 3 := by
        have : k * (k / t) ^ 4 ≤ k * (16 * k ^ 3) := by
          calc k * (k / t) ^ 4 ≤ 16 * k ^ 4 := hmul
            _ = k * (16 * k ^ 3) := by ring
        exact Nat.le_of_mul_le_mul_left this (by omega)
      calc (k / t) ^ 4 ≤ 16 * k ^ 3 := hle16
        _ < 16 * q ^ 4 := Nat.mul_lt_mul_of_pos_left hq4 (by decide)
        _ = (2 * q) ^ 4 := by ring
    exact le_of_lt (lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) h4)
  have hKt_le : K / t ≤ 3 * C₀ * q := by
    have hdiv : K / t ≤ C₀ * (k / t) + C₀ := by
      refine Nat.div_le_of_le_mul ?_
      have hk_split : k ≤ t * (k / t) + t := by
        have h1 := Nat.div_add_mod k t
        have h2 := Nat.mod_lt k (by omega : 0 < t)
        omega
      calc K ≤ C₀ * k := hK
        _ ≤ C₀ * (t * (k / t) + t) := Nat.mul_le_mul_left C₀ hk_split
        _ = t * (C₀ * (k / t) + C₀) := by ring
    have hq_ge : 1 ≤ q := Nat.succ_pos _
    calc K / t ≤ C₀ * (k / t) + C₀ := hdiv
      _ ≤ C₀ * (2 * q) + C₀ * q :=
          Nat.add_le_add (Nat.mul_le_mul_left C₀ hkt_le) (Nat.le_mul_of_pos_right C₀ hq_ge)
      _ = 3 * C₀ * q := by ring
  have hclog_n2 : Nat.clog 2 (n ^ 2) ≤ 6 * L := by
    have hle_pow : n ^ 2 ≤ 2 ^ (2 * Nat.clog 2 k + 4) := by
      have hk_pow : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by decide) k
      have hn_le_4k : n ≤ 4 * k := by
        calc n ≤ 4 * s := hn_le_4s
          _ ≤ 4 * k := Nat.mul_le_mul_left 4 (Nat.sqrt_le_self k)
      calc n ^ 2 ≤ (4 * k) ^ 2 := Nat.pow_le_pow_left hn_le_4k 2
        _ = 16 * k ^ 2 := by ring
        _ ≤ 16 * (2 ^ Nat.clog 2 k) ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hk_pow 2)
        _ = 2 ^ (2 * Nat.clog 2 k + 4) := by
            rw [← pow_mul, mul_comm (Nat.clog 2 k) 2, pow_add]; ring
    have hclog_le : Nat.clog 2 (n ^ 2) ≤ 2 * Nat.clog 2 k + 4 :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr hle_pow
    have hL_eq : L = Nat.clog 2 k + 1 := rfl
    omega
  have hclog_n : Nat.clog 2 n ≤ 6 * L :=
    (Nat.clog_mono_right 2 (by rw [sq]; exact Nat.le_mul_self n)).trans hclog_n2
  have hc_le : c ≤ 60 * L := by dsimp only [c]; omega
  have hL_ge : 1 ≤ L := Nat.succ_pos _
  have hterm1 : (K / t + c * n) * (2 * Nat.clog 2 n + 1) ≤
      6300 * (C₀ + 1) * q * L ^ 2 := by
    have hA : K / t + c * n ≤ (3 * C₀ + 480) * q * L := by
      have h1 : K / t ≤ 3 * C₀ * q * L := hKt_le.trans (Nat.le_mul_of_pos_right _ hL_ge)
      have h2 : c * n ≤ 480 * q * L := by
        calc c * n ≤ (60 * L) * (8 * q) := Nat.mul_le_mul hc_le hn_le_8q
          _ = 480 * q * L := by ring
      calc K / t + c * n ≤ 3 * C₀ * q * L + 480 * q * L := Nat.add_le_add h1 h2
        _ = (3 * C₀ + 480) * q * L := by ring
    have hB : 2 * Nat.clog 2 n + 1 ≤ 13 * L := by omega
    calc (K / t + c * n) * (2 * Nat.clog 2 n + 1)
        ≤ ((3 * C₀ + 480) * q * L) * (13 * L) := Nat.mul_le_mul hA hB
      _ = (39 * C₀ + 6240) * (q * L ^ 2) := by ring
      _ ≤ (6300 * (C₀ + 1)) * (q * L ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 6300 * (C₀ + 1) * q * L ^ 2 := by ring
  have hterm2 : c * (2 * t * (c + 1) * n + 4 * n * (2 * c + 1)) ≤
      290880 * (C₀ + 1) * q * L ^ 2 := by
    have hc1 : c + 1 ≤ 61 * L := by omega
    have hc2 : 2 * c + 1 ≤ 121 * L := by omega
    calc c * (2 * t * (c + 1) * n + 4 * n * (2 * c + 1))
        = 2 * c * (c + 1) * (t * n) + 4 * c * (2 * c + 1) * n := by ring
      _ ≤ 2 * (60 * L) * (61 * L) * (8 * q) + 4 * (60 * L) * (121 * L) * (8 * q) := by gcongr
      _ = 1 * (290880 * q * L ^ 2) := by ring
      _ ≤ (C₀ + 1) * (290880 * q * L ^ 2) := Nat.mul_le_mul_right _ (Nat.succ_pos C₀)
      _ = 290880 * (C₀ + 1) * q * L ^ 2 := by ring
  have hterm3 : 2 * (c * (2 * Nat.clog 2 n * n) + c * n) ≤
      12480 * (C₀ + 1) * q * L ^ 2 := by
    have h1 : 4 * c * Nat.clog 2 n * n ≤ 4 * (60 * L) * (6 * L) * (8 * q) := by gcongr
    have h2 : 2 * c * n ≤ 2 * (60 * L) * (8 * q) * L := by
      calc 2 * c * n ≤ 2 * (60 * L) * (8 * q) := by gcongr
        _ ≤ 2 * (60 * L) * (8 * q) * L := Nat.le_mul_of_pos_right _ hL_ge
    calc 2 * (c * (2 * Nat.clog 2 n * n) + c * n)
        = 4 * c * Nat.clog 2 n * n + 2 * c * n := by ring
      _ ≤ 4 * (60 * L) * (6 * L) * (8 * q) + 2 * (60 * L) * (8 * q) * L := Nat.add_le_add h1 h2
      _ = 1 * (12480 * q * L ^ 2) := by ring
      _ ≤ (C₀ + 1) * (12480 * q * L ^ 2) := Nat.mul_le_mul_right _ (Nat.succ_pos C₀)
      _ = 12480 * (C₀ + 1) * q * L ^ 2 := by ring
  calc (K / t + c * n) * (2 * Nat.clog 2 n + 1) +
        c * (2 * t * (c + 1) * n + 4 * n * (2 * c + 1)) +
        2 * (c * (2 * Nat.clog 2 n * n) + c * n)
      ≤ 6300 * (C₀ + 1) * q * L ^ 2 + 290880 * (C₀ + 1) * q * L ^ 2 +
          12480 * (C₀ + 1) * q * L ^ 2 := Nat.add_le_add (Nat.add_le_add hterm1 hterm2) hterm3
    _ = 309660 * ((C₀ + 1) * q * L ^ 2) := by ring
    _ ≤ 400000 * ((C₀ + 1) * q * L ^ 2) := Nat.mul_le_mul_right _ (by decide)
    _ = 400000 * (C₀ + 1) * q * L ^ 2 := by ring

/-- **Theorem 1.2 (`D_∧` incondensability)** (Section 1 & Section 4 of `arXiv:2602.01042`):
for every `k ≥ 2`, there exist `N` and a Boolean function `f : BooleanFunction N` with exact
`AND`-decision-tree complexity `AndDecisionTree.complexity f = k` such that for every constant
`C₀ : ℕ` and every partial assignment `ρ` leaving at most `C₀ * k` free variables,
$$\mathsf{D}_\wedge(f_\rho) \le \mathsf{D}(f_\rho) \le
  400000 (C_0 + 1) (\lfloor k^{3/4} \rfloor + 1) (\lceil \log_2 k \rceil + 1)^2.$$ -/
theorem exists_incondensable_andComplexity {k : ℕ} (hk : 2 ≤ k) :
    ∃ (N : ℕ) (f : BooleanFunction N),
      AndDecisionTree.complexity f = k ∧
      ∀ (C₀ : ℕ) (ρ : PartialAssignment (Fin N)),
        ρ.free.card ≤ C₀ * k →
        AndDecisionTree.complexity (f ∘ ρ.fill) ≤ DecisionTree.complexity (f ∘ ρ.fill) ∧
        DecisionTree.complexity (f ∘ ρ.fill) ≤
          400000 * (C₀ + 1) * (Nat.sqrt (Nat.sqrt (k ^ 3)) + 1) * (Nat.clog 2 k + 1) ^ 2 := by
  classical
  let n := Nat.sqrt k + 3
  let c := 10 * Nat.clog 2 (n ^ 2)
  have hs_lt : k < (Nat.sqrt k + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt k; simp only [Nat.succ_eq_add_one] at this; rw [sq]; exact this
  have hn_ge : 4 ≤ n := by
    have : 1 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
    omega
  have hc_ge : 1 ≤ c := by
    have hle : n ^ 2 ≤ 2 ^ Nat.clog 2 (n ^ 2) := Nat.le_pow_clog (by decide) (n ^ 2)
    have hclog : 1 ≤ Nat.clog 2 (n ^ 2) := by
      by_contra h0
      have hz : Nat.clog 2 (n ^ 2) = 0 := by omega
      rw [hz, pow_zero] at hle
      nlinarith
    dsimp only [c]; omega
  have hpow : n ^ 2 < 2 ^ c := sq_lt_two_pow_paperCopies (by omega)
  have hk_le_comp : k ≤ AndDecisionTree.complexity (tribesCheatSheet n c) := by
    have h1 := andComplexity_tribesCheatSheet_ge (by omega) hc_ge hpow
    have h2 : k ≤ n ^ 2 - n := by
      have hsq1 : (Nat.sqrt k + 1) ^ 2 = Nat.sqrt k * Nat.sqrt k + 2 * Nat.sqrt k + 1 := by ring
      have hsq2 : n ^ 2 = Nat.sqrt k * Nat.sqrt k + 6 * Nat.sqrt k + 9 := by dsimp only [n]; ring
      omega
    exact h2.trans h1
  obtain ⟨σ, hσ_eq⟩ := exists_restrict_andComplexity_eq (tribesCheatSheet n c) hk_le_comp
  let N := Fintype.card (CheatSheetIdx n c)
  let e : Fin N ≃ CheatSheetIdx n c := (Fintype.equivFin (CheatSheetIdx n c)).symm
  let f : BooleanFunction N := fun x ↦ (tribesCheatSheet n c ∘ σ.fill) (x ∘ e.symm)
  refine ⟨N, f, ?_, fun C₀ ρ hfree ↦ ?_⟩
  · rw [AndDecisionTree.complexity_comp_equiv e, hσ_eq]
  · refine ⟨AndDecisionTree.complexity_le_decisionTree_complexity _, ?_⟩
    let ρ' : PartialAssignment (CheatSheetIdx n c) := fun j ↦ ρ (e.symm j)
    have hρ'_card : ρ'.free.card = ρ.free.card := by
      refine Finset.card_bij (fun j _ ↦ e.symm j) ?_ ?_ ?_
      · intro j hj; simpa [PartialAssignment.mem_free, ρ'] using hj
      · intro a _ b _ h; exact e.symm.injective h
      · intro i hi
        exact ⟨e i, by simpa [PartialAssignment.mem_free, ρ'] using hi, by simp⟩
    have hcomp_eq : f ∘ ρ.fill =
        fun x ↦ (tribesCheatSheet n c ∘ (mergePartial σ ρ').fill) (x ∘ e.symm) := by
      funext x
      simp only [Function.comp_apply, f, fill_mergePartial]
      rfl
    rw [hcomp_eq, decisionTree_complexity_comp_equiv e]
    let t := Nat.sqrt n
    have ht_ge : 1 ≤ t := Nat.le_sqrt.mpr (by omega)
    have ht_le : t ≤ n := Nat.sqrt_le_self n
    have hgnrs := decisionTree_complexity_tribesCheatSheet_restrict_le ht_ge ht_le
      (mergePartial σ ρ')
    have hmerge_free : (mergePartial σ ρ').free.card ≤ C₀ * k := by
      calc (mergePartial σ ρ').free.card
          = (σ.free ∩ ρ'.free).card := by rw [free_mergePartial]
        _ ≤ ρ'.free.card := Finset.card_le_card Finset.inter_subset_right
        _ = ρ.free.card := hρ'_card
        _ ≤ C₀ * k := hfree
    exact hgnrs.trans (gnrs_arith_bound hk hmerge_free)

/-- **Theorem 1.2 (`D_∨` incondensability)** (Section 1 & Corollary 4.3 of `arXiv:2602.01042`):
for every `k ≥ 2`, there exist `N` and a Boolean function `f : BooleanFunction N` with exact
`OR`-decision-tree complexity `OrDecisionTree.complexity f = k` such that for every constant
`C₀ : ℕ` and every partial assignment `ρ` leaving at most `C₀ * k` free variables,
$$\mathsf{D}_\vee(f_\rho) \le \mathsf{D}(f_\rho) \le
  400000 (C_0 + 1) (\lfloor k^{3/4} \rfloor + 1) (\lceil \log_2 k \rceil + 1)^2.$$ -/
theorem exists_incondensable_orComplexity {k : ℕ} (hk : 2 ≤ k) :
    ∃ (N : ℕ) (f : BooleanFunction N),
      OrDecisionTree.complexity f = k ∧
      ∀ (C₀ : ℕ) (ρ : PartialAssignment (Fin N)),
        ρ.free.card ≤ C₀ * k →
        OrDecisionTree.complexity (f ∘ ρ.fill) ≤ DecisionTree.complexity (f ∘ ρ.fill) ∧
        DecisionTree.complexity (f ∘ ρ.fill) ≤
          400000 * (C₀ + 1) * (Nat.sqrt (Nat.sqrt (k ^ 3)) + 1) * (Nat.clog 2 k + 1) ^ 2 := by
  classical
  let n := Nat.sqrt k + 3
  let c := 10 * Nat.clog 2 (n ^ 2)
  have hs_lt : k < (Nat.sqrt k + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt k; simp only [Nat.succ_eq_add_one] at this; rw [sq]; exact this
  have hn_ge : 4 ≤ n := by
    have : 1 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
    omega
  have hc_ge : 1 ≤ c := by
    have hle : n ^ 2 ≤ 2 ^ Nat.clog 2 (n ^ 2) := Nat.le_pow_clog (by decide) (n ^ 2)
    have hclog : 1 ≤ Nat.clog 2 (n ^ 2) := by
      by_contra h0
      have hz : Nat.clog 2 (n ^ 2) = 0 := by omega
      rw [hz, pow_zero] at hle
      nlinarith
    dsimp only [c]; omega
  have hpow : n ^ 2 < 2 ^ c := sq_lt_two_pow_paperCopies (by omega)
  have hk_le_comp : k ≤ OrDecisionTree.complexity (tribesOrAndCheatSheet n c) := by
    have h1 := orComplexity_tribesOrAndCheatSheet_ge (by omega) hc_ge hpow
    have h2 : k ≤ n ^ 2 - n := by
      have hsq1 : (Nat.sqrt k + 1) ^ 2 = Nat.sqrt k * Nat.sqrt k + 2 * Nat.sqrt k + 1 := by ring
      have hsq2 : n ^ 2 = Nat.sqrt k * Nat.sqrt k + 6 * Nat.sqrt k + 9 := by dsimp only [n]; ring
      omega
    exact h2.trans h1
  obtain ⟨σ, hσ_eq⟩ := exists_restrict_orComplexity_eq (tribesOrAndCheatSheet n c) hk_le_comp
  let N := Fintype.card (CheatSheetIdx n c)
  let e : Fin N ≃ CheatSheetIdx n c := (Fintype.equivFin (CheatSheetIdx n c)).symm
  let f : BooleanFunction N := fun x ↦ (tribesOrAndCheatSheet n c ∘ σ.fill) (x ∘ e.symm)
  refine ⟨N, f, ?_, fun C₀ ρ hfree ↦ ?_⟩
  · rw [OrDecisionTree.complexity_comp_equiv e, hσ_eq]
  · refine ⟨OrDecisionTree.complexity_le_decisionTree_complexity _, ?_⟩
    let ρ' : PartialAssignment (CheatSheetIdx n c) := fun j ↦ ρ (e.symm j)
    have hρ'_card : ρ'.free.card = ρ.free.card := by
      refine Finset.card_bij (fun j _ ↦ e.symm j) ?_ ?_ ?_
      · intro j hj; simpa [PartialAssignment.mem_free, ρ'] using hj
      · intro a _ b _ h; exact e.symm.injective h
      · intro i hi
        exact ⟨e i, by simpa [PartialAssignment.mem_free, ρ'] using hi, by simp⟩
    have hcomp_eq : f ∘ ρ.fill =
        fun x ↦ (tribesOrAndCheatSheet n c ∘ (mergePartial σ ρ').fill) (x ∘ e.symm) := by
      funext x
      simp only [Function.comp_apply, f, fill_mergePartial]
      rfl
    rw [hcomp_eq, decisionTree_complexity_comp_equiv e]
    let t := Nat.sqrt n
    have ht_ge : 1 ≤ t := Nat.le_sqrt.mpr (by omega)
    have ht_le : t ≤ n := Nat.sqrt_le_self n
    have hgnrs := decisionTree_complexity_tribesOrAndCheatSheet_restrict_le ht_ge ht_le
      (mergePartial σ ρ')
    have hmerge_free : (mergePartial σ ρ').free.card ≤ C₀ * k := by
      calc (mergePartial σ ρ').free.card
          = (σ.free ∩ ρ'.free).card := by rw [free_mergePartial]
        _ ≤ ρ'.free.card := Finset.card_le_card Finset.inter_subset_right
        _ = ρ.free.card := hρ'_card
        _ ≤ C₀ * k := hfree
    exact hgnrs.trans (gnrs_arith_bound hk hmerge_free)

/-! ## Non-Vacuity Witnesses -/

/-- Non-vacuity witness for Theorem 4.2 at `n = 2, c = 3` (`2 ^ 2 = 4 < 8 = 2 ^ 3`):
`2 ≤ zeroComplexity (tribesCheatSheet 2 3)`. -/
example : 2 ≤ zeroComplexity (tribesCheatSheet 2 3) :=
  zeroComplexity_tribesCheatSheet_ge (n := 2) (c := 3) (by decide) (by decide) (by decide)

/-- Non-vacuity witness for Theorem 1.2 (`D_∧`) at `k = 2`. -/
example : ∃ (N : ℕ) (f : BooleanFunction N), AndDecisionTree.complexity f = 2 := by
  obtain ⟨N, f, h, _⟩ := exists_incondensable_andComplexity (k := 2) (by decide)
  exact ⟨N, f, h⟩

/-- Non-vacuity witness for Theorem 1.2 (`D_∨`) at `k = 2`. -/
example : ∃ (N : ℕ) (f : BooleanFunction N), OrDecisionTree.complexity f = 2 := by
  obtain ⟨N, f, h, _⟩ := exists_incondensable_orComplexity (k := 2) (by decide)
  exact ⟨N, f, h⟩

/-- Non-vacuity witness for the Corollary 4.3 counterexample on bare `TRIBES'` at `n = 2`. -/
example : ∃ ρ : PartialAssignment (Fin (2 * 2)),
    ρ.free.card = OrDecisionTree.complexity (Cslib.BitString.tribes 2 2) ∧
    1 ≤ OrDecisionTree.complexity (Cslib.BitString.tribes 2 2 ∘ ρ.fill) := by
  obtain ⟨ρ, h1, h2, _⟩ := tribesOrAnd_condenses_orComplexity (n := 2) (by decide)
  exact ⟨ρ, h1, h2⟩

end Papers.arxiv_2602_01042
